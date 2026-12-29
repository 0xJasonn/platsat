//! Randomized stress tests for platsat.
//!
//! Every answer is checked independently of the solver: models against every clause, UNSAT by
//! brute force (small instances) or by a DRAT proof checked with drat-trim (large ones), unsat
//! cores by re-solving with the core alone, and theory answers by brute force over the clauses
//! plus the theory's constraints.
//!
//! Usage: `platsat-stress <mode> [first_seed] [count]`, or `platsat-stress files <dir>`. Modes:
//! soundness, drat, files, incremental, incremental-large, determinism, theory, stop, edge, bench.
//! `drat`, `files` and `incremental-large` need `DRAT_TRIM=<path>`, a drat-trim binary.
//! `STRESS_TMP` names the directory for proofs, and `THEORY_MODE=eager|lazy|lemma` fixes the
//! `theory` mode's theory, which the seed picks otherwise.

use internal_iterator::InternalIterator;
use platsat::{
    callbacks::Callbacks,
    clause::Kind,
    core::{CheckPoint, ExplainTheoryArg},
    lbool,
    theory::ClauseRef,
    Lit, Solver, SolverInterface, SolverOpts, Theory, TheoryArg, Var,
};
use std::{
    cell::Cell,
    collections::HashMap,
    fmt::Write as _,
    path::{Path, PathBuf},
    process::Command,
    rc::Rc,
    time::Instant,
};

// ---------- random numbers (fixed algorithm, so seeds reproduce across machines) ----------

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn range(&mut self, lo: u64, hi: u64) -> u64 {
        lo + self.below(hi - lo + 1)
    }
    fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }
    fn lit(&mut self, nvars: u32) -> i32 {
        let v = self.range(1, u64::from(nvars)) as i32;
        if self.chance(1, 2) {
            v
        } else {
            -v
        }
    }
}

// ---------- CNF ----------

#[derive(Clone, Debug)]
struct Cnf {
    nvars: u32,
    clauses: Vec<Vec<i32>>,
}

impl Cnf {
    fn random_ksat(rng: &mut Rng, nvars: u32, k: usize, ratio: f64) -> Cnf {
        let m = (f64::from(nvars) * ratio).round() as usize;
        let clauses = (0..m)
            .map(|_| {
                let mut c: Vec<i32> = Vec::with_capacity(k);
                while c.len() < k {
                    let l = rng.lit(nvars);
                    if !c.iter().any(|x| x.abs() == l.abs()) {
                        c.push(l);
                    }
                }
                c
            })
            .collect();
        Cnf { nvars, clauses }
    }

    /// Clauses of mixed width with duplicate literals, tautologies, units and the occasional
    /// empty clause, to exercise `add_clause`'s normalization.
    fn random_messy(rng: &mut Rng, nvars: u32) -> Cnf {
        let m = rng.range(0, u64::from(nvars) * 5) as usize;
        let clauses = (0..m)
            .map(|_| {
                if rng.chance(1, 400) {
                    return Vec::new();
                }
                let len = rng.range(1, 5) as usize;
                let mut c: Vec<i32> = (0..len).map(|_| rng.lit(nvars)).collect();
                if rng.chance(1, 20) {
                    c.push(c[0]);
                }
                if rng.chance(1, 30) {
                    c.push(-c[0]);
                }
                c
            })
            .collect();
        Cnf { nvars, clauses }
    }

    fn satisfied_by(&self, model: &[bool]) -> Option<usize> {
        self.clauses.iter().position(|c| {
            !c.iter()
                .any(|&l| model[(l.unsigned_abs() - 1) as usize] == (l > 0))
        })
    }

    fn dimacs(&self) -> String {
        let mut s = format!("p cnf {} {}\n", self.nvars, self.clauses.len());
        for c in &self.clauses {
            for l in c {
                write!(s, "{l} ").unwrap();
            }
            s.push_str("0\n");
        }
        s
    }

    fn parse(text: &str) -> Cnf {
        let mut nvars = 0;
        let mut clauses = Vec::new();
        let mut cur = Vec::new();
        for line in text.lines() {
            let line = line.trim();
            // SATLIB files end with a `%` line and a `0` that would read as an empty clause.
            if line.starts_with('%') {
                break;
            }
            if line.starts_with('c') || line.is_empty() {
                continue;
            }
            if let Some(rest) = line.strip_prefix("p cnf") {
                nvars = rest.split_whitespace().next().unwrap().parse().unwrap();
                continue;
            }
            for tok in line.split_whitespace() {
                let l: i32 = tok.parse().unwrap();
                if l == 0 {
                    clauses.push(std::mem::take(&mut cur));
                } else {
                    nvars = nvars.max(l.unsigned_abs());
                    cur.push(l);
                }
            }
        }
        Cnf { nvars, clauses }
    }
}

/// All models over `nvars <= 20` variables, as bitmasks, with `units` forced.
fn brute_force(nvars: u32, clauses: &[Vec<i32>], extra: &dyn Fn(u32) -> bool) -> Option<u32> {
    assert!(nvars <= 20);
    let masks: Vec<(u32, u32, bool)> = clauses
        .iter()
        .map(|c| {
            let (mut pos, mut neg) = (0u32, 0u32);
            for &l in c {
                let bit = 1 << (l.unsigned_abs() - 1);
                if l > 0 {
                    pos |= bit
                } else {
                    neg |= bit
                }
            }
            (pos, neg, c.is_empty())
        })
        .collect();
    (0..(1u32 << nvars)).find(|&m| {
        masks
            .iter()
            .all(|&(pos, neg, empty)| !empty && ((m & pos) != 0 || (!m & neg) != 0))
            && extra(m)
    })
}

// ---------- solver plumbing ----------

/// Records a DRAT proof of everything the solver learns and deletes.
#[derive(Default, Clone)]
struct ProofCb {
    proof: Rc<std::cell::RefCell<String>>,
    record: bool,
    stop_after: Option<u64>,
    stop_calls: Cell<u64>,
}

fn dimacs_lit(l: Lit) -> i64 {
    let v = i64::from(l.var().idx()) + 1;
    if l.sign() {
        v
    } else {
        -v
    }
}

impl Callbacks for ProofCb {
    fn on_new_clause(&mut self, c: &[Lit], _src: Kind) {
        if self.record {
            let mut p = self.proof.borrow_mut();
            for &l in c {
                write!(p, "{} ", dimacs_lit(l)).unwrap();
            }
            p.push_str("0\n");
        }
    }
    fn on_delete_clause(&mut self, c: &[Lit]) {
        if self.record {
            let mut p = self.proof.borrow_mut();
            p.push_str("d ");
            for &l in c {
                write!(p, "{} ", dimacs_lit(l)).unwrap();
            }
            p.push_str("0\n");
        }
    }
    fn stop(&self) -> bool {
        self.stop_calls.set(self.stop_calls.get() + 1);
        // Without an explicit stop, a cap far above any honest run turns a hang into UNKNOWN.
        self.stop_calls.get() > self.stop_after.unwrap_or(HANG_LIMIT)
    }
}

/// `stop()` polls allowed per solve before it counts as a hang.
const HANG_LIMIT: u64 = 20_000_000;

type S = Solver<ProofCb>;

/// Solves, SAT answers, UNSAT answers and conflicts, for the end-of-run summary.
static WORK: [std::sync::atomic::AtomicU64; 4] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 4];

fn count(i: usize, n: u64) {
    WORK[i].fetch_add(n, std::sync::atomic::Ordering::Relaxed);
}

fn opts(rng: Option<&mut Rng>) -> SolverOpts {
    let mut o = SolverOpts::default();
    if let Some(rng) = rng {
        // Vary the knobs that change search paths, so the checks see many of them.
        o.luby_restart = rng.chance(1, 2);
        o.ccmin_mode = rng.range(0, 2) as i32;
        o.phase_saving = rng.range(0, 2) as i32;
        o.restart_first = rng.range(2, 200) as i32;
        o.min_learnts_lim = rng.range(0, 40) as i32;
        if rng.chance(1, 4) {
            o.random_var_freq = 0.05;
            o.random_seed = (rng.range(1, 1000) as f64) * 1.37;
        }
        if rng.chance(1, 4) {
            o.garbage_frac = 0.01;
        }
    }
    o
}

fn new_solver(nvars: u32, o: SolverOpts, cb: ProofCb) -> (S, Vec<Var>) {
    let mut s = S::new(o, cb);
    let vars: Vec<Var> = (0..nvars).map(|_| s.new_var_default()).collect();
    for (i, v) in vars.iter().enumerate() {
        assert_eq!(v.idx() as usize, i, "variables are not numbered in order");
    }
    (s, vars)
}

fn to_lit(vars: &[Var], l: i32) -> Lit {
    Lit::new(vars[(l.unsigned_abs() - 1) as usize], l > 0)
}

#[derive(Debug, PartialEq, Eq, Clone)]
enum Answer {
    Sat(Vec<bool>),
    Unsat(Vec<i32>),
    Unknown,
}

fn solve<Th: Theory>(s: &mut S, th: &mut Th, vars: &[Var], assumps: &[i32]) -> Answer {
    let lits: Vec<Lit> = assumps.iter().map(|&l| to_lit(vars, l)).collect();
    s.cb().stop_calls.set(0);
    let conflicts_before = s.num_conflicts();
    let res = s.solve_limited_preserving_trail_th(th, &lits);
    let ans = if res == lbool::TRUE {
        let model = vars
            .iter()
            .map(|&v| {
                let x = s.raw_value_lit(Lit::new(v, true));
                assert_ne!(
                    x,
                    lbool::UNDEF,
                    "SAT model leaves variable {} unassigned",
                    v.idx() + 1
                );
                x == lbool::TRUE
            })
            .collect();
        Answer::Sat(model)
    } else if res == lbool::FALSE {
        // The core is read off the trail, so it must be taken before `pop_model`. platsat reports
        // it as a clause: the negations of the failed assumptions.
        let core = s
            .unsat_core(th)
            .map(|l| -i32::try_from(dimacs_lit(l)).unwrap())
            .collect();
        Answer::Unsat(core)
    } else {
        Answer::Unknown
    };
    s.pop_model(th);
    count(0, 1);
    count(1, u64::from(matches!(ans, Answer::Sat(_))));
    count(2, u64::from(matches!(ans, Answer::Unsat(_))));
    count(3, s.num_conflicts() - conflicts_before);
    ans
}

fn load(s: &mut S, vars: &[Var], cnf: &Cnf) {
    for c in &cnf.clauses {
        s.add_clause(c.iter().map(|&l| to_lit(vars, l)));
    }
}

fn counters(s: &S) -> (u64, u64, u64, u64) {
    (
        s.num_conflicts(),
        s.num_propagations(),
        s.num_decisions(),
        s.num_restarts(),
    )
}

// ---------- checks ----------

static QUIET: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

struct Failures(Vec<String>);

impl Failures {
    fn fail(&mut self, msg: String) {
        if !QUIET.load(std::sync::atomic::Ordering::Relaxed) {
            eprintln!("FAIL {msg}");
        }
        self.0.push(msg);
    }
}

/// Runs `body`, turning a panic into its message, so one doesn't end the run without its seed.
fn catch<T>(body: impl FnOnce() -> T) -> Result<T, String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)).map_err(|payload| {
        let text = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied());
        format!("panicked: {}", text.unwrap_or("no message"))
    })
}

/// Checks a SAT answer's model and an UNSAT answer's core; `oracle_sat` is the brute-force
/// answer when one exists.
fn check_answer(
    f: &mut Failures,
    tag: &str,
    clauses: &[Vec<i32>],
    nvars: u32,
    assumps: &[i32],
    ans: &Answer,
    oracle_sat: Option<bool>,
) {
    match ans {
        Answer::Sat(model) => {
            let cnf = Cnf {
                nvars,
                clauses: clauses.to_vec(),
            };
            if let Some(i) = cnf.satisfied_by(model) {
                f.fail(format!("{tag}: model violates clause {i} {:?}", clauses[i]));
            }
            if let Some(&a) = assumps
                .iter()
                .find(|&&a| model[(a.unsigned_abs() - 1) as usize] != (a > 0))
            {
                f.fail(format!("{tag}: model violates assumption {a}"));
            }
            if oracle_sat == Some(false) {
                f.fail(format!("{tag}: SAT but brute force says UNSAT"));
            }
        }
        Answer::Unsat(core) => {
            if oracle_sat == Some(true) {
                f.fail(format!("{tag}: UNSAT but brute force found a model"));
            }
            if let Some(l) = core.iter().find(|l| !assumps.contains(l)) {
                f.fail(format!(
                    "{tag}: core literal {l} is not an assumption {assumps:?}"
                ));
            }
            if nvars <= 20 {
                let mut with_core = clauses.to_vec();
                with_core.extend(core.iter().map(|&l| vec![l]));
                if brute_force(nvars, &with_core, &|_| true).is_some() {
                    f.fail(format!("{tag}: clauses plus core {core:?} are satisfiable"));
                }
            }
        }
        Answer::Unknown => f.fail(format!("{tag}: UNKNOWN without a budget")),
    }
}

fn oracle(nvars: u32, clauses: &[Vec<i32>], assumps: &[i32]) -> bool {
    let mut all = clauses.to_vec();
    all.extend(assumps.iter().map(|&l| vec![l]));
    brute_force(nvars, &all, &|_| true).is_some()
}

fn random_assumps(rng: &mut Rng, nvars: u32) -> Vec<i32> {
    (0..rng.range(0, 5)).map(|_| rng.lit(nvars)).collect()
}

/// Small random instances, every answer checked by brute force.
fn soundness(f: &mut Failures, seed: u64) {
    let mut rng = Rng::new(seed);
    let nvars = rng.range(1, 18) as u32;
    let cnf = if rng.chance(2, 3) {
        let k = rng.range(2, 4) as usize;
        let ratio = [1.5, 4.26, 9.0][k - 2] * (0.8 + rng.below(40) as f64 / 100.0);
        Cnf::random_ksat(&mut rng, nvars.max(k as u32), k, ratio)
    } else {
        Cnf::random_messy(&mut rng, nvars)
    };
    let o = opts(Some(&mut rng));
    let (mut s, vars) = new_solver(cnf.nvars, o, ProofCb::default());
    load(&mut s, &vars, &cnf);
    for round in 0..3 {
        let assumps = if round == 0 {
            Vec::new()
        } else {
            random_assumps(&mut rng, cnf.nvars)
        };
        let ans = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, &assumps);
        let expect = oracle(cnf.nvars, &cnf.clauses, &assumps);
        check_answer(
            f,
            &format!("soundness seed {seed} round {round}"),
            &cnf.clauses,
            cnf.nvars,
            &assumps,
            &ans,
            Some(expect),
        );
    }
}

/// Brute force up to 18 variables; above that, certificates: a SAT model is checked against
/// every clause, and an UNSAT core is re-solved alone on a fresh solver whose UNSAT answer
/// must come with a DRAT proof drat-trim verifies.
fn check_any(
    f: &mut Failures,
    tag: &str,
    clauses: &[Vec<i32>],
    nvars: u32,
    assumps: &[i32],
    ans: &Answer,
) {
    if nvars <= 18 {
        return check_answer(
            f,
            tag,
            clauses,
            nvars,
            assumps,
            ans,
            Some(oracle(nvars, clauses, assumps)),
        );
    }
    check_answer(f, tag, clauses, nvars, assumps, ans, None);
    if let Answer::Unsat(core) = ans {
        let mut with_core = clauses.to_vec();
        with_core.extend(core.iter().map(|&l| vec![l]));
        let cnf = Cnf {
            nvars,
            clauses: with_core,
        };
        if let (Answer::Sat(_), _) = check_with_proof(f, &format!("{tag} core"), &cnf, opts(None)) {
            f.fail(format!(
                "{tag}: UNSAT, but the clauses plus core {core:?} have a checked model"
            ));
        }
    }
}

fn drat_trim() -> PathBuf {
    PathBuf::from(std::env::var("DRAT_TRIM").expect("set DRAT_TRIM to a drat-trim binary"))
}

fn tmp_dir() -> PathBuf {
    let d = std::env::var("STRESS_TMP").map_or_else(|_| std::env::temp_dir(), PathBuf::from);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Solves `cnf` with proof recording; checks SAT models directly and UNSAT proofs with drat-trim.
fn check_with_proof(f: &mut Failures, tag: &str, cnf: &Cnf, o: SolverOpts) -> (Answer, f64) {
    let cb = ProofCb {
        record: true,
        ..ProofCb::default()
    };
    let proof = cb.proof.clone();
    let (mut s, vars) = new_solver(cnf.nvars, o, cb);
    load(&mut s, &vars, cnf);
    let start = Instant::now();
    let ans = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, &[]);
    let secs = start.elapsed().as_secs_f64();
    match &ans {
        Answer::Sat(_) => check_answer(f, tag, &cnf.clauses, cnf.nvars, &[], &ans, None),
        Answer::Unsat(_) => {
            let dir = tmp_dir();
            // The process id keeps runs that share the directory off each other's files.
            let name: String = format!("{tag} {}", std::process::id())
                .chars()
                .map(|c| if c.is_alphanumeric() { c } else { '_' })
                .collect();
            let (cnf_path, proof_path) = (
                dir.join(format!("{name}.cnf")),
                dir.join(format!("{name}.drat")),
            );
            std::fs::write(&cnf_path, cnf.dimacs()).unwrap();
            // The final empty clause: the solver derives it at level 0 without reporting it.
            let mut text = proof.borrow().clone();
            text.push_str("0\n");
            std::fs::write(&proof_path, text).unwrap();
            let out = Command::new(drat_trim())
                .arg(&cnf_path)
                .arg(&proof_path)
                .args(["-t", "600"])
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            if stdout.lines().any(|l| l.trim() == "s VERIFIED") {
                let _ = std::fs::remove_file(&cnf_path);
                let _ = std::fs::remove_file(&proof_path);
            } else {
                let tail: String = stdout.lines().rev().take(5).collect::<Vec<_>>().join(" | ");
                f.fail(format!(
                    "{tag}: DRAT proof not verified ({tail}); kept {}",
                    proof_path.display()
                ));
            }
        }
        Answer::Unknown => f.fail(format!("{tag}: UNKNOWN without a budget")),
    }
    (ans, secs)
}

/// Mid-size random 3-SAT near the threshold: models checked, UNSAT proofs checked by drat-trim.
fn drat(f: &mut Failures, seed: u64) {
    let mut rng = Rng::new(seed);
    let nvars = rng.range(40, 180) as u32;
    let ratio = 4.0 + rng.below(60) as f64 / 100.0;
    let cnf = Cnf::random_ksat(&mut rng, nvars, 3, ratio);
    let o = opts(Some(&mut rng));
    let (ans, secs) = check_with_proof(f, &format!("drat seed {seed}"), &cnf, o);
    if secs > 2.0 {
        eprintln!(
            "drat seed {seed}: n={nvars} {:.2}s {}",
            secs,
            if matches!(ans, Answer::Sat(_)) {
                "sat"
            } else {
                "unsat"
            }
        );
    }
}

/// Every `.cnf` under the given directory, solved with default options and checked.
fn files(f: &mut Failures, dir: &Path) {
    let mut paths: Vec<PathBuf> = walk(dir)
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "cnf"))
        .collect();
    paths.sort();
    for p in paths {
        let cnf = Cnf::parse(&std::fs::read_to_string(&p).unwrap());
        let tag = format!("file {}", p.display());
        let (ans, secs) = check_with_proof(f, &tag, &cnf, opts(None));
        println!(
            "{tag}: {} in {secs:.3}s",
            match ans {
                Answer::Sat(_) => "SAT",
                Answer::Unsat(_) => "UNSAT",
                Answer::Unknown => "UNKNOWN",
            }
        );
    }
}

fn walk(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            out.extend(walk(&p));
        } else {
            out.push(p);
        }
    }
    out
}

#[derive(Clone, Debug)]
enum Op {
    NewVar,
    Add(Vec<i32>),
    Solve(Vec<i32>),
    Push,
    Pop {
        keep_lits: bool,
    },
    /// Solve on a clone and on the original; both must agree, with each other and the oracle.
    Clone(Vec<i32>),
}

/// Small traces (at most 16 variables) are checked by brute force; large ones start from a
/// near-threshold random 3-SAT batch and are checked by certificates.
fn gen_trace(rng: &mut Rng, large: bool) -> (u32, Vec<Op>) {
    let nvars0 = if large {
        rng.range(40, 150)
    } else {
        rng.range(4, 10)
    } as u32;
    let max_vars = if large { 200 } else { 16 };
    let mut nvars = nvars0;
    let mut stack: Vec<u32> = Vec::new();
    let mut ops = Vec::new();
    if large {
        let ratio = 3.4 + rng.below(80) as f64 / 100.0;
        ops.extend(
            Cnf::random_ksat(rng, nvars, 3, ratio)
                .clauses
                .into_iter()
                .map(Op::Add),
        );
    }
    let assumps = |rng: &mut Rng, nvars: u32| -> Vec<i32> {
        let n = if large {
            rng.range(0, 8)
        } else {
            rng.range(0, 4)
        };
        (0..n).map(|_| rng.lit(nvars)).collect()
    };
    for _ in 0..rng.range(20, 150) {
        match rng.below(100) {
            0..=44 => {
                if nvars < max_vars && rng.chance(1, 6) {
                    ops.push(Op::NewVar);
                    nvars += 1;
                }
                // Mostly 3-literal clauses, so traces stay satisfiable long enough to search.
                let len = if rng.chance(1, 12) {
                    1
                } else {
                    rng.range(2, 4) as usize
                };
                ops.push(Op::Add((0..len).map(|_| rng.lit(nvars)).collect()));
            }
            45..=74 => ops.push(Op::Solve(assumps(rng, nvars))),
            75..=84 => {
                stack.push(nvars);
                ops.push(Op::Push);
            }
            85..=94 => {
                if let Some(nv) = stack.pop() {
                    let keep_lits = rng.chance(1, 2);
                    if !keep_lits {
                        nvars = nv;
                    }
                    ops.push(Op::Pop { keep_lits });
                }
            }
            _ => ops.push(Op::Clone(assumps(rng, nvars))),
        }
    }
    (nvars0, ops)
}

/// Replays a trace, checking every solve; returns the first failure. Ops that don't fit the
/// current state (a literal over a dropped variable, a pop with nothing pushed) are skipped, so
/// any subsequence of a trace is a valid trace. A panic is a failure, so it is shrunk too.
fn replay(o: &SolverOpts, seed: u64, nvars0: u32, ops: &[Op]) -> Option<String> {
    catch(|| replay_ops(o, seed, nvars0, ops)).unwrap_or_else(Some)
}

fn replay_ops(o: &SolverOpts, seed: u64, nvars0: u32, ops: &[Op]) -> Option<String> {
    let mut nvars = nvars0;
    let (mut s, mut vars) = new_solver(nvars, o.clone(), ProofCb::default());
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut stack: Vec<(CheckPoint, usize, u32)> = Vec::new();
    let fits = |ls: &[i32], nvars: u32| ls.iter().all(|l| l.unsigned_abs() <= nvars);
    for (step, op) in ops.iter().enumerate() {
        let mut f = Failures(Vec::new());
        let tag = format!("incremental seed {seed} step {step}");
        match op {
            Op::NewVar => {
                if nvars < 200 {
                    vars.push(s.new_var_default());
                    nvars += 1;
                    if vars.last().unwrap().idx() + 1 != nvars {
                        return Some(format!(
                            "{tag}: new variable numbered {}",
                            vars.last().unwrap().idx() + 1
                        ));
                    }
                }
            }
            Op::Add(c) if fits(c, nvars) => {
                s.add_clause(c.iter().map(|&l| to_lit(&vars, l)));
                clauses.push(c.clone());
            }
            Op::Solve(a) if fits(a, nvars) => {
                let ans = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, a);
                check_any(&mut f, &tag, &clauses, nvars, a, &ans);
            }
            Op::Push => stack.push((s.checkpoint(), clauses.len(), nvars)),
            Op::Pop { keep_lits } => {
                if let Some((cp, n, nv)) = stack.pop() {
                    if *keep_lits {
                        s.restore_checkpoint_keep_lits(cp);
                    } else {
                        s.restore_checkpoint(cp);
                        nvars = nv;
                        vars.truncate(nv as usize);
                    }
                    clauses.truncate(n);
                }
            }
            Op::Clone(a) if fits(a, nvars) => {
                let mut orig = s.clone();
                let x = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, a);
                let y = solve(&mut orig, &mut platsat::EmptyTheory::new(), &vars, a);
                if x != y || counters(&s) != counters(&orig) {
                    f.0.push(format!("{tag}: clone diverged: {x:?} vs {y:?}"));
                }
                check_any(&mut f, &tag, &clauses, nvars, a, &x);
            }
            Op::Add(_) | Op::Solve(_) | Op::Clone(_) => {}
        }
        if let Some(msg) = f.0.into_iter().next() {
            return Some(msg);
        }
    }
    None
}

/// Drops ops one at a time while the trace still fails, until no single op can go.
fn shrink(o: &SolverOpts, seed: u64, nvars0: u32, mut ops: Vec<Op>) -> Vec<Op> {
    loop {
        let mut progress = false;
        let mut i = 0;
        while i < ops.len() {
            let mut fewer = ops.clone();
            fewer.remove(i);
            if replay(o, seed, nvars0, &fewer).is_some() {
                ops = fewer;
                progress = true;
            } else {
                i += 1;
            }
        }
        if !progress {
            return ops;
        }
    }
}

/// Random traces of adds, solves under assumptions, checkpoints, restores and clones, each
/// solve checked by brute force on the clause set live at that point. Failures are shrunk.
fn incremental(f: &mut Failures, seed: u64) {
    incremental_with(f, seed, false)
}

fn incremental_large(f: &mut Failures, seed: u64) {
    incremental_with(f, seed, true)
}

fn incremental_with(f: &mut Failures, seed: u64, large: bool) {
    let mut rng = Rng::new(seed);
    let o = opts(Some(&mut rng));
    let (nvars0, ops) = gen_trace(&mut rng, large);
    QUIET.store(true, std::sync::atomic::Ordering::Relaxed);
    let failure = replay(&o, seed, nvars0, &ops);
    QUIET.store(false, std::sync::atomic::Ordering::Relaxed);
    if let Some(msg) = failure {
        QUIET.store(true, std::sync::atomic::Ordering::Relaxed);
        let small = shrink(&o, seed, nvars0, ops);
        let again = replay(&o, seed, nvars0, &small).unwrap_or_default();
        QUIET.store(false, std::sync::atomic::Ordering::Relaxed);
        f.fail(format!("incremental seed {seed}: {msg}\n  shrunk ({} vars at start): {small:?}\n  shrunk failure: {again}", nvars0));
    }
}

/// The same query on fresh solvers, on clones of an unsolved solver, and on another thread
/// gives the same answer, model, core and counters.
fn determinism(f: &mut Failures, seed: u64) {
    let mut rng = Rng::new(seed);
    let nvars = rng.range(20, 120) as u32;
    let ratio = 3.8 + rng.below(80) as f64 / 100.0;
    let cnf = Cnf::random_ksat(&mut rng, nvars, 3, ratio);
    let assumps = random_assumps(&mut rng, nvars);
    let o = opts(Some(&mut rng));
    let run = |cnf: &Cnf, o: SolverOpts, assumps: &[i32]| {
        let (mut s, vars) = new_solver(cnf.nvars, o, ProofCb::default());
        load(&mut s, &vars, cnf);
        let a = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, assumps);
        (a, counters(&s))
    };
    let first = run(&cnf, o.clone(), &assumps);
    let second = run(&cnf, o.clone(), &assumps);
    let (cnf2, o2, as2) = (cnf.clone(), o.clone(), assumps.clone());
    let threaded = std::thread::spawn(move || {
        let (mut s, vars) = new_solver(cnf2.nvars, o2, ProofCb::default());
        load(&mut s, &vars, &cnf2);
        let a = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, &as2);
        (a, counters(&s))
    })
    .join()
    .unwrap();
    let (mut base, vars) = new_solver(cnf.nvars, o, ProofCb::default());
    load(&mut base, &vars, &cnf);
    let mut cl = base.clone();
    let cloned = (
        solve(&mut cl, &mut platsat::EmptyTheory::new(), &vars, &assumps),
        counters(&cl),
    );
    for (name, other) in [
        ("second", &second),
        ("thread", &threaded),
        ("clone", &cloned),
    ] {
        if &first != other {
            f.fail(format!(
                "determinism seed {seed}: {name} differs: {:?} vs {:?}",
                first.1, other.1
            ));
        }
    }
    check_answer(
        f,
        &format!("determinism seed {seed}"),
        &cnf.clauses,
        nvars,
        &assumps,
        &first.0,
        None,
    );
}

// ---------- a cardinality theory with lazy explanations ----------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    /// Propagates and raises conflicts in `partial_check`.
    Eager,
    /// Raises conflicts only in `final_check`.
    Lazy,
    /// In `final_check`, adds the violated constraint as a lemma instead of raising a conflict.
    Lemma,
}

/// `at most k of lits are true`, for each constraint.
struct Card {
    cons: Vec<(Vec<Lit>, usize)>,
    mode: Mode,
    levels: usize,
    expl: HashMap<Lit, (Vec<Lit>, u8)>,
    buf: Vec<Lit>,
    errors: Vec<String>,
}

impl Card {
    fn check(&mut self, acts: &mut TheoryArg, final_: bool) {
        if self.levels != acts.decision_level() as usize {
            self.errors.push(format!(
                "theory has {} levels at decision level {}",
                self.levels,
                acts.decision_level()
            ));
        }
        for (ci, (lits, k)) in self.cons.iter().enumerate() {
            let trues: Vec<Lit> = lits
                .iter()
                .copied()
                .filter(|&l| acts.value_lit(l) == lbool::TRUE)
                .collect();
            if trues.len() > *k {
                let clause: Vec<Lit> = trues[..=*k].iter().map(|&l| !l).collect();
                if final_ && self.mode == Mode::Lemma {
                    acts.add_theory_lemma(clause.iter().copied());
                } else {
                    acts.raise_conflict(&clause, false);
                }
                return;
            }
            if self.mode == Mode::Eager && !final_ && trues.len() == *k {
                for &l in lits {
                    if acts.value_lit(l) == lbool::UNDEF {
                        let marker = (ci % 251) as u8;
                        self.expl.insert(!l, (trues.clone(), marker));
                        if !acts.propagate_with_marker(!l, marker) {
                            return;
                        }
                    }
                }
            }
        }
    }
}

impl Theory for Card {
    fn final_check(&mut self, acts: &mut TheoryArg) {
        if acts.model().len()
            != acts
                .model()
                .iter()
                .map(|l| l.var())
                .collect::<std::collections::HashSet<_>>()
                .len()
        {
            let trail: Vec<i64> = acts.model().iter().map(|&l| dimacs_lit(l)).collect();
            self.errors.push(format!(
                "final model repeats a variable: trail {trail:?} at level {}",
                acts.decision_level()
            ));
        }
        self.check(acts, true)
    }
    fn partial_check(&mut self, acts: &mut TheoryArg) {
        if self.mode == Mode::Eager {
            self.check(acts, false)
        }
    }
    fn create_level(&mut self) {
        self.levels += 1
    }
    fn pop_levels(&mut self, n: usize) {
        if n > self.levels {
            self.errors
                .push(format!("pop {n} of {} levels", self.levels));
        }
        self.levels -= n.min(self.levels)
    }
    fn n_levels(&self) -> usize {
        self.levels
    }
    fn explain_propagation_clause<'a>(
        &'a mut self,
        p: Lit,
        _st: &'a mut ExplainTheoryArg,
        marker: u8,
    ) -> &'a [Lit] {
        self.buf.clear();
        self.buf.push(p);
        match self.expl.get(&p) {
            Some((trues, m)) => {
                if *m != marker {
                    self.errors.push(format!(
                        "explanation for {p:?} asked with marker {marker}, propagated with {m}"
                    ));
                }
                self.buf.extend(trues.iter().map(|&l| !l));
            }
            None => self
                .errors
                .push(format!("explanation asked for {p:?}, never propagated")),
        }
        &self.buf
    }
    fn on_final_lit_explanation(&mut self, _lit: Lit, _reason: ClauseRef) {}
}

fn theory(f: &mut Failures, seed: u64) {
    let mut rng = Rng::new(seed);
    let nvars = rng.range(3, 16) as u32;
    let ratio = 1.0 + rng.below(300) as f64 / 100.0;
    let cnf = Cnf::random_ksat(&mut rng, nvars, 3.min(nvars as usize), ratio);
    // Drawn even when THEORY_MODE overrides it, so a seed gives the same instance either way.
    let drawn = [Mode::Eager, Mode::Lazy, Mode::Lemma][rng.below(3) as usize];
    let mode = match std::env::var("THEORY_MODE").as_deref() {
        Ok("eager") => Mode::Eager,
        Ok("lazy") => Mode::Lazy,
        Ok("lemma") => Mode::Lemma,
        _ => drawn,
    };
    let o = opts(Some(&mut rng));
    let (mut s, vars) = new_solver(nvars, o, ProofCb::default());
    load(&mut s, &vars, &cnf);
    let ncons = rng.range(1, 6);
    let mut raw: Vec<(Vec<i32>, usize)> = Vec::new();
    for _ in 0..ncons {
        let width = rng.range(2, u64::from(nvars)) as usize;
        let mut ls: Vec<i32> = Vec::new();
        while ls.len() < width {
            let l = rng.lit(nvars);
            if !ls.iter().any(|x| x.abs() == l.abs()) {
                ls.push(l);
            }
        }
        let k = rng.range(0, width as u64 - 1) as usize;
        raw.push((ls, k));
    }
    let mut th = Card {
        cons: raw
            .iter()
            .map(|(ls, k)| (ls.iter().map(|&l| to_lit(&vars, l)).collect(), *k))
            .collect(),
        mode,
        levels: 0,
        expl: HashMap::new(),
        buf: Vec::new(),
        errors: Vec::new(),
    };
    let holds = |m: u32| {
        raw.iter().all(|(ls, k)| {
            ls.iter()
                .filter(|&&l| (m >> (l.unsigned_abs() - 1) & 1 == 1) == (l > 0))
                .count()
                <= *k
        })
    };
    for round in 0..3 {
        let tag = format!("theory seed {seed} {mode:?} round {round}");
        let assumps = if round == 0 {
            Vec::new()
        } else {
            random_assumps(&mut rng, nvars)
        };
        let ans = solve(&mut s, &mut th, &vars, &assumps);
        let mut all = cnf.clauses.clone();
        all.extend(assumps.iter().map(|&l| vec![l]));
        let expect = brute_force(nvars, &all, &holds).is_some();
        match &ans {
            Answer::Sat(model) => {
                let m = model
                    .iter()
                    .enumerate()
                    .fold(0u32, |m, (i, &b)| m | (u32::from(b) << i));
                if !holds(m) {
                    f.fail(format!(
                        "{tag}: model violates a cardinality constraint {raw:?}"
                    ));
                }
                check_answer(f, &tag, &cnf.clauses, nvars, &assumps, &ans, Some(expect));
            }
            Answer::Unsat(core) => {
                if expect {
                    f.fail(format!("{tag}: UNSAT but brute force found a model"));
                }
                if let Some(l) = core.iter().find(|l| !assumps.contains(l)) {
                    f.fail(format!("{tag}: core literal {l} is not an assumption"));
                }
                let mut with_core = cnf.clauses.clone();
                with_core.extend(core.iter().map(|&l| vec![l]));
                if brute_force(nvars, &with_core, &holds).is_some() {
                    f.fail(format!(
                        "{tag}: clauses, cardinality and core {core:?} are satisfiable"
                    ));
                }
            }
            Answer::Unknown => f.fail(format!("{tag}: UNKNOWN")),
        }
        for e in th.errors.drain(..) {
            f.fail(format!("{tag}: {e}"));
        }
    }
}

/// A stop request returns UNKNOWN, and the solver then answers correctly once allowed to run.
fn stop(f: &mut Failures, seed: u64) {
    let mut rng = Rng::new(seed);
    let nvars = rng.range(60, 140) as u32;
    let cnf = Cnf::random_ksat(&mut rng, nvars, 3, 4.26);
    let o = opts(Some(&mut rng));
    let limit = rng.range(0, 50);
    let cb = ProofCb {
        stop_after: Some(limit),
        ..ProofCb::default()
    };
    let (mut s, vars) = new_solver(nvars, o.clone(), cb);
    load(&mut s, &vars, &cnf);
    let first = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, &[]);
    let (polls, first_conflicts) = (s.cb().stop_calls.get(), s.num_conflicts());
    s.cb_mut().stop_after = None;
    let second = solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, &[]);
    let (mut fresh, fvars) = new_solver(nvars, o, ProofCb::default());
    load(&mut fresh, &fvars, &cnf);
    let reference = solve(&mut fresh, &mut platsat::EmptyTheory::new(), &fvars, &[]);
    let tag = format!("stop seed {seed}");
    // The solver must poll, and the first poll past the limit must end the solve.
    if polls == 0 && first_conflicts > 0 {
        f.fail(format!("{tag}: stop() was never polled"));
    }
    if matches!(first, Answer::Unknown) != (polls > limit) {
        f.fail(format!(
            "{tag}: answered {first:?} after {polls} polls with a limit of {limit}"
        ));
    }
    if !matches!(first, Answer::Unknown)
        && std::mem::discriminant(&first) != std::mem::discriminant(&reference)
    {
        f.fail(format!(
            "{tag}: stopped run answered {first:?}, reference {reference:?}"
        ));
    }
    if std::mem::discriminant(&second) != std::mem::discriminant(&reference) {
        f.fail(format!("{tag}: resumed run disagrees with a fresh solve"));
    }
    check_answer(f, &tag, &cnf.clauses, nvars, &[], &second, None);
}

/// Hand-written corner cases.
fn edge(f: &mut Failures) {
    let th = &mut platsat::EmptyTheory::new();
    // No variables, no clauses.
    let (mut s, vars) = new_solver(0, opts(None), ProofCb::default());
    if solve(&mut s, th, &vars, &[]) != Answer::Sat(Vec::new()) {
        f.fail("edge: empty formula is not SAT".into());
    }
    // The empty clause.
    let (mut s, vars) = new_solver(1, opts(None), ProofCb::default());
    s.add_clause([]);
    if !matches!(solve(&mut s, th, &vars, &[]), Answer::Unsat(_)) {
        f.fail("edge: empty clause is not UNSAT".into());
    }
    // Contradictory assumptions: the core holds both.
    let (mut s, vars) = new_solver(2, opts(None), ProofCb::default());
    match solve(&mut s, th, &vars, &[1, 2, -1]) {
        Answer::Unsat(core) if core.contains(&1) && core.contains(&-1) && !core.contains(&2) => {}
        other => f.fail(format!("edge: contradictory assumptions gave {other:?}")),
    }
    // The public `solve_limited_th_full` path: its core must hold both conflicting assumptions.
    let (mut s, vars) = new_solver(3, opts(None), ProofCb::default());
    s.add_clause([to_lit(&vars, -1), to_lit(&vars, -2)]);
    let lits = [to_lit(&vars, 3), to_lit(&vars, 1), to_lit(&vars, 2)];
    if let platsat::interface::SolveResult::Unsat(mut core) = s.solve_limited_th_full(th, &lits) {
        let mut got: Vec<i64> = core.unsat_core().map(dimacs_lit).collect();
        got.sort_unstable();
        if got != [-2, -1] {
            f.fail(format!(
                "edge: solve_limited_th_full core is {got:?}, want the clause [-2, -1]"
            ));
        }
    } else {
        f.fail("edge: solve_limited_th_full is not UNSAT".into());
    }
    // An assumption false at level 0.
    let (mut s, vars) = new_solver(2, opts(None), ProofCb::default());
    s.add_clause([to_lit(&vars, -1)]);
    match solve(&mut s, th, &vars, &[2, 1]) {
        Answer::Unsat(core) if core == vec![1] => {}
        other => f.fail(format!("edge: assumption false at level 0 gave {other:?}")),
    }
    // The solver stays usable after an UNSAT under assumptions.
    if !matches!(solve(&mut s, th, &vars, &[2]), Answer::Sat(_)) {
        f.fail("edge: no SAT after an UNSAT under assumptions".into());
    }
    // Duplicate and tautological literals.
    let (mut s, vars) = new_solver(2, opts(None), ProofCb::default());
    s.add_clause([to_lit(&vars, 1), to_lit(&vars, 1), to_lit(&vars, -1)]);
    s.add_clause([to_lit(&vars, 2), to_lit(&vars, 2)]);
    match solve(&mut s, th, &vars, &[-2]) {
        Answer::Unsat(core) if core == vec![-2] => {}
        other => f.fail(format!("edge: duplicate literals gave {other:?}")),
    }
    // A checkpoint taken in the UNSAT state, then restored to before it.
    let (mut s, vars) = new_solver(1, opts(None), ProofCb::default());
    let cp = s.checkpoint();
    s.add_clause([to_lit(&vars, 1)]);
    s.add_clause([to_lit(&vars, -1)]);
    let unsat_cp = s.checkpoint();
    s.restore_checkpoint(unsat_cp);
    if !matches!(solve(&mut s, th, &vars, &[]), Answer::Unsat(_)) {
        f.fail("edge: restoring an UNSAT checkpoint lost the conflict".into());
    }
    s.restore_checkpoint(cp);
    if !matches!(solve(&mut s, th, &vars, &[]), Answer::Sat(_)) {
        f.fail("edge: restoring to before the conflict is not SAT".into());
    }
}

/// Cost of a fresh solver per small query, the pattern of one branch check.
fn bench() {
    for &(nvars, nclauses) in &[(0u32, 0usize), (10, 40), (50, 200), (200, 800)] {
        let mut rng = Rng::new(7);
        let cnf = Cnf::random_ksat(
            &mut rng,
            nvars.max(3),
            3,
            nclauses as f64 / f64::from(nvars.max(3)),
        );
        let iters = 20_000;
        let start = Instant::now();
        let mut sat = 0;
        for _ in 0..iters {
            let (mut s, vars) = new_solver(cnf.nvars, opts(None), ProofCb::default());
            load(&mut s, &vars, &cnf);
            if matches!(
                solve(&mut s, &mut platsat::EmptyTheory::new(), &vars, &[]),
                Answer::Sat(_)
            ) {
                sat += 1;
            }
        }
        let per = start.elapsed().as_secs_f64() / f64::from(iters) * 1e6;
        let start = Instant::now();
        for _ in 0..iters {
            std::hint::black_box(S::new(opts(None), ProofCb::default()));
        }
        let new_only = start.elapsed().as_secs_f64() / f64::from(iters) * 1e6;
        println!("vars {nvars:>4} clauses {nclauses:>4}: {per:8.2} µs per fresh solve ({sat} sat), {new_only:6.2} µs for Solver::new alone");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map_or("soundness", String::as_str);
    // `files` takes a directory where the other modes take seeds.
    let seed_arg = |i: usize, default: u64| -> u64 {
        if mode == "files" {
            return default;
        }
        args.get(i).map_or(default, |s| s.parse().unwrap())
    };
    let (first, count) = (seed_arg(2, 0), seed_arg(3, 1000));
    if matches!(mode, "drat" | "files" | "incremental-large") {
        // Missing, it would fail every seed that needs it.
        drat_trim();
    }
    let report_panic = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if !QUIET.load(std::sync::atomic::Ordering::Relaxed) {
            report_panic(info);
        }
    }));
    let mut f = Failures(Vec::new());
    let start = Instant::now();
    match mode {
        "edge" => edge(&mut f),
        "bench" => bench(),
        "files" => files(&mut f, Path::new(args.get(2).expect("files <dir>"))),
        _ => {
            let run: fn(&mut Failures, u64) = match mode {
                "soundness" => soundness,
                "drat" => drat,
                "incremental" => incremental,
                "incremental-large" => incremental_large,
                "determinism" => determinism,
                "theory" => theory,
                "stop" => stop,
                other => panic!("unknown mode {other}"),
            };
            for seed in first..first + count {
                if let Err(msg) = catch(|| run(&mut f, seed)) {
                    f.fail(format!("{mode} seed {seed}: {msg}"));
                }
            }
        }
    }
    let w: Vec<u64> = WORK
        .iter()
        .map(|x| x.load(std::sync::atomic::Ordering::Relaxed))
        .collect();
    println!(
        "{mode}: {} failures in {:.1}s ({} solves: {} sat, {} unsat; {} conflicts)",
        f.0.len(),
        start.elapsed().as_secs_f64(),
        w[0],
        w[1],
        w[2],
        w[3]
    );
    if !f.0.is_empty() {
        std::process::exit(1);
    }
}
