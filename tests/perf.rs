#![allow(clippy::result_large_err)]

//! Performance targets (spec §7). Thresholds are enforced only in release builds,
//! where CI runs them with `cargo test --release --test perf`. Debug timings are
//! printed for information only.

use std::time::{Duration, Instant};

use tpt_mathl_kernel::{Expr, KernelBuilder, ProofTerm, verify, verify_batch};

fn nat_numeral(n: usize) -> Expr {
    (0..n).fold(Expr::constant("Nat.zero"), |acc, _| {
        Expr::app(Expr::constant("Nat.succ"), acc)
    })
}

/// Candidate `k`: `refl (k) : Eq Nat k k`, with size growing in `k`.
/// Every candidate is valid, so the batch measures verification work.
fn candidate(k: usize) -> ProofTerm {
    let n = nat_numeral(k % 64);
    let goal = Expr::Eq {
        ty: Box::new(Expr::constant("Nat")),
        lhs: Box::new(n.clone()),
        rhs: Box::new(n.clone()),
    };
    ProofTerm::with_goal(
        goal,
        Expr::Refl {
            ty: Box::new(Expr::constant("Nat")),
            term: Box::new(n),
        },
    )
}

fn enforce(label: &str, elapsed: Duration, limit: Duration) {
    eprintln!("{label}: {elapsed:?} (target {limit:?})");
    if !cfg!(debug_assertions) {
        assert!(
            elapsed < limit,
            "{label} took {elapsed:?}, target is {limit:?}"
        );
    }
}

#[test]
fn cold_start_under_50ms() {
    // Proxy for cold start: build and freeze the standard declarations.
    // Process start is not measured here.
    let start = Instant::now();
    let kernel = KernelBuilder::new().freeze().unwrap();
    let elapsed = start.elapsed();
    drop(kernel);
    enforce(
        "freeze (cold start proxy)",
        elapsed,
        Duration::from_millis(50),
    );
}

#[test]
fn single_verify_under_1ms() {
    let kernel = KernelBuilder::new().freeze().unwrap();
    let term = candidate(8);
    verify(&kernel, &term).unwrap();
    // Average over many calls to reduce timer noise.
    let reps = 1000u32;
    let start = Instant::now();
    for _ in 0..reps {
        verify(&kernel, &term).unwrap();
    }
    let avg = start.elapsed() / reps;
    enforce("single verify (average)", avg, Duration::from_millis(1));
}

#[test]
fn batch_of_10000_under_5s_on_one_core() {
    let kernel = KernelBuilder::new().freeze().unwrap();
    let terms: Vec<ProofTerm> = (0..10_000).map(candidate).collect();
    let start = Instant::now();
    let results: Vec<_> = terms.iter().map(|t| verify(&kernel, t)).collect();
    let elapsed = start.elapsed();
    assert!(results.iter().all(|r| r.is_ok()));
    enforce(
        "verify 10,000 candidates, one thread",
        elapsed,
        Duration::from_secs(5),
    );
}

#[test]
fn parallel_batch_matches_sequential_results() {
    let kernel = KernelBuilder::new().freeze().unwrap();
    let terms: Vec<ProofTerm> = (0..2_000).map(candidate).collect();
    let parallel = verify_batch(&kernel, &terms);
    let sequential: Vec<_> = terms.iter().map(|t| verify(&kernel, t)).collect();
    assert_eq!(
        parallel, sequential,
        "batch results are deterministic and in input order"
    );
}

#[test]
fn batch_scales_with_threads() {
    // Spec §7: linear scaling to core count, no global locks. We measure the
    // speedup from one thread to the available cores, and enforce it in release.
    let kernel = KernelBuilder::new().freeze().unwrap();
    let terms: Vec<ProofTerm> = (0..10_000).map(candidate).collect();
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let time_with = |threads: usize| {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        pool.install(|| {
            let start = Instant::now();
            let out = verify_batch(&kernel, &terms);
            assert!(out.iter().all(|r| r.is_ok()));
            start.elapsed()
        })
    };
    let one = time_with(1);
    let many = time_with(cores.max(1));
    let speedup = one.as_secs_f64() / many.as_secs_f64();
    eprintln!("scaling: 1 thread {one:?}, {cores} threads {many:?}, speedup {speedup:.2}x");
    if !cfg!(debug_assertions) && cores >= 4 {
        assert!(
            speedup >= 2.0,
            "expected at least 2x speedup on {cores} cores, got {speedup:.2}x"
        );
    }
}
