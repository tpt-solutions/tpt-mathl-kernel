# tpt-mathl-kernel — Todo

Source of truth: [spec.txt](spec.txt). Licence: MIT OR Apache-2.0. Maintainer: TPT Solutions.
Design: [DESIGN.md](DESIGN.md). Items marked **blocked** or **not done** say why.

## Decisions taken

- **Location:** standalone git repo in this folder, single crate `tpt-mathl-kernel`.
- **Dependencies:** `tpt-telos` as a git dependency. `tpt-mathl-core` as a local stub until the tpt-mathl workspace exists.
- **State:** frozen registry. Axioms are registered during setup, then frozen into an immutable `Kernel` value. `verify(&Kernel, term)` takes the kernel explicitly. This changes the spec §6 signatures, so update DESIGN.md. (Done: see DESIGN.md §2.)
- **Proof-term wire format:** serde + JSON.
- **Scope:** kernel work for Phases 1–5, plus Phase 5 hand-off items for downstream crates. Other repos' internal work is not tracked here.
- **Arithmetic (decision 1):** the solver bridge is a separate trusted discharge step. Its trace attaches to the kernel result. Arithmetic is not part of the kernel's types.
- **Phase 2 exit (decision 2):** exact arithmetic. The exit is matrix multiplication associativity over ℕ. Reals are deferred.
- **Agent loop (decision 5, confirmed):** the propose → fill → verify → refine loop goes in `tpt-mathl-agent` (spec §10). It does not go in tpt-telos, and it is not in this repo.
- **tpt-telos pin (decision 4):** keep the `rev` pin. Bump only on purpose, with the full test suite and `cargo deny check` run on the bump, and the reason in the commit message.
- **First Phase 5 hand-off (decision 6):** the L-smooth gradient descent axiom goes to `tpt-mathl-ml`. It is the first contract this repo hands to a downstream crate. Not built in this repo.
- **tpt-lean bridge (decision 7):** deferred until a theorem needs it. The gradient exit is not met yet.
- **η, proof irrelevance, indexed families (decision 8):** not added. Each one waits for a theorem that needs it.
- **Line endings (decision 9):** `.gitattributes` sets `* text=auto eol=lf`.
- **Cargo.lock (decision 10):** committed. CI and the pinned toolchain need exact versions.
- **Remote (decision 3):** `origin` is `https://github.com/tpt-solutions/tpt-mathl-kernel`. It is in sync with `master`.
- **Assumptions (not yet confirmed):** Rust stable, edition 2024, copyright line "TPT Solutions", CI on GitHub Actions.

---

## Phase 0 — Setup & Design

- [x] Confirm the `tpt-telos` git remote URL and that its licence set is acceptable under spec §11.1 — URL taken from the workspace manifest (`github.com/tpt-solutions/tpt-telos`), licence MIT OR Apache-2.0. Please confirm the URL is the one you want.
- [ ] Create GitHub repo `tpt-solutions/tpt-mathl-kernel` — **not done:** outward-facing, needs your go-ahead.
- [ ] `git init` in this folder and add the remote — **partly done:** the repo exists. The remote waits on the repo above.
- [x] Add `.gitignore` (`target/`, editor files)
- [x] Add `LICENSE-MIT` and `LICENSE-APACHE`
- [x] Create `Cargo.toml` with `license = "MIT OR Apache-2.0"`, edition, and rust-version
- [x] Pin the toolchain and MSRV — Rust 1.97.1 in `rust-toolchain.toml`, MSRV 1.85 (CI-checked, not yet run on GitHub)
- [x] Add `deny.toml`: licence allowlist from spec §11.1, reject Apache-2.0-only crates, bans and advisories (`cargo deny check` passes)
- [x] Add CI workflow (GitHub Actions): fmt, clippy, test, `cargo deny check` (`.github/workflows/ci.yml`, not yet run on GitHub)
- [x] Write `DESIGN.md` from spec.txt, including the frozen-registry change to §6
- [ ] Open the DESIGN.md PR and merge it — **not done:** needs the remote above and your go-ahead.
- [x] Create the local `tpt-mathl-core` stub crate with the IR types the kernel needs (`crates/tpt-mathl-core`)
- [x] Add the `tpt-telos` git dependency and confirm it builds — `tpt-telos-ir` and `tpt-telos-verifier`, pinned to `rev = bfa9637`. Builds, and `cargo deny` passes.
- [x] Pick a benchmark harness (must pass `deny.toml`) — std timing tests in release mode, no extra crate

## Phase 1 — Minimal Kernel (6–8 weeks)

Goal: a working verifier for a small fragment of the type theory.

- [x] `ast` module: `Expr`, `Type`, `ProofTerm`, `Obligation`, `Span`
- [x] `parser` module: serde + JSON proof-term parsing, with round-trip tests
- [x] `typechecker`: Π-types and inductive types (no universes, no quotients)
- [x] `normalizer`: β-reduction to WHNF
- [x] `equality`: definitional equality via normalization
- [x] Frozen `Kernel` type and axiom registry (`register_axiom`, `list_axioms`, freeze)
- [x] `VerificationError` enum with spans (structured, no string diagnostics)
- [x] `verify()` and `typecheck()` public API
- [x] Basic `certificate` emitter (deterministic output)
- [x] 10 unit tests: Nat induction, list append associativity, and others (`tests/kernel.rs`, 32 tests in total)
- [x] Known-bad proof tests (must be rejected)
- [x] Exit: `cargo test` passes and a proof of `0 + n = n` verifies

## Phase 2 — Full Type Theory (8–12 weeks)

Goal: the complete minimal type theory.

- [x] Universe hierarchy, 3 levels (Type₀, Type₁, Type₂)
- [x] Quotient types
- [x] Pattern matching — compiled to recursors (`Nat.rec`, `List.rec`). The surface syntax belongs to an elaborator, which is a non-goal (spec §3.2).
- [x] Definitional equality via full normalization (β, δ and ι)
- [x] `verify_batch()` with rayon parallelism, results in input order
- [x] `propose()` returning sub-obligations
- [x] `suggest()` returning candidate proof terms
- [x] Exit (decision 2, revised): 2×2 matrix multiplication is associative over ℕ, for all twelve entries. The kernel checks every lemma at freeze (`tests/nat_ring.rs`, 2 tests). Exact arithmetic replaces f64.
- [ ] Reals and ordered-field axioms — **deferred** (decision 2, option a). Needed before any f64 or real-valued theorem.

## Phase 3 — Solver Integration (4–6 weeks)

Goal: QF_LRA subgoals discharged via tpt-telos.

- [x] `solver_bridge` module (`src/solver_bridge.rs`). It is a separate trusted discharge step, not part of the kernel's types (decision 1, DESIGN.md §14).
- [x] Translate arithmetic obligations to Fourier-Motzkin format — translates `LogicalExpr` to `tpt-telos-ir` `Linear`/`Constraint`, with exact rational scaling. The solver runs Fourier–Motzkin.
- [x] Certificate emission with solver trace — `SolverCertificate` lists every constraint the solver saw. It is not part of the kernel's `Certificate`. `attest::verify_attested` returns both together (decision 1, 3 tests in `tests/attest.rs`).
- [ ] Integration tests with `tpt-mathl-smt` — **blocked:** that crate does not exist. The bridge is tested against `tpt-telos-verifier` directly (8 tests).
- [ ] Exit: gradient descent step bound verifies end-to-end — **not met:** a rational step bound is proved at the arithmetic level, but the kernel has no reals, and no gradient-descent contract exists yet.

## Phase 4 — Agent Integration (4–6 weeks)

Goal: tpt-telos agents drive the kernel.

- [ ] Kernel side of `StaticAgent` calling `propose()` (coordinate with tpt-telos) — **blocked:** agents live in tpt-telos.
- [ ] Kernel side of `LlmAgent` filling proof terms (coordinate with tpt-telos) — **blocked:** same.
- [ ] Iterative loop: propose → fill → verify → refine — **blocked:** the kernel pieces exist, but the loop lives in `tpt-mathl-agent` (decision 5), which is not in this repo.
- [x] Benchmark in CI: 10,000 candidate proofs in < 5 s (`tests/perf.rs`, measured ~1.1–1.4 s in release; CI job added)
- [ ] Exit: an agent verifies a novel theorem end-to-end, not pre-registered — **blocked:** same as above.

## Phase 5 — Domain Libraries (ongoing)

Goal: domain crates register their axioms with the kernel. Downstream work is tracked as hand-offs.

- [x] Axiom registry API per domain (`Axiom.domain`, `axioms_in_domain`, `set_domain_limit`)
- [x] `import_library()` for pre-verified libraries (checked at freeze)
- [ ] Hand-off: tpt-mathl-ml registers the L-smooth gradient descent axiom — **out of scope here:** lives in tpt-mathl-ml.
- [ ] Hand-off: tpt-math, tpt-physics, tpt-gis adopt the kernel via tpt-mathl-ffi — **out of scope here:** other repos.
- [ ] One-way tpt-lean extraction bridge: re-verify Lean proofs in the kernel — **not started.**
- [ ] Cross-validate a shared theorem corpus against tpt-lean (spec §13.1) — **blocked:** needs tpt-lean.

---

## Ongoing (all phases)

### Performance targets (spec §7)

- [x] Single `verify()` < 1 ms (~33 µs measured)
- [x] `verify_batch(10,000)` < 5 s on one core, measured in CI (~1.1–1.4 s measured)
- [x] Cold start < 50 ms (freeze proxy, ~15 µs; process start is not measured)
- [ ] Baseline memory < 100 MB — **not measured yet.**
- [x] Typical proof term < 10 KB (the `0 + n = n` proof is about 1.7 KB of JSON)
- [ ] Linear scaling with core count, no global locks — **partly:** the batch reaches 2.2× at 8 threads on the 4-core development laptop. A pure-arithmetic loop reaches about 2.9× on the same machine, so most of the gap is hardware (SMT and turbo). The remaining ~1.3× is unprofiled. There are no global locks, and the verify path has no shared mutable state.

### Quality and policy

- [x] Determinism tests: same input gives same output (`certificates_are_deterministic`, `parallel_batch_matches_sequential_results`)
- [x] Known-bad proof corpus grows with each phase (17 known-bad tests so far)
- [x] `cargo deny` runs on every PR (CI job configured; not yet run on GitHub)
- [x] Size budget check: kernel stays within ~5,000–10,000 lines (about 2,000 lines of source in `src/`)
- [ ] Documentation: an engineer can read the whole codebase in a week (spec §15) — **judgment call:** `DESIGN.md` exists, but the readability target is not yet checked by someone new to the code.
- [ ] Every new feature checked against "does the TPT stack need this?" (spec §13.4) — **policy, applied per feature.**
