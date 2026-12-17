# tpt-mathl-kernel — Todo

Source of truth: [spec.txt](spec.txt). Licence: MIT OR Apache-2.0. Maintainer: TPT Solutions.

## Decisions taken

- **Location:** standalone git repo in this folder, single crate `tpt-mathl-kernel`.
- **Dependencies:** `tpt-telos` as a git dependency. `tpt-mathl-core` as a local stub until the tpt-mathl workspace exists.
- **State:** frozen registry. Axioms are registered during setup, then frozen into an immutable `Kernel` value. `verify(&Kernel, term)` takes the kernel explicitly. This changes the spec §6 signatures, so update DESIGN.md.
- **Proof-term wire format:** serde + JSON.
- **Scope:** kernel work for Phases 1–5, plus Phase 5 hand-off items for downstream crates. Other repos' internal work is not tracked here.
- **Assumptions (not yet confirmed):** Rust stable, edition 2024, copyright line "TPT Solutions", CI on GitHub Actions.

---

## Phase 0 — Setup & Design

- [ ] Confirm the `tpt-telos` git remote URL and that its licence set is acceptable under spec §11.1
- [ ] Create GitHub repo `tpt-solutions/tpt-mathl-kernel`
- [ ] `git init` in this folder and add the remote
- [ ] Add `.gitignore` (`target/`, editor files)
- [ ] Add `LICENSE-MIT` and `LICENSE-APACHE`
- [ ] Create `Cargo.toml` with `license = "MIT OR Apache-2.0"`, edition, and rust-version
- [ ] Pin the toolchain and MSRV
- [ ] Add `deny.toml`: licence allowlist from spec §11.1, reject Apache-2.0-only crates, bans and advisories
- [ ] Add CI workflow (GitHub Actions): fmt, clippy, test, `cargo deny check`
- [ ] Write `DESIGN.md` from spec.txt, including the frozen-registry change to §6
- [ ] Open the DESIGN.md PR and merge it
- [ ] Create the local `tpt-mathl-core` stub crate with the IR types the kernel needs
- [ ] Add the `tpt-telos` git dependency and confirm it builds
- [ ] Pick a benchmark harness (must pass `deny.toml`)

## Phase 1 — Minimal Kernel (6–8 weeks)

Goal: a working verifier for a small fragment of the type theory.

- [ ] `ast` module: `Expr`, `Type`, `ProofTerm`, `Obligation`, `Span`
- [ ] `parser` module: serde + JSON proof-term parsing, with round-trip tests
- [ ] `typechecker`: Π-types and inductive types (no universes, no quotients)
- [ ] `normalizer`: β-reduction to WHNF
- [ ] `equality`: definitional equality via normalization
- [ ] Frozen `Kernel` type and axiom registry (`register_axiom`, `list_axioms`, freeze)
- [ ] `VerificationError` enum with spans (structured, no string diagnostics)
- [ ] `verify()` and `typecheck()` public API
- [ ] Basic `certificate` emitter (deterministic output)
- [ ] 10 unit tests: Nat induction, list append associativity, and others
- [ ] Known-bad proof tests (must be rejected)
- [ ] Exit: `cargo test` passes and a proof of `0 + n = n` verifies

## Phase 2 — Full Type Theory (8–12 weeks)

Goal: the complete minimal type theory.

- [ ] Universe hierarchy, 3 levels (Type₀, Type₁, Type₂)
- [ ] Quotient types
- [ ] Pattern matching
- [ ] Definitional equality via full normalization (β and ι)
- [ ] `verify_batch()` with rayon parallelism, results in input order
- [ ] `propose()` returning sub-obligations
- [ ] `suggest()` returning candidate proof terms
- [ ] Exit: matrix multiply associativity for bounded f64 verifies (tpt-math theorem)

## Phase 3 — Solver Integration (4–6 weeks)

Goal: QF_LRA subgoals discharged via tpt-telos.

- [ ] `solver_bridge` module
- [ ] Translate arithmetic obligations to Fourier-Motzkin format
- [ ] Certificate emission with solver trace
- [ ] Integration tests with `tpt-mathl-smt` (blocked until the tpt-mathl workspace exists)
- [ ] Exit: gradient descent step bound verifies end-to-end

## Phase 4 — Agent Integration (4–6 weeks)

Goal: tpt-telos agents drive the kernel.

- [ ] Kernel side of `StaticAgent` calling `propose()` (coordinate with tpt-telos)
- [ ] Kernel side of `LlmAgent` filling proof terms (coordinate with tpt-telos)
- [ ] Iterative loop: propose → fill → verify → refine
- [ ] Benchmark in CI: 10,000 candidate proofs in < 5 s
- [ ] Exit: an agent verifies a novel theorem end-to-end, not pre-registered

## Phase 5 — Domain Libraries (ongoing)

Goal: domain crates register their axioms with the kernel. Downstream work is tracked as hand-offs.

- [ ] Axiom registry API per domain
- [ ] `import_library()` for pre-verified libraries
- [ ] Hand-off: tpt-mathl-ml registers the L-smooth gradient descent axiom
- [ ] Hand-off: tpt-math, tpt-physics, tpt-gis adopt the kernel via tpt-mathl-ffi
- [ ] One-way tpt-lean extraction bridge: re-verify Lean proofs in the kernel
- [ ] Cross-validate a shared theorem corpus against tpt-lean (spec §13.1)

---

## Ongoing (all phases)

### Performance targets (spec §7)

- [ ] Single `verify()` < 1 ms
- [ ] `verify_batch(10,000)` < 5 s on one core, measured in CI
- [ ] Cold start < 50 ms
- [ ] Baseline memory < 100 MB
- [ ] Typical proof term < 10 KB
- [ ] Linear scaling with core count, no global locks

### Quality and policy

- [ ] Determinism tests: same input gives same output
- [ ] Known-bad proof corpus grows with each phase
- [ ] `cargo deny` runs on every PR
- [ ] Size budget check: kernel stays within ~5,000–10,000 lines
- [ ] Documentation: an engineer can read the whole codebase in a week (spec §15)
- [ ] Every new feature checked against "does the TPT stack need this?" (spec §13.4)
