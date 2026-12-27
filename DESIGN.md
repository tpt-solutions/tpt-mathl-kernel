# DESIGN: tpt-mathl-kernel

Source of truth for requirements: [spec.txt](spec.txt). This document records how
the kernel is built, where it departs from the spec, and why. Changes to the design
go here, through a pull request.

Written for: engineers new to this codebase.

## 1. Status

| Phase | Status |
|---|---|
| 1. Minimal kernel | Implemented. Exit criterion met: `0 + n = n` verifies (`tests/kernel.rs`). |
| 2. Full type theory | Implemented except the exit theorem. Universes, quotients, recursor-based case analysis, `verify_batch`, `propose`, `suggest` are in place. The exit theorem is met over ℕ: 2×2 matrix multiplication is associative, for all twelve entries (`tests/nat_ring.rs`). The f64 version is out of scope (§14). |
| 3. Solver integration | Bridge implemented in `src/solver_bridge.rs`, over `tpt-telos-verifier` pinned at `bfa9637`. Discharges `LogicalExpr` linear-arithmetic obligations with an auditable trace. Kept as a separate trusted discharge step, not part of the kernel's types (§14). The exit theorem is blocked on reals and the gradient-descent contract. `tpt-mathl-smt` does not exist yet. |
| 4. Agent integration | Kernel side exists (`propose`, `verify`, `verify_batch`, and the 10k-candidate benchmark, which is met). The agents themselves live in `tpt-telos` and are not started here. |
| 5. Domain libraries | Registry and `import_library` are in place. Hand-offs to other repos are out of scope here. |

`todo.md` tracks the checklist.

## 2. The frozen registry (spec §6 change)

Spec §6 has free functions `register_axiom`, `list_axioms`, `import_library` and
`verify(term)`, all using global state. This design replaces them with a two-phase
model:

```rust
let mut b = KernelBuilder::new();          // setup: mutable, Nat preloaded
b.register_axiom(Axiom { .. });            // or register_definition / register_inductive
b.import_library(&lib)?;                   // Phase 5 hand-off
let kernel: Kernel = b.freeze()?;          // type-checks every declaration
verify(&kernel, &term)                     // pure, takes the kernel explicitly
```

- `freeze` checks every declaration. Axiom types must be types. Definitions must
  type-check and be acyclic. Inductives must be well-formed, universe-correct and
  strictly positive. Duplicate names and per-domain axiom limits are rejected here.
- A `Kernel` is immutable and `Sync`. Any number of threads can call `verify` on it.
- This is the reason `verify` takes `&Kernel`. The spec's "stateless" requirement
  (§3.1) holds: a `verify` call has no hidden state.

## 3. API

| Spec | Implemented as | Difference |
|---|---|---|
| `verify(term)` | `verify(&Kernel, &ProofTerm) -> Result<Certificate, VerificationError>` | Takes the kernel explicitly. |
| `verify_batch(terms)` | `verify_batch(&Kernel, &[ProofTerm])` | Uses rayon. Output `i` belongs to input `i`. |
| `typecheck(expr)` | `typecheck(&Kernel, &Expr) -> Result<Expr, VerificationError>` | One error type for everything (no separate `TypeError`). |
| `normalize(expr) -> Expr` | `normalize` (WHNF) and `normal_form` (full), both `Result` | Returns `Result` so the step budget can stop a reduction. |
| `propose(term)` | `propose(&Expr) -> Vec<Obligation>` | Collects `Hole`s with their binder context. |
| `suggest(obligation)` | `suggest(&Kernel, &Obligation) -> Result<Vec<ProofTerm>, _>` | Candidates are relative to the obligation's context, so they fill the hole directly. |
| `register_axiom`, `list_axioms`, `import_library` | `KernelBuilder` and `Kernel` methods | See §2. |
| `VerificationError` | Same variants, plus `UnknownConstant`, `NotASort`, `Malformed` | Extra variants are needed for real diagnostics. |
| `Span` | `Span { path: Vec<u32> }` | JSON proof terms have no byte offsets. The path is the child-index route from the root. |

`SolverFailure` is defined but not produced by the kernel. The bridge reports its own `BridgeError` (§15).

## 4. Term language

One syntax for terms and types (`ast::Expr`), as in CIC. Variables are de Bruijn
indices, so alpha-equivalence is `==`.

| Variant | Meaning |
|---|---|
| `Var`, `Sort`, `Pi`, `Lam`, `App`, `Const` | Dependent types and terms. `Sort level` is `Type_level`, with levels 0–2. |
| `Eq`, `Refl`, `J` | Propositional equality. `J` is the eliminator and reduces when its proof is `refl`. |
| `Quot`, `QuotMk`, `QuotLift` | Quotients. `Quot.lift f h (Quot.mk a)` reduces to `f a`. |
| `Hole` | An unfilled obligation. It fails type-checking with `UnresolvedObligation`. |

Constants are global names. They are axioms, definitions, inductive types,
constructors, or recursors (`<Ind>.rec`). Each name's type is computed once, at freeze.

### Inductive types

An `InductiveDecl` has parameters, a universe level, and constructors. Each
constructor has fields. Derived from it:

- Type: `Π params, Sort level`.
- Constructor: `Π params fields, I params`.
- Recursor `I.rec`: `Π params (motive) (one minor per ctor) (target), motive target`.
  The minor for a constructor takes its fields, then one induction hypothesis per
  recursive field.

Iota reduction: `I.rec ps motive minors (c ps fs)` reduces to
`minor_c fs (I.rec ps motive minors f_i for each recursive field f_i)`.

Built in: `Nat` (`Nat.zero`, `Nat.succ`). The rest is declared by the user.

**Pattern matching** (Phase 2): case analysis and structural recursion are done by
recursors. The surface syntax for pattern matching belongs to an elaborator, which
is a non-goal (spec §3.2). Agents write recursor applications directly.

### Restrictions (spec-compatible, but narrower than CIC)

- No indexed families, mutual or nested inductives.
- Recursion is direct only. A recursive field must have type exactly `I params`.
  Strict positivity is enforced. A field may not mention `I` in any other way.
- Recursors eliminate only into `Sort level` of the inductive. There is no large
  elimination.
- Fields must be in universe `≤ level`. Parameters are unconstrained, as in
  `List (A : Type₀) : Type₀`.
- No η-rule and no proof irrelevance. Definitional equality is structural on normal forms.
- No general fixpoints. Definitions are acyclic (checked at freeze), so unfolding terminates.

## 5. Universes

`Sort l : Sort (l+1)` for `l < 2`. `Sort 2` has no type, so `Type₂` is usable only as
a universe of `Type₁` values. Π takes the maximum of its two levels. `Eq`, `J` and
`Quot` take the universe of their carrier.

## 6. Reduction and definitional equality

- `whnf`: β, δ (definitions), ι (recursors, `J`, `Quot.lift`).
- `nf`: full normal form, reducing under binders.
- `is_def_eq(a, b)`: `a == b`, else `nf(a) == nf(b)`.

Two performance decisions, both found by measurement:

- `nf` rebuilds only the nodes it visits and never clones a whole subtree. An earlier
  version cloned at each level, which made numeral chains quadratic.
- Arguments are cloned only when a reduction fires. Constructor-headed spines stay cheap.

## 7. Certificates

`Certificate { format, statement, term_digest, axioms_used }`.

- `statement` is the normal form of the inferred type.
- `term_digest` is 64-bit FNV-1a of the canonical JSON of the term. FNV is used
  instead of `DefaultHasher` because its output is specified and stable across Rust releases.
- `axioms_used` is the sorted set of axioms reachable from the term and the goal,
  following definition bodies.
- `to_json` has a fixed field order, so output is byte-identical for the same term.

## 8. Errors

Every error is a typed enum with a `Span` or a structured payload. `Display` exists
for humans only. Agents should match on the enum. JSON parse errors carry line and column.

## 9. Resource limits

Each `verify` call has a step budget, 10,000,000 steps by default. One step is one
inference or one normalization node. Exceeding it returns `ResourceExceeded`, so a
runaway term cannot hang a caller.

## 10. Performance (spec §7)

Measured with `cargo test --release --test perf` on the development machine. CI runs the same test.

| Target | Limit | Measured |
|---|---|---|
| Single `verify()` (average over 1000 runs) | < 1 ms | ~33 µs |
| `verify` 10,000 candidates, one thread | < 5 s | ~1.1–1.4 s |
| Cold start (freeze of the standard library) | < 50 ms | ~15 µs |
| Parallel batch equals sequential batch | equal results, input order | tested |

Measured since: proof-term size (the `0 + n = n` proof is about 1.7 KB of JSON, under 10 KB) and scaling. On the development machine (Intel i5-1135G7: 4 physical cores, 8 logical), the batch reaches 1.9× at 4 threads and 2.2× at 8. A pure-arithmetic loop with no allocation reaches about 2.9× at the same thread counts, so most of the shortfall is the hardware: SMT and all-core turbo limits on a laptop. The remaining gap (about 1.3× at 8 threads) is not yet profiled. The release test enforces at least 2× on machines with 4+ cores. Not yet measured: baseline memory (< 100 MB). The cold-start number is a freeze proxy only. Process
start is not included.

## 11. Dependencies

Spec §11.2 lists serde, rayon, smallvec, hashbrown and num-bigint. Used so far:

- `serde`, `rayon` (listed).
- `serde_json`: **not listed**, added because the JSON wire format (§6 and Phase 1)
  needs it. It is MIT/Apache-2.0 and passes `deny.toml`.
- `tpt-mathl-core`: a local stub crate in `crates/`. It holds the `Contract` and
  `LogicalExpr` IR. The bridge reads `LogicalExpr`.
- `tpt-telos-ir`, `tpt-telos-verifier` (Phase 3): git dependencies pinned to
  `rev = bfa9637` of `https://github.com/tpt-solutions/tpt-telos` (MIT OR Apache-2.0). That URL came from the workspace manifest. Only that git source is allowed in `deny.toml`.

Supply chain: `deny.toml` allows MIT, BSD-2/3, Zlib, ISC, Unlicense, CC0-1.0 and
Unicode-3.0. Apache-2.0 is not in the list, so an Apache-only crate fails.
Dual `MIT OR Apache-2.0` passes via MIT. Path and registry sources only. Add the
`tpt-telos` git source explicitly. It is allowed for `tpt-telos` only.

Benchmark harness: no separate crate. Timing lives in `tests/perf.rs` and runs in
release mode. The threshold assertions are skipped in debug builds, where timing is
not meaningful. This keeps the dependency tree small.

## 12. Toolchain and CI

- `rust-toolchain.toml` pins Rust 1.97.1 with rustfmt and clippy.
- MSRV is 1.85 (edition 2024). CI checks it.
- CI jobs (`.github/workflows/ci.yml`): fmt, clippy with `-D warnings`, tests,
  release performance targets, MSRV check, and `cargo deny`.

## 13. Test inventory

- `src/solver_bridge.rs` (8 unit tests, calling the real solver): entailed bounds, a rational gradient step bound, counter-examples, conjunctions, and rejection of unsupported and nonlinear input.
- `tests/kernel.rs` (33 tests): well-typed proofs (`0 + n = n`, list append
  associativity, identity, `n + 0 = n` by computation, quotient lift, universe
  hierarchy, axiom provenance, determinism); known-bad proofs rejected (wrong
  reflexivity, `0 + n` by `refl`, unbound variable, unknown constant, non-function
  application, ill-typed argument, unresolved hole); declarations rejected at freeze
  (non-positive, oversized universe, ill-typed definition or axiom, cycles, duplicate
  names, domain limit); search (`propose`, `suggest`); wire format and library import.
- `tests/perf.rs` (5 tests): the performance targets above, plus thread scaling.
- Doctest in `src/lib.rs`.

## 14. Known gaps

- Phase 2 exit, revised (decision 2): the theorem is matrix multiply associativity over
  ℕ, using exact arithmetic in place of `f64`. It is met. Reals and ordered-field
  axioms are deferred, so bounded-`f64` and real-valued theorems are not provable here.
- No η, no proof irrelevance, no indexed families, no mutual or nested inductives.
  These stay out until a concrete theorem needs them (decision 8).
- Decisions recorded (see `todo.md`, "Decisions taken"): the tpt-telos `rev` pin is kept and bumped on purpose (decision 4). The tpt-lean bridge is deferred until a theorem needs it (decision 7). No η-rule, proof irrelevance or indexed families until a theorem needs them (decision 8).
- Arithmetic (decision 1): the solver bridge stays a separate trusted discharge step.
  Arithmetic propositions are not part of the kernel's types. A solver result is attached
  to the kernel `Certificate` next to it, not inside the proof. This extends the trusted
  base by `tpt-telos-verifier`. `attest::verify_attested` runs the kernel check and every
  arithmetic step, and returns an `Attested` pair only when all pass. The link between a
  step and the proof is by position and by the caller's statement, not checked by the
  kernel. Tested in `tests/attest.rs`.
- The `Span` path is not a source position. Mapping it back to source text is the
  elaborator's job.

## 15. Solver bridge (Phase 3)

`src/solver_bridge.rs` takes `tpt_mathl_core::LogicalExpr` obligations and discharges them with
`tpt_telos_verifier::entails` (QF_LRA, Fourier–Motzkin).

- **Translation.** Each atom `lhs ≤ rhs`, `lhs < rhs` or `lhs = rhs` becomes `(lhs − rhs) ⋈ 0`
  with integer coefficients. Rational arithmetic is exact (`i128`, checked), and the constraint
  is scaled by the lcm of the denominators. Products are allowed only with a constant factor.
- **Scope.** Premises and goals are atoms combined with `And`. `Or`, `Not`, `Implies`, and
  nonlinear products are rejected with `Unsupported`, never guessed. The solver fails closed
  on nonlinear input too.
- **Output.** `SolverCertificate { conjuncts, trace }`. The trace lists every constraint the
  solver was given, tagged `premise` or `goal`. A failure reports the conjunct index and an
  integer counter-example, when the solver finds one.
- **Trust.** The bridge trusts the solver's soundness over the reals. That is a new trusted
  component, and the trace is the audit record.
