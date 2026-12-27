// Errors are on the cold path, and callers match the enum directly. Boxing the
// error type would make the public API harder to use for little gain.
#![allow(clippy::result_large_err)]

//! # tpt-mathl-kernel
//!
//! A minimal, embeddable, stateless verification kernel for a dependent type
//! theory (universes Type₀–Type₂, Π-types, inductive types, recursors,
//! equality, quotients). It is built for AI agents that call it many times
//! in-process. See `DESIGN.md` for the design and `spec.txt` for the
//! requirements.
//!
//! ## Usage
//!
//! ```
//! use tpt_mathl_kernel::{verify, KernelBuilder, ProofTerm, Expr};
//!
//! // Setup: register declarations, then freeze the kernel (type-checks everything).
//! let kernel = KernelBuilder::new().freeze().unwrap();
//!
//! // `λ (n : Nat), n` has type `Π (n : Nat), Nat`.
//! let id = Expr::lam(Expr::constant("Nat"), Expr::var(0));
//! let cert = verify(&kernel, &ProofTerm::new(id)).unwrap();
//! assert!(cert.axioms_used.is_empty());
//! ```

pub mod ast;
pub mod attest;
pub mod batch;
pub mod certificate;
pub mod decl;
pub mod equality;
pub mod error;
pub mod normalizer;
pub mod parser;
pub mod registry;
pub mod search;
pub mod solver_bridge;
pub mod term;
pub mod typechecker;
pub mod verify;

pub use ast::{Axiom, AxiomId, Expr, Name, Obligation, ProofTerm, Span, Type};
pub use batch::verify_batch;
pub use certificate::{CERTIFICATE_FORMAT, Certificate};
pub use decl::{CtorDecl, Definition, InductiveDecl};
pub use equality::definitionally_equal;
pub use error::{ResourceLimit, VerificationError};
pub use normalizer::{normal_form, normalize};
pub use parser::{ParseError, expr_to_json, parse_expr, parse_proof_term, proof_term_to_json};
pub use registry::{Declaration, ImportError, Kernel, KernelBuilder, KernelError, Library};
pub use search::{propose, suggest};
pub use verify::{typecheck, verify};
