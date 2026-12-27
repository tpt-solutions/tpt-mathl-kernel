//! Structured errors. No string diagnostics: every variant carries typed fields.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::ast::{Expr, Name, Obligation, Span};

/// Why verification or type-checking failed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "error", rename_all = "snake_case")]
pub enum VerificationError {
    /// The inferred type is not definitionally equal to the expected one.
    TypeMismatch {
        expected: Expr,
        found: Expr,
        at: Span,
    },
    /// The term contains a `Hole` that has not been filled.
    UnresolvedObligation(Obligation),
    /// A bound variable has no binder. `name` is `#<index>`.
    UnboundVariable { name: String, at: Span },
    /// A constant name is not registered in the kernel.
    UnknownConstant { name: Name, at: Span },
    /// The head of an application does not have a function type.
    NotAFunction { found: Expr, at: Span },
    /// A type was expected but the expression has a non-sort type.
    NotASort { found: Expr, at: Span },
    /// A `Sort` at the top universe was used where a larger one is needed.
    UniverseOutOfRange { at: Span },
    /// A registered axiom's type does not check. Raised at freeze time.
    AxiomViolation {
        axiom: Name,
        reason: Box<VerificationError>,
    },
    /// A term uses an axiom that the kernel rejects. Reserved for solver-backed
    /// goals (spec §6.4); no current code path produces it.
    SolverFailure { goal: Expr, reason: String },
    /// The kernel's step budget ran out.
    ResourceExceeded { limit: ResourceLimit, used: usize },
    /// Structurally ill-formed input, such as a wrong arity or a malformed recursor use.
    Malformed { reason: String, at: Span },
}

/// Which resource limit was hit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ResourceLimit {
    /// Reduction and inference steps per verification call.
    Steps,
}

impl fmt::Display for VerificationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Display is for humans only. Agents should match on the enum.
        match self {
            Self::TypeMismatch { at, .. } => write!(f, "type mismatch at {:?}", at.path),
            Self::UnresolvedObligation(o) => write!(f, "unresolved obligation `{}`", o.name),
            Self::UnboundVariable { name, .. } => write!(f, "unbound variable {name}"),
            Self::UnknownConstant { name, .. } => write!(f, "unknown constant `{name}`"),
            Self::NotAFunction { .. } => write!(f, "applied a non-function"),
            Self::NotASort { .. } => write!(f, "expected a type"),
            Self::UniverseOutOfRange { .. } => write!(f, "universe level out of range"),
            Self::AxiomViolation { axiom, .. } => write!(f, "axiom `{axiom}` is ill-typed"),
            Self::SolverFailure { .. } => write!(f, "solver failure"),
            Self::ResourceExceeded { limit, used } => {
                write!(f, "{limit:?} limit exceeded ({used} used)")
            }
            Self::Malformed { reason, .. } => write!(f, "malformed term: {reason}"),
        }
    }
}

impl std::error::Error for VerificationError {}
