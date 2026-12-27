//! Decision 1: the solver bridge is a separate trusted discharge step, and its trace is
//! attached to the kernel result. Arithmetic is not part of the kernel's types.
//!
//! `verify_attested` runs the kernel check and then discharges each arithmetic step the
//! caller relies on. It returns the kernel `Certificate` together with one
//! `SolverCertificate` per step, and only when every check passes.
//!
//! The link between a step and the proof term is by position and by the caller's
//! statement. The kernel does not see the arithmetic, so the result says what was
//! assumed and does not show that the proof uses it.

use serde::{Deserialize, Serialize};
use tpt_mathl_core::LogicalExpr;

use crate::ast::ProofTerm;
use crate::certificate::Certificate;
use crate::error::VerificationError;
use crate::registry::Kernel;
use crate::solver_bridge::{BridgeError, SolverCertificate, discharge};

/// One arithmetic fact the caller relies on: `premises ⊢ goal` over the reals.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArithmeticStep {
    pub premises: Vec<LogicalExpr>,
    pub goal: LogicalExpr,
}

/// A kernel certificate and the solver certificates for the arithmetic it relies on.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Attested {
    pub certificate: Certificate,
    /// `arithmetic[i]` is the trace for `steps[i]`, in the same order.
    pub arithmetic: Vec<SolverCertificate>,
}

/// Why an attested verification failed.
#[derive(Debug, Clone, PartialEq)]
pub enum AttestError {
    /// The kernel rejected the proof term.
    Kernel(VerificationError),
    /// Arithmetic step `index` was not discharged.
    Arithmetic { index: usize, error: BridgeError },
}

impl std::fmt::Display for AttestError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Kernel(e) => write!(f, "kernel rejected the proof: {e}"),
            Self::Arithmetic { index, error } => {
                write!(f, "arithmetic step {index} failed: {error}")
            }
        }
    }
}

impl std::error::Error for AttestError {}

/// Verifies `term` in the kernel, then discharges every arithmetic step.
///
/// The kernel check runs first. Arithmetic steps are then checked in order, and the
/// first failure is returned.
pub fn verify_attested(
    kernel: &Kernel,
    term: &ProofTerm,
    steps: &[ArithmeticStep],
) -> Result<Attested, AttestError> {
    let certificate = crate::verify::verify(kernel, term).map_err(AttestError::Kernel)?;
    let mut arithmetic = Vec::with_capacity(steps.len());
    for (index, step) in steps.iter().enumerate() {
        let cert = discharge(&step.premises, &step.goal)
            .map_err(|error| AttestError::Arithmetic { index, error })?;
        arithmetic.push(cert);
    }
    Ok(Attested {
        certificate,
        arithmetic,
    })
}
