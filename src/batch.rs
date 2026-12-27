//! Parallel batch verification.

use rayon::prelude::*;

use crate::ast::ProofTerm;
use crate::certificate::Certificate;
use crate::error::VerificationError;
use crate::registry::Kernel;
use crate::verify::verify;

/// Verifies every term in parallel. Result `i` belongs to input `i`.
///
/// Each call has its own step budget and no shared mutable state, so
/// throughput scales with core count.
pub fn verify_batch(
    kernel: &Kernel,
    terms: &[ProofTerm],
) -> Vec<Result<Certificate, VerificationError>> {
    terms.par_iter().map(|t| verify(kernel, t)).collect()
}
