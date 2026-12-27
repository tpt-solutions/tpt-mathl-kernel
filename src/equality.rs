//! Definitional equality, decided by comparing normal forms.
//!
//! Because variables are de Bruijn indices, two normal forms are
//! definitionally equal exactly when they are structurally equal. There is no
//! η-rule yet (see DESIGN.md).

use crate::ast::Expr;
use crate::error::VerificationError;
use crate::registry::Kernel;
use crate::typechecker::Checker;

/// True when `a` and `b` are definitionally equal in `kernel`.
pub fn definitionally_equal(
    kernel: &Kernel,
    a: &Expr,
    b: &Expr,
) -> Result<bool, VerificationError> {
    Checker::new(kernel).is_def_eq(a, b)
}

impl Checker<'_> {
    /// Definitional equality by normalization. The fast path is reflexivity.
    pub(crate) fn is_def_eq(&self, a: &Expr, b: &Expr) -> Result<bool, VerificationError> {
        if a == b {
            return Ok(true);
        }
        Ok(self.nf(a)? == self.nf(b)?)
    }
}
