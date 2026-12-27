//! Public verification API: `verify` and `typecheck`.
//!
//! Both take the frozen `Kernel` explicitly. Neither has hidden state, and
//! both are deterministic.

use std::collections::BTreeSet;

use crate::ast::{Expr, ProofTerm, Span};
use crate::certificate::{CERTIFICATE_FORMAT, Certificate, digest};
use crate::error::VerificationError;
use crate::registry::{ConstKind, Kernel};
use crate::term::constants_in;
use crate::typechecker::Checker;

/// Infers the type of a closed expression. Used by agents to explore partial proofs.
pub fn typecheck(kernel: &Kernel, expr: &Expr) -> Result<Expr, VerificationError> {
    Checker::new(kernel).infer(&mut Vec::new(), expr, &mut Vec::new())
}

/// Verifies a closed proof term.
///
/// The type of `term.term` is inferred. If `term.goal` is set, the inferred
/// type must be definitionally equal to it. On success, returns a certificate.
pub fn verify(kernel: &Kernel, term: &ProofTerm) -> Result<Certificate, VerificationError> {
    let checker = Checker::new(kernel);
    let inferred = checker.infer(&mut Vec::new(), &term.term, &mut Vec::new())?;
    if let Some(goal) = &term.goal {
        checker.check_type_closed(goal)?;
        if !checker.is_def_eq(&inferred, goal)? {
            return Err(VerificationError::TypeMismatch {
                expected: goal.clone(),
                found: inferred,
                at: Span::default(),
            });
        }
    }

    let statement = checker.nf(&inferred)?;
    let mut roots = Vec::new();
    constants_in(&term.term, &mut roots);
    if let Some(goal) = &term.goal {
        constants_in(goal, &mut roots);
    }
    let axioms_used = axioms_reachable(kernel, roots);

    Ok(Certificate {
        format: CERTIFICATE_FORMAT,
        statement,
        term_digest: digest(term),
        axioms_used,
    })
}

/// Axioms reachable from `roots`, following definition bodies. Sorted, without duplicates.
fn axioms_reachable(kernel: &Kernel, roots: Vec<String>) -> Vec<String> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut work = roots;
    while let Some(name) = work.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(info) = kernel.info(&name) else {
            continue;
        };
        match info.kind {
            ConstKind::Axiom(_) => {
                axioms.insert(name);
            }
            ConstKind::Definition(i) => {
                let def = kernel.definition(i);
                let mut next = Vec::new();
                constants_in(&def.body, &mut next);
                constants_in(&def.ty, &mut next);
                work.extend(next);
            }
            _ => {}
        }
    }
    axioms.into_iter().collect()
}
