//! Search-friendly API: `propose` finds open sub-goals, and `suggest` proposes
//! candidate proofs for one goal.

use crate::ast::{Expr, Obligation, ProofTerm};
use crate::error::VerificationError;
use crate::registry::{ConstKind, Kernel};
use crate::term::{children, shift};
use crate::typechecker::Checker;

/// Lists the open holes in `term`, outermost first, each with the binders in scope.
pub fn propose(term: &Expr) -> Vec<Obligation> {
    let mut out = Vec::new();
    collect_holes(term, &mut Vec::new(), &mut out);
    out
}

fn collect_holes(e: &Expr, ctx: &mut Vec<Expr>, out: &mut Vec<Obligation>) {
    if let Expr::Hole { name, goal } = e {
        out.push(Obligation {
            name: name.clone(),
            goal: (**goal).clone(),
            context: ctx.clone(),
        });
        return;
    }
    for (child, binder) in children(e) {
        match binder {
            Some(domain) => {
                ctx.push(domain.clone());
                collect_holes(child, ctx, out);
                ctx.pop();
            }
            None => collect_holes(child, ctx, out),
        }
    }
}

/// Candidate terms for `goal`, in a fixed order:
///
/// 1. hypotheses from the obligation's context whose type matches the goal,
///    innermost first,
/// 2. axioms and definitions whose type matches the goal, by name,
/// 3. `refl` when the goal is `Eq ty t t`.
///
/// Each candidate is relative to the obligation's context, so it fills the
/// hole directly. It is not a closed proof term, and `goal` is left unset.
pub fn suggest(
    kernel: &Kernel,
    obligation: &Obligation,
) -> Result<Vec<ProofTerm>, VerificationError> {
    let checker = Checker::new(kernel);
    let goal = &obligation.goal;
    let mut out = Vec::new();

    let n = obligation.context.len();
    for i in 0..n {
        let ty = shift(&obligation.context[n - 1 - i], 0, i + 1);
        if checker.is_def_eq(&ty, goal)? {
            out.push(ProofTerm::new(Expr::var(i)));
        }
    }

    for (name, info) in kernel.constants() {
        if matches!(info.kind, ConstKind::Axiom(_) | ConstKind::Definition(_))
            && checker.is_def_eq(&info.ty, goal)?
        {
            out.push(ProofTerm::new(Expr::constant(name.clone())));
        }
    }

    if let Expr::Eq { ty, lhs, rhs } = goal {
        if checker.is_def_eq(lhs, rhs)? {
            out.push(ProofTerm::new(Expr::Refl {
                ty: ty.clone(),
                term: lhs.clone(),
            }));
        }
    }
    Ok(out)
}
