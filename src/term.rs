//! De Bruijn operations: shifting, substitution, and child enumeration.

use crate::ast::Expr;

/// Rebuilds `e`, calling `f(index, depth)` on every variable.
///
/// `depth` is the number of binders between the root and the variable, so
/// `index` is the raw de Bruijn index at that position.
pub(crate) fn map_vars(e: &Expr, depth: usize, f: &dyn Fn(usize, usize) -> Expr) -> Expr {
    let go = |x: &Expr, d: usize| map_vars(x, d, f);
    let b = |x: &Expr| Box::new(go(x, depth));
    match e {
        Expr::Var { index } => f(*index, depth),
        Expr::Sort { .. } | Expr::Const { .. } => e.clone(),
        Expr::Pi { domain, codomain } => Expr::Pi {
            domain: Box::new(go(domain, depth)),
            codomain: Box::new(go(codomain, depth + 1)),
        },
        Expr::Lam { domain, body } => Expr::Lam {
            domain: Box::new(go(domain, depth)),
            body: Box::new(go(body, depth + 1)),
        },
        Expr::App { func, arg } => Expr::App {
            func: b(func),
            arg: b(arg),
        },
        Expr::Eq { ty, lhs, rhs } => Expr::Eq {
            ty: b(ty),
            lhs: b(lhs),
            rhs: b(rhs),
        },
        Expr::Refl { ty, term } => Expr::Refl {
            ty: b(ty),
            term: b(term),
        },
        Expr::J {
            ty,
            lhs,
            motive,
            base,
            rhs,
            proof,
        } => Expr::J {
            ty: b(ty),
            lhs: b(lhs),
            motive: b(motive),
            base: b(base),
            rhs: b(rhs),
            proof: b(proof),
        },
        Expr::Quot { ty, rel } => Expr::Quot {
            ty: b(ty),
            rel: b(rel),
        },
        Expr::QuotMk { ty, rel, term } => Expr::QuotMk {
            ty: b(ty),
            rel: b(rel),
            term: b(term),
        },
        Expr::QuotLift {
            ty,
            rel,
            codomain,
            func,
            proof,
            target,
        } => Expr::QuotLift {
            ty: b(ty),
            rel: b(rel),
            codomain: b(codomain),
            func: b(func),
            proof: b(proof),
            target: b(target),
        },
        Expr::Hole { name, goal } => Expr::Hole {
            name: name.clone(),
            goal: b(goal),
        },
    }
}

/// Adds `amount` to every free variable whose index is at least `cutoff`.
pub fn shift(e: &Expr, cutoff: usize, amount: usize) -> Expr {
    if amount == 0 {
        return e.clone();
    }
    map_vars(e, 0, &|i, depth| {
        if i >= cutoff + depth {
            Expr::Var { index: i + amount }
        } else {
            Expr::Var { index: i }
        }
    })
}

/// Replaces variable `k` with `s` and lowers the variables above it by one.
pub fn subst(e: &Expr, k: usize, s: &Expr) -> Expr {
    map_vars(e, 0, &|i, depth| {
        let target = k + depth;
        if i == target {
            shift(s, 0, depth)
        } else if i > target {
            Expr::Var { index: i - 1 }
        } else {
            Expr::Var { index: i }
        }
    })
}

/// Instantiates the outermost binder of `body` with `arg`.
pub fn instantiate(body: &Expr, arg: &Expr) -> Expr {
    subst(body, 0, arg)
}

/// Immediate subterms, paired with the binder domain they sit under (if any).
///
/// A child with `Some(d)` is in scope of one extra binder of type `d`.
pub(crate) fn children(e: &Expr) -> Vec<(&Expr, Option<&Expr>)> {
    match e {
        Expr::Var { .. } | Expr::Sort { .. } | Expr::Const { .. } => vec![],
        Expr::Pi { domain, codomain } => vec![(domain, None), (codomain, Some(domain))],
        Expr::Lam { domain, body } => vec![(domain, None), (body, Some(domain))],
        Expr::App { func, arg } => vec![(func, None), (arg, None)],
        Expr::Eq { ty, lhs, rhs } => vec![(ty, None), (lhs, None), (rhs, None)],
        Expr::Refl { ty, term } => vec![(ty, None), (term, None)],
        Expr::J {
            ty,
            lhs,
            motive,
            base,
            rhs,
            proof,
        } => {
            vec![
                (ty, None),
                (lhs, None),
                (motive, None),
                (base, None),
                (rhs, None),
                (proof, None),
            ]
        }
        Expr::Quot { ty, rel } => vec![(ty, None), (rel, None)],
        Expr::QuotMk { ty, rel, term } => vec![(ty, None), (rel, None), (term, None)],
        Expr::QuotLift {
            ty,
            rel,
            codomain,
            func,
            proof,
            target,
        } => vec![
            (ty, None),
            (rel, None),
            (codomain, None),
            (func, None),
            (proof, None),
            (target, None),
        ],
        Expr::Hole { goal, .. } => vec![(goal, None)],
    }
}

/// Names of all constants that occur in `e`, in first-occurrence order, without duplicates.
pub(crate) fn constants_in(e: &Expr, out: &mut Vec<String>) {
    if let Expr::Const { name } = e {
        if !out.contains(name) {
            out.push(name.clone());
        }
    }
    for (child, _) in children(e) {
        constants_in(child, out);
    }
}

/// True if the constant `name` occurs anywhere in `e`.
pub(crate) fn mentions(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Const { name: n } => n == name,
        _ => children(e).into_iter().any(|(c, _)| mentions(c, name)),
    }
}

/// Number of nodes in `e`. Used for size limits and reporting.
pub fn size(e: &Expr) -> usize {
    1 + children(e).into_iter().map(|(c, _)| size(c)).sum::<usize>()
}
