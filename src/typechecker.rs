//! Type inference and checking for the kernel's type theory.
//!
//! Contexts are `Vec<Expr>`. The last entry is the type of `Var(0)`, and each
//! entry is relative to the entries before it. `Var(i)` therefore has type
//! `ctx[len-1-i]` shifted up by `i+1`.
//!
//! Every error carries a `Span`, the path of the failing node, so agents can
//! point at the failing subterm.

use std::cell::Cell;

use crate::ast::{Expr, Obligation, Span};
use crate::error::{ResourceLimit, VerificationError};
use crate::registry::Kernel;
use crate::term::{instantiate, shift};

/// Typing context, outermost binder first. See the module docs.
pub(crate) type Ctx = Vec<Expr>;

/// Highest universe level. The hierarchy is Type₀ : Type₁ : Type₂ (spec §5.1).
pub(crate) const MAX_UNIVERSE: u32 = 2;

/// Default step budget for one verification call.
pub(crate) const DEFAULT_FUEL: u64 = 10_000_000;

/// Type-checker state for one call. It borrows the kernel and holds only a
/// step counter, so it is cheap to create per call.
pub(crate) struct Checker<'k> {
    kernel: &'k Kernel,
    fuel: Cell<u64>,
    limit: u64,
}

pub(crate) fn span(path: &[u32]) -> Span {
    Span {
        path: path.to_vec(),
    }
}

/// Runs `f` with `i` pushed on the path, then pops it.
fn at<T>(path: &mut Vec<u32>, i: u32, f: impl FnOnce(&mut Vec<u32>) -> T) -> T {
    path.push(i);
    let r = f(path);
    path.pop();
    r
}

/// The type of relations on `ty`: `ty → ty → Sort 0`.
pub(crate) fn relation_type(ty: &Expr) -> Expr {
    Expr::pi(ty.clone(), Expr::pi(shift(ty, 0, 1), Expr::sort(0)))
}

impl<'k> Checker<'k> {
    pub(crate) fn new(kernel: &'k Kernel) -> Self {
        Self::with_fuel(kernel, DEFAULT_FUEL)
    }

    pub(crate) fn with_fuel(kernel: &'k Kernel, fuel: u64) -> Self {
        Checker {
            kernel,
            fuel: Cell::new(fuel),
            limit: fuel,
        }
    }

    pub(crate) fn kernel(&self) -> &'k Kernel {
        self.kernel
    }

    /// Spends one step. Fails when the budget is exhausted.
    pub(crate) fn tick(&self) -> Result<(), VerificationError> {
        let left = self.fuel.get();
        if left == 0 {
            return Err(VerificationError::ResourceExceeded {
                limit: ResourceLimit::Steps,
                used: self.limit as usize,
            });
        }
        self.fuel.set(left - 1);
        Ok(())
    }

    /// Infers the type of `e` in `ctx`.
    pub(crate) fn infer(
        &self,
        ctx: &mut Ctx,
        e: &Expr,
        path: &mut Vec<u32>,
    ) -> Result<Expr, VerificationError> {
        self.tick()?;
        match e {
            Expr::Var { index } => {
                let len = ctx.len();
                if *index >= len {
                    return Err(VerificationError::UnboundVariable {
                        name: format!("#{index}"),
                        at: span(path),
                    });
                }
                Ok(shift(&ctx[len - 1 - index], 0, index + 1))
            }

            Expr::Sort { level } => {
                if *level >= MAX_UNIVERSE {
                    Err(VerificationError::UniverseOutOfRange { at: span(path) })
                } else {
                    Ok(Expr::sort(level + 1))
                }
            }

            Expr::Pi { domain, codomain } => {
                let l1 = at(path, 0, |p| self.sort_level(ctx, domain, p))?;
                let l2 = with_binder(ctx, domain, |ctx| {
                    at(path, 1, |p| self.sort_level(ctx, codomain, p))
                })?;
                Ok(Expr::sort(l1.max(l2)))
            }

            Expr::Lam { domain, body } => {
                at(path, 0, |p| self.sort_level(ctx, domain, p))?;
                let bt = with_binder(ctx, domain, |ctx| at(path, 1, |p| self.infer(ctx, body, p)))?;
                Ok(Expr::pi((**domain).clone(), bt))
            }

            Expr::App { func, arg } => {
                let tf = at(path, 0, |p| self.infer(ctx, func, p))?;
                match self.whnf(&tf)? {
                    Expr::Pi { domain, codomain } => {
                        at(path, 1, |p| self.check(ctx, arg, &domain, p))?;
                        Ok(instantiate(&codomain, arg))
                    }
                    other => Err(VerificationError::NotAFunction {
                        found: other,
                        at: span(path),
                    }),
                }
            }

            Expr::Const { name } => match self.kernel.info(name) {
                Some(info) => Ok(info.ty.clone()),
                None => Err(VerificationError::UnknownConstant {
                    name: name.clone(),
                    at: span(path),
                }),
            },

            Expr::Eq { ty, lhs, rhs } => {
                let l = at(path, 0, |p| self.sort_level(ctx, ty, p))?;
                at(path, 1, |p| self.check(ctx, lhs, ty, p))?;
                at(path, 2, |p| self.check(ctx, rhs, ty, p))?;
                Ok(Expr::sort(l))
            }

            Expr::Refl { ty, term } => {
                at(path, 0, |p| self.sort_level(ctx, ty, p))?;
                at(path, 1, |p| self.check(ctx, term, ty, p))?;
                Ok(Expr::Eq {
                    ty: ty.clone(),
                    lhs: term.clone(),
                    rhs: term.clone(),
                })
            }

            Expr::J {
                ty,
                lhs,
                motive,
                base,
                rhs,
                proof,
            } => {
                let l = at(path, 0, |p| self.sort_level(ctx, ty, p))?;
                at(path, 1, |p| self.check(ctx, lhs, ty, p))?;
                // motive : Π (b : ty), Eq ty lhs b → Sort l
                let eq_to_b = Expr::Eq {
                    ty: Box::new(shift(ty, 0, 1)),
                    lhs: Box::new(shift(lhs, 0, 1)),
                    rhs: Box::new(Expr::var(0)),
                };
                let motive_ty = Expr::pi((**ty).clone(), Expr::pi(eq_to_b, Expr::sort(l)));
                at(path, 2, |p| self.check(ctx, motive, &motive_ty, p))?;
                // base : motive lhs (refl lhs)
                let base_ty = Expr::apply(
                    (**motive).clone(),
                    [
                        (**lhs).clone(),
                        Expr::Refl {
                            ty: ty.clone(),
                            term: lhs.clone(),
                        },
                    ],
                );
                at(path, 3, |p| self.check(ctx, base, &base_ty, p))?;
                at(path, 4, |p| self.check(ctx, rhs, ty, p))?;
                let eq = Expr::Eq {
                    ty: ty.clone(),
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                };
                at(path, 5, |p| self.check(ctx, proof, &eq, p))?;
                Ok(Expr::apply(
                    (**motive).clone(),
                    [(**rhs).clone(), (**proof).clone()],
                ))
            }

            Expr::Quot { ty, rel } => {
                let l = at(path, 0, |p| self.sort_level(ctx, ty, p))?;
                at(path, 1, |p| self.check(ctx, rel, &relation_type(ty), p))?;
                Ok(Expr::sort(l))
            }

            Expr::QuotMk { ty, rel, term } => {
                at(path, 0, |p| self.sort_level(ctx, ty, p))?;
                at(path, 1, |p| self.check(ctx, rel, &relation_type(ty), p))?;
                at(path, 2, |p| self.check(ctx, term, ty, p))?;
                Ok(Expr::Quot {
                    ty: ty.clone(),
                    rel: rel.clone(),
                })
            }

            Expr::QuotLift {
                ty,
                rel,
                codomain,
                func,
                proof,
                target,
            } => {
                let l = at(path, 0, |p| self.sort_level(ctx, ty, p))?;
                at(path, 1, |p| self.check(ctx, rel, &relation_type(ty), p))?;
                at(path, 2, |p| self.check(ctx, codomain, &Expr::sort(l), p))?;
                // func : ty → codomain
                let func_ty = Expr::pi((**ty).clone(), shift(codomain, 0, 1));
                at(path, 3, |p| self.check(ctx, func, &func_ty, p))?;
                // proof : Π a b, rel a b → Eq codomain (func a) (func b)
                // Under a, b, r: a = Var 2, b = Var 1, r = Var 0.
                let rel_ab = Expr::apply(shift(rel, 0, 2), [Expr::var(1), Expr::var(0)]);
                let f3 = shift(func, 0, 3);
                let proof_ty = Expr::pi(
                    (**ty).clone(),
                    Expr::pi(
                        shift(ty, 0, 1),
                        Expr::pi(
                            rel_ab,
                            Expr::Eq {
                                ty: Box::new(shift(codomain, 0, 3)),
                                lhs: Box::new(Expr::app(f3.clone(), Expr::var(2))),
                                rhs: Box::new(Expr::app(f3, Expr::var(1))),
                            },
                        ),
                    ),
                );
                at(path, 4, |p| self.check(ctx, proof, &proof_ty, p))?;
                let quot = Expr::Quot {
                    ty: ty.clone(),
                    rel: rel.clone(),
                };
                at(path, 5, |p| self.check(ctx, target, &quot, p))?;
                Ok((**codomain).clone())
            }

            Expr::Hole { name, goal } => Err(VerificationError::UnresolvedObligation(Obligation {
                name: name.clone(),
                goal: (**goal).clone(),
                context: ctx.clone(),
            })),
        }
    }

    /// Checks that `e` has type `expected` (up to definitional equality).
    pub(crate) fn check(
        &self,
        ctx: &mut Ctx,
        e: &Expr,
        expected: &Expr,
        path: &mut Vec<u32>,
    ) -> Result<(), VerificationError> {
        let found = self.infer(ctx, e, path)?;
        if self.is_def_eq(&found, expected)? {
            Ok(())
        } else {
            Err(VerificationError::TypeMismatch {
                expected: expected.clone(),
                found,
                at: span(path),
            })
        }
    }

    /// Infers the universe level of `e`, which must be a type.
    pub(crate) fn sort_level(
        &self,
        ctx: &mut Ctx,
        e: &Expr,
        path: &mut Vec<u32>,
    ) -> Result<u32, VerificationError> {
        let t = self.infer(ctx, e, path)?;
        match self.whnf(&t)? {
            Expr::Sort { level } => Ok(level),
            other => Err(VerificationError::NotASort {
                found: other,
                at: span(path),
            }),
        }
    }

    /// `sort_level` at the root, for declaration checks that start from a context.
    pub(crate) fn sort_level_in(&self, ctx: &mut Ctx, e: &Expr) -> Result<u32, VerificationError> {
        self.sort_level(ctx, e, &mut Vec::new())
    }

    /// Checks that a closed `ty` is a type.
    pub(crate) fn check_type_closed(&self, ty: &Expr) -> Result<(), VerificationError> {
        self.sort_level_in(&mut Vec::new(), ty).map(|_| ())
    }

    /// Checks that a closed `e` has type `ty`.
    pub(crate) fn check_closed(&self, e: &Expr, ty: &Expr) -> Result<(), VerificationError> {
        self.check(&mut Vec::new(), e, ty, &mut Vec::new())
    }
}

/// Runs `f` with `dom` pushed as the innermost binder, then pops it.
fn with_binder<T>(ctx: &mut Ctx, dom: &Expr, f: impl FnOnce(&mut Ctx) -> T) -> T {
    ctx.push(dom.clone());
    let r = f(ctx);
    ctx.pop();
    r
}
