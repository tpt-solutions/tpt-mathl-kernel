//! Reduction: β, δ (definition unfolding), ι (recursors, `J`, `Quot.lift`).
//!
//! `whnf` reduces to weak head normal form. `nf` reduces under binders as
//! well, and is used for definitional equality. Both fail with
//! `ResourceExceeded` if the step budget runs out. Termination holds for
//! well-typed input because definitions are acyclic and there is no general
//! recursion.

use crate::ast::Expr;
use crate::error::VerificationError;
use crate::registry::{ConstInfo, ConstKind, Kernel};
use crate::term::{children, instantiate};
use crate::typechecker::Checker;

/// Reduces `e` to weak head normal form.
pub fn normalize(kernel: &Kernel, e: &Expr) -> Result<Expr, VerificationError> {
    Checker::new(kernel).whnf(e)
}

/// Reduces `e` to full normal form, under binders too.
pub fn normal_form(kernel: &Kernel, e: &Expr) -> Result<Expr, VerificationError> {
    Checker::new(kernel).nf(e)
}

impl Checker<'_> {
    /// Weak head normal form.
    pub(crate) fn whnf(&self, e: &Expr) -> Result<Expr, VerificationError> {
        let mut cur = e.clone();
        loop {
            self.tick()?;
            let next = match &cur {
                Expr::App { .. } | Expr::Const { .. } | Expr::J { .. } | Expr::QuotLift { .. } => {
                    self.reduce_head(&cur)?
                }
                _ => None,
            };
            match next {
                Some(n) => cur = n,
                None => return Ok(cur),
            }
        }
    }

    /// One head reduction step, if the head of `e`'s spine is reducible.
    fn reduce_head(&self, e: &Expr) -> Result<Option<Expr>, VerificationError> {
        // Arguments are cloned only when a reduction fires. Constructor-headed
        // spines (numerals, lists) are common and must stay cheap.
        let (head, args) = e.spine();
        let owned = || -> Vec<Expr> { args.iter().map(|a| (*a).clone()).collect() };

        match head {
            // β
            Expr::Lam { body, .. } if !args.is_empty() => {
                let reduced = instantiate(body, args[0]);
                let rest: Vec<Expr> = args[1..].iter().map(|a| (*a).clone()).collect();
                Ok(Some(Expr::apply(reduced, rest)))
            }
            // δ and ι. The recursor case includes the extra arguments itself.
            Expr::Const { name } => match self.kernel().info(name) {
                Some(ConstInfo {
                    kind: ConstKind::Definition(i),
                    ..
                }) => {
                    let body = self.kernel().definition(*i).body.clone();
                    Ok(Some(Expr::apply(body, owned())))
                }
                Some(ConstInfo {
                    kind: ConstKind::Recursor(i),
                    ..
                }) => self.iota(*i, &args),
                _ => Ok(None),
            },
            // J (h : a = b) reduces to base when the proof is refl.
            Expr::J { base, proof, .. } => match self.whnf(proof)? {
                Expr::Refl { .. } => Ok(Some(Expr::apply((**base).clone(), owned()))),
                _ => Ok(None),
            },
            // Quot.lift f h (Quot.mk a) reduces to f a.
            Expr::QuotLift { func, target, .. } => match self.whnf(target)? {
                Expr::QuotMk { term, .. } => {
                    let applied = Expr::app((**func).clone(), (*term).clone());
                    Ok(Some(Expr::apply(applied, owned())))
                }
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// Recursor iota step for inductive `ind`. `args` are the recursor's
    /// arguments: params, motive, minors, target, then any extras.
    ///
    /// `Rec ps motive minors (c ps fs)` becomes `minor_c fs ihs`. Each ih is
    /// `Rec ps motive minors f` for a recursive field `f`.
    fn iota(&self, ind: usize, args: &[&Expr]) -> Result<Option<Expr>, VerificationError> {
        let decl = self.kernel().inductive(ind);
        let p = decl.params.len();
        let m = decl.ctors.len();
        let target_pos = p + 1 + m;
        if args.len() <= target_pos {
            return Ok(None);
        }
        let target = self.whnf(args[target_pos])?;
        let (thead, targs) = target.spine();
        let Expr::Const { name } = thead else {
            return Ok(None);
        };
        let Some(ConstInfo {
            kind: ConstKind::Constructor(owner, j),
            ..
        }) = self.kernel().info(name)
        else {
            return Ok(None);
        };
        if *owner != ind {
            return Ok(None);
        }
        let ctor = &decl.ctors[*j];
        let f = ctor.fields.len();
        if targs.len() != p + f {
            return Ok(None);
        }

        let fields: Vec<Expr> = targs[p..].iter().map(|x| (*x).clone()).collect();
        let shared: Vec<Expr> = args[..p + 1 + m].iter().map(|x| (*x).clone()).collect();
        let rec_const = Expr::constant(decl.rec_name());

        let mut call_args = fields.clone();
        for (k, is_rec) in decl.recursive_fields(ctor).iter().enumerate() {
            if *is_rec {
                let mut ih_args = shared.clone();
                ih_args.push(fields[k].clone());
                call_args.push(Expr::apply(rec_const.clone(), ih_args));
            }
        }

        let minor = args[p + 1 + j].clone();
        let extra = args[target_pos + 1..].iter().map(|a| (*a).clone());
        Ok(Some(Expr::apply(Expr::apply(minor, call_args), extra)))
    }

    /// Full normal form. Reduces the head, then recurses into subterms.
    ///
    /// Unlike `whnf`, this never clones the whole input. It rebuilds only the
    /// nodes it visits, so numeral-sized terms stay linear.
    pub(crate) fn nf(&self, e: &Expr) -> Result<Expr, VerificationError> {
        self.tick()?;
        if let Some(reduced) = self.reduce_head(e)? {
            return self.nf(&reduced);
        }
        let kids = children(e)
            .into_iter()
            .map(|(c, _)| self.nf(c))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(rebuild(e, kids))
    }
}

/// Rebuilds `e` with new children, given in the order `children` yields them.
fn rebuild(e: &Expr, kids: Vec<Expr>) -> Expr {
    let mut it = kids.into_iter();
    let mut next = || Box::new(it.next().expect("child arity matches children()"));
    match e {
        Expr::Var { .. } | Expr::Sort { .. } | Expr::Const { .. } => e.clone(),
        Expr::Pi { .. } => Expr::Pi {
            domain: next(),
            codomain: next(),
        },
        Expr::Lam { .. } => Expr::Lam {
            domain: next(),
            body: next(),
        },
        Expr::App { .. } => Expr::App {
            func: next(),
            arg: next(),
        },
        Expr::Eq { .. } => Expr::Eq {
            ty: next(),
            lhs: next(),
            rhs: next(),
        },
        Expr::Refl { .. } => Expr::Refl {
            ty: next(),
            term: next(),
        },
        Expr::J { .. } => Expr::J {
            ty: next(),
            lhs: next(),
            motive: next(),
            base: next(),
            rhs: next(),
            proof: next(),
        },
        Expr::Quot { .. } => Expr::Quot {
            ty: next(),
            rel: next(),
        },
        Expr::QuotMk { .. } => Expr::QuotMk {
            ty: next(),
            rel: next(),
            term: next(),
        },
        Expr::QuotLift { .. } => Expr::QuotLift {
            ty: next(),
            rel: next(),
            codomain: next(),
            func: next(),
            proof: next(),
            target: next(),
        },
        Expr::Hole { name, .. } => Expr::Hole {
            name: name.clone(),
            goal: next(),
        },
    }
}
