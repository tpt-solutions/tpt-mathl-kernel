//! Declarations for inductive types, and the types derived from them.
//!
//! An inductive `I` has parameters, a universe level, and constructors. Each
//! constructor has fields. A field whose type is `I params` is recursive.
//! Parameters, then fields, form the binder telescope of a constructor.
//!
//! Everything derived here (constructor types, recursors) is built with
//! explicit de Bruijn depths. This keeps the index arithmetic in one place.

use serde::{Deserialize, Serialize};

use crate::ast::{Expr, Name};
use crate::term::{mentions, shift};

/// A constructor. `fields[i]` is the type of field `i`, relative to the
/// parameters and to fields `0..i`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CtorDecl {
    pub name: Name,
    pub fields: Vec<Expr>,
}

/// An inductive type with `params` and universe `level`. Its type is
/// `Π params, Sort level`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveDecl {
    pub name: Name,
    pub params: Vec<Expr>,
    pub level: u32,
    pub ctors: Vec<CtorDecl>,
}

/// A definition. The body unfolds during normalization. Definitions cannot
/// refer to themselves, directly or through each other (checked at freeze).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Definition {
    pub name: Name,
    pub ty: Expr,
    pub body: Expr,
}

/// Variables for the `count` parameters, as seen at binder depth `depth`.
/// Parameter `j` is `Var(depth - 1 - j)`.
fn params_at(count: usize, depth: usize) -> Vec<Expr> {
    (0..count).map(|j| Expr::var(depth - 1 - j)).collect()
}

impl InductiveDecl {
    /// Name of the recursor (eliminator) for this inductive.
    pub fn rec_name(&self) -> Name {
        format!("{}.rec", self.name)
    }

    /// The type of the inductive itself: `Π params, Sort level`.
    pub fn ind_type(&self) -> Expr {
        Expr::pi_all(self.params.clone(), Expr::sort(self.level))
    }

    /// The type of constructor `j`: `Π params fields, I params`.
    pub fn ctor_type(&self, j: usize) -> Expr {
        let ctor = &self.ctors[j];
        let p = self.params.len();
        let depth = p + ctor.fields.len();
        let result = Expr::apply(Expr::constant(&self.name), params_at(p, depth));
        let mut doms = self.params.clone();
        doms.extend(ctor.fields.iter().cloned());
        Expr::pi_all(doms, result)
    }

    /// For each field of `ctor`, whether it is a direct recursive occurrence
    /// `I params`. Field `i` is in the context of the parameters and fields `0..i`.
    pub(crate) fn recursive_fields(&self, ctor: &CtorDecl) -> Vec<bool> {
        let p = self.params.len();
        ctor.fields
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let (head, args) = ty.spine();
                let Expr::Const { name } = head else {
                    return false;
                };
                if *name != self.name || args.len() != p {
                    return false;
                }
                args.iter()
                    .enumerate()
                    .all(|(j, a)| **a == Expr::var(p + i - 1 - j))
            })
            .collect()
    }

    /// Checks strict positivity: `I` may occur in a field only as a direct
    /// recursive argument. Returns the first offending constructor, if any.
    pub(crate) fn positive_violation(&self) -> Option<Name> {
        self.ctors.iter().find_map(|ctor| {
            let rec = self.recursive_fields(ctor);
            let bad = ctor
                .fields
                .iter()
                .enumerate()
                .any(|(i, ty)| !rec[i] && mentions(ty, &self.name));
            bad.then(|| ctor.name.clone())
        })
    }

    /// The recursor type:
    ///
    /// `Π params, (motive : I params → Sort level), (minor_c for each ctor c), (t : I params), motive t`
    ///
    /// where `minor_c : Π fields, Π ihs, motive (c params fields)`, and there is
    /// one `ih : motive f` for each recursive field `f`.
    pub fn rec_type(&self) -> Expr {
        let p = self.params.len();
        let m = self.ctors.len();
        let ind_app = |depth: usize| Expr::apply(Expr::constant(&self.name), params_at(p, depth));

        let mut doms = self.params.clone();
        // Motive, bound at depth p.
        doms.push(Expr::pi(ind_app(p), Expr::sort(self.level)));
        // Minors, minor k bound at depth p + 1 + k.
        for (k, ctor) in self.ctors.iter().enumerate() {
            doms.push(self.minor_type(k, ctor));
        }
        // Target, bound at depth p + 1 + m.
        doms.push(ind_app(p + 1 + m));

        let depth = p + 2 + m;
        let body = Expr::app(Expr::var(depth - 1 - p), Expr::var(0));
        Expr::pi_all(doms, body)
    }

    /// Type of minor premise `k`. It is bound at depth `d0 = p + 1 + k`, and
    /// the motive is at level `p`.
    fn minor_type(&self, k: usize, ctor: &CtorDecl) -> Expr {
        let p = self.params.len();
        let d0 = p + 1 + k;
        let f = ctor.fields.len();
        let rec = self.recursive_fields(ctor);

        let mut doms: Vec<Expr> = Vec::new();
        // Field i is bound at depth d0 + i. Its stored type sees params at
        // indices shifted by (d0 - p) relative to the stored context.
        for (i, ty) in ctor.fields.iter().enumerate() {
            doms.push(shift(ty, i, d0 - p));
        }
        // One ih per recursive field, bound after all fields.
        let mut r = 0;
        for (i, is_rec) in rec.iter().enumerate() {
            if *is_rec {
                let depth = d0 + f + r;
                let motive = Expr::var(depth - 1 - p);
                let field = Expr::var(depth - 1 - (d0 + i));
                doms.push(Expr::app(motive, field));
                r += 1;
            }
        }

        let depth = d0 + f + r;
        let mut ctor_args = params_at(p, depth);
        ctor_args.extend((0..f).map(|i| Expr::var(depth - 1 - (d0 + i))));
        let result = Expr::app(
            Expr::var(depth - 1 - p),
            Expr::apply(Expr::constant(&ctor.name), ctor_args),
        );
        Expr::pi_all(doms, result)
    }
}
