//! Core syntax: terms, types, proof terms, obligations and source spans.
//!
//! Terms and types share one language (as in CIC). Variables are de Bruijn
//! indices, so terms are alpha-equivalent exactly when they are `==`.

use serde::{Deserialize, Serialize};

/// Name of a global constant (axiom, definition, inductive, constructor, recursor).
pub type Name = String;

/// A term or type of the kernel's type theory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Expr {
    /// Bound variable, de Bruijn index (0 = innermost binder).
    Var { index: usize },
    /// Universe `Type_level`. Levels run 0..=2 (spec §5.1).
    Sort { level: u32 },
    /// Dependent function type `Π (x : domain), codomain`.
    Pi {
        domain: Box<Expr>,
        codomain: Box<Expr>,
    },
    /// Abstraction `λ (x : domain), body`.
    Lam { domain: Box<Expr>, body: Box<Expr> },
    /// Application.
    App { func: Box<Expr>, arg: Box<Expr> },
    /// Global constant.
    Const { name: Name },
    /// Propositional equality type `Eq ty lhs rhs`.
    Eq {
        ty: Box<Expr>,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Reflexivity `refl ty term : Eq ty term term`.
    Refl { ty: Box<Expr>, term: Box<Expr> },
    /// Equality eliminator (J). `motive : Π (b : ty), Eq ty lhs b → Sort l`,
    /// `base : motive lhs (refl lhs)`, `proof : Eq ty lhs rhs`.
    /// Reduces to `base` when `proof` is `refl`.
    J {
        ty: Box<Expr>,
        lhs: Box<Expr>,
        motive: Box<Expr>,
        base: Box<Expr>,
        rhs: Box<Expr>,
        proof: Box<Expr>,
    },
    /// Quotient type `Quot ty rel`, where `rel : ty → ty → Sort 0`.
    Quot { ty: Box<Expr>, rel: Box<Expr> },
    /// Quotient introduction `Quot.mk ty rel term`.
    QuotMk {
        ty: Box<Expr>,
        rel: Box<Expr>,
        term: Box<Expr>,
    },
    /// Quotient eliminator `Quot.lift`. Reduces `lift func proof (mk a)` to `func a`.
    QuotLift {
        ty: Box<Expr>,
        rel: Box<Expr>,
        codomain: Box<Expr>,
        func: Box<Expr>,
        proof: Box<Expr>,
        target: Box<Expr>,
    },
    /// An unfilled sub-obligation. Type-checking it fails with
    /// `UnresolvedObligation`; `propose` collects it.
    Hole { name: Name, goal: Box<Expr> },
}

/// Types and terms share one syntax. This alias documents intent at call sites.
pub type Type = Expr;

impl Expr {
    pub fn var(index: usize) -> Self {
        Expr::Var { index }
    }

    pub fn sort(level: u32) -> Self {
        Expr::Sort { level }
    }

    pub fn constant(name: impl Into<Name>) -> Self {
        Expr::Const { name: name.into() }
    }

    pub fn pi(domain: Expr, codomain: Expr) -> Self {
        Expr::Pi {
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }

    pub fn lam(domain: Expr, body: Expr) -> Self {
        Expr::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }

    pub fn app(func: Expr, arg: Expr) -> Self {
        Expr::App {
            func: Box::new(func),
            arg: Box::new(arg),
        }
    }

    /// Applies `func` to each argument in order.
    pub fn apply(func: Expr, args: impl IntoIterator<Item = Expr>) -> Self {
        args.into_iter().fold(func, Expr::app)
    }

    /// Builds `Π d0, Π d1, ..., body`. `domains[0]` is the outermost binder, and
    /// each domain is relative to the binders before it.
    pub fn pi_all(domains: Vec<Expr>, body: Expr) -> Self {
        domains
            .into_iter()
            .rev()
            .fold(body, |acc, d| Expr::pi(d, acc))
    }

    /// Splits an application spine into its head and arguments.
    pub fn spine(&self) -> (&Expr, Vec<&Expr>) {
        let mut args = Vec::new();
        let mut cur = self;
        while let Expr::App { func, arg } = cur {
            args.push(&**arg);
            cur = func;
        }
        args.reverse();
        (cur, args)
    }
}

/// A proof term, optionally with the statement it is claimed to prove.
///
/// Verification infers the type of `term`. If `goal` is set, the inferred type
/// must be definitionally equal to it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofTerm {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<Expr>,
    pub term: Expr,
}

impl ProofTerm {
    pub fn new(term: Expr) -> Self {
        ProofTerm { goal: None, term }
    }

    pub fn with_goal(goal: Expr, term: Expr) -> Self {
        ProofTerm {
            goal: Some(goal),
            term,
        }
    }
}

/// A sub-goal left open by a partial proof term.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Obligation {
    pub name: Name,
    /// The statement to prove. Relative to `context`.
    pub goal: Expr,
    /// Types of the binders in scope at the hole, outermost first.
    /// Each entry is relative to the entries before it.
    pub context: Vec<Expr>,
}

/// Location of a node, as the path of child indices from the root term.
///
/// The kernel works on JSON proof terms, so byte offsets are not available.
/// Each child index follows the field order of the `Expr` variant: `Pi` and `Lam`
/// use 0 = domain, 1 = body. `App` uses 0 = function, 1 = argument.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Span {
    pub path: Vec<u32>,
}

/// An axiom: a named, typed assumption registered during kernel setup.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Axiom {
    pub name: Name,
    /// Domain that owns the axiom (e.g. "tpt-mathl-ml"). Used for per-domain limits.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub domain: Option<String>,
    pub ty: Expr,
}

/// Index of an axiom in the frozen kernel's axiom list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct AxiomId(pub usize);
