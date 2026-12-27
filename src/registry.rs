//! Axiom and declaration registry.
//!
//! Setup is a two-phase process. A `KernelBuilder` collects declarations. `freeze`
//! type-checks all of them and returns an immutable `Kernel`. A `Kernel` has no
//! mutable state, so `verify` can take it by shared reference from any thread.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::ast::{Axiom, AxiomId, Expr, Name};
use crate::decl::{CtorDecl, Definition, InductiveDecl};
use crate::error::VerificationError;
use crate::term::constants_in;
use crate::typechecker::Checker;

/// What a global name refers to, with its index into the kernel's tables.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConstKind {
    Axiom(usize),
    Definition(usize),
    Inductive(usize),
    /// Constructor `j` of inductive `i`.
    Constructor(usize, usize),
    /// Recursor of inductive `i`.
    Recursor(usize),
}

/// A global name together with its type. Types are computed once, at freeze.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ConstInfo {
    pub(crate) kind: ConstKind,
    pub(crate) ty: Expr,
}

/// Errors from declaring things and from `freeze`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "error", rename_all = "snake_case")]
pub enum KernelError {
    /// Two declarations (or a derived constructor/recursor) share a name.
    DuplicateName { name: Name },
    /// A definition or axiom is ill-typed.
    InvalidDeclaration {
        name: Name,
        cause: VerificationError,
    },
    /// An inductive has a constructor field that occurs negatively, or is not a direct recursive argument.
    NotPositive { inductive: Name, constructor: Name },
    /// A parameter or field lives in a universe above its inductive's level.
    UniverseTooLarge {
        inductive: Name,
        constructor: Option<Name>,
    },
    /// A definition refers to itself through other definitions.
    DefinitionCycle { name: Name },
    /// An inductive declaration is structurally ill-formed.
    Malformed { name: Name, reason: String },
    /// The domain already holds as many axioms as its limit allows.
    DomainLimitExceeded {
        domain: String,
        limit: usize,
        used: usize,
    },
}

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DuplicateName { name } => write!(f, "duplicate name `{name}`"),
            Self::InvalidDeclaration { name, cause } => {
                write!(f, "invalid declaration `{name}`: {cause}")
            }
            Self::NotPositive {
                inductive,
                constructor,
            } => {
                write!(
                    f,
                    "`{inductive}` is not strictly positive in `{constructor}`"
                )
            }
            Self::UniverseTooLarge {
                inductive,
                constructor,
            } => {
                write!(f, "universe too large in `{inductive}` {:?}", constructor)
            }
            Self::DefinitionCycle { name } => write!(f, "definition `{name}` is cyclic"),
            Self::Malformed { name, reason } => write!(f, "malformed `{name}`: {reason}"),
            Self::DomainLimitExceeded {
                domain,
                limit,
                used,
            } => {
                write!(f, "domain `{domain}` has {used} axioms, limit is {limit}")
            }
        }
    }
}

impl std::error::Error for KernelError {}

/// Errors from importing a library. Its declarations are checked at freeze.
pub type ImportError = KernelError;

/// A declaration that a library can contribute.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "decl", rename_all = "snake_case")]
pub enum Declaration {
    Axiom(Axiom),
    Definition(Definition),
    Inductive(InductiveDecl),
}

/// A named bundle of declarations, such as a domain's standard library.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Library {
    pub name: String,
    pub declarations: Vec<Declaration>,
}

/// Mutable setup phase. Consumed by `freeze`.
#[derive(Debug, Default)]
pub struct KernelBuilder {
    axioms: Vec<Axiom>,
    definitions: Vec<Definition>,
    inductives: Vec<InductiveDecl>,
    domain_limits: BTreeMap<String, usize>,
}

impl KernelBuilder {
    /// A builder preloaded with the built-in `Nat` inductive (spec §5.1).
    pub fn new() -> Self {
        let nat = InductiveDecl {
            name: "Nat".into(),
            params: vec![],
            level: 0,
            ctors: vec![
                CtorDecl {
                    name: "Nat.zero".into(),
                    fields: vec![],
                },
                CtorDecl {
                    name: "Nat.succ".into(),
                    fields: vec![Expr::constant("Nat")],
                },
            ],
        };
        KernelBuilder {
            inductives: vec![nat],
            ..Default::default()
        }
    }

    /// Registers an axiom. Its type is checked at freeze.
    pub fn register_axiom(&mut self, axiom: Axiom) -> AxiomId {
        self.axioms.push(axiom);
        AxiomId(self.axioms.len() - 1)
    }

    /// Registers a definition. Its body is checked at freeze.
    pub fn register_definition(&mut self, def: Definition) {
        self.definitions.push(def);
    }

    /// Registers an inductive type. Its constructors are checked at freeze.
    pub fn register_inductive(&mut self, decl: InductiveDecl) {
        self.inductives.push(decl);
    }

    /// Caps the number of axioms a domain may register (spec §13.2).
    pub fn set_domain_limit(&mut self, domain: impl Into<String>, max_axioms: usize) {
        self.domain_limits.insert(domain.into(), max_axioms);
    }

    /// Names already declared, including derived constructors and recursors.
    fn declared_names(&self) -> BTreeSet<Name> {
        let mut names = BTreeSet::new();
        names.extend(self.axioms.iter().map(|a| a.name.clone()));
        names.extend(self.definitions.iter().map(|d| d.name.clone()));
        for ind in &self.inductives {
            names.insert(ind.name.clone());
            names.insert(ind.rec_name());
            names.extend(ind.ctors.iter().map(|c| c.name.clone()));
        }
        names
    }

    /// Adds every declaration of `lib`. Duplicate names are rejected here.
    /// Types are checked at freeze, so no partial kernel is needed.
    pub fn import_library(&mut self, lib: &Library) -> Result<(), ImportError> {
        let mut taken = self.declared_names();
        for decl in &lib.declarations {
            let names: Vec<Name> = match decl {
                Declaration::Axiom(a) => vec![a.name.clone()],
                Declaration::Definition(d) => vec![d.name.clone()],
                Declaration::Inductive(i) => {
                    let mut v = vec![i.name.clone(), i.rec_name()];
                    v.extend(i.ctors.iter().map(|c| c.name.clone()));
                    v
                }
            };
            for n in names {
                if !taken.insert(n.clone()) {
                    return Err(KernelError::DuplicateName { name: n });
                }
            }
        }
        for decl in lib.declarations.iter().cloned() {
            match decl {
                Declaration::Axiom(a) => {
                    self.register_axiom(a);
                }
                Declaration::Definition(d) => self.register_definition(d),
                Declaration::Inductive(i) => self.register_inductive(i),
            }
        }
        Ok(())
    }

    /// Type-checks every declaration and freezes the registry.
    pub fn freeze(self) -> Result<Kernel, KernelError> {
        let mut consts: BTreeMap<Name, ConstInfo> = BTreeMap::new();
        let mut add = |name: &Name, info: ConstInfo| -> Result<(), KernelError> {
            if consts.insert(name.clone(), info).is_some() {
                return Err(KernelError::DuplicateName { name: name.clone() });
            }
            Ok(())
        };
        for (i, ax) in self.axioms.iter().enumerate() {
            add(
                &ax.name,
                ConstInfo {
                    kind: ConstKind::Axiom(i),
                    ty: ax.ty.clone(),
                },
            )?;
        }
        for (i, d) in self.definitions.iter().enumerate() {
            add(
                &d.name,
                ConstInfo {
                    kind: ConstKind::Definition(i),
                    ty: d.ty.clone(),
                },
            )?;
        }
        for (i, ind) in self.inductives.iter().enumerate() {
            add(
                &ind.name,
                ConstInfo {
                    kind: ConstKind::Inductive(i),
                    ty: ind.ind_type(),
                },
            )?;
            for (j, c) in ind.ctors.iter().enumerate() {
                add(
                    &c.name,
                    ConstInfo {
                        kind: ConstKind::Constructor(i, j),
                        ty: ind.ctor_type(j),
                    },
                )?;
            }
            add(
                &ind.rec_name(),
                ConstInfo {
                    kind: ConstKind::Recursor(i),
                    ty: ind.rec_type(),
                },
            )?;
        }

        let mut per_domain: BTreeMap<String, usize> = BTreeMap::new();
        for ax in &self.axioms {
            if let Some(d) = &ax.domain {
                *per_domain.entry(d.clone()).or_default() += 1;
            }
        }
        for (domain, used) in &per_domain {
            if let Some(&limit) = self.domain_limits.get(domain) {
                if *used > limit {
                    return Err(KernelError::DomainLimitExceeded {
                        domain: domain.clone(),
                        limit,
                        used: *used,
                    });
                }
            }
        }

        let kernel = Kernel {
            axioms: self.axioms,
            definitions: self.definitions,
            inductives: self.inductives,
            consts,
            domain_limits: self.domain_limits,
        };
        kernel.validate()?;
        Ok(kernel)
    }
}

/// An immutable, type-checked set of declarations. Safe to share across threads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Kernel {
    axioms: Vec<Axiom>,
    definitions: Vec<Definition>,
    inductives: Vec<InductiveDecl>,
    consts: BTreeMap<Name, ConstInfo>,
    domain_limits: BTreeMap<String, usize>,
}

impl Kernel {
    /// Every registered axiom, in registration order.
    pub fn list_axioms(&self) -> &[Axiom] {
        &self.axioms
    }

    /// Looks up one axiom by id.
    pub fn axiom(&self, id: AxiomId) -> Option<&Axiom> {
        self.axioms.get(id.0)
    }

    /// Axioms that belong to `domain`, in registration order.
    pub fn axioms_in_domain(&self, domain: &str) -> Vec<&Axiom> {
        self.axioms
            .iter()
            .filter(|a| a.domain.as_deref() == Some(domain))
            .collect()
    }

    /// Declared inductive types, in registration order. `Nat` comes first.
    pub fn inductives(&self) -> &[InductiveDecl] {
        &self.inductives
    }

    /// Declared definitions, in registration order.
    pub fn definitions(&self) -> &[Definition] {
        &self.definitions
    }

    /// The declared type of a global name, if it exists.
    pub fn type_of_constant(&self, name: &str) -> Option<&Expr> {
        self.consts.get(name).map(|c| &c.ty)
    }

    /// Configured axiom limit for a domain, if any.
    pub fn domain_limit(&self, domain: &str) -> Option<usize> {
        self.domain_limits.get(domain).copied()
    }

    pub(crate) fn info(&self, name: &str) -> Option<&ConstInfo> {
        self.consts.get(name)
    }

    /// All global names with their info, in name order.
    pub(crate) fn constants(&self) -> impl Iterator<Item = (&Name, &ConstInfo)> {
        self.consts.iter()
    }

    pub(crate) fn definition(&self, i: usize) -> &Definition {
        &self.definitions[i]
    }

    pub(crate) fn inductive(&self, i: usize) -> &InductiveDecl {
        &self.inductives[i]
    }

    /// Checks every declaration against the frozen table.
    fn validate(&self) -> Result<(), KernelError> {
        let checker = Checker::new(self);

        for ind in &self.inductives {
            validate_inductive(&checker, ind)?;
        }

        for ax in &self.axioms {
            checker
                .check_type_closed(&ax.ty)
                .map_err(|e| KernelError::InvalidDeclaration {
                    name: ax.name.clone(),
                    cause: VerificationError::AxiomViolation {
                        axiom: ax.name.clone(),
                        reason: Box::new(e),
                    },
                })?;
        }

        self.check_definition_acyclic()?;
        for def in &self.definitions {
            let fail = |cause| KernelError::InvalidDeclaration {
                name: def.name.clone(),
                cause,
            };
            checker.check_type_closed(&def.ty).map_err(fail)?;
            checker.check_closed(&def.body, &def.ty).map_err(fail)?;
        }
        Ok(())
    }

    /// Rejects definitions that refer to themselves, directly or indirectly.
    /// Acyclic definitions make unfolding terminate.
    fn check_definition_acyclic(&self) -> Result<(), KernelError> {
        #[derive(Clone, Copy, PartialEq)]
        enum Mark {
            Open,
            Done,
        }
        let index: BTreeMap<&str, usize> = self
            .definitions
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name.as_str(), i))
            .collect();
        let edges: Vec<Vec<usize>> = self
            .definitions
            .iter()
            .map(|d| {
                let mut names = Vec::new();
                constants_in(&d.body, &mut names);
                constants_in(&d.ty, &mut names);
                names
                    .iter()
                    .filter_map(|n| index.get(n.as_str()).copied())
                    .collect()
            })
            .collect();

        fn visit(i: usize, edges: &[Vec<usize>], marks: &mut [Option<Mark>]) -> Option<usize> {
            match marks[i] {
                Some(Mark::Done) => return None,
                Some(Mark::Open) => return Some(i),
                None => {}
            }
            marks[i] = Some(Mark::Open);
            for &j in &edges[i] {
                if let Some(bad) = visit(j, edges, marks) {
                    return Some(bad);
                }
            }
            marks[i] = Some(Mark::Done);
            None
        }

        let mut marks = vec![None; self.definitions.len()];
        for i in 0..self.definitions.len() {
            if let Some(bad) = visit(i, &edges, &mut marks) {
                return Err(KernelError::DefinitionCycle {
                    name: self.definitions[bad].name.clone(),
                });
            }
        }
        Ok(())
    }
}

/// Checks universe levels, arities and positivity of one inductive.
fn validate_inductive(checker: &Checker<'_>, ind: &InductiveDecl) -> Result<(), KernelError> {
    let level = ind.level;
    let malformed = |reason: &str| KernelError::Malformed {
        name: ind.name.clone(),
        reason: reason.into(),
    };

    // Parameters: each must be a type. Their universe is unconstrained, as in
    // `List (A : Type₀) : Type₀`, where A's own type is Type₁.
    let mut ctx: Vec<Expr> = Vec::new();
    for param in &ind.params {
        checker
            .sort_level_in(&mut ctx, param)
            .map_err(|_| malformed("parameter is not a type"))?;
        ctx.push(param.clone());
    }

    // Fields: each must be a type in the universe `level` or below (predicativity),
    // in the context of params and earlier fields.
    for ctor in &ind.ctors {
        let mut ctx = ind.params.clone();
        for field in &ctor.fields {
            let l = checker
                .sort_level_in(&mut ctx, field)
                .map_err(|_| malformed("constructor field is not a type"))?;
            if l > level {
                return Err(KernelError::UniverseTooLarge {
                    inductive: ind.name.clone(),
                    constructor: Some(ctor.name.clone()),
                });
            }
            ctx.push(field.clone());
        }
    }

    if let Some(constructor) = ind.positive_violation() {
        return Err(KernelError::NotPositive {
            inductive: ind.name.clone(),
            constructor,
        });
    }
    Ok(())
}
