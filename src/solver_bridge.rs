//! Phase 3: discharge linear-arithmetic obligations with tpt-telos's QF_LRA solver.
//!
//! The input is the contract IR from `tpt-mathl-core`. Each atom is `lhs ≤ rhs`,
//! `lhs < rhs` or `lhs = rhs`, where both sides are linear over rationals. Atoms
//! are combined with `And`. Anything else is rejected with `Unsupported`, never
//! guessed.
//!
//! Soundness. `tpt_telos_verifier::entails` decides entailment over the reals, so
//! `Ok` means the goal holds over the reals. This is a trusted extension to the
//! kernel's trusted base: the solver is trusted to be sound. The trace returned
//! with a success lists every constraint the solver was given, so the step can
//! be audited.
//!
//! Completeness. The solver is incomplete over the integers, and it fails closed
//! on nonlinear input. A `NotProved` result comes with a counter-example when the
//! solver finds one, and that counter-example is an integer model of the negated
//! goal.

use std::collections::{BTreeMap, HashMap};

use serde::{Deserialize, Serialize};
use tpt_mathl_core::LogicalExpr;
use tpt_telos_ir::{Constraint, Linear, Relation};
use tpt_telos_verifier::{counterexample, entails};

/// Why a discharge did not succeed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "error", rename_all = "snake_case")]
pub enum BridgeError {
    /// The obligation uses a construct the bridge does not translate (for example `Or`, `Not`, or a product of two variables).
    Unsupported { construct: String },
    /// A rational literal has denominator zero.
    DivisionByZero,
    /// A coefficient does not fit the solver's integer range.
    Overflow,
    /// The solver could not prove conjunct `index` of the goal.
    /// `counterexample` maps variables to an integer assignment that satisfies
    /// the premises and violates that conjunct. It is `None` when the solver finds
    /// no model.
    NotProved {
        index: usize,
        counterexample: Option<BTreeMap<String, i64>>,
    },
}

impl std::fmt::Display for BridgeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported { construct } => write!(f, "unsupported construct: {construct}"),
            Self::DivisionByZero => write!(f, "division by zero"),
            Self::Overflow => write!(f, "coefficient overflow"),
            Self::NotProved { index, .. } => write!(f, "goal conjunct {index} is not entailed"),
        }
    }
}

impl std::error::Error for BridgeError {}

/// A constraint as the solver saw it, in a form that can be serialized and compared.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstraintRecord {
    pub terms: Vec<(String, i64)>,
    pub constant: i64,
    pub relation: String,
}

/// One constraint given to the solver, and whether it came from a premise or the goal.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceEntry {
    pub role: String,
    pub constraint: ConstraintRecord,
}

/// A successful discharge, with the trace of what the solver was asked.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverCertificate {
    /// Number of goal conjuncts that were proved.
    pub conjuncts: usize,
    pub trace: Vec<TraceEntry>,
}

/// Proves `goal` from `premises` over the reals. Returns a trace on success.
pub fn discharge(
    premises: &[LogicalExpr],
    goal: &LogicalExpr,
) -> Result<SolverCertificate, BridgeError> {
    let mut premise_atoms = Vec::new();
    for p in premises {
        for atom in conjuncts(p)? {
            premise_atoms.push(to_constraint(atom)?);
        }
    }
    let mut goal_atoms = Vec::new();
    for g in conjuncts(goal)? {
        goal_atoms.push(to_constraint(g)?);
    }

    let mut trace = Vec::new();
    for c in &premise_atoms {
        trace.push(TraceEntry {
            role: "premise".into(),
            constraint: record(c),
        });
    }

    for (index, conclusion) in goal_atoms.iter().enumerate() {
        trace.push(TraceEntry {
            role: "goal".into(),
            constraint: record(conclusion),
        });
        if !entails(&premise_atoms, conclusion) {
            let model = counterexample(&premise_atoms, conclusion).map(sorted_model);
            return Err(BridgeError::NotProved {
                index,
                counterexample: model,
            });
        }
    }

    Ok(SolverCertificate {
        conjuncts: goal_atoms.len(),
        trace,
    })
}

fn sorted_model(m: HashMap<String, i64>) -> BTreeMap<String, i64> {
    m.into_iter().collect()
}

fn record(c: &Constraint) -> ConstraintRecord {
    let Constraint(lin, rel) = c;
    ConstraintRecord {
        terms: lin.terms.clone(),
        constant: lin.constant,
        relation: format!("{rel:?}"),
    }
}

/// Flattens nested `And` into its atomic conjuncts. Anything other than `And`
/// and atoms is rejected.
fn conjuncts(e: &LogicalExpr) -> Result<Vec<&LogicalExpr>, BridgeError> {
    match e {
        LogicalExpr::And { parts } => {
            let mut out = Vec::new();
            for p in parts {
                out.extend(conjuncts(p)?);
            }
            Ok(out)
        }
        LogicalExpr::Le { .. } | LogicalExpr::Lt { .. } | LogicalExpr::Eq { .. } => Ok(vec![e]),
        other => Err(BridgeError::Unsupported {
            construct: connective_name(other).into(),
        }),
    }
}

fn connective_name(e: &LogicalExpr) -> &'static str {
    match e {
        LogicalExpr::Or { .. } => "or",
        LogicalExpr::Not { .. } => "not",
        LogicalExpr::Implies { .. } => "implies",
        LogicalExpr::Add { .. } => "add outside a comparison",
        LogicalExpr::Mul { .. } => "mul outside a comparison",
        LogicalExpr::Var { .. } => "variable outside a comparison",
        LogicalExpr::Rational { .. } => "literal outside a comparison",
        _ => "unknown",
    }
}

/// Converts an atom `lhs ⋈ rhs` to `(lhs - rhs) ⋈ 0` with integer coefficients.
fn to_constraint(atom: &LogicalExpr) -> Result<Constraint, BridgeError> {
    let (lhs, rhs, rel) = match atom {
        LogicalExpr::Le { lhs, rhs } => (lhs, rhs, Relation::Le),
        LogicalExpr::Lt { lhs, rhs } => (lhs, rhs, Relation::Lt),
        LogicalExpr::Eq { lhs, rhs } => (lhs, rhs, Relation::Eq),
        other => {
            return Err(BridgeError::Unsupported {
                construct: connective_name(other).into(),
            });
        }
    };
    let diff = linearize(lhs)?.sub(&linearize(rhs)?)?;
    diff.scale_to_integers().map(|lin| Constraint(lin, rel))
}

/// A rational number in lowest terms with a positive denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rat {
    n: i128,
    d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn overflow() -> BridgeError {
    BridgeError::Overflow
}

impl Rat {
    fn new(n: i128, d: i128) -> Result<Rat, BridgeError> {
        if d == 0 {
            return Err(BridgeError::DivisionByZero);
        }
        let g = gcd(n, d).max(1);
        let (n, d) = (n / g, d / g);
        Ok(if d < 0 {
            Rat { n: -n, d: -d }
        } else {
            Rat { n, d }
        })
    }

    fn add(self, o: Rat) -> Result<Rat, BridgeError> {
        let n = self
            .n
            .checked_mul(o.d)
            .and_then(|a| o.n.checked_mul(self.d).and_then(|b| a.checked_add(b)))
            .ok_or_else(overflow)?;
        let d = self.d.checked_mul(o.d).ok_or_else(overflow)?;
        Rat::new(n, d)
    }

    fn mul(self, o: Rat) -> Result<Rat, BridgeError> {
        let n = self.n.checked_mul(o.n).ok_or_else(overflow)?;
        let d = self.d.checked_mul(o.d).ok_or_else(overflow)?;
        Rat::new(n, d)
    }

    fn is_zero(self) -> bool {
        self.n == 0
    }
}

/// A linear expression over rationals: `Σ coeff·var + constant`.
#[derive(Debug, Clone, PartialEq)]
struct LinRat {
    terms: BTreeMap<String, Rat>,
    constant: Rat,
}

impl LinRat {
    fn constant(c: Rat) -> Self {
        LinRat {
            terms: BTreeMap::new(),
            constant: c,
        }
    }

    fn var(name: &str) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(name.to_string(), Rat { n: 1, d: 1 });
        LinRat {
            terms,
            constant: Rat { n: 0, d: 1 },
        }
    }

    fn add(mut self, other: &LinRat) -> Result<LinRat, BridgeError> {
        for (name, c) in &other.terms {
            let sum = match self.terms.get(name) {
                Some(prev) => prev.add(*c)?,
                None => *c,
            };
            self.terms.insert(name.clone(), sum);
        }
        self.constant = self.constant.add(other.constant)?;
        self.terms.retain(|_, c| !c.is_zero());
        Ok(self)
    }

    fn scale(&self, k: Rat) -> Result<LinRat, BridgeError> {
        let mut terms = BTreeMap::new();
        for (name, c) in &self.terms {
            let v = c.mul(k)?;
            if !v.is_zero() {
                terms.insert(name.clone(), v);
            }
        }
        Ok(LinRat {
            terms,
            constant: self.constant.mul(k)?,
        })
    }

    fn sub(&self, other: &LinRat) -> Result<LinRat, BridgeError> {
        self.clone().add(&other.scale(Rat { n: -1, d: 1 })?)
    }

    /// Multiplies by the lcm of all denominators, which gives integer coefficients.
    fn scale_to_integers(&self) -> Result<Linear, BridgeError> {
        let mut l: i128 = 1;
        for r in self.terms.values().chain(std::iter::once(&self.constant)) {
            let g = gcd(l, r.d);
            l = (l / g).checked_mul(r.d).ok_or_else(overflow)?;
        }
        let to_i64 = |r: &Rat| -> Result<i64, BridgeError> {
            let v = r.n.checked_mul(l / r.d).ok_or_else(overflow)?;
            i64::try_from(v).map_err(|_| overflow())
        };
        let terms = self
            .terms
            .iter()
            .map(|(name, c)| Ok((name.clone(), to_i64(c)?)))
            .collect::<Result<Vec<_>, BridgeError>>()?;
        Ok(Linear {
            terms,
            constant: to_i64(&self.constant)?,
            products: vec![],
        })
    }
}

/// Reduces a term to a linear expression over rationals. Multiplication is
/// allowed only when one side is a constant.
fn linearize(e: &LogicalExpr) -> Result<LinRat, BridgeError> {
    match e {
        LogicalExpr::Var { name } => Ok(LinRat::var(name)),
        LogicalExpr::Rational { num, den } => Ok(LinRat::constant(Rat::new(
            i128::from(*num),
            i128::from(*den),
        )?)),
        LogicalExpr::Add { lhs, rhs } => linearize(lhs)?.add(&linearize(rhs)?),
        LogicalExpr::Mul { lhs, rhs } => {
            let (l, r) = (linearize(lhs)?, linearize(rhs)?);
            if l.terms.is_empty() {
                r.scale(l.constant)
            } else if r.terms.is_empty() {
                l.scale(r.constant)
            } else {
                Err(BridgeError::Unsupported {
                    construct: "nonlinear multiplication".into(),
                })
            }
        }
        other => Err(BridgeError::Unsupported {
            construct: connective_name(other).into(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn var(name: &str) -> LogicalExpr {
        LogicalExpr::Var { name: name.into() }
    }

    fn int(n: i64) -> LogicalExpr {
        LogicalExpr::Rational { num: n, den: 1 }
    }

    fn le(lhs: LogicalExpr, rhs: LogicalExpr) -> LogicalExpr {
        LogicalExpr::Le {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    fn ge(lhs: LogicalExpr, rhs: LogicalExpr) -> LogicalExpr {
        le(rhs, lhs)
    }

    fn mul(lhs: LogicalExpr, rhs: LogicalExpr) -> LogicalExpr {
        LogicalExpr::Mul {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    fn add(lhs: LogicalExpr, rhs: LogicalExpr) -> LogicalExpr {
        LogicalExpr::Add {
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    fn frac(num: i64, den: i64) -> LogicalExpr {
        LogicalExpr::Rational { num, den }
    }

    #[test]
    fn entailed_bound_is_proved_and_traced() {
        // x ≥ 5 ⊢ x ≥ 3
        let cert = discharge(&[ge(var("x"), int(5))], &ge(var("x"), int(3))).unwrap();
        assert_eq!(cert.conjuncts, 1);
        assert_eq!(cert.trace.len(), 2);
        assert_eq!(cert.trace[0].role, "premise");
        assert_eq!(cert.trace[1].role, "goal");
    }

    #[test]
    fn rational_step_bound_is_proved() {
        // Gradient step x1 = x0 - (1/4)·g with g ≥ 0 gives x1 ≤ x0.
        let x1 = add(var("x0"), mul(frac(-1, 4), var("g")));
        let goal = le(x1, var("x0"));
        let premises = [ge(var("g"), int(0))];
        discharge(&premises, &goal).expect("x1 ≤ x0 follows from g ≥ 0");
    }

    #[test]
    fn non_entailed_goal_returns_counterexample() {
        // x ≥ 0 does not entail x ≥ 3.
        let err = discharge(&[ge(var("x"), int(0))], &ge(var("x"), int(3))).unwrap_err();
        match err {
            BridgeError::NotProved {
                index,
                counterexample,
            } => {
                assert_eq!(index, 0);
                let model = counterexample.expect("a model exists");
                assert!(model["x"] < 3 && model["x"] >= 0, "model {model:?}");
            }
            other => panic!("expected NotProved, got {other:?}"),
        }
    }

    #[test]
    fn conjunctions_are_checked_one_by_one() {
        let goal = LogicalExpr::And {
            parts: vec![ge(var("x"), int(1)), ge(var("x"), int(9))],
        };
        let err = discharge(&[ge(var("x"), int(5))], &goal).unwrap_err();
        assert!(matches!(err, BridgeError::NotProved { index: 1, .. }));
    }

    #[test]
    fn disjunction_is_unsupported_not_guessed() {
        let goal = LogicalExpr::Or {
            parts: vec![ge(var("x"), int(0))],
        };
        assert!(matches!(
            discharge(&[], &goal),
            Err(BridgeError::Unsupported { .. })
        ));
    }

    #[test]
    fn nonlinear_product_is_rejected() {
        let goal = le(mul(var("x"), var("y")), int(0));
        assert!(matches!(
            discharge(&[], &goal),
            Err(BridgeError::Unsupported { .. })
        ));
    }

    #[test]
    fn zero_denominator_is_rejected() {
        let goal = le(frac(1, 0), int(0));
        assert_eq!(discharge(&[], &goal), Err(BridgeError::DivisionByZero));
    }

    #[test]
    fn trace_is_deterministic() {
        let p = [ge(var("x"), int(5))];
        let g = ge(var("x"), int(3));
        assert_eq!(discharge(&p, &g).unwrap(), discharge(&p, &g).unwrap());
    }
}
