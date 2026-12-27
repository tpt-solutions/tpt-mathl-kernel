//! Local stub of `tpt-mathl-core`, the contract IR, until the tpt-mathl
//! workspace exists. Replace this crate with the real dependency then.
//!
//! Only the shape the kernel needs is defined here: a contract is a named set
//! of pre- and postconditions over a logical expression language.

use serde::{Deserialize, Serialize};

/// Logical expressions over real-valued variables (QF_LRA plus connectives).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum LogicalExpr {
    /// A named real variable.
    Var {
        name: String,
    },
    /// A rational literal, stored as numerator/denominator.
    Rational {
        num: i64,
        den: i64,
    },
    Add {
        lhs: Box<LogicalExpr>,
        rhs: Box<LogicalExpr>,
    },
    Mul {
        lhs: Box<LogicalExpr>,
        rhs: Box<LogicalExpr>,
    },
    Le {
        lhs: Box<LogicalExpr>,
        rhs: Box<LogicalExpr>,
    },
    Lt {
        lhs: Box<LogicalExpr>,
        rhs: Box<LogicalExpr>,
    },
    Eq {
        lhs: Box<LogicalExpr>,
        rhs: Box<LogicalExpr>,
    },
    And {
        parts: Vec<LogicalExpr>,
    },
    Or {
        parts: Vec<LogicalExpr>,
    },
    Not {
        inner: Box<LogicalExpr>,
    },
    Implies {
        premise: Box<LogicalExpr>,
        conclusion: Box<LogicalExpr>,
    },
}

/// A function contract: preconditions and postconditions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Contract {
    pub name: String,
    pub requires: Vec<LogicalExpr>,
    pub ensures: Vec<LogicalExpr>,
}
