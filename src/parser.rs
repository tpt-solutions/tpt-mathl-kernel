//! Serialization of terms and proof terms as JSON.
//!
//! This format is for machines. It is not human-facing. Errors are structured,
//! with the line and column of the failure.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::ast::{Expr, ProofTerm};

/// A malformed input, with the position where parsing failed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParseError {
    pub line: usize,
    pub column: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "parse error at {}:{}: {}",
            self.line, self.column, self.message
        )
    }
}

impl std::error::Error for ParseError {}

fn to_parse_error(e: serde_json::Error) -> ParseError {
    ParseError {
        line: e.line(),
        column: e.column(),
        message: e.to_string(),
    }
}

/// Parses a proof term from JSON.
pub fn parse_proof_term(json: &str) -> Result<ProofTerm, ParseError> {
    serde_json::from_str(json).map_err(to_parse_error)
}

/// Parses a bare expression from JSON.
pub fn parse_expr(json: &str) -> Result<Expr, ParseError> {
    serde_json::from_str(json).map_err(to_parse_error)
}

/// Serializes a proof term to canonical JSON.
pub fn proof_term_to_json(term: &ProofTerm) -> String {
    serde_json::to_string(term).expect("proof terms always serialize")
}

/// Serializes an expression to canonical JSON.
pub fn expr_to_json(expr: &Expr) -> String {
    serde_json::to_string(expr).expect("expressions always serialize")
}
