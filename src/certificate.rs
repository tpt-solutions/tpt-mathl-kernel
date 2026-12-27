//! Deterministic proof certificates.
//!
//! A certificate records what was proved (the normalized statement), a digest
//! of the exact proof term, and the axioms the proof depends on. The same term
//! always gives byte-identical JSON.

use serde::{Deserialize, Serialize};

use crate::ast::{Expr, ProofTerm};

/// Current certificate format version.
pub const CERTIFICATE_FORMAT: u32 = 1;

/// The result of a successful verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Certificate {
    /// Format version, so consumers can reject unknown layouts.
    pub format: u32,
    /// The normal form of the statement that was proved.
    pub statement: Expr,
    /// 64-bit FNV-1a digest of the canonical JSON of the proof term, in hex.
    pub term_digest: String,
    /// Names of the axioms the proof uses, sorted.
    pub axioms_used: Vec<String>,
}

impl Certificate {
    /// Canonical JSON. Field order is fixed, so output is deterministic.
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("certificate fields always serialize")
    }
}

/// FNV-1a over the canonical JSON of `term`. Unlike `DefaultHasher`, its output
/// is specified and stable across Rust releases.
pub fn digest(term: &ProofTerm) -> String {
    let bytes = serde_json::to_vec(term).expect("proof terms always serialize");
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}
