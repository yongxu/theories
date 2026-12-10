//! Errors of the skin.

use alloc::string::String;
use core::fmt;

use daoli_wen_li::Rejection;
use daoli_wen_ti::{CommitError, TiError};

/// Why the skin refused, or why the store refused what the skin built.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SkinError {
    /// Bad characters or an unterminated string (`pos` is a byte offset).
    Lex { pos: usize, msg: String },
    /// Text that is not a `.wenz` unit, declaration or term.
    Parse { pos: usize, msg: String },
    /// A declaration that cannot be lowered (unbound name, bad `析`, …).
    Elab { unit: String, decl: String, msg: String },
    /// Layer 0 refused to seal the workspace.
    Close { unit: String, error: TiError },
    /// The store (its gates or the law) refused the sealed unit.
    Commit {
        unit: String,
        decl: Option<String>,
        error: CommitError<Rejection>,
    },
    /// The side table refused a registration (a name or unit id used twice …).
    Table { msg: String },
    /// A unit cannot be printed (unknown face, a shape no surface form gives …).
    Print { msg: String },
}

impl fmt::Display for SkinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}
