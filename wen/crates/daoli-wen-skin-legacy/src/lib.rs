//! `daoli-wen-skin-legacy` — frozen compatibility crate for the legacy
//! bracketless classical Chinese signature skin (文言皮).
//!
//! Extracted from `daoli-wen-skin::classical::{lexer,parser,printer,readings,notation,complete}`
//! (pre-split snapshot: `refs/salvage/wen-skin-art-pre-archive-20261225`) so
//! that live `daoli-wen-skin` can focus on `.wenz` and `.gwen`
//! (`classical::general`) while keeping existing signature round-trip tests and
//! transcripts working unchanged.
//!
//! `src/tm.rs` and `src/engine.rs` are frozen private snapshots of the working
//! term and trusting inferencer from that commit so this crate does not depend
//! on private internals of `daoli-wen-skin`.
//!
//! `no_std`, `alloc`, `#![forbid(unsafe_code)]`, zero floating point.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod complete;
mod engine;
mod lexer;
mod notation;
mod parser;
mod printer;
mod readings;
mod tm;

use alloc::string::String;
use core::fmt;

pub use complete::{
    complete_item, level_to_ast, CompletionKind, CompletionRecord, RawBinder, RawItem, RawTerm,
};
pub use lexer::{
    ck_text, is_local_name, lex, local_name, numeral, numeral_value, Ck, Lexicon, Tok, Token,
    BRANCHES, CLASSICAL_KEYWORDS, MAX_LOCAL_NAMES, STEMS,
};
pub use notation::{Admission, Note, NoteClass, Notation, Omit, TRUNK_NOTATION};
pub use parser::{
    parse_raw_signature, parse_raw_signature_deterministic, parse_signature,
    parse_signature_deterministic, ClassicalItem, SigKind, MAX_CLASSICAL_NESTING,
};
pub use printer::{
    render, signature_to_classical, signature_with, unit_signatures_to_classical,
    unit_signatures_with, ClassicalSig, NamingKind,
};
pub use readings::{
    count_clause_derivations, raw_readings, readings, RawReadings, Readings, READINGS_BUDGET,
};

/// Frozen cap matching `daoli_wen_skin::ast::MAX_LEVEL_LIT` at split time.
pub(crate) const MAX_LEVEL_LIT: u32 = 128;

/// A refusal of the classical skin. `code` is one of the `E-CLS-…` codes of
/// `CLASSICAL.md`; `pos` is a byte offset into the text (0 when the refusal
/// is about nodes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassicalError {
    pub code: &'static str,
    pub pos: usize,
    pub msg: String,
}

impl fmt::Display for ClassicalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at {}: {}", self.code, self.pos, self.msg)
    }
}
