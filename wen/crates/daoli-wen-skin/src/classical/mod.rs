//! The classical skin (文言皮): a third surface over the same checked nodes,
//! written in bracketless classical Chinese.
//!
//! Stage 0 covers **signatures**: an item's universe parameters, its telescope
//! of data and hypotheses and its conclusion; a definition's parameters and
//! type; an inductive's parameters, arity and constructor types. Proof bodies
//! and the item metadata (reach, wall, shown or hidden) are not said yet.
//! `CLASSICAL.md` beside the crate manifest is the grammar: every rule the
//! modules below implement is written there with the reason it has one
//! reading.
//!
//! * [`lex`] splits text into words by longest match over the keyword table,
//!   the registered names ([`Lexicon`]) and two open word classes.
//! * [`unit_signatures_to_classical`] says the signature of every item of a
//!   committed unit from its nodes.
//! * [`parse_signature`] reads such text into the skin-independent surface
//!   tree, and accepts it only when [`readings`], a second reader that tries
//!   every segmentation into words and every derivation, finds exactly one
//!   (rule A1: a text with two legal readings is refused, never guessed);
//!   [`ClassicalItem::graft`] puts it in the place of a declaration's
//!   bracketed signature, so that the ordinary elaborator and the store judge
//!   whether the classical text says the same thing: the unit's
//!   [`daoli_wen_ti::FaceId`] and [`daoli_wen_ti::RootId`] must come out bit
//!   for bit.
//!
//! No brackets, no ASCII, no `->`, `=>`, `:`, `@`; the only marks are
//! `。，、；`. Grouping comes from particles, fixed order and naming steps.

mod lexer;
mod notation;
mod parser;
mod printer;
mod readings;

use alloc::string::String;
use core::fmt;

pub use lexer::{
    ck_text, is_local_name, lex, local_name, numeral, numeral_value, Ck, Lexicon, Tok, Token, CLASSICAL_KEYWORDS,
    BRANCHES, MAX_LOCAL_NAMES, STEMS,
};
pub use parser::{parse_signature, parse_signature_deterministic, ClassicalItem, SigKind, MAX_CLASSICAL_NESTING};
pub use readings::{readings, Readings, READINGS_BUDGET};
pub use notation::{Admission, Note, NoteClass, Notation, Omit, TRUNK_NOTATION};
pub use printer::{
    render, signature_to_classical, signature_with, unit_signatures_to_classical, unit_signatures_with, ClassicalSig,
    NamingKind,
};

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
