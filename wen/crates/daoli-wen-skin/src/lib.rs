//! `daoli-wen-skin` — Wen Layer 2 reversible surface skin (皮).
//!
//! The skin turns `.wenz` text into sealed units of the logic-blind membrane
//! (`daoli-wen-ti`, Layer 0) checked by the judgment law (`daoli-wen-li`,
//! Layer 1), and turns admitted units back into text:
//!
//! * [`parse_wenz`] reads top-level `(子 ID|"zh"|"en" [(格 n)] decl…)` units in
//!   either skin ([`Skin::Zh`] or [`Skin::En`]); inside a declaration `子` is an
//!   ordinary identifier, never a new unit. [`parse_wenz_with_spans`] also
//!   records where declarations and their explicit parameters were written.
//! * [`elaborate_unit`] lowers one unit into a [`daoli_wen_ti::Yun`] of
//!   [`daoli_wen_li::Xing`] nodes and closes it: one item per declaration, an
//!   inductive as an item whose `Shown` body *is* its `Ind` node, `析` compiled
//!   to the recursor, and an import table holding only the earlier `Out` items
//!   the unit really cites. [`admit_unit`] then commits it to a
//!   `Store<Xing, WenLiLaw>`, which alone decides whether it is well typed.
//! * Every name lives in the [`SkinSideTable`], strictly outside the store: the
//!   bijection `(FaceId, ItemIdx) ↔ (zh, en)` plus recursor, constructor, unit and
//!   binder names.
//! * [`unit_to_wenz`] prints an admitted unit back in either skin. Re-parsing and
//!   re-elaborating the printed text from an empty store gives the same
//!   [`daoli_wen_ti::FaceId`] and [`daoli_wen_ti::RootId`], bit for bit.
//! * [`daoli_wen_gwen`] (separate crate) hosts the general formal Classical
//!   Chinese authoring layer (`.gwen`).
//!
//! `no_std`, no `unsafe`, no floating point; every recursion is bounded by
//! [`MAX_DEPTH`] and every reduction by a step budget, so a `wasm32` host cannot
//! be driven into stack exhaustion or an endless loop by any input.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[doc(hidden)]
pub mod ast;
#[doc(hidden)]
pub mod elab;
#[doc(hidden)]
pub mod engine;
#[doc(hidden)]
pub mod error;
#[doc(hidden)]
pub mod keywords;
mod lexer;
#[doc(hidden)]
pub mod parser;
#[doc(hidden)]
pub mod printer;
#[doc(hidden)]
pub mod table;
#[doc(hidden)]
pub mod tm;

pub use ast::{Arm, Binder, BodyKind, CtorAst, DeclAst, DualName, LevelAst, Term, UnitAst, WallTag};
pub use elab::{admit_source, admit_unit, elaborate_unit, inductive_tag, Elaborated, FORMAT_VERSION};
pub use error::SkinError;
pub use keywords::{Kw, Skin, KEYWORDS};
pub use lexer::{tokenize, Token, TokenKind};
pub use parser::{parse_term, parse_wenz, parse_wenz_with_spans, DeclSpans};
pub use printer::{
    candidate_to_wenz, to_wenz, to_wenz_en, to_wenz_zh, unit_to_wenz, zi_to_wenz,
};
pub use table::{CtorNames, ItemNames, NameRef, SkinSideTable, UnitNames};

/// Bound on nested elaboration, reduction and printing steps.
pub const MAX_DEPTH: u32 = 512;

/// Bound on parenthesis nesting in source text (checked linearly before
/// recursion and again per frame, safely below debug-thread and `wasm32` stack
/// caps while remaining well above all normal terms).
pub const MAX_PARSE_DEPTH: u32 = 64;

/// Bound on reduction steps spent elaborating one unit (`析` needs types).
pub const STEP_BUDGET: u64 = 50_000_000;
