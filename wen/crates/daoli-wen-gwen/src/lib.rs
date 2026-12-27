//! General full-dependent-type formal Classical Chinese authoring &
//! self-extension layer (`.gwen`), layered cleanly atop `daoli-wen-skin`,
//! `daoli-wen-li`, and `daoli-wen-ti`.
//!
//! Unlike the frozen Stage-0 `art` endomorphism prototype, this layer compiles
//! directly to arbitrary `daoli_wen_skin::ast::{UnitAst, DeclAst, Term, Binder}` and
//! admits every unit through the real `daoli_wen_skin::elab` + `daoli_wen_li::WenLiLaw`
//! + `daoli_wen_ti::StoreView` pipeline with:
//!
//! 1. **Unified multi-script grammar**: Classical Chinese, modern Chinese,
//!    English identifiers, Greek letters, and mathematical symbols (`→`, `↦`,
//!    `∘`, `∀`, `∃`, `λ`, `=`, `+`, `×`, parentheses) with zero domain hardcoding.
//! 2. **Inline author-defined notations & mixfix templates (`记法` / `句曰`)**
//!    with arbitrary arity, argument reordering, capture-avoiding substitution,
//!    and `Sem`-backed type/level/context omission (`省型` / `省阶` / `省境`).
//! 3. **Inline precedence & associativity DAG (`定读`)** with cycle rejection,
//!    non-retroactivity, strict Rule A1 ambiguity refusal, and full Catalan
//!    reading interrogation (`问读`) checked by `WenLiLaw`.
//! 4. **Kernel-checked derived inference rules (`推曰`)** backed strictly by
//!    already-proved kernel theorems (zero unproven axioms; refuses theorems
//!    whose proof ignores a declared hypothesis).
//! 5. **Multi-chapter continuity (`续篇`), Intent-Preserving `GeneralBundle`,
//!    surface-drift detection (`compare_bundles`), independent-definition
//!    comparison (`compare_definitions`), and general kernel-checked fill-back
//!    verification (`回填核对`)**.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

pub mod bundle;
pub mod elab_bridge;
pub mod instances;
pub mod json;
pub mod lexer;
pub mod library;
pub mod notation;
pub mod parser;
pub mod precedence;
pub mod printer;
pub mod rewrite;
pub mod tactics;
pub mod unify;
pub mod wlz;

pub use bundle::{
    analyze_concept_split, compare_bundles, compare_definitions, compare_definitions_at_levels,
    compare_definitions_with_proof, compare_independent_authors, BundleComparison, CarryNote,
    ConceptSplitReport, DefinitionComparison, DerivedRuleSnapshot, EquivalenceVerdict,
    GeneralBundle, IndependentAuthorComparison, ReadingClass, ReadingEntry, ReadingReport,
    SplitObservationCheck, StatedThing, VerifiedChapter,
};
pub use elab_bridge::{bootstrap_wenz, DerivedRule, FillBackReport, GeneralError, GeneralSession};
pub use instances::{InstanceSnapshot, MAX_INST_CANDIDATES, MAX_INST_DEPTH, MAX_INST_NODES};
pub use library::{
    bootstrap_fingerprint, library_index, native_library_sources, replay_library, LibraryEntry,
    LibraryUnit, PUBLIC_CHAPTERS,
};
pub use lexer::{lex_general, GenTok, GenToken, LexError};
pub use notation::{
    ArgKind, BinderOrigin, EqJustification, EqStep, Fixity, GenArm, GenBinder, GenLevel, GenTerm,
    MixfixPart, MixfixTemplate, NotationError, NotationSnapshot, NotationTable, OpNotation,
    RewriteItem,
};
pub use parser::{parse_statement, split_statements, GenCtorDecl, ParseError, Stmt};
pub use precedence::{
    enumerate_all_groupings, Assoc, GroupTree, PrecEdge, PrecError, PrecTable, PrecedenceSnapshot,
    MAX_ASK_CHAIN_OPS,
};
pub use printer::{
    render_carried, render_chapter_readable, render_decl_readable, render_decl_readable_with_implicits,
    render_decl_readable_with_instances, render_term_readable, render_term_readable_with_implicits,
    render_unit_readable, render_unit_readable_with_implicits,
};

/// Compile a single general Wen document against the standard Wen C0 bootstrap.
pub fn compile_document(src: &str) -> Result<GeneralBundle, GeneralError> {
    let mut session = GeneralSession::with_bootstrap()?;
    session.compile(src)
}

/// Compile a sequence of chapters in order inside one persistent [`GeneralSession`]
/// (preserving all definitions, notations, precedence rules, and derived rules
/// across chapter boundaries).
pub fn compile_chapters(chapters: &[&str]) -> Result<GeneralBundle, GeneralError> {
    let mut session = GeneralSession::with_bootstrap()?;
    for ch in chapters {
        session.compile(ch)?;
    }
    Ok(session.snapshot_bundle())
}
