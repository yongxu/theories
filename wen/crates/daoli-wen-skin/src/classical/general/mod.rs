//! General full-dependent-type formal Classical Chinese authoring &
//! self-extension layer for `daoli-wen-skin`.
//!
//! Unlike the frozen Stage-0 `art` endomorphism prototype, this layer compiles
//! directly to arbitrary `crate::ast::{UnitAst, DeclAst, Term, Binder}` and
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

pub mod bundle;
pub mod counterexample;
pub mod elab_bridge;
pub mod grammar_runtime;
pub mod json;
pub mod lexer;
pub mod library;
pub mod notation;
pub mod oracle;
pub mod parser;
pub mod precedence;
pub mod printer;
pub mod rewrite;
pub mod unify;

pub use bundle::{
    analyze_concept_split, compare_bundles, compare_definitions, compare_definitions_with_proof,
    compare_independent_authors, BundleComparison, CarryNote, ConceptSplitReport, DefinitionComparison,
    DerivedRuleSnapshot, EquivalenceVerdict, GeneralBundle, IndependentAuthorComparison,
    ReadingClass, ReadingEntry, ReadingReport, SplitObservationCheck, StatedThing, VerifiedChapter,
};
pub use counterexample::{
    emit_gwen, emit_lean, search_with_stats, synthesize, synthesize_all, synthesize_with_max_n,
    BrokenDiscreteNoetherWitness, CounterexampleFamily, LeakyCarrierExpansionWitness,
    NonCommutingGeneratorsWitness, NonSymmetricMonoidOrbitWitness,
    PrefixSplitMonitorFailureWitness, SearchBounds, SearchOutcome, SynthesizedCounterexample,
    WitnessPayload, ALL_FAMILIES,
};
pub use elab_bridge::{DerivedRule, FillBackReport, GeneralError, GeneralSession, BOOTSTRAP_WENZ};
pub use grammar_runtime::{
    collect_bootstrap_names, emit_drift_witness_gwen, wenz_surface_keywords, CausalRole,
    CollisionReport, CollisionSource, DriftFinding, DriftReport, DriftStatus, DriftStep, ExactRat,
    ExcludedPragmaticScope, FocusEntry, FocusOrigin, FocusResolution, FocusStack, FrameValidation,
    GradableDriftTracker, GradableVerdict, GrammarCollision, GrammarFamily, GrammarPrimitiveEntry,
    RoleBinding, RoleSlotSpec, ScaleObservation, SingleCharGrammarRegistry, SitOpRoleFrame,
    ThresholdBand, EXCLUDED_PRAGMATIC_SCOPES, GENERAL_PARSER_RESERVED_KEYWORDS,
};
pub use library::{library_index, replay_library, LibraryEntry, LibraryUnit, NATIVE_LIBRARY, PUBLIC_CHAPTERS};
pub use lexer::{lex_general, GenTok, GenToken, LexError};
pub use notation::{
    EqJustification, EqStep, Fixity, GenArm, GenBinder, GenLevel, GenTerm, MixfixPart,
    MixfixTemplate, NotationError, NotationSnapshot, NotationTable, OpNotation,
};
pub use oracle::{
    certify_oracle_candidate, run_oracle_and_certify, CertifiedVerdict, CounterexampleOracle,
    FiniteExhaustiveOracle, JsonCandidateOracle, OracleCandidate, OracleOutcome, OracleQuery,
};
pub use parser::{parse_statement, split_statements, GenCtorDecl, ParseError, Stmt};
pub use precedence::{
    enumerate_all_groupings, Assoc, GroupTree, PrecEdge, PrecError, PrecTable, PrecedenceSnapshot,
    MAX_ASK_CHAIN_OPS,
};
pub use printer::{
    render_carried, render_chapter_readable, render_decl_readable, render_decl_readable_with_implicits,
    render_term_readable, render_term_readable_with_implicits, render_unit_readable,
    render_unit_readable_with_implicits,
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
