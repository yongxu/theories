//! `daoli-wen-probe` — General《文》runtime probes, bounded finite-carrier
//! counterexample synthesizer, and untrusted-oracle pure-`理` certifier.
//!
//! Strictly one-way dependency on `daoli-wen-skin`: the compiler core never
//! depends on `daoli-wen-probe`.
//!
//! - [`grammar_runtime`]: `FocusStack` (`临`/`其`), `SitOpRoleFrame`,
//!   `GradableDriftTracker` (`度`/`阈`/`移`/`顺`) over exact `i128` rationals
//!   ([`ExactRat`]), and [`SingleCharGrammarRegistry`] dynamic zero-collision
//!   checking.
//! - [`counterexample`]: Bounded finite-carrier exhaustive synthesizer across
//!   five structural failure families, emitting pure-`理` `.gwen` and `#[]`
//!   zero-axiom Lean 4 witnesses.
//! - [`oracle`]: Untrusted search + tiny checked certificate pipeline
//!   ([`CounterexampleOracle`], [`certify_oracle_candidate`],
//!   [`ExactLinearRationalOracle`], [`FiniteExhaustiveOracle`],
//!   [`JsonCandidateOracle`]).
//!
//! Strict crate invariants: `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! zero floating-point arithmetic.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod counterexample;
pub mod grammar_runtime;
pub mod oracle;

pub use counterexample::{
    emit_gwen, emit_lean, search_with_stats, synthesize, synthesize_all, synthesize_with_max_n,
    BrokenDiscreteNoetherWitness, CounterexampleFamily, LeakyCarrierExpansionWitness,
    NonCommutingGeneratorsWitness, NonSymmetricMonoidOrbitWitness,
    PrefixSplitMonitorFailureWitness, SearchBounds, SearchOutcome, SynthesizedCounterexample,
    WitnessPayload, ALL_FAMILIES,
};
pub use grammar_runtime::{
    collect_bootstrap_names, emit_drift_witness_gwen, wenz_surface_keywords, CausalRole,
    CollisionReport, CollisionSource, DriftFinding, DriftReport, DriftStatus, DriftStep, ExactRat,
    ExcludedPragmaticScope, FocusEntry, FocusOrigin, FocusResolution, FocusStack, FrameValidation,
    GradableDriftTracker, GradableVerdict, GrammarCollision, GrammarFamily, GrammarPrimitiveEntry,
    RoleBinding, RoleSlotSpec, ScaleObservation, SingleCharGrammarRegistry, SitOpRoleFrame,
    ThresholdBand, EXCLUDED_PRAGMATIC_SCOPES, GENERAL_PARSER_RESERVED_KEYWORDS,
};
pub use oracle::{
    certify_oracle_candidate, run_oracle_and_certify, CertifiedVerdict, CounterexampleOracle,
    ExactLinearRationalOracle, FiniteExhaustiveOracle, JsonCandidateOracle, OracleCandidate,
    OracleOutcome, OracleQuery,
};
