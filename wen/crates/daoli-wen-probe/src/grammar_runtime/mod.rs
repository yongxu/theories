//! Runtime counterparts for `Dao.Core.WenSemantics` inside General《文》.
//!
//! Closes the gap between the formal Lean specifications
//! (`FocusCombinators`, `SituationOperator`, `GrammarDynamicsMap`,
//! `GradableScaleDrift`) and runnable `#![no_std]` + `alloc` Rust code:
//!
//! 1. [`FocusStack`] (`临`) and zero-guess anaphora resolution (`其`),
//!    mirroring `FocusCombinators.FocusStack` with exact lexicographic
//!    `(scope_depth, weight)` priority and fail-closed `缺` on missing or
//!    tied candidates.
//! 2. [`CausalRole`] and [`SitOpRoleFrame`] slot validation (required/optional
//!    slots, missing required → `缺`, conflicting duplicate → `悖`, safe frame
//!    composition).
//! 3. [`GradableDriftTracker`] (`度`/`阈`/`移`/`顺`) over exact reduced
//!    `i128` rationals ([`ExactRat`], **zero floats**), detecting
//!    `BandInversion`, `MonotoneContradiction`, and `DriftInvalidation`, and
//!    emitting self-contained pure-`理`, dual-edition verified `.gwen`
//!    witnesses (zero `立据`).
//! 4. [`SingleCharGrammarRegistry`] covering all 11 canonical grammar–dynamics
//!    families plus `度`/`阈`/`移`/`顺` (strictly using `垣` not `界`, `辨`
//!    not `析`, `载` not `体`, `受` not `于` to avoid reserved-keyword
//!    collisions), verified dynamically against `BOOTSTRAP_WENZ`,
//!    `GENERAL_PARSER_RESERVED_KEYWORDS`, and `daoli_wen_skin::KEYWORDS`, with
//!    explicit [`EXCLUDED_PRAGMATIC_SCOPES`] (`irony`/`metaphor`/`prosody`).
//!
//! Strict crate invariants: `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! zero floating-point arithmetic.

use alloc::string::String;

pub mod drift;
pub mod focus;
pub mod rat;
pub mod registry;

pub use drift::{
    emit_drift_witness_gwen, DriftFinding, DriftReport, DriftStatus, DriftStep,
    GradableDriftTracker, ScaleObservation, ThresholdBand,
};
pub use focus::{
    CausalRole, FocusEntry, FocusOrigin, FocusResolution, FocusStack, FrameValidation,
    RoleBinding, RoleSlotSpec, SitOpRoleFrame,
};
pub use rat::{ExactRat, GradableVerdict};
pub use registry::{
    collect_bootstrap_names, wenz_surface_keywords, CollisionReport, CollisionSource,
    ExcludedPragmaticScope, GrammarCollision, GrammarFamily, GrammarPrimitiveEntry,
    SingleCharGrammarRegistry, EXCLUDED_PRAGMATIC_SCOPES, GENERAL_PARSER_RESERVED_KEYWORDS,
};

// ============================================================================
// 0. Hand-encoded deterministic JSON helpers (zero float, no_std)
// ============================================================================

pub(crate) fn json_escape(out: &mut String, s: &str) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let b = c as u8;
                out.push_str("\\u00");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0F) as usize] as char);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub(crate) fn json_key(out: &mut String, first: &mut bool, key: &str) {
    if !*first {
        out.push(',');
    }
    *first = false;
    json_escape(out, key);
    out.push(':');
}

pub(crate) fn json_bool(out: &mut String, b: bool) {
    out.push_str(if b { "true" } else { "false" });
}

