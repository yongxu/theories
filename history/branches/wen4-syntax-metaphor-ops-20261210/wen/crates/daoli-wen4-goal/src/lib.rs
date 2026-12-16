//! `daoli-wen4-goal`: Independent `#![no_std]`, `#![forbid(unsafe_code)]`, zero-elab-dependency
//! bracketless Classical Chinese goal decoder natively targeting `daoli-kernel-v2` (`"DGOAL\x02"`).
//!
//! Architectural guarantees:
//! - Depends ONLY on `daoli-kernel-v2` (strictly ZERO `daoli-wen4-elab`, `daoli-elab`, `daoli-seed`, `daoli-smt` dependency).
//! - Rejects any Western bracket/ASCII skeleton or retired token (`称/迭/略/谬/并证/本身` and standalone `化`).
//! - Enforces explicit `之` projection (`E-WEN4-MISSING-ZHI`) and unique matching `其` pronoun resolution (`E-WEN4-PRONOUN-AMBIG`).
//! - Runs single-counter $O(n)$ `SkipProofBody` (`证：…毕。` with `先证…小毕`) and `SkipExecDecl`
//!   (`立运曰…乃止。`), discarding proof bodies completely (`G-ATK-2` 0-bit isolation) and blocking
//!   any unpromoted `运[Eff]` reference inside `立律曰` (`E-TOTALITY-LEAK`).
//! - Exports shared 30-line stateless `pub mod universe_head` (`E-WALL4-STRATA` on `v >= n`).
//! - Emits native `"DGOAL\x02"` `GoalFrameV2` frames directly verifiable against `"DCERT\x02"` bundles
//!   via `daoli_kernel_v2::verify_dcert_v2` / `verify_dcert_v2_against_goal`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod compiler;
pub mod lex;
pub mod prelude;
pub mod universe_head;
pub mod walls_and_fibers;

use alloc::{format, string::String, vec::Vec};
use daoli_kernel_v2::{GoalFrameV2, KernelErrorV2, WallTaint};

pub use universe_head::{
    assign_universe_header, parse_chinese_nat, HeaderDirective, QuoteSeamBinding, UniverseHeader,
};
pub use walls_and_fibers::{
    classify_declaration_track, AlphaCanonicalAnalogyOutcome, AnalogyBridgeDecl, AnalogyEvalOutcome,
    ChronicleNode, ChronicleNodeKind, ExecDeclHeader, FocusResolutionOutcome, OpenOperatorDecl,
    SemanticTrackClassification,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wen4GoalError {
    pub code: &'static str,
    pub detail: String,
}

impl Wen4GoalError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl From<KernelErrorV2> for Wen4GoalError {
    fn from(e: KernelErrorV2) -> Self {
        Self {
            code: e.code(),
            detail: format!("{:?}", e),
        }
    }
}

/// Full lossless structural report decoded from a Wen 4.0 module into native `daoli-kernel-v2` `"DGOAL\x02"`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wen4GoalReport {
    /// Root Track A `"DGOAL\x02"` goal frame bytes if the module declares at least one `立律曰`.
    pub goal_v2_bytes: Option<Vec<u8>>,
    /// Decoded root `GoalFrameV2`.
    pub goal_frame: Option<GoalFrameV2>,
    /// Every `(theorem_name, dgoal_v2_bytes)` pair in declaration order.
    pub all_goal_v2_bytes: Vec<(String, Vec<u8>)>,
    /// Every `(theorem_name, GoalFrameV2)` pair in declaration order.
    pub all_goal_frames: Vec<(String, GoalFrameV2)>,
    /// Deterministic universe assignment from `universe_head`.
    pub universe_header: UniverseHeader,
    /// Native 4-dimensional orthogonal `WallTaint` lattice.
    pub wall_taint: WallTaint,
    /// Track A / B / C classification and Lean 4 `0`-ax export gate.
    pub track_classification: SemanticTrackClassification,
    /// Track B Turing execution headers (`立运曰…乃止。`).
    pub exec_decls: Vec<ExecDeclHeader>,
    /// Track C chronicle / commentary / hearsay / stance / atlas nodes.
    pub chronicle_nodes: Vec<ChronicleNode>,
    /// Open anti-monotonically refined L1 operator precondition fibers (`PrecondHeader`).
    pub open_operators: Vec<OpenOperatorDecl>,
    /// Native `DECL-09 立喻曰` dual-ledger analogy bridges (including chained compositions).
    pub analogy_bridges: Vec<AnalogyBridgeDecl>,
    /// Evaluated `喻` transfer / overreach / unaudited outcomes.
    pub analogy_outcomes: Vec<AnalogyEvalOutcome>,
    /// Evaluated `I × 临` FocusStack resolution outcomes (`其` / `零省略`).
    pub focus_outcomes: Vec<FocusResolutionOutcome>,
    /// Number of `退临` counterfactual sandbox rollbacks executed.
    pub lin_sandbox_rollbacks: usize,
}

/// Decode a Wen 4.0 module into its full lossless native `daoli-kernel-v2` `Wen4GoalReport`.
pub fn decode_wen4_module(source: &str) -> Result<Wen4GoalReport, Wen4GoalError> {
    compiler::GoalCompiler::new()?.compile_source(source)
}

/// Encode the root Track A `立律曰` of a Wen 4.0 module into native `"DGOAL\x02"` bytes.
pub fn encode_wen4_goal_v2(source: &str) -> Result<Vec<u8>, Wen4GoalError> {
    let report = decode_wen4_module(source)?;
    report.goal_v2_bytes.ok_or_else(|| {
        Wen4GoalError::new(
            "E-CERT-ROOT-MISMATCH",
            "module contains no Track A 立律曰 goal declaration",
        )
    })
}

/// Encode every Track A `立律曰` in a Wen 4.0 module into `(theorem_name, dgoal_v2_bytes)`.
pub fn encode_all_wen4_goal_v2(source: &str) -> Result<Vec<(String, Vec<u8>)>, Wen4GoalError> {
    Ok(decode_wen4_module(source)?.all_goal_v2_bytes)
}
