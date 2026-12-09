//! Bounded `#![no_std]` native lowering prototype for `semantic_compiler` unfolding
//! trajectories and compact lexicon / unfolding-mode lookup -> `Op 14` (`cgg-wall3-v1`).
//!
//! Mirrors the authoritative Python spine in `daoli/canonical_lexicon.py` and
//! `daoli/semantic_compiler/bridge_cgg.py` without Python intermediate steps:
//! - 8 relational `UnfoldingMode`s anchored to `CombinatorSymbol` (`ConstId 1..=23`)
//! - 4 `PositionalShiftMode`s (`NONE`, `MING_DONG`, `YI_DONG`, `SHI_DONG`)
//! - Compact UTF-8 glyph / split-tag lookup preserving Rule 2 (`UNMAPPED_YET` / `依然未知`)
//! - Exact rational (`ExactRational { num, den }`, zero floats) & `ScalarValue`
//! - `LocusState`, `CouplingEdge`, `TrajectoryStep`, `UnfoldingTrajectoryIR`
//! - Direct lowering (`lower_to_op14_value` / `lower_sequence_to_op14_json`) into
//!   `unfolding_cert::execute_verb_transition_cert_op` (`Op 14` `"DCERT\x01"` -> `daoli-kernel`).
//!
//! `#![no_std]` (from crate root), `#![forbid(unsafe_code)]`, zero floats.

#![forbid(unsafe_code)]

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::{CombinatorSymbol, Diagnostic, Stratum};
use crate::json::{self, Value};
use crate::unfolding_cert::{
    execute_verb_transition_cert_op, MAX_CGG_COUPLINGS, MAX_CGG_TRAJECTORY_EDGES,
    MAX_CGG_UNFOLDING_NODES,
};
use crate::wire_v1::WIRE_SCHEMA_VERSION;

pub const TRAJECTORY_IR_VERSION: &str = "trajectory-ir-v1";

// ---------------------------------------------------------------------------
// 1. Eight Relational Unfolding Modes & Four Positional Shift Modes
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnfoldingMode {
    CouplingBearing,
    HaltingClosing,
    OpeningPassthrough,
    SplittingMerging,
    FeedbackFixpoint,
    ProjectingNaming,
    TurningReversing,
    SustainingDissipating,
}

pub const ALL_UNFOLDING_MODES: [UnfoldingMode; 8] = [
    UnfoldingMode::CouplingBearing,
    UnfoldingMode::HaltingClosing,
    UnfoldingMode::OpeningPassthrough,
    UnfoldingMode::SplittingMerging,
    UnfoldingMode::FeedbackFixpoint,
    UnfoldingMode::ProjectingNaming,
    UnfoldingMode::TurningReversing,
    UnfoldingMode::SustainingDissipating,
];

impl UnfoldingMode {
    const fn to_spec(self) -> daoli_spec::UnfoldingMode {
        match self {
            Self::CouplingBearing => daoli_spec::UnfoldingMode::CouplingBearing,
            Self::HaltingClosing => daoli_spec::UnfoldingMode::HaltingClosing,
            Self::OpeningPassthrough => daoli_spec::UnfoldingMode::OpeningPassthrough,
            Self::SplittingMerging => daoli_spec::UnfoldingMode::SplittingMerging,
            Self::FeedbackFixpoint => daoli_spec::UnfoldingMode::FeedbackFixpoint,
            Self::ProjectingNaming => daoli_spec::UnfoldingMode::ProjectingNaming,
            Self::TurningReversing => daoli_spec::UnfoldingMode::TurningReversing,
            Self::SustainingDissipating => daoli_spec::UnfoldingMode::SustainingDissipating,
        }
    }

    const fn from_spec(m: daoli_spec::UnfoldingMode) -> Self {
        match m {
            daoli_spec::UnfoldingMode::CouplingBearing => Self::CouplingBearing,
            daoli_spec::UnfoldingMode::HaltingClosing => Self::HaltingClosing,
            daoli_spec::UnfoldingMode::OpeningPassthrough => Self::OpeningPassthrough,
            daoli_spec::UnfoldingMode::SplittingMerging => Self::SplittingMerging,
            daoli_spec::UnfoldingMode::FeedbackFixpoint => Self::FeedbackFixpoint,
            daoli_spec::UnfoldingMode::ProjectingNaming => Self::ProjectingNaming,
            daoli_spec::UnfoldingMode::TurningReversing => Self::TurningReversing,
            daoli_spec::UnfoldingMode::SustainingDissipating => Self::SustainingDissipating,
        }
    }

    pub fn as_str(self) -> &'static str {
        daoli_spec::lookup_unfolding_mode_spec(self.to_spec()).id
    }

    pub fn from_str(s: &str) -> Option<Self> {
        daoli_spec::UnfoldingMode::from_str(s).map(Self::from_spec)
    }

    pub fn zh_label(self) -> &'static str {
        daoli_spec::lookup_unfolding_mode_spec(self.to_spec()).zh_label
    }

    pub fn primary_combinator(self) -> CombinatorSymbol {
        combinator_from_spec(daoli_spec::lookup_unfolding_mode_spec(self.to_spec()).primary_combinator)
    }

    pub fn secondary_combinator(self) -> Option<CombinatorSymbol> {
        match daoli_spec::lookup_unfolding_mode_spec(self.to_spec()).secondary_combinator {
            Some(c) => Some(combinator_from_spec(c)),
            None => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PositionalShiftMode {
    None,
    MingDong,
    YiDong,
    ShiDong,
}

pub const ALL_POSITIONAL_SHIFT_MODES: [PositionalShiftMode; 4] = [
    PositionalShiftMode::None,
    PositionalShiftMode::MingDong,
    PositionalShiftMode::YiDong,
    PositionalShiftMode::ShiDong,
];

impl PositionalShiftMode {
    const fn to_spec(self) -> daoli_spec::PositionalShiftMode {
        match self {
            Self::None => daoli_spec::PositionalShiftMode::None,
            Self::MingDong => daoli_spec::PositionalShiftMode::MingDong,
            Self::YiDong => daoli_spec::PositionalShiftMode::YiDong,
            Self::ShiDong => daoli_spec::PositionalShiftMode::ShiDong,
        }
    }

    const fn from_spec(m: daoli_spec::PositionalShiftMode) -> Self {
        match m {
            daoli_spec::PositionalShiftMode::None => Self::None,
            daoli_spec::PositionalShiftMode::MingDong => Self::MingDong,
            daoli_spec::PositionalShiftMode::YiDong => Self::YiDong,
            daoli_spec::PositionalShiftMode::ShiDong => Self::ShiDong,
        }
    }

    pub fn as_str(self) -> &'static str {
        daoli_spec::lookup_positional_shift_spec(self.to_spec()).id
    }

    pub fn from_str(s: &str) -> Option<Self> {
        daoli_spec::PositionalShiftMode::from_str(s).map(Self::from_spec)
    }

    pub fn zh_name(self) -> &'static str {
        daoli_spec::lookup_positional_shift_spec(self.to_spec()).zh_name
    }

    pub fn coupling_effect(self) -> &'static str {
        daoli_spec::lookup_positional_shift_spec(self.to_spec()).coupling_effect
    }
}

const fn stratum_from_spec(s: daoli_spec::Stratum) -> Stratum {
    match s {
        daoli_spec::Stratum::S1 => Stratum::S1,
        daoli_spec::Stratum::S2 => Stratum::S2,
        daoli_spec::Stratum::S3 => Stratum::S3,
        daoli_spec::Stratum::U => Stratum::U,
    }
}

const fn combinator_from_spec(c: daoli_spec::CombinatorId) -> CombinatorSymbol {
    match c {
        daoli_spec::CombinatorId::CoreRoot => CombinatorSymbol::CoreRoot,
        daoli_spec::CombinatorId::K1Pi => CombinatorSymbol::K1Pi,
        daoli_spec::CombinatorId::K1Lam => CombinatorSymbol::K1Lam,
        daoli_spec::CombinatorId::K1App => CombinatorSymbol::K1App,
        daoli_spec::CombinatorId::K1Let => CombinatorSymbol::K1Let,
        daoli_spec::CombinatorId::K2SigmaRefine => CombinatorSymbol::K2SigmaRefine,
        daoli_spec::CombinatorId::K2Restrict => CombinatorSymbol::K2Restrict,
        daoli_spec::CombinatorId::K2ProjDom => CombinatorSymbol::K2ProjDom,
        daoli_spec::CombinatorId::K2ProjCod => CombinatorSymbol::K2ProjCod,
        daoli_spec::CombinatorId::K3Prod => CombinatorSymbol::K3Prod,
        daoli_spec::CombinatorId::K3Meet => CombinatorSymbol::K3Meet,
        daoli_spec::CombinatorId::K3Swap => CombinatorSymbol::K3Swap,
        daoli_spec::CombinatorId::K4ContextEq => CombinatorSymbol::K4ContextEq,
        daoli_spec::CombinatorId::K4ExactSummary => CombinatorSymbol::K4ExactSummary,
        daoli_spec::CombinatorId::K4FiberPin => CombinatorSymbol::K4FiberPin,
        daoli_spec::CombinatorId::K4OpSeq => CombinatorSymbol::K4OpSeq,
        daoli_spec::CombinatorId::K5Lfp => CombinatorSymbol::K5Lfp,
        daoli_spec::CombinatorId::K5Gfp => CombinatorSymbol::K5Gfp,
        daoli_spec::CombinatorId::K5Box => CombinatorSymbol::K5Box,
        daoli_spec::CombinatorId::K5Reach => CombinatorSymbol::K5Reach,
        daoli_spec::CombinatorId::K6aMonitorFW1 => CombinatorSymbol::K6aMonitorFW1,
        daoli_spec::CombinatorId::K6bOfferFW2 => CombinatorSymbol::K6bOfferFW2,
        daoli_spec::CombinatorId::K6cQuoteWall4 => CombinatorSymbol::K6cQuoteWall4,
    }
}

// ---------------------------------------------------------------------------
// 2. Compact UTF-8 Lexicon Table (Backed by `daoli_spec`, Rule 2 Safe)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompactGlyphKind {
    UnfoldingVerb(UnfoldingMode),
    ShiftMarker(PositionalShiftMode),
    FirewallSplit {
        base: &'static str,
        tag: &'static str,
        stratum: Stratum,
    },
    UnmappedYet,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompactLexEntry {
    pub glyph: &'static str,
    pub kind: CompactGlyphKind,
    pub stratum: Stratum,
    pub combinator: CombinatorSymbol,
    pub mutates_target: bool,
    pub opens_future: bool,
    pub closes_future: bool,
}

impl CompactLexEntry {
    /// Unified Band 1 (`128..=191`) ConstId for this entry's Wall 3 combinator.
    pub fn unified_combinator_const_id(&self) -> Option<u32> {
        daoli_spec::relocate_cgg_combinator_id(self.combinator.const_id())
    }
}

const fn convert_spec_lex_entry(e: &daoli_spec::CompactLexEntry) -> CompactLexEntry {
    let kind = match e.kind {
        daoli_spec::CompactGlyphKind::UnfoldingVerb(m) => {
            CompactGlyphKind::UnfoldingVerb(UnfoldingMode::from_spec(m))
        }
        daoli_spec::CompactGlyphKind::ShiftMarker(s) => {
            CompactGlyphKind::ShiftMarker(PositionalShiftMode::from_spec(s))
        }
        daoli_spec::CompactGlyphKind::FirewallSplit { base, tag, stratum } => {
            CompactGlyphKind::FirewallSplit {
                base,
                tag,
                stratum: stratum_from_spec(stratum),
            }
        }
        daoli_spec::CompactGlyphKind::UnmappedYet => CompactGlyphKind::UnmappedYet,
    };
    CompactLexEntry {
        glyph: e.glyph,
        kind,
        stratum: stratum_from_spec(e.stratum),
        combinator: combinator_from_spec(e.combinator),
        mutates_target: e.mutates_target,
        opens_future: e.opens_future,
        closes_future: e.closes_future,
    }
}

const COMPACT_LEXICON_LEN: usize = daoli_spec::COMPACT_LEXICON.len();
const PLACEHOLDER_LEX_ENTRY: CompactLexEntry = CompactLexEntry {
    glyph: "",
    kind: CompactGlyphKind::UnmappedYet,
    stratum: Stratum::S1,
    combinator: CombinatorSymbol::CoreRoot,
    mutates_target: false,
    opens_future: false,
    closes_future: false,
};

pub static COMPACT_LEXICON: [CompactLexEntry; COMPACT_LEXICON_LEN] = {
    let mut out = [PLACEHOLDER_LEX_ENTRY; COMPACT_LEXICON_LEN];
    let mut i = 0;
    while i < COMPACT_LEXICON_LEN {
        out[i] = convert_spec_lex_entry(&daoli_spec::COMPACT_LEXICON[i]);
        i += 1;
    }
    out
};

/// Look up a glyph or `@`-tagged split in `COMPACT_LEXICON` (backed by `daoli_spec`).
/// Returns `None` for any unseen glyph (caller must keep it as `UNMAPPED_YET` per Rule 2).
pub fn lookup_compact_glyph(glyph: &str) -> Option<&'static CompactLexEntry> {
    COMPACT_LEXICON.iter().find(|entry| entry.glyph == glyph)
}

/// Return true if `glyph` is explicitly or implicitly `UNMAPPED_YET` under Rule 2.
pub fn is_unmapped_glyph(glyph: &str) -> bool {
    daoli_spec::is_unmapped_glyph(glyph)
}

// ---------------------------------------------------------------------------
// 3. Exact Rationals & Scalar Values (Zero Floats)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExactRational {
    pub num: i64,
    pub den: i64,
}

impl ExactRational {
    pub fn new(num: i64, den: i64) -> Result<Self, Diagnostic> {
        if den <= 0 {
            return Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("ExactRational denominator must be > 0, got {den}"),
            ));
        }
        Ok(Self { num, den })
    }

    pub fn to_wire_value(self) -> Value {
        if self.den == 1 {
            Value::i64_num(self.num)
        } else {
            Value::from(format!("{}/{}", self.num, self.den))
        }
    }

    /// Exact cross-multiplied comparison `self < other` (zero floats).
    pub fn is_lt(self, other: Self) -> bool {
        (self.num as i128) * (other.den as i128) < (other.num as i128) * (self.den as i128)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarValue {
    Null,
    Bool(bool),
    Int(i64),
    Rational(ExactRational),
    Str(String),
}

impl ScalarValue {
    pub fn to_json(&self) -> Value {
        match self {
            Self::Null => Value::Null,
            Self::Bool(b) => Value::Bool(*b),
            Self::Int(i) => Value::i64_num(*i),
            Self::Rational(r) => r.to_wire_value(),
            Self::Str(s) => Value::from(s.as_str()),
        }
    }
}

// ---------------------------------------------------------------------------
// 4. `UnfoldingTrajectoryIR` Data Model
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LocusState {
    pub id: String,
    pub kind: String,
    pub attrs: Vec<(String, ScalarValue)>,
    pub allowed: Vec<String>,
    pub blocked: Vec<String>,
}

impl LocusState {
    pub fn new(id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            kind: String::from("entity"),
            attrs: Vec::new(),
            allowed: Vec::new(),
            blocked: Vec::new(),
        }
    }

    pub fn to_json(&self) -> Value {
        let mut attrs_obj = Vec::with_capacity(self.attrs.len());
        let mut sorted = self.attrs.clone();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        for (k, v) in sorted {
            attrs_obj.push((k, v.to_json()));
        }
        let attrs_map: alloc::collections::BTreeMap<String, Value> =
            attrs_obj.into_iter().collect();
        Value::object(&[
            ("id", Value::from(self.id.as_str())),
            ("kind", Value::from(self.kind.as_str())),
            ("attrs", Value::Object(attrs_map)),
            (
                "allowed",
                Value::Array(self.allowed.iter().map(|s| Value::from(s.as_str())).collect()),
            ),
            (
                "blocked",
                Value::Array(self.blocked.iter().map(|s| Value::from(s.as_str())).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CouplingEdge {
    pub observer: String,
    pub observed: String,
    pub fiber_map: Vec<(String, ScalarValue)>,
    pub disturbance: Vec<(String, ScalarValue)>,
}

impl CouplingEdge {
    pub fn classical(observer: impl Into<String>, observed: impl Into<String>) -> Self {
        Self {
            observer: observer.into(),
            observed: observed.into(),
            fiber_map: Vec::new(),
            disturbance: Vec::new(),
        }
    }

    pub fn has_backaction(&self) -> bool {
        !self.disturbance.is_empty()
    }

    pub fn to_json(&self) -> Value {
        let fiber_arr: Vec<Value> = self
            .fiber_map
            .iter()
            .map(|(k, v)| Value::Array(vec![Value::from(k.as_str()), v.to_json()]))
            .collect();
        let dist_arr: Vec<Value> = self
            .disturbance
            .iter()
            .map(|(k, v)| Value::Array(vec![Value::from(k.as_str()), v.to_json()]))
            .collect();
        Value::object(&[
            ("observer", Value::from(self.observer.as_str())),
            ("observed", Value::from(self.observed.as_str())),
            ("fiber_map", Value::Array(fiber_arr)),
            ("disturbance", Value::Array(dist_arr)),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TrajectoryStep {
    pub verb: String,
    pub unfolding_mode: Option<UnfoldingMode>,
    pub shift_mode: PositionalShiftMode,
    pub preconditions_hold: bool,
    pub expected_step_admissible: bool,
    pub mutated_loci: Vec<String>,
    pub observed_locus: String,
    pub coupled_loci: Vec<String>,
    pub causal_edges: Vec<(String, String)>,
    pub step_index: Option<u32>,
    pub claim_non_disturbance: Option<bool>,
    pub couplings: Vec<CouplingEdge>,
    pub reserve_before: Option<ExactRational>,
    pub reserve_after: Option<ExactRational>,
    pub floor: Option<ExactRational>,
}

impl TrajectoryStep {
    pub fn new(
        verb: impl Into<String>,
        mutated_loci: Vec<String>,
        observed_locus: impl Into<String>,
    ) -> Self {
        let v = verb.into();
        let mode = lookup_compact_glyph(&v).and_then(|e| match e.kind {
            CompactGlyphKind::UnfoldingVerb(m) => Some(m),
            _ => None,
        });
        Self {
            verb: v,
            unfolding_mode: mode,
            shift_mode: PositionalShiftMode::None,
            preconditions_hold: true,
            expected_step_admissible: true,
            mutated_loci,
            observed_locus: observed_locus.into(),
            coupled_loci: Vec::new(),
            causal_edges: Vec::new(),
            step_index: None,
            claim_non_disturbance: None,
            couplings: Vec::new(),
            reserve_before: None,
            reserve_after: None,
            floor: None,
        }
    }

    pub fn to_json(&self) -> Value {
        let edges_val: Vec<Value> = self
            .causal_edges
            .iter()
            .map(|(u, v)| Value::Array(vec![Value::from(u.as_str()), Value::from(v.as_str())]))
            .collect();
        let mut items: Vec<(&str, Value)> = vec![
            ("verb", Value::from(self.verb.as_str())),
            ("preconditions_hold", Value::Bool(self.preconditions_hold)),
            (
                "expected_step_admissible",
                Value::Bool(self.expected_step_admissible),
            ),
            (
                "mutated_loci",
                Value::Array(
                    self.mutated_loci
                        .iter()
                        .map(|s| Value::from(s.as_str()))
                        .collect(),
                ),
            ),
            ("observed_locus", Value::from(self.observed_locus.as_str())),
            (
                "coupled_loci",
                Value::Array(
                    self.coupled_loci
                        .iter()
                        .map(|s| Value::from(s.as_str()))
                        .collect(),
                ),
            ),
            ("causal_edges", Value::Array(edges_val)),
        ];
        if let Some(idx) = self.step_index {
            items.push(("step_index", Value::u64_num(idx as u64)));
        }
        if let Some(cnd) = self.claim_non_disturbance {
            items.push(("claim_non_disturbance", Value::Bool(cnd)));
        }
        if !self.couplings.is_empty() {
            items.push((
                "couplings",
                Value::Array(self.couplings.iter().map(CouplingEdge::to_json).collect()),
            ));
        }
        if let Some(rb) = self.reserve_before {
            items.push(("reserve_before", rb.to_wire_value()));
        }
        if let Some(ra) = self.reserve_after {
            items.push(("reserve_after", ra.to_wire_value()));
        }
        if let Some(fl) = self.floor {
            items.push(("floor", fl.to_wire_value()));
        }
        Value::object(&items)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TrajectoryGraph {
    pub nodes: Vec<String>,
    pub initial: String,
    pub transitions: Vec<(String, String)>,
    pub viable_nodes: Vec<String>,
    pub captured_basin: Vec<String>,
}

impl TrajectoryGraph {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            (
                "nodes",
                Value::Array(self.nodes.iter().map(|s| Value::from(s.as_str())).collect()),
            ),
            ("initial", Value::from(self.initial.as_str())),
            (
                "transitions",
                Value::Array(
                    self.transitions
                        .iter()
                        .map(|(u, v)| {
                            Value::Array(vec![Value::from(u.as_str()), Value::from(v.as_str())])
                        })
                        .collect(),
                ),
            ),
            (
                "viable_nodes",
                Value::Array(
                    self.viable_nodes
                        .iter()
                        .map(|s| Value::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "captured_basin",
                Value::Array(
                    self.captured_basin
                        .iter()
                        .map(|s| Value::from(s.as_str()))
                        .collect(),
                ),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnfoldingTrajectoryIR {
    pub stratum: Stratum,
    pub lean_anchors: Vec<String>,
    pub unmapped_slots: Vec<String>,
    pub export_lean: bool,
    pub claim_non_disturbance: bool,
    pub unbounded: bool,
    pub theorem_targets: Vec<String>,
    pub loci: Vec<LocusState>,
    pub couplings: Vec<CouplingEdge>,
    pub step: TrajectoryStep,
    pub steps: Vec<TrajectoryStep>,
    pub trajectory: TrajectoryGraph,
}

impl UnfoldingTrajectoryIR {
    /// Validate exactness & boundedness pre-conditions prior to Op 14 lowering.
    pub fn validate_bounds(&self) -> Result<(), Diagnostic> {
        if self.loci.len() > MAX_CGG_UNFOLDING_NODES
            || self.trajectory.nodes.len() > MAX_CGG_UNFOLDING_NODES
            || self.couplings.len() > MAX_CGG_COUPLINGS
            || self.trajectory.transitions.len() > MAX_CGG_TRAJECTORY_EDGES
            || self.steps.len() > MAX_CGG_UNFOLDING_NODES
            || self.steps.iter().any(|s| s.couplings.len() > MAX_CGG_COUPLINGS)
        {
            return Err(Diagnostic::err(
                "E-CGG-WALL4-UNBOUNDED",
                "UnfoldingTrajectoryIR exceeds bounded Op 14 limits",
            ));
        }
        Ok(())
    }

    /// Lower directly to a `cgg-wall3-v1` `Value` accepted by `Op 14`
    /// (`unfolding_cert::execute_verb_transition_cert_op`), preserving Rule 2
    /// `unmapped_slots`, Firewall 2 `lean_anchors`, and exact rationals.
    pub fn lower_to_op14_value(&self) -> Value {
        let mut unmapped = self.unmapped_slots.clone();
        if is_unmapped_glyph(&self.step.verb) && !unmapped.contains(&self.step.verb) {
            unmapped.push(self.step.verb.clone());
        }
        for s in &self.steps {
            if is_unmapped_glyph(&s.verb) && !unmapped.contains(&s.verb) {
                unmapped.push(s.verb.clone());
            }
        }

        let mut items: Vec<(&str, Value)> = vec![
            ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
            ("stratum", Value::from(self.stratum.as_str())),
            (
                "lean_anchors",
                Value::Array(
                    self.lean_anchors
                        .iter()
                        .map(|s| Value::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "unmapped_slots",
                Value::Array(unmapped.iter().map(|s| Value::from(s.as_str())).collect()),
            ),
            ("export_lean", Value::Bool(self.export_lean)),
            (
                "claim_non_disturbance",
                Value::Bool(self.claim_non_disturbance),
            ),
            (
                "loci",
                Value::Array(self.loci.iter().map(LocusState::to_json).collect()),
            ),
            (
                "couplings",
                Value::Array(self.couplings.iter().map(CouplingEdge::to_json).collect()),
            ),
            ("unfolding_step", self.step.to_json()),
            ("trajectory", self.trajectory.to_json()),
        ];

        if !self.steps.is_empty() {
            let steps_json: Vec<Value> = self
                .steps
                .iter()
                .enumerate()
                .map(|(idx, s)| {
                    let mut v = s.to_json();
                    if s.step_index.is_none() {
                        v.insert("step_index", Value::u64_num(idx as u64));
                    }
                    v
                })
                .collect();
            items.push(("steps", Value::Array(steps_json)));
        }

        if !self.theorem_targets.is_empty() {
            items.push((
                "theorem_targets",
                Value::Array(
                    self.theorem_targets
                        .iter()
                        .map(|s| Value::from(s.as_str()))
                        .collect(),
                ),
            ));
        }
        if self.unbounded {
            items.push(("unbounded", Value::Bool(true)));
        }

        Value::object(&items)
    }

    /// Lower directly to `cgg-wall3-v1` UTF-8 JSON for `Op 14` (`daoli_invoke(14, ...)`).
    pub fn lower_sequence_to_op14_json(&self) -> String {
        json::stringify(&self.lower_to_op14_value())
    }

    /// Execute the lowered IR directly through `Op 14` (`daoli-kernel` `"DCERT\x01"`).
    pub fn verify_via_op14(&self) -> Value {
        let payload = self.lower_to_op14_value();
        execute_verb_transition_cert_op(&payload)
    }
}

/// Pure `#![no_std]` sequence lowerer: given a sequence of Chinese unfolding verb tokens
/// (e.g. `["观", "开", "养"]` or `["闭", "锁"]`) plus base loci/couplings, constructs a
/// bounded `UnfoldingTrajectoryIR` ready for `Op 14` kernel verification without Python.
pub fn lower_verb_sequence_to_ir(
    verbs: &[&str],
    mutated_locus: &str,
    observed_locus: &str,
    couplings: Vec<CouplingEdge>,
    stratum: Stratum,
    claim_non_disturbance: bool,
    export_lean: bool,
) -> Result<UnfoldingTrajectoryIR, Diagnostic> {
    if verbs.is_empty() {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "lower_verb_sequence_to_ir requires at least one verb token",
        ));
    }
    if verbs.len() + 1 > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-WALL4-UNBOUNDED",
            "verb sequence exceeds MAX_CGG_UNFOLDING_NODES (64)",
        ));
    }
    if couplings.len() > MAX_CGG_COUPLINGS {
        return Err(Diagnostic::err(
            "E-CGG-WALL4-UNBOUNDED",
            "couplings exceed MAX_CGG_COUPLINGS (128)",
        ));
    }

    let mut effective_stratum = stratum;
    let mut unmapped_slots = Vec::new();
    let mut nodes = Vec::with_capacity(verbs.len() + 1);
    let mut transitions = Vec::with_capacity(verbs.len() + 1);
    let mut steps = Vec::with_capacity(verbs.len());
    let mut closed_trap = false;

    nodes.push(String::from("q0"));
    for (idx, &verb) in verbs.iter().enumerate() {
        let node = format!("q{}", idx + 1);
        nodes.push(node.clone());
        transitions.push((format!("q{idx}"), node));

        let mut ts = TrajectoryStep::new(verb, vec![String::from(mutated_locus)], observed_locus);
        ts.step_index = Some(idx as u32);
        steps.push(ts);

        match lookup_compact_glyph(verb) {
            Some(entry) => {
                if matches!(entry.kind, CompactGlyphKind::UnmappedYet) {
                    if !unmapped_slots.iter().any(|u| u == verb) {
                        unmapped_slots.push(String::from(verb));
                    }
                } else {
                    if let Some(joined) = effective_stratum.join_isolated(entry.stratum) {
                        effective_stratum = joined;
                    } else {
                        effective_stratum = Stratum::U;
                    }
                    if entry.closes_future {
                        closed_trap = true;
                    } else if entry.opens_future {
                        closed_trap = false;
                    }
                }
            }
            None => {
                if !unmapped_slots.iter().any(|u| u == verb) {
                    unmapped_slots.push(String::from(verb));
                }
            }
        }
    }

    let last_node = nodes.last().cloned().unwrap_or_else(|| String::from("q0"));
    transitions.push((last_node.clone(), last_node.clone()));

    let (viable_nodes, captured_basin) = if closed_trap {
        if nodes.len() + 1 > MAX_CGG_UNFOLDING_NODES {
            return Err(Diagnostic::err(
                "E-CGG-WALL4-UNBOUNDED",
                "closing verb sequence plus unreachable viable sentinel exceeds MAX_CGG_UNFOLDING_NODES (64)",
            ));
        }
        let trap_target = String::from("q_viable_unreachable");
        nodes.push(trap_target.clone());
        transitions.push((trap_target.clone(), trap_target.clone()));
        let basin: Vec<String> = nodes
            .iter()
            .filter(|n| n.as_str() != trap_target)
            .cloned()
            .collect();
        (vec![trap_target], basin)
    } else {
        (vec![last_node], Vec::new())
    };

    let mut locus_names = BTreeSet::new();
    locus_names.insert(String::from(mutated_locus));
    locus_names.insert(String::from(observed_locus));
    for c in &couplings {
        locus_names.insert(c.observer.clone());
        locus_names.insert(c.observed.clone());
    }
    let loci = locus_names.into_iter().map(LocusState::new).collect();

    let head_verb = *verbs.last().unwrap_or(&"step");
    let step = TrajectoryStep::new(
        head_verb,
        vec![String::from(mutated_locus)],
        observed_locus,
    );

    let ir = UnfoldingTrajectoryIR {
        stratum: effective_stratum,
        lean_anchors: Vec::new(),
        unmapped_slots,
        export_lean,
        claim_non_disturbance,
        unbounded: false,
        theorem_targets: vec![
            String::from("thm_unfolding_step"),
            String::from("thm_uncoupled_invariance"),
            String::from("thm_conditional_non_disturbance"),
            String::from("thm_open_future_or_capture"),
        ],
        loci,
        couplings,
        step,
        steps,
        trajectory: TrajectoryGraph {
            nodes,
            initial: String::from("q0"),
            transitions,
            viable_nodes,
            captured_basin,
        },
    };
    ir.validate_bounds()?;
    Ok(ir)
}

/// Convenience entry point matching `lower_sequence_to_op14_json` over a verb slice.
pub fn lower_sequence_to_op14_json(
    verbs: &[&str],
    mutated_locus: &str,
    observed_locus: &str,
    couplings: Vec<CouplingEdge>,
    stratum: Stratum,
    claim_non_disturbance: bool,
    export_lean: bool,
) -> Result<String, Diagnostic> {
    let ir = lower_verb_sequence_to_ir(
        verbs,
        mutated_locus,
        observed_locus,
        couplings,
        stratum,
        claim_non_disturbance,
        export_lean,
    )?;
    Ok(ir.lower_sequence_to_op14_json())
}
