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
    pub fn as_str(self) -> &'static str {
        match self {
            Self::CouplingBearing => "coupling_bearing",
            Self::HaltingClosing => "halting_closing",
            Self::OpeningPassthrough => "opening_passthrough",
            Self::SplittingMerging => "splitting_merging",
            Self::FeedbackFixpoint => "feedback_fixpoint",
            Self::ProjectingNaming => "projecting_naming",
            Self::TurningReversing => "turning_reversing",
            Self::SustainingDissipating => "sustaining_dissipating",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "coupling_bearing" => Some(Self::CouplingBearing),
            "halting_closing" => Some(Self::HaltingClosing),
            "opening_passthrough" => Some(Self::OpeningPassthrough),
            "splitting_merging" => Some(Self::SplittingMerging),
            "feedback_fixpoint" => Some(Self::FeedbackFixpoint),
            "projecting_naming" => Some(Self::ProjectingNaming),
            "turning_reversing" => Some(Self::TurningReversing),
            "sustaining_dissipating" => Some(Self::SustainingDissipating),
            _ => None,
        }
    }

    pub fn zh_label(self) -> &'static str {
        match self {
            Self::CouplingBearing => "缘承系",
            Self::HaltingClosing => "止闭塞",
            Self::OpeningPassthrough => "开通贯",
            Self::SplittingMerging => "分合归",
            Self::FeedbackFixpoint => "复常循",
            Self::ProjectingNaming => "名指观",
            Self::TurningReversing => "反化返",
            Self::SustainingDissipating => "养损竭",
        }
    }

    pub fn primary_combinator(self) -> CombinatorSymbol {
        match self {
            Self::CouplingBearing => CombinatorSymbol::K4FiberPin,
            Self::HaltingClosing => CombinatorSymbol::K2Restrict,
            Self::OpeningPassthrough => CombinatorSymbol::K5Reach,
            Self::SplittingMerging => CombinatorSymbol::K2ProjDom,
            Self::FeedbackFixpoint => CombinatorSymbol::K5Gfp,
            Self::ProjectingNaming => CombinatorSymbol::K4ExactSummary,
            Self::TurningReversing => CombinatorSymbol::K3Swap,
            Self::SustainingDissipating => CombinatorSymbol::K2SigmaRefine,
        }
    }

    pub fn secondary_combinator(self) -> Option<CombinatorSymbol> {
        match self {
            Self::CouplingBearing => Some(CombinatorSymbol::K1App),
            Self::HaltingClosing => None,
            Self::OpeningPassthrough => None,
            Self::SplittingMerging => Some(CombinatorSymbol::K3Prod),
            Self::FeedbackFixpoint => Some(CombinatorSymbol::K5Lfp),
            Self::ProjectingNaming => Some(CombinatorSymbol::K4ContextEq),
            Self::TurningReversing => Some(CombinatorSymbol::K4OpSeq),
            Self::SustainingDissipating => Some(CombinatorSymbol::K4OpSeq),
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
    pub fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::MingDong => "ming_dong",
            Self::YiDong => "yi_dong",
            Self::ShiDong => "shi_dong",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "none" => Some(Self::None),
            "ming_dong" => Some(Self::MingDong),
            "yi_dong" => Some(Self::YiDong),
            "shi_dong" => Some(Self::ShiDong),
            _ => None,
        }
    }

    pub fn zh_name(self) -> &'static str {
        match self {
            Self::None => "本位",
            Self::MingDong => "名动",
            Self::YiDong => "意动",
            Self::ShiDong => "使动",
        }
    }

    pub fn coupling_effect(self) -> &'static str {
        match self {
            Self::None => "direct_predicate_unfolding",
            Self::MingDong => "locus_config_coupling",
            Self::YiDong => "immanent_zero_disturbance_coupling",
            Self::ShiDong => "transition_step_intervention",
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Compact UTF-8 Lexicon Table (Rule 2 Safe: Never Drops `依然未知`)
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

pub const COMPACT_LEXICON: &[CompactLexEntry] = &[
    // CouplingBearing (缘承系) -> K4.FiberPin / K1.App
    CompactLexEntry {
        glyph: "缘",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::CouplingBearing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4FiberPin,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "承",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::CouplingBearing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4FiberPin,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "系",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::CouplingBearing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4FiberPin,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "附",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::CouplingBearing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K1App,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "及",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::CouplingBearing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K1App,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    // HaltingClosing (止闭塞) -> K2.Restrict
    CompactLexEntry {
        glyph: "止",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "闭",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "塞",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "绝",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "息",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "锁",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "抓",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::HaltingClosing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    // OpeningPassthrough (开通贯) -> K5.Reach
    CompactLexEntry {
        glyph: "开",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::OpeningPassthrough),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Reach,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "通",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::OpeningPassthrough),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Reach,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "贯",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::OpeningPassthrough),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Reach,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "放",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::OpeningPassthrough),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Reach,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "释",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::OpeningPassthrough),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Reach,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    // SplittingMerging (分合归) -> K2.ProjDom / K3.Prod
    CompactLexEntry {
        glyph: "分",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SplittingMerging),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2ProjDom,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "离",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SplittingMerging),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2ProjDom,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "合",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SplittingMerging),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K3Prod,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "同",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SplittingMerging),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K3Prod,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "归",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SplittingMerging),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K3Prod,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    // FeedbackFixpoint (复常循) -> K5.Gfp / K5.Lfp
    CompactLexEntry {
        glyph: "复",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::FeedbackFixpoint),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Gfp,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "循",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::FeedbackFixpoint),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Gfp,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "生生",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::FeedbackFixpoint),
        stratum: Stratum::S3,
        combinator: CombinatorSymbol::K6bOfferFW2,
        mutates_target: false,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "自",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::FeedbackFixpoint),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Lfp,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    // ProjectingNaming (名指观) -> K4.ExactSummary / K4.ContextEq
    CompactLexEntry {
        glyph: "名",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::ProjectingNaming),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ExactSummary,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "指",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::ProjectingNaming),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ContextEq,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "观",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::ProjectingNaming),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ContextEq,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "谓",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::ProjectingNaming),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ExactSummary,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "以为",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::ProjectingNaming),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ContextEq,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    // TurningReversing (反化返) -> K3.Swap / K4.OpSeq
    CompactLexEntry {
        glyph: "反",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::TurningReversing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K3Swap,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "化",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::TurningReversing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4OpSeq,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "变",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::TurningReversing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4OpSeq,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "移",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::TurningReversing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4OpSeq,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "返",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::TurningReversing),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K3Swap,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    // SustainingDissipating (养损竭) -> K2.SigmaRefine / K4.OpSeq
    CompactLexEntry {
        glyph: "养",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SustainingDissipating),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2SigmaRefine,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "损",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SustainingDissipating),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4OpSeq,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "竭",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SustainingDissipating),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2Restrict,
        mutates_target: true,
        opens_future: false,
        closes_future: true,
    },
    CompactLexEntry {
        glyph: "亏",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SustainingDissipating),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4OpSeq,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "益",
        kind: CompactGlyphKind::UnfoldingVerb(UnfoldingMode::SustainingDissipating),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K2SigmaRefine,
        mutates_target: true,
        opens_future: true,
        closes_future: false,
    },
    // Positional shift markers
    CompactLexEntry {
        glyph: "以",
        kind: CompactGlyphKind::ShiftMarker(PositionalShiftMode::YiDong),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ContextEq,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "使",
        kind: CompactGlyphKind::ShiftMarker(PositionalShiftMode::ShiDong),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K1App,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "令",
        kind: CompactGlyphKind::ShiftMarker(PositionalShiftMode::ShiDong),
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K1App,
        mutates_target: true,
        opens_future: false,
        closes_future: false,
    },
    // Dual-firewall split tokens (`当@即/今/应` & `常@恒/频/纲`)
    CompactLexEntry {
        glyph: "当@即",
        kind: CompactGlyphKind::FirewallSplit {
            base: "当",
            tag: "即",
            stratum: Stratum::S1,
        },
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K1App,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "当@今",
        kind: CompactGlyphKind::FirewallSplit {
            base: "当",
            tag: "今",
            stratum: Stratum::S1,
        },
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K4ContextEq,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "当@应",
        kind: CompactGlyphKind::FirewallSplit {
            base: "当",
            tag: "应",
            stratum: Stratum::S3,
        },
        stratum: Stratum::S3,
        combinator: CombinatorSymbol::K6bOfferFW2,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "常@恒",
        kind: CompactGlyphKind::FirewallSplit {
            base: "常",
            tag: "恒",
            stratum: Stratum::S1,
        },
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::K5Gfp,
        mutates_target: false,
        opens_future: true,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "常@频",
        kind: CompactGlyphKind::FirewallSplit {
            base: "常",
            tag: "频",
            stratum: Stratum::S2,
        },
        stratum: Stratum::S2,
        combinator: CombinatorSymbol::K6aMonitorFW1,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "常@纲",
        kind: CompactGlyphKind::FirewallSplit {
            base: "常",
            tag: "纲",
            stratum: Stratum::S3,
        },
        stratum: Stratum::S3,
        combinator: CombinatorSymbol::K6bOfferFW2,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    // Rule 2 explicit open unknowns (never treated as deadwood)
    CompactLexEntry {
        glyph: "如",
        kind: CompactGlyphKind::UnmappedYet,
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::CoreRoot,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
    CompactLexEntry {
        glyph: "依然未知",
        kind: CompactGlyphKind::UnmappedYet,
        stratum: Stratum::S1,
        combinator: CombinatorSymbol::CoreRoot,
        mutates_target: false,
        opens_future: false,
        closes_future: false,
    },
];

/// Look up a glyph or `@`-tagged split in `COMPACT_LEXICON`.
/// Returns `None` for any unseen glyph (caller must keep it as `UNMAPPED_YET` per Rule 2).
pub fn lookup_compact_glyph(glyph: &str) -> Option<&'static CompactLexEntry> {
    COMPACT_LEXICON.iter().find(|entry| entry.glyph == glyph)
}

/// Return true if `glyph` is explicitly or implicitly `UNMAPPED_YET` under Rule 2.
pub fn is_unmapped_glyph(glyph: &str) -> bool {
    if matches!(glyph, "" | "依然未知" | "unmapped_yet" | "UNMAPPED_YET") {
        return true;
    }
    match lookup_compact_glyph(glyph) {
        Some(entry) => matches!(entry.kind, CompactGlyphKind::UnmappedYet),
        None => true,
    }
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
        }
    }

    pub fn to_json(&self) -> Value {
        let edges_val: Vec<Value> = self
            .causal_edges
            .iter()
            .map(|(u, v)| Value::Array(vec![Value::from(u.as_str()), Value::from(v.as_str())]))
            .collect();
        Value::object(&[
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
        ])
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
    pub trajectory: TrajectoryGraph,
}

impl UnfoldingTrajectoryIR {
    /// Validate exactness & boundedness pre-conditions prior to Op 14 lowering.
    pub fn validate_bounds(&self) -> Result<(), Diagnostic> {
        if self.loci.len() > MAX_CGG_UNFOLDING_NODES
            || self.trajectory.nodes.len() > MAX_CGG_UNFOLDING_NODES
            || self.couplings.len() > MAX_CGG_COUPLINGS
            || self.trajectory.transitions.len() > MAX_CGG_TRAJECTORY_EDGES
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
    let mut closed_trap = false;

    nodes.push(String::from("q0"));
    for (idx, &verb) in verbs.iter().enumerate() {
        let node = format!("q{}", idx + 1);
        nodes.push(node.clone());
        transitions.push((format!("q{idx}"), node));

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
