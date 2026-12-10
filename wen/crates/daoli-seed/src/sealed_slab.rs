//! Compiler-Enforced Delta-IS-Execution (`mod sealed_slab`), Lossless Open `FullGlyphDelta`,
//! Four Orthogonal Accounts (`ΔΦ · Δ信 · Δ变 · Δ子`), WriteFootprint Frame Assertion, and
//! Lossless `ZoomSpan` (`L1 -> L0` drilldown).
//!
//! First-Principles Invariants:
//! - `#![forbid(unsafe_code)]`, zero `Cell`/`RefCell`/`UnsafeCell`.
//! - Zero `W4TR\x01 2 B/glyph`, zero `u16` bitmask compression, zero `20 KB` / `12 MiB` caps.
//! - Every `SessionSlab` field is strictly private inside `pub mod sealed_slab`.
//! - Operator evaluators receive ONLY `&ReadOnlyStateView<'_>`; the SOLE mutator is `commit_delta`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{EpistemicVerdict, InfoPolarity, QueSubkind, StateRootSlot, WallTaint};
use crate::combinator::{CombinatorFocusEvent, FocusEntry, FocusStack};
use crate::coprod_cover::{CoprodBranchResult, CoverGlueResult};
use crate::precond::{
    BridgeMorphism, ObjectVal, PrecondDag, PrecondFiberId, PrecondNode, PrecondOutcome, YuanStance,
};
use crate::stoch_f5::{IndependenceReport, RatFinDist};
use crate::yu_functor::{YuBoundaryViolation, YuDualLedger};
use crate::zi_ripple::{ZiId, ZiRippleEngine, ZiRippleReport, ZiTopologyIndex, ZiUnit};

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NodeId(pub u32);

/// Deterministic 64-bit FNV-1a helper (zero external RNG / zero float).
pub fn fnv1a_init() -> u64 {
    0xcbf29ce484222325
}

pub fn fnv1a_mix(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

pub fn fnv1a_str(s: &str) -> u64 {
    fnv1a_mix(fnv1a_init(), s.as_bytes())
}

/// 10 persistent root handles + deterministic 64-bit state digest.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StateRoots {
    pub env_root: NodeId,
    pub window_root: NodeId,
    pub claim_root: NodeId,
    pub causal_root: NodeId,
    pub scale_root: NodeId,
    pub atlas_root: NodeId,
    pub stoch_root: NodeId,
    pub taint_root: NodeId,
    pub goal_root: NodeId,
    pub ledger_root: NodeId,
    pub state_digest64: u64,
}

impl StateRoots {
    pub fn initial() -> Self {
        let mut r = Self {
            env_root: NodeId(0),
            window_root: NodeId(0),
            claim_root: NodeId(0),
            causal_root: NodeId(0),
            scale_root: NodeId(0),
            atlas_root: NodeId(0),
            stoch_root: NodeId(0),
            taint_root: NodeId(0),
            goal_root: NodeId(0),
            ledger_root: NodeId(0),
            state_digest64: 0,
        };
        r.state_digest64 = r.compute_digest64();
        r
    }

    pub fn slot(&self, slot: StateRootSlot) -> NodeId {
        match slot {
            StateRootSlot::EnvRoot => self.env_root,
            StateRootSlot::WindowRoot => self.window_root,
            StateRootSlot::ClaimRoot => self.claim_root,
            StateRootSlot::CausalRoot => self.causal_root,
            StateRootSlot::ScaleRoot => self.scale_root,
            StateRootSlot::AtlasRoot => self.atlas_root,
            StateRootSlot::StochRoot => self.stoch_root,
            StateRootSlot::TaintRoot => self.taint_root,
            StateRootSlot::GoalRoot => self.goal_root,
            StateRootSlot::LedgerRoot => self.ledger_root,
        }
    }

    pub(crate) fn set_slot(&mut self, slot: StateRootSlot, id: NodeId) {
        match slot {
            StateRootSlot::EnvRoot => self.env_root = id,
            StateRootSlot::WindowRoot => self.window_root = id,
            StateRootSlot::ClaimRoot => self.claim_root = id,
            StateRootSlot::CausalRoot => self.causal_root = id,
            StateRootSlot::ScaleRoot => self.scale_root = id,
            StateRootSlot::AtlasRoot => self.atlas_root = id,
            StateRootSlot::StochRoot => self.stoch_root = id,
            StateRootSlot::TaintRoot => self.taint_root = id,
            StateRootSlot::GoalRoot => self.goal_root = id,
            StateRootSlot::LedgerRoot => self.ledger_root = id,
        }
    }

    pub fn compute_digest64(&self) -> u64 {
        let mut h = fnv1a_init();
        for slot in StateRootSlot::ALL {
            h = fnv1a_mix(h, &self.slot(slot).0.to_le_bytes());
        }
        h
    }

    pub fn changed_slots(&self, other: &Self) -> Vec<StateRootSlot> {
        StateRootSlot::ALL
            .into_iter()
            .filter(|&s| self.slot(s) != other.slot(s))
            .collect()
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("EnvRoot", V::number(self.env_root.0 as usize)),
            ("WindowRoot", V::number(self.window_root.0 as usize)),
            ("ClaimRoot", V::number(self.claim_root.0 as usize)),
            ("CausalRoot", V::number(self.causal_root.0 as usize)),
            ("ScaleRoot", V::number(self.scale_root.0 as usize)),
            ("AtlasRoot", V::number(self.atlas_root.0 as usize)),
            ("StochRoot", V::number(self.stoch_root.0 as usize)),
            ("TaintRoot", V::number(self.taint_root.0 as usize)),
            ("GoalRoot", V::number(self.goal_root.0 as usize)),
            ("LedgerRoot", V::number(self.ledger_root.0 as usize)),
            ("state_digest64", V::String(format!("{:016x}", self.state_digest64))),
        ])
    }
}

/// Explicit write footprint declaration (structured sets, ZERO `u16` bitmask compression).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct WriteFootprint {
    pub allowed_roots: BTreeSet<StateRootSlot>,
    pub allowed_zi: BTreeSet<ZiId>,
    pub allowed_channels: BTreeSet<(ZiId, String)>,
    /// True iff a non-classical / non-commuting measurement writes back-action (`WriteFootprint != ∅`).
    pub includes_measurement_backaction: bool,
}

impl WriteFootprint {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn with_root(mut self, slot: StateRootSlot) -> Self {
        self.allowed_roots.insert(slot);
        self
    }

    pub fn with_zi(mut self, zi: ZiId) -> Self {
        self.allowed_zi.insert(zi);
        self
    }

    pub fn with_channel(mut self, zi: ZiId, chan: impl Into<String>) -> Self {
        self.allowed_zi.insert(zi);
        self.allowed_channels.insert((zi, chan.into()));
        self
    }

    pub fn union(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.allowed_roots.extend(other.allowed_roots.iter().copied());
        out.allowed_zi.extend(other.allowed_zi.iter().copied());
        out.allowed_channels
            .extend(other.allowed_channels.iter().cloned());
        out.includes_measurement_backaction |= other.includes_measurement_backaction;
        out
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "allowed_roots",
                V::Array(
                    self.allowed_roots
                        .iter()
                        .map(|s| V::from(s.name()))
                        .collect(),
                ),
            ),
            (
                "allowed_zi",
                V::Array(
                    self.allowed_zi
                        .iter()
                        .map(|z| V::number(z.0 as usize))
                        .collect(),
                ),
            ),
            (
                "allowed_channels",
                V::Array(
                    self.allowed_channels
                        .iter()
                        .map(|(z, c)| {
                            V::object(&[
                                ("zi_id", V::number(z.0 as usize)),
                                ("channel", V::String(c.clone())),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "includes_measurement_backaction",
                V::Bool(self.includes_measurement_backaction),
            ),
        ])
    }
}

/// Rejections raised by `commit_delta` before any state mutation takes effect.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameViolation {
    StalePreDigest { expected: u64, actual: u64 },
    UndeclaredRootWrite { slot: StateRootSlot },
    UndeclaredZiWrite { zi: ZiId },
    UndeclaredChannelWrite { zi: ZiId, channel: String },
    IsolatedPeerTouched { peer: ZiId },
    PostCommitFrameMismatch { slot: StateRootSlot },
    PostCommitZiFrameMismatch { zi: ZiId },
    ZoomClosureMismatch { expected: u64, actual: u64 },
}

impl FrameViolation {
    pub fn code(&self) -> &'static str {
        match self {
            Self::StalePreDigest { .. } => "FRAME_STALE_PRE_DIGEST",
            Self::UndeclaredRootWrite { .. } => "FRAME_UNDECLARED_ROOT_WRITE",
            Self::UndeclaredZiWrite { .. } => "FRAME_UNDECLARED_ZI_WRITE",
            Self::UndeclaredChannelWrite { .. } => "FRAME_UNDECLARED_CHANNEL_WRITE",
            Self::IsolatedPeerTouched { .. } => "FRAME_ISOLATED_PEER_TOUCHED",
            Self::PostCommitFrameMismatch { .. } => "FRAME_POST_ASSERTION_ROOT_MISMATCH",
            Self::PostCommitZiFrameMismatch { .. } => "FRAME_POST_ASSERTION_ZI_MISMATCH",
            Self::ZoomClosureMismatch { .. } => "ZOOM_CLOSURE_COMMUTATIVITY_MISMATCH",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DomainSchema {
    pub name: String,
    pub fields: Vec<String>,
    pub universe_level: Option<u32>,
    pub is_polymorphic: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorDef {
    pub name: String,
    pub refines_parent: Option<String>,
    pub params: Vec<(String, String)>, // (slot_name, domain_name)
    pub precond_fiber: PrecondFiberId,
    pub unfold_rank: u8,
    pub target_field: Option<String>,
    pub body_summary: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WindowRecord {
    pub name: String,
    pub inner_domain: String,
    pub outer_domain: String,
    pub blocks: Vec<Vec<String>>,
    pub is_closed: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimRecord {
    pub id: String,
    pub verdict: EpistemicVerdict,
    pub detail: String,
    pub fiber_split_pair: Option<(String, String)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScaleLedgerEntry {
    pub entity: String,
    pub storage: BigRat,
    pub supply: BigRat,
    pub drain: BigRat,
    pub floor: BigRat,
    pub within_bound: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChronicleRecord {
    pub epoch: String,
    pub source: String,
    pub text: String,
    pub wall: WallTaint,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetiredWitnessRecord {
    pub witness_id: String,
    pub epoch: String,
    pub reason: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TuringStepRecord {
    pub exec_name: String,
    pub tick: u64,
    pub fuel_remaining: u64,
    pub status: String,
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct StageId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StageGluingStatus {
    Preserved,
    Obstructed,
}

impl StageGluingStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Preserved => "Preserved",
            Self::Obstructed => "Obstructed",
        }
    }

    pub const fn glyph(self) -> &'static str {
        match self {
            Self::Preserved => "环贯",
            Self::Obstructed => "环戾",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StageLineageRecord {
    pub stage_id: StageId,
    pub parent_stage_id: StageId,
    pub name: String,
    pub from_domain: String,
    pub to_domain: String,
    pub branch_selector: String,
    pub new_coord: String,
    pub section_verified: bool,
    pub gap_witness_pair: Option<(String, String)>,
    pub gluing_status: StageGluingStatus,
    pub promoted_s1: bool,
    pub pulled_back_fibers: Vec<String>,
    pub ripple_alerts: Vec<String>,
}

impl StageLineageRecord {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("stage_id", V::number(self.stage_id.0 as usize)),
            ("parent_stage_id", V::number(self.parent_stage_id.0 as usize)),
            ("name", V::String(self.name.clone())),
            ("from_domain", V::String(self.from_domain.clone())),
            ("to_domain", V::String(self.to_domain.clone())),
            ("branch_selector", V::String(self.branch_selector.clone())),
            ("new_coord", V::String(self.new_coord.clone())),
            ("section_verified", V::Bool(self.section_verified)),
            (
                "gap_witness_pair",
                match &self.gap_witness_pair {
                    Some((a, b)) => V::Array(vec![V::String(a.clone()), V::String(b.clone())]),
                    None => V::Null,
                },
            ),
            ("gluing_status", V::from(self.gluing_status.glyph())),
            ("promoted_s1", V::Bool(self.promoted_s1)),
            (
                "pulled_back_fibers",
                V::Array(self.pulled_back_fibers.iter().cloned().map(V::String).collect()),
            ),
            (
                "ripple_alerts",
                V::Array(self.ripple_alerts.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StageMorphDelta {
    pub from_stage_id: StageId,
    pub to_stage_id: StageId,
    pub from_domain: String,
    pub to_domain: String,
    pub branch_selector: String,
    pub new_coord: String,
    pub gluing_status: StageGluingStatus,
    pub promoted_s1: bool,
    pub pulled_back_fibers: Vec<String>,
    pub ripple_alerts: Vec<String>,
}

impl StageMorphDelta {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("from_stage_id", V::number(self.from_stage_id.0 as usize)),
            ("to_stage_id", V::number(self.to_stage_id.0 as usize)),
            ("from_domain", V::String(self.from_domain.clone())),
            ("to_domain", V::String(self.to_domain.clone())),
            ("branch_selector", V::String(self.branch_selector.clone())),
            ("new_coord", V::String(self.new_coord.clone())),
            ("gluing_status", V::from(self.gluing_status.glyph())),
            ("promoted_s1", V::Bool(self.promoted_s1)),
            (
                "pulled_back_fibers",
                V::Array(self.pulled_back_fibers.iter().cloned().map(V::String).collect()),
            ),
            (
                "ripple_alerts",
                V::Array(self.ripple_alerts.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

/// Single typed atomic mutation targeting one exact `StateRootSlot`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MutationAtom {
    RegisterDomain(DomainSchema),
    RegisterObject(ObjectVal),
    RegisterBridge(BridgeMorphism),
    RegisterOperatorDef(OperatorDef),
    InternPrecondNode {
        node: PrecondNode,
        tag: String,
    },
    RegisterYuLedger(YuDualLedger),
    TagYuObject {
        entity: String,
        yu_name: String,
    },
    RegisterWindow(WindowRecord),
    RecordClaim(ClaimRecord),
    RecordCoprod(CoprodBranchResult),
    RegisterZi(ZiUnit),
    MutateZi {
        zi_id: ZiId,
        channel: String,
        new_reserve: Option<BigRat>,
        new_supply: Option<BigRat>,
        new_drain: Option<BigRat>,
        new_macro_fiber: Option<u32>,
        closed_in_parent_window: Option<bool>,
        closure_biyun: Option<bool>,
        holonomy_twist_free: Option<bool>,
        inter_yun_fate_mismatch: Option<bool>,
        alive: Option<bool>,
    },
    UpdateScale(ScaleLedgerEntry),
    RecordAtlas {
        atlas_id: String,
        result: CoverGlueResult,
    },
    RecordStoch {
        dist_id: String,
        dist: RatFinDist,
        independence: Option<IndependenceReport>,
    },
    UpdateTaint {
        added: WallTaint,
        discharge_eff: bool,
        meta_stratum: Option<u32>,
        quote_stratum: Option<u32>,
        yuan_stance: Option<YuanStance>,
    },
    PushGoal {
        goal_id: String,
        desc: String,
    },
    DischargeGoal {
        goal_id: String,
    },
    PushFocus {
        entry: Option<FocusEntry>,
        new_frame: bool,
    },
    PopFocus {
        pop_frame: bool,
    },
    PushLinSandbox,
    PopLinSandbox,
    AppendChronicle(ChronicleRecord),
    RetireWitness(RetiredWitnessRecord),
    RecordTuringStep(TuringStepRecord),
    RecordCausalPoset {
        key: String,
        summary: String,
    },
    RecordQuantumF6 {
        key: String,
        summary: String,
    },
    OpenStage(StageLineageRecord),
}

impl MutationAtom {
    pub fn target_root(&self) -> StateRootSlot {
        match self {
            Self::RegisterDomain(_)
            | Self::RegisterObject(_)
            | Self::RegisterBridge(_)
            | Self::RegisterOperatorDef(_)
            | Self::InternPrecondNode { .. }
            | Self::RegisterYuLedger(_)
            | Self::TagYuObject { .. } => StateRootSlot::EnvRoot,
            Self::RegisterWindow(_) => StateRootSlot::WindowRoot,
            Self::RecordClaim(_) | Self::RecordCoprod(_) => StateRootSlot::ClaimRoot,
            Self::RegisterZi(_) | Self::MutateZi { .. } | Self::RecordCausalPoset { .. } => {
                StateRootSlot::CausalRoot
            }
            Self::UpdateScale(_) => StateRootSlot::ScaleRoot,
            Self::RecordAtlas { .. } => StateRootSlot::AtlasRoot,
            Self::RecordStoch { .. } | Self::RecordQuantumF6 { .. } => StateRootSlot::StochRoot,
            Self::UpdateTaint { .. } => StateRootSlot::TaintRoot,
            Self::PushGoal { .. }
            | Self::DischargeGoal { .. }
            | Self::PushFocus { .. }
            | Self::PopFocus { .. }
            | Self::PushLinSandbox
            | Self::PopLinSandbox => StateRootSlot::GoalRoot,
            Self::AppendChronicle(_)
            | Self::RetireWitness(_)
            | Self::RecordTuringStep(_)
            | Self::OpenStage(_) => StateRootSlot::LedgerRoot,
        }
    }

    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::RegisterDomain(_) => "RegisterDomain",
            Self::RegisterObject(_) => "RegisterObject",
            Self::RegisterBridge(_) => "RegisterBridge",
            Self::RegisterOperatorDef(_) => "RegisterOperatorDef",
            Self::InternPrecondNode { .. } => "InternPrecondNode",
            Self::RegisterYuLedger(_) => "RegisterYuLedger",
            Self::TagYuObject { .. } => "TagYuObject",
            Self::RegisterWindow(_) => "RegisterWindow",
            Self::RecordClaim(_) => "RecordClaim",
            Self::RecordCoprod(_) => "RecordCoprod",
            Self::RegisterZi(_) => "RegisterZi",
            Self::MutateZi { .. } => "MutateZi",
            Self::UpdateScale(_) => "UpdateScale",
            Self::RecordAtlas { .. } => "RecordAtlas",
            Self::RecordStoch { .. } => "RecordStoch",
            Self::UpdateTaint { .. } => "UpdateTaint",
            Self::PushGoal { .. } => "PushGoal",
            Self::DischargeGoal { .. } => "DischargeGoal",
            Self::PushFocus { .. } => "PushFocus",
            Self::PopFocus { .. } => "PopFocus",
            Self::PushLinSandbox => "PushLinSandbox",
            Self::PopLinSandbox => "PopLinSandbox",
            Self::AppendChronicle(_) => "AppendChronicle",
            Self::RetireWitness(_) => "RetireWitness",
            Self::RecordTuringStep(_) => "RecordTuringStep",
            Self::RecordCausalPoset { .. } => "RecordCausalPoset",
            Self::RecordQuantumF6 { .. } => "RecordQuantumF6",
            Self::OpenStage(_) => "OpenStage",
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from(self.kind_name())),
            ("root", V::from(self.target_root().name())),
        ])
    }
}

// ============================================================================
// Four Orthogonal Lossless Accounts (`ΔΦ · Δ信 · Δ变 · Δ子`) + `ZoomSpan`
// ============================================================================

/// Account 1: `ΔΦ` — Open precondition fiber compatibility & orthogonal `愿 [S3]` ledger.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DeltaPhiAccount {
    pub precond_outcome: Option<PrecondOutcome>,
    pub registered_refinement: Option<(String, String, PrecondFiberId)>,
    pub tan_yun_grown_leaf: Option<PrecondFiberId>,
    pub notes: Vec<String>,
}

impl DeltaPhiAccount {
    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "precond_outcome",
                match &self.precond_outcome {
                    Some(o) => o.to_json(),
                    None => V::Null,
                },
            ),
            (
                "registered_refinement",
                match &self.registered_refinement {
                    Some((fine, coarse, fid)) => V::object(&[
                        ("fine", V::String(fine.clone())),
                        ("coarse", V::String(coarse.clone())),
                        ("fiber_id", V::number(fid.0 as usize)),
                    ]),
                    None => V::Null,
                },
            ),
            (
                "tan_yun_grown_leaf",
                match self.tan_yun_grown_leaf {
                    Some(fid) => V::number(fid.0 as usize),
                    None => V::Null,
                },
            ),
            (
                "notes",
                V::Array(self.notes.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

/// Account 2: `Δ信` — Epistemic & observation fiber information ledger.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DeltaInfoAccount {
    pub window_event: Option<String>,
    pub fiber_blocks_before: usize,
    pub fiber_blocks_after: usize,
    pub que_subkind: Option<QueSubkind>,
    pub coprod_event: Option<CoprodBranchResult>,
    pub cover_event: Option<CoverGlueResult>,
    pub stoch_event: Option<IndependenceReport>,
    pub causal_poset_witness: Option<V>,
    pub quantum_f6_witness: Option<V>,
    pub wall_before: WallTaint,
    pub wall_after: WallTaint,
    pub wall4_quote_check: Option<(u32, u32, bool)>,
    pub error_code: Option<String>,
    pub pronoun_candidates: Vec<String>,
    pub yu_ledger: Option<YuDualLedger>,
    pub yu_boundary_violation: Option<YuBoundaryViolation>,
    pub notes: Vec<String>,
}

impl DeltaInfoAccount {
    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "window_event",
                match &self.window_event {
                    Some(s) => V::String(s.clone()),
                    None => V::Null,
                },
            ),
            ("fiber_blocks_before", V::number(self.fiber_blocks_before)),
            ("fiber_blocks_after", V::number(self.fiber_blocks_after)),
            (
                "que_subkind",
                match self.que_subkind {
                    Some(q) => V::object(&[
                        ("code", V::from(q.code())),
                        ("label", V::from(q.label())),
                    ]),
                    None => V::Null,
                },
            ),
            (
                "coprod_event",
                match &self.coprod_event {
                    Some(c) => c.to_json(),
                    None => V::Null,
                },
            ),
            (
                "cover_event",
                match &self.cover_event {
                    Some(c) => c.to_json(),
                    None => V::Null,
                },
            ),
            (
                "stoch_event",
                match &self.stoch_event {
                    Some(s) => s.to_json(),
                    None => V::Null,
                },
            ),
            (
                "causal_poset_witness",
                match &self.causal_poset_witness {
                    Some(w) => w.clone(),
                    None => V::Null,
                },
            ),
            (
                "quantum_f6_witness",
                match &self.quantum_f6_witness {
                    Some(w) => w.clone(),
                    None => V::Null,
                },
            ),
            ("wall_before", self.wall_before.to_json()),
            ("wall_after", self.wall_after.to_json()),
            (
                "wall4_quote_check",
                match self.wall4_quote_check {
                    Some((v, n, ok)) => V::object(&[
                        ("quoted_stratum", V::number(v as usize)),
                        ("meta_stratum", V::number(n as usize)),
                        ("strict_lt_ok", V::Bool(ok)),
                    ]),
                    None => V::Null,
                },
            ),
            (
                "error_code",
                match &self.error_code {
                    Some(e) => V::String(e.clone()),
                    None => V::Null,
                },
            ),
            (
                "pronoun_candidates",
                V::Array(
                    self.pronoun_candidates
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "yu_ledger",
                match &self.yu_ledger {
                    Some(l) => l.to_json(),
                    None => V::Null,
                },
            ),
            (
                "yu_boundary_violation",
                match &self.yu_boundary_violation {
                    Some(v) => v.to_json(),
                    None => V::Null,
                },
            ),
            (
                "notes",
                V::Array(self.notes.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

/// Account 3: `Δ变` — Causal evolution, scale dissipation, goal stack, sandbox & chronicle ledger.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DeltaChangeAccount {
    pub causal_action: Option<String>,
    pub scale_delta: Option<(String, String, String, bool)>, // (entity, pre_storage, post_storage, ok)
    pub goal_stack_depth_before: usize,
    pub goal_stack_depth_after: usize,
    pub lin_depth_before: usize,
    pub lin_depth_after: usize,
    pub retired_witnesses: Vec<String>,
    pub turing_tick: Option<u64>,
    pub stage_morph: Option<StageMorphDelta>,
    pub combinator_focus_events: Vec<CombinatorFocusEvent>,
    pub notes: Vec<String>,
}

impl DeltaChangeAccount {
    pub fn to_json(&self) -> V {
        V::object(&[
            (
                "causal_action",
                match &self.causal_action {
                    Some(s) => V::String(s.clone()),
                    None => V::Null,
                },
            ),
            (
                "scale_delta",
                match &self.scale_delta {
                    Some((ent, pre, post, ok)) => V::object(&[
                        ("entity", V::String(ent.clone())),
                        ("pre_storage", V::String(pre.clone())),
                        ("post_storage", V::String(post.clone())),
                        ("within_bound", V::Bool(*ok)),
                    ]),
                    None => V::Null,
                },
            ),
            ("goal_stack_depth_before", V::number(self.goal_stack_depth_before)),
            ("goal_stack_depth_after", V::number(self.goal_stack_depth_after)),
            ("lin_depth_before", V::number(self.lin_depth_before)),
            ("lin_depth_after", V::number(self.lin_depth_after)),
            (
                "retired_witnesses",
                V::Array(
                    self.retired_witnesses
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "turing_tick",
                match self.turing_tick {
                    Some(t) => V::Number(format!("{}", t)),
                    None => V::Null,
                },
            ),
            (
                "stage_morph",
                match &self.stage_morph {
                    Some(sm) => sm.to_json(),
                    None => V::Null,
                },
            ),
            (
                "combinator_focus_events",
                V::Array(
                    self.combinator_focus_events
                        .iter()
                        .map(CombinatorFocusEvent::to_json)
                        .collect(),
                ),
            ),
            (
                "notes",
                V::Array(self.notes.iter().cloned().map(V::String).collect()),
            ),
        ])
    }
}

/// Lossless `L1 -> L0` drilldown span (zero black-box unfolding, arbitrary nesting).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ZoomSpan {
    pub subtape_start: usize,
    pub subtape_len: usize,
    pub unfold_rank: u8,
    pub macro_glyph: String,
    pub zoom_commutes_verified: bool,
    pub micro_frames: Vec<FullGlyphDelta>,
}

impl ZoomSpan {
    pub fn to_json(&self, include_micro_frames: bool) -> V {
        V::object(&[
            ("subtape_start", V::number(self.subtape_start)),
            ("subtape_len", V::number(self.subtape_len)),
            ("unfold_rank", V::number(self.unfold_rank as usize)),
            ("macro_glyph", V::String(self.macro_glyph.clone())),
            ("zoom_commutes_verified", V::Bool(self.zoom_commutes_verified)),
            (
                "micro_frames",
                if include_micro_frames {
                    V::Array(
                        self.micro_frames
                            .iter()
                            .map(|f| f.to_json(true))
                            .collect(),
                    )
                } else {
                    V::Array(Vec::new())
                },
            ),
        ])
    }
}

/// Read-only proposal emitted by `OperatorEvalFn(&GlyphAction, &ReadOnlyStateView)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProposedDelta {
    pub glyph: String,
    pub utf8_span: (usize, usize),
    pub operator_kind: String,
    pub dao_anchor: String,
    pub pre_digest64: u64,
    pub polarity: InfoPolarity,
    pub verdict: EpistemicVerdict,
    pub footprint: WriteFootprint,
    pub mutations: Vec<MutationAtom>,
    pub delta_phi: DeltaPhiAccount,
    pub delta_info: DeltaInfoAccount,
    pub delta_change: DeltaChangeAccount,
    pub unfold_rank: u8,
    /// Optional `L0` micro-proposals for composite `L1` operators (verified via `ZoomClosure`).
    pub zoom_micro_proposals: Vec<ProposedDelta>,
}

/// Open, lossless, arbitrarily nested per-glyph differential (`FullGlyphDelta`).
/// Strictly carries all four orthogonal accounts (`ΔΦ · Δ信 · Δ变 · Δ子`) plus `ZoomSpan`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FullGlyphDelta {
    pub step_idx: usize,
    pub utf8_span: (usize, usize),
    pub glyph: String,
    pub operator_kind: String,
    pub dao_anchor: String,
    pub polarity: InfoPolarity,
    pub verdict: EpistemicVerdict,
    pub wall_taint: WallTaint,
    pub pre_roots: StateRoots,
    pub post_roots: StateRoots,
    pub footprint: WriteFootprint,
    pub mutations: Vec<MutationAtom>,
    pub delta_phi: DeltaPhiAccount,
    pub delta_info: DeltaInfoAccount,
    pub delta_change: DeltaChangeAccount,
    pub delta_zi: ZiRippleReport,
    pub zoom_span: Option<ZoomSpan>,
}

impl FullGlyphDelta {
    /// Convert back to the exact `ProposedDelta` needed for deterministic fold replay (`P-SILENT-WRITE`).
    pub fn to_replay_proposal(&self) -> ProposedDelta {
        ProposedDelta {
            glyph: self.glyph.clone(),
            utf8_span: self.utf8_span,
            operator_kind: self.operator_kind.clone(),
            dao_anchor: self.dao_anchor.clone(),
            pre_digest64: self.pre_roots.state_digest64,
            polarity: self.polarity,
            verdict: self.verdict,
            footprint: self.footprint.clone(),
            mutations: self.mutations.clone(),
            delta_phi: self.delta_phi.clone(),
            delta_info: self.delta_info.clone(),
            delta_change: self.delta_change.clone(),
            unfold_rank: self.zoom_span.as_ref().map(|z| z.unfold_rank).unwrap_or(0),
            zoom_micro_proposals: Vec::new(),
        }
    }

    pub fn to_json(&self, include_zoom_micro: bool) -> V {
        let changed: Vec<V> = self
            .pre_roots
            .changed_slots(&self.post_roots)
            .into_iter()
            .map(|s| V::from(s.name()))
            .collect();
        V::object(&[
            ("step_idx", V::number(self.step_idx)),
            (
                "utf8_span",
                V::Array(vec![
                    V::number(self.utf8_span.0),
                    V::number(self.utf8_span.1),
                ]),
            ),
            ("glyph", V::String(self.glyph.clone())),
            ("operator_kind", V::String(self.operator_kind.clone())),
            ("dao_anchor", V::String(self.dao_anchor.clone())),
            ("polarity", self.polarity.to_json()),
            ("polarity_symbol", V::from(self.polarity.symbol())),
            ("verdict", V::from(self.verdict.glyph())),
            ("wall_taint", self.wall_taint.to_json()),
            ("pre_roots", self.pre_roots.to_json()),
            ("post_roots", self.post_roots.to_json()),
            ("changed_roots", V::Array(changed)),
            ("footprint", self.footprint.to_json()),
            (
                "mutations",
                V::Array(self.mutations.iter().map(MutationAtom::to_json).collect()),
            ),
            ("delta_phi", self.delta_phi.to_json()),
            ("delta_info", self.delta_info.to_json()),
            ("delta_change", self.delta_change.to_json()),
            ("delta_zi", self.delta_zi.to_json()),
            (
                "zoom_span",
                match &self.zoom_span {
                    Some(z) => z.to_json(include_zoom_micro),
                    None => V::Null,
                },
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommitReceipt {
    pub frame_idx: usize,
    pub pre_digest64: u64,
    pub post_digest64: u64,
    pub delta: FullGlyphDelta,
}

/// Complete live logical world state persisted inside `sealed_slab::SessionSlab`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LiveWorldState {
    pub domains: BTreeMap<String, DomainSchema>,
    pub objects: BTreeMap<String, ObjectVal>,
    pub bridges: Vec<BridgeMorphism>,
    pub operators: BTreeMap<String, OperatorDef>,
    pub precond_dag: PrecondDag,
    pub yu_ledgers: BTreeMap<String, YuDualLedger>,
    pub yu_object_tags: BTreeMap<String, String>,
    pub windows: BTreeMap<String, WindowRecord>,
    pub claims: Vec<ClaimRecord>,
    pub coprods: Vec<CoprodBranchResult>,
    pub zi_index: ZiTopologyIndex,
    pub scales: BTreeMap<String, ScaleLedgerEntry>,
    pub atlases: BTreeMap<String, CoverGlueResult>,
    pub stoch_dists: BTreeMap<String, (RatFinDist, Option<IndependenceReport>)>,
    pub taint: WallTaint,
    pub stratum: u32,
    pub yuan_stances: Vec<YuanStance>,
    pub goal_stack: Vec<(String, String)>,
    pub focus_stack: FocusStack,
    pub chronicle: Vec<ChronicleRecord>,
    pub retired_ledger: Vec<RetiredWitnessRecord>,
    pub turing_steps: Vec<TuringStepRecord>,
    pub causal_poset_records: BTreeMap<String, String>,
    pub quantum_f6_records: BTreeMap<String, String>,
    pub active_stage_id: StageId,
    pub stage_lineage: Vec<StageLineageRecord>,
}

impl Default for LiveWorldState {
    fn default() -> Self {
        Self::new()
    }
}

impl LiveWorldState {
    pub fn new() -> Self {
        Self {
            domains: BTreeMap::new(),
            objects: BTreeMap::new(),
            bridges: Vec::new(),
            operators: BTreeMap::new(),
            precond_dag: PrecondDag::new(),
            yu_ledgers: BTreeMap::new(),
            yu_object_tags: BTreeMap::new(),
            windows: BTreeMap::new(),
            claims: Vec::new(),
            coprods: Vec::new(),
            zi_index: ZiTopologyIndex::new(),
            scales: BTreeMap::new(),
            atlases: BTreeMap::new(),
            stoch_dists: BTreeMap::new(),
            taint: WallTaint::pure_s1(),
            stratum: 1,
            yuan_stances: Vec::new(),
            goal_stack: Vec::new(),
            focus_stack: FocusStack::new(),
            chronicle: Vec::new(),
            retired_ledger: Vec::new(),
            turing_steps: Vec::new(),
            causal_poset_records: BTreeMap::new(),
            quantum_f6_records: BTreeMap::new(),
            active_stage_id: StageId(0),
            stage_lineage: Vec::new(),
        }
    }

    pub fn slot_content_hash(&self, slot: StateRootSlot) -> u64 {
        let mut h = fnv1a_init();
        match slot {
            StateRootSlot::EnvRoot => {
                for (k, d) in &self.domains {
                    h = fnv1a_mix(h, k.as_bytes());
                    for f in &d.fields {
                        h = fnv1a_mix(h, f.as_bytes());
                    }
                    h = fnv1a_mix(h, &[d.is_polymorphic as u8]);
                }
                for (k, o) in &self.objects {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, o.domain.as_bytes());
                    for (fk, fv) in &o.fields {
                        h = fnv1a_mix(h, fk.as_bytes());
                        h = fnv1a_mix(h, format!("{:?}", fv).as_bytes());
                    }
                }
                for b in &self.bridges {
                    h = fnv1a_mix(h, b.name.as_bytes());
                    h = fnv1a_mix(h, b.src_domain.as_bytes());
                    h = fnv1a_mix(h, b.dst_domain.as_bytes());
                }
                for (k, op) in &self.operators {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, &op.precond_fiber.0.to_le_bytes());
                    h = fnv1a_mix(h, &[op.unfold_rank]);
                }
                h = fnv1a_mix(h, &(self.precond_dag.len() as u64).to_le_bytes());
                for (k, yl) in &self.yu_ledgers {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, yl.source_domain.as_bytes());
                    h = fnv1a_mix(h, yl.target_domain.as_bytes());
                    for p in &yl.preserved_qi {
                        h = fnv1a_mix(h, b"Q");
                        h = fnv1a_mix(h, p.as_bytes());
                    }
                    for d in &yl.discarded_lieyun {
                        h = fnv1a_mix(h, b"D");
                        h = fnv1a_mix(h, d.as_bytes());
                    }
                    if let Some(sl) = &yl.lax_slack {
                        h = fnv1a_mix(h, sl.to_display().as_bytes());
                    }
                    for (a, b) in &yl.dim_map {
                        h = fnv1a_mix(h, a.as_bytes());
                        h = fnv1a_mix(h, b.as_bytes());
                    }
                }
                for (ent, yname) in &self.yu_object_tags {
                    h = fnv1a_mix(h, b"T");
                    h = fnv1a_mix(h, ent.as_bytes());
                    h = fnv1a_mix(h, yname.as_bytes());
                }
            }
            StateRootSlot::WindowRoot => {
                for (k, w) in &self.windows {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, &[w.is_closed as u8]);
                    h = fnv1a_mix(h, &(w.blocks.len() as u64).to_le_bytes());
                }
            }
            StateRootSlot::ClaimRoot => {
                for c in &self.claims {
                    h = fnv1a_mix(h, c.id.as_bytes());
                    h = fnv1a_mix(h, c.verdict.glyph().as_bytes());
                    h = fnv1a_mix(h, c.detail.as_bytes());
                }
                for cp in &self.coprods {
                    h = fnv1a_mix(h, cp.split_id.as_bytes());
                    h = fnv1a_mix(h, cp.verdict.glyph().as_bytes());
                }
            }
            StateRootSlot::CausalRoot => {
                for (zi, u) in &self.zi_index.units {
                    h = fnv1a_mix(h, &zi.0.to_le_bytes());
                    h = fnv1a_mix(h, &u.state_digest64().to_le_bytes());
                }
                for (k, v) in &self.causal_poset_records {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, v.as_bytes());
                }
            }
            StateRootSlot::ScaleRoot => {
                for (k, s) in &self.scales {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, s.storage.to_display().as_bytes());
                    h = fnv1a_mix(h, s.supply.to_display().as_bytes());
                    h = fnv1a_mix(h, s.drain.to_display().as_bytes());
                    h = fnv1a_mix(h, s.floor.to_display().as_bytes());
                    h = fnv1a_mix(h, &[s.within_bound as u8]);
                }
            }
            StateRootSlot::AtlasRoot => {
                for (k, a) in &self.atlases {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, a.status.glyph().as_bytes());
                    h = fnv1a_mix(h, a.verdict.glyph().as_bytes());
                }
            }
            StateRootSlot::StochRoot => {
                for (k, (d, _)) in &self.stoch_dists {
                    h = fnv1a_mix(h, k.as_bytes());
                    for w in &d.weights {
                        h = fnv1a_mix(h, w.to_display().as_bytes());
                    }
                }
                for (k, v) in &self.quantum_f6_records {
                    h = fnv1a_mix(h, k.as_bytes());
                    h = fnv1a_mix(h, v.as_bytes());
                }
            }
            StateRootSlot::TaintRoot => {
                h = fnv1a_mix(
                    h,
                    &[
                        self.taint.has_s2 as u8,
                        self.taint.has_s3 as u8,
                        self.taint.has_u as u8,
                        self.taint.has_eff as u8,
                    ],
                );
                h = fnv1a_mix(h, &self.stratum.to_le_bytes());
                for st in &self.yuan_stances {
                    h = fnv1a_mix(h, st.stance_id.as_bytes());
                }
            }
            StateRootSlot::GoalRoot => {
                for (gid, desc) in &self.goal_stack {
                    h = fnv1a_mix(h, gid.as_bytes());
                    h = fnv1a_mix(h, desc.as_bytes());
                }
                h = fnv1a_mix(h, &(self.focus_stack.frames.len() as u64).to_le_bytes());
                h = fnv1a_mix(h, &(self.focus_stack.next_order_idx as u64).to_le_bytes());
                for frame in &self.focus_stack.frames {
                    h = fnv1a_mix(h, b"F");
                    h = fnv1a_mix(h, &(frame.len() as u64).to_le_bytes());
                    for fe in frame {
                        h = fnv1a_mix(h, fe.name.as_bytes());
                        h = fnv1a_mix(h, fe.domain.as_bytes());
                        h = fnv1a_mix(h, &fe.weight.to_le_bytes());
                        h = fnv1a_mix(h, &fe.scope_depth.to_le_bytes());
                        h = fnv1a_mix(h, &(fe.order_idx as u64).to_le_bytes());
                        h = fnv1a_mix(h, fe.origin.as_str().as_bytes());
                    }
                }
            }
            StateRootSlot::LedgerRoot => {
                for c in &self.chronicle {
                    h = fnv1a_mix(h, c.epoch.as_bytes());
                    h = fnv1a_mix(h, c.text.as_bytes());
                }
                for r in &self.retired_ledger {
                    h = fnv1a_mix(h, r.witness_id.as_bytes());
                    h = fnv1a_mix(h, r.epoch.as_bytes());
                }
                for t in &self.turing_steps {
                    h = fnv1a_mix(h, t.exec_name.as_bytes());
                    h = fnv1a_mix(h, &t.tick.to_le_bytes());
                }
                h = fnv1a_mix(h, &self.active_stage_id.0.to_le_bytes());
                for st in &self.stage_lineage {
                    h = fnv1a_mix(h, &st.stage_id.0.to_le_bytes());
                    h = fnv1a_mix(h, st.name.as_bytes());
                    h = fnv1a_mix(h, st.to_domain.as_bytes());
                    h = fnv1a_mix(h, &[st.promoted_s1 as u8]);
                }
            }
        }
        h
    }
}

/// Sealed persistent state module: ALL `SessionSlab` fields are private.
/// Operator evaluation code outside this module can ONLY obtain `&ReadOnlyStateView<'_>`.
/// The sole legal state mutator is `sealed_slab::commit_delta`.
pub mod sealed_slab {
    use super::*;

    /// Hash-consed persistent state node table (content-addressed by `(slot, content_hash)`).
    #[derive(Clone, Debug, Default, Eq, PartialEq)]
    struct NodeInternTable {
        by_key: BTreeMap<(StateRootSlot, u64), NodeId>,
        next_id: u32,
    }

    impl NodeInternTable {
        fn new() -> Self {
            Self {
                by_key: BTreeMap::new(),
                next_id: 1,
            }
        }

        fn intern(&mut self, slot: StateRootSlot, content_hash: u64) -> NodeId {
            if let Some(&id) = self.by_key.get(&(slot, content_hash)) {
                return id;
            }
            let id = NodeId(self.next_id);
            self.next_id = self.next_id.saturating_add(1);
            self.by_key.insert((slot, content_hash), id);
            id
        }

        fn len(&self) -> usize {
            self.by_key.len()
        }
    }

    /// Persistent session slab with strictly private fields (zero interior mutability).
    ///
    /// Compile-time Delta-IS-Execution proof (`P-SILENT-WRITE`): direct field mutation
    /// outside `mod sealed_slab` is a hard compile error:
    /// ```compile_fail
    /// use daoli_seed::sealed_slab::sealed_slab::SessionSlab;
    /// let mut slab = SessionSlab::new();
    /// slab.world.stratum = 99;
    /// ```
    /// Obtaining `&mut SessionSlab` from `ReadOnlyStateView` is likewise a compile error:
    /// ```compile_fail
    /// use daoli_seed::sealed_slab::sealed_slab::{SessionSlab, ReadOnlyStateView};
    /// fn illegal_op(view: &ReadOnlyStateView<'_>) {
    ///     let _s: &mut SessionSlab = view.slab;
    /// }
    /// ```
    #[derive(Clone, Debug)]
    pub struct SessionSlab {
        intern_table: NodeInternTable,
        world: LiveWorldState,
        lin_stack: Vec<(LiveWorldState, StateRoots)>,
        current: StateRoots,
        frames: Vec<FullGlyphDelta>,
        subtape: Vec<FullGlyphDelta>,
        snapshots: Vec<LiveWorldState>,
    }

    impl Default for SessionSlab {
        fn default() -> Self {
            Self::new()
        }
    }

    impl SessionSlab {
        pub fn new() -> Self {
            let mut slab = Self {
                intern_table: NodeInternTable::new(),
                world: LiveWorldState::new(),
                lin_stack: Vec::new(),
                current: StateRoots::initial(),
                frames: Vec::new(),
                subtape: Vec::new(),
                snapshots: Vec::new(),
            };
            // Content-address initial roots deterministically.
            for slot in StateRootSlot::ALL {
                let h = slab.world.slot_content_hash(slot);
                let nid = slab.intern_table.intern(slot, h);
                slab.current.set_slot(slot, nid);
            }
            slab.current.state_digest64 = slab.current.compute_digest64();
            slab
        }

        /// Obtain a strictly immutable view for operator evaluators (zero `&mut` access).
        pub fn view(&self) -> ReadOnlyStateView<'_> {
            ReadOnlyStateView { slab: self }
        }

        /// Reset slab to clean initial state (used only on fresh document re-evaluation).
        pub fn reset_to_initial(&mut self) {
            *self = Self::new();
        }
    }

    /// Zero-interior-mutability read-only view (`Clone, Copy`, holds only `&SessionSlab`).
    #[derive(Clone, Copy)]
    pub struct ReadOnlyStateView<'a> {
        slab: &'a SessionSlab,
    }

    impl<'a> ReadOnlyStateView<'a> {
        pub fn roots(&self) -> StateRoots {
            self.slab.current
        }

        pub fn state_digest64(&self) -> u64 {
            self.slab.current.state_digest64
        }

        pub fn world(&self) -> &'a LiveWorldState {
            &self.slab.world
        }

        pub fn precond_dag(&self) -> &'a PrecondDag {
            &self.slab.world.precond_dag
        }

        pub fn zi_topology(&self) -> &'a ZiTopologyIndex {
            &self.slab.world.zi_index
        }

        pub fn lin_depth(&self) -> usize {
            self.slab.lin_stack.len()
        }

        pub fn frames(&self) -> &'a [FullGlyphDelta] {
            &self.slab.frames
        }

        pub fn frame_at(&self, idx: usize) -> Option<&'a FullGlyphDelta> {
            self.slab.frames.get(idx)
        }

        pub fn subtape(&self) -> &'a [FullGlyphDelta] {
            &self.slab.subtape
        }

        pub fn subtape_slice(&self, start: usize, len: usize) -> &'a [FullGlyphDelta] {
            let end = start.saturating_add(len).min(self.slab.subtape.len());
            if start >= end {
                &[]
            } else {
                &self.slab.subtape[start..end]
            }
        }

        pub fn snapshot_at(&self, step_idx: usize) -> Option<&'a LiveWorldState> {
            self.slab.snapshots.get(step_idx)
        }

        pub fn intern_node_count(&self) -> usize {
            self.slab.intern_table.len()
        }
    }

    /// Validate every `MutationAtom` against the declared `WriteFootprint` BEFORE any mutation.
    fn check_write_footprint(
        slab: &SessionSlab,
        proposal: &ProposedDelta,
    ) -> Result<(), FrameViolation> {
        for atom in &proposal.mutations {
            let slot = atom.target_root();
            if !proposal.footprint.allowed_roots.contains(&slot) {
                return Err(FrameViolation::UndeclaredRootWrite { slot });
            }
            match atom {
                MutationAtom::RegisterZi(u) => {
                    if !proposal.footprint.allowed_zi.contains(&u.id) {
                        return Err(FrameViolation::UndeclaredZiWrite { zi: u.id });
                    }
                }
                MutationAtom::MutateZi { zi_id, channel, .. } => {
                    if !proposal.footprint.allowed_zi.contains(zi_id) {
                        return Err(FrameViolation::UndeclaredZiWrite { zi: *zi_id });
                    }
                    if !proposal
                        .footprint
                        .allowed_channels
                        .contains(&(*zi_id, channel.clone()))
                    {
                        return Err(FrameViolation::UndeclaredChannelWrite {
                            zi: *zi_id,
                            channel: channel.clone(),
                        });
                    }
                    // Verify we are not touching an isolated peer of another dirty Zi.
                    for &other_zi in &proposal.footprint.allowed_zi {
                        if other_zi != *zi_id {
                            if let Some(oz) = slab.world.zi_index.get(other_zi) {
                                if oz.isolated_peers.contains(zi_id) {
                                    return Err(FrameViolation::IsolatedPeerTouched { peer: *zi_id });
                                }
                            }
                        }
                    }
                }
                MutationAtom::PopLinSandbox => {
                    // Check every root that differs from the top lin snapshot is declared in footprint!
                    if let Some((_, snap_roots)) = slab.lin_stack.last() {
                        for s in slab.current.changed_slots(snap_roots) {
                            if !proposal.footprint.allowed_roots.contains(&s) {
                                return Err(FrameViolation::UndeclaredRootWrite { slot: s });
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Pure-function mutation application onto a cloned candidate world state.
    fn apply_mutations_to_candidate(
        candidate_world: &mut LiveWorldState,
        candidate_lin: &mut Vec<(LiveWorldState, StateRoots)>,
        pre_roots: StateRoots,
        mutations: &[MutationAtom],
        dirty_zis: &mut BTreeSet<ZiId>,
    ) {
        for atom in mutations {
            match atom {
                MutationAtom::RegisterDomain(d) => {
                    candidate_world.domains.insert(d.name.clone(), d.clone());
                }
                MutationAtom::RegisterObject(o) => {
                    candidate_world.objects.insert(o.name.clone(), o.clone());
                }
                MutationAtom::RegisterBridge(b) => {
                    if !candidate_world.bridges.iter().any(|x| x.name == b.name) {
                        candidate_world.bridges.push(b.clone());
                    }
                }
                MutationAtom::RegisterOperatorDef(op) => {
                    candidate_world.operators.insert(op.name.clone(), op.clone());
                }
                MutationAtom::InternPrecondNode { node, .. } => {
                    candidate_world.precond_dag.intern(node.clone());
                }
                MutationAtom::RegisterYuLedger(ledger) => {
                    candidate_world
                        .yu_ledgers
                        .insert(ledger.yu_name.clone(), ledger.clone());
                }
                MutationAtom::TagYuObject { entity, yu_name } => {
                    candidate_world
                        .yu_object_tags
                        .insert(entity.clone(), yu_name.clone());
                }
                MutationAtom::RegisterWindow(w) => {
                    candidate_world.windows.insert(w.name.clone(), w.clone());
                }
                MutationAtom::RecordClaim(c) => {
                    candidate_world.claims.push(c.clone());
                }
                MutationAtom::RecordCoprod(cp) => {
                    candidate_world.coprods.push(cp.clone());
                }
                MutationAtom::RegisterZi(u) => {
                    dirty_zis.insert(u.id);
                    candidate_world.zi_index.insert(u.clone());
                }
                MutationAtom::MutateZi {
                    zi_id,
                    channel,
                    new_reserve,
                    new_supply,
                    new_drain,
                    new_macro_fiber,
                    closed_in_parent_window,
                    closure_biyun,
                    holonomy_twist_free,
                    inter_yun_fate_mismatch,
                    alive,
                } => {
                    dirty_zis.insert(*zi_id);
                    if let Some(u) = candidate_world.zi_index.units.get_mut(zi_id) {
                        u.channels.insert(channel.clone());
                        if let Some(r) = new_reserve {
                            u.reserve = r.clone();
                        }
                        if let Some(s) = new_supply {
                            u.supply = s.clone();
                        }
                        if let Some(d) = new_drain {
                            u.drain = d.clone();
                        }
                        if let Some(mf) = new_macro_fiber {
                            u.macro_fiber_class = *mf;
                        }
                        if let Some(cl) = closed_in_parent_window {
                            u.closed_in_parent_window = *cl;
                        }
                        if let Some(cb) = closure_biyun {
                            u.criteria.closure_biyun = *cb;
                        }
                        if let Some(ht) = holonomy_twist_free {
                            u.criteria.holonomy_twist_free = *ht;
                        }
                        if let Some(im) = inter_yun_fate_mismatch {
                            u.inter_yun_fate_mismatch = *im;
                        }
                        if let Some(al) = alive {
                            u.alive = *al;
                        }
                        u.recompute_criteria();
                    }
                }
                MutationAtom::UpdateScale(sc) => {
                    candidate_world.scales.insert(sc.entity.clone(), sc.clone());
                }
                MutationAtom::RecordAtlas { atlas_id, result } => {
                    candidate_world
                        .atlases
                        .insert(atlas_id.clone(), result.clone());
                }
                MutationAtom::RecordStoch {
                    dist_id,
                    dist,
                    independence,
                } => {
                    candidate_world
                        .stoch_dists
                        .insert(dist_id.clone(), (dist.clone(), independence.clone()));
                }
                MutationAtom::UpdateTaint {
                    added,
                    discharge_eff,
                    meta_stratum,
                    quote_stratum: _,
                    yuan_stance,
                } => {
                    candidate_world.taint = candidate_world.taint.join(*added);
                    if *discharge_eff {
                        candidate_world.taint = candidate_world.taint.discharge_eff();
                    }
                    if let Some(ms) = meta_stratum {
                        candidate_world.stratum = *ms;
                    }
                    if let Some(ys) = yuan_stance {
                        candidate_world.yuan_stances.push(ys.clone());
                    }
                }
                MutationAtom::PushGoal { goal_id, desc } => {
                    candidate_world
                        .goal_stack
                        .push((goal_id.clone(), desc.clone()));
                }
                MutationAtom::DischargeGoal { goal_id } => {
                    if let Some(pos) = candidate_world
                        .goal_stack
                        .iter()
                        .rposition(|(g, _)| g == goal_id)
                    {
                        candidate_world.goal_stack.remove(pos);
                    }
                }
                MutationAtom::PushFocus { entry, new_frame } => {
                    if *new_frame {
                        candidate_world.focus_stack.push_frame();
                    }
                    if let Some(fe) = entry {
                        candidate_world.focus_stack.push_entry_exact(fe.clone());
                    }
                }
                MutationAtom::PopFocus { pop_frame } => {
                    if *pop_frame {
                        candidate_world.focus_stack.pop_frame();
                    } else {
                        candidate_world.focus_stack.pop_top_entry();
                    }
                }
                MutationAtom::PushLinSandbox => {
                    candidate_lin.push((candidate_world.clone(), pre_roots));
                }
                MutationAtom::PopLinSandbox => {
                    if let Some((saved_world, _)) = candidate_lin.pop() {
                        *candidate_world = saved_world;
                    }
                }
                MutationAtom::AppendChronicle(rec) => {
                    candidate_world.chronicle.push(rec.clone());
                }
                MutationAtom::RetireWitness(ret) => {
                    candidate_world.retired_ledger.push(ret.clone());
                }
                MutationAtom::RecordTuringStep(ts) => {
                    candidate_world.turing_steps.push(ts.clone());
                }
                MutationAtom::RecordCausalPoset { key, summary } => {
                    candidate_world
                        .causal_poset_records
                        .insert(key.clone(), summary.clone());
                }
                MutationAtom::RecordQuantumF6 { key, summary } => {
                    candidate_world
                        .quantum_f6_records
                        .insert(key.clone(), summary.clone());
                }
                MutationAtom::OpenStage(rec) => {
                    candidate_world.active_stage_id = rec.stage_id;
                    candidate_world.stage_lineage.push(rec.clone());
                    // Trigger non-mutating ZiRipple scan across existing ZiUnits (zero silent writes!).
                    for (&zi_id, u) in &candidate_world.zi_index.units {
                        if !u.closed_in_parent_window
                            || u.inter_yun_fate_mismatch
                            || !u.coupled_peers.is_empty()
                        {
                            dirty_zis.insert(zi_id);
                        }
                    }
                }
            }
        }
    }

    /// THE SOLE STATE MUTATOR (`Delta-IS-Execution`):
    /// 1. Pre-state digest lock
    /// 2. Pre-commit `WriteFootprint` rejection gate (zero pollution on error)
    /// 3. Pure candidate application + post-commit bitwise Frame Assertion across all 10 roots & all `Zi`s
    /// 4. Inline `ZiRippleEngine` + `ZoomClosure` verification + lossless `FullGlyphDelta` archive.
    pub fn commit_delta(
        slab: &mut SessionSlab,
        proposal: &ProposedDelta,
    ) -> Result<CommitReceipt, FrameViolation> {
        let pre_roots = slab.current;
        // 1. Pre-state digest lock
        if proposal.pre_digest64 != pre_roots.state_digest64 {
            return Err(FrameViolation::StalePreDigest {
                expected: pre_roots.state_digest64,
                actual: proposal.pre_digest64,
            });
        }

        // 2. Pre-commit WriteFootprint gate (rejects BEFORE mutating anything)
        check_write_footprint(slab, proposal)?;

        // 3. Apply mutations onto cloned candidate & compute new content-addressed StateRoots
        let mut cand_world = slab.world.clone();
        let mut cand_lin = slab.lin_stack.clone();
        let mut cand_intern = slab.intern_table.clone();
        let mut dirty_zis = BTreeSet::new();

        apply_mutations_to_candidate(
            &mut cand_world,
            &mut cand_lin,
            pre_roots,
            &proposal.mutations,
            &mut dirty_zis,
        );

        let mut post_roots = pre_roots;
        for slot in StateRootSlot::ALL {
            let h = cand_world.slot_content_hash(slot);
            let nid = cand_intern.intern(slot, h);
            post_roots.set_slot(slot, nid);
            // Bitwise Frame Assertion: every slot outside `WriteFootprint` MUST be bit-identical!
            if !proposal.footprint.allowed_roots.contains(&slot)
                && post_roots.slot(slot) != pre_roots.slot(slot)
            {
                return Err(FrameViolation::PostCommitFrameMismatch { slot });
            }
        }
        post_roots.state_digest64 = post_roots.compute_digest64();

        // Bitwise Zi Frame Assertion: every `Zi` outside `allowed_zi` MUST have zero digest drift!
        for (&zi_id, pre_zi) in &slab.world.zi_index.units {
            if !proposal.footprint.allowed_zi.contains(&zi_id) {
                let post_digest = cand_world
                    .zi_index
                    .get(zi_id)
                    .map(ZiUnit::state_digest64);
                if post_digest != Some(pre_zi.state_digest64()) {
                    return Err(FrameViolation::PostCommitZiFrameMismatch { zi: zi_id });
                }
            }
        }

        // 4a. Optional ZoomClosure verification for composite L1 operators (`L1 -> L0` subtape)
        let zoom_span = if !proposal.zoom_micro_proposals.is_empty() {
            let mut shadow = SessionSlab {
                intern_table: slab.intern_table.clone(),
                world: slab.world.clone(),
                lin_stack: slab.lin_stack.clone(),
                current: slab.current,
                frames: Vec::new(),
                subtape: Vec::new(),
                snapshots: Vec::new(),
            };
            let mut micro_frames = Vec::with_capacity(proposal.zoom_micro_proposals.len());
            for mp in &proposal.zoom_micro_proposals {
                let mut chained = mp.clone();
                chained.pre_digest64 = shadow.current.state_digest64;
                let rec = commit_delta(&mut shadow, &chained)?;
                micro_frames.push(rec.delta);
            }
            if shadow.current.state_digest64 != post_roots.state_digest64 {
                return Err(FrameViolation::ZoomClosureMismatch {
                    expected: post_roots.state_digest64,
                    actual: shadow.current.state_digest64,
                });
            }
            let subtape_start = slab.subtape.len();
            let subtape_len = micro_frames.len();
            slab.subtape.extend(micro_frames.clone());
            Some(ZoomSpan {
                subtape_start,
                subtape_len,
                unfold_rank: proposal.unfold_rank.max(1),
                macro_glyph: proposal.glyph.clone(),
                zoom_commutes_verified: true,
                micro_frames,
            })
        } else {
            None
        };

        // 4b. Inline ZiRippleEngine propagation (`Δ子`)
        let delta_zi = ZiRippleEngine::propagate(&slab.world.zi_index, &cand_world.zi_index, &dirty_zis);

        // 4c. Commit atomically into `slab`
        let frame_idx = slab.frames.len();
        let full_delta = FullGlyphDelta {
            step_idx: frame_idx,
            utf8_span: proposal.utf8_span,
            glyph: proposal.glyph.clone(),
            operator_kind: proposal.operator_kind.clone(),
            dao_anchor: proposal.dao_anchor.clone(),
            polarity: proposal.polarity,
            verdict: proposal.verdict,
            wall_taint: cand_world.taint,
            pre_roots,
            post_roots,
            footprint: proposal.footprint.clone(),
            mutations: proposal.mutations.clone(),
            delta_phi: proposal.delta_phi.clone(),
            delta_info: proposal.delta_info.clone(),
            delta_change: proposal.delta_change.clone(),
            delta_zi,
            zoom_span,
        };

        slab.intern_table = cand_intern;
        slab.world = cand_world.clone();
        slab.lin_stack = cand_lin;
        slab.current = post_roots;
        slab.frames.push(full_delta.clone());
        slab.snapshots.push(cand_world);

        Ok(CommitReceipt {
            frame_idx,
            pre_digest64: pre_roots.state_digest64,
            post_digest64: post_roots.state_digest64,
            delta: full_delta,
        })
    }

    /// Fold-replay a recorded `FullGlyphDelta` stream from a fresh `SessionSlab::new()` purely
    /// via `commit_delta`. Proves `fold(I_0, Δ_1..Δ_N) == I_N` bit-for-bit (`P-SILENT-WRITE`).
    pub fn fold_replay_deltas(deltas: &[FullGlyphDelta]) -> Result<StateRoots, FrameViolation> {
        let mut fresh = SessionSlab::new();
        for d in deltas {
            let proposal = d.to_replay_proposal();
            commit_delta(&mut fresh, &proposal)?;
        }
        Ok(fresh.current)
    }
}
