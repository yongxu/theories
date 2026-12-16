//! First-Class Scientific Modeling & Analogy Operator `喻` (`DECL-09`: `立喻曰`)
//! with Explicit Dual Ledger (`保真账` preserved_invariants vs `失真账` dropped_fibers).
//!
//! First-Principles Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO floats, ZERO Cyc story words.
//! - Chained composition law: `保(喻₂ ∘ 喻₁) = 保(喻₁) ∩ 保(喻₂)`, `舍(喻₂ ∘ 喻₁) = 舍(喻₁) ∪ 舍(喻₂)`.
//! - Verdicts:
//!   - `定` (invariant in `preserved_invariants` and not in `dropped_fibers`)
//!   - `悖 [E-YU-OUT-OF-FIDELITY]` (`喻逾其界`: invariant in `dropped_fibers`)
//!   - `缺 [E-YU-UNAUDITED-DIM]` (invariant in neither ledger; fail-closed)
//! - Delta-IS-Execution: evaluators take ONLY `&ReadOnlyStateView<'_>` and emit `ProposedDelta`.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::canon::{EpistemicVerdict, InfoPolarity, QueSubkind, StateRootSlot};
use crate::sealed_slab::{
    fnv1a_init, fnv1a_mix,
    sealed_slab::ReadOnlyStateView,
    ClaimRecord, DeltaChangeAccount, DeltaInfoAccount, DeltaPhiAccount, MutationAtom,
    ProposedDelta, WriteFootprint,
};

/// First-class `立喻曰` bridge with explicit dual ledger (`保真账` vs `失真账`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalogyBridge {
    pub name: String,
    pub src_domain: String,
    pub dst_domain: String,
    /// `保真账`: structural invariants explicitly audited to transfer faithfully.
    pub preserved_invariants: BTreeSet<String>,
    /// `失真账`: fibers explicitly dropped; cross-analogy extrapolation triggers `喻逾其界`.
    pub dropped_fibers: BTreeSet<String>,
    /// If constructed via `喻₂ ∘ 喻₁`, records `(first_name, second_name)`.
    pub composed_from: Option<(String, String)>,
}

/// Three-way fail-closed verdict on auditing a dimension across an `AnalogyBridge`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnalogyAuditVerdict {
    /// Dimension is in `preserved_invariants` (and not in `dropped_fibers`) -> `定`.
    Preserved,
    /// Dimension is in `dropped_fibers` -> `悖 [E-YU-OUT-OF-FIDELITY]` (`喻逾其界`).
    OutOfFidelity,
    /// Dimension is in neither ledger -> `缺 [E-YU-UNAUDITED-DIM]`.
    Unaudited,
}

impl AnalogyAuditVerdict {
    pub const fn epistemic_verdict(self) -> EpistemicVerdict {
        match self {
            Self::Preserved => EpistemicVerdict::Ding,
            Self::OutOfFidelity => EpistemicVerdict::Bei,
            Self::Unaudited => EpistemicVerdict::Que,
        }
    }

    pub const fn error_code(self) -> Option<&'static str> {
        match self {
            Self::Preserved => None,
            Self::OutOfFidelity => Some("E-YU-OUT-OF-FIDELITY"),
            Self::Unaudited => Some("E-YU-UNAUDITED-DIM"),
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Preserved => "保真可移",
            Self::OutOfFidelity => "喻逾其界",
            Self::Unaudited => "未审之维",
        }
    }
}

impl AnalogyBridge {
    pub fn new(
        name: impl Into<String>,
        src_domain: impl Into<String>,
        dst_domain: impl Into<String>,
        mut preserved_invariants: BTreeSet<String>,
        dropped_fibers: BTreeSet<String>,
    ) -> Self {
        // Fail-closed invariant: anything explicitly dropped cannot simultaneously be preserved.
        preserved_invariants.retain(|d| !dropped_fibers.contains(d));
        Self {
            name: name.into(),
            src_domain: src_domain.into(),
            dst_domain: dst_domain.into(),
            preserved_invariants,
            dropped_fibers,
            composed_from: None,
        }
    }

    /// Chained analogy composition law (`喻₂ ∘ 喻₁`):
    /// - `保(喻₂ ∘ 喻₁) = 保(喻₁) ∩ 保(喻₂)`
    /// - `舍(喻₂ ∘ 喻₁) = 舍(喻₁) ∪ 舍(喻₂)`
    pub fn compose(
        &self,
        second: &Self,
        composed_name: impl Into<String>,
    ) -> Result<Self, &'static str> {
        if self.dst_domain != second.src_domain {
            return Err("ANALOGY_COMPOSE_DOMAIN_MISMATCH");
        }
        let dropped: BTreeSet<String> = self
            .dropped_fibers
            .union(&second.dropped_fibers)
            .cloned()
            .collect();
        let mut preserved: BTreeSet<String> = self
            .preserved_invariants
            .intersection(&second.preserved_invariants)
            .cloned()
            .collect();
        preserved.retain(|d| !dropped.contains(d));
        Ok(Self {
            name: composed_name.into(),
            src_domain: self.src_domain.clone(),
            dst_domain: second.dst_domain.clone(),
            preserved_invariants: preserved,
            dropped_fibers: dropped,
            composed_from: Some((self.name.clone(), second.name.clone())),
        })
    }

    /// Audit a dimension `dim` against this dual ledger (fail-closed).
    pub fn audit_dimension(&self, dim: &str) -> AnalogyAuditVerdict {
        if self.dropped_fibers.contains(dim) {
            AnalogyAuditVerdict::OutOfFidelity
        } else if self.preserved_invariants.contains(dim) {
            AnalogyAuditVerdict::Preserved
        } else {
            AnalogyAuditVerdict::Unaudited
        }
    }

    pub fn digest64(&self) -> u64 {
        let mut h = fnv1a_init();
        h = fnv1a_mix(h, self.name.as_bytes());
        h = fnv1a_mix(h, b":");
        h = fnv1a_mix(h, self.src_domain.as_bytes());
        h = fnv1a_mix(h, b"->");
        h = fnv1a_mix(h, self.dst_domain.as_bytes());
        h = fnv1a_mix(h, b"|keep:");
        for p in &self.preserved_invariants {
            h = fnv1a_mix(h, p.as_bytes());
            h = fnv1a_mix(h, b",");
        }
        h = fnv1a_mix(h, b"|drop:");
        for d in &self.dropped_fibers {
            h = fnv1a_mix(h, d.as_bytes());
            h = fnv1a_mix(h, b",");
        }
        h
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("name", V::String(self.name.clone())),
            ("src_domain", V::String(self.src_domain.clone())),
            ("dst_domain", V::String(self.dst_domain.clone())),
            (
                "preserved_invariants",
                V::Array(
                    self.preserved_invariants
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "dropped_fibers",
                V::Array(
                    self.dropped_fibers
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "composed_from",
                match &self.composed_from {
                    Some((a, b)) => V::Array(vec![V::String(a.clone()), V::String(b.clone())]),
                    None => V::Null,
                },
            ),
        ])
    }
}

/// Lossless `FullGlyphDelta` payload for `喻` declarations, compositions, and dimension audits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalogyDeltaReport {
    pub event_kind: String,
    pub bridge_name: String,
    pub src_domain: String,
    pub dst_domain: String,
    pub probed_dimension: Option<String>,
    pub preserved_invariants: Vec<String>,
    pub dropped_fibers: Vec<String>,
    pub verdict: EpistemicVerdict,
    pub error_code: Option<String>,
    pub audit_label: String,
}

impl AnalogyDeltaReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("event_kind", V::String(self.event_kind.clone())),
            ("bridge_name", V::String(self.bridge_name.clone())),
            ("src_domain", V::String(self.src_domain.clone())),
            ("dst_domain", V::String(self.dst_domain.clone())),
            (
                "probed_dimension",
                match &self.probed_dimension {
                    Some(d) => V::String(d.clone()),
                    None => V::Null,
                },
            ),
            (
                "preserved_invariants",
                V::Array(
                    self.preserved_invariants
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "dropped_fibers",
                V::Array(
                    self.dropped_fibers
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
            ("verdict", V::from(self.verdict.glyph())),
            (
                "error_code",
                match &self.error_code {
                    Some(e) => V::String(e.clone()),
                    None => V::Null,
                },
            ),
            ("audit_label", V::String(self.audit_label.clone())),
        ])
    }
}

// ============================================================================
// Pure Read-Only `喻` Evaluators (`&ReadOnlyStateView<'_> -> ProposedDelta`)
// ============================================================================

/// Register a named dimension subset (`立定曰<名>，属<域>之维集，含...`).
pub fn eval_register_dim_set(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    name: &str,
    domain: &str,
    dims: BTreeSet<String>,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let dim_list: Vec<String> = dims.iter().cloned().collect();

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Yu.DimSet(维集)"),
        dao_anchor: String::from("Dao.Core.Carrier"),
        pre_digest64,
        polarity: InfoPolarity::IntroduceExtend,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
        mutations: vec![MutationAtom::RegisterDimSet {
            name: name.to_string(),
            domain: domain.to_string(),
            dims,
        }],
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("登记维集 {} ({}) : {:?}", name, domain, dim_list)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before: wall,
            wall_after: wall,
            analogy_event: Some(AnalogyDeltaReport {
                event_kind: String::from("RegisterDimSet"),
                bridge_name: name.to_string(),
                src_domain: domain.to_string(),
                dst_domain: domain.to_string(),
                probed_dimension: None,
                preserved_invariants: dim_list,
                dropped_fibers: Vec::new(),
                verdict: EpistemicVerdict::Ding,
                error_code: None,
                audit_label: String::from("登记维集"),
            }),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    }
}

/// Register a first-class `立喻曰` dual-ledger bridge (`DECL-09`).
pub fn eval_declare_yu(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    bridge: AnalogyBridge,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let kept: Vec<String> = bridge.preserved_invariants.iter().cloned().collect();
    let dropped: Vec<String> = bridge.dropped_fibers.iter().cloned().collect();
    let summary = format!(
        "立喻 {} : {} ~> {} (保={:?}, 舍={:?})",
        bridge.name, bridge.src_domain, bridge.dst_domain, kept, dropped
    );

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("DECL-09.AnalogyBridge(立喻)"),
        dao_anchor: String::from("Dao.Core.AnalogyBridge.DualLedger"),
        pre_digest64,
        polarity: InfoPolarity::BranchFork,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::WindowRoot)
            .with_root(StateRootSlot::ClaimRoot),
        mutations: vec![
            MutationAtom::RegisterAnalogyBridge(bridge.clone()),
            MutationAtom::RecordClaim(ClaimRecord {
                id: format!("立喻:{}", bridge.name),
                verdict: EpistemicVerdict::Ding,
                detail: summary.clone(),
                fiber_split_pair: None,
            }),
        ],
        delta_phi: DeltaPhiAccount {
            notes: vec![summary],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before: wall,
            wall_after: wall,
            analogy_event: Some(AnalogyDeltaReport {
                event_kind: String::from("DeclareYu"),
                bridge_name: bridge.name,
                src_domain: bridge.src_domain,
                dst_domain: bridge.dst_domain,
                probed_dimension: None,
                preserved_invariants: kept,
                dropped_fibers: dropped,
                verdict: EpistemicVerdict::Ding,
                error_code: None,
                audit_label: String::from("立喻双账"),
            }),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: None,
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}

/// Chained analogy composition (`喻₂ ∘ 喻₁`: `保 = 保₁ ∩ 保₂`, `舍 = 舍₁ ∪ 舍₂`).
pub fn eval_compose_yu(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    composed_name: &str,
    first_name: &str,
    second_name: &str,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let b1 = world.analogy_bridges.get(first_name);
    let b2 = world.analogy_bridges.get(second_name);

    match (b1, b2) {
        (Some(a1), Some(a2)) => match a1.compose(a2, composed_name) {
            Ok(comp) => {
                let kept: Vec<String> = comp.preserved_invariants.iter().cloned().collect();
                let dropped: Vec<String> = comp.dropped_fibers.iter().cloned().collect();
                let summary = format!(
                    "合喻 {} = {} ∘ {} : 保={:?}, 舍={:?}",
                    comp.name, second_name, first_name, kept, dropped
                );
                ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("DECL-09.ComposeYu(复合喻)"),
                    dao_anchor: String::from("Dao.Core.AnalogyBridge.Compose"),
                    pre_digest64,
                    polarity: InfoPolarity::CoarsenForget,
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty()
                        .with_root(StateRootSlot::WindowRoot)
                        .with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![
                        MutationAtom::RegisterAnalogyBridge(comp.clone()),
                        MutationAtom::RecordClaim(ClaimRecord {
                            id: format!("合喻:{}", comp.name),
                            verdict: EpistemicVerdict::Ding,
                            detail: summary.clone(),
                            fiber_split_pair: None,
                        }),
                    ],
                    delta_phi: DeltaPhiAccount {
                        notes: vec![summary],
                        ..DeltaPhiAccount::default()
                    },
                    delta_info: DeltaInfoAccount {
                        wall_before: wall,
                        wall_after: wall,
                        analogy_event: Some(AnalogyDeltaReport {
                            event_kind: String::from("ComposeYu"),
                            bridge_name: comp.name,
                            src_domain: comp.src_domain,
                            dst_domain: comp.dst_domain,
                            probed_dimension: None,
                            preserved_invariants: kept,
                            dropped_fibers: dropped,
                            verdict: EpistemicVerdict::Ding,
                            error_code: None,
                            audit_label: String::from("保交舍并复合"),
                        }),
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 2,
                    zoom_micro_proposals: Vec::new(),
                }
            }
            Err(code) => ProposedDelta {
                glyph: glyph.to_string(),
                utf8_span: span,
                operator_kind: String::from("DECL-09.ComposeYu(复合域错)"),
                dao_anchor: String::from("Dao.Core.AnalogyBridge.Compose"),
                pre_digest64,
                polarity: InfoPolarity::ShockConflict,
                verdict: EpistemicVerdict::Bei,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                    id: format!("合喻错:{}", composed_name),
                    verdict: EpistemicVerdict::Bei,
                    detail: format!("复合喻域不衔接: {} -> {}", a1.dst_domain, a2.src_domain),
                    fiber_split_pair: None,
                })],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before: wall,
                    wall_after: wall,
                    error_code: Some(String::from(code)),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 1,
                zoom_micro_proposals: Vec::new(),
            },
        },
        _ => ProposedDelta {
            glyph: glyph.to_string(),
            utf8_span: span,
            operator_kind: String::from("DECL-09.ComposeYu(缺喻)"),
            dao_anchor: String::from("Dao.Core.AnalogyBridge.Compose"),
            pre_digest64,
            polarity: InfoPolarity::ModalDefer,
            verdict: EpistemicVerdict::Que,
            footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
            mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                id: format!("合喻缺:{}", composed_name),
                verdict: EpistemicVerdict::Que,
                detail: format!("未登记复合源喻: {} 或 {}", first_name, second_name),
                fiber_split_pair: None,
            })],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before: wall,
                wall_after: wall,
                error_code: Some(String::from("E-YU-UNAUDITED-DIM")),
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 1,
            zoom_micro_proposals: Vec::new(),
        },
    }
}

/// Audit transferring or extrapolating a dimension `dimension` via `AnalogyBridge`.
pub fn eval_audit_yu_dimension(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    bridge_name: &str,
    dimension: &str,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let Some(bridge) = world.analogy_bridges.get(bridge_name) else {
        return ProposedDelta {
            glyph: glyph.to_string(),
            utf8_span: span,
            operator_kind: String::from("DECL-09.AuditDim(未立喻)"),
            dao_anchor: String::from("Dao.Core.AnalogyBridge.Audit"),
            pre_digest64,
            polarity: InfoPolarity::ModalDefer,
            verdict: EpistemicVerdict::Que,
            footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
            mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                id: format!("喻审:{}::{}", bridge_name, dimension),
                verdict: EpistemicVerdict::Que,
                detail: format!("未登记立喻 {}", bridge_name),
                fiber_split_pair: None,
            })],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                que_subkind: Some(QueSubkind::FiberSplit),
                wall_before: wall,
                wall_after: wall,
                error_code: Some(String::from("E-YU-UNAUDITED-DIM")),
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 1,
            zoom_micro_proposals: Vec::new(),
        };
    };

    let audit = bridge.audit_dimension(dimension);
    let verdict = audit.epistemic_verdict();
    let error_code = audit.error_code().map(String::from);
    let polarity = match audit {
        AnalogyAuditVerdict::Preserved => InfoPolarity::Conservative,
        AnalogyAuditVerdict::OutOfFidelity => InfoPolarity::ShockConflict,
        AnalogyAuditVerdict::Unaudited => InfoPolarity::ModalDefer,
    };
    let kept: Vec<String> = bridge.preserved_invariants.iter().cloned().collect();
    let dropped: Vec<String> = bridge.dropped_fibers.iter().cloned().collect();
    let detail = match audit {
        AnalogyAuditVerdict::Preserved => format!(
            "依「{}」移推「{}」落于保真账且不在失真账 -> 定",
            bridge.name, dimension
        ),
        AnalogyAuditVerdict::OutOfFidelity => format!(
            "依「{}」外推「{}」落于失真账，触发喻逾其界 -> 悖 [E-YU-OUT-OF-FIDELITY]",
            bridge.name, dimension
        ),
        AnalogyAuditVerdict::Unaudited => format!(
            "依「{}」推「{}」既不在保真账亦不在失真账 -> 缺 [E-YU-UNAUDITED-DIM]",
            bridge.name, dimension
        ),
    };

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: format!("DECL-09.AuditDim({})", audit.label()),
        dao_anchor: String::from("Dao.Core.AnalogyBridge.Audit"),
        pre_digest64,
        polarity,
        verdict,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
            id: format!("喻审:{}::{}", bridge.name, dimension),
            verdict,
            detail: detail.clone(),
            fiber_split_pair: None,
        })],
        delta_phi: DeltaPhiAccount {
            notes: vec![detail],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            que_subkind: if verdict == EpistemicVerdict::Que {
                Some(QueSubkind::FiberSplit)
            } else {
                None
            },
            wall_before: wall,
            wall_after: wall,
            error_code: error_code.clone(),
            analogy_event: Some(AnalogyDeltaReport {
                event_kind: String::from("AuditDim"),
                bridge_name: bridge.name.clone(),
                src_domain: bridge.src_domain.clone(),
                dst_domain: bridge.dst_domain.clone(),
                probed_dimension: Some(dimension.to_string()),
                preserved_invariants: kept,
                dropped_fibers: dropped,
                verdict,
                error_code,
                audit_label: String::from(audit.label()),
            }),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("{}({}) -> {}", bridge.name, dimension, verdict.glyph())),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}
