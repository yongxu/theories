//! Cross-Scale `ZiRippleEngine` (`Δ子` Ledger).
//!
//! Anchored directly to `Dao.Core.Structure.HorizonAtlas` & `Dao.Core.Structure.GroupFactorization`:
//! 1. Self `子` 5-criteria health vector (`non_degenerate_distinct`, `closure_biyun`,
//!    `write_isolated`, `reserve_headroom_ok`, `holonomy_twist_free`) — explicit booleans, zero bit-packing.
//! 2. Horizontal causal light-cone: distinguishes `shielded_peers` (`ModularWriteIsolated` 0-perturbation)
//!    from `rippled_peers` (including `TEAR_AMBIENT_SIDECHANNEL` on shared ambient resource pools).
//! 3. Vertical `微子 -> 中子 -> 母子` propagation:
//!    - Early-stop Green Shield (`DYNAMIC_OSCILLATION_SHIELDED`): micro oscillation inside parent's
//!      closed macro fiber without breaching floor stops ascent in `O(1)` (zero grandparent dirtiness).
//!    - Red Penetration Chain (`INTRA_YUN_LEAKAGE` / `INTER_YUN_AGGREGATION_LEAKAGE`): climbs all
//!      the way up to the root macro `母子`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ZiId(pub u32);

/// Explicit 5-criteria health vector of a scale unit `子` (`Dao.Core.Structure.ZiOperator.Zi`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FiveCriteriaStatus {
    /// 1. 非退化异态 (`b1 != b2`, non-constant distinct fibers).
    pub non_degenerate_distinct: bool,
    /// 2. 动象闭蕴 (`Modal.Closed`).
    pub closure_biyun: bool,
    /// 3. 通道写隔离 (`ModularWriteIsolated`).
    pub write_isolated: bool,
    /// 4. 净储余裕 (`reserve >= floor`).
    pub reserve_headroom_ok: bool,
    /// 5. 覆境无环戾 (`holonomy_twist_free`).
    pub holonomy_twist_free: bool,
}

impl FiveCriteriaStatus {
    pub const fn all_healthy() -> Self {
        Self {
            non_degenerate_distinct: true,
            closure_biyun: true,
            write_isolated: true,
            reserve_headroom_ok: true,
            holonomy_twist_free: true,
        }
    }

    pub const fn is_healthy(self) -> bool {
        self.non_degenerate_distinct
            && self.closure_biyun
            && self.write_isolated
            && self.reserve_headroom_ok
            && self.holonomy_twist_free
    }

    pub fn failed_criteria(self) -> Vec<&'static str> {
        let mut out = Vec::new();
        if !self.non_degenerate_distinct {
            out.push("非退化异态");
        }
        if !self.closure_biyun {
            out.push("动象闭蕴");
        }
        if !self.write_isolated {
            out.push("写隔离");
        }
        if !self.reserve_headroom_ok {
            out.push("净储余裕");
        }
        if !self.holonomy_twist_free {
            out.push("覆境无戾");
        }
        out
    }

    pub fn to_json(self) -> V {
        V::object(&[
            ("non_degenerate_distinct", V::Bool(self.non_degenerate_distinct)),
            ("closure_biyun", V::Bool(self.closure_biyun)),
            ("write_isolated", V::Bool(self.write_isolated)),
            ("reserve_headroom_ok", V::Bool(self.reserve_headroom_ok)),
            ("holonomy_twist_free", V::Bool(self.holonomy_twist_free)),
            ("healthy", V::Bool(self.is_healthy())),
            (
                "failed",
                V::Array(self.failed_criteria().into_iter().map(V::from).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CouplingEdgeKind {
    DownstreamFlow,
    SharedAmbientPool {
        pool_name: String,
        pool_supply: BigRat,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ZiUnit {
    pub id: ZiId,
    pub name: String,
    pub parent: Option<ZiId>,
    pub children: Vec<ZiId>,
    pub channels: BTreeSet<String>,
    pub isolated_peers: BTreeSet<ZiId>,
    pub coupled_peers: Vec<(ZiId, CouplingEdgeKind)>,
    pub reserve: BigRat,
    pub floor: BigRat,
    pub supply: BigRat,
    pub drain: BigRat,
    /// Macro equivalence class in the parent's observation window (`p_parent(state)`).
    pub macro_fiber_class: u32,
    /// Whether micro-level dynamics remain enclosed inside `p_parent^{-1}(macro_fiber_class)`.
    pub closed_in_parent_window: bool,
    /// Whether child fibers are individually closed yet merge heterogeneous fates at this level.
    pub inter_yun_fate_mismatch: bool,
    pub alive: bool,
    pub criteria: FiveCriteriaStatus,
}

impl ZiUnit {
    pub fn new(id: ZiId, name: impl Into<String>, parent: Option<ZiId>) -> Self {
        Self {
            id,
            name: name.into(),
            parent,
            children: Vec::new(),
            channels: BTreeSet::new(),
            isolated_peers: BTreeSet::new(),
            coupled_peers: Vec::new(),
            reserve: BigRat::from_i64(10),
            floor: BigRat::zero(),
            supply: BigRat::from_i64(2),
            drain: BigRat::from_i64(1),
            macro_fiber_class: 0,
            closed_in_parent_window: true,
            inter_yun_fate_mismatch: false,
            alive: true,
            criteria: FiveCriteriaStatus::all_healthy(),
        }
    }

    pub fn headroom(&self) -> BigRat {
        self.reserve.sub(&self.floor).unwrap_or_else(|_| BigRat::zero())
    }

    pub fn recompute_criteria(&mut self) {
        self.criteria.reserve_headroom_ok = self.reserve >= self.floor && self.alive;
    }

    pub fn state_digest64(&self) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        let mix = |acc: &mut u64, bytes: &[u8]| {
            for &b in bytes {
                *acc ^= b as u64;
                *acc = acc.wrapping_mul(0x100000001b3);
            }
        };
        mix(&mut h, &self.id.0.to_le_bytes());
        mix(&mut h, self.name.as_bytes());
        mix(&mut h, self.reserve.to_display().as_bytes());
        mix(&mut h, self.floor.to_display().as_bytes());
        mix(&mut h, self.supply.to_display().as_bytes());
        mix(&mut h, self.drain.to_display().as_bytes());
        mix(&mut h, &self.macro_fiber_class.to_le_bytes());
        mix(
            &mut h,
            &[
                self.closed_in_parent_window as u8,
                self.inter_yun_fate_mismatch as u8,
                self.alive as u8,
                self.criteria.non_degenerate_distinct as u8,
                self.criteria.closure_biyun as u8,
                self.criteria.write_isolated as u8,
                self.criteria.reserve_headroom_ok as u8,
                self.criteria.holonomy_twist_free as u8,
            ],
        );
        h
    }
}

/// Persistent cross-scale topology index (`母 <-> 子` + horizontal couplings).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ZiTopologyIndex {
    pub units: BTreeMap<ZiId, ZiUnit>,
    pub name_to_id: BTreeMap<String, ZiId>,
}

impl ZiTopologyIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, mut unit: ZiUnit) {
        unit.recompute_criteria();
        let id = unit.id;
        let parent = unit.parent;
        self.name_to_id.insert(unit.name.clone(), id);
        self.units.insert(id, unit);
        if let Some(pid) = parent {
            if let Some(p) = self.units.get_mut(&pid) {
                if !p.children.contains(&id) {
                    p.children.push(id);
                }
            }
        }
    }

    pub fn get(&self, id: ZiId) -> Option<&ZiUnit> {
        self.units.get(&id)
    }

    pub fn get_by_name(&self, name: &str) -> Option<&ZiUnit> {
        self.name_to_id.get(name).and_then(|id| self.units.get(id))
    }

    pub fn next_id(&self) -> ZiId {
        let max_id = self.units.keys().next_back().map(|z| z.0 + 1).unwrap_or(1);
        ZiId(max_id)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelfZiHealthDelta {
    pub zi_id: ZiId,
    pub zi_name: String,
    pub pre_criteria: FiveCriteriaStatus,
    pub post_criteria: FiveCriteriaStatus,
    pub pre_headroom: BigRat,
    pub post_headroom: BigRat,
    pub retired_to_tui: bool,
}

impl SelfZiHealthDelta {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("zi_id", V::number(self.zi_id.0 as usize)),
            ("zi_name", V::String(self.zi_name.clone())),
            ("pre_criteria", self.pre_criteria.to_json()),
            ("post_criteria", self.post_criteria.to_json()),
            ("pre_headroom", V::String(self.pre_headroom.to_display())),
            ("post_headroom", V::String(self.post_headroom.to_display())),
            ("retired_to_tui", V::Bool(self.retired_to_tui)),
        ])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RippleKind {
    DownstreamCoupled,
    TearAmbientSidechannel,
}

impl RippleKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::DownstreamCoupled => "DOWNSTREAM_COUPLED",
            Self::TearAmbientSidechannel => "TEAR_AMBIENT_SIDECHANNEL",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ShieldedPeer {
    pub peer_id: ZiId,
    pub peer_name: String,
    pub frame_digest_unchanged: bool,
}

impl ShieldedPeer {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("peer_id", V::number(self.peer_id.0 as usize)),
            ("peer_name", V::String(self.peer_name.clone())),
            (
                "frame_digest_unchanged",
                V::Bool(self.frame_digest_unchanged),
            ),
            ("shield_status", V::from("ModularWriteIsolated")),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RippledPeer {
    pub peer_id: ZiId,
    pub peer_name: String,
    pub kind: RippleKind,
    pub detail: String,
}

impl RippledPeer {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("peer_id", V::number(self.peer_id.0 as usize)),
            ("peer_name", V::String(self.peer_name.clone())),
            ("kind", V::from(self.kind.code())),
            ("detail", V::String(self.detail.clone())),
        ])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VerticalTag {
    /// Green shield: micro oscillation stayed inside parent's closed macro fiber (`O(1)` early stop).
    DynamicOscillationShielded,
    /// Red penetration: intra-fiber failure/exhaustion/split leaks upward to parent & ancestors.
    IntraYunLeakage,
    /// Red penetration: individually closed micro fibers with mismatched fates leak at coarse merge.
    InterYunAggregationLeakage,
}

impl VerticalTag {
    pub const fn code(self) -> &'static str {
        match self {
            Self::DynamicOscillationShielded => "DYNAMIC_OSCILLATION_SHIELDED",
            Self::IntraYunLeakage => "INTRA_YUN_LEAKAGE",
            Self::InterYunAggregationLeakage => "INTER_YUN_AGGREGATION_LEAKAGE",
        }
    }

    pub const fn glyph(self) -> &'static str {
        match self {
            Self::DynamicOscillationShielded => "动振荡屏蔽",
            Self::IntraYunLeakage => "内蕴上透",
            Self::InterYunAggregationLeakage => "跨蕴合透",
        }
    }

    pub const fn color(self) -> &'static str {
        match self {
            Self::DynamicOscillationShielded => "green",
            Self::IntraYunLeakage | Self::InterYunAggregationLeakage => "red",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerticalAscentStep {
    pub source_zi: ZiId,
    pub ancestor_zi: ZiId,
    pub ancestor_name: String,
    pub depth: usize,
    pub tag: VerticalTag,
    pub early_stopped: bool,
    pub detail: String,
}

impl VerticalAscentStep {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("source_zi", V::number(self.source_zi.0 as usize)),
            ("ancestor_zi", V::number(self.ancestor_zi.0 as usize)),
            ("ancestor_name", V::String(self.ancestor_name.clone())),
            ("depth", V::number(self.depth)),
            ("tag", V::from(self.tag.code())),
            ("glyph", V::from(self.tag.glyph())),
            ("color", V::from(self.tag.color())),
            ("early_stopped", V::Bool(self.early_stopped)),
            ("detail", V::String(self.detail.clone())),
        ])
    }
}

/// Complete lossless `Δ子` report generated inline by `commit_delta`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ZiRippleReport {
    pub self_health: Vec<SelfZiHealthDelta>,
    pub shielded_peers: Vec<ShieldedPeer>,
    pub rippled_peers: Vec<RippledPeer>,
    pub vertical_chain: Vec<VerticalAscentStep>,
}

impl ZiRippleReport {
    pub fn is_empty(&self) -> bool {
        self.self_health.is_empty()
            && self.shielded_peers.is_empty()
            && self.rippled_peers.is_empty()
            && self.vertical_chain.is_empty()
    }

    pub fn has_red_leakage(&self) -> bool {
        self.vertical_chain
            .iter()
            .any(|v| v.tag != VerticalTag::DynamicOscillationShielded)
            || self
                .rippled_peers
                .iter()
                .any(|p| p.kind == RippleKind::TearAmbientSidechannel)
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("has_ripple", V::Bool(!self.is_empty())),
            ("has_red_leakage", V::Bool(self.has_red_leakage())),
            (
                "self_health",
                V::Array(
                    self.self_health
                        .iter()
                        .map(SelfZiHealthDelta::to_json)
                        .collect(),
                ),
            ),
            (
                "shielded_peers",
                V::Array(
                    self.shielded_peers
                        .iter()
                        .map(ShieldedPeer::to_json)
                        .collect(),
                ),
            ),
            (
                "rippled_peers",
                V::Array(
                    self.rippled_peers
                        .iter()
                        .map(RippledPeer::to_json)
                        .collect(),
                ),
            ),
            (
                "vertical_chain",
                V::Array(
                    self.vertical_chain
                        .iter()
                        .map(VerticalAscentStep::to_json)
                        .collect(),
                ),
            ),
        ])
    }
}

/// Incremental `O(|Cone|)` cross-scale ripple propagator.
pub struct ZiRippleEngine;

impl ZiRippleEngine {
    pub fn propagate(
        pre: &ZiTopologyIndex,
        post: &ZiTopologyIndex,
        dirty_zis: &BTreeSet<ZiId>,
    ) -> ZiRippleReport {
        let mut report = ZiRippleReport::default();
        let mut seen_shielded = BTreeSet::new();

        for &zi_id in dirty_zis {
            let Some(post_zi) = post.get(zi_id) else {
                continue;
            };
            let pre_zi = pre.get(zi_id);
            let pre_criteria = pre_zi
                .map(|z| z.criteria)
                .unwrap_or_else(FiveCriteriaStatus::all_healthy);
            let pre_headroom = pre_zi.map(ZiUnit::headroom).unwrap_or_else(BigRat::zero);
            let post_headroom = post_zi.headroom();
            let retired_to_tui = pre_zi.is_some_and(|z| z.alive) && !post_zi.alive;

            // 1. Self 5-criteria health delta
            report.self_health.push(SelfZiHealthDelta {
                zi_id,
                zi_name: post_zi.name.clone(),
                pre_criteria,
                post_criteria: post_zi.criteria,
                pre_headroom,
                post_headroom,
                retired_to_tui,
            });

            // 2. Horizontal causal light-cone (isolated shields vs coupled / ambient sidechannels)
            for &peer_id in &post_zi.isolated_peers {
                if !seen_shielded.insert(peer_id) {
                    continue;
                }
                if let Some(peer_post) = post.get(peer_id) {
                    let unchanged = pre
                        .get(peer_id)
                        .is_some_and(|peer_pre| peer_pre.state_digest64() == peer_post.state_digest64());
                    report.shielded_peers.push(ShieldedPeer {
                        peer_id,
                        peer_name: peer_post.name.clone(),
                        frame_digest_unchanged: unchanged,
                    });
                }
            }

            for (peer_id, edge_kind) in &post_zi.coupled_peers {
                let Some(peer_post) = post.get(*peer_id) else {
                    continue;
                };
                match edge_kind {
                    CouplingEdgeKind::DownstreamFlow => {
                        report.rippled_peers.push(RippledPeer {
                            peer_id: *peer_id,
                            peer_name: peer_post.name.clone(),
                            kind: RippleKind::DownstreamCoupled,
                            detail: format!("{} 沿下游耦合波及 {}", post_zi.name, peer_post.name),
                        });
                    }
                    CouplingEdgeKind::SharedAmbientPool {
                        pool_name,
                        pool_supply,
                    } => {
                        let total_drain = post_zi
                            .drain
                            .add(&peer_post.drain)
                            .unwrap_or_else(|_| BigRat::zero());
                        if &total_drain > pool_supply {
                            report.rippled_peers.push(RippledPeer {
                                peer_id: *peer_id,
                                peer_name: peer_post.name.clone(),
                                kind: RippleKind::TearAmbientSidechannel,
                                detail: format!(
                                    "共池 {} 总耗({}) 逾 共补({}) -> TEAR_AMBIENT_SIDECHANNEL",
                                    pool_name,
                                    total_drain.to_display(),
                                    pool_supply.to_display()
                                ),
                            });
                        } else {
                            report.rippled_peers.push(RippledPeer {
                                peer_id: *peer_id,
                                peer_name: peer_post.name.clone(),
                                kind: RippleKind::DownstreamCoupled,
                                detail: format!(
                                    "共池 {} 总耗({}) 不逾 共补({})",
                                    pool_name,
                                    total_drain.to_display(),
                                    pool_supply.to_display()
                                ),
                            });
                        }
                    }
                }
            }

            // 3. Vertical micro -> meso -> macro parent chain
            let pre_macro_class = pre_zi
                .map(|z| z.macro_fiber_class)
                .unwrap_or(post_zi.macro_fiber_class);
            let same_macro_fiber = pre_macro_class == post_zi.macro_fiber_class;
            let micro_healthy = post_zi.alive
                && post_zi.criteria.reserve_headroom_ok
                && post_zi.criteria.closure_biyun
                && post_zi.criteria.holonomy_twist_free;

            let mut cur_parent = post_zi.parent;
            let mut depth = 1usize;
            while let Some(pid) = cur_parent {
                if depth > 64 {
                    break;
                }
                let Some(parent_zi) = post.get(pid) else {
                    break;
                };
                let parent_inter_mismatch =
                    parent_zi.inter_yun_fate_mismatch || post_zi.inter_yun_fate_mismatch;

                if depth == 1
                    && micro_healthy
                    && same_macro_fiber
                    && post_zi.closed_in_parent_window
                    && !parent_inter_mismatch
                    && parent_zi.criteria.reserve_headroom_ok
                {
                    // Green Shield: O(1) early stop — grandparent is NEVER dirtied or traversed!
                    report.vertical_chain.push(VerticalAscentStep {
                        source_zi: zi_id,
                        ancestor_zi: pid,
                        ancestor_name: parent_zi.name.clone(),
                        depth,
                        tag: VerticalTag::DynamicOscillationShielded,
                        early_stopped: true,
                        detail: format!(
                            "{} 内部振荡闭锁于 {} 同一宏蕴(类#{})，绿盾 O(1) 早停",
                            post_zi.name, parent_zi.name, post_zi.macro_fiber_class
                        ),
                    });
                    break;
                }

                let tag = if parent_inter_mismatch {
                    VerticalTag::InterYunAggregationLeakage
                } else {
                    VerticalTag::IntraYunLeakage
                };
                let detail = if tag == VerticalTag::InterYunAggregationLeakage {
                    format!(
                        "{} -> {} 触发跨蕴合透(各微蕴局部闭合而粗合异命)",
                        post_zi.name, parent_zi.name
                    )
                } else {
                    format!(
                        "{} -> {} 触发内蕴上透(净储={} / 闭蕴={} / 存续={})",
                        post_zi.name,
                        parent_zi.name,
                        post_zi.headroom().to_display(),
                        post_zi.criteria.closure_biyun,
                        post_zi.alive
                    )
                };
                report.vertical_chain.push(VerticalAscentStep {
                    source_zi: zi_id,
                    ancestor_zi: pid,
                    ancestor_name: parent_zi.name.clone(),
                    depth,
                    tag,
                    early_stopped: false,
                    detail,
                });
                cur_parent = parent_zi.parent;
                depth += 1;
            }
        }

        report
    }
}
