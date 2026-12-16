//! Wen 4.0 Bracketless Classical Syntax Combinators (`所 / 者 / 使·令 / 以 / 于 / 其·零省`)
//! built purely on `I × 临` (`FocusStack` inside `sealed_slab::SessionSlab`).
//!
//! First-Principles Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO floats, ZERO Cyc story words.
//! - Zero L0 bloat: all 6 combinators lower deterministically to existing L0 atoms & open
//!   precondition fibers (`映 / 有 / 域 / 合 / 施 / 境`) without adding any L0 primitive.
//! - Delta-IS-Execution: evaluators take ONLY `&ReadOnlyStateView<'_>` and emit `ProposedDelta`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{EpistemicVerdict, InfoPolarity, QueSubkind, StateRootSlot};
use crate::precond::{FieldVal, ObjectVal};
use crate::sealed_slab::{
    fnv1a_init, fnv1a_mix,
    sealed_slab::ReadOnlyStateView,
    ClaimRecord, DeltaChangeAccount, DeltaInfoAccount, DeltaPhiAccount, DomainSchema, MutationAtom,
    ProposedDelta, WriteFootprint,
};
use crate::zi_ripple::ZiUnit;

/// The 6 deterministic bracketless Wen 4.0 syntax combinators on `I × 临`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum SyntaxCombinatorKind {
    /// `所`: Image-adjoint transpose `Im(f) / Σ_f(⊤) -> Y`.
    Suo,
    /// `者`: Predicate fiber condensation `{x // P x}`.
    Zhe,
    /// `使 / 令`: Causative lift into write-isolated `施` + ANF `令` local binding + `ZiRippleEngine`.
    Shi,
    /// `以`: Mediator / instrument binding restoring `MISSING_CLOSURE_MEDIATOR` to `定`.
    Yi,
    /// `于`: Horizon / carrier anchoring calibrating `FocusStack` active domain/window.
    Yu,
    /// `其 / 零省`: `FocusStack` anaphora & ellipsis resolution (unique top -> `定`; tied/empty -> `缺 [E-WEN4-ELLIPSIS-AMBIG]`).
    Qi,
}

impl SyntaxCombinatorKind {
    pub const fn glyph(self) -> &'static str {
        match self {
            Self::Suo => "所",
            Self::Zhe => "者",
            Self::Shi => "使",
            Self::Yi => "以",
            Self::Yu => "于",
            Self::Qi => "其",
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Suo => "ImageAdjointTranspose",
            Self::Zhe => "PredicateFiberCondensation",
            Self::Shi => "CausativeSurgicalLift",
            Self::Yi => "MediatorInstrumentBind",
            Self::Yu => "HorizonCarrierAnchor",
            Self::Qi => "FocusStackEllipsisResolve",
        }
    }

    pub const fn dao_anchor(self) -> &'static str {
        match self {
            Self::Suo => "Dao.Core.Morphism.ImageAdjoint",
            Self::Zhe => "Dao.Core.Modal.Exists.FiberCondense",
            Self::Shi => "Dao.Core.SurgicalIntervention",
            Self::Yi => "Dao.Core.CoproductAndCovering.ClosureMediator",
            Self::Yu => "Dao.Core.Observation.HorizonAnchor",
            Self::Qi => "Wen4FocusStack.resolveUniqueTop",
        }
    }
}

/// A single active focus frame on `临` (`FocusStack`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusFrame {
    pub label: String,
    pub domain: String,
    pub salience: u32,
    pub source_combinator: String,
    pub horizon_window: Option<String>,
    pub condensed_predicate: Option<String>,
    pub image_of_morphism: Option<String>,
}

impl FocusFrame {
    pub fn digest64(&self) -> u64 {
        let mut h = fnv1a_init();
        h = fnv1a_mix(h, self.label.as_bytes());
        h = fnv1a_mix(h, b":");
        h = fnv1a_mix(h, self.domain.as_bytes());
        h = fnv1a_mix(h, &self.salience.to_le_bytes());
        h = fnv1a_mix(h, self.source_combinator.as_bytes());
        if let Some(w) = &self.horizon_window {
            h = fnv1a_mix(h, w.as_bytes());
        }
        if let Some(p) = &self.condensed_predicate {
            h = fnv1a_mix(h, p.as_bytes());
        }
        if let Some(m) = &self.image_of_morphism {
            h = fnv1a_mix(h, m.as_bytes());
        }
        h
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("label", V::String(self.label.clone())),
            ("domain", V::String(self.domain.clone())),
            ("salience", V::number(self.salience as usize)),
            ("source_combinator", V::String(self.source_combinator.clone())),
            (
                "horizon_window",
                match &self.horizon_window {
                    Some(w) => V::String(w.clone()),
                    None => V::Null,
                },
            ),
            (
                "condensed_predicate",
                match &self.condensed_predicate {
                    Some(p) => V::String(p.clone()),
                    None => V::Null,
                },
            ),
            (
                "image_of_morphism",
                match &self.image_of_morphism {
                    Some(m) => V::String(m.clone()),
                    None => V::Null,
                },
            ),
        ])
    }
}

/// Result of `其 / 零省` resolution over `I × 临`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FocusResolution {
    Unique(FocusFrame),
    Ambiguous(Vec<FocusFrame>),
    Empty,
}

/// Persistent `临` focus stack residing inside `sealed_slab::SessionSlab` (`LiveWorldState`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FocusStack {
    pub frames: Vec<FocusFrame>,
    pub active_domain: Option<String>,
    pub active_horizon: Option<String>,
    pub active_instrument: Option<String>,
    pub next_salience: u32,
}

impl FocusStack {
    pub fn new() -> Self {
        Self {
            frames: Vec::new(),
            active_domain: None,
            active_horizon: None,
            active_instrument: None,
            next_salience: 1,
        }
    }

    /// Push a focus frame. When `same_rank` is true and at least one frame exists,
    /// the new frame shares the current top salience so simultaneous `同秩并列` bindings
    /// tie cleanly for fail-closed ambiguity detection.
    pub fn push_frame(&mut self, mut frame: FocusFrame, same_rank: bool) {
        let sal = if same_rank {
            self.frames
                .last()
                .map(|f| f.salience)
                .unwrap_or(self.next_salience.max(1))
        } else {
            let s = self.next_salience.max(1);
            self.next_salience = s.saturating_add(1);
            s
        };
        if !same_rank && self.next_salience <= sal {
            self.next_salience = sal.saturating_add(1);
        }
        frame.salience = sal;
        self.frames.push(frame);
    }

    pub fn anchor_horizon(&mut self, domain: Option<String>, horizon: Option<String>) {
        if let Some(d) = domain {
            self.active_domain = Some(d);
        }
        if let Some(h) = horizon {
            self.active_horizon = Some(h);
        }
    }

    pub fn bind_instrument(&mut self, instrument: String) {
        self.active_instrument = Some(instrument);
    }

    /// Deterministic fail-closed `其 / 零省` focus resolution:
    /// - Filters frames by `domain_hint.or(active_domain)` and optional `required_field`.
    /// - Keeps each label's highest salience rank.
    /// - Unique highest-salience frame -> `FocusResolution::Unique`.
    /// - Tied top frames -> `FocusResolution::Ambiguous`.
    /// - Zero compatible frames -> `FocusResolution::Empty`.
    pub fn resolve_anaphora(
        &self,
        domain_hint: Option<&str>,
        required_field: Option<&str>,
        objects: &BTreeMap<String, ObjectVal>,
    ) -> FocusResolution {
        let eff_dom = domain_hint.or(self.active_domain.as_deref());

        // Collapse multiple promotions of the same label to its highest salience.
        let mut by_label: BTreeMap<String, FocusFrame> = BTreeMap::new();
        for f in &self.frames {
            if let Some(dom) = eff_dom {
                if f.domain != dom {
                    continue;
                }
            }
            if let Some(field) = required_field {
                match objects.get(&f.label) {
                    Some(obj) if obj.fields.contains_key(field) => {}
                    _ => continue,
                }
            }
            match by_label.get(&f.label) {
                Some(prev) if prev.salience >= f.salience => {}
                _ => {
                    by_label.insert(f.label.clone(), f.clone());
                }
            }
        }

        if by_label.is_empty() {
            return FocusResolution::Empty;
        }

        let max_sal = by_label.values().map(|f| f.salience).max().unwrap_or(0);
        let top: Vec<FocusFrame> = by_label
            .into_values()
            .filter(|f| f.salience == max_sal)
            .collect();

        if top.len() == 1 {
            FocusResolution::Unique(top.into_iter().next().unwrap())
        } else {
            FocusResolution::Ambiguous(top)
        }
    }

    pub fn digest64(&self) -> u64 {
        let mut h = fnv1a_init();
        h = fnv1a_mix(h, &self.next_salience.to_le_bytes());
        if let Some(d) = &self.active_domain {
            h = fnv1a_mix(h, b"dom:");
            h = fnv1a_mix(h, d.as_bytes());
        }
        if let Some(hz) = &self.active_horizon {
            h = fnv1a_mix(h, b"hor:");
            h = fnv1a_mix(h, hz.as_bytes());
        }
        if let Some(inst) = &self.active_instrument {
            h = fnv1a_mix(h, b"inst:");
            h = fnv1a_mix(h, inst.as_bytes());
        }
        for f in &self.frames {
            h = fnv1a_mix(h, &f.digest64().to_le_bytes());
        }
        h
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("depth", V::number(self.frames.len())),
            (
                "active_domain",
                match &self.active_domain {
                    Some(d) => V::String(d.clone()),
                    None => V::Null,
                },
            ),
            (
                "active_horizon",
                match &self.active_horizon {
                    Some(h) => V::String(h.clone()),
                    None => V::Null,
                },
            ),
            (
                "active_instrument",
                match &self.active_instrument {
                    Some(i) => V::String(i.clone()),
                    None => V::Null,
                },
            ),
            (
                "frames",
                V::Array(self.frames.iter().map(FocusFrame::to_json).collect()),
            ),
        ])
    }
}

/// Lossless `FullGlyphDelta` payload recording every `I × 临` focus-stack & combinator transition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusStackDelta {
    pub combinator: String,
    pub stack_depth_before: usize,
    pub stack_depth_after: usize,
    pub pushed_frames: Vec<FocusFrame>,
    pub active_domain_after: Option<String>,
    pub active_horizon_after: Option<String>,
    pub active_instrument_after: Option<String>,
    pub resolved_target: Option<String>,
    pub tied_candidates: Vec<String>,
}

impl FocusStackDelta {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("combinator", V::String(self.combinator.clone())),
            ("stack_depth_before", V::number(self.stack_depth_before)),
            ("stack_depth_after", V::number(self.stack_depth_after)),
            (
                "pushed_frames",
                V::Array(self.pushed_frames.iter().map(FocusFrame::to_json).collect()),
            ),
            (
                "active_domain_after",
                match &self.active_domain_after {
                    Some(d) => V::String(d.clone()),
                    None => V::Null,
                },
            ),
            (
                "active_horizon_after",
                match &self.active_horizon_after {
                    Some(h) => V::String(h.clone()),
                    None => V::Null,
                },
            ),
            (
                "active_instrument_after",
                match &self.active_instrument_after {
                    Some(i) => V::String(i.clone()),
                    None => V::Null,
                },
            ),
            (
                "resolved_target",
                match &self.resolved_target {
                    Some(t) => V::String(t.clone()),
                    None => V::Null,
                },
            ),
            (
                "tied_candidates",
                V::Array(
                    self.tied_candidates
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
        ])
    }
}

// ============================================================================
// Pure Read-Only Combinator Evaluators (`&ReadOnlyStateView<'_> -> ProposedDelta`)
// ============================================================================

/// `所`: Image-adjoint transpose `Im(f) / Σ_f(⊤) -> target_domain`, pushing onto `FocusStack`.
pub fn eval_suo_transpose(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    alias_name: &str,
    morphism_name: &str,
    target_domain: &str,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let stack = &world.focus_stack;
    let depth_before = stack.frames.len();

    let resolved_dom = world
        .bridges
        .iter()
        .find(|b| b.name == morphism_name)
        .map(|b| b.dst_domain.clone())
        .filter(|d| !d.is_empty())
        .unwrap_or_else(|| target_domain.to_string());

    let mut sim_stack = stack.clone();
    let frame = FocusFrame {
        label: alias_name.to_string(),
        domain: resolved_dom.clone(),
        salience: 0,
        source_combinator: String::from("所"),
        horizon_window: stack.active_horizon.clone(),
        condensed_predicate: None,
        image_of_morphism: Some(morphism_name.to_string()),
    };
    sim_stack.push_frame(frame.clone(), false);
    let pushed = sim_stack.frames.last().cloned().unwrap();

    let mut fields = Vec::new();
    if let Some(d) = world.domains.get(&resolved_dom) {
        fields = d.fields.clone();
    }

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Syntax.Suo(所·像域转置)"),
        dao_anchor: String::from(SyntaxCombinatorKind::Suo.dao_anchor()),
        pre_digest64,
        polarity: InfoPolarity::IntroduceExtend,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::EnvRoot)
            .with_root(StateRootSlot::GoalRoot),
        mutations: vec![
            MutationAtom::RegisterDomain(DomainSchema {
                name: alias_name.to_string(),
                fields,
                universe_level: Some(1),
                is_polymorphic: false,
            }),
            MutationAtom::PushFocusFrame {
                frame: pushed.clone(),
                same_rank: false,
            },
        ],
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("所{} : Im({}) -> {}", alias_name, morphism_name, resolved_dom)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before: wall,
            wall_after: wall,
            notes: vec![format!("像域伴随转置 Σ_{}(⊤) 入临焦点栈", morphism_name)],
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("所({}) -> {}", morphism_name, alias_name)),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            focus_event: Some(FocusStackDelta {
                combinator: String::from("所"),
                stack_depth_before: depth_before,
                stack_depth_after: sim_stack.frames.len(),
                pushed_frames: vec![pushed],
                active_domain_after: sim_stack.active_domain,
                active_horizon_after: sim_stack.active_horizon,
                active_instrument_after: sim_stack.active_instrument,
                resolved_target: Some(alias_name.to_string()),
                tied_candidates: Vec::new(),
            }),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}

/// `者`: Predicate fiber condensation `{x // P x}` pushing condensed carrier onto `FocusStack`.
pub fn eval_zhe_condense(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    pred_name: &str,
    carrier_domain: &str,
    witness_label: &str,
    cond_summary: &str,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let stack = &world.focus_stack;
    let depth_before = stack.frames.len();

    let mut sim_stack = stack.clone();
    let frame = FocusFrame {
        label: witness_label.to_string(),
        domain: carrier_domain.to_string(),
        salience: 0,
        source_combinator: String::from("者"),
        horizon_window: stack.active_horizon.clone(),
        condensed_predicate: Some(pred_name.to_string()),
        image_of_morphism: None,
    };
    sim_stack.push_frame(frame, false);
    let pushed = sim_stack.frames.last().cloned().unwrap();

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Syntax.Zhe(者·纤维凝缩)"),
        dao_anchor: String::from(SyntaxCombinatorKind::Zhe.dao_anchor()),
        pre_digest64,
        polarity: InfoPolarity::IntroduceExtend,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::EnvRoot)
            .with_root(StateRootSlot::ClaimRoot)
            .with_root(StateRootSlot::GoalRoot),
        mutations: vec![
            MutationAtom::RecordClaim(ClaimRecord {
                id: format!("者:{}@{}", pred_name, span.0),
                verdict: EpistemicVerdict::Ding,
                detail: format!("{{{} : {} // {}}} 凝缩入临", witness_label, carrier_domain, cond_summary),
                fiber_split_pair: None,
            }),
            MutationAtom::PushFocusFrame {
                frame: pushed.clone(),
                same_rank: false,
            },
        ],
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("者纤维凝缩 {} ({})", pred_name, carrier_domain)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before: wall,
            wall_after: wall,
            notes: vec![format!("谓词纤维 {{x // {}}} 入临焦点栈", cond_summary)],
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("者({}) -> {}", pred_name, witness_label)),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            focus_event: Some(FocusStackDelta {
                combinator: String::from("者"),
                stack_depth_before: depth_before,
                stack_depth_after: sim_stack.frames.len(),
                pushed_frames: vec![pushed],
                active_domain_after: sim_stack.active_domain,
                active_horizon_after: sim_stack.active_horizon,
                active_instrument_after: sim_stack.active_instrument,
                resolved_target: Some(witness_label.to_string()),
                tied_candidates: Vec::new(),
            }),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}

/// `使 / 令`: Causative lift into write-isolated `施` (triggering `ZiRippleEngine`) AND/OR ANF `令`
/// slot binding on `FocusStack`.
pub fn eval_shi_causative_lift(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    bindings: &[(String, String, bool)], // (label, domain, same_rank)
    surgical_target: Option<(&str, &str)>, // (target_obj_or_zi, channel)
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let stack = &world.focus_stack;
    let depth_before = stack.frames.len();

    let mut sim_stack = stack.clone();
    let mut pushed_frames = Vec::new();
    let mut mutations = Vec::new();
    let mut footprint = WriteFootprint::empty().with_root(StateRootSlot::GoalRoot);

    for (label, dom, same_rank) in bindings {
        let frame = FocusFrame {
            label: label.clone(),
            domain: dom.clone(),
            salience: 0,
            source_combinator: glyph.to_string(),
            horizon_window: sim_stack.active_horizon.clone(),
            condensed_predicate: None,
            image_of_morphism: None,
        };
        sim_stack.push_frame(frame, *same_rank);
        let pushed = sim_stack.frames.last().cloned().unwrap();
        pushed_frames.push(pushed.clone());
        mutations.push(MutationAtom::PushFocusFrame {
            frame: pushed,
            same_rank: *same_rank,
        });
    }

    // Causative lift into write-isolated `施` AND trigger `ZiRippleEngine` on `CausalRoot`!
    let mut causal_note = format!("{}入临焦点栈", glyph);
    if let Some((target_name, channel)) = surgical_target {
        footprint = footprint.with_root(StateRootSlot::CausalRoot);
        let (zi_id, need_register) = if let Some(existing) = world.zi_index.get_by_name(target_name) {
            (existing.id, false)
        } else {
            (world.zi_index.next_id(), true)
        };
        footprint = footprint.with_channel(zi_id, channel);
        if need_register {
            let mut unit = ZiUnit::new(zi_id, target_name, None);
            unit.channels.insert(channel.to_string());
            mutations.push(MutationAtom::RegisterZi(unit));
        }
        mutations.push(MutationAtom::MutateZi {
            zi_id,
            channel: channel.to_string(),
            new_reserve: None,
            new_supply: None,
            new_drain: None,
            new_macro_fiber: None,
            closed_in_parent_window: Some(true),
            closure_biyun: Some(true),
            holonomy_twist_free: Some(true),
            inter_yun_fate_mismatch: Some(false),
            alive: Some(true),
        });

        // If the target object exists in `EnvRoot`, also ensure its causative channel field is positive.
        if let Some(mut obj) = world.objects.get(target_name).cloned() {
            let needs_update = !matches!(obj.fields.get(channel), Some(FieldVal::Rat(r)) if r.is_pos());
            if needs_update {
                obj.fields
                    .insert(channel.to_string(), FieldVal::Rat(BigRat::one()));
                footprint = footprint.with_root(StateRootSlot::EnvRoot);
                mutations.push(MutationAtom::RegisterObject(obj));
            }
        } else if pushed_frames.is_empty() {
            let fallback_dom = sim_stack
                .active_domain
                .clone()
                .unwrap_or_else(|| String::from("因果域"));
            let frame = FocusFrame {
                label: target_name.to_string(),
                domain: fallback_dom,
                salience: 0,
                source_combinator: String::from("使"),
                horizon_window: sim_stack.active_horizon.clone(),
                condensed_predicate: None,
                image_of_morphism: None,
            };
            sim_stack.push_frame(frame, false);
            let pushed = sim_stack.frames.last().cloned().unwrap();
            pushed_frames.push(pushed.clone());
            mutations.push(MutationAtom::PushFocusFrame {
                frame: pushed,
                same_rank: false,
            });
        }
        causal_note = format!("使/令升格写隔离施(子#{}:{})触发ZiRippleEngine", zi_id.0, channel);
    }

    let polarity = if surgical_target.is_some() {
        InfoPolarity::ShockConflict
    } else {
        InfoPolarity::IntroduceExtend
    };

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: if surgical_target.is_some() {
            String::from("Syntax.Shi(使·写隔离施提升)")
        } else {
            String::from("Syntax.Ling(令·焦点局部绑定)")
        },
        dao_anchor: String::from(SyntaxCombinatorKind::Shi.dao_anchor()),
        pre_digest64,
        polarity,
        verdict: EpistemicVerdict::Ding,
        footprint,
        mutations,
        delta_phi: DeltaPhiAccount {
            notes: vec![causal_note.clone()],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before: wall,
            wall_after: wall,
            notes: vec![causal_note.clone()],
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(causal_note),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            focus_event: Some(FocusStackDelta {
                combinator: glyph.to_string(),
                stack_depth_before: depth_before,
                stack_depth_after: sim_stack.frames.len(),
                pushed_frames,
                active_domain_after: sim_stack.active_domain,
                active_horizon_after: sim_stack.active_horizon,
                active_instrument_after: sim_stack.active_instrument,
                resolved_target: surgical_target.map(|(t, _)| t.to_string()),
                tied_candidates: Vec::new(),
            }),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}

/// `以`: Mediator / instrument binding restoring `MISSING_CLOSURE_MEDIATOR` to `定`.
pub fn eval_yi_mediator_bind(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    dst_name: &str,
    bridge_name: &str,
    substrate_name: &str,
    instrument_name: &str,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let stack = &world.focus_stack;
    let depth_before = stack.frames.len();

    let bridge = world.bridges.iter().find(|b| b.name == bridge_name);
    let sub_obj = world.objects.get(substrate_name);
    let inst_obj = world.objects.get(instrument_name);

    let (verdict, error_code, que_subkind, dst_obj_opt) = match (bridge, inst_obj) {
        (Some(b), Some(inst)) => {
            let mut out = ObjectVal::new(dst_name.to_string(), b.dst_domain.clone());
            // Copy rigid mediator instrument fields first (preserves closure/rigidity).
            for (k, v) in &inst.fields {
                out.fields.insert(k.clone(), v.clone());
            }
            // Combine substrate numeric contribution into matching target scale fields if present.
            if let Some(sub) = sub_obj {
                let sub_measure = sub
                    .fields
                    .values()
                    .find_map(|fv| match fv {
                        FieldVal::Rat(r) => Some(r.clone()),
                        _ => None,
                    })
                    .unwrap_or_else(BigRat::zero);
                if let Some(FieldVal::Rat(base_w)) = out.fields.get("重").cloned() {
                    if let Ok(sum) = base_w.add(&sub_measure) {
                        out.fields.insert(String::from("重"), FieldVal::Rat(sum));
                    }
                }
            }
            if let Some((mf, mv)) = &b.mediator_field {
                out.fields
                    .entry(mf.clone())
                    .or_insert_with(|| FieldVal::Rat(mv.clone()));
            }
            // Check mediator closure field is valid & positive.
            let closure_ok = b
                .mediator_field
                .as_ref()
                .map(|(mf, _)| matches!(out.fields.get(mf), Some(FieldVal::Rat(r)) if r.is_pos()))
                .unwrap_or(true);
            if closure_ok {
                (EpistemicVerdict::Ding, None, None, Some(out))
            } else {
                (
                    EpistemicVerdict::Que,
                    Some(String::from("MISSING_CLOSURE_MEDIATOR")),
                    Some(QueSubkind::FiberSplit),
                    None,
                )
            }
        }
        _ => (
            EpistemicVerdict::Que,
            Some(String::from("MISSING_CLOSURE_MEDIATOR")),
            Some(QueSubkind::FiberSplit),
            None,
        ),
    };

    let mut sim_stack = stack.clone();
    sim_stack.bind_instrument(instrument_name.to_string());
    let mut pushed_frames = Vec::new();
    let mut mutations = vec![MutationAtom::BindFocusInstrument {
        instrument: instrument_name.to_string(),
    }];
    let mut footprint = WriteFootprint::empty()
        .with_root(StateRootSlot::ClaimRoot)
        .with_root(StateRootSlot::GoalRoot);

    if let Some(obj) = dst_obj_opt {
        let dom = obj.domain.clone();
        footprint = footprint.with_root(StateRootSlot::EnvRoot);
        mutations.push(MutationAtom::RegisterObject(obj));
        let frame = FocusFrame {
            label: dst_name.to_string(),
            domain: dom,
            salience: 0,
            source_combinator: String::from("以"),
            horizon_window: sim_stack.active_horizon.clone(),
            condensed_predicate: None,
            image_of_morphism: Some(bridge_name.to_string()),
        };
        sim_stack.push_frame(frame, false);
        let pushed = sim_stack.frames.last().cloned().unwrap();
        pushed_frames.push(pushed.clone());
        mutations.push(MutationAtom::PushFocusFrame {
            frame: pushed,
            same_rank: false,
        });
    }

    mutations.push(MutationAtom::RecordClaim(ClaimRecord {
        id: format!("以:{}=>{}", instrument_name, dst_name),
        verdict,
        detail: if verdict == EpistemicVerdict::Ding {
            format!(
                "以{}为介补全{}闭合见证，消解 MISSING_CLOSURE_MEDIATOR -> 定",
                instrument_name, bridge_name
            )
        } else {
            format!("以{}补介未成，仍缺闭合中介", instrument_name)
        },
        fiber_split_pair: None,
    }));

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Syntax.Yi(以·闭合中介绑定)"),
        dao_anchor: String::from(SyntaxCombinatorKind::Yi.dao_anchor()),
        pre_digest64,
        polarity: if verdict == EpistemicVerdict::Ding {
            InfoPolarity::RefineSplit
        } else {
            InfoPolarity::ModalDefer
        },
        verdict,
        footprint,
        mutations,
        delta_phi: DeltaPhiAccount {
            notes: vec![format!(
                "以({})合({})于({}) -> {}",
                instrument_name,
                substrate_name,
                dst_name,
                verdict.glyph()
            )],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            que_subkind,
            wall_before: wall,
            wall_after: wall,
            error_code,
            notes: vec![String::from("闭合中介注入恢复定")],
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("以{}得{}", instrument_name, dst_name)),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            focus_event: Some(FocusStackDelta {
                combinator: String::from("以"),
                stack_depth_before: depth_before,
                stack_depth_after: sim_stack.frames.len(),
                pushed_frames,
                active_domain_after: sim_stack.active_domain,
                active_horizon_after: sim_stack.active_horizon,
                active_instrument_after: sim_stack.active_instrument,
                resolved_target: Some(dst_name.to_string()),
                tied_candidates: Vec::new(),
            }),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}

/// `于`: Horizon / carrier anchoring calibrating `FocusStack` active domain/window.
pub fn eval_yu_anchor(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    domain_opt: Option<&str>,
    horizon_opt: Option<&str>,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let stack = &world.focus_stack;

    let mut sim_stack = stack.clone();
    sim_stack.anchor_horizon(
        domain_opt.map(|s| s.to_string()),
        horizon_opt.map(|s| s.to_string()),
    );

    // Guard against orthogonal carrier mismatch when a named domain does not exist at all.
    let domain_known = domain_opt
        .map(|d| world.domains.contains_key(d) || sim_stack.frames.iter().any(|f| f.domain == d))
        .unwrap_or(true);

    let (verdict, error_code) = if domain_known {
        (EpistemicVerdict::Ding, None)
    } else {
        (
            EpistemicVerdict::Bei,
            Some(String::from("ORTHOGONAL_DOMAIN_EMPTY")),
        )
    };

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Syntax.Yu(于·域境定锚)"),
        dao_anchor: String::from(SyntaxCombinatorKind::Yu.dao_anchor()),
        pre_digest64,
        polarity: if verdict == EpistemicVerdict::Ding {
            InfoPolarity::Conservative
        } else {
            InfoPolarity::ShockConflict
        },
        verdict,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::GoalRoot),
        mutations: vec![MutationAtom::AnchorFocusHorizon {
            domain: domain_opt.map(|s| s.to_string()),
            horizon: horizon_opt.map(|s| s.to_string()),
        }],
        delta_phi: DeltaPhiAccount {
            notes: vec![format!(
                "于定锚(域={:?}, 境={:?})",
                domain_opt, horizon_opt
            )],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before: wall,
            wall_after: wall,
            error_code,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("于({:?})", domain_opt.or(horizon_opt))),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            focus_event: Some(FocusStackDelta {
                combinator: String::from("于"),
                stack_depth_before: stack.frames.len(),
                stack_depth_after: sim_stack.frames.len(),
                pushed_frames: Vec::new(),
                active_domain_after: sim_stack.active_domain,
                active_horizon_after: sim_stack.active_horizon,
                active_instrument_after: sim_stack.active_instrument,
                resolved_target: None,
                tied_candidates: Vec::new(),
            }),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    }
}

/// `其 / 零省`: `FocusStack` resolution:
/// - Unique highest-salience compatible frame -> `定`
/// - Tied or empty -> fail-closed `缺 [E-WEN4-ELLIPSIS-AMBIG]`
pub fn eval_qi_ellipsis_resolve(
    view: &ReadOnlyStateView<'_>,
    glyph: &str,
    span: (usize, usize),
    domain_hint: Option<&str>,
    required_field: Option<&str>,
    claim_id: &str,
) -> ProposedDelta {
    let world = view.world();
    let pre_digest64 = view.state_digest64();
    let wall = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let stack = &world.focus_stack;

    let res = stack.resolve_anaphora(domain_hint, required_field, &world.objects);
    let (verdict, polarity, error_code, resolved_target, tied_candidates, detail) = match res {
        FocusResolution::Unique(frame) => (
            EpistemicVerdict::Ding,
            InfoPolarity::Conservative,
            None,
            Some(frame.label.clone()),
            Vec::new(),
            format!(
                "焦点栈唯一顶命中 {} (域={}, 秩={}) -> 定",
                frame.label, frame.domain, frame.salience
            ),
        ),
        FocusResolution::Ambiguous(cands) => {
            let names: Vec<String> = cands.into_iter().map(|f| f.label).collect();
            (
                EpistemicVerdict::Que,
                InfoPolarity::ShockConflict,
                Some(String::from("E-WEN4-ELLIPSIS-AMBIG")),
                None,
                names.clone(),
                format!(
                    "临焦点栈并列平票 {:?} -> fail-closed 缺 [E-WEN4-ELLIPSIS-AMBIG]",
                    names
                ),
            )
        }
        FocusResolution::Empty => (
            EpistemicVerdict::Que,
            InfoPolarity::ShockConflict,
            Some(String::from("E-WEN4-ELLIPSIS-AMBIG")),
            None,
            Vec::new(),
            String::from("临焦点栈零兼容候选 -> fail-closed 缺 [E-WEN4-ELLIPSIS-AMBIG]"),
        ),
    };

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Syntax.Qi(其·零省焦点消解)"),
        dao_anchor: String::from(SyntaxCombinatorKind::Qi.dao_anchor()),
        pre_digest64,
        polarity,
        verdict,
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::ClaimRoot)
            .with_root(StateRootSlot::GoalRoot),
        mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
            id: claim_id.to_string(),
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
            error_code,
            pronoun_candidates: tied_candidates.clone(),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("{}消解 -> {}", glyph, verdict.glyph())),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            focus_event: Some(FocusStackDelta {
                combinator: glyph.to_string(),
                stack_depth_before: stack.frames.len(),
                stack_depth_after: stack.frames.len(),
                pushed_frames: Vec::new(),
                active_domain_after: stack.active_domain.clone(),
                active_horizon_after: stack.active_horizon.clone(),
                active_instrument_after: stack.active_instrument.clone(),
                resolved_target,
                tied_candidates,
            }),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: Vec::new(),
    }
}
