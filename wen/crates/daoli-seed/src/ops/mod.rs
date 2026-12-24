//! Strictly read-only operator evaluators (`OperatorEvalFn`).
//!
//! Compile-time Delta-IS-Execution guarantee (`P-SILENT-WRITE`):
//! - Every function in `src/ops/**` accepts ONLY `&ReadOnlyStateView<'_>`.
//! - Physically impossible to hold `&mut SessionSlab`, `unsafe`, `static mut`, `Cell`, or `RefCell`.
//! - Produces open, lossless `ProposedDelta`s committed solely via `sealed_slab::commit_delta`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{
    dao_anchor_for_glyph, EpistemicVerdict, InfoPolarity, QueSubkind, StateRootSlot, WallTaint,
};
use crate::combinator::{
    propose_comb_expr, CombExpr, CombinatorFocusEvent, FocusEntry, FocusOrigin,
};
use crate::coprod_cover::{
    solve_coproduct_split, solve_cover_site, CoprodArm, CoverGlueStatus, CoverOverlap, CoverPatch,
    CoverSiteInput, OverlapConstraint,
};
use crate::precond::{
    adjudicate_precond, BridgeMorphism, FieldVal, ObjectVal, PrecondEvalCtx, PrecondNode,
    PrecondOutcome, YuanStance,
};
use crate::sealed_slab::{
    sealed_slab::ReadOnlyStateView, ChronicleRecord, ClaimRecord, DeltaChangeAccount,
    DeltaInfoAccount, DeltaPhiAccount, DomainSchema, MutationAtom, OperatorDef, ProposedDelta,
    RetiredWitnessRecord, ScaleLedgerEntry, StageGluingStatus, StageId, StageLineageRecord,
    StageMorphDelta, TuringStepRecord, WindowRecord, WriteFootprint,
};
use crate::stoch_f5::{IndependenceReport, RatFinDist};
use crate::yu_functor::{propose_yu_action, resolve_yu_ledger_for_entity, YuActionKind};
use crate::zi_ripple::{CouplingEdgeKind, ZiId, ZiUnit};

/// Typed operator actions covering all `05-wen4-first-principles` L0, L0+, execution, sandbox,
/// chronicle, and dynamically-defined composite L1 operators.
#[derive(Clone, Debug)]
pub enum GlyphAction {
    /// `域`: declare carrier domain (`立通域曰` / `立定域曰`).
    DeclareDomain {
        glyph: String,
        span: (usize, usize),
        schema: DomainSchema,
    },
    /// `立定曰<obj>，属<dom>`: register object instance.
    DeclareObject {
        glyph: String,
        span: (usize, usize),
        obj: ObjectVal,
    },
    /// `映`: register morphism / explicit cross-domain bridge (`立映曰`).
    DeclareBridge {
        glyph: String,
        span: (usize, usize),
        bridge: BridgeMorphism,
    },
    /// `立定曰<op> [细化 <parent>]`: register L1 operator & its open `PrecondNode` fiber.
    DeclareOperator {
        glyph: String,
        span: (usize, usize),
        name: String,
        refines_parent: Option<String>,
        params: Vec<(String, String)>,
        precond_nodes: Vec<PrecondNode>,
        target_field: Option<String>,
        body_summary: String,
    },
    /// `令 <dst> 为 <bridge> 于 <src>`: apply explicit bridge / mediator morphism.
    ApplyBridge {
        glyph: String,
        span: (usize, usize),
        dst_name: String,
        bridge_name: String,
        src_name: String,
    },
    /// `施 <op> 以 <args...>`: evaluate composite L1 operator against open `PrecondNode` DAG
    /// with lossless `L1 -> L0` `ZoomSpan` micro-frame unfolding!
    ApplyCompositeOp {
        glyph: String,
        span: (usize, usize),
        op_name: String,
        arg_bindings: Vec<(String, String)>, // (slot_name, object_name)
    },
    /// `探蕴`: dynamically grow an anti-monotonic `PrecondNode::Refines` leaf on an operator.
    TanYunGrowLeaf {
        glyph: String,
        span: (usize, usize),
        coarse_op: String,
        refined_op: String,
        added_node: PrecondNode,
    },
    /// `境`: register or refine/coarsen an observation window.
    ObserveWindow {
        glyph: String,
        span: (usize, usize),
        window: WindowRecord,
        is_refinement: bool,
        fiber_split_pair: Option<(String, String)>,
    },
    /// `分`: constructive coproduct branching + optional `合归` merge.
    CoprodBranch {
        glyph: String,
        span: (usize, usize),
        split_id: String,
        arms: Vec<CoprodArm>,
        merged_hegui: bool,
    },
    /// `覆`: covering atlas gluing & holonomy cycle check.
    CoverGlue {
        glyph: String,
        span: (usize, usize),
        site: CoverSiteInput,
    },
    /// `混` / `并` / `合`: exact `F5` `BigRat` distribution recording & independence analysis.
    StochRecord {
        glyph: String,
        span: (usize, usize),
        dist_id: String,
        dist: RatFinDist,
        independence: Option<IndependenceReport>,
        polarity: InfoPolarity,
    },
    /// `量`: ordered scale update (`储 / 补 / 耗 / 底线`).
    ScaleUpdate {
        glyph: String,
        span: (usize, usize),
        entry: ScaleLedgerEntry,
    },
    /// `子`: register a cross-scale unit `ZiUnit`.
    RegisterZi {
        glyph: String,
        span: (usize, usize),
        unit: ZiUnit,
    },
    /// `动 / 施`: mutate a `Zi` channel (triggers `ZiRippleEngine`).
    MutateZiChannel {
        glyph: String,
        span: (usize, usize),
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
        is_surgical: bool,
    },
    /// `述`: Wall-4 stratified quote check (`v < n`, else `E-WALL4-STRATA`).
    StratifiedQuote {
        glyph: String,
        span: (usize, usize),
        meta_stratum: u32,
        quoted_stratum: u32,
        quoted_text: String,
    },
    /// `理 / 验 / 愿 / 闻 / 运 / 用`: epistemic wall or totality transition.
    WallEvent {
        glyph: String,
        span: (usize, usize),
        added_taint: WallTaint,
        discharge_eff: bool,
        error_code: Option<String>,
        verdict: EpistemicVerdict,
        yuan_stance: Option<YuanStance>,
        chronicle: Option<ChronicleRecord>,
    },
    /// `临` enter / `退临` rollback counterfactual sandbox.
    LinSandbox {
        glyph: String,
        span: (usize, usize),
        enter: bool,
    },
    /// `退`: append-only chronicle witness retirement (never generates false `悖`).
    RetireWitness {
        glyph: String,
        span: (usize, usize),
        record: RetiredWitnessRecord,
    },
    /// `证`: proof goal open / discharge or claim verdict (including `其` pronoun ambiguity).
    ClaimOrGoal {
        glyph: String,
        span: (usize, usize),
        claim_id: String,
        verdict: EpistemicVerdict,
        polarity: InfoPolarity,
        detail: String,
        push_goal: Option<String>,
        discharge_goal: Option<String>,
        error_code: Option<String>,
        pronoun_candidates: Vec<String>,
    },
    /// `运 / 循`: Turing step record on `LedgerRoot`.
    TuringTick {
        glyph: String,
        span: (usize, usize),
        step: TuringStepRecord,
    },
    /// Wave 1 `先 / 隔`: asynchronous causal poset precedence & spacelike commutativity.
    CausalPosetCheck {
        glyph: String,
        span: (usize, usize),
        key: String,
        verdict: EpistemicVerdict,
        polarity: InfoPolarity,
        summary: String,
        error_code: Option<String>,
        witness: V,
    },
    /// Wave 1 `互饲`: exact `BigRat` M-matrix cyclic feedback solver.
    CyclicFeedbackCheck {
        glyph: String,
        span: (usize, usize),
        key: String,
        stable: bool,
        verdict: EpistemicVerdict,
        summary: String,
        error_code: Option<String>,
        witness: V,
    },
    /// Wave 2 `对易 / 扰测 / 换位 / 序守 / 溯复`: exact `Q(√2, i)` quantum `F6` evaluation.
    QuantumF6Eval {
        glyph: String,
        span: (usize, usize),
        key: String,
        verdict: EpistemicVerdict,
        polarity: InfoPolarity,
        que_subkind: Option<QueSubkind>,
        includes_measurement_backaction: bool,
        touch_window_root: bool,
        touch_causal_root: bool,
        error_code: Option<String>,
        summary: String,
        witness: V,
    },
    /// `导 / 夹 / 逼 / 指 / 取对`: algebraic differential ring & `F7` interval calculus evaluation.
    F7CalculusEval {
        glyph: String,
        span: (usize, usize),
        claim_id: String,
        verdict: EpistemicVerdict,
        polarity: InfoPolarity,
        scale_entry: Option<ScaleLedgerEntry>,
        error_code: Option<String>,
        detail: String,
        notes: Vec<String>,
    },
    /// Deterministic combinator algebra lowering & execution over `I × 临`.
    CombLower {
        glyph: String,
        span: (usize, usize),
        expr: CombExpr,
    },
    /// First-class `喻` lax functor declaration, application, composition & `喻逾其界` check.
    YuAnalogy {
        glyph: String,
        span: (usize, usize),
        op: YuActionKind,
    },
    /// Explicit lexical scope frame push/pop on `临` (`GoalRoot`) for declaration boundaries.
    FocusScope {
        glyph: String,
        span: (usize, usize),
        push_frame: bool,
        pop_frame: bool,
        entries: Vec<FocusEntry>,
        verdict: EpistemicVerdict,
        events: Vec<CombinatorFocusEvent>,
    },
    /// `开维`: Cross-stage dependent Sigma-fiber dimension expansion across all 4 accounts (`ΔΦ · Δ信 · Δ变 · Δ子`).
    OpenDimension {
        glyph: String,
        span: (usize, usize),
        name: String,
        from_domain: String,
        to_domain: String,
        branch_selector: String,
        new_coord: String,
        is_yan_s2: bool,
        section_verified: bool,
        gap_witness_pair: Option<(String, String)>,
        gluing_status: StageGluingStatus,
        cover_site: Option<CoverSiteInput>,
        /// Section, gap and gluing are the author's words, and nothing checked them.
        stated_only: bool,
    },
}

/// Canonical read-only operator evaluation signature (physically cannot mutate `SessionSlab`).
pub type OperatorEvalFn = fn(&GlyphAction, &ReadOnlyStateView<'_>) -> ProposedDelta;

pub fn propose_delta(action: &GlyphAction, view: &ReadOnlyStateView<'_>) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    match action {
        GlyphAction::DeclareDomain {
            glyph,
            span,
            schema,
        } => {
            let mut info = DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            };
            info.notes.push(format!(
                "注册{}「{}」(栏={:?})",
                if schema.is_polymorphic { "通域" } else { "定域" },
                schema.name,
                schema.fields
            ));
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.Carrier(域)"),
                dao_anchor: String::from(dao_anchor_for_glyph("域")),
                pre_digest64,
                polarity: InfoPolarity::IntroduceExtend,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations: vec![MutationAtom::RegisterDomain(schema.clone())],
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("立域 {}", schema.name)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: info,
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
        GlyphAction::DeclareObject { glyph, span, obj } => {
            let scope_depth = world.focus_stack.current_scope_depth();
            let order_idx = world.focus_stack.next_order_idx;
            let focus_entry = FocusEntry {
                name: obj.name.clone(),
                domain: obj.domain.clone(),
                weight: 1,
                scope_depth,
                order_idx,
                origin: FocusOrigin::ObjectDecl,
            };
            let focus_event = CombinatorFocusEvent {
                action: String::from("push"),
                origin: String::from(FocusOrigin::ObjectDecl.as_str()),
                candidates: vec![obj.name.clone()],
                resolved: Some(obj.name.clone()),
                scope_depth,
                weight: 1,
            };
            let mut mutations = vec![MutationAtom::RegisterObject(obj.clone())];
            if let Some(yu_name) = world.yu_object_tags.get(&obj.domain) {
                mutations.push(MutationAtom::TagYuObject {
                    entity: obj.name.clone(),
                    yu_name: yu_name.clone(),
                });
            }
            mutations.push(MutationAtom::PushFocus {
                entry: Some(focus_entry),
                new_frame: false,
            });
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L1.ObjectInstance(立定)"),
                dao_anchor: String::from("Dao.Core.Carrier"),
                pre_digest64,
                polarity: InfoPolarity::IntroduceExtend,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::EnvRoot)
                    .with_root(StateRootSlot::GoalRoot),
                mutations,
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("注册客体 {} : {}", obj.name, obj.domain)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: vec![focus_event],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::DeclareBridge {
            glyph,
            span,
            bridge,
        } => {
            let is_cross = bridge.src_domain != bridge.dst_domain;
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.Morphism(映)"),
                dao_anchor: String::from(dao_anchor_for_glyph("映")),
                pre_digest64,
                polarity: if is_cross {
                    InfoPolarity::CoarsenForget
                } else {
                    InfoPolarity::IntroduceExtend
                },
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations: vec![MutationAtom::RegisterBridge(bridge.clone())],
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!(
                        "立映 {} : {} -> {}",
                        bridge.name, bridge.src_domain, bridge.dst_domain
                    )],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    notes: vec![if is_cross {
                        String::from("显式跨域映桥（投影并纤 ▼）")
                    } else {
                        String::from("同域中介映")
                    }],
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
        GlyphAction::DeclareOperator {
            glyph,
            span,
            name,
            refines_parent,
            params,
            precond_nodes,
            target_field,
            body_summary,
        } => {
            // Simulate deterministic interning against a local clone of the read-only DAG
            // to compute the exact PrecondFiberId sequence without mutating `view`.
            let mut dag_sim = world.precond_dag.clone();
            let mut mutations = Vec::new();
            let mut added_ids = Vec::new();
            for node in precond_nodes {
                let fid = dag_sim.intern(node.clone());
                added_ids.push(fid);
                mutations.push(MutationAtom::InternPrecondNode {
                    node: node.clone(),
                    tag: name.clone(),
                });
            }
            let added_fiber = if added_ids.is_empty() {
                dag_sim.top_id()
            } else if added_ids.len() == 1 {
                added_ids[0]
            } else {
                let all_node = PrecondNode::All(added_ids.clone());
                let fid = dag_sim.intern(all_node.clone());
                mutations.push(MutationAtom::InternPrecondNode {
                    node: all_node,
                    tag: format!("{}_all", name),
                });
                fid
            };

            let (final_fiber, unfold_rank, reg_ref) = if let Some(parent_name) = refines_parent {
                if let Some(parent_op) = world.operators.get(parent_name) {
                    let ref_node = PrecondNode::Refines {
                        coarse: parent_op.precond_fiber,
                        added: added_fiber,
                    };
                    let fid = dag_sim.intern(ref_node.clone());
                    mutations.push(MutationAtom::InternPrecondNode {
                        node: ref_node,
                        tag: format!("{}_refines_{}", name, parent_name),
                    });
                    (
                        fid,
                        parent_op.unfold_rank.saturating_add(1),
                        Some((name.clone(), parent_name.clone(), fid)),
                    )
                } else {
                    (added_fiber, 1, None)
                }
            } else {
                (added_fiber, 1, None)
            };

            mutations.push(MutationAtom::RegisterOperatorDef(OperatorDef {
                name: name.clone(),
                refines_parent: refines_parent.clone(),
                params: params.clone(),
                precond_fiber: final_fiber,
                unfold_rank,
                target_field: target_field.clone(),
                body_summary: body_summary.clone(),
            }));

            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L1.OpenPrecondOperator(细化)"),
                dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.RefinesOp"),
                pre_digest64,
                polarity: if refines_parent.is_some() {
                    InfoPolarity::RefineSplit
                } else {
                    InfoPolarity::IntroduceExtend
                },
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations,
                delta_phi: DeltaPhiAccount {
                    registered_refinement: reg_ref,
                    notes: vec![format!(
                        "登记开放算子 {} (fiber=#{}, rank={})",
                        name, final_fiber.0, unfold_rank
                    )],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::ApplyBridge {
            glyph,
            span,
            dst_name,
            bridge_name,
            src_name,
        } => {
            let bridge = world.bridges.iter().find(|b| b.name == *bridge_name);
            let src_obj = world.objects.get(src_name);
            // A bridge carries only an object that was declared in the domain it starts from.
            let carried = matches!((bridge, src_obj), (Some(b), Some(s)) if s.domain == b.src_domain);
            let mut new_obj = match (bridge, src_obj) {
                (Some(b), Some(s)) if carried => {
                    let mut o = s.clone();
                    o.name = dst_name.clone();
                    if b.src_domain != b.dst_domain {
                        o.bridged_from = Some((b.name.clone(), s.domain.clone()));
                        o.domain = b.dst_domain.clone();
                    }
                    if let Some((mf, mv)) = &b.mediator_field {
                        o.fields.insert(mf.clone(), FieldVal::Rat(mv.clone()));
                    }
                    o
                }
                _ => ObjectVal::new(dst_name.clone(), String::from(crate::precond::UNDECLARED_DOMAIN)),
            };
            if carried && new_obj.bridged_from.is_none() {
                if let Some(b) = bridge {
                    if b.src_domain != b.dst_domain {
                        new_obj.bridged_from = Some((b.name.clone(), b.src_domain.clone()));
                    }
                }
            }
            let is_cross = new_obj.bridged_from.is_some();
            let dst_domain = new_obj.domain.clone();
            let scope_depth = world.focus_stack.current_scope_depth();
            let order_idx = world.focus_stack.next_order_idx;
            let focus_entry = FocusEntry {
                name: dst_name.clone(),
                domain: dst_domain,
                weight: 1,
                scope_depth,
                order_idx,
                origin: FocusOrigin::MediatedResult,
            };
            let focus_event = CombinatorFocusEvent {
                action: String::from("push"),
                origin: String::from(FocusOrigin::MediatedResult.as_str()),
                candidates: vec![dst_name.clone()],
                resolved: Some(dst_name.clone()),
                scope_depth,
                weight: 1,
            };
            let mut mutations = vec![MutationAtom::RegisterObject(new_obj)];
            if let Some(yu_ledger) = resolve_yu_ledger_for_entity(world, src_name) {
                mutations.push(MutationAtom::TagYuObject {
                    entity: dst_name.clone(),
                    yu_name: yu_ledger.yu_name.clone(),
                });
            }
            mutations.push(MutationAtom::PushFocus {
                entry: Some(focus_entry),
                new_frame: false,
            });
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.MorphismApply(映桥)"),
                dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.bridgeMorphismRestoresComp"),
                pre_digest64,
                polarity: if is_cross {
                    InfoPolarity::CoarsenForget
                } else {
                    InfoPolarity::RefineSplit
                },
                verdict: if carried {
                    EpistemicVerdict::Ding
                } else {
                    EpistemicVerdict::Wei
                },
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::EnvRoot)
                    .with_root(StateRootSlot::GoalRoot),
                mutations,
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!(
                        "{} := {}({})",
                        dst_name, bridge_name, src_name
                    )],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    error_code: (!carried).then(|| String::from("BRIDGE_SOURCE_UNDECLARED")),
                    notes: vec![if is_cross {
                        format!("经显式跨域映桥 {} 投影并纤 ▼", bridge_name)
                    } else {
                        format!("经中介映 {} 补足闭合条件 ▲", bridge_name)
                    }],
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: vec![focus_event],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::ApplyCompositeOp {
            glyph,
            span,
            op_name,
            arg_bindings,
        } => {
            let op_def = world.operators.get(op_name);
            let fiber_id = op_def
                .map(|o| o.precond_fiber)
                .unwrap_or_else(|| world.precond_dag.top_id());
            let unfold_rank = op_def.map(|o| o.unfold_rank).unwrap_or(1);

            let mut bound_objects = BTreeMap::new();
            for (slot, obj_name) in arg_bindings {
                if let Some(o) = world.objects.get(obj_name) {
                    bound_objects.insert(slot.clone(), o.clone());
                } else {
                    bound_objects.insert(
                        slot.clone(),
                        ObjectVal::new(obj_name.clone(), String::from(crate::precond::UNDECLARED_DOMAIN)),
                    );
                }
            }
            let ctx = PrecondEvalCtx {
                objects: bound_objects,
                domain_subtypes: BTreeMap::new(),
                bridges: world.bridges.clone(),
                surgical_isolated: Default::default(),
                glued_atlases: world
                    .atlases
                    .iter()
                    .map(|(k, v)| (k.clone(), v.verdict == EpistemicVerdict::Ding))
                    .collect(),
                yuan_stances: world.yuan_stances.clone(),
            };

            // An operator nobody declared has no precondition to pass: `未`, never `定`.
            let outcome = if op_def.is_some() {
                adjudicate_precond(&world.precond_dag, fiber_id, &ctx)
            } else {
                PrecondOutcome::unjudged(fiber_id, "OPERATOR_UNDECLARED")
            };
            let verdict = outcome.physical_verdict;
            let has_yuan_alert = outcome.yuan_s3_alert.is_some();
            let used_cross_bridge = outcome.bridge_coarsening_used.is_some();

            let polarity = match verdict {
                EpistemicVerdict::Bei | EpistemicVerdict::Yu => InfoPolarity::ShockConflict,
                EpistemicVerdict::Que | EpistemicVerdict::Wei => InfoPolarity::ModalDefer,
                EpistemicVerdict::Ding if used_cross_bridge => InfoPolarity::CoarsenForget,
                EpistemicVerdict::Ding if has_yuan_alert => InfoPolarity::ModalDefer,
                _ => InfoPolarity::RefineSplit,
            };

            // Build L0 micro-frames for lossless `ZoomSpan` drilldown (`ZoomClosure` verified!):
            // Micro 1: Precondition fiber adjudication (`ClaimRoot`)
            // Micro 2: If physical verdict is `定` and `yuan_s3_alert` fires, record `TaintRoot` S3 alert;
            //          else if physical verdict is `定`, record execution step on `LedgerRoot` (or `ClaimRoot`).
            let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
                id: format!("施{}@{}", op_name, span.0),
                verdict,
                detail: format!(
                    "{}({}) -> {}",
                    op_name,
                    arg_bindings
                        .iter()
                        .map(|(_, o)| o.as_str())
                        .collect::<Vec<_>>()
                        .join(","),
                    outcome.five_state_label()
                ),
                fiber_split_pair: None,
            });
            let micro1 = ProposedDelta {
                glyph: String::from("境"),
                utf8_span: *span,
                operator_kind: String::from("L0.PrecondFiberCheck(ΔΦ)"),
                dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.CompCompat"),
                pre_digest64,
                polarity,
                verdict,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                mutations: vec![claim_atom.clone()],
                delta_phi: DeltaPhiAccount {
                    precond_outcome: Some(outcome.clone()),
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    que_subkind: outcome.que_subkind,
                    wall_before,
                    wall_after: wall_before,
                    error_code: outcome.diagnostic_code.clone(),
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
            };

            let mut micro_list = vec![micro1];
            let mut agg_mutations = vec![claim_atom];
            let mut agg_footprint = WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot);
            let mut wall_after = wall_before;

            if has_yuan_alert {
                wall_after = wall_before.join(WallTaint::s3());
                let taint_atom = MutationAtom::UpdateTaint {
                    added: WallTaint::s3(),
                    discharge_eff: false,
                    meta_stratum: None,
                    quote_stratum: None,
                    yuan_stance: None,
                };
                agg_footprint = agg_footprint.with_root(StateRootSlot::TaintRoot);
                agg_mutations.push(taint_atom.clone());
                micro_list.push(ProposedDelta {
                    glyph: String::from("愿"),
                    utf8_span: *span,
                    operator_kind: String::from("L0.StanceAlert(愿[S3])"),
                    dao_anchor: String::from("Dao.Core.ParamIndep.notEntails"),
                    pre_digest64,
                    polarity: InfoPolarity::ModalDefer,
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::TaintRoot),
                    mutations: vec![taint_atom],
                    delta_phi: DeltaPhiAccount {
                        notes: vec![String::from("物理定 ∧ 独立触发愿[S3]告警（守独⊭）")],
                        ..DeltaPhiAccount::default()
                    },
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after,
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
                });
            }

            if verdict == EpistemicVerdict::Ding {
                let exec_atom = MutationAtom::AppendChronicle(ChronicleRecord {
                    epoch: format!("step_{}", view.frames().len()),
                    source: op_name.clone(),
                    text: format!(
                        "施{}({}): 物理执行通过{}",
                        op_name,
                        arg_bindings
                            .iter()
                            .map(|(_, o)| o.as_str())
                            .collect::<Vec<_>>()
                            .join(","),
                        if used_cross_bridge { " [映桥▼]" } else { "" }
                    ),
                    wall: wall_after,
                });
                agg_footprint = agg_footprint.with_root(StateRootSlot::LedgerRoot);
                agg_mutations.push(exec_atom.clone());
                micro_list.push(ProposedDelta {
                    glyph: String::from("施"),
                    utf8_span: *span,
                    operator_kind: String::from("L0.SurgicalCommit(施)"),
                    dao_anchor: String::from("Dao.Core.Structure.SurgicalIntervention"),
                    pre_digest64,
                    polarity: if used_cross_bridge {
                        InfoPolarity::CoarsenForget
                    } else {
                        InfoPolarity::Conservative
                    },
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::LedgerRoot),
                    mutations: vec![exec_atom],
                    delta_phi: DeltaPhiAccount::default(),
                    delta_info: DeltaInfoAccount {
                        wall_before: wall_after,
                        wall_after,
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        causal_action: Some(format!("施{}", op_name)),
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                });
            }

            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: format!("L1.CompositeOp({})", op_name),
                dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.PartialOp"),
                pre_digest64,
                polarity,
                verdict,
                footprint: agg_footprint,
                mutations: agg_mutations,
                delta_phi: DeltaPhiAccount {
                    precond_outcome: Some(outcome.clone()),
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    que_subkind: outcome.que_subkind,
                    wall_before,
                    wall_after,
                    error_code: outcome.diagnostic_code.clone(),
                    notes: if used_cross_bridge {
                        vec![String::from("经显式跨域映桥投影并纤 ▼")]
                    } else {
                        Vec::new()
                    },
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: Some(format!("施{} -> {}", op_name, outcome.five_state_label())),
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank,
                zoom_micro_proposals: micro_list,
            }
        }
        GlyphAction::TanYunGrowLeaf {
            glyph,
            span,
            coarse_op,
            refined_op,
            added_node,
        } => {
            let mut dag_sim = world.precond_dag.clone();
            let coarse_def = world.operators.get(coarse_op);
            let coarse_fid = coarse_def
                .map(|o| o.precond_fiber)
                .unwrap_or_else(|| dag_sim.top_id());
            let added_fid = dag_sim.intern(added_node.clone());
            let refined_node = PrecondNode::Refines {
                coarse: coarse_fid,
                added: added_fid,
            };
            let refined_fid = dag_sim.intern(refined_node.clone());
            let new_rank = coarse_def.map(|o| o.unfold_rank + 1).unwrap_or(1);
            let new_def = OperatorDef {
                name: refined_op.clone(),
                refines_parent: Some(coarse_op.clone()),
                params: coarse_def.map(|o| o.params.clone()).unwrap_or_default(),
                precond_fiber: refined_fid,
                unfold_rank: new_rank,
                target_field: coarse_def.and_then(|o| o.target_field.clone()),
                body_summary: format!("探蕴细化({})", coarse_op),
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L1.TanYunGrowLeaf(探蕴长叶)"),
                dao_anchor: String::from("Dao.Core.Kernel.Observation.wideningRefinesSeparates"),
                pre_digest64,
                polarity: InfoPolarity::RefineSplit,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::EnvRoot)
                    .with_root(StateRootSlot::TaintRoot),
                mutations: vec![
                    MutationAtom::InternPrecondNode {
                        node: added_node.clone(),
                        tag: format!("tan_yun_added_{}", refined_op),
                    },
                    MutationAtom::InternPrecondNode {
                        node: refined_node,
                        tag: format!("tan_yun_refines_{}", refined_op),
                    },
                    MutationAtom::RegisterOperatorDef(new_def),
                    MutationAtom::UpdateTaint {
                        added: WallTaint::s2(),
                        discharge_eff: false,
                        meta_stratum: None,
                        quote_stratum: None,
                        yuan_stance: None,
                    },
                ],
                delta_phi: DeltaPhiAccount {
                    registered_refinement: Some((
                        refined_op.clone(),
                        coarse_op.clone(),
                        refined_fid,
                    )),
                    tan_yun_grown_leaf: Some(refined_fid),
                    notes: vec![format!("探蕴动态长叶: {} ~> {} (L0 零改动)", coarse_op, refined_op)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before.join(WallTaint::s2()),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: new_rank,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::ObserveWindow {
            glyph,
            span,
            window,
            is_refinement,
            fiber_split_pair,
        } => {
            let blocks_before = world
                .windows
                .get(&window.name)
                .map(|w| w.blocks.len())
                .unwrap_or(1);
            let blocks_after = window.blocks.len().max(1);
            let has_split = fiber_split_pair.is_some();
            let polarity = if has_split {
                InfoPolarity::ShockConflict
            } else if *is_refinement || blocks_after > blocks_before {
                InfoPolarity::RefineSplit
            } else if blocks_after < blocks_before {
                InfoPolarity::CoarsenForget
            } else {
                InfoPolarity::Conservative
            };
            let verdict = if has_split {
                EpistemicVerdict::Que
            } else if window.is_closed {
                EpistemicVerdict::Bi
            } else {
                EpistemicVerdict::Ding
            };
            let mut mutations = vec![MutationAtom::RegisterWindow(window.clone())];
            let mut footprint = WriteFootprint::empty().with_root(StateRootSlot::WindowRoot);
            if has_split {
                footprint = footprint.with_root(StateRootSlot::ClaimRoot);
                mutations.push(MutationAtom::RecordClaim(ClaimRecord {
                    id: format!("裂蕴:{}", window.name),
                    verdict: EpistemicVerdict::Que,
                    detail: format!("窗 {} 暴露裂蕴", window.name),
                    fiber_split_pair: fiber_split_pair.clone(),
                }));
            }
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.Observation(境)"),
                dao_anchor: String::from(dao_anchor_for_glyph("境")),
                pre_digest64,
                polarity,
                verdict,
                footprint,
                mutations,
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    window_event: Some(window.name.clone()),
                    fiber_blocks_before: blocks_before,
                    fiber_blocks_after: blocks_after,
                    que_subkind: if has_split {
                        Some(QueSubkind::FiberSplit)
                    } else {
                        None
                    },
                    wall_before,
                    wall_after: wall_before,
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
        GlyphAction::CoprodBranch {
            glyph,
            span,
            split_id,
            arms,
            merged_hegui,
        } => {
            let res = solve_coproduct_split(split_id.clone(), arms.clone(), *merged_hegui);
            let polarity = if res.verdict == EpistemicVerdict::Bei {
                InfoPolarity::ShockConflict
            } else if res.merged_hegui && res.verdict == EpistemicVerdict::Ding {
                InfoPolarity::Conservative
            } else {
                InfoPolarity::BranchFork
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.Coproduct(分)"),
                dao_anchor: String::from(dao_anchor_for_glyph("分")),
                pre_digest64,
                polarity,
                verdict: res.verdict,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                mutations: vec![MutationAtom::RecordCoprod(res.clone())],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    coprod_event: Some(res),
                    wall_before,
                    wall_after: wall_before,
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
        GlyphAction::CoverGlue { glyph, span, site } => {
            let res = solve_cover_site(site);
            let polarity = match res.verdict {
                EpistemicVerdict::Ding => InfoPolarity::RefineSplit,
                EpistemicVerdict::Que | EpistemicVerdict::Wei => InfoPolarity::ModalDefer,
                _ => InfoPolarity::ShockConflict,
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.CoverSite(覆)"),
                dao_anchor: String::from(dao_anchor_for_glyph("覆")),
                pre_digest64,
                polarity,
                verdict: res.verdict,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::AtlasRoot),
                mutations: vec![MutationAtom::RecordAtlas {
                    atlas_id: site.atlas_id.clone(),
                    result: res.clone(),
                }],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    cover_event: Some(res),
                    wall_before,
                    wall_after: wall_before,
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
        GlyphAction::StochRecord {
            glyph,
            span,
            dist_id,
            dist,
            independence,
            polarity,
        } => {
            let is_intermediate = dist
                .weights
                .iter()
                .any(|w| w.is_pos() && w < &BigRat::one());
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0+.RationalStochastic(混/并)"),
                dao_anchor: String::from(dao_anchor_for_glyph(if glyph.contains('并') {
                    "并"
                } else {
                    "混"
                })),
                pre_digest64,
                polarity: *polarity,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::StochRoot),
                mutations: vec![MutationAtom::RecordStoch {
                    dist_id: dist_id.clone(),
                    dist: dist.clone(),
                    independence: independence.clone(),
                }],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    que_subkind: if is_intermediate {
                        Some(QueSubkind::StochIntermediate)
                    } else {
                        None
                    },
                    stoch_event: independence.clone(),
                    wall_before,
                    wall_after: wall_before,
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
        GlyphAction::ScaleUpdate { glyph, span, entry } => {
            let pre_s = world
                .scales
                .get(&entry.entity)
                .map(|s| s.storage.to_display())
                .unwrap_or_else(|| String::from("0"));
            let verdict = if entry.within_bound {
                EpistemicVerdict::Ding
            } else {
                EpistemicVerdict::Yu
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.OrderedScale(量)"),
                dao_anchor: String::from(dao_anchor_for_glyph("量")),
                pre_digest64,
                polarity: if entry.within_bound {
                    InfoPolarity::Conservative
                } else {
                    InfoPolarity::ShockConflict
                },
                verdict,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ScaleRoot),
                mutations: vec![MutationAtom::UpdateScale(entry.clone())],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    scale_delta: Some((
                        entry.entity.clone(),
                        pre_s,
                        entry.storage.to_display(),
                        entry.within_bound,
                    )),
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
        GlyphAction::RegisterZi { glyph, span, unit } => ProposedDelta {
            glyph: glyph.clone(),
            utf8_span: *span,
            operator_kind: String::from("L1.ScaleUnit(子)"),
            dao_anchor: String::from(dao_anchor_for_glyph("子")),
            pre_digest64,
            polarity: InfoPolarity::IntroduceExtend,
            verdict: EpistemicVerdict::Ding,
            footprint: WriteFootprint::empty()
                .with_root(StateRootSlot::CausalRoot)
                .with_zi(unit.id),
            mutations: vec![MutationAtom::RegisterZi(unit.clone())],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                causal_action: Some(format!("立子 {}", unit.name)),
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        },
        GlyphAction::MutateZiChannel {
            glyph,
            span,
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
            is_surgical,
        } => {
            let verdict = if *alive == Some(false) {
                EpistemicVerdict::Tui
            } else {
                EpistemicVerdict::Ding
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: if *is_surgical {
                    String::from("L0.SurgicalIntervention(施)")
                } else {
                    String::from("L0.Dynamics(动)")
                },
                dao_anchor: String::from(dao_anchor_for_glyph(if *is_surgical {
                    "施"
                } else {
                    "动"
                })),
                pre_digest64,
                polarity: if *is_surgical {
                    InfoPolarity::ShockConflict
                } else {
                    InfoPolarity::ModalDefer
                },
                verdict,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::CausalRoot)
                    .with_channel(*zi_id, channel.clone()),
                mutations: vec![MutationAtom::MutateZi {
                    zi_id: *zi_id,
                    channel: channel.clone(),
                    new_reserve: new_reserve.clone(),
                    new_supply: new_supply.clone(),
                    new_drain: new_drain.clone(),
                    new_macro_fiber: *new_macro_fiber,
                    closed_in_parent_window: *closed_in_parent_window,
                    closure_biyun: *closure_biyun,
                    holonomy_twist_free: *holonomy_twist_free,
                    inter_yun_fate_mismatch: *inter_yun_fate_mismatch,
                    alive: *alive,
                }],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: Some(format!(
                        "{}(子#{}:{})",
                        if *is_surgical { "施" } else { "动" },
                        zi_id.0,
                        channel
                    )),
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
        GlyphAction::StratifiedQuote {
            glyph,
            span,
            meta_stratum,
            quoted_stratum,
            quoted_text,
        } => {
            let strict_lt_ok = quoted_stratum < meta_stratum;
            let verdict = if strict_lt_ok {
                EpistemicVerdict::Ding
            } else {
                EpistemicVerdict::Bei
            };
            let error_code = if strict_lt_ok {
                None
            } else {
                Some(String::from("E-WALL4-STRATA"))
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("L0.QuoteSeam(述)"),
                dao_anchor: String::from(dao_anchor_for_glyph("述")),
                pre_digest64,
                polarity: if strict_lt_ok {
                    InfoPolarity::ModalDefer
                } else {
                    InfoPolarity::ShockConflict
                },
                verdict,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::TaintRoot)
                    .with_root(StateRootSlot::ClaimRoot),
                mutations: vec![
                    MutationAtom::UpdateTaint {
                        added: WallTaint::pure_s1(),
                        discharge_eff: false,
                        meta_stratum: Some(*meta_stratum),
                        quote_stratum: Some(*quoted_stratum),
                        yuan_stance: None,
                    },
                    MutationAtom::RecordClaim(ClaimRecord {
                        id: format!("述(理{}->理{})", meta_stratum, quoted_stratum),
                        verdict,
                        detail: quoted_text.clone(),
                        fiber_split_pair: None,
                    }),
                ],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    wall4_quote_check: Some((*quoted_stratum, *meta_stratum, strict_lt_ok)),
                    error_code,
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
        GlyphAction::WallEvent {
            glyph,
            span,
            added_taint,
            discharge_eff,
            error_code,
            verdict,
            yuan_stance,
            chronicle,
        } => {
            let mut wall_after = wall_before.join(*added_taint);
            if *discharge_eff {
                wall_after = wall_after.discharge_eff();
            }
            let mut footprint = WriteFootprint::empty().with_root(StateRootSlot::TaintRoot);
            let mut mutations = vec![MutationAtom::UpdateTaint {
                added: *added_taint,
                discharge_eff: *discharge_eff,
                meta_stratum: None,
                quote_stratum: None,
                yuan_stance: yuan_stance.clone(),
            }];
            if let Some(rec) = chronicle {
                footprint = footprint.with_root(StateRootSlot::LedgerRoot);
                mutations.push(MutationAtom::AppendChronicle(rec.clone()));
            }
            let polarity = if error_code.is_some() || *verdict == EpistemicVerdict::Bei {
                InfoPolarity::ShockConflict
            } else if *discharge_eff {
                InfoPolarity::RefineSplit
            } else {
                InfoPolarity::ModalDefer
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: format!("WallEvent({})", glyph),
                dao_anchor: String::from(dao_anchor_for_glyph(glyph)),
                pre_digest64,
                polarity,
                verdict: *verdict,
                footprint,
                mutations,
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after,
                    error_code: error_code.clone(),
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
        GlyphAction::LinSandbox { glyph, span, enter } => {
            let mut footprint = WriteFootprint::empty().with_root(StateRootSlot::GoalRoot);
            let (atom, lin_after) = if *enter {
                (MutationAtom::PushLinSandbox, lin_before + 1)
            } else {
                // Pop restores all roots modified inside the sandbox — declare all 10 roots explicitly!
                for s in StateRootSlot::ALL {
                    footprint = footprint.with_root(s);
                }
                for &zid in world.zi_index.units.keys() {
                    footprint = footprint.with_zi(zid);
                }
                (MutationAtom::PopLinSandbox, lin_before.saturating_sub(1))
            };
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: if *enter {
                    String::from("Sandbox.LinEnter(临)")
                } else {
                    String::from("Sandbox.LinRollback(退临)")
                },
                dao_anchor: String::from(dao_anchor_for_glyph("临")),
                pre_digest64,
                polarity: if *enter {
                    InfoPolarity::BranchFork
                } else {
                    InfoPolarity::Conservative
                },
                verdict: EpistemicVerdict::Ding,
                footprint,
                mutations: vec![atom],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: Some(if *enter {
                        String::from("临入沙箱快照")
                    } else {
                        String::from("退临无痕回滚")
                    }),
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_after,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::RetireWitness {
            glyph,
            span,
            record,
        } => ProposedDelta {
            glyph: glyph.clone(),
            utf8_span: *span,
            operator_kind: String::from("Chronicle.Retire(退)"),
            dao_anchor: String::from(dao_anchor_for_glyph("退")),
            pre_digest64,
            polarity: InfoPolarity::CoarsenForget,
            verdict: EpistemicVerdict::Tui,
            footprint: WriteFootprint::empty().with_root(StateRootSlot::LedgerRoot),
            mutations: vec![MutationAtom::RetireWitness(record.clone())],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                retired_witnesses: vec![record.witness_id.clone()],
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        },
        GlyphAction::ClaimOrGoal {
            glyph,
            span,
            claim_id,
            verdict,
            polarity,
            detail,
            push_goal,
            discharge_goal,
            error_code,
            pronoun_candidates,
        } => {
            let mut footprint = WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot);
            let mut mutations = vec![MutationAtom::RecordClaim(ClaimRecord {
                id: claim_id.clone(),
                verdict: *verdict,
                detail: detail.clone(),
                fiber_split_pair: None,
            })];
            let mut goal_after = goal_before;
            if let Some(g) = push_goal {
                footprint = footprint.with_root(StateRootSlot::GoalRoot);
                mutations.push(MutationAtom::PushGoal {
                    goal_id: g.clone(),
                    desc: detail.clone(),
                });
                goal_after += 1;
            }
            if let Some(g) = discharge_goal {
                footprint = footprint.with_root(StateRootSlot::GoalRoot);
                mutations.push(MutationAtom::DischargeGoal { goal_id: g.clone() });
                goal_after = goal_after.saturating_sub(1);
            }
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: format!("ClaimOrGoal({})", glyph),
                dao_anchor: String::from(dao_anchor_for_glyph(glyph)),
                pre_digest64,
                polarity: *polarity,
                verdict: *verdict,
                footprint,
                mutations,
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    error_code: error_code.clone(),
                    pronoun_candidates: pronoun_candidates.clone(),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_after,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::TuringTick { glyph, span, step } => ProposedDelta {
            glyph: glyph.clone(),
            utf8_span: *span,
            operator_kind: String::from("TrackB.StepMachine(运/循)"),
            dao_anchor: String::from(dao_anchor_for_glyph("运")),
            pre_digest64,
            polarity: InfoPolarity::ModalDefer,
            verdict: EpistemicVerdict::Ding,
            footprint: WriteFootprint::empty().with_root(StateRootSlot::LedgerRoot),
            mutations: vec![MutationAtom::RecordTuringStep(step.clone())],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                turing_tick: Some(step.tick),
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        },
        GlyphAction::CausalPosetCheck {
            glyph,
            span,
            key,
            verdict,
            polarity,
            summary,
            error_code,
            witness,
        } => ProposedDelta {
            glyph: glyph.clone(),
            utf8_span: *span,
            operator_kind: format!("Wave1.CausalPoset({})", glyph),
            dao_anchor: String::from(dao_anchor_for_glyph(glyph)),
            pre_digest64,
            polarity: *polarity,
            verdict: *verdict,
            footprint: WriteFootprint::empty()
                .with_root(StateRootSlot::CausalRoot)
                .with_root(StateRootSlot::ClaimRoot),
            mutations: vec![
                MutationAtom::RecordCausalPoset {
                    key: key.clone(),
                    summary: summary.clone(),
                },
                MutationAtom::RecordClaim(ClaimRecord {
                    id: key.clone(),
                    verdict: *verdict,
                    detail: summary.clone(),
                    fiber_split_pair: None,
                }),
            ],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                causal_poset_witness: Some(witness.clone()),
                error_code: error_code.clone(),
                notes: vec![summary.clone()],
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                causal_action: Some(summary.clone()),
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        },
        GlyphAction::CyclicFeedbackCheck {
            glyph,
            span,
            key,
            stable,
            verdict,
            summary,
            error_code,
            witness,
        } => ProposedDelta {
            glyph: glyph.clone(),
            utf8_span: *span,
            operator_kind: String::from("Wave1.CyclicFeedback(互饲)"),
            dao_anchor: String::from(dao_anchor_for_glyph("互饲")),
            pre_digest64,
            polarity: if *stable {
                InfoPolarity::IntroduceExtend
            } else {
                InfoPolarity::ShockConflict
            },
            verdict: *verdict,
            footprint: WriteFootprint::empty()
                .with_root(StateRootSlot::CausalRoot)
                .with_root(StateRootSlot::ClaimRoot),
            mutations: vec![
                MutationAtom::RecordCausalPoset {
                    key: key.clone(),
                    summary: summary.clone(),
                },
                MutationAtom::RecordClaim(ClaimRecord {
                    id: key.clone(),
                    verdict: *verdict,
                    detail: summary.clone(),
                    fiber_split_pair: None,
                }),
            ],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                causal_poset_witness: Some(witness.clone()),
                error_code: error_code.clone(),
                notes: vec![summary.clone()],
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                causal_action: Some(summary.clone()),
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        },
        GlyphAction::QuantumF6Eval {
            glyph,
            span,
            key,
            verdict,
            polarity,
            que_subkind,
            includes_measurement_backaction,
            touch_window_root,
            touch_causal_root,
            error_code,
            summary,
            witness,
        } => {
            let mut footprint = WriteFootprint::empty()
                .with_root(StateRootSlot::StochRoot)
                .with_root(StateRootSlot::ClaimRoot);
            if *touch_window_root {
                footprint = footprint.with_root(StateRootSlot::WindowRoot);
            }
            if *touch_causal_root {
                footprint = footprint.with_root(StateRootSlot::CausalRoot);
            }
            footprint.includes_measurement_backaction = *includes_measurement_backaction;

            let mut mutations = vec![
                MutationAtom::RecordQuantumF6 {
                    key: key.clone(),
                    summary: summary.clone(),
                },
                MutationAtom::RecordClaim(ClaimRecord {
                    id: key.clone(),
                    verdict: *verdict,
                    detail: summary.clone(),
                    fiber_split_pair: None,
                }),
            ];
            if *touch_causal_root {
                mutations.push(MutationAtom::RecordCausalPoset {
                    key: format!("f6:{}", key),
                    summary: summary.clone(),
                });
            }

            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: format!("Wave2.QuantumF6({})", glyph),
                dao_anchor: String::from(dao_anchor_for_glyph(glyph)),
                pre_digest64,
                polarity: *polarity,
                verdict: *verdict,
                footprint,
                mutations,
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    que_subkind: *que_subkind,
                    quantum_f6_witness: Some(witness.clone()),
                    error_code: error_code.clone(),
                    notes: vec![summary.clone()],
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: if *includes_measurement_backaction {
                        Some(String::from("扰测强制回写足印"))
                    } else {
                        None
                    },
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
        GlyphAction::OpenDimension {
            glyph,
            span,
            name,
            from_domain,
            to_domain,
            branch_selector,
            new_coord,
            is_yan_s2,
            section_verified,
            gap_witness_pair,
            gluing_status,
            cover_site,
            stated_only,
        } => {
            let from_stage_id = world.active_stage_id;
            let to_stage_id = StageId((world.stage_lineage.len() as u32) + 1);

            // 1. `ΔΦ`: Pull back open PrecondNode fibers from `from_domain` onto expanded `to_domain` via `π*`.
            let mut pulled_back_fibers = Vec::new();
            let mut delta_phi = DeltaPhiAccount::default();
            for (op_name, op_def) in &world.operators {
                let touches_from = op_def.params.iter().any(|(_, d)| d == from_domain);
                if touches_from || op_def.params.is_empty() {
                    pulled_back_fibers.push(format!("π*({})", op_name));
                }
            }
            delta_phi.notes.push(format!(
                "截面保守嵌入({}): {} -> {} (π* 回拉 {} 条条件纤维)",
                if *section_verified { "定" } else { "悖" },
                from_domain,
                to_domain,
                pulled_back_fibers.len()
            ));

            // 2. `Δ信`: P3 CoverSite check + gapNew window refinement + WallTaint gate (`S1` vs `S2`-parked).
            let site_input = match cover_site {
                Some(s) => s.clone(),
                None => {
                    if *gluing_status == StageGluingStatus::Preserved {
                        CoverSiteInput {
                            atlas_id: format!("开维覆图::{}", name),
                            patches: vec![
                                CoverPatch {
                                    name: String::from("旧阶截面片"),
                                    local_valid: vec![0, 1],
                                    wall: WallTaint::pure_s1(),
                                },
                                CoverPatch {
                                    name: String::from("新维扩展片"),
                                    local_valid: vec![0, 1],
                                    wall: if *is_yan_s2 {
                                        WallTaint::s2()
                                    } else {
                                        WallTaint::pure_s1()
                                    },
                                },
                            ],
                            values: vec![String::from("态零"), String::from("态一")],
                            overlaps: vec![CoverOverlap {
                                src: 0,
                                dst: 1,
                                constraint: OverlapConstraint::Equal,
                                label: String::from("截面交叠恒同"),
                            }],
                        }
                    } else {
                        CoverSiteInput {
                            atlas_id: format!("开维覆图::{}", name),
                            patches: vec![
                                CoverPatch {
                                    name: String::from("源片甲"),
                                    local_valid: vec![0, 1],
                                    wall: WallTaint::s2(),
                                },
                                CoverPatch {
                                    name: String::from("源片乙"),
                                    local_valid: vec![0, 1],
                                    wall: WallTaint::s2(),
                                },
                                CoverPatch {
                                    name: String::from("源片丙"),
                                    local_valid: vec![0, 1],
                                    wall: WallTaint::s2(),
                                },
                            ],
                            values: vec![String::from("态零"), String::from("态一")],
                            overlaps: vec![
                                CoverOverlap {
                                    src: 0,
                                    dst: 1,
                                    constraint: OverlapConstraint::Equal,
                                    label: String::from("甲乙同"),
                                },
                                CoverOverlap {
                                    src: 1,
                                    dst: 2,
                                    constraint: OverlapConstraint::Equal,
                                    label: String::from("乙丙同"),
                                },
                                CoverOverlap {
                                    src: 2,
                                    dst: 0,
                                    constraint: OverlapConstraint::NotEqual,
                                    label: String::from("丙甲捩"),
                                },
                            ],
                        }
                    }
                }
            };
            let cover_res = solve_cover_site(&site_input);
            let resolved_gluing = match cover_res.status {
                CoverGlueStatus::HuanGuan => StageGluingStatus::Preserved,
                CoverGlueStatus::HuanZu | CoverGlueStatus::HuanLi => StageGluingStatus::Obstructed,
            };
            let promoted_s1 = !*is_yan_s2
                && !*stated_only
                && *section_verified
                && gap_witness_pair.is_some()
                && resolved_gluing == StageGluingStatus::Preserved;

            let added_wall = if *is_yan_s2 || resolved_gluing == StageGluingStatus::Obstructed {
                WallTaint::s2()
            } else {
                WallTaint::pure_s1()
            };
            let wall_after = wall_before.join(added_wall);

            let (verdict, polarity, error_code) = if !*section_verified {
                (
                    EpistemicVerdict::Bei,
                    InfoPolarity::ShockConflict,
                    Some(String::from("E-STAGE-OPEN-INVALID")),
                )
            } else if gap_witness_pair.is_none() {
                (
                    EpistemicVerdict::Bei,
                    InfoPolarity::ShockConflict,
                    Some(String::from("E-STAGE-NO-BLINDSPOT")),
                )
            } else if resolved_gluing == StageGluingStatus::Obstructed && !*is_yan_s2 {
                (
                    EpistemicVerdict::Bei,
                    InfoPolarity::ShockConflict,
                    Some(String::from("E-STAGE-GLUING-OBSTRUCTION")),
                )
            } else if resolved_gluing == StageGluingStatus::Obstructed {
                (EpistemicVerdict::Bei, InfoPolarity::ShockConflict, None)
            } else if *stated_only {
                (EpistemicVerdict::Wei, InfoPolarity::ModalDefer, None)
            } else {
                (EpistemicVerdict::Ding, InfoPolarity::RefineSplit, None)
            };

            let mut expanded_fields = world
                .domains
                .get(from_domain)
                .map(|d| d.fields.clone())
                .unwrap_or_default();
            if !expanded_fields.contains(new_coord) {
                expanded_fields.push(new_coord.clone());
            }
            let expanded_schema = DomainSchema {
                name: to_domain.clone(),
                fields: expanded_fields,
                universe_level: Some(1),
                is_polymorphic: false,
            };

            let blocks_before = world.windows.values().map(|w| w.blocks.len()).max().unwrap_or(1);
            let blocks_after = if gap_witness_pair.is_some() {
                blocks_before + 1
            } else {
                blocks_before
            };
            let (ga, gb) = gap_witness_pair
                .clone()
                .unwrap_or_else(|| (String::from("未辨甲"), String::from("未辨乙")));
            let window_rec = WindowRecord {
                name: format!("开维窗::{}", name),
                inner_domain: from_domain.clone(),
                outer_domain: to_domain.clone(),
                blocks: vec![vec![ga], vec![gb]],
                is_closed: promoted_s1,
            };

            let mut delta_info = DeltaInfoAccount {
                window_event: Some(format!(
                    "开维破盲({}于{}增{})",
                    branch_selector, to_domain, new_coord
                )),
                fiber_blocks_before: blocks_before,
                fiber_blocks_after: blocks_after,
                cover_event: Some(cover_res.clone()),
                wall_before,
                wall_after,
                error_code,
                ..DeltaInfoAccount::default()
            };
            delta_info.notes.push(format!(
                "P3 覆验={}, 入理升格S1={}",
                resolved_gluing.glyph(),
                promoted_s1
            ));

            // 3. `Δ子`: Ambient cross-scale sidechannel pre-scan over existing ZiUnits.
            let mut ripple_alerts = Vec::new();
            for zi in world.zi_index.units.values() {
                if !zi.closed_in_parent_window {
                    ripple_alerts.push(format!("INTRA_YUN_LEAKAGE:{}", zi.name));
                }
                if zi.inter_yun_fate_mismatch {
                    ripple_alerts.push(format!("INTER_YUN_AGGREGATION_LEAKAGE:{}", zi.name));
                }
                for (peer_id, edge_kind) in &zi.coupled_peers {
                    if let CouplingEdgeKind::SharedAmbientPool {
                        pool_name,
                        pool_supply,
                    } = edge_kind
                    {
                        if let Some(peer) = world.zi_index.get(*peer_id) {
                            let total_drain = zi
                                .drain
                                .add(&peer.drain)
                                .unwrap_or_else(|_| BigRat::zero());
                            if &total_drain > pool_supply {
                                ripple_alerts.push(format!(
                                    "TEAR_AMBIENT_SIDECHANNEL:{}∩{}@{}",
                                    zi.name, peer.name, pool_name
                                ));
                            }
                        }
                    }
                }
            }

            // 4. `Δ变`: Append-only stage lineage transition (`Stage_t ↪ Stage_{t+1}`).
            let lineage = StageLineageRecord {
                stage_id: to_stage_id,
                parent_stage_id: from_stage_id,
                name: name.clone(),
                from_domain: from_domain.clone(),
                to_domain: to_domain.clone(),
                branch_selector: branch_selector.clone(),
                new_coord: new_coord.clone(),
                section_verified: *section_verified,
                gap_witness_pair: gap_witness_pair.clone(),
                gluing_status: resolved_gluing,
                promoted_s1,
                pulled_back_fibers: pulled_back_fibers.clone(),
                ripple_alerts: ripple_alerts.clone(),
            };
            let stage_morph = StageMorphDelta {
                from_stage_id,
                to_stage_id,
                from_domain: from_domain.clone(),
                to_domain: to_domain.clone(),
                branch_selector: branch_selector.clone(),
                new_coord: new_coord.clone(),
                gluing_status: resolved_gluing,
                promoted_s1,
                pulled_back_fibers,
                ripple_alerts,
            };

            let footprint = WriteFootprint::empty()
                .with_root(StateRootSlot::EnvRoot)
                .with_root(StateRootSlot::WindowRoot)
                .with_root(StateRootSlot::AtlasRoot)
                .with_root(StateRootSlot::TaintRoot)
                .with_root(StateRootSlot::LedgerRoot);

            let mutations = vec![
                MutationAtom::RegisterDomain(expanded_schema),
                MutationAtom::RegisterWindow(window_rec),
                MutationAtom::RecordAtlas {
                    atlas_id: site_input.atlas_id,
                    result: cover_res,
                },
                MutationAtom::UpdateTaint {
                    added: added_wall,
                    discharge_eff: false,
                    meta_stratum: None,
                    quote_stratum: None,
                    yuan_stance: None,
                },
                MutationAtom::OpenStage(lineage),
            ];

            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("Meta.OpenDimension(开维)"),
                dao_anchor: String::from(dao_anchor_for_glyph("开维")),
                pre_digest64,
                polarity,
                verdict,
                footprint,
                mutations,
                delta_phi,
                delta_info,
                delta_change: DeltaChangeAccount {
                    causal_action: Some(format!(
                        "Stage({}) ↪ Stage({}): {} -> {} (+{})",
                        from_stage_id.0, to_stage_id.0, from_domain, to_domain, new_coord
                    )),
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    stage_morph: Some(stage_morph),
                    notes: vec![format!("开维谱系跃迁 #{}", to_stage_id.0)],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 1,
                zoom_micro_proposals: Vec::new(),
            }
        }
        GlyphAction::F7CalculusEval {
            glyph,
            span,
            claim_id,
            verdict,
            polarity,
            scale_entry,
            error_code,
            detail,
            notes,
        } => {
            let mut footprint = WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot);
            let mut mutations = vec![MutationAtom::RecordClaim(ClaimRecord {
                id: claim_id.clone(),
                verdict: *verdict,
                detail: detail.clone(),
                fiber_split_pair: None,
            })];
            let mut scale_delta = None;
            if let Some(entry) = scale_entry {
                let pre_s = world
                    .scales
                    .get(&entry.entity)
                    .map(|s| s.storage.to_display())
                    .unwrap_or_else(|| String::from("0"));
                footprint = footprint.with_root(StateRootSlot::ScaleRoot);
                mutations.push(MutationAtom::UpdateScale(entry.clone()));
                scale_delta = Some((
                    entry.entity.clone(),
                    pre_s,
                    entry.storage.to_display(),
                    entry.within_bound,
                ));
            }
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: format!("F7.CalculusEval({})", glyph),
                dao_anchor: String::from(dao_anchor_for_glyph(glyph)),
                pre_digest64,
                polarity: *polarity,
                verdict: *verdict,
                footprint,
                mutations,
                delta_phi: DeltaPhiAccount {
                    notes: notes.clone(),
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    error_code: error_code.clone(),
                    notes: notes.clone(),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    scale_delta,
                    causal_action: Some(detail.clone()),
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
        GlyphAction::CombLower { glyph, span, expr } => propose_comb_expr(glyph, *span, expr, view),
        GlyphAction::YuAnalogy { glyph, span, op } => propose_yu_action(glyph, *span, op, view),
        GlyphAction::FocusScope {
            glyph,
            span,
            push_frame,
            pop_frame,
            entries,
            verdict,
            events,
        } => {
            let mut mutations = Vec::new();
            if *push_frame {
                mutations.push(MutationAtom::PushFocus {
                    entry: None,
                    new_frame: true,
                });
            }
            for e in entries {
                mutations.push(MutationAtom::PushFocus {
                    entry: Some(e.clone()),
                    new_frame: false,
                });
            }
            if *pop_frame {
                mutations.push(MutationAtom::PopFocus { pop_frame: true });
            }
            ProposedDelta {
                glyph: glyph.clone(),
                utf8_span: *span,
                operator_kind: String::from("Comb.FocusScope(临域)"),
                dao_anchor: String::from(dao_anchor_for_glyph("其")),
                pre_digest64,
                polarity: InfoPolarity::Conservative,
                verdict: *verdict,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::GoalRoot),
                mutations,
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: events.clone(),
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            }
        }
    }
}
