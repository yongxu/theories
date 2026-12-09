//! Slot-Driven CP1 Fiber Dispatch (`WENLI5`) matching `spec/slot_fiber_atlas.json` 1-to-1.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies, zero floats.
//! Separates surface polymorphism across all 28 core Chinese glyphs (13 structural function
//! words + 10 content/noun-verb operators + 5 CP1/FW2 boundary words) into 19 orthogonal
//! `SyntacticSlot`s, enforces `FiberContextDisjoint`, `FW2` (`S3`/`U` forbid Lean anchors),
//! `Wall 3` (`U` isolation), and `Rule 2` (`?op_如` on bare/unframed `如`).

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_core::json::Value as V;
use daoli_kernel::Stratum;

use crate::fiber_ir::{
    DebtSlot, DebtTelescope, FiberError, FiberMode, FiberUnit, SealGate, StaticFiberKind,
};

pub const SLOT_ATLAS_SCHEMA_VERSION: &str = "wenli-slot-fiber-atlas-v1";
pub const SLOT_DISPATCH_SCHEMA: &str = "wenli-slot-dispatch-v1";

/// 19 orthogonal syntactic slots matching `spec/slot_fiber_atlas.json` (`syntactic_slot_enum`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum SyntacticSlot {
    CondHead,
    RelPred,
    ExemplarHead,
    AdverbMod,
    TypeAnn,
    TransformTarget,
    BearerSlot,
    ProjField,
    AnaphorObj,
    SubjPredNom,
    ClauseJoin,
    ReflexiveSource,
    DeclHead,
    TacticHead,
    RegisterTag,
    ActionVerb,
    CarrierNoun,
    DomainOp,
    NormativeHead,
}

pub const ALL_SYNTACTIC_SLOTS: [SyntacticSlot; 19] = [
    SyntacticSlot::CondHead,
    SyntacticSlot::RelPred,
    SyntacticSlot::ExemplarHead,
    SyntacticSlot::AdverbMod,
    SyntacticSlot::TypeAnn,
    SyntacticSlot::TransformTarget,
    SyntacticSlot::BearerSlot,
    SyntacticSlot::ProjField,
    SyntacticSlot::AnaphorObj,
    SyntacticSlot::SubjPredNom,
    SyntacticSlot::ClauseJoin,
    SyntacticSlot::ReflexiveSource,
    SyntacticSlot::DeclHead,
    SyntacticSlot::TacticHead,
    SyntacticSlot::RegisterTag,
    SyntacticSlot::ActionVerb,
    SyntacticSlot::CarrierNoun,
    SyntacticSlot::DomainOp,
    SyntacticSlot::NormativeHead,
];

impl SyntacticSlot {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CondHead => "CondHead",
            Self::RelPred => "RelPred",
            Self::ExemplarHead => "ExemplarHead",
            Self::AdverbMod => "AdverbMod",
            Self::TypeAnn => "TypeAnn",
            Self::TransformTarget => "TransformTarget",
            Self::BearerSlot => "BearerSlot",
            Self::ProjField => "ProjField",
            Self::AnaphorObj => "AnaphorObj",
            Self::SubjPredNom => "SubjPredNom",
            Self::ClauseJoin => "ClauseJoin",
            Self::ReflexiveSource => "ReflexiveSource",
            Self::DeclHead => "DeclHead",
            Self::TacticHead => "TacticHead",
            Self::RegisterTag => "RegisterTag",
            Self::ActionVerb => "ActionVerb",
            Self::CarrierNoun => "CarrierNoun",
            Self::DomainOp => "DomainOp",
            Self::NormativeHead => "NormativeHead",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "CondHead" => Some(Self::CondHead),
            "RelPred" => Some(Self::RelPred),
            "ExemplarHead" => Some(Self::ExemplarHead),
            "AdverbMod" => Some(Self::AdverbMod),
            "TypeAnn" => Some(Self::TypeAnn),
            "TransformTarget" => Some(Self::TransformTarget),
            "BearerSlot" => Some(Self::BearerSlot),
            "ProjField" => Some(Self::ProjField),
            "AnaphorObj" => Some(Self::AnaphorObj),
            "SubjPredNom" => Some(Self::SubjPredNom),
            "ClauseJoin" => Some(Self::ClauseJoin),
            "ReflexiveSource" => Some(Self::ReflexiveSource),
            "DeclHead" => Some(Self::DeclHead),
            "TacticHead" => Some(Self::TacticHead),
            "RegisterTag" => Some(Self::RegisterTag),
            "ActionVerb" => Some(Self::ActionVerb),
            "CarrierNoun" => Some(Self::CarrierNoun),
            "DomainOp" => Some(Self::DomainOp),
            "NormativeHead" => Some(Self::NormativeHead),
            _ => None,
        }
    }

    pub const fn zh(self) -> &'static str {
        match self {
            Self::CondHead => "假设条件头",
            Self::RelPred => "关系谓词槽",
            Self::ExemplarHead => "举例见证头",
            Self::AdverbMod => "状语修饰槽",
            Self::TypeAnn => "型注归属槽",
            Self::TransformTarget => "化转目标槽",
            Self::BearerSlot => "承载工具槽",
            Self::ProjField => "投影字段槽",
            Self::AnaphorObj => "回指宾语槽",
            Self::SubjPredNom => "名物化定界槽",
            Self::ClauseJoin => "句间连结槽",
            Self::ReflexiveSource => "反身源起槽",
            Self::DeclHead => "声明领衔槽",
            Self::TacticHead => "策略证明头",
            Self::RegisterTag => "语域标尺槽",
            Self::ActionVerb => "能动谓词槽",
            Self::CarrierNoun => "载体名词槽",
            Self::DomainOp => "域算子槽",
            Self::NormativeHead => "规范立向头",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GlyphPolicy {
    pub glyph: &'static str,
    pub group: &'static str,
    pub bare_fallback: &'static str,
    pub same_slot_meta_fork: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlotSenseEntry {
    pub glyph: &'static str,
    pub slot: SyntacticSlot,
    pub sense_id: &'static str,
    pub stratum: Stratum,
    pub operator: &'static str,
    pub desugar_kind: &'static str,
    pub forbid_lean_anchors: bool,
}

impl SlotSenseEntry {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("glyph", V::from(self.glyph)),
            ("slot", V::from(self.slot.as_str())),
            ("sense_id", V::from(self.sense_id)),
            ("stratum", V::from(stratum_str(self.stratum))),
            ("operator", V::from(self.operator)),
            ("desugar_kind", V::from(self.desugar_kind)),
            ("forbid_lean_anchors", V::Bool(self.forbid_lean_anchors)),
        ])
    }
}

fn stratum_str(s: Stratum) -> &'static str {
    match s {
        Stratum::S1 => "S1",
        Stratum::S2 => "S2",
        Stratum::S3 => "S3",
        Stratum::U => "U",
    }
}

pub const GLYPH_POLICIES: &[GlyphPolicy] = &[
    // 13 structural function words
    GlyphPolicy { glyph: "如", group: "structural_13", bare_fallback: "unmapped_yet:?op_如", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "以", group: "structural_13", bare_fallback: "unmapped_yet:?op_以", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "为", group: "structural_13", bare_fallback: "unmapped_yet:?op_为", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "之", group: "structural_13", bare_fallback: "unmapped_yet:?op_之", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "而", group: "structural_13", bare_fallback: "unmapped_yet:?op_而", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "所", group: "structural_13", bare_fallback: "unmapped_yet:?op_所", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "者", group: "structural_13", bare_fallback: "unmapped_yet:?op_者", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "于", group: "structural_13", bare_fallback: "unmapped_yet:?op_于", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "自", group: "structural_13", bare_fallback: "unmapped_yet:?op_自", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "则", group: "structural_13", bare_fallback: "unmapped_yet:?op_则", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "即", group: "structural_13", bare_fallback: "unmapped_yet:?op_即", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "乃", group: "structural_13", bare_fallback: "unmapped_yet:?op_乃", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "故", group: "structural_13", bare_fallback: "unmapped_yet:?op_故", same_slot_meta_fork: false },
    // 10 content/noun-verb operators
    GlyphPolicy { glyph: "生", group: "content_10", bare_fallback: "unmapped_yet:?op_生", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "定", group: "content_10", bare_fallback: "unmapped_yet:?op_定", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "观", group: "content_10", bare_fallback: "unmapped_yet:?op_观", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "度", group: "content_10", bare_fallback: "unmapped_yet:?op_度", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "量", group: "content_10", bare_fallback: "unmapped_yet:?op_量", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "节", group: "content_10", bare_fallback: "unmapped_yet:?op_节", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "衡", group: "content_10", bare_fallback: "unmapped_yet:?op_衡", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "界", group: "content_10", bare_fallback: "unmapped_yet:?op_界", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "化", group: "content_10", bare_fallback: "unmapped_yet:?op_化", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "行", group: "content_10", bare_fallback: "unmapped_yet:?op_行", same_slot_meta_fork: false },
    // 5 CP1/FW2 boundary words
    GlyphPolicy { glyph: "当", group: "cp1_fw2_5", bare_fallback: "meta_fork", same_slot_meta_fork: true },
    GlyphPolicy { glyph: "常", group: "cp1_fw2_5", bare_fallback: "meta_fork", same_slot_meta_fork: true },
    GlyphPolicy { glyph: "用", group: "cp1_fw2_5", bare_fallback: "unmapped_yet:?op_用", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "引", group: "cp1_fw2_5", bare_fallback: "unmapped_yet:?op_引", same_slot_meta_fork: false },
    GlyphPolicy { glyph: "反", group: "cp1_fw2_5", bare_fallback: "unmapped_yet:?op_反", same_slot_meta_fork: false },
];

pub const SLOT_FIBER_TABLE: &[SlotSenseEntry] = &[
    // 1. 如 (4 senses)
    SlotSenseEntry { glyph: "如", slot: SyntacticSlot::CondHead, sense_id: "ru.cond_suppose", stratum: Stratum::S1, operator: "SupposeHorizon", desugar_kind: "suppose_frame", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "如", slot: SyntacticSlot::RelPred, sense_id: "ru.rel_sim", stratum: Stratum::S1, operator: "HorizonMorphism", desugar_kind: "sim_morphism", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "如", slot: SyntacticSlot::ExemplarHead, sense_id: "ru.exemplar_witness", stratum: Stratum::S1, operator: "ExemplarWitness", desugar_kind: "sigma_witness", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "如", slot: SyntacticSlot::AdverbMod, sense_id: "ru.adverb_fidelity", stratum: Stratum::S1, operator: "FidelityMatch", desugar_kind: "ding_correspondence", forbid_lean_anchors: false },
    // 2. 以 (4 senses)
    SlotSenseEntry { glyph: "以", slot: SyntacticSlot::BearerSlot, sense_id: "yi.bearer_instrument", stratum: Stratum::S1, operator: "InstrumentMap", desugar_kind: "instrument_arg", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "以", slot: SyntacticSlot::CondHead, sense_id: "yi.cond_because", stratum: Stratum::S1, operator: "PremiseGround", desugar_kind: "premise_because", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "以", slot: SyntacticSlot::ActionVerb, sense_id: "yi.verb_use_take", stratum: Stratum::S1, operator: "SelectCarrier", desugar_kind: "carrier_take", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "以", slot: SyntacticSlot::ClauseJoin, sense_id: "yi.join_purpose", stratum: Stratum::S1, operator: "GoalPurposeJoin", desugar_kind: "purpose_seq", forbid_lean_anchors: false },
    // 3. 为 (4 senses)
    SlotSenseEntry { glyph: "为", slot: SyntacticSlot::TransformTarget, sense_id: "wei.target_become", stratum: Stratum::S1, operator: "TransitionTarget", desugar_kind: "state_transition", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "为", slot: SyntacticSlot::TypeAnn, sense_id: "wei.type_copula", stratum: Stratum::S1, operator: "TypeAscription", desugar_kind: "type_ascription", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "为", slot: SyntacticSlot::ActionVerb, sense_id: "wei.verb_act_do", stratum: Stratum::S1, operator: "DoIntervene", desugar_kind: "action_step", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "为", slot: SyntacticSlot::RelPred, sense_id: "wei.rel_role_as", stratum: Stratum::S1, operator: "RoleAsRel", desugar_kind: "putative_role", forbid_lean_anchors: false },
    // 4. 之 (4 senses)
    SlotSenseEntry { glyph: "之", slot: SyntacticSlot::ProjField, sense_id: "zhi.proj_field", stratum: Stratum::S1, operator: "FieldProjection", desugar_kind: "sigma_refine_proj", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "之", slot: SyntacticSlot::AnaphorObj, sense_id: "zhi.anaphor_obj", stratum: Stratum::S1, operator: "AnaphorRef", desugar_kind: "bound_var_ref", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "之", slot: SyntacticSlot::TypeAnn, sense_id: "zhi.type_genitive", stratum: Stratum::S1, operator: "GenitiveRefine", desugar_kind: "dependent_sigma", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "之", slot: SyntacticSlot::DomainOp, sense_id: "zhi.op_reach_go", stratum: Stratum::S1, operator: "StepTransitionTo", desugar_kind: "directed_step", forbid_lean_anchors: false },
    // 5. 而 (3 senses)
    SlotSenseEntry { glyph: "而", slot: SyntacticSlot::ClauseJoin, sense_id: "er.join_seq_conj", stratum: Stratum::S1, operator: "SeqConjunction", desugar_kind: "conj_seq", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "而", slot: SyntacticSlot::AdverbMod, sense_id: "er.mod_manner", stratum: Stratum::S1, operator: "AdverbialLink", desugar_kind: "manner_modify", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "而", slot: SyntacticSlot::CondHead, sense_id: "er.cond_assuming", stratum: Stratum::S1, operator: "ConcessiveCond", desugar_kind: "hypothetical_if", forbid_lean_anchors: false },
    // 6. 所 (2 senses)
    SlotSenseEntry { glyph: "所", slot: SyntacticSlot::SubjPredNom, sense_id: "suo.nom_image", stratum: Stratum::S1, operator: "SuoImage", desugar_kind: "image_comprehension", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "所", slot: SyntacticSlot::DomainOp, sense_id: "suo.op_locus_place", stratum: Stratum::S1, operator: "FiberLocus", desugar_kind: "fiber_locus", forbid_lean_anchors: false },
    // 7. 者 (2 senses)
    SlotSenseEntry { glyph: "者", slot: SyntacticSlot::SubjPredNom, sense_id: "zhe.nom_slice", stratum: Stratum::S1, operator: "ZheSlice", desugar_kind: "subtype_comprehension", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "者", slot: SyntacticSlot::CondHead, sense_id: "zhe.topic_cond", stratum: Stratum::S1, operator: "TopicFrame", desugar_kind: "topic_binder", forbid_lean_anchors: false },
    // 8. 于 (2 senses)
    SlotSenseEntry { glyph: "于", slot: SyntacticSlot::BearerSlot, sense_id: "yu.loc_context", stratum: Stratum::S1, operator: "ContextLoc", desugar_kind: "context_index", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "于", slot: SyntacticSlot::RelPred, sense_id: "yu.rel_compare", stratum: Stratum::S1, operator: "OrderCompare", desugar_kind: "order_relation", forbid_lean_anchors: false },
    // 9. 自 (3 senses)
    SlotSenseEntry { glyph: "自", slot: SyntacticSlot::ReflexiveSource, sense_id: "zi.reflexive_self", stratum: Stratum::S1, operator: "ReflexiveDiag", desugar_kind: "diagonal_self", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "自", slot: SyntacticSlot::BearerSlot, sense_id: "zi.source_from", stratum: Stratum::S1, operator: "SourceOrigin", desugar_kind: "source_origin", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "自", slot: SyntacticSlot::AdverbMod, sense_id: "zi.mod_spontaneous", stratum: Stratum::S1, operator: "AutonomousStep", desugar_kind: "unforced_auto", forbid_lean_anchors: false },
    // 10. 则 (2 senses)
    SlotSenseEntry { glyph: "则", slot: SyntacticSlot::ClauseJoin, sense_id: "ze.join_then", stratum: Stratum::S1, operator: "ImpliesThen", desugar_kind: "implication_then", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "则", slot: SyntacticSlot::RelPred, sense_id: "ze.rel_norm_pattern", stratum: Stratum::S1, operator: "LawPattern", desugar_kind: "law_rule", forbid_lean_anchors: false },
    // 11. 即 (2 senses)
    SlotSenseEntry { glyph: "即", slot: SyntacticSlot::ClauseJoin, sense_id: "ji.join_immediate_then", stratum: Stratum::S1, operator: "DirectImplies", desugar_kind: "iff_or_then", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "即", slot: SyntacticSlot::TypeAnn, sense_id: "ji.copula_eq", stratum: Stratum::S1, operator: "DefinitionalEq", desugar_kind: "def_eq", forbid_lean_anchors: false },
    // 12. 乃 (2 senses)
    SlotSenseEntry { glyph: "乃", slot: SyntacticSlot::ClauseJoin, sense_id: "nai.join_consequent", stratum: Stratum::S1, operator: "NecessaryConsequent", desugar_kind: "consequent_then", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "乃", slot: SyntacticSlot::TypeAnn, sense_id: "nai.copula_ident", stratum: Stratum::S1, operator: "CopulaIdentify", desugar_kind: "ident_copula", forbid_lean_anchors: false },
    // 13. 故 (2 senses)
    SlotSenseEntry { glyph: "故", slot: SyntacticSlot::ClauseJoin, sense_id: "gu.join_therefore", stratum: Stratum::S1, operator: "ThereforeEntail", desugar_kind: "therefore_qed", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "故", slot: SyntacticSlot::CarrierNoun, sense_id: "gu.noun_reason_cause", stratum: Stratum::S1, operator: "CausalPremise", desugar_kind: "premise_reason", forbid_lean_anchors: false },
    // 14. 生 (3 senses)
    SlotSenseEntry { glyph: "生", slot: SyntacticSlot::ActionVerb, sense_id: "sheng.verb_generate", stratum: Stratum::S1, operator: "GfpGenerate", desugar_kind: "coinductive_step", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "生", slot: SyntacticSlot::CarrierNoun, sense_id: "sheng.noun_viability", stratum: Stratum::S1, operator: "ViabilityCarrier", desugar_kind: "viable_state", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "生", slot: SyntacticSlot::NormativeHead, sense_id: "sheng.norm_shengsheng", stratum: Stratum::S3, operator: "ShengShengOrientation", desugar_kind: "normative_offer_sheng", forbid_lean_anchors: true },
    // 15. 定 (3 senses)
    SlotSenseEntry { glyph: "定", slot: SyntacticSlot::DomainOp, sense_id: "ding.op_dingv", stratum: Stratum::S1, operator: "DingVJudgment", desugar_kind: "ding_status", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "定", slot: SyntacticSlot::ActionVerb, sense_id: "ding.verb_fix_decide", stratum: Stratum::S1, operator: "DischargeProbe", desugar_kind: "probe_fix", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "定", slot: SyntacticSlot::DeclHead, sense_id: "ding.decl_def", stratum: Stratum::S1, operator: "DefDecl", desugar_kind: "decl_def", forbid_lean_anchors: false },
    // 16. 观 (3 senses)
    SlotSenseEntry { glyph: "观", slot: SyntacticSlot::ActionVerb, sense_id: "guan.verb_observe", stratum: Stratum::S1, operator: "ObserveProj", desugar_kind: "passive_observe", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "观", slot: SyntacticSlot::CarrierNoun, sense_id: "guan.noun_horizon", stratum: Stratum::S1, operator: "HorizonView", desugar_kind: "view_carrier", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "观", slot: SyntacticSlot::DomainOp, sense_id: "guan.op_empirical_inspect", stratum: Stratum::S2, operator: "EmpiricalInspect", desugar_kind: "s2_observe_monitor", forbid_lean_anchors: false },
    // 17. 度 (3 senses)
    SlotSenseEntry { glyph: "度", slot: SyntacticSlot::CarrierNoun, sense_id: "du.noun_scale_degree", stratum: Stratum::S1, operator: "HorizonScale", desugar_kind: "scale_carrier", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "度", slot: SyntacticSlot::ActionVerb, sense_id: "du.verb_measure_cross", stratum: Stratum::S1, operator: "MeasureTransfer", desugar_kind: "horizon_transfer", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "度", slot: SyntacticSlot::DomainOp, sense_id: "du.op_empirical_gauge", stratum: Stratum::S2, operator: "CalibratedGauge", desugar_kind: "s2_calibrated_gauge", forbid_lean_anchors: false },
    // 18. 量 (2 senses)
    SlotSenseEntry { glyph: "量", slot: SyntacticSlot::CarrierNoun, sense_id: "liang.noun_quantity", stratum: Stratum::S1, operator: "MeasureCarrier", desugar_kind: "quantity_carrier", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "量", slot: SyntacticSlot::ActionVerb, sense_id: "liang.verb_quantify", stratum: Stratum::S1, operator: "QuantifyDebt", desugar_kind: "measure_op", forbid_lean_anchors: false },
    // 19. 节 (3 senses)
    SlotSenseEntry { glyph: "节", slot: SyntacticSlot::CarrierNoun, sense_id: "jie.noun_node_period", stratum: Stratum::S1, operator: "CycleSegment", desugar_kind: "patch_node", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "节", slot: SyntacticSlot::ActionVerb, sense_id: "jie.verb_regulate_restrict", stratum: Stratum::S1, operator: "RestrictStep", desugar_kind: "horizon_restrict", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "节", slot: SyntacticSlot::DomainOp, sense_id: "jie.op_boundary_clamp", stratum: Stratum::S1, operator: "StepClamp", desugar_kind: "step_clamp", forbid_lean_anchors: false },
    // 20. 衡 (3 senses)
    SlotSenseEntry { glyph: "衡", slot: SyntacticSlot::DomainOp, sense_id: "heng.op_adjoint_clamp", stratum: Stratum::S1, operator: "AdjointClamp", desugar_kind: "adjoint_triple", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "衡", slot: SyntacticSlot::CarrierNoun, sense_id: "heng.noun_balance", stratum: Stratum::S1, operator: "BalanceInvariant", desugar_kind: "equilibrium_carrier", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "衡", slot: SyntacticSlot::ActionVerb, sense_id: "heng.verb_weigh_adjudicate", stratum: Stratum::S1, operator: "AdjudicateFiber", desugar_kind: "fiber_adjudicate", forbid_lean_anchors: false },
    // 21. 界 (3 senses)
    SlotSenseEntry { glyph: "界", slot: SyntacticSlot::CarrierNoun, sense_id: "jie_bound.noun_boundary", stratum: Stratum::S1, operator: "BoundarySurface", desugar_kind: "boundary_carrier", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "界", slot: SyntacticSlot::ActionVerb, sense_id: "jie_bound.verb_partition", stratum: Stratum::S1, operator: "PartitionHorizon", desugar_kind: "fiber_partition", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "界", slot: SyntacticSlot::DomainOp, sense_id: "jie_bound.op_firewall_wall", stratum: Stratum::S1, operator: "FirewallBoundary", desugar_kind: "wall_separation", forbid_lean_anchors: false },
    // 22. 化 (3 senses)
    SlotSenseEntry { glyph: "化", slot: SyntacticSlot::ActionVerb, sense_id: "hua.verb_transform", stratum: Stratum::S1, operator: "StateTransform", desugar_kind: "state_evolve", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "化", slot: SyntacticSlot::TacticHead, sense_id: "hua.tac_simp", stratum: Stratum::S1, operator: "SimpTactic", desugar_kind: "tactic_simp", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "化", slot: SyntacticSlot::CarrierNoun, sense_id: "hua.noun_evolution", stratum: Stratum::S1, operator: "TransformCarrier", desugar_kind: "morphism_carrier", forbid_lean_anchors: false },
    // 23. 行 (3 senses)
    SlotSenseEntry { glyph: "行", slot: SyntacticSlot::ActionVerb, sense_id: "xing.verb_execute_walk", stratum: Stratum::S2, operator: "ExecuteBoundedRun", desugar_kind: "empirical_run", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "行", slot: SyntacticSlot::CarrierNoun, sense_id: "xing.noun_trajectory", stratum: Stratum::S1, operator: "TraceCarrier", desugar_kind: "trace_path", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "行", slot: SyntacticSlot::DeclHead, sense_id: "xing.decl_exec_block", stratum: Stratum::S1, operator: "ExecBlockHead", desugar_kind: "exec_block", forbid_lean_anchors: false },
    // 24. 当 (4 senses, same_slot_meta_fork = true on AdverbMod)
    SlotSenseEntry { glyph: "当", slot: SyntacticSlot::CondHead, sense_id: "dang.cond_when_horizon", stratum: Stratum::S1, operator: "WhenAtHorizon", desugar_kind: "temporal_when_s1", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "当", slot: SyntacticSlot::AdverbMod, sense_id: "dang.mod_matching_s1", stratum: Stratum::S1, operator: "HorizonMatch", desugar_kind: "matching_state_s1", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "当", slot: SyntacticSlot::AdverbMod, sense_id: "dang.mod_ought_s3", stratum: Stratum::S3, operator: "NormativeOughtMod", desugar_kind: "normative_ought_s3", forbid_lean_anchors: true },
    SlotSenseEntry { glyph: "当", slot: SyntacticSlot::NormativeHead, sense_id: "dang.norm_ought_s3", stratum: Stratum::S3, operator: "NormativeOught", desugar_kind: "normative_offer_s3", forbid_lean_anchors: true },
    // 25. 常 (4 senses, same_slot_meta_fork = true on AdverbMod)
    SlotSenseEntry { glyph: "常", slot: SyntacticSlot::CarrierNoun, sense_id: "chang.noun_invariant_s1", stratum: Stratum::S1, operator: "DynamicInvariant", desugar_kind: "closed_invariant_s1", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "常", slot: SyntacticSlot::AdverbMod, sense_id: "chang.mod_always_s1", stratum: Stratum::S1, operator: "AlwaysInvariant", desugar_kind: "always_invariant_s1", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "常", slot: SyntacticSlot::AdverbMod, sense_id: "chang.mod_conventional_s3", stratum: Stratum::S3, operator: "PrescriptiveNormMod", desugar_kind: "normative_convention_s3", forbid_lean_anchors: true },
    SlotSenseEntry { glyph: "常", slot: SyntacticSlot::NormativeHead, sense_id: "chang.norm_constant_s3", stratum: Stratum::S3, operator: "NormativeConstant", desugar_kind: "normative_offer_s3", forbid_lean_anchors: true },
    // 26. 用 (3 senses)
    SlotSenseEntry { glyph: "用", slot: SyntacticSlot::RegisterTag, sense_id: "yong.reg_contact_s2", stratum: Stratum::S2, operator: "RegisterContact", desugar_kind: "register_s2_contact", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "用", slot: SyntacticSlot::ActionVerb, sense_id: "yong.verb_apply_use", stratum: Stratum::S1, operator: "ApplyOperator", desugar_kind: "op_apply", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "用", slot: SyntacticSlot::CarrierNoun, sense_id: "yong.noun_utility", stratum: Stratum::S1, operator: "OperationalUse", desugar_kind: "use_carrier", forbid_lean_anchors: false },
    // 27. 引 (4 senses)
    SlotSenseEntry { glyph: "引", slot: SyntacticSlot::DeclHead, sense_id: "yin.decl_import", stratum: Stratum::S1, operator: "ModuleImport", desugar_kind: "decl_import", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "引", slot: SyntacticSlot::TacticHead, sense_id: "yin.tac_intro", stratum: Stratum::S1, operator: "IntroTactic", desugar_kind: "tactic_intro", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "引", slot: SyntacticSlot::ActionVerb, sense_id: "yin.verb_induce_cite", stratum: Stratum::S1, operator: "InduceWitness", desugar_kind: "induce_step", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "引", slot: SyntacticSlot::RegisterTag, sense_id: "yin.reg_untrusted_quote_u", stratum: Stratum::U, operator: "UntrustedReadingQuote", desugar_kind: "reading_quote_u", forbid_lean_anchors: true },
    // 28. 反 (3 senses)
    SlotSenseEntry { glyph: "反", slot: SyntacticSlot::TacticHead, sense_id: "fan.tac_contradict", stratum: Stratum::S1, operator: "ContradictionTactic", desugar_kind: "tactic_contradict", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "反", slot: SyntacticSlot::DomainOp, sense_id: "fan.op_bnot_converse", stratum: Stratum::S1, operator: "BoolNotConverse", desugar_kind: "converse_bnot", forbid_lean_anchors: false },
    SlotSenseEntry { glyph: "反", slot: SyntacticSlot::ActionVerb, sense_id: "fan.verb_reflect_reverse", stratum: Stratum::S1, operator: "ReflectReverse", desugar_kind: "reverse_step", forbid_lean_anchors: false },
];

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SlotAuditReport {
    pub glyph_count: usize,
    pub slot_count: usize,
    pub sense_count: usize,
    pub disjoint_ok: bool,
    pub fw2_ok: bool,
    pub rule2_ok: bool,
    pub meta_fork_glyphs: Vec<&'static str>,
    pub s3_u_forbidden_sense_ids: Vec<&'static str>,
    pub issues: Vec<String>,
}

impl SlotAuditReport {
    pub fn is_ok(&self) -> bool {
        self.disjoint_ok && self.fw2_ok && self.rule2_ok && self.issues.is_empty()
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("ok", V::Bool(self.is_ok())),
            ("action", V::from("audit_atlas")),
            ("schema_version", V::from(SLOT_ATLAS_SCHEMA_VERSION)),
            (
                "verdict",
                V::from(if self.is_ok() {
                    "ATLAS_VERIFIED"
                } else {
                    "REJECTED"
                }),
            ),
            ("glyph_count", V::number(self.glyph_count)),
            ("slot_count", V::number(self.slot_count)),
            ("sense_count", V::number(self.sense_count)),
            ("disjoint_ok", V::Bool(self.disjoint_ok)),
            ("fw2_ok", V::Bool(self.fw2_ok)),
            ("rule2_ok", V::Bool(self.rule2_ok)),
            (
                "meta_fork_glyphs",
                V::Array(self.meta_fork_glyphs.iter().map(|&g| V::from(g)).collect()),
            ),
            (
                "s3_u_forbidden_sense_ids",
                V::Array(
                    self.s3_u_forbidden_sense_ids
                        .iter()
                        .map(|&s| V::from(s))
                        .collect(),
                ),
            ),
            (
                "syntactic_slots",
                V::Array(
                    ALL_SYNTACTIC_SLOTS
                        .iter()
                        .map(|s| V::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "glyphs",
                V::Array(GLYPH_POLICIES.iter().map(|p| V::from(p.glyph)).collect()),
            ),
            (
                "issues",
                V::Array(self.issues.iter().map(|i| V::String(i.clone())).collect()),
            ),
        ])
    }
}

/// Audit `GLYPH_POLICIES` and `SLOT_FIBER_TABLE` for `FiberContextDisjoint`, `FW2`, and `Rule 2`.
pub fn audit_slot_table_disjoint() -> Result<SlotAuditReport, String> {
    let mut issues = Vec::new();
    let mut seen_glyphs = BTreeSet::new();
    let mut meta_fork_glyphs = Vec::new();
    for pol in GLYPH_POLICIES {
        if !seen_glyphs.insert(pol.glyph) {
            issues.push(format!("duplicate glyph policy '{}'", pol.glyph));
        }
        if pol.same_slot_meta_fork {
            meta_fork_glyphs.push(pol.glyph);
        }
    }
    if seen_glyphs.len() != 28 {
        issues.push(format!("expected 28 glyphs, found {}", seen_glyphs.len()));
    }

    let mut seen_slots = BTreeSet::new();
    let mut seen_sense_ids = BTreeSet::new();
    let mut seen_pairs: BTreeSet<(&'static str, SyntacticSlot)> = BTreeSet::new();
    let mut s3_u_forbidden_sense_ids = Vec::new();
    let mut disjoint_ok = true;
    let mut fw2_ok = true;

    for entry in SLOT_FIBER_TABLE {
        if !seen_glyphs.contains(entry.glyph) {
            issues.push(format!("sense '{}' references unknown glyph '{}'", entry.sense_id, entry.glyph));
        }
        seen_slots.insert(entry.slot);
        if !seen_sense_ids.insert(entry.sense_id) {
            issues.push(format!("duplicate sense_id '{}'", entry.sense_id));
        }
        let pol = GLYPH_POLICIES.iter().find(|p| p.glyph == entry.glyph);
        let allows_fork = pol.is_some_and(|p| p.same_slot_meta_fork);
        if !seen_pairs.insert((entry.glyph, entry.slot)) && !allows_fork {
            disjoint_ok = false;
            issues.push(format!(
                "FiberContextDisjoint violated for ({}, {})",
                entry.glyph,
                entry.slot.as_str()
            ));
        }
        let expected_forbid = matches!(entry.stratum, Stratum::S3 | Stratum::U);
        if entry.forbid_lean_anchors != expected_forbid {
            fw2_ok = false;
            issues.push(format!(
                "FW2 violated on '{}': stratum={:?}, forbid_lean_anchors={}",
                entry.sense_id, entry.stratum, entry.forbid_lean_anchors
            ));
        }
        if expected_forbid {
            s3_u_forbidden_sense_ids.push(entry.sense_id);
        }
    }

    if seen_slots.len() != ALL_SYNTACTIC_SLOTS.len() {
        issues.push(format!(
            "expected {} covered slots, found {}",
            ALL_SYNTACTIC_SLOTS.len(),
            seen_slots.len()
        ));
    }

    let rule2_ok = GLYPH_POLICIES
        .iter()
        .find(|p| p.glyph == "如")
        .is_some_and(|p| p.bare_fallback == "unmapped_yet:?op_如" && !p.same_slot_meta_fork);
    if !rule2_ok {
        issues.push(String::from("Rule 2 policy for '如' missing or invalid"));
    }

    let report = SlotAuditReport {
        glyph_count: seen_glyphs.len(),
        slot_count: seen_slots.len(),
        sense_count: SLOT_FIBER_TABLE.len(),
        disjoint_ok,
        fw2_ok,
        rule2_ok,
        meta_fork_glyphs,
        s3_u_forbidden_sense_ids,
        issues,
    };
    if report.is_ok() {
        Ok(report)
    } else {
        Err(report.issues.join("; "))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SlotResolution {
    Resolved(&'static SlotSenseEntry),
    MetaFork {
        glyph: String,
        slot: Option<SyntacticSlot>,
        candidates: Vec<&'static SlotSenseEntry>,
        locus: String,
    },
    UnmappedYet {
        glyph: String,
        slot: Option<SyntacticSlot>,
        locus: String,
    },
}

impl SlotResolution {
    pub fn to_json(&self, req_glyph: &str, req_slot: Option<SyntacticSlot>) -> V {
        let slot_val = match req_slot {
            Some(s) => V::from(s.as_str()),
            None => V::Null,
        };
        match self {
            Self::Resolved(e) => V::object(&[
                ("ok", V::Bool(true)),
                ("action", V::from("resolve_slot")),
                ("glyph", V::from(req_glyph)),
                ("slot", V::from(e.slot.as_str())),
                ("status", V::from("resolved")),
                ("verdict", V::from("RESOLVED")),
                ("sense_id", V::from(e.sense_id)),
                ("stratum", V::from(stratum_str(e.stratum))),
                ("operator", V::from(e.operator)),
                ("desugar_kind", V::from(e.desugar_kind)),
                ("forbid_lean_anchors", V::Bool(e.forbid_lean_anchors)),
                ("locus", V::Null),
                ("candidates", V::Array(Vec::new())),
            ]),
            Self::MetaFork {
                candidates, locus, ..
            } => V::object(&[
                ("ok", V::Bool(true)),
                ("action", V::from("resolve_slot")),
                ("glyph", V::from(req_glyph)),
                ("slot", slot_val),
                ("status", V::from("meta_fork")),
                ("verdict", V::from("NEEDS_PROBE")),
                ("sense_id", V::Null),
                ("stratum", V::Null),
                ("operator", V::Null),
                ("desugar_kind", V::Null),
                (
                    "forbid_lean_anchors",
                    V::Bool(candidates.iter().any(|c| c.forbid_lean_anchors)),
                ),
                ("locus", V::String(locus.clone())),
                (
                    "candidates",
                    V::Array(candidates.iter().map(|c| c.to_json()).collect()),
                ),
            ]),
            Self::UnmappedYet { locus, .. } => V::object(&[
                ("ok", V::Bool(true)),
                ("action", V::from("resolve_slot")),
                ("glyph", V::from(req_glyph)),
                ("slot", slot_val),
                ("status", V::from("unmapped_yet")),
                ("verdict", V::from("NEEDS_GUIDANCE")),
                ("sense_id", V::Null),
                ("stratum", V::Null),
                ("operator", V::Null),
                ("desugar_kind", V::Null),
                ("forbid_lean_anchors", V::Bool(false)),
                ("locus", V::String(locus.clone())),
                ("candidates", V::Array(Vec::new())),
            ]),
        }
    }
}

pub fn lookup_glyph_policy(glyph: &str) -> Option<&'static GlyphPolicy> {
    GLYPH_POLICIES.iter().find(|p| p.glyph == glyph)
}

/// Resolve `(glyph, slot)` against the 28-glyph SSOT table.
pub fn resolve_glyph_in_slot(glyph: &str, slot: SyntacticSlot) -> SlotResolution {
    let matches: Vec<&'static SlotSenseEntry> = SLOT_FIBER_TABLE
        .iter()
        .filter(|e| e.glyph == glyph && e.slot == slot)
        .collect();
    match matches.len() {
        0 => SlotResolution::UnmappedYet {
            glyph: String::from(glyph),
            slot: Some(slot),
            locus: format!("?op_{}", glyph),
        },
        1 => SlotResolution::Resolved(matches[0]),
        _ => SlotResolution::MetaFork {
            glyph: String::from(glyph),
            slot: Some(slot),
            candidates: matches,
            locus: format!("?fork_{}@{}", glyph, slot.as_str()),
        },
    }
}

/// Resolve `glyph` with optional slot; bare `如` preserves `?op_如`, bare `当`/`常` yield `MetaFork`.
pub fn resolve_glyph_opt(glyph: &str, slot: Option<SyntacticSlot>) -> SlotResolution {
    if let Some(s) = slot {
        return resolve_glyph_in_slot(glyph, s);
    }
    if let Some(pol) = lookup_glyph_policy(glyph) {
        if pol.same_slot_meta_fork {
            let candidates: Vec<&'static SlotSenseEntry> = SLOT_FIBER_TABLE
                .iter()
                .filter(|e| e.glyph == glyph)
                .collect();
            return SlotResolution::MetaFork {
                glyph: String::from(glyph),
                slot: None,
                candidates,
                locus: format!("?fork_{}", glyph),
            };
        }
        if let Some(locus) = pol.bare_fallback.strip_prefix("unmapped_yet:") {
            return SlotResolution::UnmappedYet {
                glyph: String::from(glyph),
                slot: None,
                locus: String::from(locus),
            };
        }
    }
    SlotResolution::UnmappedYet {
        glyph: String::from(glyph),
        slot: None,
        locus: format!("?op_{}", glyph),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SlotTokenDispatch {
    pub glyph: String,
    pub byte_offset: usize,
    pub slot: Option<SyntacticSlot>,
    pub resolution: SlotResolution,
}

impl SlotTokenDispatch {
    pub fn to_json(&self) -> V {
        let slot_v = match self.slot {
            Some(s) => V::from(s.as_str()),
            None => V::Null,
        };
        match &self.resolution {
            SlotResolution::Resolved(e) => V::object(&[
                ("glyph", V::String(self.glyph.clone())),
                ("byte_offset", V::number(self.byte_offset)),
                ("slot", slot_v),
                ("status", V::from("resolved")),
                ("sense_id", V::from(e.sense_id)),
                ("stratum", V::from(stratum_str(e.stratum))),
                ("operator", V::from(e.operator)),
                ("desugar_kind", V::from(e.desugar_kind)),
                ("forbid_lean_anchors", V::Bool(e.forbid_lean_anchors)),
                ("locus", V::Null),
                ("candidates", V::Array(Vec::new())),
            ]),
            SlotResolution::MetaFork {
                candidates, locus, ..
            } => V::object(&[
                ("glyph", V::String(self.glyph.clone())),
                ("byte_offset", V::number(self.byte_offset)),
                ("slot", slot_v),
                ("status", V::from("meta_fork")),
                ("sense_id", V::Null),
                ("stratum", V::Null),
                ("operator", V::Null),
                ("desugar_kind", V::Null),
                (
                    "forbid_lean_anchors",
                    V::Bool(candidates.iter().any(|c| c.forbid_lean_anchors)),
                ),
                ("locus", V::String(locus.clone())),
                (
                    "candidates",
                    V::Array(candidates.iter().map(|c| c.to_json()).collect()),
                ),
            ]),
            SlotResolution::UnmappedYet { locus, .. } => V::object(&[
                ("glyph", V::String(self.glyph.clone())),
                ("byte_offset", V::number(self.byte_offset)),
                ("slot", slot_v),
                ("status", V::from("unmapped_yet")),
                ("sense_id", V::Null),
                ("stratum", V::Null),
                ("operator", V::Null),
                ("desugar_kind", V::Null),
                ("forbid_lean_anchors", V::Bool(false)),
                ("locus", V::String(locus.clone())),
                ("candidates", V::Array(Vec::new())),
            ]),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fw2TaintSummary {
    pub stratum: Stratum,
    pub has_s2: bool,
    pub has_s3: bool,
    pub has_u: bool,
    pub forbid_lean_anchors: bool,
    pub isolated_u: bool,
    pub mode_isolation_error: Option<String>,
}

impl Fw2TaintSummary {
    pub fn to_json(&self) -> V {
        let iso_err = match &self.mode_isolation_error {
            Some(s) => V::String(s.clone()),
            None => V::Null,
        };
        V::object(&[
            ("stratum", V::from(stratum_str(self.stratum))),
            ("has_s2", V::Bool(self.has_s2)),
            ("has_s3", V::Bool(self.has_s3)),
            ("has_u", V::Bool(self.has_u)),
            ("forbid_lean_anchors", V::Bool(self.forbid_lean_anchors)),
            ("isolated_u", V::Bool(self.isolated_u)),
            ("mode_isolation_error", iso_err),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseAnalysis {
    pub text: String,
    pub verdict: &'static str,
    pub seal_code: &'static str,
    pub tokens: Vec<SlotTokenDispatch>,
    pub resolved_operators: Vec<&'static SlotSenseEntry>,
    pub meta_forks: Vec<String>,
    pub unmapped_loci: Vec<String>,
    pub compounds_preserved: Vec<String>,
    pub fw2_taint: Fw2TaintSummary,
    pub fiber_ir: FiberUnit,
}

impl ClauseAnalysis {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("ok", V::Bool(true)),
            ("action", V::from("analyze_clause")),
            ("schema", V::from(SLOT_DISPATCH_SCHEMA)),
            ("text", V::String(self.text.clone())),
            ("verdict", V::from(self.verdict)),
            ("seal_code", V::from(self.seal_code)),
            (
                "tokens",
                V::Array(self.tokens.iter().map(SlotTokenDispatch::to_json).collect()),
            ),
            (
                "resolved_operators",
                V::Array(
                    self.resolved_operators
                        .iter()
                        .map(|e| e.to_json())
                        .collect(),
                ),
            ),
            (
                "meta_forks",
                V::Array(self.meta_forks.iter().map(|s| V::String(s.clone())).collect()),
            ),
            (
                "unmapped_loci",
                V::Array(
                    self.unmapped_loci
                        .iter()
                        .map(|s| V::String(s.clone()))
                        .collect(),
                ),
            ),
            (
                "compounds_preserved",
                V::Array(
                    self.compounds_preserved
                        .iter()
                        .map(|s| V::String(s.clone()))
                        .collect(),
                ),
            ),
            ("fw2_taint", self.fw2_taint.to_json()),
            ("fiber_ir", self.fiber_ir.to_json()),
        ])
    }
}

fn norm_trad_char_no_ru(c: char) -> char {
    match c {
        // NEVER mutate `如` (Rule 2)
        '則' => '则',
        '為' => '为',
        '觀' => '观',
        '節' => '节',
        '實' => '实',
        '證' => '证',
        '體' => '体',
        '鐵' => '铁',
        '飛' => '飞',
        '穩' => '稳',
        '當' => '当',
        '與' => '与',
        '於' => '于',
        '國' => '国',
        '萬' => '万',
        '強' => '强',
        '恆' => '恒',
        '裡' | '裏' => '里',
        '遷' => '迁',
        '驗' => '验',
        '樹' => '树',
        '鏈' => '链',
        '剛' => '刚',
        '階' => '阶',
        '號' => '号',
        '墜' => '坠',
        '儲' => '储',
        '護' => '护',
        '義' => '义',
        '應' => '应',
        '願' => '愿',
        '讀' => '读',
        '引' => '引',
        '寫' => '写',
        '對' => '对',
        '傳' => '传',
        '遞' => '递',
        '稱' => '称',
        '環' => '环',
        '網' => '网',
        '總' => '总',
        '綱' => '纲',
        '開' => '开',
        '閉' => '闭',
        '離' => '离',
        '難' => '难',
        '種' => '种',
        '顯' => '显',
        '隱' => '隐',
        '無' => '无',
        '論' => '论',
        '說' => '说',
        '語' => '语',
        '經' => '经',
        '歷' => '历',
        '歸' => '归',
        '圖' => '图',
        '構' => '构',
        '類' => '类',
        '變' => '变',
        '動' => '动',
        '條' => '条',
        '據' => '据',
        '斷' => '断',
        '絕' => '绝',
        '維' => '维',
        '續' => '续',
        '層' => '层',
        '級' => '级',
        '數' => '数',
        '學' => '学',
        '點' => '点',
        '線' => '线',
        '邊' => '边',
        '處' => '处',
        '達' => '达',
        '過' => '过',
        '還' => '还',
        '這' => '这',
        '個' => '个',
        '們' => '们',
        _ => c,
    }
}

fn normalize_text_no_ru(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        out.push(norm_trad_char_no_ru(c));
    }
    out
}

fn is_han(c: char) -> bool {
    matches!(c as u32, 0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0x20000..=0x2A6DF)
}

fn is_clause_punct(c: char) -> bool {
    matches!(
        c,
        ',' | '，' | '、' | '。' | '.' | ';' | '；' | ':' | '：' | '(' | ')' | '（' | '）' | '[' | ']' | '［' | '］' | '{' | '}' | '｛' | '｝'
    )
}

fn is_atlas_glyph_char(c: char) -> bool {
    matches!(
        c,
        '如' | '以' | '为' | '之' | '而' | '所' | '者' | '于' | '自' | '则' | '即' | '乃' | '故'
            | '生' | '定' | '观' | '度' | '量' | '节' | '衡' | '界' | '化' | '行'
            | '当' | '常' | '用' | '引' | '反'
    )
}

#[derive(Clone, Copy, Debug)]
struct CompoundSpec {
    text: &'static str,
    // None => atomic neutral/idiom compound preserved without emitting glyph tokens;
    // Some((glyph, slot)) => resolves that glyph directly in the given slot.
    direct: Option<(&'static str, SyntacticSlot)>,
    unmapped_ru: bool,
}

const COMPOUND_SPECS: &[CompoundSpec] = &[
    CompoundSpec { text: "当且仅当", direct: None, unmapped_ru: false },
    CompoundSpec { text: "即且仅即", direct: None, unmapped_ru: false },
    CompoundSpec { text: "表里如一", direct: None, unmapped_ru: false },
    CompoundSpec { text: "表里不一", direct: None, unmapped_ru: false },
    CompoundSpec { text: "和而不同", direct: None, unmapped_ru: false },
    CompoundSpec { text: "自强不息", direct: None, unmapped_ru: false },
    CompoundSpec { text: "君子不器", direct: None, unmapped_ru: false },
    CompoundSpec { text: "非常道", direct: None, unmapped_ru: false },
    CompoundSpec { text: "非常名", direct: None, unmapped_ru: false },
    CompoundSpec { text: "自反", direct: Some(("自", SyntacticSlot::ReflexiveSource)), unmapped_ru: false },
    CompoundSpec { text: "自称", direct: Some(("自", SyntacticSlot::ReflexiveSource)), unmapped_ru: false },
    CompoundSpec { text: "自指", direct: Some(("自", SyntacticSlot::ReflexiveSource)), unmapped_ru: false },
    CompoundSpec { text: "自证", direct: Some(("自", SyntacticSlot::ReflexiveSource)), unmapped_ru: false },
    CompoundSpec { text: "自强", direct: None, unmapped_ru: false },
    CompoundSpec { text: "自然", direct: None, unmapped_ru: false },
    CompoundSpec { text: "假如", direct: None, unmapped_ru: true },
    CompoundSpec { text: "如果", direct: None, unmapped_ru: true },
    CompoundSpec { text: "如何", direct: None, unmapped_ru: true },
    CompoundSpec { text: "如是", direct: None, unmapped_ru: true },
    CompoundSpec { text: "如实", direct: Some(("如", SyntacticSlot::AdverbMod)), unmapped_ru: false },
    CompoundSpec { text: "如证", direct: Some(("如", SyntacticSlot::ExemplarHead)), unmapped_ru: false },
    CompoundSpec { text: "所以", direct: None, unmapped_ru: false },
    CompoundSpec { text: "而且", direct: None, unmapped_ru: false },
    CompoundSpec { text: "因而", direct: None, unmapped_ru: false },
    CompoundSpec { text: "从而", direct: None, unmapped_ru: false },
    CompoundSpec { text: "然而", direct: None, unmapped_ru: false },
    CompoundSpec { text: "进而", direct: None, unmapped_ru: false },
    CompoundSpec { text: "继而", direct: None, unmapped_ru: false },
    CompoundSpec { text: "于此", direct: None, unmapped_ru: false },
    CompoundSpec { text: "于是", direct: None, unmapped_ru: false },
    CompoundSpec { text: "否则", direct: None, unmapped_ru: false },
    CompoundSpec { text: "乃至", direct: None, unmapped_ru: false },
    CompoundSpec { text: "即使", direct: None, unmapped_ru: false },
    CompoundSpec { text: "众生", direct: None, unmapped_ru: false },
    CompoundSpec { text: "生命", direct: None, unmapped_ru: false },
    CompoundSpec { text: "生生", direct: Some(("生", SyntacticSlot::NormativeHead)), unmapped_ru: false },
    CompoundSpec { text: "向生", direct: Some(("生", SyntacticSlot::NormativeHead)), unmapped_ru: false },
    CompoundSpec { text: "应当", direct: Some(("当", SyntacticSlot::NormativeHead)), unmapped_ru: false },
    CompoundSpec { text: "应该", direct: None, unmapped_ru: false },
    CompoundSpec { text: "稳当", direct: None, unmapped_ru: false },
    CompoundSpec { text: "相当", direct: None, unmapped_ru: false },
    CompoundSpec { text: "当然", direct: None, unmapped_ru: false },
    CompoundSpec { text: "当真", direct: None, unmapped_ru: false },
    CompoundSpec { text: "得当", direct: None, unmapped_ru: false },
    CompoundSpec { text: "妥当", direct: None, unmapped_ru: false },
    CompoundSpec { text: "恰当", direct: None, unmapped_ru: false },
    CompoundSpec { text: "非常", direct: None, unmapped_ru: false },
    CompoundSpec { text: "常态", direct: None, unmapped_ru: false },
    CompoundSpec { text: "常规", direct: None, unmapped_ru: false },
    CompoundSpec { text: "正常", direct: None, unmapped_ru: false },
    CompoundSpec { text: "日常", direct: None, unmapped_ru: false },
    CompoundSpec { text: "定义", direct: None, unmapped_ru: false },
    CompoundSpec { text: "定理", direct: None, unmapped_ru: false },
    CompoundSpec { text: "定证", direct: Some(("定", SyntacticSlot::DomainOp)), unmapped_ru: false },
    CompoundSpec { text: "化简", direct: Some(("化", SyntacticSlot::TacticHead)), unmapped_ru: false },
    CompoundSpec { text: "反证", direct: Some(("反", SyntacticSlot::TacticHead)), unmapped_ru: false },
    CompoundSpec { text: "应用", direct: None, unmapped_ru: false },
    CompoundSpec { text: "作用", direct: None, unmapped_ru: false },
    CompoundSpec { text: "利用", direct: None, unmapped_ru: false },
    CompoundSpec { text: "使用", direct: None, unmapped_ru: false },
    CompoundSpec { text: "引用", direct: None, unmapped_ru: false },
    CompoundSpec { text: "引入", direct: Some(("引", SyntacticSlot::TacticHead)), unmapped_ru: false },
    CompoundSpec { text: "反观", direct: None, unmapped_ru: false },
    CompoundSpec { text: "反映", direct: None, unmapped_ru: false },
    CompoundSpec { text: "反对", direct: None, unmapped_ru: false },
    CompoundSpec { text: "归图", direct: None, unmapped_ru: false },
    CompoundSpec { text: "待证", direct: None, unmapped_ru: false },
    CompoundSpec { text: "域桩", direct: None, unmapped_ru: false },
    CompoundSpec { text: "对称", direct: None, unmapped_ru: false },
    CompoundSpec { text: "传递", direct: None, unmapped_ru: false },
    CompoundSpec { text: "证有", direct: None, unmapped_ru: false },
    CompoundSpec { text: "边界", direct: None, unmapped_ru: false },
    CompoundSpec { text: "越界", direct: Some(("界", SyntacticSlot::CarrierNoun)), unmapped_ru: false },
    CompoundSpec { text: "不盲", direct: None, unmapped_ru: false },
];

#[derive(Clone, Debug)]
enum ScanAtom {
    Word { text: String },
    Punct { ch: char },
    Bracket { content: String, pos: usize },
    Compound { spec: &'static CompoundSpec, pos: usize },
    AtlasGlyph { glyph: &'static str, pos: usize },
}

fn scan_clause_atoms(norm: &str) -> Vec<ScanAtom> {
    let mut atoms = Vec::new();
    let mut i = 0;
    while i < norm.len() {
        let rest = &norm[i..];
        let ch = rest.chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if ch == '[' || ch == '［' {
            let start = i + ch.len_utf8();
            let close = if ch == '[' { ']' } else { '］' };
            if let Some(off) = norm[start..].find(close) {
                atoms.push(ScanAtom::Bracket {
                    content: String::from(norm[start..start + off].trim()),
                    pos: i,
                });
                i = start + off + close.len_utf8();
                continue;
            }
        }
        if is_clause_punct(ch) {
            atoms.push(ScanAtom::Punct { ch });
            i += ch.len_utf8();
            continue;
        }
        // Longest compound match
        if let Some(spec) = COMPOUND_SPECS.iter().find(|c| rest.starts_with(c.text)) {
            atoms.push(ScanAtom::Compound { spec, pos: i });
            i += spec.text.len();
            continue;
        }
        if is_atlas_glyph_char(ch) {
            let g_len = ch.len_utf8();
            let g_str = GLYPH_POLICIES
                .iter()
                .find(|p| p.glyph == &rest[..g_len])
                .map(|p| p.glyph)
                .unwrap();
            atoms.push(ScanAtom::AtlasGlyph { glyph: g_str, pos: i });
            i += g_len;
            continue;
        }
        // Non-atlas word run (stops before whitespace, punct, bracket, compound, or atlas glyph)
        let start = i;
        if is_han(ch) {
            i += ch.len_utf8();
            while i < norm.len() {
                let r = &norm[i..];
                let c = r.chars().next().unwrap();
                if c.is_whitespace()
                    || is_clause_punct(c)
                    || !is_han(c)
                    || is_atlas_glyph_char(c)
                    || COMPOUND_SPECS.iter().any(|sp| r.starts_with(sp.text))
                {
                    break;
                }
                i += c.len_utf8();
            }
        } else {
            i += ch.len_utf8();
            while i < norm.len() {
                let c = norm[i..].chars().next().unwrap();
                if c.is_whitespace() || is_clause_punct(c) || is_han(c) {
                    break;
                }
                i += c.len_utf8();
            }
        }
        atoms.push(ScanAtom::Word {
            text: String::from(&norm[start..i]),
        });
    }
    atoms
}

fn has_following_clause_kw(atoms: &[ScanAtom], idx: usize, kw: &str) -> bool {
    for a in &atoms[idx + 1..] {
        match a {
            ScanAtom::AtlasGlyph { glyph, .. } if *glyph == kw => return true,
            ScanAtom::Punct { ch, .. } if matches!(ch, '。' | ';' | '；') => return false,
            _ => {}
        }
    }
    false
}

fn is_nominal_or_expr_atom(a: Option<&ScanAtom>) -> bool {
    matches!(
        a,
        Some(
            ScanAtom::Word { .. }
                | ScanAtom::Compound { .. }
                | ScanAtom::Bracket { .. }
                | ScanAtom::AtlasGlyph {
                    glyph: "生" | "观" | "度" | "量" | "节" | "衡" | "界" | "化" | "行" | "常" | "用" | "故",
                    ..
                }
        )
    )
}

fn prev_bracket_register(atoms: &[ScanAtom], idx: usize) -> Option<&str> {
    if idx == 0 {
        return None;
    }
    if let Some(ScanAtom::Bracket { content, .. }) = atoms.get(idx - 1) {
        return Some(content.as_str());
    }
    None
}

fn active_s3_context(atoms: &[ScanAtom], idx: usize) -> bool {
    for a in &atoms[..=idx] {
        match a {
            ScanAtom::Bracket { content, .. } if matches!(content.as_str(), "S3" | "愿" | "应") => {
                return true;
            }
            ScanAtom::Word { text, .. } if matches!(text.as_str(), "向" | "应" | "愿" | "护") => {
                return true;
            }
            ScanAtom::Compound { spec, .. } if spec.text == "向生" || spec.text == "生生" => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn active_s2_context(atoms: &[ScanAtom], idx: usize) -> bool {
    for a in &atoms[..=idx] {
        match a {
            ScanAtom::Bracket { content, .. } if matches!(content.as_str(), "S2" | "用") => {
                return true;
            }
            ScanAtom::Word { text, .. } if text.contains("实测") || text == "▷" => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn active_u_context(atoms: &[ScanAtom], idx: usize) -> bool {
    for a in &atoms[..=idx] {
        match a {
            ScanAtom::Bracket { content, .. } if matches!(content.as_str(), "U" | "读") => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn infer_slot_for_glyph(atoms: &[ScanAtom], idx: usize, glyph: &str) -> Option<SyntacticSlot> {
    let prev = if idx > 0 { atoms.get(idx - 1) } else { None };
    let next = atoms.get(idx + 1);
    let at_clause_start = idx == 0
        || matches!(
            prev,
            Some(ScanAtom::Punct { ch, .. }) if matches!(ch, ',' | '，' | '、' | '。' | ';' | '；' | ':' | '：')
        );

    match glyph {
        "如" => {
            if matches!(next, Some(ScanAtom::Bracket { .. })) {
                return Some(SyntacticSlot::RelPred);
            }
            if at_clause_start && has_following_clause_kw(atoms, idx, "则") {
                return Some(SyntacticSlot::CondHead);
            }
            // `案例甚众，如古松、飞鸟`
            if matches!(prev, Some(ScanAtom::Punct { ch: '，' | ',', .. }))
                && !has_following_clause_kw(atoms, idx, "则")
                && matches!(next, Some(ScanAtom::Word { .. }))
            {
                return Some(SyntacticSlot::ExemplarHead);
            }
            // `表如其里` (`X 如 其 Y` / `X 如 Y` between two noun expressions, not bare `如`)
            if is_nominal_or_expr_atom(prev)
                && is_nominal_or_expr_atom(next)
                && !has_following_clause_kw(atoms, idx, "则")
            {
                return Some(SyntacticSlot::RelPred);
            }
            // Bare / unframed `如` -> Rule 2 `?op_如`
            None
        }
        "以" => {
            if at_clause_start || matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "不") {
                if has_following_clause_kw(atoms, idx, "为") && !has_following_clause_kw(atoms, idx, "观") {
                    Some(SyntacticSlot::ActionVerb)
                } else {
                    Some(SyntacticSlot::BearerSlot)
                }
            } else if is_nominal_or_expr_atom(prev) && is_nominal_or_expr_atom(next) {
                Some(SyntacticSlot::ClauseJoin)
            } else {
                Some(SyntacticSlot::BearerSlot)
            }
        }
        "为" => {
            if matches!(prev, Some(ScanAtom::AtlasGlyph { glyph: "化", .. })) {
                Some(SyntacticSlot::TransformTarget)
            } else if matches!(prev, Some(ScanAtom::AtlasGlyph { glyph: "所", .. })) {
                Some(SyntacticSlot::ActionVerb)
            } else if is_nominal_or_expr_atom(prev) && is_nominal_or_expr_atom(next) {
                if has_following_clause_kw(atoms, idx, "则") {
                    Some(SyntacticSlot::RelPred)
                } else {
                    Some(SyntacticSlot::TypeAnn)
                }
            } else {
                Some(SyntacticSlot::TypeAnn)
            }
        }
        "之" => {
            if matches!(next, None | Some(ScanAtom::Punct { .. }))
                || matches!(next, Some(ScanAtom::AtlasGlyph { glyph: "而" | "则" | "乃" | "故", .. }))
            {
                Some(SyntacticSlot::AnaphorObj)
            } else if is_nominal_or_expr_atom(prev) {
                Some(SyntacticSlot::ProjField)
            } else {
                Some(SyntacticSlot::TypeAnn)
            }
        }
        "而" => {
            if matches!(next, Some(ScanAtom::AtlasGlyph { glyph: "观" | "行" | "定", .. }))
                && matches!(prev, Some(ScanAtom::Compound { .. } | ScanAtom::Word { .. }))
            {
                Some(SyntacticSlot::AdverbMod)
            } else if is_nominal_or_expr_atom(prev) || idx > 0 {
                Some(SyntacticSlot::ClauseJoin)
            } else {
                None
            }
        }
        "所" => Some(SyntacticSlot::SubjPredNom),
        "者" => Some(SyntacticSlot::SubjPredNom),
        "于" => {
            if matches!(prev, Some(ScanAtom::Word { text, .. }) if text.ends_with('精') || text.ends_with('大') || text.ends_with('小')) {
                Some(SyntacticSlot::RelPred)
            } else {
                Some(SyntacticSlot::BearerSlot)
            }
        }
        "自" => {
            if at_clause_start && is_nominal_or_expr_atom(next) {
                Some(SyntacticSlot::BearerSlot)
            } else if matches!(next, Some(ScanAtom::Punct { .. }) | None)
                || matches!(prev, Some(ScanAtom::Punct { .. }))
            {
                Some(SyntacticSlot::AdverbMod)
            } else {
                Some(SyntacticSlot::ReflexiveSource)
            }
        }
        "则" | "乃" | "故" => Some(SyntacticSlot::ClauseJoin),
        "即" => {
            if is_nominal_or_expr_atom(prev)
                && is_nominal_or_expr_atom(next)
                && !at_clause_start
                && atoms.len() <= 4
            {
                Some(SyntacticSlot::TypeAnn)
            } else {
                Some(SyntacticSlot::ClauseJoin)
            }
        }
        "生" => {
            if active_s3_context(atoms, idx) || matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "〔") {
                Some(SyntacticSlot::NormativeHead)
            } else if matches!(prev, Some(ScanAtom::AtlasGlyph { glyph: "之", .. })) {
                Some(SyntacticSlot::CarrierNoun)
            } else {
                Some(SyntacticSlot::ActionVerb)
            }
        }
        "定" => {
            if at_clause_start && is_nominal_or_expr_atom(next) && has_following_clause_kw(atoms, idx, "为") {
                Some(SyntacticSlot::DeclHead)
            } else if matches!(prev, Some(ScanAtom::AtlasGlyph { glyph: "为", .. })) {
                Some(SyntacticSlot::DomainOp)
            } else {
                Some(SyntacticSlot::ActionVerb)
            }
        }
        "观" => {
            if active_s2_context(atoms, idx)
                || matches!(prev, Some(ScanAtom::Bracket { .. }))
            {
                Some(SyntacticSlot::DomainOp)
            } else if matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "换") {
                Some(SyntacticSlot::CarrierNoun)
            } else {
                Some(SyntacticSlot::ActionVerb)
            }
        }
        "度" => {
            if active_s2_context(atoms, idx) {
                Some(SyntacticSlot::DomainOp)
            } else if at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "量" => {
            if at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "节" => {
            if at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "衡" => {
            if at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else if matches!(prev, Some(ScanAtom::Word { text, .. }) if text.contains("律")) {
                Some(SyntacticSlot::DomainOp)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "界" => {
            if at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "化" => {
            if matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "证") {
                Some(SyntacticSlot::TacticHead)
            } else if matches!(prev, Some(ScanAtom::AtlasGlyph { glyph: "之", .. })) {
                Some(SyntacticSlot::CarrierNoun)
            } else {
                Some(SyntacticSlot::ActionVerb)
            }
        }
        "行" => {
            if active_s2_context(atoms, idx) || at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "当" => {
            if matches!(prev_bracket_register(atoms, idx), Some("S3" | "愿" | "应"))
                || active_s3_context(atoms, idx)
            {
                Some(SyntacticSlot::NormativeHead)
            } else if at_clause_start
                && atoms[idx + 1..]
                    .iter()
                    .any(|a| matches!(a, ScanAtom::Word { text, .. } if text.contains('时')))
            {
                Some(SyntacticSlot::CondHead)
            } else {
                // Unframed `当` in AdverbMod -> triggers MetaFork (S1 vs S3)
                Some(SyntacticSlot::AdverbMod)
            }
        }
        "常" => {
            if matches!(prev_bracket_register(atoms, idx), Some("S3" | "愿" | "应"))
                || active_s3_context(atoms, idx)
            {
                Some(SyntacticSlot::NormativeHead)
            } else if matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "守")
                && !matches!(next, Some(ScanAtom::Word { text, .. }) if text.starts_with('道') || text.starts_with('理'))
            {
                Some(SyntacticSlot::CarrierNoun)
            } else {
                // Unframed `常` in AdverbMod -> triggers MetaFork (S1 vs S3)
                Some(SyntacticSlot::AdverbMod)
            }
        }
        "用" => {
            if matches!(next, Some(ScanAtom::Word { text, .. }) if text == "▷")
                || matches!(prev_bracket_register(atoms, idx), Some("S2" | "用"))
                || matches!(prev, Some(ScanAtom::Bracket { content, .. }) if content == "用")
            {
                Some(SyntacticSlot::RegisterTag)
            } else if at_clause_start {
                Some(SyntacticSlot::ActionVerb)
            } else {
                Some(SyntacticSlot::CarrierNoun)
            }
        }
        "引" => {
            if active_u_context(atoms, idx) {
                Some(SyntacticSlot::RegisterTag)
            } else if matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "证") {
                Some(SyntacticSlot::TacticHead)
            } else if at_clause_start {
                Some(SyntacticSlot::DeclHead)
            } else {
                Some(SyntacticSlot::ActionVerb)
            }
        }
        "反" => {
            if matches!(prev, Some(ScanAtom::Word { text, .. }) if text == "证") || at_clause_start {
                Some(SyntacticSlot::TacticHead)
            } else {
                Some(SyntacticSlot::ActionVerb)
            }
        }
        _ => None,
    }
}

/// Deterministic Classical Chinese / Classical Wen clause analyzer.
/// Returns resolved operator tokens, `MetaFork`/`UnmappedYet` (`?op_如`), FW2 taint summary,
/// and a `FiberUnit` inspected by `SealGate`.
pub fn analyze_classical_clause(text: &str) -> ClauseAnalysis {
    let norm = normalize_text_no_ru(text);
    let atoms = scan_clause_atoms(&norm);

    let mut tokens = Vec::new();
    let mut resolved_operators = Vec::new();
    let mut meta_forks = Vec::new();
    let mut unmapped_loci = Vec::new();
    let mut compounds_preserved = Vec::new();
    let mut unmapped_tokens = Vec::new();
    let mut telescope = DebtTelescope::new();

    let mut has_s2 = false;
    let mut has_s3 = false;
    let mut has_u = false;
    let mut forbid_lean_anchors = false;
    let mut mode = FiberMode::Li(0);
    let mut mode_isolation_error: Option<String> = None;

    // Track explicit register brackets `[S2]`/`[用]`/`[S3]`/`[愿]`/`[U]`/`[读]`
    for a in &atoms {
        if let ScanAtom::Bracket { content, pos } = a {
            match content.as_str() {
                "S2" | "用" => {
                    has_s2 = true;
                    if let Ok(m) = mode.join(FiberMode::Yan) {
                        mode = m;
                    } else if mode_isolation_error.is_none() {
                        mode_isolation_error = Some(String::from("E-WALL3-DU-ISOLATED"));
                    }
                }
                "S3" | "愿" | "应" => {
                    has_s3 = true;
                    forbid_lean_anchors = true;
                    if let Ok(m) = mode.join(FiberMode::Yuan) {
                        mode = m;
                    } else if mode_isolation_error.is_none() {
                        mode_isolation_error = Some(String::from("E-WALL3-DU-ISOLATED"));
                    }
                }
                "U" | "读" => {
                    has_u = true;
                    forbid_lean_anchors = true;
                    if tokens.is_empty() && !has_s2 && !has_s3 {
                        mode = FiberMode::Du;
                    } else if !matches!(mode, FiberMode::Du) && mode_isolation_error.is_none() {
                        mode_isolation_error = Some(String::from("E-WALL3-DU-ISOLATED"));
                        mode = FiberMode::Du;
                    }
                    let res = resolve_glyph_in_slot("引", SyntacticSlot::RegisterTag);
                    if let SlotResolution::Resolved(e) = res {
                        resolved_operators.push(e);
                        tokens.push(SlotTokenDispatch {
                            glyph: String::from("引"),
                            byte_offset: *pos,
                            slot: Some(SyntacticSlot::RegisterTag),
                            resolution: res,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    for (idx, atom) in atoms.iter().enumerate() {
        match atom {
            ScanAtom::Compound { spec, pos } => {
                compounds_preserved.push(String::from(spec.text));
                if spec.unmapped_ru {
                    let res = resolve_glyph_opt("如", None);
                    if let SlotResolution::UnmappedYet { ref locus, .. } = res {
                        if !unmapped_loci.contains(locus) {
                            unmapped_loci.push(locus.clone());
                        }
                        if !unmapped_tokens.iter().any(|t| t == "如") {
                            unmapped_tokens.push(String::from("如"));
                        }
                        let _ = telescope.push_debt(DebtSlot {
                            slot: locus.clone(),
                            kind: String::from("unmapped_yet"),
                            ty_expr: String::from("命"),
                            mode: FiberMode::Li(0),
                            depends_on: Vec::new(),
                            requires_probe: true,
                            auto_pi_close: false,
                            resolved_by: None,
                            constraint: format!("Rule 2 unmapped compound '{}'", spec.text),
                        });
                    }
                    tokens.push(SlotTokenDispatch {
                        glyph: String::from("如"),
                        byte_offset: *pos,
                        slot: None,
                        resolution: res,
                    });
                } else if let Some((g, slot)) = spec.direct {
                    let res = resolve_glyph_in_slot(g, slot);
                    if let SlotResolution::Resolved(e) = res {
                        resolved_operators.push(e);
                        match e.stratum {
                            Stratum::S2 => has_s2 = true,
                            Stratum::S3 => {
                                has_s3 = true;
                                forbid_lean_anchors = true;
                            }
                            Stratum::U => {
                                has_u = true;
                                forbid_lean_anchors = true;
                            }
                            Stratum::S1 => {}
                        }
                        let tok_mode = FiberMode::from_stratum(e.stratum, 0);
                        match mode.join(tok_mode) {
                            Ok(m) => mode = m,
                            Err(FiberError::ModeIsolation(msg)) => {
                                if mode_isolation_error.is_none() {
                                    mode_isolation_error = Some(msg);
                                }
                                mode = FiberMode::Du;
                            }
                            Err(_) => {}
                        }
                    }
                    tokens.push(SlotTokenDispatch {
                        glyph: String::from(g),
                        byte_offset: *pos,
                        slot: Some(slot),
                        resolution: res,
                    });
                }
            }
            ScanAtom::AtlasGlyph { glyph, pos } => {
                // Skip emitting duplicate `引` if `[U]` already emitted it right before `引`.
                if *glyph == "引" && matches!(prev_bracket_register(&atoms, idx), Some("U" | "读")) {
                    continue;
                }
                let slot = infer_slot_for_glyph(&atoms, idx, glyph);
                let res = resolve_glyph_opt(glyph, slot);
                match &res {
                    SlotResolution::Resolved(e) => {
                        resolved_operators.push(*e);
                        match e.stratum {
                            Stratum::S2 => has_s2 = true,
                            Stratum::S3 => {
                                has_s3 = true;
                                forbid_lean_anchors = true;
                            }
                            Stratum::U => {
                                has_u = true;
                                forbid_lean_anchors = true;
                            }
                            Stratum::S1 => {}
                        }
                        let tok_mode = FiberMode::from_stratum(e.stratum, 0);
                        if tokens.is_empty() && !has_s2 && !has_s3 && !has_u {
                            mode = tok_mode;
                        } else {
                            match mode.join(tok_mode) {
                                Ok(m) => mode = m,
                                Err(FiberError::ModeIsolation(msg)) => {
                                    if mode_isolation_error.is_none() {
                                        mode_isolation_error = Some(msg);
                                    }
                                    mode = FiberMode::Du;
                                }
                                Err(_) => {}
                            }
                        }
                    }
                    SlotResolution::MetaFork {
                        candidates, locus, ..
                    } => {
                        let cands: Vec<&str> = candidates.iter().map(|c| c.sense_id).collect();
                        let fork_label = format!(
                            "{}@{}:⟨{}⟩",
                            glyph,
                            slot.map_or("bare", SyntacticSlot::as_str),
                            cands.join("∥")
                        );
                        if !meta_forks.contains(&fork_label) {
                            meta_forks.push(fork_label.clone());
                        }
                        if candidates.iter().any(|c| c.forbid_lean_anchors) {
                            forbid_lean_anchors = true;
                        }
                        let _ = telescope.push_debt(DebtSlot {
                            slot: locus.clone(),
                            kind: String::from("polysemy_meta_fork"),
                            ty_expr: String::from("命"),
                            mode: FiberMode::Li(0),
                            depends_on: Vec::new(),
                            requires_probe: true,
                            auto_pi_close: false,
                            resolved_by: None,
                            constraint: format!("MetaFork {} requires disambiguation probe", fork_label),
                        });
                    }
                    SlotResolution::UnmappedYet { locus, .. } => {
                        if !unmapped_loci.contains(locus) {
                            unmapped_loci.push(locus.clone());
                        }
                        if !unmapped_tokens.iter().any(|t| t == glyph) {
                            unmapped_tokens.push(String::from(*glyph));
                        }
                        let _ = telescope.push_debt(DebtSlot {
                            slot: locus.clone(),
                            kind: String::from("unmapped_yet"),
                            ty_expr: String::from("命"),
                            mode: FiberMode::Li(0),
                            depends_on: Vec::new(),
                            requires_probe: true,
                            auto_pi_close: false,
                            resolved_by: None,
                            constraint: format!("Rule 2 unmapped glyph '{}'", glyph),
                        });
                    }
                }
                tokens.push(SlotTokenDispatch {
                    glyph: String::from(*glyph),
                    byte_offset: *pos,
                    slot,
                    resolution: res,
                });
            }
            _ => {}
        }
    }

    let final_stratum = if mode_isolation_error.is_some() || has_u {
        Stratum::U
    } else if has_s3 {
        Stratum::S3
    } else if has_s2 {
        Stratum::S2
    } else {
        Stratum::S1
    };

    let fiber_kind = if mode_isolation_error.is_some() {
        StaticFiberKind::EmptyV
    } else if !unmapped_loci.is_empty() || !meta_forks.is_empty() {
        StaticFiberKind::QueV
    } else if has_s2 {
        StaticFiberKind::LueV
    } else {
        StaticFiberKind::DingV
    };

    let fiber_ir = FiberUnit {
        unit_id: String::from("slot_clause"),
        mode,
        epistemic: fiber_kind.to_epistemic(),
        fiber_kind,
        quote_level: None,
        ambient_level: Some(0),
        unmapped_tokens,
        lue_guards: Vec::new(),
        retired_steps: Vec::new(),
        telescope,
        meta_forks: meta_forks.clone(),
        has_s2_provenance: has_s2,
        auto_pi_close: false,
        formal_s1_schema: None,
    };

    let (verdict, seal_code) = if mode_isolation_error.is_some() {
        ("REFUSED", "E-WALL3-DU-ISOLATED")
    } else {
        match SealGate::new(fiber_ir.clone()).inspect() {
            crate::fiber_ir::GateCheck::Sealable { .. } => ("SEALABLE_S1", "OK"),
            crate::fiber_ir::GateCheck::NeedsProbe { code, .. } => ("NEEDS_PROBE", code),
            crate::fiber_ir::GateCheck::Refused { code, .. } => ("REFUSED", code),
        }
    };

    ClauseAnalysis {
        text: String::from(text),
        verdict,
        seal_code,
        tokens,
        resolved_operators,
        meta_forks,
        unmapped_loci,
        compounds_preserved,
        fw2_taint: Fw2TaintSummary {
            stratum: final_stratum,
            has_s2,
            has_s3,
            has_u,
            forbid_lean_anchors,
            isolated_u: has_u && !has_s2 && !has_s3 && mode_isolation_error.is_none(),
            mode_isolation_error,
        },
        fiber_ir,
    }
}

/// Desugar WENLI5 Classical Wen syntax (`如 P 则 Q`, `甲 如[p] 乙`, `如证 w 曰 pf`,
/// `x 之 f`, `有 (x : A), B`) into `daoli-goal`-compatible canonical syntax, while preserving
/// comments, strings, `「...」`/`『...』`/`«...»` spans, bare `如` holes, and `X之Y` identifiers.
pub fn desugar_classical_wen(source: &str) -> String {
    use crate::surface::{tokenize, Kw, Sym, TokKind};

    let Ok(toks) = tokenize(source) else {
        return String::from(source);
    };
    if toks.len() <= 1 {
        return String::from(source);
    }

    // Collect raw source byte spans that correspond to tokens vs trivia.
    // Whenever a WENLI5 construct is not present, return source verbatim.
    let mut out = String::with_capacity(source.len() + 32);
    let n = toks.len().saturating_sub(1); // exclude Eof
    let mut idx = 0usize;
    let mut cursor = 0usize;

    let tok_end = |ti: usize| -> usize {
        if ti + 1 < toks.len() {
            toks[ti + 1].pos
        } else {
            source.len()
        }
    };

    let copy_trivia_up_to = |target: usize, out: &mut String, cur: &mut usize| {
        if target > *cur && target <= source.len() {
            out.push_str(&source[*cur..target]);
            *cur = target;
        }
    };

    // Helper: compute exact token text slice (excluding trailing whitespace/comments)
    let raw_tok_slice = |ti: usize| -> &str {
        let start = toks[ti].pos;
        let lim = tok_end(ti);
        let mut end = start;
        match &toks[ti].kind {
            TokKind::Sym(Sym::LParen | Sym::RParen | Sym::LBrace | Sym::RBrace | Sym::LBracket | Sym::RBracket | Sym::LAngle | Sym::RAngle | Sym::Colon | Sym::Comma | Sym::Dunhao | Sym::Period | Sym::Semi | Sym::Iff | Sym::And | Sym::Or | Sym::Not | Sym::Eq | Sym::Neq | Sym::Turnstile | Sym::Pipe | Sym::Bullet | Sym::Times | Sym::At | Sym::Dot | Sym::Question | Sym::Underscore | Sym::Plus) => {
                if let Some(c) = source[start..lim].chars().next() {
                    end = start + c.len_utf8();
                }
            }
            _ => {
                end = source[start..lim].trim_end().len() + start;
            }
        }
        &source[start..end]
    };

    while idx < n {
        let pos = toks[idx].pos;
        copy_trivia_up_to(pos, &mut out, &mut cursor);

        // 1. `如 P 则 Q` (CondHead): standalone `如` followed at depth 0 by `则` before delimiter
        if matches!(&toks[idx].kind, TokKind::Ident(s) if s == "如") {
            let mut d = 0usize;
            let mut has_then = false;
            let mut scan = idx + 1;
            while scan < n {
                match &toks[scan].kind {
                    TokKind::Sym(Sym::LParen | Sym::LBrace | Sym::LBracket | Sym::LAngle | Sym::DotLBrace | Sym::AtLBrace) => d += 1,
                    TokKind::Sym(Sym::RParen | Sym::RBrace | Sym::RBracket | Sym::RAngle) => {
                        if d == 0 {
                            break;
                        }
                        d -= 1;
                    }
                    TokKind::Kw(Kw::Then) if d == 0 => {
                        has_then = true;
                        break;
                    }
                    TokKind::Sym(Sym::Semi | Sym::Period | Sym::ColonEq) | TokKind::Kw(Kw::Where | Kw::By) if d == 0 => {
                        break;
                    }
                    _ => {}
                }
                scan += 1;
            }
            if has_then {
                out.push_str("若");
                cursor = pos + "如".len();
                idx += 1;
                continue;
            }
        }

        // 2. `甲 如[p] 乙` (RelPred): `<atom> 如 [ <proj> ] <atom>`
        let lhs_span_end_idx = if matches!(&toks[idx].kind, TokKind::Sym(Sym::LParen)) {
            let mut d = 1usize;
            let mut j = idx + 1;
            while j < n && d > 0 {
                match &toks[j].kind {
                    TokKind::Sym(Sym::LParen) => d += 1,
                    TokKind::Sym(Sym::RParen) => d -= 1,
                    _ => {}
                }
                if d == 0 {
                    break;
                }
                j += 1;
            }
            if d == 0 { Some(j) } else { None }
        } else if matches!(&toks[idx].kind, TokKind::Ident(_) | TokKind::Quoted(_) | TokKind::Num(_)) {
            Some(idx)
        } else {
            None
        };
        if let Some(lhs_end_idx) = lhs_span_end_idx {
            if lhs_end_idx + 3 < n
                && matches!(&toks[lhs_end_idx + 1].kind, TokKind::Ident(s) if s == "如")
                && matches!(&toks[lhs_end_idx + 2].kind, TokKind::Sym(Sym::LBracket))
            {
                let mut d = 1usize;
                let mut close_idx = lhs_end_idx + 3;
                while close_idx < n && d > 0 {
                    match &toks[close_idx].kind {
                        TokKind::Sym(Sym::LBracket) => d += 1,
                        TokKind::Sym(Sym::RBracket) => d -= 1,
                        _ => {}
                    }
                    if d == 0 {
                        break;
                    }
                    close_idx += 1;
                }
                if d == 0 && close_idx + 1 < n {
                    let rhs_start_idx = close_idx + 1;
                    let rhs_end_idx_opt = if matches!(&toks[rhs_start_idx].kind, TokKind::Sym(Sym::LParen)) {
                        let mut rd = 1usize;
                        let mut rj = rhs_start_idx + 1;
                        while rj < n && rd > 0 {
                            match &toks[rj].kind {
                                TokKind::Sym(Sym::LParen) => rd += 1,
                                TokKind::Sym(Sym::RParen) => rd -= 1,
                                _ => {}
                            }
                            if rd == 0 {
                                break;
                            }
                            rj += 1;
                        }
                        if rd == 0 { Some(rj) } else { None }
                    } else {
                        Some(rhs_start_idx)
                    };
                    if let Some(rhs_end_idx) = rhs_end_idx_opt {
                        let lhs_end_pos = toks[lhs_end_idx].pos + raw_tok_slice(lhs_end_idx).trim_end().len();
                        let lhs_str = desugar_classical_wen(source[pos..lhs_end_pos].trim());
                        let proj_start = toks[lhs_end_idx + 3].pos;
                        let proj_end = toks[close_idx].pos;
                        let proj_str = desugar_classical_wen(source[proj_start..proj_end].trim());
                        let rhs_start_pos = toks[rhs_start_idx].pos;
                        let rhs_end_pos = toks[rhs_end_idx].pos + raw_tok_slice(rhs_end_idx).trim_end().len();
                        let rhs_str = desugar_classical_wen(source[rhs_start_pos..rhs_end_pos].trim());
                        out.push_str(&format!(
                            "(({}) ({})) = (({}) ({}))",
                            proj_str, lhs_str, proj_str, rhs_str
                        ));
                        cursor = rhs_end_pos;
                        idx = rhs_end_idx + 1;
                        continue;
                    }
                }
            }
        }

        // 3. `x 之 f` (ProjField): `<expr_atom> 之 <ident>` -> `.f`
        if matches!(&toks[idx].kind, TokKind::Ident(s) if s == "之")
            && idx > 0
            && idx + 1 < n
            && matches!(&toks[idx + 1].kind, TokKind::Ident(_) | TokKind::Quoted(_))
        {
            // Remove trailing whitespace emitted before `之` so `x .f` becomes `x.f`
            while out.ends_with(' ') {
                out.pop();
            }
            out.push('.');
            cursor = pos + "之".len();
            // Also skip whitespace between `之` and `f`
            let next_pos = toks[idx + 1].pos;
            if next_pos > cursor {
                cursor = next_pos;
            }
            idx += 1;
            continue;
        }

        // 4. `有 (x : A), B` -> `Exists (fun (x : A) => B)`
        if matches!(&toks[idx].kind, TokKind::Ident(s) if s == "有") && idx + 1 < n {
            // Find matching `,` at binder depth 0
            let mut b_idx = idx + 1;
            let mut paren_d = 0usize;
            let mut comma_idx = None;
            while b_idx < n {
                match &toks[b_idx].kind {
                    TokKind::Sym(Sym::LParen | Sym::LBrace) => paren_d += 1,
                    TokKind::Sym(Sym::RParen | Sym::RBrace) => {
                        if paren_d == 0 {
                            break;
                        }
                        paren_d -= 1;
                    }
                    TokKind::Sym(Sym::Comma) if paren_d == 0 => {
                        comma_idx = Some(b_idx);
                        break;
                    }
                    TokKind::Sym(Sym::Semi | Sym::Period | Sym::ColonEq) | TokKind::Kw(Kw::By | Kw::Where) if paren_d == 0 => {
                        break;
                    }
                    _ => {}
                }
                b_idx += 1;
            }
            if let Some(ci) = comma_idx {
                let binders_raw = source[toks[idx + 1].pos..toks[ci].pos].trim();
                // Emit `(Exists (fun <binders> => <body>))` up to the end of the body expression?
                // Even simpler: wrap just `Exists (fun <binders> => ` and find end of body at current delimiter depth!
                let mut body_d = 0usize;
                let mut end_idx = ci + 1;
                while end_idx < n {
                    match &toks[end_idx].kind {
                        TokKind::Sym(Sym::LParen | Sym::LBrace | Sym::LBracket | Sym::LAngle) => body_d += 1,
                        TokKind::Sym(Sym::RParen | Sym::RBrace | Sym::RBracket | Sym::RAngle) => {
                            if body_d == 0 {
                                break;
                            }
                            body_d -= 1;
                        }
                        TokKind::Sym(Sym::Semi | Sym::Period | Sym::ColonEq) | TokKind::Kw(Kw::By | Kw::Where) if body_d == 0 => {
                            break;
                        }
                        _ => {}
                    }
                    end_idx += 1;
                }
                if end_idx > ci + 1 {
                    let binders_wrapped = if binders_raw.starts_with('(') || binders_raw.starts_with('{') {
                        desugar_classical_wen(binders_raw)
                    } else {
                        format!("({})", desugar_classical_wen(binders_raw))
                    };
                    let body_start = toks[ci + 1].pos;
                    let body_raw = source[body_start..toks[end_idx].pos].trim_end();
                    let body_end = body_start + body_raw.len();
                    let desugared_body = desugar_classical_wen(body_raw);
                    out.push_str(&format!(
                        "(Exists (fun {} => {}))",
                        binders_wrapped, desugared_body
                    ));
                    cursor = body_end;
                    idx = end_idx;
                    continue;
                }
            }
        }

        // 5. `如证 w 曰 pf` -> `⟨w, pf⟩`
        if matches!(&toks[idx].kind, TokKind::Ident(s) if s == "如证") && idx + 3 < n {
            let mut w_idx = idx + 1;
            let mut d = 0usize;
            let mut where_idx = None;
            while w_idx < n {
                match &toks[w_idx].kind {
                    TokKind::Sym(Sym::LParen | Sym::LBrace | Sym::LBracket | Sym::LAngle) => d += 1,
                    TokKind::Sym(Sym::RParen | Sym::RBrace | Sym::RBracket | Sym::RAngle) => {
                        if d == 0 {
                            break;
                        }
                        d -= 1;
                    }
                    TokKind::Kw(Kw::Where) if d == 0 => {
                        where_idx = Some(w_idx);
                        break;
                    }
                    TokKind::Sym(Sym::Semi | Sym::Period) if d == 0 => break,
                    _ => {}
                }
                w_idx += 1;
            }
            if let Some(wi) = where_idx {
                let mut pf_d = 0usize;
                let mut pf_end_idx = wi + 1;
                while pf_end_idx < n {
                    match &toks[pf_end_idx].kind {
                        TokKind::Sym(Sym::LParen | Sym::LBrace | Sym::LBracket | Sym::LAngle) => pf_d += 1,
                        TokKind::Sym(Sym::RParen | Sym::RBrace | Sym::RBracket | Sym::RAngle) => {
                            if pf_d == 0 {
                                break;
                            }
                            pf_d -= 1;
                        }
                        TokKind::Sym(Sym::Semi | Sym::Period) if pf_d == 0 => break,
                        _ => {}
                    }
                    pf_end_idx += 1;
                }
                if wi > idx + 1 && pf_end_idx > wi + 1 {
                    let w_raw = desugar_classical_wen(source[toks[idx + 1].pos..toks[wi].pos].trim());
                    let pf_start = toks[wi + 1].pos;
                    let pf_raw_slice = source[pf_start..toks[pf_end_idx].pos].trim_end();
                    let pf_end = pf_start + pf_raw_slice.len();
                    let pf_raw = desugar_classical_wen(pf_raw_slice);
                    out.push_str(&format!("⟨{}, {}⟩", w_raw, pf_raw));
                    cursor = pf_end;
                    idx = pf_end_idx;
                    continue;
                }
            }
        }

        idx += 1;
    }

    if cursor < source.len() {
        out.push_str(&source[cursor..]);
    }
    out
}
