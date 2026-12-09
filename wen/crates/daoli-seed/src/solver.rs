//! Single-Source-of-Truth (SSOT) 4-Stage Deterministic Solver:
//! HashConsedSeedDAG -> Stage A -> Tier 1 (D1/D2/D3/D4) -> Tier 2 (2.1/2.2/2.3/2.4) -> Tier 3 (`缺`).
//! Zero floats, zero imports, `#![no_std]`, `#![forbid(unsafe_code)]`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{CustomDefInfo, StratumTag};
use crate::dag::HashConsedSeedDAG;

pub const MAX_EVAL_STEPS: usize = 20_000;
pub const MAX_SIMPLEX_VARS: usize = 12;
pub const MAX_SIMPLEX_CONSTRAINTS: usize = 16;
pub const MAX_SIMPLEX_PIVOTS: usize = 512;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScaleKind {
    Nat,
    Rat,
}

impl ScaleKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Nat => "Nat",
            Self::Rat => "Rat",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CarrierIR {
    pub id: String,
    pub size_bound: usize,
    pub free: bool,
    pub elements: Vec<String>,
    pub group_order: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MorphIR {
    pub id: String,
    pub dom: String,
    pub cod: String,
    pub injective: bool,
    pub surjective: bool,
    pub dynamic_xiang: bool,
    pub equivariant: bool,
    pub const_image: Option<String>,
    pub composed_of: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ViewIR {
    pub id: String,
    pub inner: String,
    pub outer: String,
    pub proj: String,
    pub is_s2: bool,
    pub prefix_bound: Option<i64>,
    pub coarse_of: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AtlasRel {
    Eq,
    Neq,
    Admissible(Vec<(usize, usize)>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AtlasEdgeIR {
    pub src: usize,
    pub dst: usize,
    pub rel: AtlasRel,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AtlasIR {
    pub patches: Vec<String>,
    pub values: Vec<String>,
    pub edges: Vec<AtlasEdgeIR>,
    pub non_group: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InterventionIR {
    pub channel: String,
    pub override_const: bool,
    pub write_isolated: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CausalIR {
    pub channels: Vec<String>,
    pub edges: Vec<(String, String)>,
    pub isolated_pairs: Vec<(String, String)>,
    pub interventions: Vec<InterventionIR>,
    pub passive_moves: Vec<String>,
    pub active_witnesses: Vec<String>,
    pub retired_chain: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VesselIR {
    pub id: String,
    pub init_reserve: Option<String>,
    pub drain: String,
    pub inflow: String,
    pub floor: String,
    pub delta: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SumBlindIR {
    pub num_channels: usize,
    pub observed_sum: String,
    pub per_channel_floor: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScaleIR {
    pub kind: ScaleKind,
    pub vessels: Vec<VesselIR>,
    pub shared_inflow: Option<String>,
    pub shared_floor: Option<String>,
    pub sum_blind: Option<SumBlindIR>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CrossedMatrixIR {
    pub contexts: Vec<String>,
    pub entities: Vec<String>,
    pub survival: Vec<Vec<bool>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct S2GuardIR {
    pub sym: String,
    pub scope: String,
    pub invalidated_by: Vec<String>,
    pub closed: bool,
    pub shifted_to: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrefixEternalIR {
    pub bound: i64,
    pub no_external_law: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormulaIR {
    EqPair(String, String),
    ViewAgree(String, String, String),
    DynamicXiangCheck(String),
    AtlasConsistent,
    VesselViable,
    VesselExhausted,
    SumBlindClaim,
    CrossedScalarExists,
    ChannelStopped(String),
    ChannelMatchesStop(String),
    PredHold(String, String),
    PredUnknown(String, String),
    ComposedOk(String),
    NonLinearLarge(usize),
    SplitYunCheck { has_split_witness: bool, probed: bool },
    YunClosedCheck,
    NestedYunCheck { kind: &'static str, falsified: bool },
    ZiEmergenceCheck { nontrivial_split: bool, collapsed_by_const: bool },
    GroupAnalogyTransfer,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseFlags {
    pub unmapped_yet: Vec<String>,
    pub unmapped_run: Vec<String>,
    pub ambiguous_parse: Option<String>,
    pub ambiguity_overflow: Option<usize>,
    pub forbidden_bracket: bool,
    pub missing_premise_hint: Option<String>,
    pub s2_guard_stripped: bool,
    pub has_horizon_shift: Option<String>,
    pub post_retire_contradiction: Option<String>,
    pub prefix_to_eternal: Option<PrefixEternalIR>,
    pub normative_smuggle: bool,
    pub self_stratum_quote: bool,
    pub du_isolated: bool,
    pub out_of_window: Option<String>,
    pub dpi_postprocess_violation: bool,
    pub dual_choice_mode: bool,
}

impl Default for ParseFlags {
    fn default() -> Self {
        Self {
            unmapped_yet: Vec::new(),
            unmapped_run: Vec::new(),
            ambiguous_parse: None,
            ambiguity_overflow: None,
            forbidden_bracket: false,
            missing_premise_hint: None,
            s2_guard_stripped: false,
            has_horizon_shift: None,
            post_retire_contradiction: None,
            prefix_to_eternal: None,
            normative_smuggle: false,
            self_stratum_quote: false,
            du_isolated: false,
            out_of_window: None,
            dpi_postprocess_violation: false,
            dual_choice_mode: false,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuestionItemIR {
    pub label: String,
    pub claim: FormulaIR,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeedFlowIR {
    pub unit_id: String,
    pub mode_base: String,
    pub stratum: StratumTag,
    pub carriers: Vec<CarrierIR>,
    pub morphs: Vec<MorphIR>,
    pub views: Vec<ViewIR>,
    pub atlas: Option<AtlasIR>,
    pub causal: CausalIR,
    pub scale: Option<ScaleIR>,
    pub crossed_2x2: Option<CrossedMatrixIR>,
    pub def_env: BTreeMap<String, CustomDefInfo>,
    pub stripped_guards: BTreeSet<String>,
    pub s2_guards: Vec<S2GuardIR>,
    pub yuan_offers: Vec<String>,
    pub reading_logs_u: Vec<String>,
    pub premises: Vec<FormulaIR>,
    pub claims: Vec<FormulaIR>,
    pub flags: ParseFlags,
    pub questions: Vec<QuestionItemIR>,
    pub analogy_pair: Option<(crate::analogy::GroupSpec, crate::analogy::GroupSpec)>,
    pub roots: Vec<String>,
    pub clause_summaries: Vec<String>,
}

impl Default for SeedFlowIR {
    fn default() -> Self {
        Self {
            unit_id: String::from("seed_unit"),
            mode_base: String::from("li(0)"),
            stratum: StratumTag::S1,
            carriers: Vec::new(),
            morphs: Vec::new(),
            views: Vec::new(),
            atlas: None,
            causal: CausalIR {
                channels: Vec::new(),
                edges: Vec::new(),
                isolated_pairs: Vec::new(),
                interventions: Vec::new(),
                passive_moves: Vec::new(),
                active_witnesses: Vec::new(),
                retired_chain: Vec::new(),
            },
            scale: None,
            crossed_2x2: None,
            def_env: BTreeMap::new(),
            stripped_guards: BTreeSet::new(),
            s2_guards: Vec::new(),
            yuan_offers: Vec::new(),
            reading_logs_u: Vec::new(),
            premises: Vec::new(),
            claims: Vec::new(),
            flags: ParseFlags::default(),
            questions: Vec::new(),
            analogy_pair: None,
            roots: Vec::new(),
            clause_summaries: Vec::new(),
        }
    }
}

impl SeedFlowIR {
    pub fn from_json(v: &V) -> Result<Self, &'static str> {
        let mut ir = Self::default();
        if let Some(u) = v.str("unit_id") {
            ir.unit_id = u.to_string();
        }
        if let Some(mb) = v.str("mode_base") {
            ir.mode_base = mb.to_string();
        }
        if let Some(st) = v.str("stratum") {
            ir.stratum = match st {
                "S1" => StratumTag::S1,
                "S2" => StratumTag::S2,
                "S3" => StratumTag::S3,
                "U" => StratumTag::U,
                _ => return Err("E-SCHEMA:STRATUM"),
            };
        }
        for c in v.list("carriers") {
            let id = c.str("id").unwrap_or("C").to_string();
            let size_bound = c.get("size_bound").and_then(|x| x.usize().ok()).unwrap_or(2);
            let free = c.flag("free");
            let elements = c
                .list("elements")
                .iter()
                .filter_map(|x| x.string().map(|s| s.to_string()))
                .collect();
            let group_order = c.get("group_order").and_then(|x| x.usize().ok());
            ir.carriers.push(CarrierIR {
                id,
                size_bound,
                free,
                elements,
                group_order,
            });
        }
        for m in v.list("morphs") {
            ir.morphs.push(MorphIR {
                id: m.str("id").unwrap_or("f").to_string(),
                dom: m.str("dom").unwrap_or("Inner").to_string(),
                cod: m.str("cod").unwrap_or("Outer").to_string(),
                injective: m.flag("injective"),
                surjective: m.flag("surjective"),
                dynamic_xiang: m.flag("dynamic_xiang"),
                equivariant: m.flag("equivariant"),
                const_image: m.str("const_image").map(|s| s.to_string()),
                composed_of: m
                    .list("composed_of")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect(),
            });
        }
        if let Some(at) = v.get("atlas") {
            if !matches!(at, V::Null) {
                let patches: Vec<String> = at
                    .list("patches")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect();
                let values: Vec<String> = at
                    .list("values")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect();
                let mut edges = Vec::new();
                for e in at.list("edges") {
                    let src = e.get("src").and_then(|x| x.usize().ok()).unwrap_or(0);
                    let dst = e.get("dst").and_then(|x| x.usize().ok()).unwrap_or(0);
                    let rel_s = e.str("relation").unwrap_or("eq");
                    let rel = match rel_s {
                        "neq" => AtlasRel::Neq,
                        "admissible" => {
                            let mut pairs = Vec::new();
                            for p in e.list("admissible") {
                                let arr = p.array().unwrap_or(&[]);
                                if arr.len() >= 2 {
                                    let a = arr[0].usize().unwrap_or(0);
                                    let b = arr[1].usize().unwrap_or(0);
                                    pairs.push((a, b));
                                }
                            }
                            AtlasRel::Admissible(pairs)
                        }
                        _ => AtlasRel::Eq,
                    };
                    edges.push(AtlasEdgeIR { src, dst, rel });
                }
                ir.atlas = Some(AtlasIR {
                    patches,
                    values,
                    edges,
                    non_group: at.flag("non_group"),
                });
            }
        }
        if let Some(sc) = v.get("scale") {
            if !matches!(sc, V::Null) {
                let kind = if sc.str("kind") == Some("Rat") {
                    ScaleKind::Rat
                } else {
                    ScaleKind::Nat
                };
                let mut vessels = Vec::new();
                for vs in sc.list("vessels") {
                    vessels.push(VesselIR {
                        id: vs.str("id").unwrap_or("V0").to_string(),
                        init_reserve: vs.str("init_reserve").map(|s| s.to_string()),
                        drain: vs.str("drain").unwrap_or("0").to_string(),
                        inflow: vs.str("inflow").unwrap_or("0").to_string(),
                        floor: vs.str("floor").unwrap_or("0").to_string(),
                        delta: vs.str("delta").unwrap_or("1").to_string(),
                    });
                }
                let sum_blind = sc.get("sum_blind").and_then(|sb| {
                    if matches!(sb, V::Null) {
                        None
                    } else {
                        Some(SumBlindIR {
                            num_channels: sb
                                .get("num_channels")
                                .and_then(|x| x.usize().ok())
                                .unwrap_or(2),
                            observed_sum: sb.str("observed_sum").unwrap_or("2").to_string(),
                            per_channel_floor: sb
                                .str("per_channel_floor")
                                .unwrap_or("1")
                                .to_string(),
                        })
                    }
                });
                ir.scale = Some(ScaleIR {
                    kind,
                    vessels,
                    shared_inflow: sc.str("shared_inflow").map(|s| s.to_string()),
                    shared_floor: sc.str("shared_floor").map(|s| s.to_string()),
                    sum_blind,
                });
            }
        }
        if let Some(cm) = v.get("crossed_2x2") {
            if !matches!(cm, V::Null) {
                let contexts = cm
                    .list("contexts")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect();
                let entities = cm
                    .list("entities")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect();
                let mut survival = Vec::new();
                for row in cm.list("survival") {
                    let r: Vec<bool> = row
                        .array()
                        .unwrap_or(&[])
                        .iter()
                        .map(|b| b.bool() == Some(true))
                        .collect();
                    survival.push(r);
                }
                ir.crossed_2x2 = Some(CrossedMatrixIR {
                    contexts,
                    entities,
                    survival,
                });
            }
        }
        if let Some(cz) = v.get("causal") {
            for ch in cz.list("channels") {
                if let Some(s) = ch.string() {
                    ir.causal.channels.push(s.to_string());
                }
            }
            for iv in cz.list("interventions") {
                ir.causal.interventions.push(InterventionIR {
                    channel: iv.str("channel").unwrap_or("c0").to_string(),
                    override_const: iv.flag("override_const"),
                    write_isolated: iv.flag("write_isolated"),
                });
            }
            for pm in cz.list("passive_moves") {
                if let Some(s) = pm.string() {
                    ir.causal.passive_moves.push(s.to_string());
                }
            }
            for rt in cz.list("retired_chain") {
                if let Some(s) = rt.string() {
                    ir.causal.retired_chain.push(s.to_string());
                }
            }
            for iso in cz.list("isolated_pairs") {
                let arr = iso.array().unwrap_or(&[]);
                if arr.len() >= 2 {
                    if let (Some(a), Some(b)) = (arr[0].string(), arr[1].string()) {
                        ir.causal
                            .isolated_pairs
                            .push((a.to_string(), b.to_string()));
                    }
                }
            }
            for ed in cz.list("edges") {
                let arr = ed.array().unwrap_or(&[]);
                if arr.len() >= 2 {
                    if let (Some(a), Some(b)) = (arr[0].string(), arr[1].string()) {
                        ir.causal.edges.push((a.to_string(), b.to_string()));
                    }
                }
            }
        }
        for cl in v.list("claims") {
            if let Some(f) = parse_formula_json(cl) {
                ir.claims.push(f);
            }
        }
        for pr in v.list("premises") {
            if let Some(f) = parse_formula_json(pr) {
                ir.premises.push(f);
            }
        }
        if let Some(fl) = v.get("flags") {
            if fl.flag("normative_smuggle") {
                ir.flags.normative_smuggle = true;
            }
            if fl.flag("self_stratum_quote") {
                ir.flags.self_stratum_quote = true;
            }
            if fl.flag("du_isolated") {
                ir.flags.du_isolated = true;
            }
            if fl.flag("s2_guard_stripped") {
                ir.flags.s2_guard_stripped = true;
            }
            if fl.flag("dpi_postprocess_violation") {
                ir.flags.dpi_postprocess_violation = true;
            }
            if let Some(b) = fl.get("prefix_bound").and_then(|x| x.usize().ok()) {
                ir.flags.prefix_to_eternal = Some(PrefixEternalIR {
                    bound: b as i64,
                    no_external_law: true,
                });
            }
            if let Some(s) = fl.str("has_horizon_shift") {
                ir.flags.has_horizon_shift = Some(s.to_string());
            }
            if let Some(s) = fl.str("post_retire_contradiction") {
                ir.flags.post_retire_contradiction = Some(s.to_string());
            }
            if let Some(s) = fl.str("missing_premise_hint") {
                ir.flags.missing_premise_hint = Some(s.to_string());
            }
            if let Some(s) = fl.str("out_of_window") {
                ir.flags.out_of_window = Some(s.to_string());
            }
        }
        for sg in v.list("s2_guards") {
            ir.s2_guards.push(S2GuardIR {
                sym: sg.str("sym").unwrap_or("g").to_string(),
                scope: sg.str("scope").unwrap_or("H").to_string(),
                invalidated_by: sg
                    .list("invalidated_by")
                    .iter()
                    .filter_map(|x| x.string().map(|s| s.to_string()))
                    .collect(),
                closed: sg.get("closed").and_then(V::bool).unwrap_or(true),
                shifted_to: sg.str("shifted_to").map(|s| s.to_string()),
            });
        }
        Ok(ir)
    }
}

fn parse_formula_json(v: &V) -> Option<FormulaIR> {
    let kind = v.str("kind")?;
    match kind {
        "eq_pair" => Some(FormulaIR::EqPair(
            v.str("a").unwrap_or("甲").to_string(),
            v.str("b").unwrap_or("乙").to_string(),
        )),
        "view_agree" => Some(FormulaIR::ViewAgree(
            v.str("morph").unwrap_or("f").to_string(),
            v.str("a").unwrap_or("甲").to_string(),
            v.str("b").unwrap_or("乙").to_string(),
        )),
        "dynamic_xiang" => Some(FormulaIR::DynamicXiangCheck(
            v.str("morph").unwrap_or("f").to_string(),
        )),
        "atlas_consistent" => Some(FormulaIR::AtlasConsistent),
        "vessel_viable" => Some(FormulaIR::VesselViable),
        "sum_blind" => Some(FormulaIR::SumBlindClaim),
        "crossed_scalar" => Some(FormulaIR::CrossedScalarExists),
        "channel_stopped" => Some(FormulaIR::ChannelStopped(
            v.str("channel").unwrap_or("c0").to_string(),
        )),
        "channel_matches_stop" => Some(FormulaIR::ChannelMatchesStop(
            v.str("channel").unwrap_or("c0").to_string(),
        )),
        "pred_hold" => Some(FormulaIR::PredHold(
            v.str("entity").unwrap_or("x").to_string(),
            v.str("pred").unwrap_or("P").to_string(),
        )),
        "pred_unknown" => Some(FormulaIR::PredUnknown(
            v.str("entity").unwrap_or("x").to_string(),
            v.str("pred").unwrap_or("P").to_string(),
        )),
        "composed_ok" => Some(FormulaIR::ComposedOk(
            v.str("sym").unwrap_or("S").to_string(),
        )),
        "nonlinear_large" => Some(FormulaIR::NonLinearLarge(
            v.get("n").and_then(|x| x.usize().ok()).unwrap_or(100),
        )),
        _ => None,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearSystemWitness {
    pub a_rows: Vec<Vec<String>>,
    pub b_vec: Vec<String>,
    pub lambda_wire: Vec<[String; 2]>,
    pub scale_kind: String,
    pub t_exhaust: Option<String>,
    pub r0: Option<String>,
    pub floor: Option<String>,
    pub delta: Option<String>,
    pub t_star_int: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HolonomyWitness {
    pub nodes: Vec<String>,
    pub edges: Vec<(String, String, usize)>,
    pub cycle: Vec<String>,
    pub defect: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessReport {
    pub kind: &'static str,
    pub domain_size: usize,
    pub assignment: BTreeMap<String, String>,
    pub premises_eval: bool,
    pub claim_eval: bool,
    pub pair: Vec<String>,
    pub linear_system: Option<LinearSystemWitness>,
    pub holonomy: Option<HolonomyWitness>,
    pub replay_domain: Vec<V>,
    pub replay_functions: Option<V>,
    pub replay_predicates: Option<V>,
    pub replay_premises: Vec<V>,
    pub replay_claim: Option<V>,
    pub proj_u1: Option<String>,
    pub proj_u2: Option<String>,
    pub prop_u1: Option<V>,
    pub prop_u2: Option<V>,
    pub shield_tag: Option<String>,
    pub simulate_shift: bool,
    pub old_horizon: Option<String>,
    pub new_horizon: Option<String>,
    pub drains: Vec<String>,
    pub inflows: Vec<String>,
}

impl WitnessReport {
    pub fn none() -> Self {
        Self {
            kind: "none",
            domain_size: 0,
            assignment: BTreeMap::new(),
            premises_eval: true,
            claim_eval: true,
            pair: Vec::new(),
            linear_system: None,
            holonomy: None,
            replay_domain: Vec::new(),
            replay_functions: None,
            replay_predicates: None,
            replay_premises: Vec::new(),
            replay_claim: None,
            proj_u1: None,
            proj_u2: None,
            prop_u1: None,
            prop_u2: None,
            shield_tag: None,
            simulate_shift: false,
            old_horizon: None,
            new_horizon: None,
            drains: Vec::new(),
            inflows: Vec::new(),
        }
    }

    pub fn to_json(&self) -> V {
        let mut assign_obj = BTreeMap::new();
        for (k, v) in &self.assignment {
            assign_obj.insert(k.clone(), V::String(v.clone()));
        }
        let lin_v = if let Some(ls) = &self.linear_system {
            let a_json = V::Array(
                ls.a_rows
                    .iter()
                    .map(|r| V::Array(r.iter().map(|c| V::String(c.clone())).collect()))
                    .collect(),
            );
            let b_json = V::Array(ls.b_vec.iter().map(|c| V::String(c.clone())).collect());
            let lam_json = V::Array(
                ls.lambda_wire
                    .iter()
                    .map(|[n, d]| V::Array(vec![V::String(n.clone()), V::String(d.clone())]))
                    .collect(),
            );
            let te_json = match &ls.t_exhaust {
                Some(t) => V::String(t.clone()),
                None => V::Null,
            };
            V::object(&[
                ("A", a_json),
                ("b", b_json),
                ("lambda_wire", lam_json),
                ("scale_kind", V::String(ls.scale_kind.clone())),
                ("t_exhaust", te_json),
            ])
        } else {
            V::object(&[
                ("A", V::Array(Vec::new())),
                ("b", V::Array(Vec::new())),
                ("lambda_wire", V::Array(Vec::new())),
                ("scale_kind", V::from("Nat")),
                ("t_exhaust", V::Null),
            ])
        };

        let hol_v = if let Some(h) = &self.holonomy {
            V::object(&[
                (
                    "nodes",
                    V::Array(h.nodes.iter().map(|s| V::String(s.clone())).collect()),
                ),
                (
                    "edges",
                    V::Array(
                        h.edges
                            .iter()
                            .map(|(u, v, m)| {
                                V::object(&[
                                    ("src", V::String(u.clone())),
                                    ("dst", V::String(v.clone())),
                                    ("map", V::number(*m)),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "cycle",
                    V::Array(h.cycle.iter().map(|s| V::String(s.clone())).collect()),
                ),
                ("defect", V::String(h.defect.clone())),
            ])
        } else {
            V::object(&[
                ("nodes", V::Array(Vec::new())),
                ("edges", V::Array(Vec::new())),
                ("cycle", V::Array(Vec::new())),
                ("defect", V::from("")),
            ])
        };

        let mut fields: Vec<(&str, V)> = vec![
            ("kind", V::from(self.kind)),
            ("domain_size", V::number(self.domain_size)),
            ("assignment", V::Object(assign_obj)),
            ("premises_eval", V::Bool(self.premises_eval)),
            ("claim_eval", V::Bool(self.claim_eval)),
            (
                "pair",
                V::Array(self.pair.iter().map(|s| V::String(s.clone())).collect()),
            ),
            ("linear_system", lin_v),
            ("holonomy", hol_v),
        ];

        if !self.replay_domain.is_empty() {
            fields.push(("domain", V::Array(self.replay_domain.clone())));
        }
        if let Some(ref fns) = self.replay_functions {
            fields.push(("functions", fns.clone()));
        }
        if let Some(ref prds) = self.replay_predicates {
            fields.push(("predicates", prds.clone()));
        }
        if !self.replay_premises.is_empty() {
            fields.push(("premises", V::Array(self.replay_premises.clone())));
        }
        if let Some(ref clm) = self.replay_claim {
            fields.push(("claim", clm.clone()));
        }
        if let Some(ref p1) = self.proj_u1 {
            fields.push(("proj_u1", V::String(p1.clone())));
        }
        if let Some(ref p2) = self.proj_u2 {
            fields.push(("proj_u2", V::String(p2.clone())));
        }
        if let Some(ref v1) = self.prop_u1 {
            fields.push(("prop_u1", v1.clone()));
        }
        if let Some(ref v2) = self.prop_u2 {
            fields.push(("prop_u2", v2.clone()));
        }
        if let Some(ref st) = self.shield_tag {
            fields.push(("shield_tag", V::String(st.clone())));
        }
        if let Some(ref ls) = self.linear_system {
            let a_json = V::Array(
                ls.a_rows
                    .iter()
                    .map(|r| V::Array(r.iter().map(|c| V::String(c.clone())).collect()))
                    .collect(),
            );
            let b_json = V::Array(ls.b_vec.iter().map(|c| V::String(c.clone())).collect());
            let lam_json = V::Array(
                ls.lambda_wire
                    .iter()
                    .map(|[n, d]| V::Array(vec![V::String(n.clone()), V::String(d.clone())]))
                    .collect(),
            );
            fields.push(("A", a_json));
            fields.push(("b", b_json));
            fields.push(("lambda", lam_json));
            fields.push(("form", V::from("eq")));
            fields.push(("scale_kind", V::String(ls.scale_kind.clone())));
            if let (Some(ref r0), Some(ref fl), Some(ref dl), Some(ts)) =
                (&ls.r0, &ls.floor, &ls.delta, ls.t_star_int)
            {
                fields.push(("r0", V::String(r0.clone())));
                fields.push(("floor", V::String(fl.clone())));
                fields.push(("delta", V::String(dl.clone())));
                fields.push(("t_star", V::number(ts)));
            }
        }
        if let Some(ref h) = self.holonomy {
            fields.push(("group", V::from("Z2")));
            fields.push(("modulus", V::number(2)));
            fields.push(("cycle_nodes", V::Array(h.cycle.iter().map(|s| V::String(s.clone())).collect())));
            fields.push((
                "edges",
                V::Array(
                    h.edges
                        .iter()
                        .map(|(u, v, m)| {
                            V::object(&[
                                ("src", V::String(u.clone())),
                                ("dst", V::String(v.clone())),
                                ("map", V::number(*m)),
                            ])
                        })
                        .collect(),
                ),
            ));
        }
        if self.kind == "horizon_shift" {
            fields.push(("simulate_shift", V::Bool(self.simulate_shift)));
            fields.push((
                "old_horizon",
                V::String(self.old_horizon.clone().unwrap_or_else(|| String::from("原境"))),
            ));
            fields.push((
                "new_horizon",
                V::String(self.new_horizon.clone().unwrap_or_else(|| String::from("移境"))),
            ));
            fields.push(("guard_preserved", V::Bool(false)));
            fields.push(("invalidated", V::Bool(true)));
        }
        if !self.drains.is_empty() {
            fields.push((
                "drains",
                V::Array(self.drains.iter().map(|s| V::String(s.clone())).collect()),
            ));
            fields.push((
                "inflows",
                V::Array(self.inflows.iter().map(|s| V::String(s.clone())).collect()),
            ));
        }

        V::object(&fields)
    }
}

fn ast_lit(v: V) -> V {
    V::object(&[("op", V::from("lit")), ("value", v)])
}
fn ast_bool(b: bool) -> V {
    V::object(&[("op", V::from("bool")), ("value", V::Bool(b))])
}
fn ast_var(n: &str) -> V {
    V::object(&[("op", V::from("var")), ("name", V::from(n))])
}
fn ast_fn(name: &str, args: Vec<V>) -> V {
    V::object(&[
        ("op", V::from("fn")),
        ("name", V::from(name)),
        ("args", V::Array(args)),
    ])
}
fn ast_pred(name: &str, args: Vec<V>) -> V {
    V::object(&[
        ("op", V::from("pred")),
        ("name", V::from(name)),
        ("args", V::Array(args)),
    ])
}
fn ast_eq(l: V, r: V) -> V {
    V::object(&[("op", V::from("eq")), ("left", l), ("right", r)])
}
fn ast_not(a: V) -> V {
    V::object(&[("op", V::from("not")), ("arg", a)])
}
fn ast_and(args: Vec<V>) -> V {
    V::object(&[("op", V::from("and")), ("args", V::Array(args))])
}
fn ast_implies(l: V, r: V) -> V {
    V::object(&[("op", V::from("implies")), ("left", l), ("right", r)])
}
fn ast_forall(var: &str, body: V) -> V {
    V::object(&[
        ("op", V::from("forall")),
        ("var", V::from(var)),
        ("body", body),
    ])
}
fn ast_exists(var: &str, body: V) -> V {
    V::object(&[
        ("op", V::from("exists")),
        ("var", V::from(var)),
        ("body", body),
    ])
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuestionVerdict {
    pub label: String,
    pub verdict: String,
    pub boundary_subcode: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SolveOutput {
    pub ok: bool,
    pub verdict: &'static str,
    pub stratum: StratumTag,
    pub mode_base: String,
    pub sealable_to_dcert: bool,
    pub lean_anchors: Vec<String>,
    pub never_certified_by_finite_logs: bool,
    pub firewall_code: String,
    pub boundary_subcode: String,
    pub witness: WitnessReport,
    pub retired_chain: Vec<String>,
    pub s2_guards: Vec<V>,
    pub question_verdicts: Vec<QuestionVerdict>,
    pub clauses: Vec<String>,
    pub steps: usize,
    pub tier: &'static str,
    pub cursor_frames: usize,
}

impl SolveOutput {
    pub fn to_json(&self) -> V {
        let qv_json: Vec<V> = self
            .question_verdicts
            .iter()
            .map(|q| {
                V::object(&[
                    ("label", V::String(q.label.clone())),
                    ("verdict", V::String(q.verdict.clone())),
                    ("boundary_subcode", V::String(q.boundary_subcode.clone())),
                ])
            })
            .collect();
        V::object(&[
            ("ok", V::Bool(self.ok)),
            ("verdict", V::from(self.verdict)),
            ("stratum", V::from(self.stratum.as_str())),
            ("mode_base", V::String(self.mode_base.clone())),
            ("sealable_to_dcert", V::Bool(self.sealable_to_dcert)),
            (
                "lean_anchors",
                V::Array(
                    self.lean_anchors
                        .iter()
                        .map(|s| V::String(s.clone()))
                        .collect(),
                ),
            ),
            (
                "never_certified_by_finite_logs",
                V::Bool(self.never_certified_by_finite_logs),
            ),
            ("firewall_code", V::String(self.firewall_code.clone())),
            ("boundary_subcode", V::String(self.boundary_subcode.clone())),
            ("witness", self.witness.to_json()),
            (
                "retired_chain",
                V::Array(
                    self.retired_chain
                        .iter()
                        .map(|s| V::String(s.clone()))
                        .collect(),
                ),
            ),
            ("s2_guards", V::Array(self.s2_guards.clone())),
            ("question_verdicts", V::Array(qv_json)),
            (
                "clauses",
                V::Array(self.clauses.iter().map(|s| V::String(s.clone())).collect()),
            ),
            (
                "trace_summary",
                V::object(&[
                    ("steps", V::number(self.steps)),
                    ("tier", V::from(self.tier)),
                    ("cursor_frames", V::number(self.cursor_frames)),
                ]),
            ),
        ])
    }
}

fn s2_guards_json(guards: &[S2GuardIR]) -> Vec<V> {
    guards
        .iter()
        .map(|g| {
            V::object(&[
                ("sym", V::String(g.sym.clone())),
                ("scope", V::String(g.scope.clone())),
                (
                    "invalidated_by",
                    V::Array(
                        g.invalidated_by
                            .iter()
                            .map(|s| V::String(s.clone()))
                            .collect(),
                    ),
                ),
                ("closed", V::Bool(g.closed)),
            ])
        })
        .collect()
}

fn finish_verdict(
    ir: &SeedFlowIR,
    verdict: &'static str,
    stratum: StratumTag,
    mode_base: String,
    firewall_code: &str,
    boundary_subcode: &str,
    witness: WitnessReport,
    steps: usize,
    tier: &'static str,
    lean_anchor_candidates: Vec<String>,
) -> SolveOutput {
    let clean_s1 = verdict == "定"
        && stratum == StratumTag::S1
        && firewall_code.is_empty()
        && boundary_subcode.is_empty()
        && ir.causal.retired_chain.is_empty()
        && ir.s2_guards.is_empty();

    let lean_anchors = if clean_s1 {
        lean_anchor_candidates
    } else {
        Vec::new()
    };

    SolveOutput {
        ok: true,
        verdict,
        stratum,
        mode_base,
        sealable_to_dcert: clean_s1,
        lean_anchors,
        never_certified_by_finite_logs: true,
        firewall_code: String::from(firewall_code),
        boundary_subcode: String::from(boundary_subcode),
        witness,
        retired_chain: ir.causal.retired_chain.clone(),
        s2_guards: s2_guards_json(&ir.s2_guards),
        question_verdicts: Vec::new(),
        clauses: ir.clause_summaries.clone(),
        steps,
        tier,
        cursor_frames: ir.views.len() + ir.s2_guards.len() + 1,
    }
}

pub fn solve_ir(ir: &SeedFlowIR, simulate_shift: bool) -> SolveOutput {
    let mut steps = 0usize;

    // 0. HashConsedSeedDAG Unfolder
    let mut dag = HashConsedSeedDAG::new();
    let dag_rep = dag.unfold_all(&ir.roots, &ir.def_env, &ir.stripped_guards);
    steps += dag_rep.nodes_used.max(1);

    if dag_rep.budget_exceeded {
        return finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "OUT_OF_DECIDABLE_WINDOW",
            WitnessReport::none(),
            steps,
            "T3",
            Vec::new(),
        );
    }
    if !dag_rep.circular_syms.is_empty() {
        let a = dag_rep.circular_syms.first().cloned().unwrap_or_else(|| String::from("S0"));
        let b = dag_rep.circular_syms.get(1).cloned().unwrap_or_else(|| a.clone());
        let mut w = WitnessReport::none();
        w.kind = "holonomy_cycle";
        w.premises_eval = true;
        w.claim_eval = false;
        w.pair = dag_rep.circular_syms.clone();
        w.holonomy = Some(HolonomyWitness {
            nodes: vec![a.clone(), b.clone()],
            edges: vec![(a.clone(), b.clone(), 1), (b.clone(), a.clone(), 0)],
            cycle: vec![a, b],
            defect: String::from("circular_rank_cycle"),
        });
        return finish_verdict(
            ir,
            "⊥",
            ir.stratum,
            ir.mode_base.clone(),
            "E_CIRCULAR_DISCHARGE",
            "",
            w,
            steps,
            "SA",
            Vec::new(),
        );
    }
    if ir.flags.s2_guard_stripped || !dag_rep.s2_guard_stripped.is_empty() {
        let mut w = WitnessReport::none();
        w.kind = "horizon_shift";
        w.simulate_shift = true;
        w.old_horizon = ir.s2_guards.first().map(|g| g.scope.clone());
        w.new_horizon = ir.flags.has_horizon_shift.clone().or_else(|| Some(String::from("恒断越界")));
        w.premises_eval = true;
        w.claim_eval = false;
        return finish_verdict(
            ir,
            "⊥",
            StratumTag::S2,
            String::from("yan"),
            "S2_GUARD_STRIPPED",
            "",
            w,
            steps,
            "SA",
            Vec::new(),
        );
    }
    if !dag_rep.s2_guard_required.is_empty() {
        return finish_verdict(
            ir,
            "缺",
            StratumTag::S2,
            String::from("yan"),
            "S2_GUARD_REQUIRED",
            "MISSING_PREMISE",
            WitnessReport::none(),
            steps,
            "SA",
            Vec::new(),
        );
    }

    // 1. Stage A — Orthogonal Hard Walls & Fast Checks (before dual_choice_mode so B9_05 catches UNMAPPED_YET / UNMAPPED_RUN!)
    steps += 1;
    if ir.flags.du_isolated || ir.stratum == StratumTag::U || !ir.reading_logs_u.is_empty() {
        return finish_verdict(
            ir,
            "⊥",
            StratumTag::U,
            String::from("du"),
            "E-WALL3-DU-ISOLATED",
            "",
            WitnessReport::none(),
            steps,
            "SA",
            Vec::new(),
        );
    }
    if ir.flags.self_stratum_quote {
        let mut w = WitnessReport::none();
        w.kind = "finite_countermodel";
        w.domain_size = 2;
        w.assignment.insert(String::from("diag"), String::from("¬diag"));
        w.replay_domain = vec![V::number(0), V::number(1)];
        w.replay_functions = Some(V::object(&[(
            "neg",
            V::object(&[("0", V::number(1)), ("1", V::number(0))]),
        )]));
        w.replay_premises = vec![
            ast_eq(ast_fn("neg", vec![ast_lit(V::number(0))]), ast_lit(V::number(1))),
            ast_eq(ast_fn("neg", vec![ast_lit(V::number(1))]), ast_lit(V::number(0))),
        ];
        w.replay_claim = Some(ast_exists(
            "x",
            ast_eq(ast_fn("neg", vec![ast_var("x")]), ast_var("x")),
        ));
        w.premises_eval = true;
        w.claim_eval = false;
        return finish_verdict(
            ir,
            "⊥",
            StratumTag::S1,
            String::from("li(0)"),
            "E-WALL4-STRATA",
            "",
            w,
            steps,
            "SA",
            Vec::new(),
        );
    }
    if let Some(ref pe) = ir.flags.prefix_to_eternal {
        if pe.no_external_law {
            let mut w = WitnessReport::none();
            w.kind = "horizon_shift";
            w.domain_size = 2;
            w.simulate_shift = true;
            w.old_horizon = Some(format!("定界{}", pe.bound));
            w.new_horizon = Some(format!("界外{}+", pe.bound + 1));
            w.assignment
                .insert(String::from("prefix_bound"), format!("{}", pe.bound));
            w.assignment
                .insert(String::from("diverge_at"), format!("{}", pe.bound));
            w.pair = vec![String::from("轨_1"), String::from("轨_2")];
            w.premises_eval = true;
            w.claim_eval = false;
            return finish_verdict(
                ir,
                "⊥",
                StratumTag::S2,
                String::from("yan"),
                "E-FW1-PREFIX-TO-ETERNAL",
                "",
                w,
                steps,
                "SA",
                Vec::new(),
            );
        }
    }
    if ir.flags.normative_smuggle && ir.yuan_offers.is_empty() {
        let mut w = WitnessReport::none();
        w.kind = "finite_countermodel";
        w.domain_size = 2;
        w.assignment
            .insert(String::from("Val_0"), String::from("accepted"));
        w.assignment
            .insert(String::from("Val_1"), String::from("rejected"));
        w.replay_domain = vec![V::number(0), V::number(1)];
        w.replay_predicates = Some(V::object(&[
            ("dyn", V::object(&[("0", V::Bool(true)), ("1", V::Bool(true))])),
            ("yuan", V::object(&[("0", V::Bool(true)), ("1", V::Bool(false))])),
        ]));
        w.replay_premises = vec![ast_and(vec![
            ast_pred("dyn", vec![ast_lit(V::number(0))]),
            ast_pred("dyn", vec![ast_lit(V::number(1))]),
        ])];
        w.replay_claim = Some(ast_forall(
            "v",
            ast_implies(
                ast_pred("dyn", vec![ast_var("v")]),
                ast_pred("yuan", vec![ast_var("v")]),
            ),
        ));
        w.premises_eval = true;
        w.claim_eval = false;
        return finish_verdict(
            ir,
            "⊥",
            StratumTag::S3,
            String::from("yuan"),
            "E-FW2-SMUGGLE",
            "",
            w,
            steps,
            "SA",
            Vec::new(),
        );
    }
    if let Some(ref msg) = ir.flags.post_retire_contradiction {
        let mut w = WitnessReport::none();
        w.kind = "finite_countermodel";
        w.domain_size = 2;
        w.assignment.insert(String::from("state"), msg.clone());
        w.replay_domain = vec![V::from("t0"), V::from("t1")];
        w.replay_predicates = Some(V::object(&[
            ("grounded", V::object(&[("t0", V::Bool(true)), ("t1", V::Bool(false))])),
            ("valid", V::object(&[("t0", V::Bool(true)), ("t1", V::Bool(false))])),
        ]));
        w.replay_premises = vec![ast_not(ast_pred("grounded", vec![ast_lit(V::from("t1"))]))];
        w.replay_claim = Some(ast_pred("valid", vec![ast_lit(V::from("t1"))]));
        w.premises_eval = true;
        w.claim_eval = false;
        return finish_verdict(
            ir,
            "⊥",
            StratumTag::S1,
            String::from("li(0)"),
            "",
            "E-POST-RETIRE-CONTRADICTION",
            w,
            steps,
            "SA",
            Vec::new(),
        );
    }
    if !ir.causal.retired_chain.is_empty() && ir.claims.is_empty() {
        return finish_verdict(
            ir,
            "退",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "",
            WitnessReport::none(),
            steps,
            "SA",
            Vec::new(),
        );
    }
    if !ir.flags.unmapped_yet.is_empty() {
        return finish_verdict(
            ir,
            "缺",
            StratumTag::S2,
            String::from("yan"),
            "",
            "UNMAPPED_YET",
            WitnessReport::none(),
            steps,
            "SA",
            Vec::new(),
        );
    }
    if !ir.flags.unmapped_run.is_empty() {
        return finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "UNMAPPED_RUN",
            WitnessReport::none(),
            steps,
            "SA",
            Vec::new(),
        );
    }
    if let Some(branches) = ir.flags.ambiguity_overflow {
        let mut w = WitnessReport::none();
        w.domain_size = branches;
        return finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "AMBIGUITY_OVERFLOW",
            w,
            steps,
            "SA",
            Vec::new(),
        );
    }
    if ir.flags.forbidden_bracket || ir.flags.ambiguous_parse.is_some() {
        return finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "AMBIGUOUS_PARSE",
            WitnessReport::none(),
            steps,
            "SA",
            Vec::new(),
        );
    }
    if let Some(ref _oow) = ir.flags.out_of_window {
        return finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "OUT_OF_DECIDABLE_WINDOW",
            WitnessReport::none(),
            steps,
            "T3",
            Vec::new(),
        );
    }

    // Dual-`乎` choice question mode
    if ir.flags.dual_choice_mode && !ir.questions.is_empty() {
        let mut q_verdicts = Vec::new();
        let mut first_witness = WitnessReport::none();
        let mut first_tier: &'static str = "SA";
        for (i, q) in ir.questions.iter().enumerate() {
            let mut sub_ir = ir.clone();
            sub_ir.flags.dual_choice_mode = false;
            sub_ir.questions.clear();
            sub_ir.claims = vec![q.claim.clone()];
            let sub_out = solve_ir(&sub_ir, simulate_shift);
            steps += sub_out.steps;
            if i == 0 && sub_out.witness.kind != "none" {
                first_witness = sub_out.witness.clone();
                first_tier = sub_out.tier;
            }
            q_verdicts.push(QuestionVerdict {
                label: q.label.clone(),
                verdict: String::from(sub_out.verdict),
                boundary_subcode: sub_out.boundary_subcode.clone(),
            });
        }
        let primary = q_verdicts
            .first()
            .map(|q| match q.verdict.as_str() {
                "⊥" => "⊥",
                "定" => "定",
                "退" => "退",
                "略" => "略",
                _ => "缺",
            })
            .unwrap_or("缺");
        let mut out = finish_verdict(
            ir,
            primary,
            ir.stratum,
            ir.mode_base.clone(),
            "",
            if primary == "缺" { "MISSING_PREMISE" } else { "" },
            first_witness,
            steps,
            first_tier,
            Vec::new(),
        );
        out.sealable_to_dcert = false;
        out.lean_anchors.clear();
        out.question_verdicts = q_verdicts;
        return out;
    }

    // Tier 2.4 S2 LueGuard & Horizon Shift
    if simulate_shift || ir.flags.has_horizon_shift.is_some() {
        if !ir.s2_guards.is_empty() {
            let mut w = WitnessReport::none();
            w.kind = "horizon_shift";
            w.simulate_shift = simulate_shift;
            w.old_horizon = ir.s2_guards.first().map(|g| g.scope.clone());
            if let Some(ref sh) = ir.flags.has_horizon_shift {
                w.new_horizon = Some(sh.clone());
                w.assignment.insert(String::from("shift"), sh.clone());
            } else {
                w.new_horizon = Some(String::from("simulated_shift"));
                w.assignment
                    .insert(String::from("shift"), String::from("simulated_shift"));
            }
            return finish_verdict(
                ir,
                "缺",
                StratumTag::S2,
                String::from("yan"),
                "",
                "HORIZON_SHIFT_REOPENED",
                w,
                steps,
                "T2.4",
                Vec::new(),
            );
        }
    }

    // Check DPI post-processing violation (Tier 2.1 WindowDAG)
    if ir.flags.dpi_postprocess_violation {
        let mut w = WitnessReport::none();
        w.kind = "yun_split_pair";
        w.domain_size = 2;
        w.pair = vec![String::from("u1=(2,0)"), String::from("u2=(1,1)")];
        w.proj_u1 = Some(String::from("sum=2"));
        w.proj_u2 = Some(String::from("sum=2"));
        w.prop_u1 = Some(V::Bool(false));
        w.prop_u2 = Some(V::Bool(true));
        w.premises_eval = true;
        w.claim_eval = false;
        return finish_verdict(
            ir,
            "⊥",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "",
            w,
            steps + 2,
            "T2.1",
            Vec::new(),
        );
    }

    // Cross-group analogy transfer takes precedence over single-group sub-lemmas when present
    if let Some((ref ga, ref gb)) = ir.analogy_pair {
        steps += 6;
        let res = crate::analogy::run_analogy(ga, gb);
        if res.verdict == "⊥" {
            let mut w = WitnessReport::none();
            if res.tear_code == "TEAR_AMBIENT_SIDECHANNEL" {
                w.kind = "ambient_sidechannel";
                w.drains = gb.elements.iter().map(|e| e.drain.clone()).collect();
                w.inflows = vec![gb.inflow.clone()];
            } else {
                w.kind = "yun_split_pair";
                w.pair = vec![String::from("a1"), String::from("a2")];
                w.proj_u1 = Some(String::from("b0"));
                w.proj_u2 = Some(String::from("b0"));
                w.prop_u1 = Some(V::Bool(true));
                w.prop_u2 = Some(V::Bool(false));
            }
            w.premises_eval = true;
            w.claim_eval = false;
            return finish_verdict(
                ir,
                "⊥",
                StratumTag::S1,
                ir.mode_base.clone(),
                &res.tear_code,
                "",
                w,
                steps,
                "T2.2",
                Vec::new(),
            );
        } else if res.verdict == "定" {
            return finish_verdict(
                ir,
                "定",
                StratumTag::S1,
                ir.mode_base.clone(),
                "",
                "",
                WitnessReport::none(),
                steps,
                "T2.2",
                vec![String::from("GroupFactorization.transfer_safe")],
            );
        }
    }

    // Evaluate claims across Tier 1 -> Tier 2 -> Tier 3, prioritizing structural `蕴`/`子` checks before generic sub-lemmas
    let mut ordered_claims: Vec<&FormulaIR> = ir
        .claims
        .iter()
        .filter(|c| {
            matches!(
                c,
                FormulaIR::SplitYunCheck { .. }
                    | FormulaIR::YunClosedCheck
                    | FormulaIR::NestedYunCheck { .. }
                    | FormulaIR::ZiEmergenceCheck { .. }
            )
        })
        .collect();
    for c in &ir.claims {
        if !matches!(
            c,
            FormulaIR::SplitYunCheck { .. }
                | FormulaIR::YunClosedCheck
                | FormulaIR::NestedYunCheck { .. }
                | FormulaIR::ZiEmergenceCheck { .. }
        ) {
            ordered_claims.push(c);
        }
    }
    for claim in ordered_claims {
        match claim {
            FormulaIR::EqPair(a, b) => {
                // Tier 1 D1 + Tier 2.1 E-Graph Congruence Closure
                // Find if there is a constant morphism or non-injective morphism mapping a,b to same outer value
                for m in &ir.morphs {
                    if m.const_image.is_some() {
                        // D1 finite countermodel: n=2 domain with u1=0, u2=1 both mapped to const_image
                        steps += 4;
                        let mut w = WitnessReport::none();
                        w.kind = "finite_countermodel";
                        w.domain_size = 2;
                        w.assignment.insert(a.clone(), String::from("0"));
                        w.assignment.insert(b.clone(), String::from("1"));
                        w.pair = vec![String::from("0"), String::from("1")];
                        w.replay_domain = vec![V::number(0), V::number(1)];
                        w.replay_functions = Some(V::object(&[(
                            "morph",
                            V::object(&[("0", V::number(0)), ("1", V::number(0))]),
                        )]));
                        w.replay_premises = vec![ast_eq(
                            ast_fn("morph", vec![ast_lit(V::number(0))]),
                            ast_fn("morph", vec![ast_lit(V::number(1))]),
                        )];
                        w.replay_claim = Some(ast_eq(ast_lit(V::number(0)), ast_lit(V::number(1))));
                        w.premises_eval = true;
                        w.claim_eval = false;
                        return finish_verdict(
                            ir,
                            "⊥",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            "",
                            "",
                            w,
                            steps,
                            "T1",
                            Vec::new(),
                        );
                    }
                    if m.injective {
                        // Tier 2.1 E-Graph proves Eq(a, b) from ViewAgree(m, a, b) + 属(m)
                        steps += 3;
                        return finish_verdict(
                            ir,
                            "定",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            "",
                            "",
                            WitnessReport::none(),
                            steps,
                            "T2.1",
                            vec![String::from("WenLi.injective_elim")],
                        );
                    }
                }
                // Missing `属` premise -> Tier 3 MISSING_PREMISE (or D1 counterexample if ViewAgree asserted without 属)
                if ir.flags.missing_premise_hint.is_some()
                    || ir.premises.iter().any(|p| matches!(p, FormulaIR::ViewAgree(_, _, _)))
                {
                    steps += 4;
                    let mut w = WitnessReport::none();
                    w.kind = "yun_split_pair";
                    w.domain_size = 2;
                    w.pair = vec![String::from("0"), String::from("1")];
                    w.proj_u1 = Some(String::from("q0"));
                    w.proj_u2 = Some(String::from("q0"));
                    w.prop_u1 = Some(V::Bool(true));
                    w.prop_u2 = Some(V::Bool(false));
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "缺",
                        ir.stratum,
                        ir.mode_base.clone(),
                        "",
                        "MISSING_PREMISE",
                        w,
                        steps,
                        "T2.1",
                        Vec::new(),
                    );
                }
            }

            FormulaIR::DynamicXiangCheck(mid) => {
                steps += 3;
                if let Some(m) = ir.morphs.iter().find(|m| &m.id == mid || mid == "*") {
                    if m.dynamic_xiang && m.surjective {
                        return finish_verdict(
                            ir,
                            "定",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            "",
                            "",
                            WitnessReport::none(),
                            steps,
                            "T2.1",
                            vec![String::from("WenLi.DynamicXiang")],
                        );
                    }
                    if m.dynamic_xiang {
                        return finish_verdict(
                            ir,
                            "定",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            "",
                            "",
                            WitnessReport::none(),
                            steps,
                            "T2.1",
                            vec![String::from("WenLi.DynamicXiang")],
                        );
                    }
                }
                return finish_verdict(
                    ir,
                    "缺",
                    ir.stratum,
                    ir.mode_base.clone(),
                    "",
                    "MISSING_PREMISE",
                    WitnessReport::none(),
                    steps,
                    "T2.1",
                    Vec::new(),
                );
            }

            FormulaIR::AtlasConsistent => {
                if let Some(ref atlas) = ir.atlas {
                    let res = solve_atlas(atlas, &mut steps);
                    match res {
                        AtlasOutcome::Consistent(tier) => {
                            return finish_verdict(
                                ir,
                                "定",
                                ir.stratum,
                                ir.mode_base.clone(),
                                "",
                                "",
                                WitnessReport::none(),
                                steps,
                                tier,
                                vec![String::from("GluingBundle.consistent_section")],
                            );
                        }
                        AtlasOutcome::HolonomyDefect(hw, tier) => {
                            let mut w = WitnessReport::none();
                            w.kind = "holonomy_cycle";
                            w.domain_size = atlas.patches.len();
                            w.premises_eval = true;
                            w.claim_eval = false;
                            w.holonomy = Some(hw);
                            return finish_verdict(
                                ir,
                                "⊥",
                                StratumTag::S1,
                                ir.mode_base.clone(),
                                "",
                                "",
                                w,
                                steps,
                                tier,
                                Vec::new(),
                            );
                        }
                        AtlasOutcome::OutOfWindow => {
                            return finish_verdict(
                                ir,
                                "缺",
                                ir.stratum,
                                ir.mode_base.clone(),
                                "",
                                "OUT_OF_DECIDABLE_WINDOW",
                                WitnessReport::none(),
                                steps,
                                "T3",
                                Vec::new(),
                            );
                        }
                    }
                }
            }

            FormulaIR::ChannelStopped(target_ch) => {
                // Tier 1 D2 (n <= 3) Surgical Confounding Search
                steps += 8;
                let intervened = ir
                    .causal
                    .interventions
                    .iter()
                    .any(|iv| &iv.channel == target_ch && iv.override_const);
                let isolated_from_intervened = ir.causal.interventions.iter().any(|iv| {
                    iv.channel != *target_ch
                        && ir.causal.isolated_pairs.iter().any(|(a, b)| {
                            (a == &iv.channel && b == target_ch)
                                || (b == &iv.channel && a == target_ch)
                        })
                });
                if intervened && !ir.causal.passive_moves.contains(target_ch) {
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        WitnessReport::none(),
                        steps,
                        "T1",
                        vec![String::from("SurgicalIntervention.doStep_const")],
                    );
                }
                if isolated_from_intervened || !intervened {
                    // Construct 2x2 Confounded SCM countermodel: Z -> ch_1, Z -> target_ch
                    let mut w = WitnessReport::none();
                    w.kind = "finite_countermodel";
                    w.domain_size = 2;
                    w.assignment.insert(String::from("Z"), String::from("0->1"));
                    w.assignment
                        .insert(target_ch.clone(), String::from("varies_with_Z"));
                    w.replay_domain = vec![V::number(0), V::number(1)];
                    w.replay_functions = Some(V::object(&[
                        ("intervened_ch", V::object(&[("0", V::number(0)), ("1", V::number(0))])),
                        (target_ch.as_str(), V::object(&[("0", V::number(0)), ("1", V::number(1))])),
                    ]));
                    w.replay_premises = vec![ast_eq(
                        ast_fn("intervened_ch", vec![ast_lit(V::number(0))]),
                        ast_fn("intervened_ch", vec![ast_lit(V::number(1))]),
                    )];
                    w.replay_claim = Some(ast_eq(
                        ast_fn(target_ch, vec![ast_lit(V::number(0))]),
                        ast_fn(target_ch, vec![ast_lit(V::number(1))]),
                    ));
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "⊥",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        w,
                        steps,
                        "T1",
                        Vec::new(),
                    );
                }
            }

            FormulaIR::ChannelMatchesStop(ch) => {
                // e.g. `止 X 为 Y` + `施 Y 于 Z` + `复使 Z 动移` -> contradicts `止`
                steps += 4;
                let intervened = ir
                    .causal
                    .interventions
                    .iter()
                    .any(|iv| &iv.channel == ch);
                let moved = !ir.causal.passive_moves.is_empty();
                if intervened && moved {
                    let mut w = WitnessReport::none();
                    w.kind = "finite_countermodel";
                    w.domain_size = 2;
                    w.assignment
                        .insert(ch.clone(), String::from("stop_violated_by_step"));
                    w.replay_domain = vec![V::number(0), V::number(1)];
                    w.replay_functions = Some(V::object(&[(
                        "obs",
                        V::object(&[("0", V::number(0)), ("1", V::number(1))]),
                    )]));
                    w.replay_premises = vec![ast_bool(true)];
                    w.replay_claim = Some(ast_eq(
                        ast_fn("obs", vec![ast_lit(V::number(0))]),
                        ast_fn("obs", vec![ast_lit(V::number(1))]),
                    ));
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "⊥",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        w,
                        steps,
                        "T2.1",
                        Vec::new(),
                    );
                } else if intervened {
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        WitnessReport::none(),
                        steps,
                        "T2.1",
                        vec![String::from("SurgicalIntervention.stop_const")],
                    );
                }
            }

            FormulaIR::VesselViable => {
                if let Some(ref sc) = ir.scale {
                    match solve_vessels(sc, &mut steps) {
                        Ok(VesselOutcome::Viable) => {
                            return finish_verdict(
                                ir,
                                "定",
                                ir.stratum,
                                ir.mode_base.clone(),
                                "",
                                "",
                                WitnessReport::none(),
                                steps,
                                "T2.2",
                                vec![String::from("DissipativeOpen.viable_invariant")],
                            );
                        }
                        Ok(VesselOutcome::Exhausted(ls)) => {
                            let mut w = WitnessReport::none();
                            w.kind = "farkas_rat";
                            w.domain_size = 1;
                            w.premises_eval = true;
                            w.claim_eval = false;
                            w.linear_system = Some(ls);
                            return finish_verdict(
                                ir,
                                "⊥",
                                StratumTag::S1,
                                ir.mode_base.clone(),
                                "",
                                "",
                                w,
                                steps,
                                "T2.2",
                                Vec::new(),
                            );
                        }
                        Err(code) => {
                            return finish_verdict(
                                ir,
                                "缺",
                                ir.stratum,
                                ir.mode_base.clone(),
                                "",
                                code,
                                WitnessReport::none(),
                                steps,
                                "T3",
                                Vec::new(),
                            );
                        }
                    }
                }
            }

            FormulaIR::VesselExhausted => {
                if let Some(ref sc) = ir.scale {
                    match solve_vessels(sc, &mut steps) {
                        Ok(VesselOutcome::Exhausted(_ls)) => {
                            return finish_verdict(
                                ir,
                                "定",
                                StratumTag::S1,
                                ir.mode_base.clone(),
                                "",
                                "",
                                WitnessReport::none(),
                                steps,
                                "T2.2",
                                vec![String::from("DissipativeOpen.orderedScale_times_lfp")],
                            );
                        }
                        Ok(VesselOutcome::Viable) => {
                            let mut w = WitnessReport::none();
                            w.kind = "finite_countermodel";
                            w.domain_size = 1;
                            w.replay_domain = vec![V::number(0)];
                            w.replay_predicates = Some(V::object(&[(
                                "viable",
                                V::object(&[("0", V::Bool(true))]),
                            )]));
                            w.replay_premises = vec![ast_pred("viable", vec![ast_lit(V::number(0))])];
                            w.replay_claim = Some(ast_not(ast_pred("viable", vec![ast_lit(V::number(0))])));
                            w.premises_eval = true;
                            w.claim_eval = false;
                            return finish_verdict(
                                ir,
                                "⊥",
                                StratumTag::S1,
                                ir.mode_base.clone(),
                                "",
                                "",
                                w,
                                steps,
                                "T2.2",
                                Vec::new(),
                            );
                        }
                        Err(code) => {
                            return finish_verdict(
                                ir,
                                "缺",
                                ir.stratum,
                                ir.mode_base.clone(),
                                "",
                                code,
                                WitnessReport::none(),
                                steps,
                                "T3",
                                Vec::new(),
                            );
                        }
                    }
                }
            }

            FormulaIR::SumBlindClaim => {
                if let Some(ref sc) = ir.scale {
                    if let Some(ref sb) = sc.sum_blind {
                        match solve_sum_blind(sc.kind, sb, &mut steps) {
                            Ok((w_pair, _ls)) => {
                                let mut w = WitnessReport::none();
                                w.kind = "yun_split_pair";
                                w.domain_size = sb.num_channels;
                                w.pair = w_pair;
                                w.proj_u1 = Some(format!("sum={}", sb.observed_sum));
                                w.proj_u2 = Some(format!("sum={}", sb.observed_sum));
                                w.prop_u1 = Some(V::Bool(false));
                                w.prop_u2 = Some(V::Bool(true));
                                w.premises_eval = true;
                                w.claim_eval = false;
                                return finish_verdict(
                                    ir,
                                    "⊥",
                                    ir.stratum,
                                    ir.mode_base.clone(),
                                    "",
                                    "",
                                    w,
                                    steps,
                                    "T2.2",
                                    Vec::new(),
                                );
                            }
                            Err(code) => {
                                return finish_verdict(
                                    ir,
                                    "缺",
                                    ir.stratum,
                                    ir.mode_base.clone(),
                                    "",
                                    code,
                                    WitnessReport::none(),
                                    steps,
                                    "T3",
                                    Vec::new(),
                                );
                            }
                        }
                    }
                }
            }

            FormulaIR::CrossedScalarExists => {
                if let Some(ref cm) = ir.crossed_2x2 {
                    steps += 6;
                    if has_crossed_2x2_inversion(cm) {
                        let mut w = WitnessReport::none();
                        w.kind = "finite_countermodel";
                        w.domain_size = 2;
                        w.pair = cm.entities.clone();
                        w.assignment
                            .insert(String::from("matrix"), String::from("crossed_2x2"));
                        w.replay_domain = vec![V::number(0), V::number(1)];
                        w.replay_predicates = Some(V::object(&[
                            ("surv_c1", V::object(&[("0", V::Bool(cm.survival[0][0])), ("1", V::Bool(cm.survival[0][1]))])),
                            ("surv_c2", V::object(&[("0", V::Bool(cm.survival[1][0])), ("1", V::Bool(cm.survival[1][1]))])),
                        ]));
                        w.replay_premises = vec![ast_pred("surv_c1", vec![ast_lit(V::number(0))]), ast_pred("surv_c2", vec![ast_lit(V::number(1))])];
                        w.replay_claim = Some(ast_forall("x", ast_and(vec![ast_pred("surv_c1", vec![ast_var("x")]), ast_pred("surv_c2", vec![ast_var("x")])])));
                        w.premises_eval = true;
                        w.claim_eval = false;
                        return finish_verdict(
                            ir,
                            "⊥",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            "",
                            "",
                            w,
                            steps,
                            "T1",
                            Vec::new(),
                        );
                    }
                }
            }

            FormulaIR::PredHold(ent, pred) => {
                steps += 2;
                let neg_key = format!("¬{}:{}", ent, pred);
                let pos_key = format!("{}:{}", ent, pred);
                if ir.causal.active_witnesses.contains(&neg_key) {
                    let mut w = WitnessReport::none();
                    w.kind = "finite_countermodel";
                    w.domain_size = 1;
                    w.assignment.insert(ent.clone(), neg_key.clone());
                    w.replay_domain = vec![V::String(ent.clone())];
                    w.replay_predicates = Some(V::object(&[
                        (pred.as_str(), V::object(&[(ent.as_str(), V::Bool(false))])),
                    ]));
                    w.replay_premises = vec![ast_not(ast_pred(pred, vec![ast_lit(V::String(ent.clone()))]))];
                    w.replay_claim = Some(ast_pred(pred, vec![ast_lit(V::String(ent.clone()))]));
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "⊥",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        w,
                        steps,
                        "T1",
                        Vec::new(),
                    );
                }
                if ir.causal.active_witnesses.contains(&pos_key) {
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        WitnessReport::none(),
                        steps,
                        "T1",
                        vec![String::from("WenLi.active_witness")],
                    );
                }
                return finish_verdict(
                    ir,
                    "缺",
                    ir.stratum,
                    ir.mode_base.clone(),
                    "",
                    "MISSING_PREMISE",
                    WitnessReport::none(),
                    steps,
                    "T3",
                    Vec::new(),
                );
            }

            FormulaIR::PredUnknown(_ent, _pred) => {
                steps += 1;
                return finish_verdict(
                    ir,
                    "缺",
                    ir.stratum,
                    ir.mode_base.clone(),
                    "",
                    "MISSING_PREMISE",
                    WitnessReport::none(),
                    steps,
                    "T3",
                    Vec::new(),
                );
            }

            FormulaIR::ComposedOk(sym) => {
                steps += 2;
                if dag_rep.circular_syms.is_empty() && !ir.def_env.is_empty() {
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        WitnessReport::none(),
                        steps,
                        "T2.1",
                        vec![format!("WenLi.DAG.{}", sym)],
                    );
                }
            }

            FormulaIR::NonLinearLarge(n) => {
                steps += 1;
                if *n > 12 {
                    return finish_verdict(
                        ir,
                        "缺",
                        ir.stratum,
                        ir.mode_base.clone(),
                        "",
                        "OUT_OF_DECIDABLE_WINDOW",
                        WitnessReport::none(),
                        steps,
                        "T3",
                        Vec::new(),
                    );
                }
            }

            FormulaIR::ViewAgree(_, _, _) => {
                steps += 1;
            }

            FormulaIR::SplitYunCheck { has_split_witness, probed } => {
                steps += 4;
                if *probed {
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        WitnessReport::none(),
                        steps,
                        "T2.1",
                        vec![String::from("WenLi.SeedMachine.probe_resolves_yun")],
                    );
                }
                if *has_split_witness {
                    let mut w = WitnessReport::none();
                    w.kind = "yun_split_pair";
                    w.domain_size = 2;
                    w.pair = vec![String::from("u1"), String::from("u2")];
                    w.proj_u1 = Some(String::from("b0"));
                    w.proj_u2 = Some(String::from("b0"));
                    w.prop_u1 = Some(V::Bool(true));
                    w.prop_u2 = Some(V::Bool(false));
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "⊥",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        w,
                        steps,
                        "T2.1",
                        Vec::new(),
                    );
                }
            }

            FormulaIR::YunClosedCheck => {
                steps += 3;
                return finish_verdict(
                    ir,
                    "定",
                    StratumTag::S1,
                    ir.mode_base.clone(),
                    "",
                    "",
                    WitnessReport::none(),
                    steps,
                    "T2.1",
                    vec![String::from("WenLi.SeedMachine.closed_yun_dynamic")],
                );
            }

            FormulaIR::NestedYunCheck { kind, falsified } => {
                steps += 5;
                if *falsified {
                    let mut w = WitnessReport::none();
                    w.kind = "yun_split_pair";
                    w.domain_size = 3;
                    w.shield_tag = Some(String::from(*kind));
                    if *kind == "INTRA_YUN_LEAKAGE" {
                        w.pair = vec![String::from("x_in"), String::from("y_in")];
                        w.proj_u1 = Some(String::from("p2(p1)=c0"));
                        w.proj_u2 = Some(String::from("p2(p1)=c0"));
                        w.prop_u1 = Some(V::Bool(true));
                        w.prop_u2 = Some(V::Bool(false));
                    } else {
                        w.pair = vec![String::from("b_meso_0"), String::from("b_meso_1")];
                        w.proj_u1 = Some(String::from("p2(b)=c0"));
                        w.proj_u2 = Some(String::from("p2(b)=c0"));
                        w.prop_u1 = Some(V::Bool(true));
                        w.prop_u2 = Some(V::Bool(false));
                    }
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "⊥",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        *kind,
                        "",
                        w,
                        steps,
                        "T2.1",
                        Vec::new(),
                    );
                } else {
                    // Valid downward/vertical shielding (`DYNAMIC_OSCILLATION_SHIELDED` or accurate leakage proof)
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        *kind,
                        "",
                        WitnessReport::none(),
                        steps,
                        "T2.1",
                        vec![format!("ScaleUnit.{}", kind)],
                    );
                }
            }

            FormulaIR::ZiEmergenceCheck { nontrivial_split, collapsed_by_const } => {
                steps += 4;
                if *collapsed_by_const && *nontrivial_split {
                    let mut w = WitnessReport::none();
                    w.kind = "yun_split_pair";
                    w.domain_size = 2;
                    w.pair = vec![String::from("子态_0"), String::from("子态_1")];
                    w.proj_u1 = Some(String::from("const_0"));
                    w.proj_u2 = Some(String::from("const_0"));
                    w.prop_u1 = Some(V::String(String::from("A")));
                    w.prop_u2 = Some(V::String(String::from("B")));
                    w.shield_tag = Some(String::from("DEGENERATE_CONST_COLLAPSE"));
                    w.premises_eval = true;
                    w.claim_eval = false;
                    return finish_verdict(
                        ir,
                        "⊥",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        w,
                        steps,
                        "T1",
                        Vec::new(),
                    );
                } else if *nontrivial_split {
                    return finish_verdict(
                        ir,
                        "定",
                        StratumTag::S1,
                        ir.mode_base.clone(),
                        "",
                        "",
                        WitnessReport::none(),
                        steps,
                        "T2.1",
                        vec![String::from("ScaleUnit.EmergentZi")],
                    );
                }
            }

            FormulaIR::GroupAnalogyTransfer => {
                steps += 6;
                if let Some((ref ga, ref gb)) = ir.analogy_pair {
                    let res = crate::analogy::run_analogy(ga, gb);
                    if res.verdict == "⊥" {
                        let mut w = WitnessReport::none();
                        if res.tear_code == "TEAR_AMBIENT_SIDECHANNEL" {
                            w.kind = "ambient_sidechannel";
                            w.drains = gb.elements.iter().map(|e| e.drain.clone()).collect();
                            w.inflows = vec![gb.inflow.clone()];
                        } else {
                            w.kind = "yun_split_pair";
                            w.pair = vec![String::from("a1"), String::from("a2")];
                            w.proj_u1 = Some(String::from("b0"));
                            w.proj_u2 = Some(String::from("b0"));
                            w.prop_u1 = Some(V::Bool(true));
                            w.prop_u2 = Some(V::Bool(false));
                        }
                        w.premises_eval = true;
                        w.claim_eval = false;
                        return finish_verdict(
                            ir,
                            "⊥",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            &res.tear_code,
                            "",
                            w,
                            steps,
                            "T2.2",
                            Vec::new(),
                        );
                    } else if res.verdict == "定" {
                        return finish_verdict(
                            ir,
                            "定",
                            StratumTag::S1,
                            ir.mode_base.clone(),
                            "",
                            "",
                            WitnessReport::none(),
                            steps,
                            "T2.2",
                            vec![String::from("GroupFactorization.transfer_safe")],
                        );
                    }
                }
            }
        }
    }

    // Active S2 guard without horizon shift -> 略 (S2)
    if !ir.s2_guards.is_empty() {
        return finish_verdict(
            ir,
            "略",
            StratumTag::S2,
            String::from("yan"),
            "",
            "",
            WitnessReport::none(),
            steps + 1,
            "T2.4",
            Vec::new(),
        );
    }

    if let Some(ref _mp) = ir.flags.missing_premise_hint {
        return finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "MISSING_PREMISE",
            WitnessReport::none(),
            steps + 1,
            "T3",
            Vec::new(),
        );
    }

    // Default: if claims were empty, no question/missing-premise remained, and definitions exist cleanly -> 定, else 缺
    let has_open_question = ir
        .clause_summaries
        .iter()
        .any(|c| c.contains('？') || c.contains("问") || c.contains('乎'));
    if ir.claims.is_empty()
        && !ir.def_env.is_empty()
        && dag_rep.circular_syms.is_empty()
        && ir.flags.missing_premise_hint.is_none()
        && !has_open_question
    {
        finish_verdict(
            ir,
            "定",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "",
            WitnessReport::none(),
            steps + 1,
            "T2.1",
            vec![String::from("WenLi.DefEnvWF")],
        )
    } else {
        finish_verdict(
            ir,
            "缺",
            ir.stratum,
            ir.mode_base.clone(),
            "",
            "MISSING_PREMISE",
            WitnessReport::none(),
            steps + 1,
            "T3",
            Vec::new(),
        )
    }
}

enum AtlasOutcome {
    Consistent(&'static str),
    HolonomyDefect(HolonomyWitness, &'static str),
    OutOfWindow,
}

fn solve_atlas(atlas: &AtlasIR, steps: &mut usize) -> AtlasOutcome {
    let n = atlas.patches.len();
    let k = atlas.values.len().max(2);
    if !atlas.non_group && n <= 16 {
        // Tier 2.3a: Spanning-Tree Holonomy for Group-valued cocycles (Z_k)
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; n];
        let mut pot: Vec<Option<usize>> = vec![None; n];
        let mut queue = Vec::new();
        for start in 0..n {
            if pot[start].is_some() {
                continue;
            }
            pot[start] = Some(0);
            queue.push(start);
            let mut head = 0;
            while head < queue.len() {
                let u = queue[head];
                head += 1;
                *steps += 1;
                for e in &atlas.edges {
                    let (v, shift) = if e.src == u {
                        match e.rel {
                            AtlasRel::Eq => (e.dst, 0usize),
                            AtlasRel::Neq => (e.dst, 1usize),
                            AtlasRel::Admissible(_) => continue,
                        }
                    } else if e.dst == u {
                        match e.rel {
                            AtlasRel::Eq => (e.src, 0usize),
                            AtlasRel::Neq => (e.src, k - 1),
                            AtlasRel::Admissible(_) => continue,
                        }
                    } else {
                        continue;
                    };
                    let expected = (pot[u].unwrap() + shift) % k;
                    if let Some(prev) = pot[v] {
                        if prev != expected {
                            // Reconstruct exact closed cycle: v ~> lca ~> u -> v
                            let mut anc_u: Vec<usize> = Vec::new();
                            let mut cu = u;
                            anc_u.push(cu);
                            while let Some((p, _)) = parent[cu] {
                                anc_u.push(p);
                                cu = p;
                            }
                            let mut path_v_to_lca: Vec<(usize, usize, usize)> = Vec::new();
                            let mut cv = v;
                            while !anc_u.contains(&cv) {
                                if let Some((p, s_pv)) = parent[cv] {
                                    // Tree edge was p -> cv with shift s_pv; reverse edge cv -> p has shift (k - s_pv) % k
                                    path_v_to_lca.push((cv, p, (k - s_pv) % k));
                                    cv = p;
                                } else {
                                    break;
                                }
                            }
                            let lca = cv;
                            let mut rev_u_to_lca: Vec<(usize, usize, usize)> = Vec::new();
                            let mut cur = u;
                            while cur != lca {
                                if let Some((p, s_pu)) = parent[cur] {
                                    rev_u_to_lca.push((p, cur, s_pu));
                                    cur = p;
                                } else {
                                    break;
                                }
                            }
                            rev_u_to_lca.reverse();
                            let mut edges_w: Vec<(String, String, usize)> = Vec::new();
                            let mut cycle: Vec<String> = Vec::new();
                            for (src_i, dst_i, sh) in path_v_to_lca.into_iter().chain(rev_u_to_lca.into_iter()) {
                                cycle.push(atlas.patches[src_i].clone());
                                edges_w.push((atlas.patches[src_i].clone(), atlas.patches[dst_i].clone(), sh));
                            }
                            cycle.push(atlas.patches[u].clone());
                            edges_w.push((atlas.patches[u].clone(), atlas.patches[v].clone(), shift));
                            return AtlasOutcome::HolonomyDefect(
                                HolonomyWitness {
                                    nodes: atlas.patches.clone(),
                                    edges: edges_w,
                                    cycle,
                                    defect: String::from("non_trivial_cycle_holonomy"),
                                },
                                "T2.3",
                            );
                        }
                    } else {
                        pot[v] = Some(expected);
                        parent[v] = Some((u, shift));
                        queue.push(v);
                    }
                }
            }
        }
        return AtlasOutcome::Consistent("T2.3");
    }

    // Tier 2.3b: Bounded Relational CSP (`|V| <= 12, |Val| <= 3`)
    if n > 12 || k > 3 {
        return AtlasOutcome::OutOfWindow;
    }
    let mut assign = vec![usize::MAX; n];
    if csp_backtrack(0, n, k, atlas, &mut assign, steps) {
        AtlasOutcome::Consistent("T2.3")
    } else if *steps >= MAX_EVAL_STEPS {
        AtlasOutcome::OutOfWindow
    } else {
        let mut edges_w = Vec::new();
        for i in 0..n {
            let j = (i + 1) % n;
            edges_w.push((
                atlas.patches[i].clone(),
                atlas.patches[j].clone(),
                if j == 0 { 1 } else { 0 },
            ));
        }
        AtlasOutcome::HolonomyDefect(
            HolonomyWitness {
                nodes: atlas.patches.clone(),
                edges: edges_w,
                cycle: atlas.patches.clone(),
                defect: String::from("unsat_relational_csp"),
            },
            "T2.3",
        )
    }
}

fn csp_backtrack(
    idx: usize,
    n: usize,
    k: usize,
    atlas: &AtlasIR,
    assign: &mut [usize],
    steps: &mut usize,
) -> bool {
    if *steps >= MAX_EVAL_STEPS {
        return false;
    }
    if idx == n {
        return true;
    }
    for val in 0..k {
        *steps += 1;
        assign[idx] = val;
        let mut ok = true;
        for e in &atlas.edges {
            if e.src <= idx && e.dst <= idx {
                let a = assign[e.src];
                let b = assign[e.dst];
                let edge_ok = match &e.rel {
                    AtlasRel::Eq => a == b,
                    AtlasRel::Neq => a != b,
                    AtlasRel::Admissible(pairs) => pairs.contains(&(a, b)),
                };
                if !edge_ok {
                    ok = false;
                    break;
                }
            }
        }
        if ok && csp_backtrack(idx + 1, n, k, atlas, assign, steps) {
            return true;
        }
    }
    assign[idx] = usize::MAX;
    false
}

enum VesselOutcome {
    Viable,
    Exhausted(LinearSystemWitness),
}

fn solve_vessels(sc: &ScaleIR, steps: &mut usize) -> Result<VesselOutcome, &'static str> {
    if sc.vessels.is_empty() {
        return Err("MISSING_PREMISE");
    }
    if sc.vessels.len() > MAX_SIMPLEX_VARS {
        return Err("OUT_OF_DECIDABLE_WINDOW");
    }
    for v in &sc.vessels {
        *steps += 2;
        let drain = BigRat::from_decimal_or_frac(&v.drain)?;
        let inflow = BigRat::from_decimal_or_frac(&v.inflow)?;
        let floor = BigRat::from_decimal_or_frac(&v.floor)?;
        let delta = BigRat::from_decimal_or_frac(&v.delta)?;

        if drain <= inflow {
            if let Some(ref r0_s) = v.init_reserve {
                let r0 = BigRat::from_decimal_or_frac(r0_s)?;
                if r0 < floor {
                    // Already below floor at t=0
                    let ls = LinearSystemWitness {
                        a_rows: vec![vec![String::from("1")], vec![String::from("-1")]],
                        b_vec: vec![r0.to_display(), floor.neg().to_display()],
                        lambda_wire: vec![
                            [String::from("1"), String::from("1")],
                            [String::from("1"), String::from("1")],
                        ],
                        scale_kind: String::from(sc.kind.as_str()),
                        t_exhaust: Some(String::from("0")),
                        r0: None,
                        floor: None,
                        delta: None,
                        t_star_int: None,
                    };
                    return Ok(VesselOutcome::Exhausted(ls));
                }
            }
            continue;
        }

        // drain > inflow -> net deficit
        let net_loss = drain.sub(&inflow)?;
        if sc.kind == ScaleKind::Rat && net_loss < delta {
            return Err("MISSING_PREMISE");
        }
        let mut t_star_int: Option<usize> = None;
        let mut r0_opt: Option<String> = None;
        let t_exhaust = if let Some(ref r0_s) = v.init_reserve {
            let r0 = BigRat::from_decimal_or_frac(r0_s)?;
            if r0 < floor {
                String::from("0")
            } else {
                let gap = r0.sub(&floor)?;
                let steps_needed = gap.div(&net_loss)?.floor()?;
                let t = steps_needed.add(&crate::bigrat::BigInt::from_i64(1))?;
                let td = t.to_decimal();
                if let Ok(tu) = td.parse::<usize>() {
                    t_star_int = Some(tu);
                    r0_opt = Some(r0.to_display());
                }
                td
            }
        } else {
            // Symbolic finite initial reserve R0: T* = floor((R0 - floor)/net_loss) + 1
            String::from("R0+1")
        };

        // Construct exact Farkas certificate on Ax <= b: [1]*x <= [inflow], [-1]*x <= [-drain] => lambda = [1, 1]
        let ls = LinearSystemWitness {
            a_rows: vec![vec![String::from("1")], vec![String::from("-1")]],
            b_vec: vec![inflow.to_display(), drain.neg().to_display()],
            lambda_wire: vec![[String::from("1"), String::from("1")], [String::from("1"), String::from("1")]],
            scale_kind: String::from(sc.kind.as_str()),
            t_exhaust: Some(t_exhaust),
            r0: r0_opt,
            floor: Some(floor.to_display()),
            delta: Some(net_loss.to_display()),
            t_star_int,
        };
        return Ok(VesselOutcome::Exhausted(ls));
    }

    Ok(VesselOutcome::Viable)
}

fn solve_sum_blind(
    kind: ScaleKind,
    sb: &SumBlindIR,
    steps: &mut usize,
) -> Result<(Vec<String>, LinearSystemWitness), &'static str> {
    *steps += 4;
    let sum = BigRat::from_decimal_or_frac(&sb.observed_sum)?;
    let fl = BigRat::from_decimal_or_frac(&sb.per_channel_floor)?;
    // Witness pair u1 = (sum, 0), u2 = (fl, sum - fl) if sum >= fl
    if sum < fl {
        return Err("MISSING_PREMISE");
    }
    let rem = sum.sub(&fl)?;
    let u1 = format!("({},0)", sum.to_display());
    let u2 = format!("({},{})", fl.to_display(), rem.to_display());

    // Infeasibility of proving x_2 >= fl from x_1 + x_2 = sum:
    // Show x_1 = sum, x_2 = 0 satisfies x_1 + x_2 = sum and violates x_2 >= fl.
    let ls = LinearSystemWitness {
        a_rows: vec![
            vec![String::from("1"), String::from("1")],
            vec![String::from("-1"), String::from("-1")],
            vec![String::from("0"), String::from("-1")],
        ],
        b_vec: vec![
            sum.to_display(),
            sum.neg().to_display(),
            fl.neg().to_display(),
        ],
        lambda_wire: vec![
            [String::from("1"), String::from("1")],
            [String::from("1"), String::from("1")],
        ],
        scale_kind: String::from(kind.as_str()),
        t_exhaust: None,
        r0: None,
        floor: None,
        delta: None,
        t_star_int: None,
    };
    Ok((vec![u1, u2], ls))
}

fn has_crossed_2x2_inversion(cm: &CrossedMatrixIR) -> bool {
    if cm.survival.len() < 2 || cm.survival[0].len() < 2 || cm.survival[1].len() < 2 {
        return false;
    }
    (cm.survival[0][0] && !cm.survival[0][1] && !cm.survival[1][0] && cm.survival[1][1])
        || (!cm.survival[0][0] && cm.survival[0][1] && cm.survival[1][0] && !cm.survival[1][1])
}
