//! `#![no_std]` + `#![forbid(unsafe_code)]`, zero-float, zero-import
//! Single-Source-of-Truth (SSOT) Wen 4.0 Live Engine & Seed Engine (`daoli-seed`).

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod analogy;
pub mod bigrat;
pub mod canon;
pub mod causal_poset;
pub mod combinator;
pub mod coprod_cover;
pub mod dag;
pub mod diff_ring;
pub mod endogenous_genesis;
pub mod interval_f7;
pub mod json;
pub mod lex;
pub mod live_engine;
pub mod ops;
pub mod parser;
pub mod precond;
pub mod quantum_f6;
pub mod sealed_slab;
pub mod solver;
pub mod stoch_f5;
pub mod trace;
pub mod yu_functor;
pub mod zi_ripple;

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::ToString;
use alloc::vec::Vec;
use crate::json::Value as V;

use crate::analogy::{parse_analogy_from_wen, parse_single_group_wen, run_analogy, GroupSpec};
use crate::canon::{
    unfold_glyph_tree, UnfoldTreeNode, CANON_VERSION, CAUSAL_POSET_FEEDBACK_OPS,
    EXEC_SANDBOX_CHRONICLE_OPS, FOUR_WALLS, FOUR_WALL_GUARDRAIL, L0_PLUS_ATOMS,
    L0_PLUS_CALCULUS_ATOMS, L0_PLUS_PLUS_QUANTUM_OPS, S0_ATOMS, SCALE_SUBOPS, VERDICTS_05,
};
use crate::live_engine::SeedEngine;
use crate::parser::{parse_classical_wen, parse_track_b_prose};
use crate::solver::{solve_ir, AtlasEdgeIR, AtlasRel, SeedFlowIR};
use crate::trace::run_step_trace;

fn err_json(code: &str, detail: &str) -> Vec<u8> {
    json::stringify(&V::object(&[
        ("ok", V::Bool(false)),
        ("verdict", V::from("缺")),
        ("firewall_code", V::from("")),
        ("boundary_subcode", V::from(code)),
        ("detail", V::from(detail)),
    ]))
    .into_bytes()
}

fn unfold_node_to_json(node: &UnfoldTreeNode) -> V {
    V::object(&[
        ("glyph", V::String(node.glyph.clone())),
        ("rank", V::number(node.rank as usize)),
        ("stratum", V::from(node.stratum.as_str())),
        ("expr", V::String(node.expr.clone())),
        ("s2_guard", V::String(node.s2_guard.clone())),
        (
            "children",
            V::Array(node.children.iter().map(unfold_node_to_json).collect()),
        ),
    ])
}

fn parse_s2_edges(v: &V) -> Vec<AtlasEdgeIR> {
    let mut out = Vec::new();
    for item in v.list("s2_edges") {
        let src = item.get("src").and_then(|x| x.usize().ok()).unwrap_or(0);
        let dst = item.get("dst").and_then(|x| x.usize().ok()).unwrap_or(0);
        let rel = match item.str("relation").unwrap_or("eq") {
            "neq" => AtlasRel::Neq,
            _ => AtlasRel::Eq,
        };
        out.push(AtlasEdgeIR { src, dst, rel });
    }
    out
}

/// Stateless dispatch for `Ops 0..9` (preserved 100% compatible) and single-shot `Ops 10..15`.
/// For persistent multi-call sessions across `Ops 10..15`, use `live_engine::SeedEngine`.
pub fn invoke_op(op: u32, input: &[u8]) -> Vec<u8> {
    if op >= 10 {
        let mut ephemeral = SeedEngine::new();
        return ephemeral.invoke_op(op, input);
    }
    invoke_legacy_op(op, input)
}

pub(crate) fn invoke_legacy_op(op: u32, input: &[u8]) -> Vec<u8> {
    if op == 0 {
        let s0_arr: Vec<V> = S0_ATOMS.iter().map(|&s| V::from(s)).collect();
        let l0p_arr: Vec<V> = L0_PLUS_ATOMS.iter().map(|&s| V::from(s)).collect();
        let l0c_arr: Vec<V> = L0_PLUS_CALCULUS_ATOMS.iter().map(|&s| V::from(s)).collect();
        let walls_arr: Vec<V> = FOUR_WALLS.iter().map(|&s| V::from(s)).collect();
        let guard_arr: Vec<V> = FOUR_WALL_GUARDRAIL.iter().map(|&s| V::from(s)).collect();
        let exec_arr: Vec<V> = EXEC_SANDBOX_CHRONICLE_OPS
            .iter()
            .map(|&s| V::from(s))
            .collect();
        let verdicts_arr: Vec<V> = VERDICTS_05.iter().map(|&s| V::from(s)).collect();
        let scale_arr: Vec<V> = SCALE_SUBOPS.iter().map(|&s| V::from(s)).collect();
        let wave1_arr: Vec<V> = CAUSAL_POSET_FEEDBACK_OPS
            .iter()
            .map(|&s| V::from(s))
            .collect();
        let wave2_arr: Vec<V> = L0_PLUS_PLUS_QUANTUM_OPS
            .iter()
            .map(|&s| V::from(s))
            .collect();
        let ops_arr: Vec<V> = [0usize, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
            .iter()
            .map(|&n| V::number(n))
            .collect();
        return json::stringify(&V::object(&[
            ("ok", V::Bool(true)),
            ("engine", V::from("daoli-seed")),
            ("version", V::from("4.0.0")),
            ("canon_version", V::from(CANON_VERSION)),
            ("trace_model", V::from("FullGlyphDelta")),
            ("axioms", V::number(0)),
            ("s0_atoms", V::Array(s0_arr)),
            ("l0_plus_atoms", V::Array(l0p_arr)),
            ("l0_plus_calculus_atoms", V::Array(l0c_arr)),
            ("causal_poset_feedback_ops", V::Array(wave1_arr)),
            ("l0_plus_plus_quantum_ops", V::Array(wave2_arr)),
            ("four_walls", V::Array(walls_arr)),
            ("four_wall_guardrail", V::Array(guard_arr)),
            ("exec_ops", V::Array(exec_arr)),
            ("verdicts", V::Array(verdicts_arr)),
            ("scale_subops", V::Array(scale_arr)),
            ("canon_layers", V::number(5)),
            ("ops", V::Array(ops_arr)),
        ]))
        .into_bytes();
    }

    let input_str = match core::str::from_utf8(input) {
        Ok(s) => s,
        Err(_) => return err_json("AMBIGUOUS_PARSE", "invalid UTF-8 input"),
    };
    let req = if input_str.trim().is_empty() {
        V::Object(BTreeMap::new())
    } else {
        match json::parse(input_str) {
            Ok(v) => v,
            Err(e) => return err_json("AMBIGUOUS_PARSE", e),
        }
    };

    match op {
        1 => {
            let text = req.str("text").or_else(|| req.str("source")).unwrap_or("");
            let simulate_shift = req.flag("simulate_shift");
            let s2_edges = parse_s2_edges(&req);
            let ir = parse_classical_wen(text, &s2_edges);
            let out = solve_ir(&ir, simulate_shift);
            json::stringify(&out.to_json()).into_bytes()
        }
        2 => {
            let text = req
                .str("text")
                .or_else(|| req.str("prose"))
                .or_else(|| req.str("source"))
                .unwrap_or("");
            let bridge = parse_track_b_prose(text);
            let out = solve_ir(&bridge.ir, false);
            json::stringify(&V::object(&[
                ("ok", V::Bool(true)),
                ("trust_badge", V::from("S2_UNTRUSTED_SKETCH")),
                ("sealable_to_dcert", V::Bool(false)),
                ("lean_anchors", V::Array(Vec::new())),
                ("never_certified_by_finite_logs", V::Bool(true)),
                (
                    "dropped_terms",
                    V::Array(
                        bridge
                            .dropped_terms
                            .into_iter()
                            .map(V::String)
                            .collect(),
                    ),
                ),
                ("draft_wen", V::String(bridge.draft_wen)),
                ("candidate_verdict", V::from(out.verdict)),
                ("verdict", V::from(out.verdict)),
                ("boundary_subcode", V::String(out.boundary_subcode)),
                ("witness", out.witness.to_json()),
            ]))
            .into_bytes()
        }
        4 => {
            let (ga, gb) = if let (Some(va), Some(vb)) = (req.get("group_a"), req.get("group_b")) {
                (GroupSpec::from_json(va), GroupSpec::from_json(vb))
            } else if let (Some(sa), Some(sb)) = (req.str("source_a"), req.str("source_b")) {
                if sb.trim().is_empty() {
                    parse_analogy_from_wen(sa)
                } else {
                    (parse_single_group_wen(sa, "A"), parse_single_group_wen(sb, "B"))
                }
            } else {
                let text = req.str("text").or_else(|| req.str("source")).unwrap_or("");
                parse_analogy_from_wen(text)
            };
            let res = run_analogy(&ga, &gb);
            json::stringify(&res.to_json()).into_bytes()
        }
        6 => {
            let simulate_shift = req.flag("simulate_shift");
            let ir = match SeedFlowIR::from_json(&req) {
                Ok(i) => i,
                Err(e) => return err_json("AMBIGUOUS_PARSE", e),
            };
            let out = solve_ir(&ir, simulate_shift);
            json::stringify(&out.to_json()).into_bytes()
        }
        7 => {
            let simulate_shift = req.flag("simulate_shift");
            let ir = if let Some(text) = req.str("text").or_else(|| req.str("source")) {
                parse_classical_wen(text, &parse_s2_edges(&req))
            } else {
                match SeedFlowIR::from_json(&req) {
                    Ok(i) => i,
                    Err(e) => return err_json("AMBIGUOUS_PARSE", e),
                }
            };
            let out = solve_ir(&ir, simulate_shift);
            let is_clean_s1 = out.verdict == "定"
                && out.stratum == crate::canon::StratumTag::S1
                && out.sealable_to_dcert
                && out.retired_chain.is_empty()
                && out.s2_guards.is_empty()
                && out.firewall_code.is_empty()
                && out.boundary_subcode.is_empty();

            if !is_clean_s1 {
                return json::stringify(&V::object(&[
                    ("ok", V::Bool(false)),
                    ("sealable", V::Bool(false)),
                    ("verdict", V::from(out.verdict)),
                    ("stratum", V::from(out.stratum.as_str())),
                    ("firewall_code", V::String(out.firewall_code)),
                    ("boundary_subcode", V::String(out.boundary_subcode)),
                    (
                        "detail",
                        V::from("S1 Clean Bridge rejected contaminated/non-DingV unit"),
                    ),
                ]))
                .into_bytes();
            }

            let fiber_ir = V::object(&[
                ("schema", V::from("wenli-fiber-ir-v1")),
                ("unit_id", V::String(ir.unit_id)),
                (
                    "mode",
                    V::object(&[("kind", V::from("li")), ("level", V::number(0))]),
                ),
                ("mode_stratum", V::from("S1")),
                ("epistemic", V::from("定")),
                ("fiber_kind", V::from("DingV")),
                ("quote_level", V::Null),
                ("ambient_level", V::Null),
                ("unmapped_tokens", V::Array(Vec::new())),
                ("lue_guards", V::Array(Vec::new())),
                ("retired_steps", V::Array(Vec::new())),
                ("debts", V::Array(Vec::new())),
                ("meta_forks", V::Array(Vec::new())),
                ("has_s2_provenance", V::Bool(false)),
                ("auto_pi_close", V::Bool(true)),
                (
                    "formal_s1_schema",
                    V::String(format!("daoli-seed:{}", out.tier)),
                ),
            ]);
            json::stringify(&V::object(&[
                ("ok", V::Bool(true)),
                ("sealable", V::Bool(true)),
                ("verdict", V::from("定")),
                ("stratum", V::from("S1")),
                ("mode_base", V::from("li(0)")),
                ("fiber_ir", fiber_ir),
            ]))
            .into_bytes()
        }
        8 => {
            let text = req.str("text").or_else(|| req.str("source")).unwrap_or("");
            let simulate_shift = req.flag("simulate_shift");
            let trace_v = run_step_trace(text, simulate_shift);
            json::stringify(&trace_v).into_bytes()
        }
        9 => {
            let glyph = req.str("glyph").unwrap_or("武");
            let depth = req
                .get("depth")
                .or_else(|| req.get("target_rank"))
                .and_then(|x| x.usize().ok())
                .unwrap_or(5)
                .min(32) as u8;
            let simulate_shift = req.flag("simulate_shift");
            let custom_defs = if let Some(text) = req.str("text").or_else(|| req.str("source")) {
                parse_classical_wen(text, &[]).def_env
            } else {
                BTreeMap::new()
            };
            let mut visited = Vec::new();
            let (tree, expanded_s0) =
                unfold_glyph_tree(glyph, depth, simulate_shift, &custom_defs, &mut visited);
            json::stringify(&V::object(&[
                ("ok", V::Bool(true)),
                ("glyph", V::String(glyph.to_string())),
                ("rank", V::number(tree.rank as usize)),
                ("stratum", V::from(tree.stratum.as_str())),
                ("tree", unfold_node_to_json(&tree)),
                ("expanded_s0", V::String(expanded_s0)),
            ]))
            .into_bytes()
        }
        _ => err_json("AMBIGUOUS_PARSE", "unsupported op code"),
    }
}
