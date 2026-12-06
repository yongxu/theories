//! `daoli-cgg`: Unified Cognitive-Generative Grammar (`CGG v3.1`) compiler +
//! Live Context Revision (`Op 6`) + Pragmatics Engine (`Op 7`) +
//! Compiler Bridge (`Op 8`) + `daoli-smt` `field_wother` Bridge (`Op 9`) +
//! `cgg-wall3-v1` `SemExpr` wire verifier (`Op 12`) + `VerbSchema` spec verifier (`Op 13`).
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats, wired directly to `daoli-kernel` & `daoli-smt`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod checker;
pub mod field_smt;
pub mod ir;
pub mod json;
pub mod live_ctx;
pub mod lower_ucic;
pub mod pragmatics;
pub mod prc2_bridge;
pub mod surface;
pub mod trajectory_ir;
pub mod unfolding_cert;
pub mod wire_v1;

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use ir::{ALL_FIBERS, ALL_OBLIGATIONS, CGGExpr, Diagnostic, SurfaceLang};
use json::Value;

pub fn compiler_bridge_manifest() -> Value {
    let ops: Vec<Value> = (1usize..=8usize).map(Value::number).collect();
    let fibers: Vec<Value> = ALL_FIBERS
        .iter()
        .map(|&f| {
            Value::object(&[
                ("id", Value::from(f.as_str())),
                ("phase_flags", f.phase_flags().to_json()),
            ])
        })
        .collect();
    let speech_acts: Vec<Value> = ["Assert", "Ask", "Commit", "Warn", "RepairZhige", "Challenge", "OfferS5"]
        .iter()
        .map(|&s| Value::from(s))
        .collect();
    let obligations: Vec<Value> = ALL_OBLIGATIONS.iter().map(|&o| Value::from(o)).collect();
    let firewall_error_codes: Vec<Value> = [
        "E-CGG-FW1-ETERNAL",
        "E-CGG-FIREWALL1-ETERNAL",
        "E-CGG-FW2-TAINT",
        "E-CGG-FW2-OFFER-BODY",
        "E-CGG-FIREWALL2-OFFER",
        "E-CGG-SILENT-NOMINALIZATION",
        "E-CGG-VALENCE-HIJACK",
        "E-CGG-DIAGONAL-SELF",
    ]
    .iter()
    .map(|&c| Value::from(c))
    .collect();
    let daoli_elab_hooks: Vec<Value> = [
        "reify_unfold_universe_lift",
        "quot_pack_blindness_witness",
        "live_ctx_revocable_expand_retract",
        "pragmatics_zhige_and_offer_s5_isolation",
    ]
    .iter()
    .map(|&h| Value::from(h))
    .collect();

    Value::object(&[
        ("ok", Value::Bool(true)),
        ("schema_version", Value::from("cgg-v3.0")),
        ("crate_name", Value::from("daoli-cgg")),
        ("wasm_exports", Value::Array(vec![
            Value::from("memory"),
            Value::from("daoli_alloc"),
            Value::from("daoli_reset"),
            Value::from("daoli_invoke"),
        ])),
        ("ops", Value::Array(ops)),
        ("fibers", Value::Array(fibers)),
        ("speech_acts", Value::Array(speech_acts)),
        ("obligations", Value::Array(obligations)),
        ("firewall_error_codes", Value::Array(firewall_error_codes)),
        ("prc2_migration", prc2_bridge::migration_summary_json()),
        ("daoli_elab_hooks", Value::Array(daoli_elab_hooks)),
        ("workspace_dropin", Value::from("cgg/daoli-cgg")),
    ])
}

pub fn compiler_bridge_manifest_v31() -> Value {
    let ops: Vec<Value> = (1usize..=9usize).map(Value::number).collect();
    let fibers: Vec<Value> = ALL_FIBERS
        .iter()
        .map(|&f| {
            Value::object(&[
                ("id", Value::from(f.as_str())),
                ("phase_flags", f.phase_flags().to_json()),
            ])
        })
        .collect();
    let speech_acts: Vec<Value> = ["Assert", "Ask", "Commit", "Warn", "RepairZhige", "Challenge", "OfferS5"]
        .iter()
        .map(|&s| Value::from(s))
        .collect();
    let obligations: Vec<Value> = ALL_OBLIGATIONS.iter().map(|&o| Value::from(o)).collect();
    let firewall_error_codes: Vec<Value> = [
        "E-CGG-FW1-ETERNAL",
        "E-CGG-FIREWALL1-ETERNAL",
        "E-CGG-FW2-TAINT",
        "E-CGG-FW2-OFFER-BODY",
        "E-CGG-FIREWALL2-OFFER",
        "E-CGG-SILENT-NOMINALIZATION",
        "E-CGG-VALENCE-HIJACK",
        "E-CGG-DIAGONAL-SELF",
        "E-CGG-CROSS-TURN-PROVENANCE",
    ]
    .iter()
    .map(|&c| Value::from(c))
    .collect();
    let daoli_elab_hooks: Vec<Value> = [
        "reify_unfold_universe_lift",
        "quot_pack_blindness_witness",
        "live_ctx_revocable_expand_retract",
        "pragmatics_zhige_and_offer_s5_isolation",
    ]
    .iter()
    .map(|&h| Value::from(h))
    .collect();

    Value::object(&[
        ("ok", Value::Bool(true)),
        ("schema_version", Value::from("cgg-v3.1")),
        ("crate_name", Value::from("daoli-cgg")),
        ("wasm_exports", Value::Array(vec![
            Value::from("memory"),
            Value::from("daoli_alloc"),
            Value::from("daoli_reset"),
            Value::from("daoli_invoke"),
        ])),
        ("ops", Value::Array(ops)),
        ("fibers", Value::Array(fibers)),
        ("speech_acts", Value::Array(speech_acts)),
        ("obligations", Value::Array(obligations)),
        ("firewall_error_codes", Value::Array(firewall_error_codes)),
        ("prc2_migration", prc2_bridge::migration_summary_json()),
        ("daoli_elab_hooks", Value::Array(daoli_elab_hooks)),
        ("workspace_dropin", Value::from("cgg/daoli-cgg")),
        ("smt_bridge", Value::from("daoli-smt")),
        ("polarity_aware_fw2", Value::Bool(true)),
        ("cross_turn_provenance", Value::Bool(true)),
        ("classical_pluralism", Value::Bool(true)),
    ])
}

pub fn compiler_bridge_manifest_wall3() -> Value {
    let combinators: Vec<Value> = ir::ALL_COMBINATOR_SYMBOLS
        .iter()
        .map(|&sym| {
            Value::object(&[
                ("const_id", Value::number(sym.const_id() as usize)),
                ("symbol", Value::from(sym.symbol_name())),
                ("group", Value::from(sym.algebra_group().as_str())),
                ("stratum", Value::from(sym.stratum().as_str())),
                ("binary", Value::Bool(sym.is_binary())),
            ])
        })
        .collect();
    Value::object(&[
        ("ok", Value::Bool(true)),
        ("schema_version", Value::from("cgg-wall3-v1")),
        ("crate_name", Value::from("daoli-cgg")),
        (
            "wall3_generators",
            Value::Array(
                ["K_1", "K_2", "K_3", "K_4", "K_5", "K_6a", "K_6b", "K_6c"]
                    .iter()
                    .map(|&g| Value::from(g))
                    .collect(),
            ),
        ),
        ("const_id_count", Value::number(ir::ALL_COMBINATOR_SYMBOLS.len())),
        ("combinator_symbols", Value::Array(combinators)),
        (
            "strata",
            Value::Array(
                ["S1", "S2", "S3", "U"]
                    .iter()
                    .map(|&s| Value::from(s))
                    .collect(),
            ),
        ),
        ("u_isolated", Value::Bool(true)),
        ("role_retraction", Value::from("23->11->8")),
    ])
}

pub fn compiler_bridge_manifest_for(v: &Value) -> Value {
    if v.str("version") == Some("wall3") || v.str("schema_version") == Some("cgg-wall3-v1") {
        compiler_bridge_manifest_wall3()
    } else if v.str("version") == Some("3.1")
        || v.str("schema_version") == Some("cgg-v3.1")
        || v.get("v31").and_then(|x| x.as_bool()) == Some(true)
    {
        compiler_bridge_manifest_v31()
    } else {
        compiler_bridge_manifest()
    }
}

pub fn execute_json_op(op: u32, input: &[u8]) -> Vec<u8> {
    let res = (|| -> Result<Value, Diagnostic> {
        let s = core::str::from_utf8(input)
            .map_err(|_| Diagnostic::err("E-CGG-SYNTAX", "Invalid UTF-8 input"))?;
        let v = json::parse(s).map_err(|code| Diagnostic::err(code, "JSON parse error"))?;
        match op {
            // Op 1: Parse + Check + Tri-Surface round-trip
            1 => {
                let lang_str = v.str("surface").unwrap_or("zh");
                let lang = SurfaceLang::from_str(lang_str).ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", format!("Unknown surface `{lang_str}`"))
                })?;
                let src = v.str("source").ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", "Missing `source` field")
                })?;
                let ast = surface::parse(lang, src)?;
                let report = checker::check(&ast);
                let zh_out = surface::print(SurfaceLang::Zh, &ast);
                let math_out = surface::print(SurfaceLang::Math, &ast);
                let ascii_out = surface::print(SurfaceLang::Ascii, &ast);
                // Verify tri-surface round-trip parity inside compiler
                let rt_zh = surface::parse(SurfaceLang::Zh, &zh_out)?;
                let rt_math = surface::parse(SurfaceLang::Math, &math_out)?;
                let rt_ascii = surface::parse(SurfaceLang::Ascii, &ascii_out)?;
                let roundtrip_ok = rt_zh == ast && rt_math == ast && rt_ascii == ast;
                Ok(Value::object(&[
                    ("ok", Value::Bool(report.ok && roundtrip_ok)),
                    ("roundtrip_ok", Value::Bool(roundtrip_ok)),
                    ("report", report.to_json()),
                    (
                        "surfaces",
                        Value::object(&[
                            ("zh", Value::from(zh_out.as_str())),
                            ("math", Value::from(math_out.as_str())),
                            ("ascii", Value::from(ascii_out.as_str())),
                        ]),
                    ),
                ]))
            }
            // Op 2: Translate between surfaces
            2 => {
                let from_str = v.str("from").unwrap_or("zh");
                let to_str = v.str("to").unwrap_or("math");
                let from = SurfaceLang::from_str(from_str).ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", format!("Unknown surface `{from_str}`"))
                })?;
                let to = SurfaceLang::from_str(to_str).ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", format!("Unknown surface `{to_str}`"))
                })?;
                let src = v.str("source").ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", "Missing `source` field")
                })?;
                let ast = surface::parse(from, src)?;
                let out = surface::print(to, &ast);
                Ok(Value::object(&[
                    ("ok", Value::Bool(true)),
                    ("output", Value::from(out.as_str())),
                ]))
            }
            // Op 3: Compile & verify real `daoli-kernel` DCERT\x01 + Lean 4 export
            3 => {
                let lang_str = v.str("surface").unwrap_or("zh");
                let lang = SurfaceLang::from_str(lang_str).ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", format!("Unknown surface `{lang_str}`"))
                })?;
                let src = v.str("source").ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", "Missing `source` field")
                })?;
                let ast = surface::parse(lang, src)?;
                let bundle = lower_ucic::compile_and_verify_kernel(&ast)?;
                Ok(bundle.to_json())
            }
            // Op 4: PRC2 AB/BA compound resolution + migration summary
            4 => {
                if v.str("mode") == Some("migration_summary") {
                    return Ok(prc2_bridge::migration_summary_json());
                }
                let compound = v.str("compound").ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", "Missing `compound` field")
                })?;
                Ok(prc2_bridge::resolve_ab_compound(compound).to_json())
            }
            // Op 5: Stratified order tower check (explicit multi-stage list)
            5 => {
                let lang_str = v.str("surface").unwrap_or("zh");
                let lang = SurfaceLang::from_str(lang_str).ok_or_else(|| {
                    Diagnostic::err("E-CGG-SYNTAX", format!("Unknown surface `{lang_str}`"))
                })?;
                let stages_val = v
                    .get("stages")
                    .and_then(|x| x.as_array())
                    .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `stages` array"))?;
                let mut orders = Vec::new();
                let mut prev: Option<u32> = None;
                let mut strictly_ascending = true;
                for item in stages_val {
                    let src = item.as_str().ok_or_else(|| {
                        Diagnostic::err("E-CGG-SYNTAX", "Stage entry must be string")
                    })?;
                    let ast: CGGExpr = surface::parse(lang, src)?;
                    let rep = checker::check(&ast);
                    if !rep.ok {
                        return Err(rep
                            .errors
                            .into_iter()
                            .next()
                            .unwrap_or_else(|| Diagnostic::err("E-CGG-ILL-TYPED", "Stage failed")));
                    }
                    if let Some(p) = prev {
                        if rep.order_level <= p {
                            strictly_ascending = false;
                        }
                    }
                    prev = Some(rep.order_level);
                    orders.push(Value::number(rep.order_level as usize));
                }
                Ok(Value::object(&[
                    ("ok", Value::Bool(strictly_ascending)),
                    ("strictly_ascending", Value::Bool(strictly_ascending)),
                    ("order_levels", Value::Array(orders)),
                ]))
            }
            // Op 6: Live Cognition Context Revision (破界 refinement & revocable rollback)
            6 => live_ctx::revise_context(&v),
            // Op 7: Shared-Context Pragmatics & Utterance Engine (Objective #3)
            7 => pragmatics::execute_pragmatics(&v),
            // Op 8: Compiler Bridge Manifest (v3.0 default for G92 parity; v3.1 on {"version":"3.1"})
            8 => Ok(compiler_bridge_manifest_for(&v)),
            // Op 9: `field_smt_check` (wires `field_wother` & multi-premise checks into `daoli-smt`)
            9 => field_smt::execute_field_smt_check(&v),
            // Op 10: Direct `cgg-v3.1` manifest
            10 => Ok(compiler_bridge_manifest_v31()),
            // Op 11: Converged Wall 3 (`K_1..K_5 + K_6a/b/c`, `ConstId 1..23`, `23->11->8`) manifest
            11 => Ok(compiler_bridge_manifest_wall3()),
            // Op 12: `cgg-wall3-v1` wire (Python `SemExpr`) -> FW2 re-check -> Rule 2 ->
            // `lower_ucic` -> independent `daoli-kernel` DCERT verification
            12 => wire_v1::execute_wire_op(&v),
            // Op 13: `cgg-wall3-v1` `VerbSchema` spec (`bridge_cgg.verb_schema_to_cgg_spec`)
            // -> syntax / exact rationals -> FW2 -> Rule 2 -> `[U]` -> obligation/effect
            // signature lowered via `lower_ucic` -> independent `daoli-kernel` DCERT verification
            13 => wire_v1::execute_verb_schema_wire_op(&v),
            // Op 14: `cgg-wall3-v1` immanent unfolding & transition certification (`thm_unfolding_step`,
            // `thm_uncoupled_invariance`, `thm_conditional_non_disturbance`, `thm_open_future_or_capture`)
            14 => Ok(unfolding_cert::execute_verb_transition_cert_op(&v)),
            _ => Err(Diagnostic::err("E-CGG-SYNTAX", String::from("Unknown op"))),
        }
    })();

    let out_val = match res {
        Ok(v) => v,
        Err(d) => Value::object(&[
            ("ok", Value::Bool(false)),
            ("error", d.to_json()),
        ]),
    };
    json::stringify(&out_val).into_bytes()
}
