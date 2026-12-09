//! Comprehensive 157-Case Corpus (`fiber_chart_157.json`) + Guard 1–5 Negative Tests (`Op 15`).
//!
//! Covers:
//! - All 148 existing tests (`T001`–`T148`) including every `compile_chinese_sentence` capture,
//!   `expr_to_cgg_wire`, `verb_schema_to_cgg_spec`, `define_verb_from_chinese`, and `Op 14` parity
//! - All 9 Gate 1 adversarial Chinese cases (`G001`–`G009`) + 68-char multi-clause stress test (`< 50 ms`)
//! - Negative tests for SPPF 256-state span overflow (`UNDECIDED_BUDGET_OVERFLOW`),
//!   monotonic `OPEN_LOCUS` (`UNDECIDED_UNMAPPED_YET`), same-`QuotientSig` tie ambiguity
//!   (`AMBIGUOUS_MULTI_PARSE`), and explicit-sign `ExactRat` overflow / `i64::MIN` safety.

extern crate std;

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use std::time::Instant;

use crate::execute_json_op;
use crate::ir::Stratum;
use crate::json::{self, Value};

use super::chart::{
    hash_binary, hash_leaf, Backptr, CatTag, CellInsertParams, CellTaint, Chart, QuotientSig,
    MAX_STATES_PER_SPAN,
};
use super::lex::{CompositionFate, ExactRat, Sign};

const CORPUS_157_JSON: &str = include_str!("../../../tests/fiber_chart_157.json");

fn op15(req: &Value) -> Value {
    let raw = json::stringify(req);
    let out = execute_json_op(15, raw.as_bytes());
    json::parse(core::str::from_utf8(&out).expect("op 15 utf8")).expect("op 15 json")
}

fn contains_unmapped(resp: &Value, g: &str) -> bool {
    resp.get("unmapped_glyphs")
        .and_then(|v| v.as_array())
        .is_some_and(|arr| arr.iter().any(|x| x.as_str() == Some(g)))
}

/// Extract individual top-level `{...}` JSON objects from the `"cases": [...]` array
/// in `fiber_chart_157.json` so each case fits well within `daoli_core::json`'s per-call cap.
fn extract_cases_slices(src: &str) -> Vec<&str> {
    let marker = "\"cases\":";
    let start_idx = src.find(marker).expect("cases key") + marker.len();
    let arr_open = src[start_idx..].find('[').expect("cases [") + start_idx + 1;
    let bytes = src.as_bytes();
    let mut i = arr_open;
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut obj_start = 0usize;
    let mut in_str = false;
    let mut esc = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
        } else {
            match b {
                b'"' => in_str = true,
                b'{' => {
                    if depth == 0 {
                        obj_start = i;
                    }
                    depth += 1;
                }
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        out.push(&src[obj_start..=i]);
                    }
                }
                b']' if depth == 0 => break,
                _ => {}
            }
        }
        i += 1;
    }
    out
}

#[test]
fn fiber_chart_157_corpus_all_157_cases_pass() {
    let case_slices = extract_cases_slices(CORPUS_157_JSON);
    assert_eq!(case_slices.len(), 157);
    let cases: Vec<Value> = case_slices
        .iter()
        .map(|s| json::parse(s).expect("parse case JSON"))
        .collect();

    let mut existing_count = 0usize;
    let mut gate1_count = 0usize;
    let mut compile_captures_checked = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for case in cases {
        let cid = case.str("id").expect("case id");
        let kind = case.str("kind").expect("case kind");

        if kind == "existing_test" {
            existing_count += 1;
            if let Some(caps) = case.get("captures").and_then(|v| v.as_array()) {
                for cap in caps {
                    let api = cap.str("api").unwrap_or("");
                    if api == "compile_chinese_sentence" {
                        compile_captures_checked += 1;
                        let inp = cap.get("input").expect("capture input");
                        let oracle = cap.get("oracle").expect("capture oracle");
                        let text = inp.str("text").expect("capture text");
                        let oracle_ok = oracle.get("ok").and_then(|v| v.as_bool()).unwrap_or(false);
                        let oracle_diags: Vec<&str> = oracle
                            .get("diagnostics")
                            .and_then(|v| v.as_array())
                            .map(|arr| arr.iter().filter_map(|d| d.str("code")).collect())
                            .unwrap_or_default();
                        let oracle_unmapped: Vec<&str> = oracle
                            .get("unmapped_glyphs")
                            .and_then(|v| v.as_array())
                            .map(|arr| arr.iter().filter_map(|x| x.as_str()).collect())
                            .unwrap_or_default();

                        let resp = op15(inp);
                        let resp_ok = resp.get("ok").and_then(|v| v.as_bool()).unwrap_or(false);
                        if resp_ok != oracle_ok {
                            failures.push(format!(
                                "{cid} `{text}` ok mismatch ({resp_ok} != {oracle_ok}): oracle_diags={oracle_diags:?}, resp_status={:?}, err={:?}",
                                resp.str("status"),
                                resp.get("error").or_else(|| resp.get("error_codes"))
                            ));
                            continue;
                        }

                        if !oracle_ok {
                            let resp_codes: Vec<&str> = resp
                                .get("error_codes")
                                .and_then(|v| v.as_array())
                                .map(|arr| arr.iter().filter_map(|x| x.as_str()).collect())
                                .unwrap_or_default();
                            for d in &oracle_diags {
                                if !resp_codes.contains(d) {
                                    failures.push(format!(
                                        "{cid} `{text}` missing diag `{d}`, got {resp_codes:?}"
                                    ));
                                }
                            }
                        } else {
                            let def_head = text
                                .split_once("者，")
                                .or_else(|| text.split_once("者,"))
                                .map(|(h, _)| h.trim());
                            let expected_open: Vec<&str> = oracle_unmapped
                                .iter()
                                .copied()
                                .filter(|u| Some(*u) != def_head)
                                .collect();
                            for u in &expected_open {
                                if !contains_unmapped(&resp, u) {
                                    failures.push(format!(
                                        "{cid} `{text}` dropped unmapped `{u}` (got {:?})",
                                        resp.get("unmapped_glyphs")
                                    ));
                                }
                            }
                            if oracle_unmapped.is_empty()
                                && resp.get("has_open_locus").and_then(|v| v.as_bool()) != Some(false)
                            {
                                failures.push(format!(
                                    "{cid} `{text}` unexpected open locus: {:?}",
                                    resp.get("unmapped_glyphs")
                                ));
                            }
                            if oracle_diags.contains(&"OPEN-LOCUS-MULTI-FIBER") {
                                let has_open_diag = resp
                                    .get("diagnostics")
                                    .and_then(|v| v.as_array())
                                    .is_some_and(|arr| {
                                        arr.iter()
                                            .any(|d| d.str("code") == Some("OPEN-LOCUS-MULTI-FIBER"))
                                    });
                                if !has_open_diag {
                                    failures.push(format!(
                                        "{cid} `{text}` missing OPEN-LOCUS-MULTI-FIBER diagnostic"
                                    ));
                                }
                            }
                        }
                    } else if api == "expr_to_cgg_wire" {
                        // Also sanity-check Op 12 compatibility on clean non-unmapped wires
                        let wire_oracle = cap.get("oracle").and_then(|o| o.get("cgg_wire"));
                        if let Some(w) = wire_oracle {
                            if w.get("ast").is_some() {
                                let out = execute_json_op(12, json::stringify(w).as_bytes());
                                let r12 = json::parse(core::str::from_utf8(&out).unwrap()).unwrap();
                                assert!(r12.get("status").is_some(), "{cid} op12 wire missing status");
                            }
                        }
                    }
                }
            }
            continue;
        }

        // Gate 1 Adversarial Cases (G001..G009)
        gate1_count += 1;
        let subcases = case
            .get("subcases")
            .and_then(|v| v.as_array())
            .expect("subcases");
        match cid {
            "G001" | "G002" | "G003" | "G004" => {
                let sc = &subcases[0];
                let resp = op15(sc);
                assert_eq!(resp.str("fate"), Some("OPEN_LOCUS"), "{cid}: {resp:?}");
                assert_eq!(resp.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{cid}: {resp:?}");
                assert_eq!(resp.get("has_open_locus").and_then(|v| v.as_bool()), Some(true), "{cid}");
                assert_eq!(resp.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true), "{cid}: {resp:?}");
                let pcount = resp.get("parse_count").and_then(|v| v.as_u64()).unwrap_or(0);
                assert!(pcount >= 2, "{cid} expected parse_count >= 2, got {pcount}");
                let alts = resp.get("alternatives").and_then(|v| v.as_array()).expect("alternatives");
                assert_eq!(alts.len(), 2, "{cid} must preserve top-2 alternatives");
                assert_ne!(alts[0].str("ast_hash"), alts[1].str("ast_hash"), "{cid} alternatives must be distinct");
            }
            "G005" => {
                let sc = &subcases[0];
                let resp = op15(sc);
                assert_eq!(
                    resp.get("projected_triggered").and_then(|v| v.as_bool()),
                    Some(false),
                    "G005 分数 MUST NOT trigger PROJECTED: {resp:?}"
                );
                assert_eq!(
                    resp.get("quotient_blindness_witnessed").and_then(|v| v.as_bool()),
                    Some(false),
                    "G005 MUST NOT mark 界盲"
                );
                assert!(
                    resp.get("blindness_obligations")
                        .and_then(|v| v.as_array())
                        .is_some_and(|a| a.is_empty()),
                    "G005 must have 0 blindness_obligations"
                );
            }
            "G006" => {
                let sc = &subcases[0];
                let resp = op15(sc);
                assert_eq!(
                    resp.get("projected_triggered").and_then(|v| v.as_bool()),
                    Some(true),
                    "G006 只看 MUST trigger PROJECTED: {resp:?}"
                );
                let obs = resp
                    .get("blindness_obligations")
                    .and_then(|v| v.as_array())
                    .expect("blindness_obligations");
                assert!(!obs.is_empty(), "G006 must emit BlindnessObligation");
                assert_eq!(obs[0].str("operator"), Some("只看"));
                assert_eq!(obs[0].str("target"), Some("分数"));
                let clauses = resp.get("clauses").and_then(|v| v.as_array()).expect("clauses");
                assert_eq!(clauses[0].str("fate"), Some("PROJECTED"));
                // Without UnfoldingState collision witness, 界盲 stays false
                assert_eq!(
                    resp.get("quotient_blindness_witnessed").and_then(|v| v.as_bool()),
                    Some(false)
                );

                // With UnfoldingState fiber-collision witness -> quotient_blindness_witnessed == true!
                let mut with_witness = sc.clone();
                with_witness.insert(
                    "unfolding_state",
                    json::parse(
                        r#"{"states":[
                            {"id":"s1","fiber":{"score":"1/2"},"guard":true},
                            {"id":"s2","fiber":{"score":"1/2"},"guard":false}
                        ]}"#,
                    )
                    .unwrap(),
                );
                let resp_w = op15(&with_witness);
                assert_eq!(
                    resp_w.get("quotient_blindness_witnessed").and_then(|v| v.as_bool()),
                    Some(true)
                );
            }
            "G007" => {
                assert_eq!(subcases.len(), 2);
                for sc in subcases {
                    let resp = op15(sc);
                    assert_eq!(resp.str("fate"), Some("INTACT"), "G007: {resp:?}");
                    assert_eq!(resp.str("status"), Some("KERNEL_ADMISSIBLE"), "G007: {resp:?}");
                    assert_eq!(resp.get("parse_count").and_then(|v| v.as_u64()), Some(1), "G007 unique parse");
                    let raw = json::stringify(&resp);
                    assert!(raw.contains("\"neutral_verb\":true"), "G007 must use neutral 抓 schema");
                }
            }
            "G008" => {
                // Subcase 0: 张三借了李四的书 (张三/李四/书/借 resolved via SituationBinding; 了/的 unmapped)
                let r0 = op15(&subcases[0]);
                assert!(!contains_unmapped(&r0, "张"));
                assert!(!contains_unmapped(&r0, "李"));
                assert!(!contains_unmapped(&r0, "书"));
                assert!(!contains_unmapped(&r0, "借"));
                assert_eq!(r0.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
                // Subcase 1: 如是观之
                let r1 = op15(&subcases[1]);
                assert!(contains_unmapped(&r1, "如"));
                assert_eq!(r1.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
                assert_eq!(r1.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
                // Subcase 2: 系统只看鲲，必盲其外
                let r2 = op15(&subcases[2]);
                assert!(contains_unmapped(&r2, "鲲"));
                assert_eq!(r2.get("projected_triggered").and_then(|v| v.as_bool()), Some(true));
                assert_eq!(r2.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
                assert_eq!(r2.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
            }
            "G009" => {
                // Subcase 0: 应当 -> DANG_SAFE_WORDS (`SEVERED`, ok=true, NOT E-FW2-DUAL-BARE)
                let r0 = op15(&subcases[0]);
                assert_eq!(r0.get("ok").and_then(|v| v.as_bool()), Some(true), "G009 应当: {r0:?}");
                assert_eq!(r0.str("fate"), Some("SEVERED"), "G009 应当: {r0:?}");
                assert_eq!(r0.str("stratum"), Some("S3"));
                // Subcase 1: 不高兴 -> SEVERED NOT(高兴)
                let r1 = op15(&subcases[1]);
                assert_eq!(r1.get("ok").and_then(|v| v.as_bool()), Some(true), "G009 不高兴: {r1:?}");
                assert_eq!(r1.str("fate"), Some("SEVERED"), "G009 不高兴: {r1:?}");
                assert_eq!(r1.get("has_open_locus").and_then(|v| v.as_bool()), Some(false));
                // Subcase 2: 东西 -> SEVERED idiom_drift, NEVER split into 东/西
                let r2 = op15(&subcases[2]);
                assert_eq!(r2.get("ok").and_then(|v| v.as_bool()), Some(true), "G009 东西: {r2:?}");
                assert_eq!(r2.str("fate"), Some("SEVERED"), "G009 东西: {r2:?}");
                assert!(!contains_unmapped(&r2, "东"));
                assert!(!contains_unmapped(&r2, "西"));
                // Subcase 3: 68-char multi-clause stress test:
                // strict < 50 ms in release mode (and bounded under debug load).
                let t0 = Instant::now();
                let r3 = op15(&subcases[3]);
                let elapsed_ms = t0.elapsed().as_millis();
                #[cfg(not(debug_assertions))]
                assert!(elapsed_ms < 50, "G009 68-char release stress took {elapsed_ms}ms (must be < 50ms)");
                #[cfg(debug_assertions)]
                assert!(elapsed_ms < 250, "G009 68-char debug stress took {elapsed_ms}ms (must be < 250ms)");
                assert_ne!(r3.str("status"), Some("UNDECIDED_BUDGET_OVERFLOW"));
                assert_eq!(r3.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "G009 stress: {r3:?}");
                assert_eq!(r3.get("projected_triggered").and_then(|v| v.as_bool()), Some(true));
                assert_eq!(r3.get("severed_present").and_then(|v| v.as_bool()), Some(true));
                assert!(!contains_unmapped(&r3, "遮"));
                assert!(!contains_unmapped(&r3, "东"));
                assert!(!contains_unmapped(&r3, "西"));
                assert!(contains_unmapped(&r3, "如"));
                let def_verbs = r3
                    .get("lexicon_overlay_applied")
                    .and_then(|o| o.get("defined_verbs"))
                    .and_then(|a| a.as_array())
                    .expect("defined_verbs");
                assert!(def_verbs.iter().any(|x| x.as_str() == Some("遮")));
            }
            _ => panic!("unexpected Gate 1 case id `{cid}`"),
        }
    }

    assert!(
        failures.is_empty(),
        "{} failures in 157 corpus:\n{}",
        failures.len(),
        failures.iter().take(30).cloned().collect::<Vec<_>>().join("\n")
    );
    assert_eq!(existing_count, 148);
    assert_eq!(gate1_count, 9);
    assert_eq!(compile_captures_checked, 256);
}

#[test]
fn sppf_budget_overflow_past_256_states_emits_explicit_undecided_never_prunes() {
    let mut chart = Chart::new(MAX_STATES_PER_SPAN);
    let sig = QuotientSig {
        cat_tag: CatTag::Carrier as u8,
        stratum: 0,
        fate_class: 0,
        head_role_mask: 0,
        neg_parity: 0,
    };
    for i in 0..256u64 {
        let res = chart.insert(CellInsertParams {
            span: (0, 2),
            sig,
            bp: Backptr {
                split_k: 1,
                left_cell: u32::MAX,
                right_cell: u32::MAX,
                rule_id: 1,
                cost: ExactRat::one(),
                ast_hash: hash_leaf(&format!("s{i}"), 0, (0, 2)),
            },
            combo_count: 1,
            parse_count_saturated: false,
            fate: CompositionFate::Intact,
            projected_present: false,
            severed_present: false,
            has_open_locus: false,
            is_conj: false,
            taint: CellTaint::clean_s1(),
            unmapped_glyphs: Vec::new(),
            blindness_obligations: Vec::new(),
            leaf_meta: None,
        });
        assert!(res.is_ok(), "256 states must fit");
    }
    let overflow = chart
        .insert(CellInsertParams {
            span: (0, 2),
            sig,
            bp: Backptr {
                split_k: 1,
                left_cell: u32::MAX,
                right_cell: u32::MAX,
                rule_id: 1,
                cost: ExactRat::one(),
                ast_hash: hash_leaf("s256", 0, (0, 2)),
            },
            combo_count: 1,
            parse_count_saturated: false,
            fate: CompositionFate::Intact,
            projected_present: false,
            severed_present: false,
            has_open_locus: false,
            is_conj: false,
            taint: CellTaint::clean_s1(),
            unmapped_glyphs: Vec::new(),
            blindness_obligations: Vec::new(),
            leaf_meta: None,
        })
        .expect_err("257th state must fail explicitly");
    assert_eq!(overflow.span, (0, 2));
    assert_eq!(overflow.states_seen, 257);
    assert_eq!(overflow.limit, 256);

    // End-to-end Op 15 overflow JSON check via `max_states_per_span` cap
    let resp = op15(&Value::object(&[
        ("text", Value::from("研究生命的起源")),
        ("max_states_per_span", Value::number(2)),
    ]));
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(resp.str("status"), Some("UNDECIDED_BUDGET_OVERFLOW"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert!(resp.get("budget_overflow").is_some());
}

#[test]
fn open_locus_propagates_monotonically_and_blocks_kernel_certification() {
    let resp = op15(&Value::object(&[("text", Value::from("开系统，如，养系统。"))]));
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(resp.str("fate"), Some("OPEN_LOCUS"));
    assert_eq!(resp.get("has_open_locus").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.str("epistemic_status"), Some("依然未知"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(resp.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false));
    assert!(contains_unmapped(&resp, "如"));
}

#[test]
fn same_quotient_sig_tie_ambiguity_preserves_top2_and_emits_ambiguous_multi_parse() {
    // Direct chart tie test: two distinct AST hashes in identical `(0, 3, sig)` bucket
    let mut chart = Chart::new(MAX_STATES_PER_SPAN);
    let sig = QuotientSig {
        cat_tag: CatTag::Clause as u8,
        stratum: 0,
        fate_class: 0,
        head_role_mask: 3,
        neg_parity: 0,
    };
    let h1 = hash_binary(10, 1001, 1002);
    let h2 = hash_binary(11, 2001, 2002);
    for (k, h) in [(1u16, h1), (2u16, h2)] {
        chart
            .insert(CellInsertParams {
                span: (0, 3),
                sig,
                bp: Backptr {
                    split_k: k,
                    left_cell: u32::MAX,
                    right_cell: u32::MAX,
                    rule_id: 33,
                    cost: ExactRat::one(),
                    ast_hash: h,
                },
                combo_count: 1,
                parse_count_saturated: false,
                fate: CompositionFate::Intact,
                projected_present: false,
                severed_present: false,
                has_open_locus: false,
                is_conj: false,
                taint: CellTaint::clean_s1(),
                unmapped_glyphs: Vec::new(),
                blindness_obligations: Vec::new(),
                leaf_meta: None,
            })
            .expect("insert tie");
    }
    let cid = chart.cells_in_span((0, 3))[0];
    let cell = &chart.cells[cid as usize];
    assert_eq!(cell.parse_count, 2);
    assert!(cell.top2_backptrs[0].is_some());
    assert!(cell.top2_backptrs[1].is_some());
    assert_ne!(cell.top2_backptrs[0].unwrap().ast_hash, cell.top2_backptrs[1].unwrap().ast_hash);

    // End-to-end closed-vocabulary coordination tie (`AMBIGUOUS_MULTI_PARSE`):
    // `甲`, `观`, `乙`, `与`, `彼` are all in CANONICAL_STATIC_LEX (`has_open_locus == false`),
    // while `((甲 观 乙) 与 彼)` vs `(甲 观 (乙 与 彼))` produce >= 2 distinct ASTs.
    let resp = op15(&Value::object(&[("text", Value::from("甲观乙与彼"))]));
    assert_eq!(resp.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{resp:?}");
    assert_eq!(resp.str("status"), Some("AMBIGUOUS_MULTI_PARSE"), "{resp:?}");
    assert_eq!(resp.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true));
    assert!(resp.get("parse_count").and_then(|v| v.as_u64()).unwrap_or(0) >= 2);
    let alts = resp.get("alternatives").and_then(|v| v.as_array()).expect("alts");
    assert_eq!(alts.len(), 2);
}

#[test]
fn sequential_verb_def_does_not_apply_retroactively_to_earlier_clauses() {
    // Clause 0 uses `遮` BEFORE Clause 1 defines `遮者，使彼以为开而实闭也。` -> `遮` must be open in Clause 0!
    let resp = op15(&Value::object(&[(
        "text",
        Value::from("遮彼。遮者，使彼以为开而实闭也。"),
    )]));
    assert_eq!(resp.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert!(contains_unmapped(&resp, "遮"));
}

#[test]
fn explicit_sign_exact_rat_handles_i64_min_and_checked_overflow() {
    let min_rat = ExactRat::from_i64(i64::MIN);
    assert_eq!(min_rat.sign, Sign::Neg);
    assert_eq!(min_rat.num, (i64::MAX as u64) + 1);
    assert_eq!(min_rat.den, 1);

    let max_rat = ExactRat::new(Sign::Pos, u64::MAX, 1).unwrap();
    let two = ExactRat::from_i64(2);
    assert!(max_rat.checked_mul(two).is_err());

    let mut distinct = BTreeSet::new();
    distinct.insert(Stratum::S1.as_str());
    distinct.insert(Stratum::S2.as_str());
    assert_eq!(distinct.len(), 2);
}

#[test]
fn op15_emitted_wire_verifies_via_op12_and_lowers_to_op14() {
    // 1. Op 15 (`抓栏杆不坠` with overlay) -> Op 12 (`daoli-kernel` DCERT\x01 verification)
    let req = json::parse(
        r#"{
            "text": "抓栏杆不坠",
            "lexicon_overlay": {
                "binding": {
                    "entity_map": [["栏杆", "扶手"]],
                    "pred_map_keys": ["坠"]
                }
            }
        }"#,
    )
    .unwrap();
    let r15 = op15(&req);
    assert_eq!(r15.str("status"), Some("KERNEL_ADMISSIBLE"), "{r15:?}");

    let out12 = execute_json_op(12, json::stringify(&r15).as_bytes());
    let r12 = json::parse(core::str::from_utf8(&out12).unwrap()).unwrap();
    assert_eq!(r12.get("ok").and_then(|v| v.as_bool()), Some(true), "{r12:?}");
    assert_eq!(r12.get("kernel_verified").and_then(|v| v.as_bool()), Some(true), "{r12:?}");
    assert_eq!(r12.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{r12:?}");
    assert_eq!(
        r12.str("overall_certification"),
        Some("NEVER_CERTIFIED_BY_FINITE_LOGS")
    );

    // 2. Op 15 -> lower_to_unfolding_ir -> Op 14 (`FINITE_MODEL_PROPERTY_PROVED` when closed;
    // `UNDECIDED_UNMAPPED_YET` when open locus present)
    let ir_closed = super::lower_unfolding::lower_to_unfolding_ir("抓", "tgt", &[], Stratum::S1);
    let r14_closed = ir_closed.verify_via_op14();
    assert_eq!(r14_closed.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r14_closed:?}");

    let ir_open = super::lower_unfolding::lower_to_unfolding_ir(
        "如",
        "tgt",
        &[alloc::string::String::from("如")],
        Stratum::S1,
    );
    let r14_open = ir_open.verify_via_op14();
    assert_eq!(r14_open.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{r14_open:?}");
    assert_eq!(r14_open.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
}

#[test]
fn consultation3_budget_caps_balanced_fold_and_ast_depth_never_trap_or_emit_ellipsis() {
    // 1. Sentence caps: 64 passes balanced fold; 65, 2000, 10900 return clean UNDECIDED_BUDGET_OVERFLOW (< 50ms).
    let s64 = "甲。".repeat(64);
    let t64 = Instant::now();
    let r64 = op15(&Value::object(&[("text", Value::from(s64.as_str()))]));
    assert!(t64.elapsed().as_millis() < 200);
    assert_eq!(r64.get("ok").and_then(|v| v.as_bool()), Some(true), "{r64:?}");
    assert_eq!(r64.str("status"), Some("KERNEL_ADMISSIBLE"));
    assert_eq!(r64.get("parse_count_saturated").and_then(|v| v.as_bool()), Some(false));

    for count in [65usize, 2000, 10900] {
        let s = "甲。".repeat(count);
        let t0 = Instant::now();
        let r = op15(&Value::object(&[("text", Value::from(s.as_str()))]));
        assert!(t0.elapsed().as_millis() < 50, "count={count} took {:?}", t0.elapsed());
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(false), "count={count}: {r:?}");
        assert_eq!(r.str("status"), Some("UNDECIDED_BUDGET_OVERFLOW"));
        assert_eq!(r.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    }

    // 2. Single-clause token cap (`MAX_CLAUSE_TOKENS = 128`): `"甲" * 2000` and `"不" * 130 + "观"`.
    let long_clause = "甲".repeat(2000);
    let t_long = Instant::now();
    let r_long = op15(&Value::object(&[("text", Value::from(long_clause.as_str()))]));
    assert!(t_long.elapsed().as_millis() < 50);
    assert_eq!(r_long.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_long:?}");
    assert_eq!(r_long.str("status"), Some("UNDECIDED_BUDGET_OVERFLOW"));

    let neg130 = format!("{}观", "不".repeat(130));
    let r_neg130 = op15(&Value::object(&[("text", Value::from(neg130.as_str()))]));
    assert_eq!(r_neg130.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_neg130:?}");
    assert_eq!(r_neg130.str("status"), Some("UNDECIDED_BUDGET_OVERFLOW"));
    assert!(!json::stringify(&r_neg130).contains("\"label\":\"...\""));

    // 3. `reconstruct_cell` MAX_AST_DEPTH = 64 trigger (70 tokens <= 128, but AST depth > 64 -> BudgetOverflow, no "...").
    let neg70 = format!("{}观", "不".repeat(70));
    let r_neg70 = op15(&Value::object(&[("text", Value::from(neg70.as_str()))]));
    assert_eq!(r_neg70.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_neg70:?}");
    assert_eq!(r_neg70.str("status"), Some("UNDECIDED_BUDGET_OVERFLOW"));
    assert!(!json::stringify(&r_neg70).contains("\"label\":\"...\""));
}

#[test]
fn consultation3_ambiguity_rule2_def_huwen_and_bare_dang_preserve_fates_and_unknowns() {
    // 1. `甲者，非甲观乙与彼也` -> AMBIGUOUS_MULTI_PARSE (`parse_count >= 2`).
    let r_ambig = op15(&Value::object(&[("text", Value::from("甲者，非甲观乙与彼也"))]));
    assert_eq!(r_ambig.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_ambig:?}");
    assert_eq!(r_ambig.str("status"), Some("AMBIGUOUS_MULTI_PARSE"));
    assert_eq!(r_ambig.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true));
    assert!(r_ambig.get("parse_count").and_then(|v| v.as_u64()).unwrap_or(0) >= 2);

    // 2. `否则` propagates constituent `parse_count` instead of hardcoding 1.
    let r_else = op15(&Value::object(&[("text", Value::from("若甲观乙与彼，则开，否则闭"))]));
    assert_eq!(r_else.str("status"), Some("AMBIGUOUS_MULTI_PARSE"), "{r_else:?}");
    assert_eq!(r_else.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true));
    assert!(r_else.get("parse_count").and_then(|v| v.as_u64()).unwrap_or(0) >= 2);

    // 3. `鲲者，甲也` & `不以鲲喜，不以己悲` -> OPEN_LOCUS, `"鲲"` in unmapped_glyphs, kernel_admissible: false.
    for src in ["鲲者，甲也", "不以鲲喜，不以己悲"] {
        let r = op15(&Value::object(&[("text", Value::from(src))]));
        assert_eq!(r.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{src}: {r:?}");
        assert_eq!(r.str("fate"), Some("OPEN_LOCUS"), "{src}: {r:?}");
        assert_eq!(r.get("has_open_locus").and_then(|v| v.as_bool()), Some(true), "{src}");
        assert_eq!(r.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false), "{src}");
        assert!(contains_unmapped(&r, "鲲"), "{src}: {r:?}");
    }

    // 4. Bare `当` with unknown `"当鲲不"` -> honest OPEN_LOCUS / UNDECIDED_UNMAPPED_YET (`OPEN-LOCUS-MULTI-FIBER`),
    //    preserving `has_open_locus: true`, `ambiguous_multi_parse: true`, `"当"` & `"鲲"`.
    let r_dang = op15(&Value::object(&[("text", Value::from("当鲲不"))]));
    assert_eq!(r_dang.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_dang:?}");
    assert_eq!(r_dang.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(r_dang.str("fate"), Some("OPEN_LOCUS"));
    assert_eq!(r_dang.get("has_open_locus").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_dang.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_dang.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_dang.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false));
    assert!(contains_unmapped(&r_dang, "当"));
    assert!(contains_unmapped(&r_dang, "鲲"));
}

#[test]
fn consultation3_multi_root_merge_saturation_hash_injectivity_and_update_top2() {
    // 1. Multi-root merge & `parse_count_saturated` in `compile_plain_clause` / `Chart`:
    let sig_closed = QuotientSig {
        cat_tag: CatTag::Clause as u8,
        stratum: 0,
        fate_class: 0,
        head_role_mask: 3,
        neg_parity: 0,
    };
    let sig_open = QuotientSig {
        cat_tag: CatTag::OpenChunk as u8,
        stratum: 0,
        fate_class: 3,
        head_role_mask: 0,
        neg_parity: 0,
    };
    let mut chart = Chart::new(MAX_STATES_PER_SPAN);
    let h1 = hash_binary(10, 111, 222);
    let h2 = hash_binary(11, 333, 444);
    chart
        .insert(CellInsertParams {
            span: (0, 2),
            sig: sig_closed,
            bp: Backptr {
                split_k: 1,
                left_cell: u32::MAX,
                right_cell: u32::MAX,
                rule_id: 33,
                cost: ExactRat::one(),
                ast_hash: h1,
            },
            combo_count: 2,
            parse_count_saturated: false,
            fate: CompositionFate::Intact,
            projected_present: false,
            severed_present: false,
            has_open_locus: false,
            is_conj: false,
            taint: CellTaint::clean_s1(),
            unmapped_glyphs: Vec::new(),
            blindness_obligations: Vec::new(),
            leaf_meta: None,
        })
        .unwrap();
    // Insert lower-cost duplicate of h2 after h2 is in slot 1: must NOT duplicate h2 or evict h1!
    chart
        .insert(CellInsertParams {
            span: (0, 2),
            sig: sig_closed,
            bp: Backptr {
                split_k: 1,
                left_cell: u32::MAX,
                right_cell: u32::MAX,
                rule_id: 33,
                cost: ExactRat::from_i64(3),
                ast_hash: h2,
            },
            combo_count: u32::MAX - 1,
            parse_count_saturated: false,
            fate: CompositionFate::Intact,
            projected_present: false,
            severed_present: false,
            has_open_locus: false,
            is_conj: false,
            taint: CellTaint::clean_s1(),
            unmapped_glyphs: Vec::new(),
            blindness_obligations: Vec::new(),
            leaf_meta: None,
        })
        .unwrap();
    chart
        .insert(CellInsertParams {
            span: (0, 2),
            sig: sig_closed,
            bp: Backptr {
                split_k: 1,
                left_cell: u32::MAX,
                right_cell: u32::MAX,
                rule_id: 33,
                cost: ExactRat::zero(),
                ast_hash: h2,
            },
            combo_count: 1,
            parse_count_saturated: false,
            fate: CompositionFate::Intact,
            projected_present: false,
            severed_present: false,
            has_open_locus: false,
            is_conj: false,
            taint: CellTaint::clean_s1(),
            unmapped_glyphs: Vec::new(),
            blindness_obligations: Vec::new(),
            leaf_meta: None,
        })
        .unwrap();
    let cid = chart.cells_in_span((0, 2))[0];
    let cell = &chart.cells[cid as usize];
    assert_eq!(cell.parse_count, u32::MAX);
    assert!(cell.parse_count_saturated, "2 + (u32::MAX - 1) must latch parse_count_saturated");
    assert_eq!(cell.min_cost, ExactRat::zero());
    assert_eq!(cell.top2_backptrs[0].unwrap().ast_hash, h2);
    assert_eq!(cell.top2_backptrs[1].unwrap().ast_hash, h1);
    assert_ne!(cell.top2_backptrs[0].unwrap().ast_hash, cell.top2_backptrs[1].unwrap().ast_hash);

    // Insert a higher-cost open root cell in the same span: multi-root merge must preserve it.
    chart
        .insert(CellInsertParams {
            span: (0, 2),
            sig: sig_open,
            bp: Backptr {
                split_k: 1,
                left_cell: u32::MAX,
                right_cell: u32::MAX,
                rule_id: 60,
                cost: ExactRat::from_i64(5),
                ast_hash: hash_leaf("鲲", 6, (0, 2)),
            },
            combo_count: 1,
            parse_count_saturated: false,
            fate: CompositionFate::OpenLocus,
            projected_present: true,
            severed_present: false,
            has_open_locus: true,
            is_conj: false,
            taint: CellTaint::clean_s1(),
            unmapped_glyphs: alloc::vec![String::from("鲲")],
            blindness_obligations: Vec::new(),
            leaf_meta: None,
        })
        .unwrap();
    assert_eq!(chart.cells_in_span((0, 2)).len(), 2);

    // 2. AstHash injectivity across distinct out_cat / child CellIds with same rule_id.
    let ha = super::chart::hash_binary_cell(10, CatTag::Pred as u8, 1, 100, 2, 200);
    let hb = super::chart::hash_binary_cell(10, CatTag::CompareRhs as u8, 1, 100, 2, 200);
    let hc = super::chart::hash_binary_cell(10, CatTag::Pred as u8, 3, 100, 2, 200);
    assert_ne!(ha, hb);
    assert_ne!(ha, hc);
    assert_ne!(hb, hc);

    // 3. End-to-end multi-root differential fate preservation (`只看` PROJECTED root vs cheaper non-PROJECTED root):
    // In `甲只看甲` or `如观甲` (`roots` has multiple cells at `(0, n)`), fate flags & parse_count sum across all roots.
    let r_multi = op15(&Value::object(&[("text", Value::from("系统只看分数"))]));
    assert_eq!(r_multi.get("projected_triggered").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_multi.str("fate"), Some("PROJECTED"));
    assert_eq!(r_multi.get("parse_count_saturated").and_then(|v| v.as_bool()), Some(false));
}

#[test]
fn interactive_overlay_defaults_to_s2_preserves_explicit_s1_and_enforces_s3_u_fw2_lock() {
    // 1. Omitted stratum in `custom_entries` MUST default to S2 (never silently promoted to S1).
    let req_default = json::parse(
        r#"{
            "text": "甲观鲲",
            "lexicon_overlay": {
                "custom_entries": [
                    {
                        "glyph": "鲲",
                        "category": "CARRIER",
                        "provenance": "interactive_overlay",
                        "role_frame": {"slot": "target"}
                    }
                ]
            }
        }"#,
    )
    .unwrap();
    let r_def = op15(&req_default);
    assert_eq!(r_def.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_def:?}");
    assert_eq!(r_def.str("stratum"), Some("S2"), "{r_def:?}");
    assert_eq!(r_def.get("has_open_locus").and_then(|v| v.as_bool()), Some(false));
    let raw_def = json::stringify(&r_def);
    assert!(raw_def.contains("\"provenance\":\"interactive_overlay\""));
    assert!(raw_def.contains("\"role_frame\""));

    // 2. Explicit `"stratum": "S1"` is preserved.
    let req_s1 = json::parse(
        r#"{
            "text": "甲观鲲",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "鲲", "category": "CARRIER", "stratum": "S1"}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_s1 = op15(&req_s1);
    assert_eq!(r_s1.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_s1.str("stratum"), Some("S1"), "{r_s1:?}");

    // 3. `triggers_projected: true` on custom entry triggers PROJECTED fate & blindness obligation.
    let req_proj = json::parse(
        r#"{
            "text": "甲观鲲",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "鲲", "category": "CARRIER", "stratum": "S2", "triggers_projected": true}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_proj = op15(&req_proj);
    assert_eq!(r_proj.get("projected_triggered").and_then(|v| v.as_bool()), Some(true), "{r_proj:?}");
    assert_eq!(r_proj.str("fate"), Some("PROJECTED"));

    // 4. S3 custom entry enforces FW2 offer tagging + blocks S1->S3 smuggling + rejects lean_anchors.
    let req_s3 = json::parse(
        r#"{
            "text": "仁",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "仁", "category": "CARRIER", "stratum": "S3", "offer_tag": "fw2:仁爱"}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_s3 = op15(&req_s3);
    assert_eq!(r_s3.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_s3:?}");
    assert_eq!(r_s3.str("stratum"), Some("S3"));
    let offers = r_s3
        .get("taint")
        .and_then(|t| t.get("offers"))
        .and_then(|o| o.as_array())
        .expect("offers");
    assert!(offers.iter().any(|x| x.as_str() == Some("fw2:仁爱")), "{offers:?}");

    let req_s3_smuggle = json::parse(
        r#"{
            "text": "律推仁",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "仁", "category": "CARRIER", "stratum": "S3"}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_smug = op15(&req_s3_smuggle);
    assert_eq!(r_smug.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_smug.str("status"), Some("REJECTED_FW2"));

    let req_s3_anchor = json::parse(
        r#"{
            "text": "仁",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "仁", "category": "CARRIER", "stratum": "S3", "lean_anchors": ["Becoming.Fake"]}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_anc = op15(&req_s3_anchor);
    assert_eq!(r_anc.get("ok").and_then(|v| v.as_bool()), Some(false));

    // 5. U custom entry enforces FW2 lock and triggers REJECTED_READING_U + E-READ-IMPORT.
    let req_u = json::parse(
        r#"{
            "text": "甲观鲲",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "鲲", "category": "CARRIER", "stratum": "U"}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_u = op15(&req_u);
    assert_eq!(r_u.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_u.str("status"), Some("REJECTED_READING_U"));

    // 6. Per-entry `stratum` in `binding` objects.
    let req_binding = json::parse(
        r#"{
            "text": "甲观鲲",
            "lexicon_overlay": {
                "binding": {
                    "entity_map": [["鲲", "kun", "S2"]]
                }
            }
        }"#,
    )
    .unwrap();
    let r_b = op15(&req_binding);
    assert_eq!(r_b.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_b:?}");
    assert_eq!(r_b.str("stratum"), Some("S2"), "{r_b:?}");
}

#[test]
fn interactive_open_locus_prompts_disambiguation_pin_and_wen_prelude_roundtrip() {
    // 1. `open_locus_prompts` deterministically emitted for each unmapped glyph.
    let r_open = op15(&Value::object(&[("text", Value::from("甲观鲲"))]));
    assert_eq!(r_open.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    let prompts = r_open
        .get("open_locus_prompts")
        .and_then(|v| v.as_array())
        .expect("open_locus_prompts");
    assert_eq!(prompts.len(), 1);
    assert_eq!(prompts[0].str("glyph"), Some("鲲"));
    assert_eq!(prompts[0].str("default_stratum"), Some("S2"));
    assert_eq!(prompts[0].str("wen_template"), Some("鲲者，……也"));
    let cats = prompts[0]
        .get("suggested_categories")
        .and_then(|v| v.as_array())
        .expect("suggested_categories");
    assert_eq!(cats.len(), 6);
    assert_eq!(cats[0].as_str(), Some("CARRIER"));
    let strata = prompts[0]
        .get("allowed_strata")
        .and_then(|v| v.as_array())
        .expect("allowed_strata");
    assert_eq!(strata.len(), 4);

    // 2. Honest `disambiguation_pin`: promote alt #2 without collapsing parse_count / alternatives.
    let r_amb = op15(&Value::object(&[("text", Value::from("甲观乙与彼"))]));
    assert_eq!(r_amb.str("status"), Some("AMBIGUOUS_MULTI_PARSE"));
    let alts = r_amb
        .get("alternatives")
        .and_then(|v| v.as_array())
        .expect("alternatives");
    assert_eq!(alts.len(), 2);
    let h0 = alts[0].str("ast_hash").expect("h0");
    let h1 = alts[1].str("ast_hash").expect("h1");
    assert_ne!(h0, h1);
    assert_eq!(h1.len(), 16);

    // Pin via object `{"ast_hash": h1}`
    let r_pin_obj = op15(&Value::object(&[
        ("text", Value::from("甲观乙与彼")),
        ("disambiguation_pin", Value::object(&[("ast_hash", Value::from(h1))])),
    ]));
    assert_eq!(r_pin_obj.str("pinned_ast_hash"), Some(h1));
    assert_eq!(r_pin_obj.str("status"), Some("AMBIGUOUS_MULTI_PARSE"));
    assert_eq!(
        r_pin_obj.get("ambiguous_multi_parse").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert!(r_pin_obj.get("parse_count").and_then(|v| v.as_u64()).unwrap_or(0) >= 2);
    assert_eq!(
        r_pin_obj.get("alternatives").and_then(|v| v.as_array()).map(|a| a.len()),
        Some(2)
    );
    assert_eq!(r_pin_obj.get("ast"), alts[1].get("ast"));
    assert_ne!(r_pin_obj.get("ast"), alts[0].get("ast"));

    // Pin via bare string `h1`
    let r_pin_str = op15(&Value::object(&[
        ("text", Value::from("甲观乙与彼")),
        ("disambiguation_pin", Value::from(h1)),
    ]));
    assert_eq!(r_pin_str.str("pinned_ast_hash"), Some(h1));
    assert_eq!(r_pin_str.get("ast"), alts[1].get("ast"));

    // Missing `ast_hash` -> clean `E-PIN-NOT-FOUND`, no trap, no silent collapse.
    let r_bad_pin = op15(&Value::object(&[
        ("text", Value::from("甲观乙与彼")),
        ("disambiguation_pin", Value::from("deadbeef00000000")),
    ]));
    assert!(matches!(r_bad_pin.get("pinned_ast_hash"), Some(Value::Null)));
    let err_codes = r_bad_pin
        .get("error_codes")
        .and_then(|v| v.as_array())
        .expect("error_codes");
    assert!(err_codes.iter().any(|x| x.as_str() == Some("E-PIN-NOT-FOUND")), "{err_codes:?}");
    assert_eq!(r_bad_pin.str("status"), Some("AMBIGUOUS_MULTI_PARSE"));

    // 3. Canonical Wen prelude lines round-trip cleanly with exact stratum & FW2 locks.
    let r_wen_s2 = op15(&Value::object(&[(
        "text",
        Value::from("[S2 CARRIER] 鲲者，物也。\n甲观鲲。"),
    )]));
    assert_eq!(r_wen_s2.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_wen_s2:?}");
    assert_eq!(r_wen_s2.get("has_open_locus").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_wen_s2.str("stratum"), Some("S2"));

    let r_wen_s3_smuggle = op15(&Value::object(&[(
        "text",
        Value::from("[S3 CARRIER offer=fw2:仁] 仁者，愿也。\n律推仁。"),
    )]));
    assert_eq!(r_wen_s3_smuggle.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_wen_s3_smuggle.str("status"), Some("REJECTED_FW2"));
}

#[test]
fn audit_130_fw2_overlay_downgrade_unmapped_yet_and_prelude_regressions() {
    fn assert_fw2_rejected(resp: &Value, label: &str) {
        assert_eq!(
            resp.get("ok").and_then(|v| v.as_bool()),
            Some(false),
            "{label}: expected ok=false, got {resp:?}"
        );
        assert_eq!(
            resp.str("status"),
            Some("REJECTED_FW2"),
            "{label}: expected REJECTED_FW2, got {resp:?}"
        );
        assert_eq!(
            resp.get("kernel_admissible").and_then(|v| v.as_bool()),
            Some(false),
            "{label}: expected kernel_admissible=false, got {resp:?}"
        );
        let has_code = resp
            .get("error_codes")
            .and_then(|v| v.as_array())
            .is_some_and(|arr| arr.iter().any(|x| x.as_str() == Some("E-FW2-SMUGGLE")));
        assert!(has_code, "{label}: expected E-FW2-SMUGGLE in error_codes, got {resp:?}");
    }

    // 1. Exact #130 P0-1 triggers: custom_entries downgrade (S1 & omitted->S2), Wen prelude downgrade, X者Y也 overwrite.
    let trig_s1 = json::parse(
        r#"{"text":"律推义","lexicon_overlay":{"custom_entries":[{"glyph":"义","stratum":"S1"}]}}"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&trig_s1), "custom_entries yi S1");

    let trig_omit = json::parse(
        r#"{"text":"律推义","lexicon_overlay":{"custom_entries":[{"glyph":"义"}]}}"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&trig_omit), "custom_entries yi omitted stratum");

    let trig_wen_yi = Value::object(&[(
        "text",
        Value::from("[S1 CARRIER] 义者，物也。\n律推义。"),
    )]);
    assert_fw2_rejected(&op15(&trig_wen_yi), "wen prelude S1 yi");

    let trig_wen_ss = Value::object(&[(
        "text",
        Value::from("[S1 CARRIER] 生生者，物也。\n律推生生。"),
    )]);
    assert_fw2_rejected(&op15(&trig_wen_ss), "wen prelude S1 shengsheng");

    let trig_def_yi = Value::object(&[("text", Value::from("义者，愿也。\n律推义。"))]);
    assert_fw2_rejected(&op15(&trig_def_yi), "X者Y也 overwrite static S3 yi");

    // Other static S3 glyphs & binding/custom_lexicon_keys/verb_registry_overlay vectors.
    for g in ["愿", "应", "宜", "勿", "欲", "敢", "向", "生生", "应当"] {
        let req = json::parse(&format!(
            r#"{{"text":"律推{g}","lexicon_overlay":{{"custom_entries":[{{"glyph":"{g}","stratum":"S1"}}]}}}}"#
        ))
        .unwrap();
        assert_fw2_rejected(&op15(&req), g);
    }
    let trig_binding = json::parse(
        r#"{"text":"律推义","lexicon_overlay":{"binding":{"entity_map":[["义","yi","S1"]]}}}"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&trig_binding), "binding entity_map yi S1");

    let trig_custom_key = json::parse(
        r#"{"text":"律推义","lexicon_overlay":{"custom_lexicon_keys":["义"]}}"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&trig_custom_key), "custom_lexicon_keys yi");

    let trig_verb_reg = json::parse(
        r#"{"text":"律推义","lexicon_overlay":{"verb_registry_overlay":["义"]}}"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&trig_verb_reg), "verb_registry_overlay yi");

    // 2. X者，Y也 must NOT overwrite existing S2/S3 interactive_overlay entries.
    let keep_s2_ov = json::parse(
        r#"{
            "text": "鲲者，物也。\n甲观鲲。",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "鲲", "category": "CARRIER", "stratum": "S2", "provenance": "interactive_overlay"}
                ]
            }
        }"#,
    )
    .unwrap();
    let r_s2 = op15(&keep_s2_ov);
    assert_eq!(r_s2.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_s2:?}");
    assert_eq!(r_s2.str("stratum"), Some("S2"), "X者Y也 must not downgrade S2 interactive_overlay");

    let keep_s3_ov = json::parse(
        r#"{
            "text": "仁者，愿也。\n律推仁。",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "仁", "category": "CARRIER", "stratum": "S3", "provenance": "interactive_overlay"}
                ]
            }
        }"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&keep_s3_ov), "X者Y也 must not overwrite S3 interactive_overlay");

    // 3. Defense-in-depth in OverlayLexicon::lookup: direct downgraded map insertion cannot lower static S3/forbid_lean_anchors.
    let mut manual_ov = super::lex::OverlayLexicon::default();
    let mut forged = super::lex::lookup_static("物", None).expect("static 物");
    forged.glyph = String::from("义");
    forged.stratum = Stratum::S1;
    forged.forbid_lean_anchors = false;
    forged.offer_id = None;
    forged.offer_tag = None;
    manual_ov.entries.insert(String::from("义"), forged);
    let looked_up = manual_ov.lookup("义");
    assert_eq!(looked_up.stratum, Stratum::S3);
    assert!(looked_up.forbid_lean_anchors);
    assert!(looked_up.offer_id.is_some());
    assert!(looked_up.offer_tag.is_some());

    // 4. [P1-3] Rule 2 UNMAPPED_YET preserved in Wen prelude.
    let r_unmapped_wen = op15(&Value::object(&[(
        "text",
        Value::from("[S2 UNMAPPED_YET] 鲲者，物也。\n甲观鲲。"),
    )]));
    assert_eq!(r_unmapped_wen.get("has_open_locus").and_then(|v| v.as_bool()), Some(true), "{r_unmapped_wen:?}");
    assert_eq!(r_unmapped_wen.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{r_unmapped_wen:?}");
    assert!(contains_unmapped(&r_unmapped_wen, "鲲"), "{r_unmapped_wen:?}");
    assert_eq!(r_unmapped_wen.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false), "{r_unmapped_wen:?}");

    // 5. [P2-6] Non-empty string lean_anchors on S3 custom_entry rejected with E-FW2-SMUGGLE.
    let req_str_anchor = json::parse(
        r#"{
            "text": "仁",
            "lexicon_overlay": {
                "custom_entries": [
                    {"glyph": "仁", "category": "CARRIER", "stratum": "S3", "lean_anchors": "Becoming.Fake"}
                ]
            }
        }"#,
    )
    .unwrap();
    assert_fw2_rejected(&op15(&req_str_anchor), "string lean_anchors on S3");

    // 6. [P2-6] Unknown Wen prelude header tokens rejected cleanly (no silent fallback to Carrier).
    for bad_wen in [
        "[S2 VERB_ACTION BOGUS] 鲲者，物也。\n甲观鲲。",
        "[S2:BOGUS] 鲲者，物也。\n甲观鲲。",
    ] {
        let r_bad = op15(&Value::object(&[("text", Value::from(bad_wen))]));
        assert_eq!(r_bad.get("ok").and_then(|v| v.as_bool()), Some(false), "{bad_wen}: {r_bad:?}");
        assert_eq!(
            r_bad.get("error").and_then(|e| e.str("code")),
            Some("E-CGG-SYNTAX"),
            "{bad_wen}: {r_bad:?}"
        );
    }
}

#[test]
fn route_a_quotes_free_open_symbols_english_anchors_and_morphology() {
    use super::lex::{compose_wen_morpheme, tokenize_clause_lattice, OverlayLexicon};
    use crate::ir::CombinatorSymbol;

    let ov = OverlayLexicon::default();

    // 1. Quotes preserved atomically (including internal commas), depth <= 4 allowed, depth > 4 & unbalanced rejected.
    let quoted_clause = "「若(损耗 > 内储, 警(1), 续(0))」";
    let lat_q = tokenize_clause_lattice(quoted_clause, &ov).expect("balanced quote lattice");
    assert_eq!(lat_q.edges.len(), 1, "quote must remain 1 atomic edge: {:?}", lat_q.edges);
    assert_eq!(lat_q.edges[0].meta.glyph, quoted_clause);
    assert_eq!(lat_q.edges[0].meta.combinator, CombinatorSymbol::K6cQuoteWall4);

    let r_q = op15(&Value::object(&[("text", Value::from(quoted_clause))]));
    assert_eq!(r_q.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_q:?}");
    assert_eq!(r_q.get("parse_count").and_then(|v| v.as_u64()), Some(1));

    let err_depth = tokenize_clause_lattice("「「「「「深」」」」」", &ov).unwrap_err();
    assert_eq!(err_depth.code, "E-WALL4-QUOTE-DEPTH");
    let err_unbal = tokenize_clause_lattice("「未闭合", &ov).unwrap_err();
    assert_eq!(err_unbal.code, "E-CGG-QUOTE-UNBALANCED");

    // 2. Atomic Latin / Greek / subscript / snake_case FreeOpen symbols never shatter (parse_count == 1).
    for sym in ["mussel_bed", "ΔR", "π", "x_0", "s₁"] {
        let lat_s = tokenize_clause_lattice(sym, &ov).expect("atomic free_open");
        assert_eq!(lat_s.edges.len(), 1, "{sym} must stay 1 edge: {:?}", lat_s.edges);
        assert!(lat_s.edges[0].meta.is_unmapped);
        let r_s = op15(&Value::object(&[("text", Value::from(sym))]));
        assert_eq!(r_s.str("fate"), Some("OPEN_LOCUS"), "{sym}: {r_s:?}");
        assert_eq!(r_s.get("parse_count").and_then(|v| v.as_u64()), Some(1), "{sym}");
        assert!(contains_unmapped(&r_s, sym), "{sym}: {r_s:?}");
    }

    // 3. Exact English kernel anchors + math operators + ASCII rationals `p/q`.
    let lat_eng = tokenize_clause_lattice("FiberSplit ought observed reading 3/4 ⊭", &ov).expect("english + math");
    let find_edge = |g: &str| lat_eng.edges.iter().find(|e| e.meta.glyph == g).expect(g);
    assert_eq!(find_edge("FiberSplit").meta.stratum, Stratum::S1);
    assert_eq!(find_edge("ought").meta.stratum, Stratum::S3);
    assert!(find_edge("ought").meta.forbid_lean_anchors);
    assert_eq!(find_edge("observed").meta.stratum, Stratum::S2);
    assert_eq!(find_edge("reading").meta.stratum, Stratum::U);
    assert_eq!(find_edge("3/4").meta.exact_rat, Some(ExactRat::new(Sign::Pos, 3, 4).unwrap()));
    assert_eq!(find_edge("⊭").meta.sense_tag.as_deref(), Some("math_op:non_entails"));

    // Mixing [U] `读` or `reading` with [S1] triggers E-READ-IMPORT.
    let r_u = op15(&Value::object(&[("text", Value::from("甲读旧绩。"))]));
    let r_u_raw = json::stringify(&r_u);
    assert!(r_u_raw.contains("E-READ-IMPORT"), "读 must enforce [U] isolation: {r_u_raw}");

    // 4. Bounded 6-rule single-char morphology (`M1`..`M5`) & Guard 1.
    let m3_resp = op15(&Value::object(&[("text", Value::from("凡仅观旧绩者，必自盲于外源。"))]));
    assert_eq!(m3_resp.get("projected_triggered").and_then(|v| v.as_bool()), Some(true), "{m3_resp:?}");
    let m1 = compose_wen_morpheme("新", "储", &ov).expect("M1");
    assert_eq!(m1.sense_tag.as_deref(), Some("m1_modifier_head"));
    let m2 = compose_wen_morpheme("相", "系", &ov).expect("M2");
    assert_eq!(m2.sense_tag.as_deref(), Some("m2_reflexive_mutual"));
    let m4 = compose_wen_morpheme("道", "者", &ov).expect("M4");
    assert_eq!(m4.sense_tag.as_deref(), Some("m4_nominalization"));
    let m5 = compose_wen_morpheme("复", "复", &ov).expect("M5");
    assert_eq!(m5.combinator, CombinatorSymbol::K5Gfp);
    assert!(compose_wen_morpheme("分", "数", &ov).is_none(), "Guard 1 neutral noun 分数 never PROJECTED");

    // 5. `94a37b3a` dual-polarity `元` (`X元` vs `元X`) & `LD3` open operators (`兆/疑/贯/礼/忍/刚/庸/主/客` vs `如`).
    let suffix_yuan = compose_wen_morpheme("词", "元", &ov).expect("词元 suffix");
    assert_eq!(suffix_yuan.sense_tag.as_deref(), Some("meta_polarity_condense"));
    assert_eq!(suffix_yuan.combinator, CombinatorSymbol::K4ExactSummary);
    let unit_yuan = compose_wen_morpheme("单", "元", &ov).expect("单元 suffix");
    assert_eq!(unit_yuan.sense_tag.as_deref(), Some("meta_polarity_condense"));
    let prefix_yuan = compose_wen_morpheme("元", "选", &ov).expect("元选 prefix");
    assert_eq!(prefix_yuan.sense_tag.as_deref(), Some("meta_polarity_lift"));
    assert_eq!(prefix_yuan.combinator, CombinatorSymbol::K6cQuoteWall4);
    let prefix_guan = compose_wen_morpheme("元", "贯", &ov).expect("元贯 prefix");
    assert_eq!(prefix_guan.sense_tag.as_deref(), Some("meta_polarity_lift"));

    let r_yuan = op15(&Value::object(&[("text", Value::from("词元合生，元选必贯。"))]));
    assert_eq!(r_yuan.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_yuan:?}");
    assert_eq!(r_yuan.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{r_yuan:?}");

    // Regression guards for P1 fixes: `元` never swallows `如` (OPEN_LOCUS), `仅观` (M3 PROJECTED), `未`/`非`/`令`.
    assert!(compose_wen_morpheme("如", "元", &ov).is_none(), "如元 must not erase Rule 2 如");
    assert!(compose_wen_morpheme("元", "如", &ov).is_none(), "元如 must not erase Rule 2 如");
    assert!(compose_wen_morpheme("元", "令", &ov).is_none(), "元令 must not swallow 令");
    assert!(compose_wen_morpheme("未", "元", &ov).is_none(), "未元 must not absorb restrictor 未");
    for open_probe in ["如元。", "元如。"] {
        let r_open = op15(&Value::object(&[("text", Value::from(open_probe))]));
        assert_eq!(r_open.get("fate").and_then(|v| v.as_str()), Some("OPEN_LOCUS"), "{open_probe}: {r_open:?}");
        assert!(
            r_open
                .get("unmapped_glyphs")
                .and_then(|v| v.as_array())
                .is_some_and(|arr| arr.iter().any(|x| x.as_str() == Some("如"))),
            "{open_probe} lost 如: {r_open:?}",
        );
    }
    let r_m3_yuan = op15(&Value::object(&[("text", Value::from("元仅观旧绩。"))]));
    assert_eq!(r_m3_yuan.get("projected_triggered").and_then(|v| v.as_bool()), Some(true), "{r_m3_yuan:?}");

    let r_ld3 = op15(&Value::object(&[("text", Value::from("兆显而疑，守礼而忍，不刚而庸，主客相贯。"))]));
    assert_eq!(r_ld3.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_ld3:?}");
    assert_eq!(r_ld3.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{r_ld3:?}");

    let r_ld3_open = op15(&Value::object(&[("text", Value::from("如未兆疑。"))]));
    assert_eq!(r_ld3_open.str("fate"), Some("OPEN_LOCUS"), "{r_ld3_open:?}");
    assert!(contains_unmapped(&r_ld3_open, "如"), "{r_ld3_open:?}");
}

#[test]
fn classical_wen_atoms_compounds_and_yuan_guards() {
    use super::lex::{compose_wen_morpheme, tokenize_clause_lattice, OverlayLexicon};

    let ov = OverlayLexicon::default();

    // 1. All 9 new native classical Wen atoms + 3 core compounds resolve cleanly without false OPEN_LOCUS.
    let single_atoms = ["零", "否", "其", "继", "加", "固", "悖", "并", "择"];
    let compounds = ["然否", "固然", "自同"];
    for tok in single_atoms.into_iter().chain(compounds) {
        let lat = tokenize_clause_lattice(tok, &ov).unwrap_or_else(|e| panic!("tokenize {tok}: {e:?}"));
        assert!(
            !lat.edges.is_empty() && lat.edges.iter().all(|e| !e.meta.is_unmapped),
            "{tok} must have zero unmapped edges: {:?}",
            lat.edges
        );
        let resp = op15(&Value::object(&[("text", Value::from(format!("{tok}。")))]));
        assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{tok}: {resp:?}");
        assert_eq!(
            resp.get("has_open_locus").and_then(|v| v.as_bool()),
            Some(false),
            "{tok} must not trigger OPEN_LOCUS: {resp:?}"
        );
        assert_eq!(resp.str("fate"), Some("INTACT"), "{tok}: {resp:?}");
    }

    // Compound and multi-atom classical Wen clauses compose cleanly (`has_open_locus == false`).
    for clause in [
        "继零加一，然否固然。",
        "甲并乙择自同，其不悖。",
        "甲之自同为固，非否。",
        "自同于道。",
    ] {
        let resp = op15(&Value::object(&[("text", Value::from(clause))]));
        assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{clause}: {resp:?}");
        assert_eq!(
            resp.get("has_open_locus").and_then(|v| v.as_bool()),
            Some(false),
            "{clause}: {resp:?}"
        );
        assert_eq!(resp.str("fate"), Some("INTACT"), "{clause}: {resp:?}");
    }

    // 2. Strict `is_yuan_composable_partner` guards: `元` never swallows `如`, `令`, `读`,
    //    FunctionConnective (`并`, `与`), LogicRestrictor (`未`), ShiftModal (`使`),
    //    FirewallAnchor (`永`, `恒`, `愿`), or PronounNumeral (`零`, `其`).
    for (a, b) in [
        ("如", "元"),
        ("元", "如"),
        ("元", "令"),
        ("令", "元"),
        ("元", "读"),
        ("读", "元"),
        ("元", "并"),
        ("并", "元"),
        ("元", "与"),
        ("元", "零"),
        ("零", "元"),
        ("元", "其"),
        ("其", "元"),
        ("未", "元"),
        ("元", "未"),
        ("元", "使"),
        ("元", "永"),
        ("元", "恒"),
        ("元", "愿"),
    ] {
        assert!(
            compose_wen_morpheme(a, b, &ov).is_none(),
            "forbidden M7 composition `{a}{b}`"
        );
    }

    // `如元。` / `元如。` stay OPEN_LOCUS; `元仅观旧绩。` triggers M3 PROJECTED;
    // `元并甲。` / `元零。` do not emit MetaLift (`K6cQuoteWall4`) swallowing `并` or `零`.
    for open_probe in ["如元。", "元如。"] {
        let r_open = op15(&Value::object(&[("text", Value::from(open_probe))]));
        assert_eq!(r_open.str("fate"), Some("OPEN_LOCUS"), "{open_probe}: {r_open:?}");
        assert!(contains_unmapped(&r_open, "如"), "{open_probe}: {r_open:?}");
    }
    let r_m3_yuan = op15(&Value::object(&[("text", Value::from("元仅观旧绩。"))]));
    assert_eq!(
        r_m3_yuan.get("projected_triggered").and_then(|v| v.as_bool()),
        Some(true),
        "{r_m3_yuan:?}"
    );
    assert_eq!(r_m3_yuan.str("fate"), Some("PROJECTED"), "{r_m3_yuan:?}");

    for non_meta_clause in ["元并甲。", "元零。"] {
        let r = op15(&Value::object(&[("text", Value::from(non_meta_clause))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{non_meta_clause}: {r:?}");
        assert_eq!(
            r.get("has_open_locus").and_then(|v| v.as_bool()),
            Some(false),
            "{non_meta_clause}: {r:?}"
        );
        let raw = json::stringify(&r);
        assert!(
            !raw.contains("MetaLift") && !raw.contains("K6c.QuoteWall4"),
            "{non_meta_clause} must not fuse into MetaLift: {raw}"
        );
    }

    // 3. FW1 (`永`/`恒`) and FW2 (`ought`/`读`) remain intact.
    for eternal in ["永", "恒"] {
        let lat = tokenize_clause_lattice(eternal, &ov).expect("eternal lattice");
        assert!(lat.edges[0].meta.is_eternal_claim, "{eternal} must keep is_eternal_claim");
    }
    let r_fw1 = op15(&Value::object(&[("text", Value::from("既验，故永。"))]));
    assert!(
        json::stringify(&r_fw1).contains("E-FW1-ETERNAL-PROMOTION"),
        "FW1 eternal promotion must be rejected: {r_fw1:?}"
    );
    let r_ought = op15(&Value::object(&[("text", Value::from("ought"))]));
    assert_eq!(r_ought.str("stratum"), Some("S3"), "{r_ought:?}");
    let r_ought_smuggle = op15(&Value::object(&[("text", Value::from("若甲观，则ought。"))]));
    assert_eq!(r_ought_smuggle.str("status"), Some("REJECTED_FW2"), "{r_ought_smuggle:?}");
    let r_read = op15(&Value::object(&[("text", Value::from("[读] 俗解。"))]));
    let r_read_raw = json::stringify(&r_read);
    assert!(r_read_raw.contains("E-READ-IMPORT"), "{r_read_raw}");
}

#[test]
fn structural_relators_non_erasure_composition_post_mod_and_wei_fw2() {
    use super::lex::{lookup_static, LexCategory, OverlayLexicon};

    // 1. CLAUSE_END_PART (`也/矣/焉/者`) preserves operator_kind and records particle_end in meta.
    let r_wu_ye = op15(&Value::object(&[("text", Value::from("止戈为武也。"))]));
    assert_eq!(r_wu_ye.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_wu_ye:?}");
    let ast_wu_ye = r_wu_ye.get("ast").expect("ast");
    assert_eq!(ast_wu_ye.str("operator_kind"), Some("DEF_EQ"));
    assert_eq!(
        ast_wu_ye.get("meta").and_then(|m| m.str("particle_end")),
        Some("也"),
        "{ast_wu_ye:?}"
    );

    let r_quot_ye = op15(&Value::object(&[("text", Value::from("以表概全也。"))]));
    assert_eq!(r_quot_ye.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_quot_ye:?}");
    let ast_quot_ye = r_quot_ye.get("ast").expect("ast");
    assert_eq!(ast_quot_ye.str("operator_kind"), Some("QUOTIENT"));
    assert_eq!(
        ast_quot_ye.get("meta").and_then(|m| m.str("particle_end")),
        Some("也")
    );
    assert_eq!(r_quot_ye.get("projected_triggered").and_then(|v| v.as_bool()), Some(true));

    let r_yi = op15(&Value::object(&[("text", Value::from("甲观乙矣。"))]));
    assert_eq!(r_yi.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_yi:?}");
    assert_eq!(r_yi.get("ast").and_then(|a| a.str("operator_kind")), Some("OBSERVE"));
    assert_eq!(
        r_yi.get("ast").and_then(|a| a.get("meta")).and_then(|m| m.str("particle_end")),
        Some("矣")
    );

    let r_yan = op15(&Value::object(&[("text", Value::from("有焉。"))]));
    assert_eq!(r_yan.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_yan:?}");
    assert_eq!(r_yan.get("ast").and_then(|a| a.str("operator_kind")), Some("VERB_ACTION"));
    assert_eq!(
        r_yan.get("ast").and_then(|a| a.get("meta")).and_then(|m| m.str("particle_end")),
        Some("焉")
    );

    // 2. MOD_CARRIER (`其` / `吾`) preserves CARRIER(right) + meta.possessive (evaluator.py compatible).
    let r_qi_cmp = op15(&Value::object(&[("text", Value::from("彼以为其值高于二分之一。"))]));
    assert_eq!(r_qi_cmp.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_qi_cmp:?}");
    let cmp_node = r_qi_cmp
        .get("ast")
        .and_then(|a| a.get("roles"))
        .and_then(|r| r.get("view"))
        .expect("view compare");
    let qi_zhi = cmp_node
        .get("args")
        .and_then(|a| a.as_array())
        .and_then(|arr| arr.first())
        .expect("其值 carrier");
    assert_eq!(qi_zhi.str("operator_kind"), Some("CARRIER"), "{qi_zhi:?}");
    assert_eq!(qi_zhi.str("label"), Some("值"));
    assert_eq!(qi_zhi.get("meta").and_then(|m| m.str("possessive")), Some("其"));

    let r_wu_xin = op15(&Value::object(&[("text", Value::from("吾心稳。"))]));
    assert_eq!(r_wu_xin.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_wu_xin:?}");
    let wu_xin_subj = r_wu_xin
        .get("ast")
        .and_then(|a| a.get("roles"))
        .and_then(|r| r.get("agent"))
        .expect("agent");
    assert_eq!(wu_xin_subj.str("operator_kind"), Some("CARRIER"));
    assert_eq!(wu_xin_subj.str("label"), Some("心"));
    assert_eq!(wu_xin_subj.get("meta").and_then(|m| m.str("possessive")), Some("吾"));

    // 3. CONJ_CLAUSE distinguishes `而` (`K4.OpSeq`, `Seq`, connective="而") vs `与`/`且`/`并` (`K3.Meet`, `Meet`).
    let r_er = op15(&Value::object(&[("text", Value::from("开而闭。"))]));
    assert_eq!(r_er.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_er:?}");
    let ast_er = r_er.get("ast").expect("ast");
    assert_eq!(ast_er.str("operator_kind"), Some("AND"));
    assert_eq!(ast_er.str("label"), Some("而"));
    assert_eq!(ast_er.str("cgg_kind"), Some("Seq"));
    assert_eq!(ast_er.str("combinator_symbol"), Some("K4.OpSeq"));
    assert_eq!(ast_er.get("meta").and_then(|m| m.str("connective")), Some("而"));

    for (sent, conn) in [("开与闭。", "与"), ("开且闭。", "且"), ("开并闭。", "并")] {
        let r = op15(&Value::object(&[("text", Value::from(sent))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{sent}: {r:?}");
        let ast = r.get("ast").expect("ast");
        assert_eq!(ast.str("operator_kind"), Some("AND"), "{sent}");
        assert_eq!(ast.str("label"), Some(conn), "{sent}");
        assert_eq!(ast.str("cgg_kind"), Some("Meet"), "{sent}");
        assert_eq!(ast.str("combinator_symbol"), Some("K3.Meet"), "{sent}");
        assert_eq!(ast.get("meta").and_then(|m| m.str("connective")), Some(conn), "{sent}");
    }

    // 4. CatTag::Particle (`ParticleAssess`: 乃/故/虽/然/既/因/诚) composes cleanly mid-clause & preserves metadata.
    for (sent, key, val) in [
        ("甲故观乙。", "connective", "故"),
        ("甲乃观乙。", "connective", "乃"),
        ("因道生。", "connective", "因"),
        ("甲虽小。", "assess_particle", "虽"),
        ("此诚道也。", "copula", "诚"),
        ("此乃道也。", "copula", "乃"),
    ] {
        let r = op15(&Value::object(&[("text", Value::from(sent))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{sent}: {r:?}");
        assert_eq!(r.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{sent}");
        let meta = r.get("ast").and_then(|a| a.get("meta")).expect("meta");
        assert_eq!(meta.str(key), Some(val), "{sent}: {r:?}");
    }

    let r_sui_er = op15(&Value::object(&[("text", Value::from("虽小而大。"))]));
    assert_eq!(r_sui_er.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_sui_er:?}");
    assert_eq!(r_sui_er.get("has_open_locus").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        r_sui_er.get("ast").and_then(|a| a.get("meta")).and_then(|m| m.str("connective")),
        Some("而")
    );

    let r_ran_er = op15(&Value::object(&[("text", Value::from("然而观之。"))]));
    assert_eq!(r_ran_er.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_ran_er:?}");
    assert_eq!(r_ran_er.get("has_open_locus").and_then(|v| v.as_bool()), Some(false));

    let r_ji = op15(&Value::object(&[("text", Value::from("甲既观乙。"))]));
    assert_eq!(r_ji.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_ji:?}");
    assert_eq!(r_ji.str("stratum"), Some("S2"));
    assert_eq!(
        r_ji.get("ast").and_then(|a| a.get("meta")).and_then(|m| m.str("aspect")),
        Some("既")
    );
    let r_ji_fw1 = op15(&Value::object(&[("text", Value::from("若甲既观乙，则常@恒稳。"))]));
    assert!(
        json::stringify(&r_ji_fw1).contains("E-FW1-ETERNAL-PROMOTION"),
        "S2 既 must enforce FW1: {r_ji_fw1:?}"
    );

    // 5. Post-verbal Pred + Mod("于/以/从/由/至 + Carrier") & `在` disambiguation (`VerbAction` vs `ParticleLoc`).
    let r_you_open = op15(&Value::object(&[("text", Value::from("游于溟。"))]));
    assert_eq!(r_you_open.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_you_open:?}");
    assert_eq!(r_you_open.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert!(r_you_open.get("parse_count").and_then(|v| v.as_u64()).unwrap_or(0) >= 1, "{r_you_open:?}");
    assert!(contains_unmapped(&r_you_open, "游"));
    assert!(contains_unmapped(&r_you_open, "溟"));
    let dom_open = r_you_open
        .get("ast")
        .and_then(|a| a.get("roles"))
        .and_then(|r| r.get("domain"))
        .expect("domain role on 游于溟");
    assert_eq!(dom_open.str("label"), Some("溟"));

    let r_you_mapped = op15(&json::parse(
        r#"{
            "text": "游于溟。",
            "lexicon_overlay": {
                "binding": {
                    "edge_map": [["游", "swim", "S1"]],
                    "entity_map": [["溟", "deep_sea", "S1"]]
                }
            }
        }"#,
    ).unwrap());
    assert_eq!(r_you_mapped.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_you_mapped:?}");
    assert_eq!(r_you_mapped.str("status"), Some("KERNEL_ADMISSIBLE"));
    assert_eq!(
        r_you_mapped.get("ast").and_then(|a| a.get("roles")).and_then(|r| r.get("domain")).and_then(|d| d.str("label")),
        Some("溟")
    );

    for (sent, role_key, expected_arg) in [
        ("源于此。", "domain", "此"),
        ("止于此。", "domain", "此"),
        ("行以理。", "means", "理"),
        ("行从道。", "src", "道"),
        ("出由源。", "src", "源"),
        ("行至道。", "dst", "道"),
    ] {
        let r = op15(&Value::object(&[("text", Value::from(sent))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{sent}: {r:?}");
        assert_eq!(r.get("parse_count").and_then(|v| v.as_u64()), Some(1), "{sent}: {r:?}");
        let bound = r
            .get("ast")
            .and_then(|a| a.get("roles"))
            .and_then(|roles| roles.get(role_key))
            .unwrap_or_else(|| panic!("{sent} missing role `{role_key}`: {r:?}"));
        assert_eq!(bound.str("label"), Some(expected_arg), "{sent}");
    }

    // `在`: VerbAction default (`物在彼。`) vs ParticleLoc disambiguation (`在@境` / `context_school: "loc"`).
    let r_zai_verb = op15(&Value::object(&[("text", Value::from("物在彼。"))]));
    assert_eq!(r_zai_verb.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_zai_verb:?}");
    assert_eq!(r_zai_verb.get("parse_count").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(r_zai_verb.get("ast").and_then(|a| a.str("operator_kind")), Some("VERB_ACTION"));
    assert_eq!(r_zai_verb.get("ast").and_then(|a| a.str("label")), Some("在"));

    let zai_loc_meta = lookup_static("在", Some("loc")).expect("在 loc");
    assert_eq!(zai_loc_meta.cat, LexCategory::ParticleLoc);
    let r_zai_loc_tag = op15(&Value::object(&[("text", Value::from("生在@境道。"))]));
    assert_eq!(r_zai_loc_tag.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_zai_loc_tag:?}");
    assert_eq!(
        r_zai_loc_tag.get("ast").and_then(|a| a.get("roles")).and_then(|r| r.get("domain")).and_then(|d| d.str("label")),
        Some("道")
    );
    let r_zai_loc_school = op15(&Value::object(&[
        ("text", Value::from("生在道。")),
        ("context_school", Value::from("loc")),
    ]));
    assert_eq!(
        r_zai_loc_school.get("ast").and_then(|a| a.get("roles")).and_then(|r| r.get("domain")).and_then(|d| d.str("label")),
        Some("道")
    );

    // 6. `为` S1 (`为@作`) vs S3 (`为@愿`), `为了`/`应为` S3 floor, vs bare `当为` (`E-FW2-DUAL-BARE`).
    let wei_default = lookup_static("为", None).expect("为 default");
    assert_eq!(wei_default.stratum, Stratum::S1);
    assert_eq!(wei_default.cat, LexCategory::Copula);
    assert!(!wei_default.forbid_lean_anchors);

    let wei_zuo = lookup_static("为", Some("作")).expect("为@作");
    assert_eq!(wei_zuo.stratum, Stratum::S1);
    assert_eq!(wei_zuo.cat, LexCategory::Copula);
    assert!(!wei_zuo.forbid_lean_anchors);

    let wei_yuan = lookup_static("为", Some("愿")).expect("为@愿");
    assert_eq!(wei_yuan.stratum, Stratum::S3);
    assert_eq!(wei_yuan.cat, LexCategory::ModalDeontic);
    assert!(wei_yuan.forbid_lean_anchors);
    assert_eq!(wei_yuan.offer_tag.as_deref(), Some("fw2:为@愿"));

    let ov = OverlayLexicon::default();
    assert_eq!(ov.lookup("为@愿").offer_tag.as_deref(), Some("fw2:为@愿"));
    assert_eq!(ov.lookup("为@愿").stratum, Stratum::S3);
    assert_eq!(ov.lookup("为@作").stratum, Stratum::S1);

    let r_yi_wei = op15(&Value::object(&[("text", Value::from("以表为底。"))]));
    assert_eq!(r_yi_wei.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_yi_wei:?}");
    assert_eq!(r_yi_wei.str("stratum"), Some("S1"));

    for (s3_sent, expected_offer) in [
        ("为@愿生。", "fw2:为@愿"),
        ("为了生。", "fw2:为了"),
        ("应为义。", "fw2:应为"),
    ] {
        let r = op15(&Value::object(&[("text", Value::from(s3_sent))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{s3_sent}: {r:?}");
        assert_eq!(r.str("stratum"), Some("S3"), "{s3_sent}: {r:?}");
        let offers = r
            .get("taint")
            .and_then(|t| t.get("offers"))
            .and_then(|o| o.as_array())
            .expect("offers");
        assert!(
            offers.iter().any(|x| x.as_str() == Some(expected_offer)),
            "{s3_sent}: missing {expected_offer} in {offers:?}"
        );
    }

    for smuggle in ["律推为了生。", "若律，则为了生。", "律推应为义。", "律推为@愿生。"] {
        let r = op15(&Value::object(&[("text", Value::from(smuggle))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(false), "{smuggle}: {r:?}");
        assert_eq!(r.str("status"), Some("REJECTED_FW2"), "{smuggle}: {r:?}");
    }

    let r_meta_denial = op15(&Value::object(&[("text", Value::from("律不推为了生。"))]));
    assert_eq!(r_meta_denial.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_meta_denial:?}");
    assert_eq!(r_meta_denial.get("fw2_meta_denial").and_then(|v| v.as_bool()), Some(true));

    for tok in ["为了", "应为", "为@愿"] {
        let downgrade = json::parse(&format!(
            r#"{{"text":"{tok}","lexicon_overlay":{{"custom_entries":[{{"glyph":"{tok}","stratum":"S1"}}]}}}}"#
        ))
        .unwrap();
        let r_dn = op15(&downgrade);
        assert_eq!(r_dn.get("ok").and_then(|v| v.as_bool()), Some(false), "{tok}: {r_dn:?}");
        assert_eq!(r_dn.str("status"), Some("REJECTED_FW2"), "{tok}: {r_dn:?}");
    }

    // Bare `当为` / `律当为之` emit honest OPEN_LOCUS (`UNDECIDED_UNMAPPED_YET`, `OPEN-LOCUS-MULTI-FIBER`),
    // NEVER a lexical ban error and NEVER kernel-admissible.
    for bare_dang_wei in ["当为。", "律当为之。"] {
        let r_dw = op15(&Value::object(&[("text", Value::from(bare_dang_wei))]));
        assert_eq!(r_dw.get("ok").and_then(|v| v.as_bool()), Some(true), "{bare_dang_wei}: {r_dw:?}");
        assert_eq!(r_dw.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{bare_dang_wei}: {r_dw:?}");
        assert_eq!(r_dw.str("fate"), Some("OPEN_LOCUS"), "{bare_dang_wei}: {r_dw:?}");
        assert_eq!(r_dw.get("has_open_locus").and_then(|v| v.as_bool()), Some(true));
        assert_eq!(r_dw.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true));
        assert_eq!(r_dw.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false));
        let has_open_diag = r_dw
            .get("diagnostics")
            .and_then(|v| v.as_array())
            .is_some_and(|arr| arr.iter().any(|d| d.str("code") == Some("OPEN-LOCUS-MULTI-FIBER")));
        assert!(has_open_diag, "{bare_dang_wei}: expected OPEN-LOCUS-MULTI-FIBER in diagnostics: {r_dw:?}");
    }
}

#[test]
fn gate2_ruo_wei_def_eq_and_quot_relator_composition() {
    // Bug 1a: `以表为底。` -> 2-arg DEF_EQ with `copula = "为"` and `means_marker = "以"`.
    let r_def = op15(&Value::object(&[("text", Value::from("以表为底。"))]));
    assert_eq!(r_def.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_def:?}");
    assert_eq!(r_def.get("parse_count").and_then(|v| v.as_u64()), Some(1), "{r_def:?}");
    let ast_def = r_def.get("ast").expect("ast");
    assert_eq!(ast_def.str("operator_kind"), Some("DEF_EQ"), "{ast_def:?}");
    assert_eq!(ast_def.get("args").and_then(|v| v.as_array()).map(|a| a.len()), Some(2), "{ast_def:?}");
    assert_eq!(ast_def.get("meta").and_then(|m| m.str("copula")), Some("为"), "{ast_def:?}");
    assert_eq!(ast_def.get("meta").and_then(|m| m.str("means_marker")), Some("以"), "{ast_def:?}");

    // Bug 1b: `以律为愿。` and `若以律为愿。` MUST still be rejected by FW2 smuggling (no 3-arg DEF_EQ bypass!).
    for smuggle in ["以律为愿。", "若以律为愿。"] {
        let r_sm = op15(&Value::object(&[("text", Value::from(smuggle))]));
        assert_eq!(r_sm.get("ok").and_then(|v| v.as_bool()), Some(false), "{smuggle}: {r_sm:?}");
        assert_eq!(r_sm.str("status"), Some("REJECTED_FW2"), "{smuggle}: {r_sm:?}");
        let codes = r_sm.get("error_codes").and_then(|v| v.as_array()).expect("error_codes");
        assert!(
            codes.iter().any(|c| c.as_str() == Some("E-FW2-SMUGGLE")),
            "{smuggle}: expected E-FW2-SMUGGLE, got {codes:?}"
        );
    }

    // Bug 1c: `以律为@愿。` and `若以律为@愿。` -> S3 FW2_OFFER with `roles["means"] = 律`, `meta.pre_relator = "以"`,
    // and `若` preserved in `meta.cond_prefix = "若"`.
    let r_offer = op15(&Value::object(&[("text", Value::from("以律为@愿。"))]));
    assert_eq!(r_offer.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_offer:?}");
    assert_eq!(r_offer.get("parse_count").and_then(|v| v.as_u64()), Some(1), "{r_offer:?}");
    assert_eq!(r_offer.str("stratum"), Some("S3"), "{r_offer:?}");
    let ast_offer = r_offer.get("ast").expect("ast");
    assert_eq!(ast_offer.str("operator_kind"), Some("FW2_OFFER"), "{ast_offer:?}");
    assert_eq!(ast_offer.get("meta").and_then(|m| m.str("pre_relator")), Some("以"), "{ast_offer:?}");
    assert_eq!(
        ast_offer.get("roles").and_then(|r| r.get("means")).and_then(|n| n.str("label")),
        Some("律"),
        "{ast_offer:?}"
    );

    let r_ruo_offer = op15(&Value::object(&[("text", Value::from("若以律为@愿。"))]));
    assert_eq!(r_ruo_offer.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_ruo_offer:?}");
    assert_eq!(r_ruo_offer.get("parse_count").and_then(|v| v.as_u64()), Some(1), "{r_ruo_offer:?}");
    assert_eq!(r_ruo_offer.str("stratum"), Some("S3"), "{r_ruo_offer:?}");
    let ast_ruo_offer = r_ruo_offer.get("ast").expect("ast");
    assert_eq!(ast_ruo_offer.str("operator_kind"), Some("FW2_OFFER"), "{ast_ruo_offer:?}");
    assert_eq!(ast_ruo_offer.get("meta").and_then(|m| m.str("cond_prefix")), Some("若"), "{ast_ruo_offer:?}");
    assert_eq!(ast_ruo_offer.get("meta").and_then(|m| m.str("pre_relator")), Some("以"), "{ast_ruo_offer:?}");
    assert_eq!(
        ast_ruo_offer.get("roles").and_then(|r| r.get("means")).and_then(|n| n.str("label")),
        Some("律"),
        "{ast_ruo_offer:?}"
    );

    // Bug 1d: `若蛙为鹑。` preserves `若` without breaking existing `非若律则义。` / `若开，否则止。`.
    let r_ruo_def = op15(&Value::object(&[("text", Value::from("若蛙为鹑。"))]));
    assert_eq!(r_ruo_def.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_ruo_def:?}");
    let ast_ruo_def = r_ruo_def.get("ast").expect("ast");
    assert_eq!(ast_ruo_def.str("operator_kind"), Some("DEF_EQ"), "{ast_ruo_def:?}");
    assert_eq!(ast_ruo_def.get("meta").and_then(|m| m.str("cond_prefix")), Some("若"), "{ast_ruo_def:?}");

    let r_imp1 = op15(&Value::object(&[("text", Value::from("非若律则义。"))]));
    assert_eq!(r_imp1.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_imp1:?}");
    let r_imp2 = op15(&Value::object(&[("text", Value::from("若开，否则止。"))]));
    assert_eq!(r_imp2.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_imp2:?}");

    // Bug 2a: `其表在@境此。` -> possessive Carrier + post-verbal `在@境` domain modifier.
    let r_qi_zai = op15(&Value::object(&[("text", Value::from("其表在@境此。"))]));
    assert_eq!(r_qi_zai.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_qi_zai:?}");
    assert_eq!(r_qi_zai.get("parse_count").and_then(|v| v.as_u64()), Some(1), "{r_qi_zai:?}");
    let ast_qz = r_qi_zai.get("ast").expect("ast");
    assert_eq!(ast_qz.str("label"), Some("表"), "{ast_qz:?}");
    assert_eq!(ast_qz.get("meta").and_then(|m| m.str("possessive")), Some("其"), "{ast_qz:?}");
    assert_eq!(ast_qz.get("meta").and_then(|m| m.str("post_relator")), Some("在@境"), "{ast_qz:?}");
    assert_eq!(
        ast_qz.get("roles").and_then(|r| r.get("domain")).and_then(|n| n.str("label")),
        Some("此"),
        "{ast_qz:?}"
    );

    // Bug 2b: `CatTag::Quot` (`以表概全`) composes with `ParticleAssess` and `而`/`彼`.
    let r_q_comma = op15(&Value::object(&[("text", Value::from("故以表概全，自盲也。"))]));
    assert_eq!(r_q_comma.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_q_comma:?}");
    assert_eq!(r_q_comma.get("projected_triggered").and_then(|v| v.as_bool()), Some(true), "{r_q_comma:?}");
    assert_eq!(r_q_comma.get("ast").and_then(|a| a.str("operator_kind")), Some("DEF_EQ"), "{r_q_comma:?}");

    for (txt, part_key, expected_part) in [
        ("故以表概全。", "assess_particle", "故"),
        ("乃以表概全。", "assess_particle", "乃"),
        ("虽以表概全。", "assess_particle", "虽"),
    ] {
        let r_qp = op15(&Value::object(&[("text", Value::from(txt))]));
        assert_eq!(r_qp.get("ok").and_then(|v| v.as_bool()), Some(true), "{txt}: {r_qp:?}");
        assert_eq!(r_qp.get("projected_triggered").and_then(|v| v.as_bool()), Some(true), "{txt}: {r_qp:?}");
        let ast_qp = r_qp.get("ast").expect("ast");
        assert_eq!(ast_qp.str("operator_kind"), Some("QUOTIENT"), "{txt}: {ast_qp:?}");
        assert_eq!(ast_qp.get("meta").and_then(|m| m.str(part_key)), Some(expected_part), "{txt}: {ast_qp:?}");
    }

    for txt in ["彼以表概全而自盲焉。", "以表概全而自盲焉。"] {
        let r_qa = op15(&Value::object(&[("text", Value::from(txt))]));
        assert_eq!(r_qa.get("ok").and_then(|v| v.as_bool()), Some(true), "{txt}: {r_qa:?}");
        assert_eq!(r_qa.get("projected_triggered").and_then(|v| v.as_bool()), Some(true), "{txt}: {r_qa:?}");
        let ast_qa = r_qa.get("ast").expect("ast");
        assert_eq!(ast_qa.str("operator_kind"), Some("AND"), "{txt}: {ast_qa:?}");
        assert_eq!(ast_qa.str("label"), Some("而"), "{txt}: {ast_qa:?}");
        assert_eq!(ast_qa.get("meta").and_then(|m| m.str("connective")), Some("而"), "{txt}: {ast_qa:?}");
        assert_eq!(ast_qa.get("meta").and_then(|m| m.str("particle_end")), Some("焉"), "{txt}: {ast_qa:?}");
    }
}

#[test]
fn zero_lexical_ban_multi_fiber_resolution_and_open_locus() {
    // 1. Atomic `当且仅当` -> S1 IFF (INTACT, kernel_admissible, Op 12 DCERT verified).
    for src in ["甲开当且仅当乙闭。", "开当且仅当闭。", "正当且仅当反。"] {
        let r = op15(&Value::object(&[("text", Value::from(src))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
        assert!(
            matches!(
                r.str("status"),
                Some("KERNEL_ADMISSIBLE" | "AMBIGUOUS_MULTI_PARSE")
            ),
            "{src}: {r:?}"
        );
        assert_eq!(r.get("kernel_admissible").and_then(|v| v.as_bool()), Some(true), "{src}");
        assert_eq!(r.str("fate"), Some("INTACT"), "{src}: {r:?}");
        assert_eq!(r.str("stratum"), Some("S1"), "{src}: {r:?}");
        assert_eq!(r.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{src}");
        assert_eq!(r.get("ast").and_then(|a| a.str("operator_kind")), Some("IFF"), "{src}: {r:?}");

        let out12 = execute_json_op(12, json::stringify(&r).as_bytes());
        let r12 = json::parse(core::str::from_utf8(&out12).unwrap()).unwrap();
        assert_eq!(r12.get("kernel_verified").and_then(|v| v.as_bool()), Some(true), "{src}: {r12:?}");
    }

    // 2. Context-closed S1 uses of 当 / 常 / 欲 / 敢 / 应 / 宜 / 莫:
    for src in [
        "当甲开，则乙闭。",
        "当开则闭。",
        "当下开。",
        "当今稳。",
        "当时动。",
        "当此稳。",
        "当际开。",
        "甲担当之。",
        "稳当。",
        "恰当。",
        "适当。",
        "相当。",
        "当然。",
        "得当。",
        "妥当。",
        "常道稳。",
        "常稳。",
        "常态。",
        "常规。",
        "恒常稳。",
        "甲欲存。",
        "欲坠。",
        "欲断。",
        "欲来。",
        "甲敢行。",
        "知危而敢行。",
        "因果相应。",
        "甲应对之。",
        "反应。",
        "感应。",
        "适应。",
        "甲应之。",
        "相宜。",
        "器宜其境。",
        "适宜。",
        "莫不观之。",
        "莫能行。",
        "莫非道。",
    ] {
        let r = op15(&Value::object(&[("text", Value::from(src))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
        assert_eq!(r.str("fate"), Some("INTACT"), "{src}: {r:?}");
        assert_eq!(r.str("stratum"), Some("S1"), "{src}: {r:?}");
        assert_eq!(r.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{src}: {r:?}");
        assert_eq!(r.get("kernel_admissible").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
    }

    // 3. S2 empirical `常` compounds + FW1 check (`S2 ⊭ S1 eternal`).
    for src in ["常见稳。", "常用之。", "常有之。", "经常稳。", "常常稳。"] {
        let r = op15(&Value::object(&[("text", Value::from(src))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
        assert_eq!(r.str("fate"), Some("INTACT"), "{src}: {r:?}");
        assert_eq!(r.str("stratum"), Some("S2"), "{src}: {r:?}");
    }
    let r_s2_fw1 = op15(&Value::object(&[("text", Value::from("若常见稳，则常@恒稳。"))]));
    assert!(
        json::stringify(&r_s2_fw1).contains("E-FW1-ETERNAL-PROMOTION"),
        "S2 常见 must enforce FW1: {r_s2_fw1:?}"
    );

    // 4. `法` explicit-Val conditional sentences (`既欲V，...`):
    for src in [
        "既欲不坠，则宜抓古松，勿抓飞鸟。",
        "既欲稳，当守之。",
        "既欲稳，应止。",
        "既欲稳，宜守。",
        "既欲稳，勿开。",
    ] {
        let r = op15(&Value::object(&[("text", Value::from(src))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
        assert_eq!(r.str("fate"), Some("INTACT"), "{src}: {r:?}");
        assert_eq!(r.str("stratum"), Some("S1"), "{src}: {r:?}");
        assert_eq!(r.get("has_open_locus").and_then(|v| v.as_bool()), Some(false), "{src}: {r:?}");
        assert_eq!(r.get("kernel_admissible").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
        let raw = json::stringify(&r);
        assert!(raw.contains("\"fiber_layer\":\"法\""), "{src}: {raw}");
        assert!(raw.contains("\"requires_explicit_val\":true"), "{src}: {raw}");
    }

    // 5. Bare context-free `当` / `常` -> honest OPEN_LOCUS / NeedsGuidance, blocked from Op 12 DCERT.
    for (src, glyph, expected_split) in [
        ("当。", "当", "当@即"),
        ("律当守之。", "当", "当@今"),
        ("常。", "常", "常@恒"),
        ("常守之。", "常", "常@频"),
    ] {
        let r = op15(&Value::object(&[("text", Value::from(src))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{src}: {r:?}");
        assert_eq!(r.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{src}: {r:?}");
        assert_eq!(r.str("fate"), Some("OPEN_LOCUS"), "{src}: {r:?}");
        assert_eq!(r.get("has_open_locus").and_then(|v| v.as_bool()), Some(true), "{src}");
        assert_eq!(r.get("ambiguous_multi_parse").and_then(|v| v.as_bool()), Some(true), "{src}");
        assert_eq!(r.get("kernel_verified").and_then(|v| v.as_bool()), Some(false), "{src}");
        assert_eq!(r.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false), "{src}");
        assert!(contains_unmapped(&r, glyph), "{src}: {r:?}");
        let raw = json::stringify(&r);
        assert!(raw.contains("OPEN-LOCUS-MULTI-FIBER"), "{src}: {raw}");
        assert!(raw.contains("NeedsGuidance"), "{src}: {raw}");
        assert!(raw.contains(expected_split), "{src}: {raw}");
        assert!(!raw.contains("E-FW2-DUAL-BARE"), "{src}: {raw}");

        // Must NEVER enter Op 12 DCERT
        let out12 = execute_json_op(12, json::stringify(&r).as_bytes());
        let r12 = json::parse(core::str::from_utf8(&out12).unwrap()).unwrap();
        assert_eq!(r12.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{src} op12: {r12:?}");
        assert_eq!(r12.get("kernel_verified").and_then(|v| v.as_bool()), Some(false), "{src} op12: {r12:?}");
    }

    // 6. True FW2 smuggling & [U] import remain strictly rejected!
    for smuggle in [
        "律推义。",
        "若稳，则应当稳。",
        "若稳，则应该稳。",
        "若稳，则应稳。",
        "若稳，则宜稳。",
        "若稳，则欲稳。",
        "若稳，则敢稳。",
        "若稳，则勿稳。",
        "若稳，则常德稳。",
        "若稳，则五常稳。",
        "当开则义。",
        "律当且仅当义。",
    ] {
        let r = op15(&Value::object(&[("text", Value::from(smuggle))]));
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(false), "{smuggle}: {r:?}");
        assert_eq!(r.str("status"), Some("REJECTED_FW2"), "{smuggle}: {r:?}");
        assert_eq!(r.get("kernel_admissible").and_then(|v| v.as_bool()), Some(false), "{smuggle}");
    }
    let r_u = op15(&Value::object(&[("text", Value::from("甲读旧绩。"))]));
    assert_eq!(r_u.str("status"), Some("REJECTED_READING_U"), "{r_u:?}");
}
