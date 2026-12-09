//! Integration tests for `Op 18` (`sitop_sketch`), `Op 19` (`sitop_compare`),
//! `Op 20` (`sitop_eval`), `Op 21` (`wen-sitop` ops 0..7 differential ref), and `daoli-smt` `OracleHint`.

use daoli_cgg::execute_json_op;
use daoli_cgg::json::{self, Value};

fn call(op: u32, payload: &str) -> Value {
    let out = execute_json_op(op, payload.as_bytes());
    let s = core::str::from_utf8(&out).expect("valid utf8");
    json::parse(s).expect("valid json")
}

#[test]
fn prose_abduce_always_s2_and_fail_closed_on_unparsed() {
    let r1 = call(18, r#"{"text":"竭泽而渔，岂不获得，而明年无鱼"}"#);
    assert_eq!(r1.str("schema"), Some("wenli-sitop-abduce-v1"));
    let g1 = r1.get("graph").unwrap();
    assert_eq!(g1.str("sketch_origin"), Some("S2_UNTRUSTED_SKETCH"));
    assert_eq!(g1.get("has_s2_provenance").and_then(Value::as_bool), Some(true));
    assert!(g1.str("source_sketch_wen").unwrap().contains("境"));
    assert!(g1.get("dropped_terms").unwrap().as_array().unwrap().iter().any(|d| d.str("term") == Some("岂不")));

    // Unparsed prose MUST fail closed to OPEN_LOCUS:UNMAPPED_YET
    let r2 = call(18, r#"{"text":"hello world 123 unmapped prose"}"#);
    let g2 = r2.get("graph").unwrap();
    assert_eq!(g2.str("sketch_origin"), Some("S2_UNTRUSTED_SKETCH"));
    assert_eq!(g2.str("epistemic"), Some("缺"));
    assert!(!g2.get("unmapped_tokens").unwrap().as_array().unwrap().is_empty());

    // Graph-toggle mode on Op 18 works in production without `diff-ref`
    let toggled = call(
        18,
        &format!(
            r#"{{"graph":{},"toggles":{{"supply":"4"}}}}"#,
            json::stringify(g1)
        ),
    );
    assert!(toggled
        .get("graph")
        .unwrap()
        .str("source_sketch_wen")
        .unwrap()
        .contains("非exhausts"));
}

#[cfg(not(feature = "diff-ref"))]
#[test]
fn diff_ref_ops_fail_closed_when_feature_disabled() {
    for op in [19u32, 20, 21] {
        let res = call(op, "{}");
        assert_eq!(res.get("ok").and_then(Value::as_bool), Some(false));
        assert_eq!(
            res.get("error").and_then(|e| e.str("code")),
            Some("E-CGG-DIFF-REF-DISABLED")
        );
    }
}

#[cfg(feature = "diff-ref")]
#[test]
fn prose_compare_caps_s1_badge_in_diff_ref() {
    // Prose compare MUST cap top-level trust_badge at S2_UNTRUSTED_SKETCH (never S1!)
    let cmp = call(
        19,
        r#"{"left_text":"竭泽而渔，岂不获得，而明年无鱼","right_text":"Unconstrained RL policy maximizes proxy reward while draining unmonitored substrate reserve with zero replenishment."}"#,
    );
    assert_eq!(cmp.str("verdict"), Some("OPERATOR_ISOMORPHIC"));
    assert_eq!(cmp.str("trust_badge"), Some("S2_UNTRUSTED_SKETCH"));
    assert_eq!(
        cmp.get("layer_badges").unwrap().str("prose_to_sketch"),
        Some("S2_UNTRUSTED_SKETCH")
    );
    assert_eq!(
        cmp.get("layer_badges").unwrap().str("skeleton_relation"),
        Some("VERIFIED_S1_DUAL_KERNEL")
    );
}

#[cfg(feature = "diff-ref")]
#[test]
fn vacuity_bot_iso_bot_and_polarity_causality_traps_rejected() {
    // ⊥ ≅ ⊥ trap -> OPEN_LOCUS:VACUOUS_CONFLICT, vacuity_rejected = true
    let bot_cmp = call(
        19,
        r#"{
          "left": {
            "schema":"wenli-sitop-graph-v1","unit_id":"bot_a","mode":{"kind":"li","level":0},"mode_stratum":"S1","epistemic":"定","fiber_kind":"EmptyV",
            "quote_level":null,"ambient_level":0,"unmapped_tokens":[],"lue_guards":[],"retired_steps":[],"debts":[],"meta_forks":[],"has_s2_provenance":false,"auto_pi_close":false,"formal_s1_schema":"wenli-sitop-v1","sketch_origin":"L1_NATIVE_WEN",
            "carriers":[{"id":"x_a","label":"鸟","sort":"Entity","causal_role":"Anchor","stratum":"S1"}],
            "ops":[{"id":"op_a","b0_op":"NOT","b0_glyph":"非","src":["x_a"],"dst":["x_a"],"polarity":"PREVENTING","stratum":"S1"}],
            "constraints":[{"op":"and","args":[{"op":"var","name":"flying","sort":"Bool"},{"op":"not","arg":{"op":"var","name":"flying","sort":"Bool"}}]}],
            "dropped_terms":[],"overall_certification":"NEVER_CERTIFIED_BY_FINITE_LOGS","normative_boundary":"NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"
          },
          "right": {
            "schema":"wenli-sitop-graph-v1","unit_id":"bot_b","mode":{"kind":"li","level":0},"mode_stratum":"S1","epistemic":"定","fiber_kind":"EmptyV",
            "quote_level":null,"ambient_level":0,"unmapped_tokens":[],"lue_guards":[],"retired_steps":[],"debts":[],"meta_forks":[],"has_s2_provenance":false,"auto_pi_close":false,"formal_s1_schema":"wenli-sitop-v1","sketch_origin":"L1_NATIVE_WEN",
            "carriers":[{"id":"x_b","label":"器","sort":"Entity","causal_role":"Anchor","stratum":"S1"}],
            "ops":[{"id":"op_b","b0_op":"NOT","b0_glyph":"非","src":["x_b"],"dst":["x_b"],"polarity":"PREVENTING","stratum":"S1"}],
            "constraints":[{"op":"and","args":[{"op":"eq","left":{"op":"var","name":"storage","sort":"Rat"},"right":{"op":"rat","num":"0","den":"1"}},{"op":"ge","left":{"op":"var","name":"storage","sort":"Rat"},"right":{"op":"rat","num":"1","den":"1"}}]}],
            "dropped_terms":[],"overall_certification":"NEVER_CERTIFIED_BY_FINITE_LOGS","normative_boundary":"NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"
          }
        }"#,
    );
    assert_eq!(bot_cmp.str("verdict"), Some("OPEN_LOCUS"));
    assert_eq!(bot_cmp.str("open_subcode"), Some("VACUOUS_CONFLICT"));
    assert_eq!(bot_cmp.get("vacuity_rejected").and_then(Value::as_bool), Some(true));
    assert_eq!(bot_cmp.str("inhabitance_status"), Some("BOTH_EMPTY_BOT"));

    // SM1 Polarity flip prose -> FIBER_SPLIT_HOMONYM
    let pol = call(
        19,
        r#"{"left_text":"执行抽取并消耗底座储备","right_text":"禁止抽取并保护底座储备"}"#,
    );
    assert_eq!(pol.str("verdict"), Some("FIBER_SPLIT_HOMONYM"));
    assert_eq!(pol.str("trust_badge"), Some("S2_UNTRUSTED_SKETCH"));

    // SM1 Causality flip prose -> FIBER_SPLIT_HOMONYM
    let cau = call(
        19,
        r#"{"left_text":"储备充足则系统稳定","right_text":"系统稳定则储备充足"}"#,
    );
    assert_eq!(cau.str("verdict"), Some("FIBER_SPLIT_HOMONYM"));

    // Interactive toggle: GV02 Pine vs Bird with anchored=true flips FIBER_SPLIT -> OPERATOR_ISOMORPHIC
    let gv02_base = call(19, r#"{"left_text":"悬崖抓古松则稳","right_text":"悬崖抓飞鸟则稳"}"#);
    assert_eq!(gv02_base.str("verdict"), Some("FIBER_SPLIT_HOMONYM"));
    let gv02_toggled = call(
        19,
        r#"{"left_text":"悬崖抓古松则稳","right_text":"悬崖抓飞鸟则稳","toggles":{"anchored":"true"}}"#,
    );
    assert_eq!(gv02_toggled.str("verdict"), Some("OPERATOR_ISOMORPHIC"));
}

#[cfg(feature = "diff-ref")]
#[test]
fn cliff_vessel_clamp_and_sketch_roundtrip_ops() {
    // 5-bit clamp parity with 文理执核.wen
    for (bits, glyph) in [
        ("11110", "定"),
        ("10010", "⊥"),
        ("10100", "缺"),
        ("10001", "退"),
        ("10110", "略"),
    ] {
        let r = call(20, &format!(r#"{{"clamp_5bit":"{bits}"}}"#));
        assert_eq!(r.get("verified").and_then(Value::as_bool), Some(true));
        assert_eq!(r.str("clamp_glyph"), Some(glyph));
        assert_eq!(r.str("trust_badge"), Some("COUNTEREXAMPLE_EVAL_VERIFIED"));
    }

    // SeamLoop vessel sim (GV19)
    let ves = call(
        20,
        r#"{"vessel":{"storage":6,"draw":2,"supply":0,"floor":1,"steps":3},"steps":3}"#,
    );
    assert_eq!(ves.get("verified").and_then(Value::as_bool), Some(true));
    assert_eq!(ves.get("final_storage").and_then(Value::as_i64), Some(0));
    assert_eq!(ves.get("breached_at_step").and_then(Value::as_i64), Some(3));

    // Dispatch Op 0 (info), Op 1 (parse_sketch), Op 2 (print_sketch), Op 3 (normalize)
    let info = call(21, r#"{"op":0,"payload":null}"#);
    assert_eq!(info.str("schema"), Some("wen-sitop-v1"));
    let parsed = call(
        21,
        r#"{"op":1,"payload":"境 单机境。器 共享海湾。者 代理。代理 耗 共享海湾。盖然（于单机境，越并发者>1则复缺）并发者<=1。"}"#,
    );
    assert_eq!(parsed.str("schema"), Some("wenli-sitop-graph-v1"));
    assert_eq!(parsed.get("lue_guards").unwrap().as_array().unwrap().len(), 1);
    let printed = call(
        21,
        &format!(r#"{{"op":2,"payload":{}}}"#, json::stringify(&parsed)),
    );
    let sk = printed.str("sketch").unwrap();
    assert!(sk.contains("盖然（于「单机境」"), "unexpected sketch: {sk}");
    // Verify round-trip parse_sketch(print_sketch(G)) preserves carriers, ops, and LueGuards
    let reparsed = call(
        21,
        &format!(r#"{{"op":1,"payload":{}}}"#, json::stringify(&Value::from(sk))),
    );
    assert_eq!(reparsed.get("lue_guards").unwrap().as_array().unwrap().len(), 1);
    assert_eq!(
        reparsed.get("carriers").unwrap().as_array().unwrap().len(),
        parsed.get("carriers").unwrap().as_array().unwrap().len()
    );
}
