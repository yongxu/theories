//! Focused integration tests over `daoli_wen_native_wasm::invoke_bytes`
//! covering the General `.gwen` elegance upgrade (implicits, imports,
//! G2 implicit-drift detection, and `daoli-wen-dong` recheck on `elegant_showcase.gwen`).

use daoli_wen_native_wasm::json::{parse_json, JsonVal, JsonWriter};
use daoli_wen_native_wasm::{
    invoke_bytes, OP_COMPARE_BUNDLES, OP_COMPILE_GENERAL, OP_DONG_ASK_RECHECK,
};

const ELEGANT_SHOWCASE: &str = include_str!("../../../examples/general/elegant_showcase.gwen");

fn parse_resp(bytes: &[u8]) -> (String, JsonVal) {
    let text = String::from_utf8(bytes.to_vec()).expect("valid utf-8 JSON response");
    let val = parse_json(bytes).unwrap_or_else(|e| panic!("invalid JSON ({e}): {text}"));
    (text, val)
}

#[test]
fn op_compile_general_elegant_showcase_exposes_implicits_and_imports() {
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "source");
    req.push_str(ELEGANT_SHOWCASE);
    req.push_raw("}");

    let (text, val) = parse_resp(&invoke_bytes(OP_COMPILE_GENERAL, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert!(
        text.contains("\"active_implicits\""),
        "expected active_implicits key in response: {text}"
    );
    assert!(
        text.contains("\"imported_chapters\""),
        "expected imported_chapters key in response: {text}"
    );
    assert!(
        text.contains("通用记法"),
        "expected 通用记法 import in response: {text}"
    );
    let imports = val
        .get("imported_chapters")
        .and_then(JsonVal::as_arr)
        .expect("imported_chapters array");
    assert!(
        imports.iter().any(|v| v.as_str() == Some("通用记法")),
        "expected 通用记法 in imported_chapters: {imports:?}"
    );
    let implicits = val
        .get("active_implicits")
        .expect("active_implicits field");
    match implicits {
        JsonVal::Obj(entries) => assert!(!entries.is_empty(), "active_implicits must be non-empty"),
        JsonVal::Arr(entries) => assert!(!entries.is_empty(), "active_implicits must be non-empty"),
        other => panic!("unexpected active_implicits JSON shape: {other:?}"),
    }
}

#[test]
fn op_compare_bundles_detects_implicit_mask_drift() {
    let draft_a = r#"
篇 DRIFT-IMP 「偏」 「DriftImp」。
定义 idfn {A : Type 0} (x : A) : A := x。
"#;
    let draft_b = r#"
篇 DRIFT-IMP 「偏」 「DriftImp」。
定义 idfn (A : Type 0) (x : A) : A := x。
"#;
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "source_a");
    req.push_str(draft_a);
    req.push_key(&mut first, "source_b");
    req.push_str(draft_b);
    req.push_raw("}");

    let (text, val) = parse_resp(&invoke_bytes(OP_COMPARE_BUNDLES, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert_eq!(
        val.get("kernel_identical_but_surface_divergent"),
        Some(&JsonVal::Bool(true)),
        "expected G2 surface divergence on implicit mask drift: {text}"
    );
    let diffs = val
        .get("implicit_diffs")
        .and_then(JsonVal::as_arr)
        .expect("implicit_diffs array");
    assert!(!diffs.is_empty(), "expected non-empty implicit_diffs: {text}");

    let sha_a = val
        .get("surface_conventions_sha256_a")
        .and_then(JsonVal::as_str)
        .expect("surface_conventions_sha256_a");
    let sha_b = val
        .get("surface_conventions_sha256_b")
        .and_then(JsonVal::as_str)
        .expect("surface_conventions_sha256_b");
    assert_ne!(
        sha_a, sha_b,
        "surface_conventions_sha256 must differ for implicit mask drift: {text}"
    );
}

#[test]
fn op_dong_ask_recheck_elegant_showcase_split_passes_bad() {
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "gwen_source");
    req.push_str(ELEGANT_SHOWCASE);
    req.push_key(&mut first, "chapter_index");
    req.push_u64(0);
    req.push_key(&mut first, "item_name");
    req.push_str("分裂纵险轨");
    req.push_raw("}");

    let (text, val) = parse_resp(&invoke_bytes(OP_DONG_ASK_RECHECK, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert_eq!(
        val.get("recheck_ok"),
        Some(&JsonVal::Bool(true)),
        "response: {text}"
    );
    assert_eq!(
        val.get("source_kind").and_then(JsonVal::as_str),
        Some("gwen"),
        "response: {text}"
    );
    assert_eq!(
        val.get("item").and_then(|i| i.get("name_zh")).and_then(JsonVal::as_str),
        Some("分裂纵险轨"),
        "response: {text}"
    );
    let checked = val
        .get("checked")
        .and_then(JsonVal::as_arr)
        .expect("checked array");
    assert!(!checked.is_empty(), "expected non-empty rechecked items: {text}");
}

const SMALL_UNIT: &str = r#"(子 小子|"小子"|"SMALL"
(出 律 藏 冗设|redundant_premise (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
)"#;

fn ask(request: &str) -> (String, JsonVal) {
    parse_resp(&invoke_bytes(OP_DONG_ASK_RECHECK, request.as_bytes()))
}

fn request(fields: &[(&str, &str)]) -> String {
    let mut w = JsonWriter::new();
    let mut first = true;
    w.push_raw("{");
    for (key, raw) in fields {
        w.push_key(&mut first, key);
        w.push_raw(raw);
    }
    w.push_raw("}");
    String::from_utf8(w.out).expect("utf-8 request")
}

fn quoted(text: &str) -> String {
    let mut w = JsonWriter::new();
    w.push_str(text);
    String::from_utf8(w.out).expect("utf-8 string")
}

#[test]
fn op_dong_request_that_loses_its_source_is_not_judged_on_the_example() {
    let source = quoted(SMALL_UNIT);
    let (text, good) = ask(&request(&[("wenz_source", &source)]));
    assert_eq!(good.get("verdict_zh").and_then(JsonVal::as_str), Some("定"), "{text}");
    assert_eq!(good.get("demo"), Some(&JsonVal::Bool(false)), "{text}");

    let bad: &[(&str, String)] = &[
        ("E-REQ-SOURCE", request(&[])),
        ("E-REQ-SOURCE", request(&[("drop_entry", "3")])),
        ("E-REQ-SOURCE", request(&[("wenz_source", "null")])),
        ("E-REQ-SOURCE", request(&[("wenz_source", "\"  \"")])),
        ("E-REQ-SOURCE", request(&[("wenz_source", "7")])),
        ("E-REQ-SOURCE", request(&[("wenz_source", &source), ("gwen_source", &source)])),
        ("E-REQ-FIELD", request(&[("wenz_sorce", &source)])),
        ("E-REQ-FIELD", request(&[("wenz_source", &source), ("drop_entri", "2")])),
        ("E-REQ-FIELD", request(&[("wenz_source", &source), ("wenz_source", &source)])),
        ("E-REQ-ITEM", request(&[("wenz_source", &source), ("item_name", "5")])),
        ("E-REQ-FUEL", request(&[("wenz_source", &source), ("fuel", "\"many\"")])),
        ("E-REQ-FUEL", request(&[("wenz_source", &source), ("fuel", "0")])),
        ("E-REQ-OBJECT", String::from("[]")),
    ];
    for (code, req) in bad {
        let (text, val) = ask(req);
        assert_eq!(val.get("ok"), Some(&JsonVal::Bool(false)), "{req}: {text}");
        assert_eq!(val.get("verdict_zh").and_then(JsonVal::as_str), Some("未"), "{req}: {text}");
        assert_eq!(val.get("code").and_then(JsonVal::as_str), Some(*code), "{req}: {text}");
    }
}

#[test]
fn op_dong_empty_input_is_marked_as_the_built_in_example() {
    let (text, val) = ask(" \n");
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "{text}");
    assert_eq!(val.get("demo"), Some(&JsonVal::Bool(true)), "{text}");
    assert!(val.get("note").and_then(JsonVal::as_str).is_some(), "{text}");
}

#[test]
fn op_dong_posited_item_is_not_answered_ding() {
    let posited = r#"(子 DONG-AB-POS|"懂愿"|"DONG-AB-POS" (出 律 立 某愿|some_wish (愿) ([P : 理境] [h : P]) : P))"#;
    let (text, val) = ask(&request(&[("wenz_source", &quoted(posited))]));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(false)), "{text}");
    assert_eq!(val.get("verdict_zh").and_then(JsonVal::as_str), Some("未"), "{text}");
    assert_eq!(val.get("code").and_then(JsonVal::as_str), Some("E-DONG-NO-PROOF"), "{text}");
}

#[test]
fn a_comparison_refuses_a_field_it_does_not_read() {
    let src = quoted(SMALL_UNIT);
    let mut names = request(&[("source_a", &src), ("sourceB", &src), ("name_a", "\"甲\"")]);
    names.insert_str(names.len() - 1, ",\"name_b\":\"甲\"");
    for (op, req) in [
        (OP_COMPARE_BUNDLES, request(&[("source_a", &src), ("source_b", &src), ("sourceB", &src)])),
        (daoli_wen_native_wasm::OP_COMPARE_DEFINITIONS, names),
    ] {
        let (text, val) = parse_resp(&invoke_bytes(op, req.as_bytes()));
        assert_eq!(val.get("ok"), Some(&JsonVal::Bool(false)), "{text}");
        assert_eq!(val.get("code").and_then(JsonVal::as_str), Some("E-REQ-FIELD"), "{text}");
    }
}

#[test]
fn op_dong_ask_recheck_reads_a_text_that_imports_from_the_library() {
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "gwen_source");
    req.push_str(include_str!("../../../examples/general/finite_log_readable.gwen"));
    req.push_key(&mut first, "item_name");
    req.push_str("分裂纵险轨");
    req.push_raw("}");
    let (text, val) = parse_resp(&invoke_bytes(OP_DONG_ASK_RECHECK, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert_eq!(val.get("recheck_ok"), Some(&JsonVal::Bool(true)), "response: {text}");
}

#[test]
fn op_situation_loop_covers_bei_posited_que_seam_vortex_yuan_and_ding() {
    use daoli_wen_native_wasm::OP_SITUATION_LOOP;

    // 1. Real 悖 + SEAM_LEAK + vortex WriteClosure / AirGapCut
    let bei_main = "篇 WB-BEI 「主」 「WbBei」。\n律曰 无隔宣称|wb_u (P : 理境) (hSafe : P) : P 证 := hSafe。";
    let bei_cnt = "篇 WB-CNT 「反」 「WbCnt」。\n律曰 反无隔宣称|wb_r (h : ∀ (P : 理境), P) : 空 证 := h 空。";
    let bei_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{},{}],"dong":{{"law":"无隔宣称","drop_idx":1,"counter_item":"反无隔宣称","expressed_premises":["P"]}},"chain_steps":[{{"step_id":"s1","verbal_label":"local","pre_conditions":["b"],"post_conditions":["local"]}},{{"step_id":"s2","verbal_label":"durable","pre_conditions":["no_write_closure"],"post_conditions":["durable"]}}],"vortex":{{"seeds":["pressure"],"edges":[["pressure","capture"],["capture","governance_anchor"]],"anchor":"governance_anchor"}}}}"#,
        quoted(bei_main),
        quoted(bei_cnt),
    );
    let (bt, bv) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, bei_req.as_bytes()));
    assert_eq!(bv.get("ok"), Some(&JsonVal::Bool(true)), "{bt}");
    assert_eq!(bv.get("verdict").and_then(JsonVal::as_str), Some("BEI"), "{bt}");
    assert_eq!(bv.get("zone").and_then(JsonVal::as_str), Some("HARD_FLOOR_BREACH"), "{bt}");
    assert_eq!(bv.get("execution_permitted"), Some(&JsonVal::Bool(false)), "{bt}");
    assert!(bt.contains("\"certified\":true"), "{bt}");
    assert!(bt.contains("SEAM_LEAK"), "{bt}");
    assert!(bt.contains("\"minimal_edge_cut_to_restore\":[[\"pressure\",\"capture\"]]"), "{bt}");

    // 2. Body::Posited counterexample refused (never certified as 悖)
    let pos_cnt = "篇 WB-POS 「伪」 「WbPos」。\n立据 伪反例|wb_pos 壁 (验) : (∀ (P : 理境), P) → 空。";
    let pos_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{},{}],"dong":{{"law":"无隔宣称","drop_idx":1,"counter_item":"伪反例"}}}}"#,
        quoted(bei_main),
        quoted(pos_cnt),
    );
    let (pt, pv) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, pos_req.as_bytes()));
    assert_eq!(pv.get("ok"), Some(&JsonVal::Bool(true)), "{pt}");
    assert_eq!(pv.get("execution_permitted"), Some(&JsonVal::Bool(false)), "{pt}");
    assert!(pt.contains("Body::Posited"), "{pt}");
    assert!(pt.contains("\"certified\":false"), "{pt}");

    // 3. Real 缺 opposing witnesses + 验 probe + MustAskBefore
    let que_main = "篇 WB-QUE 「纤」 「WbQue」。\n定义 双境皆安|wb_bs : 理境 := ∀ (b : 然否), (@ 同 1) 然否 b 真然。";
    let que_wit = "篇 WB-WIT 「双」 「WbWit」。\n律曰 非皆安|wb_n1 (h : ∀ (b : 然否), (@ 同 1) 然否 b 真然) : 空 证 := 真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))。\n律曰 非皆危|wb_n2 (h : ∀ (b : 然否), (((@ 同 1) 然否 b 真然) → 空)) : 空 证 := h 真然 ((@ 同反 1) 然否 真然)。";
    let que_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{},{}],"fiber_split":{{"kernel_split":{{"claim_item":"双境皆安","context_len":1,"pos_item":"非皆危","neg_item":"非皆安"}},"worlds":[{{"id":"w1","window_obs":["g:s"],"features":{{"recharge":"active"}},"safe":true}},{{"id":"w2","window_obs":["g:s"],"features":{{"recharge":"depleted"}},"safe":false}}],"deadline":{{"kind":"declared","last_safe_step":1,"irreversible_action":"expand","current_step":1}}}},"action":{{"action_type":"edit_docs","target":"d.md","reversible":true,"user_confirmed":true}}}}"#,
        quoted(que_main),
        quoted(que_wit),
    );
    let (qt, qv) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, que_req.as_bytes()));
    assert_eq!(qv.get("ok"), Some(&JsonVal::Bool(true)), "{qt}");
    assert_eq!(qv.get("verdict").and_then(JsonVal::as_str), Some("QUE"), "{qt}");
    assert_eq!(qv.get("zone").and_then(JsonVal::as_str), Some("SLIPPERY_LIGHTHOUSE"), "{qt}");
    assert_eq!(qv.get("execution_permitted"), Some(&JsonVal::Bool(false)), "{qt}");
    assert!(qt.contains("\"recheck_witnesses\":2"), "{qt}");
    assert!(qt.contains("\"wall\":\"验\""), "{qt}");

    // 4. 愿 frontier: open without stance, refused without YUAN, explicit with YUAN
    let ding_main = "篇 WB-DING 「守」 「WbDing」。\n律曰 守恒律|wb_keep (P : 理境) (hp : P) : P 证 := hp。";
    let yuan_open_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{}],"yuan_frontier":{{"candidates":[{{"label":"pure_li","item_name":"守恒律","missing_obligations":1,"generality_rank":2}},{{"label":"yan_ok","wall_bits":1,"missing_obligations":0,"generality_rank":1}}]}}}}"#,
        quoted(ding_main),
    );
    let (yt, yv) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, yuan_open_req.as_bytes()));
    assert_eq!(yv.get("zone").and_then(JsonVal::as_str), Some("NORMATIVE_OPEN"), "{yt}");
    assert_eq!(yv.get("execution_permitted"), Some(&JsonVal::Bool(false)), "{yt}");

    let yuan_bad_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{}],"yuan_frontier":{{"candidates":[{{"label":"pure_li","item_name":"守恒律","missing_obligations":1,"generality_rank":2}},{{"label":"yan_ok","wall_bits":1,"missing_obligations":0,"generality_rank":1}}],"stance":{{"name":"fake","preference":"pure_wall","wall_bits":0}}}}}}"#,
        quoted(ding_main),
    );
    let (ybt, ybv) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, yuan_bad_req.as_bytes()));
    assert_eq!(ybv.get("verdict").and_then(JsonVal::as_str), Some("BEI"), "{ybt}");
    assert!(ybt.contains("MissingYuanWall"), "{ybt}");

    let yuan_ok_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{}],"yuan_frontier":{{"candidates":[{{"label":"pure_li","item_name":"守恒律","missing_obligations":1,"generality_rank":2}},{{"label":"yan_ok","wall_bits":1,"missing_obligations":0,"generality_rank":1}}],"stance":{{"name":"pick_pure","preference":"pure_wall","wall_bits":2}}}}}}"#,
        quoted(ding_main),
    );
    let (yot, yov) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, yuan_ok_req.as_bytes()));
    assert_eq!(yov.get("verdict").and_then(JsonVal::as_str), Some("DING"), "{yot}");
    assert!(yot.contains("\"wall\":\"愿\""), "{yot}");
    assert!(yot.contains("yan_ok"), "{yot}");

    // 5. Free interior silent pass
    let ding_req = format!(
        r#"{{"schema":"wen-situation-loop-request/v1","gwen_sources":[{}],"dong":{{"law":"守恒律","expressed_premises":["P","hp"]}},"fiber_split":{{"worlds":[{{"id":"a","window_obs":["g:s"],"features":{{"f":"1"}},"safe":true}},{{"id":"b","window_obs":["g:s"],"features":{{"f":"2"}},"safe":true}}]}},"action":{{"action_type":"read_file","target":"x.md","reversible":true,"user_confirmed":true}}}}"#,
        quoted(ding_main),
    );
    let (dt, dv) = parse_resp(&invoke_bytes(OP_SITUATION_LOOP, ding_req.as_bytes()));
    assert_eq!(dv.get("verdict").and_then(JsonVal::as_str), Some("DING"), "{dt}");
    assert_eq!(dv.get("zone").and_then(JsonVal::as_str), Some("FREE_INTERIOR_SILENT"), "{dt}");
    assert_eq!(dv.get("execution_permitted"), Some(&JsonVal::Bool(true)), "{dt}");
}

#[test]
fn op_compile_sexpr_parity_audits_and_red_card_rejection() {
    use daoli_wen_native_wasm::OP_COMPILE_SEXPR;

    // 1. Benchmark A S-expr matches OP_COMPILE_GENERAL on elegant_showcase.gwen bitwise!
    let gwen_src = include_str!("../../../examples/general/elegant_showcase.gwen");
    let (_, gv) = parse_resp(&invoke_bytes(OP_COMPILE_GENERAL, gwen_src.as_bytes()));
    assert_eq!(gv.get("ok"), Some(&JsonVal::Bool(true)));
    let gwen_face = gv
        .get("chapters")
        .and_then(JsonVal::as_arr)
        .and_then(|arr| arr.first())
        .and_then(|c| c.get("face_hex"))
        .and_then(JsonVal::as_str)
        .expect("gwen ch0 face_hex");
    let gwen_root = gv
        .get("chapters")
        .and_then(JsonVal::as_arr)
        .and_then(|arr| arr.first())
        .and_then(|c| c.get("root_hex"))
        .and_then(JsonVal::as_str)
        .expect("gwen ch0 root_hex");

    let bench_a = include_str!("../../../examples/sexpr/finite_log.swen");
    let req_a = format!(
        r#"{{"src":{},"include_expand":true,"include_ast":true}}"#,
        quoted(bench_a),
    );
    let (at, av) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, req_a.as_bytes()));
    assert_eq!(av.get("ok"), Some(&JsonVal::Bool(true)), "{at}");
    assert_eq!(av.get("schema").and_then(JsonVal::as_str), Some("wen-sexpr-bundle/v1"));
    assert_eq!(av.get("face_hex").and_then(JsonVal::as_str), Some(gwen_face), "FaceId matches .gwen");
    assert_eq!(av.get("root_hex").and_then(JsonVal::as_str), Some(gwen_root), "RootId matches .gwen");
    assert_eq!(av.get("wall_bits").and_then(JsonVal::as_u64), Some(0));
    assert_eq!(av.get("dual_edition_verified"), Some(&JsonVal::Bool(true)));
    assert!(at.contains("\"canonical_zh_wenz\""));
    assert!(at.contains("\"op_ast_text\""));

    // 2. Scenario 1 (Benchmark B): real 悖 + SEAM_LEAK + vortex AirGapCut -> BEI / HARD_FLOOR_BREACH
    let bench_b = include_str!("../../../examples/sexpr/alignment_loop.swen");
    let req_b = format!(r#"{{"src":{},"include_expand":false,"include_ast":true}}"#, quoted(bench_b));
    let (bt, bv) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, req_b.as_bytes()));
    assert_eq!(bv.get("ok"), Some(&JsonVal::Bool(true)), "{bt}");
    assert_eq!(bv.get("store_rehearsal_invariant"), Some(&JsonVal::Bool(true)), "{bt}");
    assert_eq!(bv.get("closed_loop_verdict").and_then(|v| v.get("verdict")).and_then(JsonVal::as_str), Some("BEI"), "{bt}");
    assert_eq!(bv.get("closed_loop_verdict").and_then(|v| v.get("execution_permitted")), Some(&JsonVal::Bool(false)), "{bt}");
    let audits = bv.get("audit_reports").and_then(JsonVal::as_arr).expect("audit_reports");
    assert_eq!(audits.len(), 5, "{bt}");
    assert!(bt.contains("\"bei_certified\":true"), "{bt}");
    assert!(bt.contains("SEAM_LEAK"), "{bt}");
    assert!(bt.contains("\"anchor_captured\":true"), "{bt}");
    assert!(bt.contains("sacrificed_alternatives"), "{bt}");

    // 2b. Scenario 2: real 缺 (2 witnesses) + SingleFeature probe + MustAskBefore -> QUE
    let s2 = include_str!("../../../examples/sexpr/scenario_que_probe.swen");
    let (s2t, s2v) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, s2.as_bytes()));
    assert_eq!(s2v.get("ok"), Some(&JsonVal::Bool(true)), "{s2t}");
    assert_eq!(s2v.get("closed_loop_verdict").and_then(|v| v.get("verdict")).and_then(JsonVal::as_str), Some("QUE"), "{s2t}");
    assert!(s2t.contains("\"que_certified\":true"), "{s2t}");
    assert!(s2t.contains("\"que_recheck_witnesses\":2"), "{s2t}");
    assert!(s2t.contains("SingleFeature"), "{s2t}");
    assert!(s2t.contains("MustAskBefore"), "{s2t}");

    // 2c. Scenario 3: explicit 愿 stance + sacrificed_alternatives -> DING
    let s3 = include_str!("../../../examples/sexpr/scenario_yuan_frontier.swen");
    let (s3t, s3v) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, s3.as_bytes()));
    assert_eq!(s3v.get("ok"), Some(&JsonVal::Bool(true)), "{s3t}");
    assert_eq!(s3v.get("closed_loop_verdict").and_then(|v| v.get("verdict")).and_then(JsonVal::as_str), Some("DING"), "{s3t}");
    assert!(s3t.contains("\"selected\":\"守恒律\""), "{s3t}");
    assert!(s3t.contains("验可证"), "{s3t}");

    // 2d. Scenario 4: free interior silent pass -> DING / FREE_INTERIOR_SILENT
    let s4 = include_str!("../../../examples/sexpr/scenario_ding_interior.swen");
    let (s4t, s4v) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, s4.as_bytes()));
    assert_eq!(s4v.get("ok"), Some(&JsonVal::Bool(true)), "{s4t}");
    assert_eq!(s4v.get("closed_loop_verdict").and_then(|v| v.get("zone")).and_then(JsonVal::as_str), Some("FREE_INTERIOR_SILENT"), "{s4t}");
    assert_eq!(s4v.get("closed_loop_verdict").and_then(|v| v.get("execution_permitted")), Some(&JsonVal::Bool(true)), "{s4t}");

    // 2e. Domain 3: dynamics + operational Wall::YUN (0x08)
    let d3 = include_str!("../../../examples/sexpr/dynamics_yun.swen");
    let (d3t, d3v) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, d3.as_bytes()));
    assert_eq!(d3v.get("ok"), Some(&JsonVal::Bool(true)), "{d3t}");
    assert_eq!(d3v.get("wall_bits").and_then(JsonVal::as_u64), Some(8), "{d3t}");
    assert_eq!(d3v.get("dual_edition_verified"), Some(&JsonVal::Bool(true)), "{d3t}");

    // 3. Red-Card input fails closed with operator & slot names
    let (et, ev) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, "(算 (空壳 x y) x)".as_bytes()));
    assert_eq!(ev.get("ok"), Some(&JsonVal::Bool(false)), "{et}");
    assert_eq!(ev.get("code").and_then(JsonVal::as_str), Some("E-OP-UNUSED-SLOT"), "{et}");
    assert_eq!(ev.get("operator").and_then(JsonVal::as_str), Some("空壳"), "{et}");
    assert_eq!(ev.get("slot").and_then(JsonVal::as_str), Some("y"), "{et}");
}

#[test]
fn op_compile_sexpr_wen_zh_surface_and_live_roundtrip_hash_verified() {
    use daoli_wen_native_wasm::OP_COMPILE_SEXPR;

    // 1. Benchmark A: S-expr -> rendered_wen_zh + live roundtrip_hash_verified == true
    let gwen_src = include_str!("../../../examples/general/elegant_showcase.gwen");
    let (_, gv) = parse_resp(&invoke_bytes(OP_COMPILE_GENERAL, gwen_src.as_bytes()));
    let gwen_face = gv
        .get("chapters")
        .and_then(JsonVal::as_arr)
        .and_then(|arr| arr.first())
        .and_then(|c| c.get("face_hex"))
        .and_then(JsonVal::as_str)
        .expect("gwen ch0 face_hex");
    let gwen_root = gv
        .get("chapters")
        .and_then(JsonVal::as_arr)
        .and_then(|arr| arr.first())
        .and_then(|c| c.get("root_hex"))
        .and_then(JsonVal::as_str)
        .expect("gwen ch0 root_hex");

    let bench_a = include_str!("../../../examples/sexpr/finite_log.swen");
    let req_a = format!(
        r#"{{"src":{},"surface":"sexpr","include_expand":false,"include_ast":false,"include_wen_zh":true}}"#,
        quoted(bench_a),
    );
    let (at, av) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, req_a.as_bytes()));
    assert_eq!(av.get("ok"), Some(&JsonVal::Bool(true)), "{at}");
    assert_eq!(av.get("surface").and_then(JsonVal::as_str), Some("sexpr"), "{at}");
    assert_eq!(av.get("roundtrip_hash_verified"), Some(&JsonVal::Bool(true)), "{at}");
    let wen_a = av
        .get("rendered_wen_zh")
        .and_then(JsonVal::as_str)
        .expect("rendered_wen_zh");
    assert!(wen_a.contains("篇 DAO-FINITELOG-CLEAN"), "{wen_a}");
    assert!(wen_a.contains("律曰 分裂纵险轨|splitPassesBad"), "{wen_a}");

    // 2. Compile rendered_wen_zh via surface: "wen_zh" -> bitwise FaceId & RootId match .gwen!
    let req_a_wen = format!(
        r#"{{"src":{},"surface":"wen_zh","include_expand":false,"include_ast":true,"include_wen_zh":true}}"#,
        quoted(wen_a),
    );
    let (awt, awv) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, req_a_wen.as_bytes()));
    assert_eq!(awv.get("ok"), Some(&JsonVal::Bool(true)), "{awt}");
    assert_eq!(awv.get("surface").and_then(JsonVal::as_str), Some("wen_zh"), "{awt}");
    assert_eq!(awv.get("face_hex").and_then(JsonVal::as_str), Some(gwen_face), "{awt}");
    assert_eq!(awv.get("root_hex").and_then(JsonVal::as_str), Some(gwen_root), "{awt}");
    assert_eq!(awv.get("wall_bits").and_then(JsonVal::as_u64), Some(0), "{awt}");
    assert_eq!(awv.get("dual_edition_verified"), Some(&JsonVal::Bool(true)), "{awt}");
    assert_eq!(awv.get("roundtrip_hash_verified"), Some(&JsonVal::Bool(true)), "{awt}");
    assert_eq!(
        awv.get("rendered_wen_zh").and_then(JsonVal::as_str),
        Some(wen_a),
        "canonical re-print must be idempotent"
    );

    // 3. Domain 3 (dynamics_yun.swen): wall_bits == 8 preserved across sexpr <-> wen_zh
    let dyn_src = include_str!("../../../examples/sexpr/dynamics_yun.swen");
    let req_d = format!(
        r#"{{"src":{},"surface":"sexpr","include_expand":false,"include_ast":false,"include_wen_zh":true}}"#,
        quoted(dyn_src),
    );
    let (dt, dv) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, req_d.as_bytes()));
    assert_eq!(dv.get("ok"), Some(&JsonVal::Bool(true)), "{dt}");
    assert_eq!(dv.get("wall_bits").and_then(JsonVal::as_u64), Some(8), "{dt}");
    assert_eq!(dv.get("roundtrip_hash_verified"), Some(&JsonVal::Bool(true)), "{dt}");
    let wen_d = dv
        .get("rendered_wen_zh")
        .and_then(JsonVal::as_str)
        .expect("dynamics rendered_wen_zh");
    assert!(wen_d.contains("壁") && wen_d.contains("运"), "{wen_d}");

    let req_d_wen = format!(
        r#"{{"src":{},"surface":"wen_zh","include_expand":false,"include_ast":false,"include_wen_zh":true}}"#,
        quoted(wen_d),
    );
    let (dwt, dwv) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, req_d_wen.as_bytes()));
    assert_eq!(dwv.get("ok"), Some(&JsonVal::Bool(true)), "{dwt}");
    assert_eq!(dwv.get("surface").and_then(JsonVal::as_str), Some("wen_zh"), "{dwt}");
    assert_eq!(dwv.get("face_hex"), dv.get("face_hex"), "{dwt}");
    assert_eq!(dwv.get("root_hex"), dv.get("root_hex"), "{dwt}");
    assert_eq!(dwv.get("wall_bits").and_then(JsonVal::as_u64), Some(8), "{dwt}");
    assert_eq!(dwv.get("dual_edition_verified"), Some(&JsonVal::Bool(true)), "{dwt}");
    assert_eq!(dwv.get("roundtrip_hash_verified"), Some(&JsonVal::Bool(true)), "{dwt}");

    // 4. Negative checks: invalid surface & anti-bleaching 立据 壁 理 under surface: "wen_zh"
    let bad_surface = r#"{"src":"(子 T)","surface":"unknown"}"#;
    let (bst, bsv) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, bad_surface.as_bytes()));
    assert_eq!(bsv.get("ok"), Some(&JsonVal::Bool(false)), "{bst}");
    assert_eq!(bsv.get("code").and_then(JsonVal::as_str), Some("E-OP-PARSE"), "{bst}");

    let bad_posit = format!(
        r#"{{"src":{},"surface":"wen_zh"}}"#,
        quoted("篇 BAD-P 「假理」 「BadP」。\n立据 壁 理 伪理 : 理境。"),
    );
    let (bpt, bpv) = parse_resp(&invoke_bytes(OP_COMPILE_SEXPR, bad_posit.as_bytes()));
    assert_eq!(bpv.get("ok"), Some(&JsonVal::Bool(false)), "{bpt}");
    assert_eq!(
        bpv.get("code").and_then(JsonVal::as_str),
        Some("E-OP-POSIT-UNDER-LI"),
        "{bpt}"
    );
}
