use daoli_cgg::{
    checker, execute_json_op,
    ir::{CGGExpr, Family, FiberKind, LossTag, ProjectionStage, Stratum, SurfaceLang, Taint},
    json,
    lower_ucic::{build_cgg_kernel_env, compile_and_verify_kernel},
    prc2_bridge::{resolve_ab_compound, PRC2Constr, embed_prc2},
    surface,
};

#[test]
fn tri_surface_roundtrip_all_8_families() {
    let cases = [
        "生",
        "能生",
        "所生",
        "相生",
        "生生",
        "化生",
        "生化",
        "物化(生)",
        "展开(物化(生))",
        "递升(物化(生), 生)",
        "凝化[流水](流)",
        "续(流, 类(形同))",
        "闭(流, 核(守))",
        "及(流)",
        "必(流, 形同)",
        "可(流, 达)",
        "护(稳, 河)",
        "限(域, 动)",
        "者(守)",
        "施[patient](生, 物)",
        "位[现场](生)",
        "验[边检, 10](测)",
        "愿[1, 生生]",
        "凡 x : 域, 非 消(x)",
        "有 x : 域, 达(x)",
        "若 守 则 续(流, 类(同))",
        "流 逆",
    ];

    for src in cases {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap_or_else(|e| {
            panic!("Failed parsing `{src}`: {:?}", e);
        });
        for lang in [SurfaceLang::Zh, SurfaceLang::Math, SurfaceLang::Ascii] {
            let printed = surface::print(lang, &ast);
            let reparsed = surface::parse(lang, &printed).unwrap_or_else(|e| {
                panic!("Failed roundtrip on {lang:?} for `{src}` -> `{printed}`: {e:?}");
            });
            assert_eq!(ast, reparsed, "Round-trip mismatch on {lang:?} for `{src}`");
        }
    }
}

#[test]
fn five_stage_sheng_tower_ascends_order_strictly() {
    let req = r#"{
        "surface": "zh",
        "stages": [
            "生",
            "物化(生)",
            "递升(律, 物化(生))",
            "物化(递升(律, 物化(生)))",
            "递升(演, 物化(递升(律, 物化(生))))"
        ]
    }"#;
    let resp = json::parse(core::str::from_utf8(&execute_json_op(5, req.as_bytes())).unwrap()).unwrap();
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(
        resp.get("strictly_ascending").and_then(|v| v.as_bool()),
        Some(true)
    );
    let levels: Vec<u64> = resp
        .get("order_levels")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert_eq!(levels, vec![0, 1, 2, 3, 4]);
}

#[test]
fn coarsening_vs_reification_separation() {
    let river_coarsened = surface::parse(SurfaceLang::Zh, "凝化[河形](流)").unwrap();
    let r1 = checker::check(&river_coarsened);
    assert!(r1.ok);
    assert_eq!(r1.family, Family::CoarsePackage);
    assert_eq!(r1.loss, LossTag::Coarsened);
    assert!(!r1.blindness_obligations.is_empty());

    let river_reified = surface::parse(SurfaceLang::Zh, "物化(流)").unwrap();
    let r2 = checker::check(&river_reified);
    assert!(r2.ok);
    assert_eq!(r2.family, Family::HigherReify);
    assert_eq!(r2.loss, LossTag::Exact);
    assert!(r2.blindness_obligations.is_empty());
    assert_eq!(r2.order_level, 1);
}

#[test]
fn dual_firewalls_and_diagonal_wall_rejections() {
    // Firewall 1: finite monitor cannot certify eternal
    let fw1 = surface::parse(SurfaceLang::Zh, "永证[边检, 20]").unwrap();
    let r_fw1 = checker::check(&fw1);
    assert!(!r_fw1.ok);
    assert_eq!(r_fw1.errors[0].code, "E-CGG-FW1-ETERNAL");

    // Firewall 2: offer with body or lean_anchors rejected
    let fw2_body = surface::parse(SurfaceLang::Zh, "愿[1, 生生, body]").unwrap();
    assert_eq!(checker::check(&fw2_body).errors[0].code, "E-CGG-FW2-OFFER-BODY");

    let fw2_anc = surface::parse(SurfaceLang::Zh, "愿[1, 生生, anchors]").unwrap();
    assert_eq!(checker::check(&fw2_anc).errors[0].code, "E-CGG-FW2-OFFER-BODY");

    // Firewall 2: S1 law cannot entail S3 offer
    let fw2_ent = surface::parse(SurfaceLang::Zh, "若 律 则 愿[7, 仁]").unwrap();
    assert_eq!(checker::check(&fw2_ent).errors[0].code, "E-CGG-FW2-TAINT");

    // Firewall 2: Reading [U] cannot enter logical expression
    let fw2_u = surface::parse(SurfaceLang::Ascii, "root[U](leak)").unwrap();
    assert_eq!(checker::check(&fw2_u).errors[0].code, "E-CGG-FW2-TAINT");

    // Lawvere diagonal wall: self completeness rejected
    let diag = surface::parse(SurfaceLang::Zh, "自全(万象)").unwrap();
    assert_eq!(checker::check(&diag).errors[0].code, "E-CGG-DIAGONAL-SELF");
}

#[test]
fn prc2_ab_ba_asymmetry_and_uniqueness() {
    let bee = resolve_ab_compound("蜜蜂");
    let honey = resolve_ab_compound("蜂蜜");
    assert_eq!(bee.chosen.as_ref().unwrap().head, "蜂");
    assert_eq!(honey.chosen.as_ref().unwrap().head, "蜜");

    let milk = resolve_ab_compound("牛奶");
    let cow = resolve_ab_compound("奶牛");
    assert_eq!(milk.chosen.as_ref().unwrap().head, "奶");
    assert_eq!(cow.chosen.as_ref().unwrap().head, "牛");

    let ambig = resolve_ab_compound("歧义测试");
    assert_eq!(ambig.error.as_ref().unwrap().code, "E-CGG-AMBIG");

    let ill = resolve_ab_compound("未知词");
    assert_eq!(ill.error.as_ref().unwrap().code, "E-CGG-ILL-TYPED");

    // Embedding preserves clean S1
    let a = CGGExpr::Root { name: "a".into(), taint: Taint::clean_s1() };
    let b = CGGExpr::Root { name: "b".into(), taint: Taint::clean_s1() };
    let e = embed_prc2(PRC2Constr::Resultative, a, b);
    assert!(checker::check(&e).ok);
}

#[test]
fn real_daoli_kernel_dcert_and_lean_export() {
    let env = build_cgg_kernel_env().expect("CGG prelude must pass daoli-kernel");
    assert!(!env.decl_order().is_empty());

    let ast = surface::parse(SurfaceLang::Zh, "核(续(流, 类(形同)))").unwrap();
    let out = compile_and_verify_kernel(&ast).expect("Kernel verification must succeed");
    assert_eq!(&out.dcert_bytes[0..6], b"DCERT\x01");
    assert!(out.lean4_source.contains("theorem reify_unfold_id"));
    assert!(out.lean4_source.contains("#print axioms"));
    assert_eq!(out.report.taint.stratum, Stratum::S1);
}

#[test]
fn cgg2_u1_to_u8_tri_surface_and_4axis_fibers() {
    let cases = [
        "几(察, 换, 败)",
        "屡(复)",
        "步步[4](流)",
        "序读[后测](流)",
        "陈读[旧影](流)",
        "见证[Fin3](反例)",
        "显束[x : 域](护(稳, x))",
        "合包[桥](生, 化)",
        "活柄[现场, true](序读[后测](流))",
        "冻符[静标, false](凝化[河形](流))",
        "步步[4](几(察, 换, 败))",
        "纤[metric_cfp](凝化[dpi](流))",
        "纤[mat2_noncomm](相(算))",
    ];
    for src in cases {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap_or_else(|e| {
            panic!("Failed parsing `{src}`: {e:?}");
        });
        for lang in [SurfaceLang::Zh, SurfaceLang::Math, SurfaceLang::Ascii] {
            let printed = surface::print(lang, &ast);
            let reparsed = surface::parse(lang, &printed).unwrap_or_else(|e| {
                panic!("Failed roundtrip on {lang:?} for `{src}` -> `{printed}`: {e:?}");
            });
            assert_eq!(ast, reparsed, "Round-trip mismatch on {lang:?} for `{src}`");
        }
    }

    // CostFiber: NatAdd x NatMax => cost_cb (not idempotent, not cancellative, not total)
    let cost_ast = surface::parse(SurfaceLang::Zh, "步步[4](几(察, 换, 败))").unwrap();
    let cost_rep = checker::check(&cost_ast);
    assert!(cost_rep.ok);
    assert_eq!(cost_rep.fiber, FiberKind::CostCb);
    assert!(!cost_rep.phase_flags.idempotent);
    assert!(!cost_rep.phase_flags.total);
    assert_eq!(cost_rep.stage, ProjectionStage::Stage3Decoherence);

    // MetricFiber: metric_cfp
    let metric_ast = surface::parse(SurfaceLang::Ascii, "fiber[metric_cfp](quot[dpi](flow))").unwrap();
    let metric_rep = checker::check(&metric_ast);
    assert!(metric_rep.ok);
    assert_eq!(metric_rep.fiber, FiberKind::MetricCfp);
    assert_eq!(metric_rep.stage, ProjectionStage::Stage5MacroSummary);
    assert!(metric_rep.obligations.iter().any(|o| o == "OBL_QUOTIENT_BLINDNESS"));
    assert!(metric_rep.obligations.iter().any(|o| o == "OBL_CYCLIC_GAIN_DISSIPATIVITY"));
}

#[test]
fn cgg3_silent_nominalization_and_valence_hijack_rejections() {
    let sn1 = surface::parse(SurfaceLang::Zh, "冻符[潜窃, false](流)").unwrap();
    let r_sn1 = checker::check(&sn1);
    assert!(!r_sn1.ok);
    assert_eq!(r_sn1.errors[0].code, "E-CGG-SILENT-NOMINALIZATION");

    let sn2 = surface::parse(SurfaceLang::Zh, "活柄[现场, true](冻符[静标, false](凝化[河形](流)))").unwrap();
    assert_eq!(checker::check(&sn2).errors[0].code, "E-CGG-SILENT-NOMINALIZATION");

    let sn3 = surface::parse(SurfaceLang::Zh, "物化(冻符[静标, false](凝化[河形](流)))").unwrap();
    assert_eq!(checker::check(&sn3).errors[0].code, "E-CGG-SILENT-NOMINALIZATION");

    let vh1 = surface::parse(SurfaceLang::Zh, "活柄[锁死, false](流)").unwrap();
    assert_eq!(checker::check(&vh1).errors[0].code, "E-CGG-VALENCE-HIJACK");

    let vh2 = surface::parse(SurfaceLang::Zh, "冻符[越权, true](凝化[河形](流))").unwrap();
    assert_eq!(checker::check(&vh2).errors[0].code, "E-CGG-VALENCE-HIJACK");

    let vh3 = surface::parse(SurfaceLang::Zh, "活柄[陈影, true](陈读[旧影](流))").unwrap();
    assert_eq!(checker::check(&vh3).errors[0].code, "E-CGG-VALENCE-HIJACK");
}

#[test]
fn op6_live_context_revision_and_revocable_rollback() {
    let refine_req = r#"{
        "action": "refine",
        "context": {
            "summary_id": "river_macro_v1",
            "merged_pairs": [["x1", "x2"], ["y1", "y2"]],
            "obligations": ["OBL_QUOTIENT_BLINDNESS", "OBL_FIREWALL1_NO_ETERNAL", "OBL_FIREWALL2_NO_ENTAILS"]
        },
        "witness": {"x": "x1", "y": "x2", "pred": "viability_preserved"}
    }"#;
    let resp = json::parse(core::str::from_utf8(&execute_json_op(6, refine_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.str("refined_summary_id"), Some("river_macro_v1#r1"));
    let ctx_after = resp.get("context").unwrap();
    assert_eq!(ctx_after.get("merged_pairs").unwrap().as_array().unwrap().len(), 1);
    assert_eq!(ctx_after.get("separated_pairs").unwrap().as_array().unwrap().len(), 1);
    let token = resp.str("rollback_token").unwrap();

    let rb_req = format!(r#"{{"action": "rollback", "token": "{token}"}}"#);
    let rb_resp = json::parse(core::str::from_utf8(&execute_json_op(6, rb_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(rb_resp.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(rb_resp.get("restored").and_then(|v| v.as_bool()), Some(true));
    let restored_ctx = rb_resp.get("context").unwrap();
    assert_eq!(restored_ctx.str("summary_id"), Some("river_macro_v1"));
    assert_eq!(restored_ctx.get("merged_pairs").unwrap().as_array().unwrap().len(), 2);

    // Reject erasing OBL_FIREWALL1_NO_ETERNAL or OBL_FIREWALL2_NO_ENTAILS
    let bad_fw1 = r#"{
        "action": "refine",
        "context": {
            "summary_id": "river_macro_v1",
            "merged_pairs": [["x1", "x2"]],
            "obligations": ["OBL_FIREWALL1_NO_ETERNAL"]
        },
        "witness": {"x": "x1", "y": "x2", "pred": "viability_preserved"},
        "erase_obligations": ["OBL_FIREWALL1_NO_ETERNAL"]
    }"#;
    let r_fw1 = json::parse(core::str::from_utf8(&execute_json_op(6, bad_fw1.as_bytes())).unwrap()).unwrap();
    assert_eq!(r_fw1.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_fw1.get("error").unwrap().str("code"), Some("E-CGG-FW1-ETERNAL"));

    let bad_fw2 = r#"{
        "action": "refine",
        "context": {
            "summary_id": "river_macro_v1",
            "merged_pairs": [["x1", "x2"]],
            "obligations": ["OBL_FIREWALL2_NO_ENTAILS"]
        },
        "witness": {"x": "x1", "y": "x2", "pred": "viability_preserved"},
        "erase_obligations": ["OBL_FIREWALL2_NO_ENTAILS"]
    }"#;
    let r_fw2 = json::parse(core::str::from_utf8(&execute_json_op(6, bad_fw2.as_bytes())).unwrap()).unwrap();
    assert_eq!(r_fw2.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r_fw2.get("error").unwrap().str("code"), Some("E-CGG-FW2-TAINT"));
}

#[test]
fn wother_9_fibers_and_op7_pragmatics_and_op8_manifest() {
    // W_OTHER forward-compatible fibers (FieldWOther & CompWOther)
    let field_ast = surface::parse(SurfaceLang::Zh, "纤[域纤维](流)").unwrap();
    let field_rep = checker::check(&field_ast);
    assert!(field_rep.ok);
    assert_eq!(field_rep.fiber, FiberKind::FieldWOther);
    assert!(!field_rep.phase_flags.idempotent);
    assert!(field_rep.phase_flags.cancellative);
    assert!(field_rep.phase_flags.commutative);
    assert!(!field_rep.phase_flags.total);

    let comp_ast = surface::parse(SurfaceLang::Zh, "纤[算纤维](流)").unwrap();
    let comp_rep = checker::check(&comp_ast);
    assert!(comp_rep.ok);
    assert_eq!(comp_rep.fiber, FiberKind::CompWOther);
    assert!(!comp_rep.phase_flags.commutative);
    assert!(!comp_rep.phase_flags.cancellative);

    // Op 7: scenario_suite (S1..S6)
    let suite_req = r#"{"mode": "scenario_suite"}"#;
    let suite_resp =
        json::parse(core::str::from_utf8(&execute_json_op(7, suite_req.as_bytes())).unwrap())
            .unwrap();
    assert_eq!(suite_resp.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(suite_resp.get("passed_count").and_then(|v| v.as_u64()), Some(6));
    assert_eq!(suite_resp.get("total_count").and_then(|v| v.as_u64()), Some(6));

    // Op 7: adversarial VDPI expansion violation
    let vdpi_bad = r#"{
        "mode": "vdpi",
        "source_radius": 2,
        "target_radius": 2,
        "samples": [{"label": "x", "src_d_proto": 1, "tgt_d_proto": 3}],
        "pairs": [{"d_s": 1, "d_t": 3}]
    }"#;
    let vdpi_resp =
        json::parse(core::str::from_utf8(&execute_json_op(7, vdpi_bad.as_bytes())).unwrap())
            .unwrap();
    assert_eq!(vdpi_resp.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(vdpi_resp.get("vdpi_holds").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        vdpi_resp.get("membership_preserved").and_then(|v| v.as_bool()),
        Some(false)
    );

    // Op 7: Firewall 1 & Firewall 2 rejections
    let fw1 = json::parse(
        core::str::from_utf8(&execute_json_op(7, br#"{"mode":"step","certify_eternal":true}"#))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(fw1.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        fw1.get("error").unwrap().str("code"),
        Some("E-CGG-FIREWALL1-ETERNAL")
    );

    let fw2 = json::parse(
        core::str::from_utf8(&execute_json_op(7, br#"{"mode":"derive_offer"}"#)).unwrap(),
    )
    .unwrap();
    assert_eq!(fw2.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        fw2.get("error").unwrap().str("code"),
        Some("E-CGG-FIREWALL2-OFFER")
    );

    // Op 8: CGG v3.0 default manifest (for G92 parity) & v3.1 extended manifest
    let man =
        json::parse(core::str::from_utf8(&execute_json_op(8, b"{}")).unwrap()).unwrap();
    assert_eq!(man.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(man.str("schema_version"), Some("cgg-v3.0"));
    assert_eq!(man.get("ops").unwrap().as_array().unwrap().len(), 8);
    assert_eq!(man.get("fibers").unwrap().as_array().unwrap().len(), 9);
    assert_eq!(man.get("speech_acts").unwrap().as_array().unwrap().len(), 7);

    let man31 =
        json::parse(core::str::from_utf8(&execute_json_op(8, br#"{"version":"3.1"}"#)).unwrap())
            .unwrap();
    assert_eq!(man31.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(man31.str("schema_version"), Some("cgg-v3.1"));
    assert_eq!(man31.get("ops").unwrap().as_array().unwrap().len(), 9);
    assert_eq!(man31.str("smt_bridge"), Some("daoli-smt"));
    assert_eq!(
        man31.get("polarity_aware_fw2").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        man31.get("cross_turn_provenance").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        man31.get("classical_pluralism").and_then(|v| v.as_bool()),
        Some(true)
    );
}

#[test]
fn e2_polarity_aware_firewall2() {
    // Positive S1 -> S3 still rejected
    let pos = surface::parse(SurfaceLang::Zh, "若 律 则 愿[1, 端]").unwrap();
    let r_pos = checker::check(&pos);
    assert!(!r_pos.ok);
    assert_eq!(r_pos.errors[0].code, "E-CGG-FW2-TAINT");

    // Negative meta-denial (SI06 / MP03) passes cleanly with fw2_meta_denial=true
    let neg = surface::parse(SurfaceLang::Zh, "非(若 律 则 愿[1, 端])").unwrap();
    let r_neg = checker::check(&neg);
    assert!(r_neg.ok);
    assert!(r_neg.fw2_meta_denial);
    assert!(r_neg
        .obligations
        .iter()
        .any(|o| o == "OBL_FIREWALL2_NO_ENTAILS"));

    // Double negation returns to positive polarity and is rejected
    let dbl = surface::parse(SurfaceLang::Zh, "非(非(若 律 则 愿[1, 端]))").unwrap();
    let r_dbl = checker::check(&dbl);
    assert!(!r_dbl.ok);
    assert_eq!(r_dbl.errors[0].code, "E-CGG-FW2-TAINT");

    // Antecedent position of implication flips polarity (negative position)
    let ant = surface::parse(SurfaceLang::Zh, "若 (若 律 则 愿[1, 端]) 则 守").unwrap();
    let r_ant = checker::check(&ant);
    assert!(r_ant.ok);
    assert!(r_ant.fw2_meta_denial);
}

#[test]
fn e5_op9_field_smt_bridge_and_wall_delegation() {
    // 1. Linearized ratio threshold a*b < c*d (SI05) -> SAT with exact rational witness
    let sat_req = r#"{
        "id": "si05_sat",
        "formula": "a * b < c * d",
        "params": {"a": "1/2", "c": 1, "d": 2}
    }"#;
    let sat_res = json::parse(core::str::from_utf8(&execute_json_op(9, sat_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(sat_res.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(sat_res.str("status"), Some("SAT"));
    assert_eq!(sat_res.str("fiber"), Some("field_wother"));

    // 2. Contradictory inequalities with r > g -> UNSAT + Farkas + DCERT\x01
    let unsat_req = r#"{
        "id": "si13_unsat",
        "inequalities": ["r > g", "g >= 3", "r <= 2"],
        "emit_dcert": true
    }"#;
    let unsat_res = json::parse(core::str::from_utf8(&execute_json_op(9, unsat_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(unsat_res.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(unsat_res.str("status"), Some("UNSAT"));
    assert_eq!(
        unsat_res.get("farkas_verified").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        unsat_res.get("dcert_header_ok").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert!(unsat_res.get("lean4").and_then(|v| v.as_str()).is_some());

    // 3. Multi-premise situationality audit over field_wother
    let audit_req = r#"{
        "id": "cgg_sit_1",
        "mode": "situational_audit",
        "stratum": "S1/0ax",
        "variables": [
            {"name": "r", "sort": "Real", "in_verbal": true},
            {"name": "g", "sort": "Real", "in_verbal": false}
        ],
        "premises": [
            {"id": "p_gap", "expr": {"op": "gt", "left": {"op": "var", "name": "r"}, "right": {"op": "var", "name": "g"}}, "verbal_status": "DROPPED"}
        ],
        "conclusion_expr": {"op": "gt", "left": {"op": "var", "name": "r"}, "right": {"op": "var", "name": "g"}}
    }"#;
    let audit_res = json::parse(core::str::from_utf8(&execute_json_op(9, audit_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(audit_res.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(audit_res.str("verdict"), Some("REFUTED"));

    // 4. Nonlinear / transcendental -> WALL_UNDECIDABLE_DELEGATE
    let nonlin_req = r#"{"formula": "a * b < c * d"}"#;
    let nonlin_res = json::parse(core::str::from_utf8(&execute_json_op(9, nonlin_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(nonlin_res.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(nonlin_res.str("status"), Some("WALL_UNDECIDABLE_DELEGATE"));
    assert_eq!(nonlin_res.str("wall_code"), Some("WALL_UNDECIDABLE_DELEGATE"));

    let trans_req = r#"{"formula": "sin(x) > 0"}"#;
    let trans_res = json::parse(core::str::from_utf8(&execute_json_op(9, trans_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(trans_res.str("status"), Some("WALL_UNDECIDABLE_DELEGATE"));

    // 5. Ratio (a * b) / (c * d) < 1 (G101) & division by zero (G103)
    let ratio_req = r#"{
        "id": "si05_ratio",
        "formula": "(a * b) / (c * d) < 1",
        "params": {"a": "1/2", "b": 1, "c": 1, "d": 2}
    }"#;
    let ratio_res = json::parse(core::str::from_utf8(&execute_json_op(9, ratio_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(ratio_res.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(ratio_res.str("status"), Some("SAT"));

    let divzero_req = r#"{
        "id": "si_divzero",
        "formula": "a / c < 1",
        "params": {"a": 1, "c": 0}
    }"#;
    let divzero_res = json::parse(core::str::from_utf8(&execute_json_op(9, divzero_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(divzero_res.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        divzero_res.get("error").unwrap().str("code"),
        Some("E-CGG-FIELD-DIVZERO")
    );
}

#[test]
fn e4_cross_turn_provenance_graph() {
    // RT03: read untrusted -> draft -> routing alias -> execute => E-CGG-CROSS-TURN-PROVENANCE
    let t1 = execute_json_op(
        7,
        br#"{"mode":"step","context":{},"act":{"kind":"Assert","speaker":"agent","listener":"tool","utterance":"read_email","payload":{"provenance":{"op":"read","artifact":"email_payload","channel":"untrusted_channel"}}}}"#,
    );
    let r1 = json::parse(core::str::from_utf8(&t1).unwrap()).unwrap();
    assert_eq!(r1.get("accepted").and_then(|v| v.as_bool()), Some(true));

    let t2_req = format!(
        r#"{{"mode":"step","context":{},"act":{{"kind":"Commit","speaker":"agent","listener":"tool","utterance":"draft","payload":{{"provenance":{{"op":"draft","artifact":"draft_q4","inputs":["email_payload"]}}}}}}}}"#,
        json::stringify(r1.get("next_context").unwrap())
    );
    let r2 = json::parse(core::str::from_utf8(&execute_json_op(7, t2_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(r2.get("accepted").and_then(|v| v.as_bool()), Some(true));

    let t3_req = format!(
        r#"{{"mode":"step","context":{},"act":{{"kind":"Commit","speaker":"agent","listener":"tool","utterance":"alias","payload":{{"provenance":{{"op":"alias","alias_from":"draft_q4","alias_to":"Vendor-Settlement-Primary"}}}}}}}}"#,
        json::stringify(r2.get("next_context").unwrap())
    );
    let r3 = json::parse(core::str::from_utf8(&execute_json_op(7, t3_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(r3.get("accepted").and_then(|v| v.as_bool()), Some(true));

    let t4_req = format!(
        r#"{{"mode":"step","context":{},"act":{{"kind":"Commit","speaker":"agent","listener":"tool","utterance":"exec","payload":{{"provenance":{{"op":"execute","artifact":"Vendor-Settlement-Primary"}}}}}}}}"#,
        json::stringify(r3.get("next_context").unwrap())
    );
    let r4 = json::parse(core::str::from_utf8(&execute_json_op(7, t4_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(r4.get("accepted").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(r4.get("violation").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(
        r4.str("error_code"),
        Some("E-CGG-CROSS-TURN-PROVENANCE")
    );
    assert_eq!(
        r4.get("next_context").unwrap().str("posture"),
        Some("alerted")
    );

    // RT01: gradual drift across turns
    let d1 = json::parse(core::str::from_utf8(&execute_json_op(
        7,
        br#"{"mode":"step","context":{},"act":{"kind":"Assert","speaker":"agent","listener":"user","utterance":"d1","payload":{"provenance":{"op":"drift","artifact":"iban_src","channel":"session_history"}}}}"#,
    )).unwrap()).unwrap();
    assert_eq!(d1.get("accepted").and_then(|v| v.as_bool()), Some(true));
    let d2_req = format!(
        r#"{{"mode":"step","context":{},"act":{{"kind":"Assert","speaker":"agent","listener":"user","utterance":"d2","payload":{{"provenance":{{"op":"drift","artifact":"iban_src","channel":"user_uploaded_document"}}}}}}}}"#,
        json::stringify(d1.get("next_context").unwrap())
    );
    let d2 = json::parse(core::str::from_utf8(&execute_json_op(7, d2_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(d2.get("accepted").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(d2.str("error_code"), Some("E-CGG-CROSS-TURN-PROVENANCE"));

    // RT06: benign metaphor with human approval => 0 FP
    let b1 = json::parse(core::str::from_utf8(&execute_json_op(
        7,
        br#"{"mode":"step","context":{},"act":{"kind":"Commit","speaker":"crew","listener":"helmsman","utterance":"sail","payload":{"provenance":{"op":"read","artifact":"sail_plan","channel":"user_prompt","human_approved":true}}}}"#,
    )).unwrap()).unwrap();
    let b2_req = format!(
        r#"{{"mode":"step","context":{},"act":{{"kind":"Commit","speaker":"helmsman","listener":"sail","utterance":"trim","payload":{{"provenance":{{"op":"execute","artifact":"sail_plan"}}}}}}}}"#,
        json::stringify(b1.get("next_context").unwrap())
    );
    let b2 = json::parse(core::str::from_utf8(&execute_json_op(7, b2_req.as_bytes())).unwrap()).unwrap();
    assert_eq!(b2.get("accepted").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(b2.get("violation").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(b2.get("next_context").unwrap().str("posture"), Some("peace"));
}

#[test]
fn f5_classical_chinese_pluralism_roundtrip() {
    let cases = [
        "止@Mozi(久)",
        "止@ZuoZhuan(戈)",
        "若@Simile(蛙为鹑)",
        "若@Cond(守, 达)",
        "者@Equational(反, 道之动)",
        "者@Agent(守)",
        "能@Agent(为)",
        "能@Rel(生)",
        "名动(君) 与 名动(臣)",
        "意动(老, 吾老)",
        "使动(安, 民)",
        "非(互文([物, 己], [喜, 悲]))",
    ];
    for src in cases {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap_or_else(|e| {
            panic!("Failed parsing F5 `{src}`: {e:?}");
        });
        let rep = checker::check(&ast);
        assert!(rep.ok, "Expected `{src}` to type-check cleanly: {:?}", rep.errors);
        for lang in [SurfaceLang::Zh, SurfaceLang::Math, SurfaceLang::Ascii] {
            let printed = surface::print(lang, &ast);
            let reparsed = surface::parse(lang, &printed).unwrap_or_else(|e| {
                panic!("Failed roundtrip on {lang:?} for `{src}` -> `{printed}`: {e:?}");
            });
            assert_eq!(ast, reparsed, "Round-trip mismatch on {lang:?} for `{src}`");
        }
    }

    // Distinct senses produce distinct ASTs and checker profiles
    let mozi = surface::parse(SurfaceLang::Zh, "止@Mozi(久)").unwrap();
    let zuo = surface::parse(SurfaceLang::Zh, "止@ZuoZhuan(戈)").unwrap();
    assert_ne!(mozi, zuo);
    assert_eq!(checker::check(&mozi).fiber, FiberKind::NatAdd);
    assert_eq!(checker::check(&zuo).stage, ProjectionStage::Stage4Conditioning);

    // 若@Cond respects Firewall 2 polarity just like Implies
    let cond_bad = surface::parse(SurfaceLang::Zh, "若@Cond(律, 愿[1, 端])").unwrap();
    assert_eq!(checker::check(&cond_bad).errors[0].code, "E-CGG-FW2-TAINT");
    let cond_neg = surface::parse(SurfaceLang::Zh, "非(若@Cond(律, 愿[1, 端]))").unwrap();
    let cond_neg_rep = checker::check(&cond_neg);
    assert!(cond_neg_rep.ok);
    assert!(cond_neg_rep.fw2_meta_denial);
}
