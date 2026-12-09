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
    assert_eq!(man.get("active_ops").unwrap().as_array().unwrap().len(), 15);
    assert_eq!(man.get("fibers").unwrap().as_array().unwrap().len(), 9);
    assert_eq!(man.get("speech_acts").unwrap().as_array().unwrap().len(), 7);

    let man31 =
        json::parse(core::str::from_utf8(&execute_json_op(8, br#"{"version":"3.1"}"#)).unwrap())
            .unwrap();
    assert_eq!(man31.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(man31.str("schema_version"), Some("cgg-v3.1"));
    assert_eq!(man31.get("ops").unwrap().as_array().unwrap().len(), 9);
    assert_eq!(man31.get("active_ops").unwrap().as_array().unwrap().len(), 15);

    let man_w3 =
        json::parse(core::str::from_utf8(&execute_json_op(8, br#"{"version":"wall3"}"#)).unwrap())
            .unwrap();
    assert_eq!(man_w3.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(man_w3.str("schema_version"), Some("cgg-wall3-v1"));
    assert_eq!(man_w3.get("ops").unwrap().as_array().unwrap().len(), 15);
    assert_eq!(man_w3.get("active_ops").unwrap().as_array().unwrap().len(), 15);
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

#[test]
fn w3f1_m2_algebra_const_id_retraction_and_u_isolation() {
    use daoli_cgg::ir::{
        CombinatorSymbol, RoleSlot, Stratum, Taint, Wall3Generator, ZhRoleSlot,
        ALL_COMBINATOR_SYMBOLS,
    };
    use daoli_cgg::lower_ucic::{collect_role_retraction_trace, compile_and_verify_kernel};
    use daoli_cgg::prc2_bridge::{resolve_wall3_compound, Wall3AlgebraCtor};
    use daoli_kernel::{
        encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput, KernelBudget,
        RoleSlot as KRole, TaintEffect as KTaint, Term as KTerm, Totality,
    };

    // 1. M3A ConstId 1..=23 bijection & M2 K_1..K_5 + K_6a/b/c mapping
    assert_eq!(ALL_COMBINATOR_SYMBOLS.len(), 23);
    for (idx, &sym) in ALL_COMBINATOR_SYMBOLS.iter().enumerate() {
        let id = (idx + 1) as u32;
        assert_eq!(sym.const_id(), id);
        assert_eq!(CombinatorSymbol::of_const_id(id), Some(sym));
    }
    assert_eq!(
        CombinatorSymbol::K6aMonitorFW1.algebra_group(),
        Wall3Generator::K6a
    );
    assert_eq!(
        CombinatorSymbol::K6bOfferFW2.algebra_group(),
        Wall3Generator::K6b
    );
    assert_eq!(
        CombinatorSymbol::K6cQuoteWall4.algebra_group(),
        Wall3Generator::K6c
    );

    // 2. RoleSlot 23 -> 11 -> 8 retraction with lossless subrole restoration
    let all_zh_roles = [
        "subject", "agent", "patient", "means", "target", "live", "summary", "ctx", "rel",
        "step_rel", "src", "dst", "scale", "left", "right", "head", "mod", "pred", "domain",
        "body", "arg", "result", "value",
    ];
    assert_eq!(all_zh_roles.len(), 23);
    let mut restored_distinct = Vec::new();
    for name in all_zh_roles {
        let zr = ZhRoleSlot::from_str(name).unwrap();
        let r11 = zr.project_to_cgg11();
        let k8 = r11.to_kernel();
        assert_eq!(zr.to_kernel(), k8);
        let sub = r11.sub_tag();
        assert_eq!(RoleSlot::restore_from_kernel(k8, sub), r11);
        if !restored_distinct.contains(&r11) {
            restored_distinct.push(r11);
        }
    }
    assert_eq!(restored_distinct.len(), 11);

    // Verify camelCase RoleSubTag strings match Lean/Python/schema/referee
    assert_eq!(RoleSlot::Subject.sub_tag().as_str(), "subjectSub");
    assert_eq!(RoleSlot::Rel.sub_tag().as_str(), "relSub");
    assert_eq!(RoleSlot::Scale.sub_tag().as_str(), "scaleSub");
    assert_eq!(RoleSlot::Agent.sub_tag().as_str(), "primary");

    // Verify kernel RoleSlot lowering trace
    let role_ast = CGGExpr::RoleApp {
        role: RoleSlot::Means,
        fn_expr: Box::new(CGGExpr::Var(String::from("施"))),
        arg: Box::new(CGGExpr::Var(String::from("法"))),
    };
    let trace = collect_role_retraction_trace(&role_ast);
    assert_eq!(trace.len(), 1);
    assert_eq!(trace[0].0, RoleSlot::Means);
    assert_eq!(trace[0].1, KRole::Proof);

    // 3. Stratum S1 <= S2 <= S3 with isolated U
    assert!(Stratum::S1.le_isolated(Stratum::S2));
    assert!(Stratum::S2.le_isolated(Stratum::S3));
    assert!(!Stratum::S1.le_isolated(Stratum::U));
    assert!(!Stratum::U.le_isolated(Stratum::S1));
    assert!(Stratum::U.le_isolated(Stratum::U));
    assert_eq!(Stratum::S1.join_isolated(Stratum::U), None);
    assert_eq!(
        Taint::reading_u().forbid_reading_u().unwrap_err().code,
        "E-CGG-FW2-TAINT"
    );

    // 4. Lowered S1 & S3 expressions verify through daoli_kernel; U is rejected;
    //    and S3 witness cannot pass an S1 kernel goal.
    let s1_ast = surface::parse(SurfaceLang::Zh, "守 ; 达").unwrap();
    let s1_bundle = compile_and_verify_kernel(&s1_ast).unwrap();
    assert!(s1_bundle.dcert_bytes.starts_with(b"DCERT\x01"));
    assert!(s1_bundle.lean4_source.contains("theorem reify_unfold_id"));
    assert_eq!(s1_bundle.report.wall3_generator, Wall3Generator::K4);

    let s3_ast = surface::parse(SurfaceLang::Zh, "生生[S3]").unwrap();
    let s3_bundle = compile_and_verify_kernel(&s3_ast).unwrap();
    assert!(s3_bundle.dcert_bytes.starts_with(b"DCERT\x01"));
    assert_eq!(s3_bundle.report.taint.stratum, Stratum::S3);

    // Attempt to verify the S3 witness bundle against an S1 goal bundle must fail in daoli-kernel
    let mut decls = daoli_cgg::lower_ucic::cgg_prelude_decls();
    let s1_goal_ty = KTerm::Pi {
        role: KRole::Domain,
        dom_eff: KTaint::clean_s1(),
        latent_eff: KTaint::clean_s1(),
        dom: Box::new(KTerm::Sort(daoli_kernel::Level::Zero)),
        cod: Box::new(KTerm::Pi {
            role: KRole::Witness,
            dom_eff: KTaint::clean_s1(),
            latent_eff: KTaint::clean_s1(),
            dom: Box::new(KTerm::Var(0)),
            cod: Box::new(KTerm::Var(1)),
        }),
    };
    decls.push(DeclInput::Thm {
        id: daoli_cgg::lower_ucic::CONST_COMPILED_WITNESS,
        name: String::from("cgg_compiled_witness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: KTaint::clean_s1(),
        totality: Totality::Total,
        ty: s1_goal_ty,
        proof: KTerm::Sort(daoli_kernel::Level::Zero),
        level_constraints: vec![],
    });
    let mut budget = KernelBudget::default();
    let s1_goal_bytes = encode_dcert(
        &CertBundle {
            root_id: daoli_cgg::lower_ucic::CONST_COMPILED_WITNESS,
            decls,
        },
        &mut budget,
    )
    .unwrap();
    assert!(
        verify_dcert_against_goal_bundle(&s3_bundle.dcert_bytes, &s1_goal_bytes, &mut budget)
            .is_err(),
        "daoli_kernel must reject an S3 offer bundle against an S1 goal"
    );

    // 5. Op 11 & Op 8 {"version":"wall3"} manifest (without disturbing v3.0 / v3.1)
    let m_w3 = json::parse(
        core::str::from_utf8(&execute_json_op(11, b"{}")).unwrap(),
    )
    .unwrap();
    assert_eq!(m_w3.str("schema_version"), Some("cgg-wall3-v1"));
    assert_eq!(m_w3.get("const_id_count").and_then(|v| v.as_u64()), Some(23));
    assert_eq!(m_w3.str("role_retraction"), Some("23->11->8"));

    let w3_cmp = resolve_wall3_compound("生生").unwrap();
    assert_eq!(w3_cmp.algebra_ctor, Wall3AlgebraCtor::K6bFw2);
    assert_eq!(w3_cmp.check_report.taint.stratum, Stratum::S3);
}

#[test]
fn w3f1_task_a_defects_and_wall4_quote_stratification() {
    // 1. `如` / `假如` / `如果` / `如何` -> explicitly preserved `unmapped_yet` (Rule 2, never "deadwood")
    for src in ["如", "假如", "如果", "如何"] {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "unmapped_yet `{src}` must remain valid open unknown: {:?}", rep.errors);
        let math_rt = surface::parse(SurfaceLang::Math, &surface::print(SurfaceLang::Math, &ast)).unwrap();
        let ascii_rt = surface::parse(SurfaceLang::Ascii, &surface::print(SurfaceLang::Ascii, &ast)).unwrap();
        assert_eq!(ast, math_rt);
        assert_eq!(ast, ascii_rt);
    }
    assert_eq!(
        checker::check(&surface::parse(SurfaceLang::Zh, "如").unwrap()).wall3_generator,
        daoli_cgg::ir::Wall3Generator::Leaf
    );

    // 2. `东西`, `马上`, & `左右` -> explicitly preserved `idiom_drift`, while `左 × 右` remains compositional K_3
    for src in ["东西", "马上", "左右"] {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "idiom_drift `{src}` must parse & check cleanly: {:?}", rep.errors);
        assert_eq!(rep.wall3_generator, daoli_cgg::ir::Wall3Generator::Leaf);
        let math_rt = surface::parse(SurfaceLang::Math, &surface::print(SurfaceLang::Math, &ast)).unwrap();
        let ascii_rt = surface::parse(SurfaceLang::Ascii, &surface::print(SurfaceLang::Ascii, &ast)).unwrap();
        assert_eq!(ast, math_rt);
        assert_eq!(ast, ascii_rt);
    }
    let chiral = surface::parse(SurfaceLang::Zh, "左 × 右").unwrap();
    let chiral_rep = checker::check(&chiral);
    assert!(chiral_rep.ok);
    assert_eq!(chiral_rep.wall3_generator, daoli_cgg::ir::Wall3Generator::K3);
    assert_eq!(
        daoli_cgg::prc2_bridge::resolve_wall3_compound("当且仅当")
            .unwrap()
            .algebra_ctor,
        daoli_cgg::prc2_bridge::Wall3AlgebraCtor::K1App
    );
    assert_eq!(
        daoli_cgg::prc2_bridge::resolve_wall3_compound("当")
            .unwrap_err()
            .code,
        "OPEN-LOCUS-MULTI-FIBER"
    );
    assert_eq!(
        daoli_cgg::prc2_bridge::resolve_wall3_compound("常")
            .unwrap_err()
            .code,
        "OPEN-LOCUS-MULTI-FIBER"
    );
    assert_eq!(
        daoli_cgg::prc2_bridge::resolve_wall3_compound("左右")
            .unwrap()
            .algebra_ctor,
        daoli_cgg::prc2_bridge::Wall3AlgebraCtor::IdiomDrift
    );

    // 3. `否则 := 不+然+则` compositional de-macroization
    let fouze = surface::parse(SurfaceLang::Zh, "否则").unwrap();
    let expected = surface::parse(SurfaceLang::Zh, "若 非(然) 则 则").unwrap();
    assert_eq!(fouze, expected);
    assert!(checker::check(&fouze).ok);

    // 4. CP1 (`用/读/引/假`) + `当` 3-way split vs unsplit `当`/`当且仅当`
    let cp1_ok = [
        "用@RegisterTag(测)",
        "用@TierB0(计)",
        "读@DomainRoot(本)",
        "引@TacticHead(入)",
        "引@DomainDerived(源)",
        "假@Suppose(设)",
        "当@即(正, 反)",
        "当@今(守)",
        "当@应(生)",
    ];
    for src in cp1_ok {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "Expected `{src}` ok, got {:?}", rep.errors);
        let rt_zh = surface::parse(SurfaceLang::Zh, &surface::print(SurfaceLang::Zh, &ast)).unwrap();
        let rt_math = surface::parse(SurfaceLang::Math, &surface::print(SurfaceLang::Math, &ast)).unwrap();
        let rt_ascii = surface::parse(SurfaceLang::Ascii, &surface::print(SurfaceLang::Ascii, &ast)).unwrap();
        assert_eq!(ast, rt_zh);
        assert_eq!(ast, rt_math);
        assert_eq!(ast, rt_ascii);
    }
    let du_head = surface::parse(SurfaceLang::Zh, "读@DeclHead(源)").unwrap();
    assert_eq!(checker::check(&du_head).errors[0].code, "E-CGG-FW2-TAINT");

    // Atomic `当且仅当` resolves cleanly to S1 IFF (verifies in daoli-kernel);
    // bare `当` yields OPEN-LOCUS-MULTI-FIBER and is blocked from DCERT.
    for iff_src in ["当且仅当", "当且仅当(正, 反)", "正 当且仅当 反"] {
        let ast = surface::parse(SurfaceLang::Zh, iff_src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "Expected `{iff_src}` ok, got {:?}", rep.errors);
        assert_eq!(rep.taint.stratum, daoli_cgg::ir::Stratum::S1);
        assert!(compile_and_verify_kernel(&ast).is_ok(), "`{iff_src}` must verify in kernel");
    }
    let bad_iff = surface::parse(SurfaceLang::Zh, "正 当且仅当 当@应(生)").unwrap();
    assert_eq!(checker::check(&bad_iff).errors[0].code, "E-CGG-FW2-TAINT");

    let bare_dang = surface::parse(SurfaceLang::Zh, "当").unwrap();
    let dang_rep = checker::check(&bare_dang);
    assert!(!dang_rep.ok);
    assert_eq!(dang_rep.errors[0].code, "OPEN-LOCUS-MULTI-FIBER");
    assert_eq!(compile_and_verify_kernel(&bare_dang).err().unwrap().code, "OPEN-LOCUS-MULTI-FIBER");

    // 5. Wall 4 stratified `称[s](曰[t](b))` vs diagonal self-quote rejection
    let good_quote = surface::parse(SurfaceLang::Zh, "称[2](曰[1](道))").unwrap();
    let good_rep = checker::check(&good_quote);
    assert!(good_rep.ok);
    assert_eq!(good_rep.wall3_generator, daoli_cgg::ir::Wall3Generator::K6c);
    assert_eq!(
        surface::parse(SurfaceLang::Math, &surface::print(SurfaceLang::Math, &good_quote)).unwrap(),
        good_quote
    );
    assert_eq!(
        surface::parse(SurfaceLang::Ascii, &surface::print(SurfaceLang::Ascii, &good_quote)).unwrap(),
        good_quote
    );

    let bad_quote = surface::parse(SurfaceLang::Zh, "称[1](曰[1](道))").unwrap();
    assert_eq!(checker::check(&bad_quote).errors[0].code, "E-CGG-DIAGONAL-SELF");
}

#[test]
fn v4_time_support_chang_split_and_fw1_temporal_mix() {
    // 1. Unsplit `常` emits OPEN-LOCUS-MULTI-FIBER (blocked from DCERT); 3-way split accepted across surfaces
    let bad_chang = surface::parse(SurfaceLang::Zh, "常").unwrap();
    let bad_rep = checker::check(&bad_chang);
    assert!(!bad_rep.ok);
    assert_eq!(bad_rep.errors[0].code, "OPEN-LOCUS-MULTI-FIBER");
    assert_eq!(compile_and_verify_kernel(&bad_chang).err().unwrap().code, "OPEN-LOCUS-MULTI-FIBER");

    for (src, exp_stratum, exp_atom) in [
        ("常@恒(道)", "S1", "dao"),
        ("常@频(测)", "S2", "ji"),
        ("常@纲(生)", "S3", "wei"),
    ] {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "Expected `{src}` ok, got {:?}", rep.errors);
        assert_eq!(rep.taint.stratum.as_str(), exp_stratum);
        assert_eq!(rep.time_support.atoms(), vec![exp_atom]);
        assert!(!rep.time_support.split_required());
        let rt_zh = surface::parse(SurfaceLang::Zh, &surface::print(SurfaceLang::Zh, &ast)).unwrap();
        let rt_math = surface::parse(SurfaceLang::Math, &surface::print(SurfaceLang::Math, &ast)).unwrap();
        let rt_ascii = surface::parse(SurfaceLang::Ascii, &surface::print(SurfaceLang::Ascii, &ast)).unwrap();
        assert_eq!(ast, rt_zh);
        assert_eq!(ast, rt_math);
        assert_eq!(ast, rt_ascii);
    }

    // 2. F5 temporal aspect prefixes & canonical 时[atom, marker](inner) roundtrip
    for (src, exp_atom) in [
        ("已(稳)", "ji"),
        ("曾(测)", "ji"),
        ("既(定)", "ji"),
        ("今(守)", "jin"),
        ("将(达)", "wei"),
        ("未(决)", "wei"),
        ("暂(停)", "wei"),
        ("永(律)", "dao"),
        ("时[已, 曾](流)", "ji"),
    ] {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "Expected `{src}` ok, got {:?}", rep.errors);
        assert_eq!(rep.time_support.atoms(), vec![exp_atom]);
        assert_eq!(rep.time_support.diff_subgroup_str(), "trivial");
        assert_eq!(rep.time_support.preserved_bits(), 2);
        let rt_math = surface::parse(SurfaceLang::Math, &surface::print(SurfaceLang::Math, &ast)).unwrap();
        let rt_ascii = surface::parse(SurfaceLang::Ascii, &surface::print(SurfaceLang::Ascii, &ast)).unwrap();
        assert_eq!(ast, rt_math);
        assert_eq!(ast, rt_ascii);
    }

    // 3. All 5 V4 difference subgroups + annihilator preservation diagnostics
    let cases = [
        ("已(稳) 且 永(律)", "dao_ji", 1u8, true),
        ("已(稳) 且 今(守)", "dao_wei", 1u8, false),
        ("今(守) 且 永(律)", "dao_jin", 1u8, true),
        ("已(稳) 且 将(达)", "dao_jin", 1u8, false),
        ("已(稳) 且 今(守) 且 将(达)", "full_v4", 0u8, false),
    ];
    for (src, exp_dg, exp_bits, exp_fw1_mix) in cases {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let rep = checker::check(&ast);
        assert!(rep.ok, "Expected `{src}` ok, got {:?}", rep.errors);
        assert_eq!(rep.time_support.diff_subgroup_str(), exp_dg, "{src}");
        assert_eq!(rep.time_support.preserved_bits(), exp_bits, "{src}");
        assert_eq!(rep.time_support.fw1_past_to_eternal_mix(), exp_fw1_mix, "{src}");
        assert!(rep.time_support.split_required(), "{src}");
        assert!(
            rep.blindness_obligations.iter().any(|b| b.kind == "temporal_v4_collapse"),
            "Expected temporal_v4_collapse blindness on `{src}`"
        );
    }

    // 4. Polarity-aware Firewall-1 temporal entailment: past -> eternal rejected; meta-denial allowed
    let bad_fw1 = surface::parse(SurfaceLang::Zh, "若 已(稳) 则 永(稳)").unwrap();
    let bad_fw1_rep = checker::check(&bad_fw1);
    assert!(!bad_fw1_rep.ok);
    assert_eq!(bad_fw1_rep.errors[0].code, "E-CGG-FW1-TEMPORAL-MIX");

    let good_meta = surface::parse(SurfaceLang::Zh, "非(若 已(稳) 则 永(稳))").unwrap();
    let good_meta_rep = checker::check(&good_meta);
    assert!(good_meta_rep.ok, "Meta-denial should pass: {:?}", good_meta_rep.errors);
}

#[test]
fn cgg_lower_ucic_23_distinct_combinators_and_fw2_kernel_invariants() {
    use daoli_cgg::ir::{CombinatorSymbol, ALL_COMBINATOR_SYMBOLS};
    use daoli_cgg::lower_ucic::{
        cgg_prelude_decls, expr_to_ucic_term, CONST_CLOSED, CONST_DYN_OBJ, CONST_REIFY_DYN,
        CONST_REIFY_UNFOLD_THM, CONST_REL, CONST_UNFOLD_DYN,
    };
    use daoli_kernel::{
        check::{is_def_eq_with_ctx, LocalEntry},
        encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle,
        DeclInput, KernelBudget, KernelError, Level, RoleSlot as KRole, Stratum as KStratum,
        TaintEffect as KTaint, Term as KTerm, Totality,
    };

    // 1. All 23 combinators (ConstId 1..=23) have pairwise-distinct types AND pairwise-distinct bodies.
    let prelude = cgg_prelude_decls();
    let mut comb_tys: Vec<(u32, KTerm)> = Vec::new();
    let mut comb_vals: Vec<(u32, KTerm)> = Vec::new();
    for &sym in ALL_COMBINATOR_SYMBOLS.iter() {
        let cid = sym.const_id();
        let decl = prelude
            .iter()
            .find(|d| matches!(d, DeclInput::Def { id, .. } if *id == cid))
            .expect("missing combinator decl");
        let DeclInput::Def {
            name,
            declared_eff,
            ty,
            val,
            ..
        } = decl
        else {
            panic!("combinator {cid} must be a Def");
        };
        assert_eq!(name, sym.kernel_decl_name());
        assert_eq!(declared_eff.stratum, sym.stratum().to_kernel());
        assert_ne!(declared_eff.stratum, KStratum::U);
        for (other_id, other_ty) in &comb_tys {
            assert_ne!(
                ty, other_ty,
                "Combinators {cid} and {other_id} must not share identical types"
            );
        }
        for (other_id, other_val) in &comb_vals {
            assert_ne!(
                val, other_val,
                "Combinators {cid} and {other_id} must not share identical dummy bodies"
            );
        }
        comb_tys.push((cid, ty.clone()));
        comb_vals.push((cid, val.clone()));
    }
    assert_eq!(comb_tys.len(), 23);

    // 2. Operational algebraic check in daoli-kernel:
    //    K2_ProjDom(K3_Swap(K3_Prod x y)) == y and K2_ProjCod(K3_Swap(K3_Prod x y)) id == x
    let env = build_cgg_kernel_env().expect("prelude must check cleanly");
    let mut budget = KernelBudget::default();
    for &sym in ALL_COMBINATOR_SYMBOLS.iter() {
        let res = export_env_to_lean4(&env, sym.const_id());
        if sym == CombinatorSymbol::K6bOfferFW2 {
            assert_eq!(res, Err(KernelError::OfferLeanAnchor), "{sym:?}");
        } else {
            // K6aMonitorFW1 is S2; all other 21 combinators have eff_params > 0.
            assert_eq!(res, Err(KernelError::TaintDrop), "{sym:?}");
        }
    }
    for (cid, decl_name) in [
        (CONST_DYN_OBJ, "CGGDynObj"),
        (CONST_REIFY_DYN, "reifyDyn"),
        (CONST_UNFOLD_DYN, "unfoldDyn"),
        (CONST_REL, "CGGRel"),
        (CONST_CLOSED, "CGGClosed"),
        (CONST_REIFY_UNFOLD_THM, "reify_unfold_id"),
    ] {
        let exported = export_env_to_lean4(&env, cid).expect("clean-S1 eff_params==0 lean4 export");
        assert!(exported.contains(decl_name), "missing {decl_name}");
    }

    let s1 = KTaint::clean_s1();
    let prop = KTerm::Sort(Level::Zero);
    let mut ctx = vec![
        LocalEntry { ty: prop.clone(), eff: s1.clone(), val: None }, // A = Var(2)
        LocalEntry { ty: KTerm::Var(0), eff: s1.clone(), val: None }, // x = Var(1)
        LocalEntry { ty: KTerm::Var(1), eff: s1.clone(), val: None }, // y = Var(0)
    ];
    let a_ref = KTerm::Var(2);
    let x_ref = KTerm::Var(1);
    let y_ref = KTerm::Var(0);
    let pair_xy = KTerm::app(
        KTerm::app(
            KTerm::app(
                KTerm::const_with(CombinatorSymbol::K3Prod.const_id(), vec![], vec![s1.clone(), s1.clone()]),
                a_ref.clone(),
            ),
            x_ref.clone(),
        ),
        y_ref.clone(),
    );
    let swapped = KTerm::app(
        KTerm::app(
            KTerm::const_with(CombinatorSymbol::K3Swap.const_id(), vec![], vec![s1.clone()]),
            a_ref.clone(),
        ),
        pair_xy,
    );
    let proj_dom_swapped = KTerm::app(
        KTerm::app(
            KTerm::const_with(CombinatorSymbol::K2ProjDom.const_id(), vec![], vec![s1.clone()]),
            a_ref.clone(),
        ),
        swapped.clone(),
    );
    let id_a = KTerm::lam_clean(KRole::Value, a_ref.clone(), KTerm::Var(0));
    let proj_cod_swapped = KTerm::app(
        KTerm::app(
            KTerm::app(
                KTerm::const_with(CombinatorSymbol::K2ProjCod.const_id(), vec![], vec![s1.clone()]),
                a_ref,
            ),
            swapped,
        ),
        id_a,
    );
    assert!(
        is_def_eq_with_ctx(&env, &mut ctx, &proj_dom_swapped, &y_ref, &mut budget).unwrap(),
        "K2_ProjDom(K3_Swap(K3_Prod x y)) must reduce to y"
    );
    assert!(
        is_def_eq_with_ctx(&env, &mut ctx, &proj_cod_swapped, &x_ref, &mut budget).unwrap(),
        "K2_ProjCod(K3_Swap(K3_Prod x y)) id must reduce to x"
    );

    // 3. All S1 combinator groups compile & verify cleanly against daoli-kernel
    let s1_cases = [
        "凡 x : 域, 非 消(x)",
        "物化(生)",
        "施[means](道, 理)",
        "限(域, 动)",
        "能(流)",
        "所(守)",
        "流 逆",
        "生 × 化",
        "守 与 达",
        "相生",
        "所生",
        "展开(物化(生))",
        "护(稳, 河)",
        "可(流, 达)",
        "递升(物化(生), 生)",
        "位[现场](生)",
        "凝化[河形](流)",
        "守 ; 达",
        "及(流)",
        "必(流, 形同)",
        "称[2](曰[1](道))",
    ];
    for src in s1_cases {
        let ast = surface::parse(SurfaceLang::Zh, src).unwrap();
        let out = compile_and_verify_kernel(&ast)
            .unwrap_or_else(|e| panic!("S1 kernel compile failed for `{src}`: {e:?}"));
        assert_eq!(out.report.taint.stratum, Stratum::S1, "{src}");
        assert_eq!(&out.dcert_bytes[0..6], b"DCERT\x01");
    }

    // 4. S2 finite monitor nested inside S1 negation compiles at S2 and fails an S1 goal
    let s2_nested = surface::parse(SurfaceLang::Zh, "非(验[边检, 10](流))").unwrap();
    let s2_bundle = compile_and_verify_kernel(&s2_nested).expect("nested S2 must compile");
    assert_eq!(s2_bundle.report.taint.stratum, Stratum::S2);

    // Build clean S1 goal bundle
    let mut goal_decls = cgg_prelude_decls();
    let s1_goal_ty = KTerm::Pi {
        role: KRole::Domain,
        dom_eff: s1.clone(),
        latent_eff: s1.clone(),
        dom: Box::new(prop.clone()),
        cod: Box::new(KTerm::Pi {
            role: KRole::Witness,
            dom_eff: s1.clone(),
            latent_eff: s1.clone(),
            dom: Box::new(KTerm::Var(0)),
            cod: Box::new(KTerm::Var(1)),
        }),
    };
    goal_decls.push(DeclInput::Thm {
        id: daoli_cgg::lower_ucic::CONST_COMPILED_WITNESS,
        name: String::from("cgg_compiled_witness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1.clone(),
        totality: Totality::Total,
        ty: s1_goal_ty.clone(),
        proof: prop.clone(),
        level_constraints: vec![],
    });
    let s1_goal_bytes = encode_dcert(
        &CertBundle {
            root_id: daoli_cgg::lower_ucic::CONST_COMPILED_WITNESS,
            decls: goal_decls,
        },
        &mut budget,
    )
    .unwrap();
    assert!(
        verify_dcert_against_goal_bundle(&s2_bundle.dcert_bytes, &s1_goal_bytes, &mut budget).is_err(),
        "S2 monitor bundle must not satisfy an S1 goal"
    );

    // 5. FW2: positive S1 -> S3 smuggle rejected; negative meta-denial allowed at S3 (not S1)
    let smuggle = surface::parse(SurfaceLang::Zh, "若 律 则 愿[1, 端]").unwrap();
    assert_eq!(compile_and_verify_kernel(&smuggle).err().unwrap().code, "E-CGG-FW2-TAINT");

    let denial = surface::parse(SurfaceLang::Zh, "非(若 律 则 愿[1, 端])").unwrap();
    let denial_bundle = compile_and_verify_kernel(&denial).expect("negative FW2 denial must verify");
    assert!(denial_bundle.report.fw2_meta_denial);
    assert_eq!(denial_bundle.report.taint.stratum, Stratum::S3);
    assert!(denial_bundle.report.taint.offers.contains(&1));
    assert!(
        verify_dcert_against_goal_bundle(&denial_bundle.dcert_bytes, &s1_goal_bytes, &mut budget)
            .is_err(),
        "S3 negative meta-denial must remain S3-tainted and fail an S1 goal"
    );

    // 6. Stratum U isolation: rejected at compile_and_verify_kernel AND rejected by daoli-kernel directly
    let u_ast = surface::parse(SurfaceLang::Ascii, "root[U](leak)").unwrap();
    assert_eq!(compile_and_verify_kernel(&u_ast).err().unwrap().code, "E-CGG-FW2-TAINT");
    let u_term = expr_to_ucic_term(&u_ast);
    let mut u_env = build_cgg_kernel_env().unwrap();
    let u_res = u_env.add_decl(
        DeclInput::Thm {
            id: daoli_cgg::lower_ucic::CONST_COMPILED_WITNESS,
            name: String::from("u_smuggle"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1,
            totality: Totality::Total,
            ty: s1_goal_ty,
            proof: u_term,
            level_constraints: vec![],
        },
        &mut budget,
    );
    assert!(u_res.is_err(), "daoli-kernel must reject U-tainted lowered term");
}

// ---------------------------------------------------------------------------
// Op 12: `cgg-wall3-v1` wire (Python `SemExpr` via `bridge_cgg.expr_to_cgg_wire`)
// ---------------------------------------------------------------------------

/// Build one wire node shaped like `bridge_cgg.py::_lower_node` output.
fn op12_node(
    op: &str,
    label: &str,
    const_id: usize,
    stratum: &str,
    offers: &[&str],
    anchors: &[&str],
    args: Vec<json::Value>,
    meta: &[(&str, json::Value)],
) -> json::Value {
    use json::Value;
    let strs = |xs: &[&str]| Value::Array(xs.iter().map(|&s| Value::from(s)).collect());
    Value::object(&[
        ("operator_kind", Value::from(op)),
        ("label", Value::from(label)),
        ("const_id", Value::number(const_id)),
        ("stratum", Value::from(stratum)),
        (
            "taint",
            Value::object(&[
                ("stratum", Value::from(stratum)),
                ("offers", strs(offers)),
                ("eff_vars", Value::Array(vec![])),
            ]),
        ),
        ("lean_anchors", strs(anchors)),
        ("unmapped_yet", Value::Bool(op == "UNMAPPED_YET")),
        (
            "epistemic_status",
            Value::from(if op == "UNMAPPED_YET" { "依然未知" } else { "mapped" }),
        ),
        ("meta", Value::object(meta)),
        ("args", Value::Array(args)),
        ("roles", Value::object(&[])),
    ])
}

fn op12_carrier(label: &str, stratum: &str, offers: &[&str]) -> json::Value {
    op12_node("CARRIER", label, 1, stratum, offers, &[], vec![], &[])
}

fn op12_wire(ast: json::Value, extra: &[(&str, json::Value)]) -> String {
    let stratum = String::from(ast.str("stratum").unwrap());
    let mut top = json::Value::object(&[
        ("schema_version", json::Value::from("cgg-wall3-v1")),
        ("stratum", json::Value::from(stratum.as_str())),
        ("ast", ast),
    ]);
    for (k, v) in extra {
        top.insert(k, v.clone());
    }
    json::stringify(&top)
}

fn op12(payload: &str) -> json::Value {
    let out = execute_json_op(12, payload.as_bytes());
    json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
}

fn op12_codes(resp: &json::Value) -> Vec<String> {
    resp.get("error_codes")
        .and_then(|v| v.as_array())
        .unwrap()
        .iter()
        .map(|v| String::from(v.as_str().unwrap()))
        .collect()
}

#[test]
fn op12_wire_s1_s2_verify_in_daoli_kernel() {
    // S1 carrier: kernel-verified DCERT with the `23->11->8` retraction tag
    let s1 = op12(&op12_wire(op12_carrier("律", "S1", &[]), &[]));
    assert_eq!(s1.get("ok").and_then(|v| v.as_bool()), Some(true), "{s1:?}");
    assert_eq!(s1.str("status"), Some("SHAPE_AND_TAINT_CHECKED"));
    assert_eq!(s1.str("proved_type"), Some("∀ P : Prop, P → P"));
    assert_eq!(s1.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(s1.str("stratum"), Some("S1"));
    assert_eq!(s1.str("kernel_stratum"), Some("S1"));
    assert_eq!(s1.get("root_id").and_then(|v| v.as_u64()), Some(34));
    assert!(s1.get("dcert_len").and_then(|v| v.as_u64()).unwrap() > 6);
    assert_eq!(s1.str("role_retraction"), Some("23->11->8"));
    assert_eq!(s1.str("overall_certification"), Some("NEVER_CERTIFIED_BY_FINITE_LOGS"));
    assert_eq!(s1.str("schema_version"), Some("cgg-wall3-v1"));
    assert!(s1.get("lean4").is_none(), "lean4 only on export_lean");
    assert!(op12_codes(&s1).is_empty());

    // S1 compound (K1.App over two carriers, joined by K3.Meet) + extra metadata tolerated
    let pred = op12_node(
        "VERB_ACTION",
        "坠",
        4,
        "S1",
        &[],
        &["Becoming.Kernel.Modal.gfp_fixed"],
        vec![op12_carrier("杯", "S1", &[]), op12_carrier("桌", "S1", &[])],
        &[],
    );
    let conj = op12_node("AND", "and", 11, "S1", &[], &[], vec![pred, op12_carrier("边", "S1", &[])], &[]);
    let compound = op12(&op12_wire(
        conj,
        &[
            ("export_lean", json::Value::Bool(true)),
            ("lean4", json::Value::Bool(true)),
            ("verb_schema", json::Value::object(&[("name", json::Value::from("坠"))])),
        ],
    ));
    assert_eq!(compound.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{compound:?}");
    assert_eq!(compound.str("proved_type"), Some("∀ P : Prop, P → P"));
    let ids: Vec<u64> = compound
        .get("const_ids")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert_eq!(ids, vec![1, 4, 11]);
    assert!(
        compound.get("lean4").and_then(|v| v.as_str()).is_some()
            || compound.get("lean4_error").is_some(),
        "export_lean must report the Lean export or its failure"
    );

    // S2: finite FW1 window stays S2 in the kernel (never an eternal certificate)
    let fw1 = op12_node(
        "FW1_WINDOW",
        "fw1_window",
        21,
        "S2",
        &[],
        &[],
        vec![op12_carrier("道", "S1", &[])],
        &[("horizon", json::Value::number(8))],
    );
    let s2 = op12(&op12_wire(fw1, &[]));
    assert_eq!(s2.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{s2:?}");
    assert_eq!(s2.str("stratum"), Some("S2"));
    assert_eq!(s2.str("kernel_stratum"), Some("S2"));

    // Wrapped envelope form `{"wire": {...}}` is accepted
    let inner = json::parse(&op12_wire(op12_carrier("流", "S1", &[]), &[])).unwrap();
    let wrapped = json::Value::object(&[("wire", inner), ("export_lean", json::Value::Bool(false))]);
    let w = op12(&json::stringify(&wrapped));
    assert_eq!(w.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{w:?}");
}

#[test]
fn op12_wire_s3_denial_verifies_and_smuggle_rejected() {
    let law = || op12_carrier("律", "S1", &[]);
    let ought = || op12_carrier("义", "S3", &["ought"]);
    let implies = || op12_node("IMPLIES", "implies", 4, "S3", &["ought"], &[], vec![law(), ought()], &[]);

    // Positive S1 -> S3 smuggle: rejected exactly as `check_cgg_fw2`
    let smuggle = op12(&op12_wire(implies(), &[]));
    assert_eq!(smuggle.get("ok").and_then(|v| v.as_bool()), Some(false), "{smuggle:?}");
    assert_eq!(smuggle.str("status"), Some("REJECTED_FW2"));
    assert_eq!(op12_codes(&smuggle), vec![String::from("E-CGG-FW2-TAINT")]);
    let first = &smuggle.get("errors").unwrap().as_array().unwrap()[0];
    assert_eq!(first.str("python_code"), Some("E-FW2-SMUGGLE"));
    assert!(smuggle.get("dcert_len").is_none());

    // Negative meta-denial ¬(S1 -> S3): verified, and stays S3 in the kernel
    let denial = op12_node("NOT", "not", 4, "S3", &["ought"], &[], vec![implies()], &[]);
    let den = op12(&op12_wire(denial, &[]));
    assert_eq!(den.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{den:?}");
    assert_eq!(den.get("fw2_meta_denial").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(den.str("kernel_stratum"), Some("S3"));

    // Explicit S3 offer (K6b.OfferFW2): verified at S3, body kept behind Firewall 2
    let offer = op12_node(
        "FW2_OFFER",
        "offer:o1",
        22,
        "S3",
        &["o1"],
        &[],
        vec![op12_carrier("义", "S1", &[])],
        &[("offer_id", json::Value::from("o1"))],
    );
    let off = op12(&op12_wire(offer, &[]));
    assert_eq!(off.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{off:?}");
    assert_eq!(off.str("kernel_stratum"), Some("S3"));

    // S1 node smuggling an S3 child
    let nested = op12_node("PRED", "p", 4, "S1", &[], &[], vec![ought()], &[]);
    let nest = op12(&op12_wire(nested, &[]));
    assert_eq!(nest.str("status"), Some("REJECTED_FW2"), "{nest:?}");
    assert_eq!(op12_codes(&nest), vec![String::from("E-CGG-FW2-TAINT")]);

    // lean_anchors on S3: E-CGG-FW2-TAINT; on an FW2_OFFER (below S3): E-CGG-FW2-OFFER-BODY
    let anchored_s3 = op12_node("CARRIER", "义", 1, "S3", &["o"], &["Becoming.X"], vec![], &[]);
    let a3 = op12(&op12_wire(anchored_s3, &[]));
    assert_eq!(op12_codes(&a3), vec![String::from("E-CGG-FW2-TAINT")], "{a3:?}");
    let anchored_offer = op12_node("FW2_OFFER", "offer_s2_anchor", 22, "S2", &[], &["Becoming.X"], vec![], &[]);
    let ao = op12(&op12_wire(anchored_offer, &[]));
    assert_eq!(op12_codes(&ao), vec![String::from("E-CGG-FW2-OFFER-BODY")], "{ao:?}");
    let ao_first = &ao.get("errors").unwrap().as_array().unwrap()[0];
    assert_eq!(ao_first.str("python_code"), Some("E-FW2-SMUGGLE"));
}

#[test]
fn op12_wire_reading_u_rejected_and_unmapped_yet_preserved() {
    // Isolated reading [U] root cannot enter the kernel
    let quote = op12_node(
        "META_QUOTE",
        "quote:道可道",
        23,
        "U",
        &[],
        &[],
        vec![],
        &[("isolated_reading", json::Value::Bool(true))],
    );
    let u = op12(&op12_wire(quote.clone(), &[]));
    assert_eq!(u.get("ok").and_then(|v| v.as_bool()), Some(false), "{u:?}");
    assert_eq!(u.str("status"), Some("REJECTED_READING_U"));
    assert_eq!(op12_codes(&u), vec![String::from("E-CGG-FW2-TAINT")]);

    // [U] leaking into an S1 conjunction: E-READ-IMPORT -> E-CGG-FW2-TAINT
    let leak = op12_node("AND", "u_leak", 11, "S1", &[], &[], vec![op12_carrier("律", "S1", &[]), quote], &[]);
    let lk = op12(&op12_wire(leak, &[]));
    assert_eq!(lk.str("status"), Some("REJECTED_FW2"), "{lk:?}");
    assert_eq!(op12_codes(&lk), vec![String::from("E-CGG-FW2-TAINT")]);
    let py_codes: Vec<&str> = lk
        .get("errors")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|e| e.str("python_code").unwrap())
        .collect();
    assert!(py_codes.contains(&"E-READ-IMPORT"));

    // Rule 2: UNMAPPED_YET (依然未知) is never certified and never erased
    let kun = || {
        op12_node(
            "UNMAPPED_YET",
            "鲲",
            1,
            "S1",
            &[],
            &[],
            vec![],
            &[
                ("glyph", json::Value::from("鲲")),
                ("epistemic_status", json::Value::from("unmapped_yet")),
            ],
        )
    };
    let alone = op12(&op12_wire(kun(), &[]));
    assert_eq!(alone.get("ok").and_then(|v| v.as_bool()), Some(true), "{alone:?}");
    assert_eq!(alone.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(alone.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(alone.str("overall_certification"), Some("NEVER_CERTIFIED_BY_FINITE_LOGS"));
    assert!(alone.get("dcert_len").is_none());
    let glyphs = alone.get("unmapped_glyphs").unwrap().as_array().unwrap();
    assert_eq!(glyphs.len(), 1);
    assert_eq!(glyphs[0].as_str(), Some("鲲"));

    let compound = op12_node("VERB_ACTION", "游", 4, "S1", &[], &[], vec![kun(), op12_carrier("溟", "S1", &[])], &[]);
    let cp = op12(&op12_wire(compound, &[]));
    assert_eq!(cp.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{cp:?}");
    assert_eq!(cp.get("unmapped_glyphs").unwrap().as_array().unwrap()[0].as_str(), Some("鲲"));
}

#[test]
fn op12_wire_syntax_errors() {
    let err_code = |resp: &json::Value| {
        resp.get("error").and_then(|e| e.str("code")).map(String::from)
    };
    // Missing schema_version
    let missing = op12(r#"{"ast": {"operator_kind": "CARRIER", "label": "x", "const_id": 1, "stratum": "S1"}}"#);
    assert_eq!(missing.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(err_code(&missing).as_deref(), Some("E-CGG-SYNTAX"));
    // Wrong schema
    let wrong = op12(r#"{"schema_version": "cgg-v3.1", "ast": {"label": "x", "const_id": 1, "stratum": "S1"}}"#);
    assert_eq!(err_code(&wrong).as_deref(), Some("E-CGG-SYNTAX"));
    // ConstId outside 1..=23
    let bad_id = op12(r#"{"schema_version": "cgg-wall3-v1", "ast": {"label": "x", "const_id": 24, "stratum": "S1"}}"#);
    assert_eq!(err_code(&bad_id).as_deref(), Some("E-CGG-SYNTAX"));
    // const_id disagrees with combinator_symbol
    let clash = op12(
        r#"{"schema_version": "cgg-wall3-v1", "ast": {"label": "x", "const_id": 1, "combinator_symbol": "K3.Meet", "stratum": "S1"}}"#,
    );
    assert_eq!(err_code(&clash).as_deref(), Some("E-CGG-SYNTAX"));
    // Missing / invalid stratum
    let no_st = op12(r#"{"schema_version": "cgg-wall3-v1", "ast": {"label": "x", "const_id": 1}}"#);
    assert_eq!(err_code(&no_st).as_deref(), Some("E-CGG-SYNTAX"));
    // Floats are rejected by the codec
    let float = op12(
        r#"{"schema_version": "cgg-wall3-v1", "ast": {"label": "x", "const_id": 1, "stratum": "S1", "meta": {"ratio": 0.75}}}"#,
    );
    assert_eq!(err_code(&float).as_deref(), Some("E-CGG-SYNTAX"));
}

fn op12_checker(resp: &json::Value) -> (Option<bool>, Vec<String>) {
    let chk = resp.get("cgg_checker").expect("cgg_checker report");
    let codes = chk
        .get("error_codes")
        .and_then(|v| v.as_array())
        .unwrap()
        .iter()
        .map(|v| String::from(v.as_str().unwrap()))
        .collect();
    (chk.get("ok").and_then(|v| v.as_bool()), codes)
}

#[test]
fn op12_wire_unary_applications_pass_cgg_checker_and_kernel() {
    // `若开，则流`: IMPLIES(DO_INTERVENE `开` with no operand, CARRIER `流`). The unary
    // `K1.App` used to lower as `Unfold(order-0 leaf)` -> checker `E-CGG-ILL-TYPED`.
    let kai = op12_node("DO_INTERVENE", "开", 4, "S1", &[], &[], vec![], &[]);
    let ruo = op12_node("IMPLIES", "若", 4, "S1", &[], &[], vec![kai, op12_carrier("流", "S1", &[])], &[]);
    let r = op12(&op12_wire(ruo, &[]));
    assert_eq!(r.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{r:?}");
    assert_eq!(r.str("proved_type"), Some("∀ P : Prop, P → P"));
    assert_eq!(r.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(op12_checker(&r), (Some(true), Vec::new()), "{r:?}");

    // `外推则坠`-shaped: IMPLIES(VERB_ACTION `推` over one carrier, PRED `坠` with none)
    let tui = op12_node("VERB_ACTION", "推", 4, "S1", &[], &[], vec![op12_carrier("外", "S1", &[])], &[]);
    let zhui = op12_node("PRED", "坠", 4, "S1", &[], &[], vec![], &[]);
    let ze = op12_node("IMPLIES", "则", 4, "S1", &[], &[], vec![tui, zhui], &[]);
    let z = op12(&op12_wire(ze, &[]));
    assert_eq!(z.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{z:?}");
    assert_eq!(op12_checker(&z), (Some(true), Vec::new()), "{z:?}");
    let lowered: Vec<u64> = z
        .get("lowered_const_ids")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert!(lowered.contains(&4) && lowered.contains(&1), "{lowered:?}");

    // S2 window over a unary predicate, and a negated nullary predicate at S1
    let pred = op12_node("PRED", "稳", 4, "S1", &[], &[], vec![op12_carrier("桥", "S1", &[])], &[]);
    let fw1 = op12_node("FW1_WINDOW", "fw1", 21, "S2", &[], &[], vec![pred], &[("horizon", json::Value::number(4))]);
    let w = op12(&op12_wire(fw1, &[]));
    assert_eq!(w.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{w:?}");
    assert_eq!(w.str("kernel_stratum"), Some("S2"));
    assert_eq!(op12_checker(&w), (Some(true), Vec::new()), "{w:?}");
    let not = op12_node("NOT", "非", 4, "S1", &[], &[], vec![op12_node("PRED", "常", 4, "S1", &[], &[], vec![], &[])], &[]);
    let n = op12(&op12_wire(not, &[]));
    assert_eq!(n.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{n:?}");
    assert_eq!(op12_checker(&n), (Some(true), Vec::new()), "{n:?}");

    // An explicit UNFOLD of an order-0 carrier keeps the checker's order rule (a real
    // type error, not a wrapper mismatch); the kernel still checks the lowered term.
    let unfold = op12_node("UNFOLD", "可道", 4, "S1", &[], &[], vec![op12_carrier("道", "S1", &[])], &[]);
    let u = op12(&op12_wire(unfold, &[]));
    assert_eq!(u.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{u:?}");
    assert_eq!(op12_checker(&u), (Some(false), vec![String::from("E-CGG-ILL-TYPED")]), "{u:?}");
}

// ---------------------------------------------------------------------------
// Op 13: `VerbSchema` spec (`bridge_cgg.verb_schema_to_cgg_spec`) -> daoli-kernel
// ---------------------------------------------------------------------------

const ZHUA_EFFECTS: &str = r#"[{"op":"add_edge","rel":"held_by","src":"$target","dst":"$agent"},{"op":"restrict_transitions","entity":"$target","blocked_actions":["free_move"]}]"#;
const TUI_EFFECTS: &str = r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":0,"delta_role":"direction"},{"op":"add_edge","rel":"acted_on","src":"$agent","dst":"$target"}]"#;
const ZHI_EFFECTS: &str = r#"[{"op":"add_edge","rel":"observed_by","src":"$target","dst":"$agent"},{"op":"set_view","viewer":"$agent","target":"$target","key":"observed","value":true}]"#;

/// A spec shaped like `bridge_cgg.py::verb_schema_to_cgg_spec` output.
fn op13_spec(
    name: &str,
    stratum: &str,
    roles: &str,
    preconditions: &str,
    effects: &str,
    anchors: &str,
) -> json::Value {
    let raw = format!(
        r#"{{"schema_version":"cgg-wall3-v1","name":"{name}","source":"builtin","stratum":"{stratum}","roles":{roles},"preconditions":{preconditions},"effects":{effects},"summary_zh":"","lean_anchors":{anchors},"kernel_admissible":true}}"#
    );
    json::parse(&raw).unwrap()
}

fn op13(payload: &json::Value) -> json::Value {
    op13_raw(&json::stringify(payload))
}

fn op13_raw(payload: &str) -> json::Value {
    let out = execute_json_op(13, payload.as_bytes());
    json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
}

fn op13_err_code(resp: &json::Value) -> Option<String> {
    resp.get("error").and_then(|e| e.str("code")).map(String::from)
}

#[test]
fn op13_verb_schema_verifies_neutral_schemas_and_blocks_fw2() {
    // Neutral builtin `抓` (S1): verified, with the obligation/effect signature lowered
    let mut zhua = op13_spec("抓", "S1", r#"["agent","target"]"#, "[]", ZHUA_EFFECTS, "[]");
    zhua.insert("operator_kind", json::Value::from("VERB_ACTION"));
    zhua.insert("combinator_symbol", json::Value::from("K1.App"));
    zhua.insert("const_id", json::Value::number(4));
    let r = op13(&zhua);
    assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(true), "{r:?}");
    assert_eq!(r.str("status"), Some("SHAPE_AND_TAINT_CHECKED"));
    assert_eq!(r.str("proved_type"), Some("∀ P : Prop, P → P"));
    assert_eq!(r.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r.str("schema_version"), Some("cgg-wall3-v1"));
    assert_eq!(r.str("verb"), Some("抓"));
    assert_eq!(r.str("stratum"), Some("S1"));
    assert_eq!(r.str("kernel_stratum"), Some("S1"));
    assert_eq!(r.str("operator_kind"), Some("VERB_ACTION"));
    assert_eq!(r.get("effect_count").and_then(|v| v.as_u64()), Some(2));
    assert_eq!(r.get("precondition_count").and_then(|v| v.as_u64()), Some(0));
    assert_eq!(r.get("root_id").and_then(|v| v.as_u64()), Some(34));
    assert!(r.get("dcert_len").and_then(|v| v.as_u64()).unwrap() > 6);
    assert_eq!(r.str("sha256").map(|s| s.len()), Some(64));
    assert_eq!(r.str("overall_certification"), Some("NEVER_CERTIFIED_BY_FINITE_LOGS"));
    assert_eq!(op12_checker(&r), (Some(true), Vec::new()), "{r:?}");
    assert!(op12_codes(&r).is_empty());
    assert!(r.get("lean4").is_none(), "lean4 only on export_lean");

    // Neutral builtin `推` (integer DeltaAttr with a role-carried delta)
    let tui = op13(&op13_spec("推", "S1", r#"["agent","target","direction"]"#, "[]", TUI_EFFECTS, "[]"));
    assert_eq!(tui.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{tui:?}");
    assert_eq!(tui.get("effect_count").and_then(|v| v.as_u64()), Some(2));

    // Envelope `{"spec": ..., "export_lean": true}`
    let wrapped = json::Value::object(&[("spec", zhua.clone()), ("export_lean", json::Value::Bool(true))]);
    let w = op13(&wrapped);
    assert_eq!(w.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{w:?}");
    assert!(w.get("lean4").and_then(|v| v.as_str()).is_some() || w.get("lean4_error").is_some());
    assert_eq!(w.str("sha256"), r.str("sha256"), "the envelope does not change the certificate");

    // S2 (finite K6a window) and anchor-free S3 (the schema's own offer) both verify
    let s2 = op13(&op13_spec("抓", "S2", r#"["agent","target"]"#, "[]", ZHUA_EFFECTS, "[]"));
    assert_eq!(s2.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{s2:?}");
    assert_eq!(s2.str("kernel_stratum"), Some("S2"));
    let s3 = op13(&op13_spec("抓", "S3", r#"["agent","target"]"#, "[]", ZHUA_EFFECTS, "[]"));
    assert_eq!(s3.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{s3:?}");
    assert_eq!(s3.str("kernel_stratum"), Some("S3"));

    // Pure observation `指` (anchored at S1): OBSERVE -> K4.ContextEq (ConstId 13)
    let anchor = r#"["Becoming.Kernel.Modal.fiberDecode_exact_iff"]"#;
    let zhi = op13(&op13_spec("指", "S1", r#"["agent","target"]"#, "[]", ZHI_EFFECTS, anchor));
    assert_eq!(zhi.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{zhi:?}");
    assert_eq!(zhi.str("operator_kind"), Some("OBSERVE"));
    assert_eq!(zhi.get("const_id").and_then(|v| v.as_u64()), Some(13));

    // Firewall 2: the same anchors on S3 / U are smuggling
    for st in ["S3", "U"] {
        let bad = op13(&op13_spec("指", st, r#"["agent","target"]"#, "[]", ZHI_EFFECTS, anchor));
        assert_eq!(bad.get("ok").and_then(|v| v.as_bool()), Some(false), "{bad:?}");
        assert_eq!(bad.str("status"), Some("REJECTED_FW2"));
        assert_eq!(op12_codes(&bad), vec![String::from("E-CGG-FW2-TAINT")]);
        let first = &bad.get("errors").unwrap().as_array().unwrap()[0];
        assert_eq!(first.str("python_code"), Some("E-FW2-SMUGGLE"));
        assert_eq!(
            first.str("message").map(String::from),
            Some(format!("E-FW2-SMUGGLE: Stratum {st} VerbSchema '指' cannot declare lean_anchors"))
        );
        assert_eq!(bad.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
        assert!(bad.get("dcert_len").is_none());
    }

    // Isolated reading [U] without anchors: never enters the kernel
    let u = op13(&op13_spec("抓", "U", r#"["agent","target"]"#, "[]", ZHUA_EFFECTS, "[]"));
    assert_eq!(u.get("ok").and_then(|v| v.as_bool()), Some(false), "{u:?}");
    assert_eq!(u.str("status"), Some("REJECTED_READING_U"));
    assert_eq!(op12_codes(&u), vec![String::from("E-CGG-FW2-TAINT")]);
    assert!(u.get("dcert_len").is_none());
}

#[test]
fn op13_verb_schema_rule2_exact_rationals_and_syntax() {
    let roles = r#"["agent","target"]"#;

    // Exact rationals: `Fraction(1, 2)` -> "1/2" delta, "7/3" precondition datum
    let pre = r#"[{"kind":"attr","subject":"$target","key_or_rel":"pos","target_or_value":"7/3","negate":false}]"#;
    let half = r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":"1/2","delta_role":null},{"op":"add_edge","rel":"acted_on","src":"$agent","dst":"$target"}]"#;
    let r = op13(&op13_spec("挪", "S1", roles, pre, half, "[]"));
    assert_eq!(r.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{r:?}");
    assert_eq!(r.get("precondition_count").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(op12_checker(&r), (Some(true), Vec::new()), "{r:?}");
    // A negated precondition and a negative rational also verify
    let neg_pre = r#"[{"kind":"view","subject":"$recipient","key_or_rel":"open","target_or_value":true,"negate":true}]"#;
    let neg = r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":"-7/3"}]"#;
    let rn = op13(&op13_spec("退", "S1", roles, neg_pre, neg, "[]"));
    assert_eq!(rn.str("status"), Some("SHAPE_AND_TAINT_CHECKED"), "{rn:?}");

    // Rule 2: an unknown slot keeps the schema open (never certified, never erased)
    let unknown = r#"[{"op":"add_edge","rel":"held_by","src":"依然未知","dst":"$agent"}]"#;
    let open = op13(&op13_spec("攫", "S1", roles, "[]", unknown, "[]"));
    assert_eq!(open.get("ok").and_then(|v| v.as_bool()), Some(true), "{open:?}");
    assert_eq!(open.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(open.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert!(open.get("dcert_len").is_none());
    let slots: Vec<&str> = open
        .get("unmapped_slots")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(slots, vec!["effects[0].src"]);
    // ... and so does a schema whose definition mapped nothing yet, or an empty role
    let empty = op13(&op13_spec("空", "S1", "[]", "[]", "[]", "[]"));
    assert_eq!(empty.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{empty:?}");
    let empty_slots: Vec<&str> = empty
        .get("unmapped_slots")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(empty_slots, vec!["roles", "effects"]);
    let blank = op13(&op13_spec("抓", "S1", r#"["agent",""]"#, "[]", ZHUA_EFFECTS, "[]"));
    assert_eq!(blank.str("status"), Some("UNDECIDED_UNMAPPED_YET"), "{blank:?}");
    // FW2 is checked before Rule 2 (as in Op 12)
    let fw2_first = op13(&op13_spec("攫", "S3", roles, "[]", unknown, r#"["Becoming.X"]"#));
    assert_eq!(fw2_first.str("status"), Some("REJECTED_FW2"), "{fw2_first:?}");

    // Syntax: invalid rationals, floats, unknown GraphOps, bad headers
    let syntax_cases = [
        r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":"1/0"}]"#,
        r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":"0.5"}]"#,
        r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":true}]"#,
        r#"[{"op":"delta_attr","entity":"$target","key":"pos","delta":"1/2/3"}]"#,
        r#"[{"op":"teleport","entity":"$target"}]"#,
        r#"[{"op":"add_edge","rel":"held_by","src":"$target"}]"#,
        r#"[{"op":"set_attr","entity":"$target","key":"k","value":"3/0"}]"#,
    ];
    for effects in syntax_cases {
        let bad = op13(&op13_spec("坏", "S1", roles, "[]", effects, "[]"));
        assert_eq!(bad.get("ok").and_then(|v| v.as_bool()), Some(false), "{effects}: {bad:?}");
        assert_eq!(op13_err_code(&bad).as_deref(), Some("E-CGG-SYNTAX"), "{effects}: {bad:?}");
    }
    let float = op13_raw(
        r#"{"schema_version":"cgg-wall3-v1","name":"浮","stratum":"S1","roles":["agent"],"effects":[{"op":"delta_attr","entity":"$agent","key":"pos","delta":0.5}]}"#,
    );
    assert_eq!(op13_err_code(&float).as_deref(), Some("E-CGG-SYNTAX"), "{float:?}");
    let bad_pre = op13(&op13_spec("坏", "S1", roles, r#"[{"kind":"mood","subject":"$agent","key_or_rel":"k","target_or_value":true}]"#, ZHUA_EFFECTS, "[]"));
    assert_eq!(op13_err_code(&bad_pre).as_deref(), Some("E-CGG-SYNTAX"), "{bad_pre:?}");

    let mut wrong_version = op13_spec("抓", "S1", roles, "[]", ZHUA_EFFECTS, "[]");
    wrong_version.insert("schema_version", json::Value::from("cgg-v3.1"));
    assert_eq!(op13_err_code(&op13(&wrong_version)).as_deref(), Some("E-CGG-SYNTAX"));
    let mut bad_stratum = op13_spec("抓", "S1", roles, "[]", ZHUA_EFFECTS, "[]");
    bad_stratum.insert("stratum", json::Value::from("S9"));
    assert_eq!(op13_err_code(&op13(&bad_stratum)).as_deref(), Some("E-CGG-SYNTAX"));
    let mut no_verb = op13_spec("抓", "S1", roles, "[]", ZHUA_EFFECTS, "[]");
    no_verb.insert("name", json::Value::from(""));
    assert_eq!(op13_err_code(&op13(&no_verb)).as_deref(), Some("E-CGG-SYNTAX"));
    let mut wrong_kind = op13_spec("抓", "S1", roles, "[]", ZHUA_EFFECTS, "[]");
    wrong_kind.insert("operator_kind", json::Value::from("OBSERVE"));
    assert_eq!(op13_err_code(&op13(&wrong_kind)).as_deref(), Some("E-CGG-SYNTAX"));
}
