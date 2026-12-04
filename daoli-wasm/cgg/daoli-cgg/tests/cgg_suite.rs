use daoli_cgg::{
    checker, execute_json_op,
    ir::{CGGExpr, Family, LossTag, Stratum, SurfaceLang, Taint},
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
