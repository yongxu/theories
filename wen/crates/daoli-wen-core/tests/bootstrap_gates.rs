#![forbid(unsafe_code)]

use daoli_kernel_v2::{
    encode_dcert_v2, encode_goal_v2, export_v2_to_lean4, verify_dcert_v2_against_goal,
    KernelBudget, KernelErrorV2, Sha256, WallTaint,
};
use daoli_wen_core::{
    export_workspace_pure_s1_with_report, format_ratio_x100, parse_module,
    parse_module_with_skin_map, project_module, project_module_pure, verify_coalescence,
    verify_coalescence_strict, verify_keyword_bijection, ElaboratedWorkspace, Elaborator,
    ExclusionReason, Module, Skin, SkinMap, SkinRegistry, VerifiedCoalesceNode, WenCoreError,
};

/// Canonical contract IDs, in elaboration order; each must match one node `id` in
/// `wen/spec/compression_tree_v1.json` (cross-checked by `wen/spec/verify_compression_tree.py`).
const CONTRACT_IDS: [&str; 17] = [
    "C1-LOGIC",
    "C1-NAT",
    "C1-SCALE",
    "C2-HORIZON",
    "C2-PERSIST",
    "C2-COVER",
    "C2-OPEN",
    "C2-FIREWALL",
    "C3-ZI",
    "C4-HE",
    "C5-ORGANS",
    "C1-INT-RAT",
    "C2-ISO",
    "C3-LIN",
    "C3-TUI",
    "C5-COALIGN",
    "C5-ATTN-COMP",
];

/// The key pure-`S1` theorems of `03_c3_compression_and_iso.wenc` (plus `not_succ_le_self`,
/// moved into `C1-NAT` so that `zero_leverage_alias_never_earns` can cite it), the
/// `C1-INT-RAT` Int/Rat/Interval laws and their `立封` interface laws, and the Wave-1 pillars
/// proved in `01` (`C2-COVER`) and `02` (`C3-ZI`) that the Tier-6 spine master cites.
const C3_KEY_THEOREMS: [&str; 37] = [
    "int_add_neg_equiv_zero",
    "int_eq_trans",
    "rat_le_refl",
    "rat_le_of_eq",
    "rat_add_le_add",
    "interval_wf",
    "interval_add_sound",
    "sealed_scale_cancel",
    "sealed_scale_unit",
    "dual_mul_leibniz",
    "dual_const_mul_der",
    "dual_var_mul_const_der",
    "zeno_dyadic_never_zero",
    "quot_universal_factor",
    "write_isolated_shu_transfers_closed",
    "lin_rollback_restores_snapshot",
    "nested_sandbox_preserves_stack",
    "retire_no_false_contradiction",
    "open_locus_no_silent_upgrade",
    "open_locus_upgrade_needs_new_focus",
    "causal_quotient_refines_equiv",
    "causal_equiv_step",
    "minimal_causal_quotient_universal",
    "alpha_bijection_invariance",
    "coalescence_leverage_gain_iff",
    "zero_leverage_alias_never_earns",
    "dual_marginal_use_cost",
    "not_succ_le_self",
    "cover_glued_global_section",
    "cover_section_fixes_holonomy",
    "cover_mobius_holonomy_refutes_global",
    "dynamic_shield_absorbs_fast_oscillation",
    "micro_zi_composes_to_macro_zi",
    "lin_rollback_preserves_reserve_and_wall",
    "sealed_unit_ne_zero",
    "sealed_cancel_unit",
    "tier6_full_spine_master",
];

const C0_SRC: &str = include_str!("../../../wen-core/00_c0_bootstrap.wenc");
const C1_SRC: &str = include_str!("../../../wen-core/01_c1_four_laws.wenc");
const C2_SRC: &str = include_str!("../../../wen-core/02_c2_emergence_and_genesis.wenc");
const C3_SRC: &str = include_str!("../../../wen-core/03_c3_compression_and_iso.wenc");
const SPEC_JSON: &str = include_str!("../../../spec/compression_tree_v1.json");
const SKIN_MAP_JSON: &str = include_str!("../../../wen-core/skin_map.json");

fn parse_zh_modules() -> [Module; 4] {
    [
        parse_module(C0_SRC, Skin::Zh).expect("parse 00_c0_bootstrap.wenc"),
        parse_module(C1_SRC, Skin::Zh).expect("parse 01_c1_four_laws.wenc"),
        parse_module(C2_SRC, Skin::Zh).expect("parse 02_c2_emergence_and_genesis.wenc"),
        parse_module(C3_SRC, Skin::Zh).expect("parse 03_c3_compression_and_iso.wenc"),
    ]
}

fn elaborate(modules: &[Module; 4], what: &str) -> (ElaboratedWorkspace, KernelBudget) {
    let mut budget = KernelBudget::default();
    let refs: Vec<&Module> = modules.iter().collect();
    let ws = Elaborator::elaborate_modules(&refs, &mut budget)
        .unwrap_or_else(|e| panic!("elaborate {} C0..C3 from empty Env::new(): {}", what, e));
    (ws, budget)
}

fn elaborate_zh() -> (ElaboratedWorkspace, KernelBudget) {
    elaborate(&parse_zh_modules(), "zh")
}

fn verify_theorem(ws: &ElaboratedWorkspace, name: &str, expected_taint: WallTaint) -> Vec<u8> {
    let mut budget = KernelBudget::default();
    let id = ws
        .resolve_id(name)
        .unwrap_or_else(|| panic!("missing theorem `{}`", name));
    let (bundle, goal) = ws
        .bundle_and_goal_for(id)
        .unwrap_or_else(|e| panic!("bundle_and_goal_for `{}` failed: {}", name, e));
    let cert_bytes = encode_dcert_v2(&bundle, &mut budget)
        .unwrap_or_else(|e| panic!("encode_dcert_v2 `{}` failed: {}", name, e));
    let verified = verify_dcert_v2_against_goal(&cert_bytes, &goal, &mut budget)
        .unwrap_or_else(|e| panic!("verify_dcert_v2_against_goal `{}` failed: {}", name, e));
    assert_eq!(
        verified.root_taint, expected_taint,
        "unexpected WallTaint for `{}`",
        name
    );
    cert_bytes
}

#[test]
fn gate1_empty_env_bootstrap_and_all_tiers_verified() {
    let (ws, _elab_budget) = elaborate_zh();
    let report = verify_coalescence_strict(&ws).expect("strict coalescence C0..C3");
    let ids: Vec<&str> = report.nodes.iter().map(|n| n.node_id.as_str()).collect();
    assert_eq!(ids, CONTRACT_IDS);

    let s1 = WallTaint::pure_s1();
    let s2 = WallTaint::s2();
    let s3 = WallTaint::s3();

    // C0 (Tier 1)
    for name in [
        "false_elim_prop",
        "eq_symm",
        "eq_trans",
        "eq_congr_arg",
        "true_ne_false",
        "succ_ne_zero",
        "add_zero_right",
        "add_succ_right",
        "add_comm",
        "le_refl",
        "le_trans",
        "le_add_right",
        "add_le_add",
        "nat_scale_satisfies_laws",
        "gfp_coind",
        "gfp_unfold",
        "gfp_fold",
    ] {
        verify_theorem(&ws, name, s1);
    }

    // C1 (Tier 2: Four Laws + Independence + Firewalls)
    for name in [
        "agree_refutes_closed_cert",
        "widening_refines_separates",
        "h5_sub_closed_meet",
        "h5_sub_closed_neg",
        "h5_join_escapes",
        "closed_implies_gfp",
        "neutral_pair_gfp_viability",
        "scale_add_not_determined_by_order",
        "passive_closed_not_entails_surgical",
        "total_refutes_crossed_relations",
        "ambient_sidechannel_tear",
        "lawvere_gap_unsaid",
        "wall4_stratified_quote_witness",
    ] {
        verify_theorem(&ws, name, s1);
    }
    verify_theorem(&ws, "finite_prefix_not_entails", s2);
    verify_theorem(&ws, "param_indep_not_entails", s3);

    // C2 (Tier 3-5)
    for name in [
        "zi_coherence_iff_yun_no_split",
        "inner_split_penetrates_macro",
        "coercive_uniformity_blinds",
        "focus_emerges_at_intersection",
        "pure_chain_drains_vs_residual_preserves",
        "tier5_emergence_master",
    ] {
        verify_theorem(&ws, name, s1);
    }

    // C3 (Tier 1-6: compression, isomorphism, sandbox, retirement, co-alignment, spine master)
    for name in C3_KEY_THEOREMS {
        verify_theorem(&ws, name, s1);
    }
}

#[test]
fn gate2_negative_fail_closed() {
    // (a) Bad proof term rejected by kernel typechecker.
    let bad_proof_src = r#"
        (立型 空|False 空归|False.rec (理) () : 理境)
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立律 伪证|bad_thm (理) () : 空 := 真立)
    "#;
    let m_bad = parse_module(bad_proof_src, Skin::Zh).expect("parse bad_proof_src");
    let mut budget = KernelBudget::default();
    let err = Elaborator::elaborate_modules(&[&m_bad], &mut budget)
        .err()
        .expect("bad proof term must fail");
    assert!(
        matches!(
            err,
            WenCoreError::KernelInDecl {
                err: KernelErrorV2::TypeMismatch { .. },
                ..
            }
        ),
        "expected TypeMismatch, got: {:?}",
        err
    );

    // (b1) Unproved coalescence: missing required law theorem.
    let missing_law_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (凝 [C-MISS : "缺契" | "C-MISS"] (辖 真) (律 不存在之律))
    "#;
    let m_miss = parse_module(missing_law_src, Skin::Zh).expect("parse missing_law_src");
    let ws_miss = Elaborator::elaborate_modules(&[&m_miss], &mut budget).expect("elab missing_law");
    let err_miss = verify_coalescence(&ws_miss).expect_err("missing law must fail coalescence");
    assert!(
        matches!(err_miss, WenCoreError::Coalesce { .. }),
        "expected Coalesce error, got: {:?}",
        err_miss
    );

    // (b2) Unproved coalescence: Def posing as required interface theorem.
    let def_as_law_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立定 伪律|fake_law (理) () : 真 := 真立)
        (凝 [C-DEF : "定契" | "C-DEF"] (辖 真) (律 伪律))
    "#;
    let m_def_law = parse_module(def_as_law_src, Skin::Zh).expect("parse def_as_law_src");
    let ws_def_law =
        Elaborator::elaborate_modules(&[&m_def_law], &mut budget).expect("elab def_as_law");
    let err_def_law = verify_coalescence(&ws_def_law).expect_err("Def as law must fail");
    assert!(
        matches!(err_def_law, WenCoreError::Coalesce { .. }),
        "expected Coalesce error for Def law, got: {:?}",
        err_def_law
    );

    // (c) Non-pure-S1 theorems rejected by export_v2_to_lean4.
    let (ws, mut budget) = elaborate_zh();
    for tainted_name in ["finite_prefix_not_entails", "param_indep_not_entails"] {
        let id = ws.resolve_id(tainted_name).expect("tainted theorem id");
        let (bundle, goal) = ws.bundle_and_goal_for(id).expect("tainted bundle");
        let bytes = encode_dcert_v2(&bundle, &mut budget).expect("encode tainted");
        let verified = verify_dcert_v2_against_goal(&bytes, &goal, &mut budget)
            .expect("verify tainted dcert");
        let export_err = export_v2_to_lean4(&verified.env, id, &mut budget)
            .expect_err("tainted theorem must fail Lean 4 export");
        assert_eq!(export_err.code(), "E-EXPORT-TAINTED");
    }

    // (d) Skin bijection collision rejected.
    verify_keyword_bijection().expect("keyword table must be bijective");
    let collision_src = r#"
        (立型 甲|dup_handle 甲归|dup.rec (理) () : (界 0))
        (立型 乙|dup_handle 乙归|other.rec (理) () : (界 0))
    "#;
    let m_col = parse_module(collision_src, Skin::Zh).expect("parse collision_src");
    let err_col = Elaborator::elaborate_modules(&[&m_col], &mut budget)
        .err()
        .expect("duplicate en handle must collide");
    assert!(
        matches!(err_col, WenCoreError::SkinCollision { .. }),
        "expected SkinCollision, got: {:?}",
        err_col
    );

    // (e) Wall-4 same/reverse-stratum Quote rejected with E-WALL4-STRATA.
    let bad_wall4_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立律 客|obj (理) (格 2) () : 真 := 真立)
        (立律 同层述|same_stratum (理) (格 2) () : 真 := (述 2 2 客))
    "#;
    let m_w4 = parse_module(bad_wall4_src, Skin::Zh).expect("parse bad_wall4_src");
    let err_w4 = Elaborator::elaborate_modules(&[&m_w4], &mut budget)
        .err()
        .expect("same-stratum quote must fail");
    match err_w4 {
        WenCoreError::KernelInDecl { err, .. } => {
            assert_eq!(err.code(), "E-WALL4-STRATA");
        }
        other => panic!("expected E-WALL4-STRATA, got: {:?}", other),
    }

    // (f) Razor 3 (`zeroLeverageAliasNotOptimal`): a 1-node `Const` alias whose law is a 1-node
    // proof, cited downstream, inlines to `c_inline = 1 <= c_ref` at every site. It is rejected
    // fail-closed by the plain gate, not merely reported as non-earning.
    let alias_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立定 别名|alias (理) () : 理境 := 真)
        (立律 别名立|alias_intro (理) () : 别名 := 真立)
        (凝 [C-ALIAS : "别" | "C-ALIAS"] (辖 别名) (律 别名立))
        (立律 用甲|use_a (理) () : 别名 := 别名立)
        (立律 用乙|use_b (理) () : 别名 := 别名立)
        (立律 用丙|use_c (理) () : 别名 := 别名立)
    "#;
    let m_alias = parse_module(alias_src, Skin::Zh).expect("parse alias_src");
    let ws_alias = Elaborator::elaborate_modules(&[&m_alias], &mut budget).expect("elab alias");
    for err_alias in [
        verify_coalescence(&ws_alias).expect_err("zero-leverage alias must be rejected"),
        verify_coalescence_strict(&ws_alias).expect_err("zero-leverage alias must be rejected"),
    ] {
        match &err_alias {
            WenCoreError::Coalesce { node_id, msg } => {
                assert_eq!(node_id, "C-ALIAS");
                assert!(msg.contains("zero-leverage alias"), "unexpected message: {}", msg);
            }
            other => panic!("expected zero-leverage alias Coalesce error, got: {:?}", other),
        }
    }

    // (h) `立封` (`opaque`, `transparent: false`) is an abstraction barrier: proving a
    // definitional equality by unfolding it via `Eq.refl` is rejected by daoli-kernel-v2, while the
    // same proof against the transparent `立定` twin is accepted.
    const SEAL_BASE: &str = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立型 同|Eq 同归|Eq.rec [u] (理) ([A : (界 u)] [a : A]) : (箭 A 理境)
          (构 同反|Eq.refl () : ((@ 同 u) A a a)))
        (立型 然否|Bool 然归|Bool.rec (理) () : (型 零)
          (构 真然|Bool.true () : 然否)
          (构 假然|Bool.false () : 然否))
    "#;
    let seal_src = format!(
        "{}\n(立封 封真|sealed_true (理) () : 然否 := 真然)\n\
         (立律 拆封|unseal_by_refl (理) () : ((@ 同 1) 然否 封真 真然) := ((@ 同反 1) 然否 真然))",
        SEAL_BASE
    );
    let m_seal = parse_module(&seal_src, Skin::Zh).expect("parse seal_src");
    match Elaborator::elaborate_modules(&[&m_seal], &mut budget) {
        Err(WenCoreError::KernelInDecl {
            decl,
            err: KernelErrorV2::TypeMismatch { .. },
        }) => assert_eq!(decl, "unseal_by_refl"),
        other => panic!("unfolding an opaque must fail with TypeMismatch, got: {:?}", other),
    }
    let open_src = format!(
        "{}\n(立定 开真|open_true (理) () : 然否 := 真然)\n\
         (立律 开证|open_by_refl (理) () : ((@ 同 1) 然否 开真 真然) := ((@ 同反 1) 然否 真然))",
        SEAL_BASE
    );
    let m_open = parse_module(&open_src, Skin::Zh).expect("parse open_src");
    Elaborator::elaborate_modules(&[&m_open], &mut budget)
        .expect("the transparent twin unfolds by delta and is accepted");

    // (g) Strict `EarnsCoalescence`: a contract that is no alias (its sites inline to 3 nodes)
    // but is cited too thinly to pay for its definition passes the plain gate as a measured
    // non-earner and is rejected by the strict gate.
    let thin_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立定 薄|thin (理) () : 理境 := (箭 真 真))
        (立律 薄立|thin_intro (理) () : 薄 := (函 ([a : 真]) a))
        (凝 [C-THIN : "薄契" | "C-THIN"] (辖 薄) (律 薄立))
        (立律 用薄|use_thin (理) () : 薄 := 薄立)
    "#;
    let m_thin = parse_module(thin_src, Skin::Zh).expect("parse thin_src");
    let ws_thin = Elaborator::elaborate_modules(&[&m_thin], &mut budget).expect("elab thin");
    let thin = verify_coalescence(&ws_thin).expect("thin contract is measured").nodes[0].clone();
    assert_leverage_identities(&thin);
    assert!(!thin.is_terminal && !thin.earns_leverage, "{:?}", thin);
    assert!(thin.downstream_inline_cost > thin.downstream_uses, "{:?}", thin);
    match verify_coalescence_strict(&ws_thin).expect_err("thin contract must fail strict") {
        WenCoreError::Coalesce { node_id, msg } => {
            assert_eq!(node_id, "C-THIN");
            assert!(msg.contains("does not earn leverage"), "unexpected message: {}", msg);
        }
        other => panic!("expected strict Coalesce error, got: {:?}", other),
    }
}

#[test]
fn gate3_dual_skin_bijective_dcert_sha256_identity() {
    verify_keyword_bijection().expect("keyword bijection");

    let zh = parse_zh_modules();
    let (ws_zh, mut budget_zh) = elaborate(&zh, "zh");

    // Project zh -> en, then en -> zh, re-parsing and re-elaborating each skin from empty Env.
    let en: [Module; 4] = core::array::from_fn(|i| {
        let src = project_module(&zh[i], &ws_zh.skin_registry, Skin::En);
        parse_module(&src, Skin::En).unwrap_or_else(|e| panic!("parse projected en{}: {}", i, e))
    });
    let (ws_en, mut budget_en) = elaborate(&en, "en");

    let rt: [Module; 4] = core::array::from_fn(|i| {
        let src = project_module(&en[i], &ws_en.skin_registry, Skin::Zh);
        parse_module(&src, Skin::Zh).unwrap_or_else(|e| panic!("parse roundtrip zh{}: {}", i, e))
    });
    let (ws_rt, mut budget_rt) = elaborate(&rt, "roundtrip zh");

    let roots = [
        "nat_scale_satisfies_laws",
        "neutral_pair_gfp_viability",
        "finite_prefix_not_entails",
        "param_indep_not_entails",
        "zi_coherence_iff_yun_no_split",
        "tier5_emergence_master",
    ]
    .into_iter()
    .chain(C3_KEY_THEOREMS);
    for root in roots {
        let id_zh = ws_zh.resolve_id(root).expect("zh id");
        let id_en = ws_en.resolve_id(root).expect("en id");
        let id_rt = ws_rt.resolve_id(root).expect("rt id");
        assert_eq!(id_zh, id_en);
        assert_eq!(id_zh, id_rt);

        let (b_zh, g_zh) = ws_zh.bundle_and_goal_for(id_zh).expect("zh bundle");
        let (b_en, g_en) = ws_en.bundle_and_goal_for(id_en).expect("en bundle");
        let (b_rt, g_rt) = ws_rt.bundle_and_goal_for(id_rt).expect("rt bundle");

        let cert_zh = encode_dcert_v2(&b_zh, &mut budget_zh).expect("encode zh cert");
        let cert_en = encode_dcert_v2(&b_en, &mut budget_en).expect("encode en cert");
        let cert_rt = encode_dcert_v2(&b_rt, &mut budget_rt).expect("encode rt cert");

        assert_eq!(cert_zh, cert_en, "DCERT bytes differ for `{}` (zh vs en)", root);
        assert_eq!(cert_zh, cert_rt, "DCERT bytes differ for `{}` (zh vs rt)", root);

        let sha_zh = Sha256::digest(&cert_zh);
        let sha_en = Sha256::digest(&cert_en);
        let sha_rt = Sha256::digest(&cert_rt);
        assert_eq!(sha_zh, sha_en, "SHA-256 differs for `{}` (zh vs en)", root);
        assert_eq!(sha_zh, sha_rt, "SHA-256 differs for `{}` (zh vs rt)", root);

        let goal_zh = encode_goal_v2(&g_zh, &mut budget_zh).expect("encode zh goal");
        let goal_en = encode_goal_v2(&g_en, &mut budget_en).expect("encode en goal");
        let goal_rt = encode_goal_v2(&g_rt, &mut budget_rt).expect("encode rt goal");
        assert_eq!(goal_zh, goal_en);
        assert_eq!(goal_zh, goal_rt);
    }

    // --- Pure single-skin projection through the external SkinMap (zero cross-language leak) ---
    let regenerated = SkinMap::from_registry(&ws_zh.skin_registry).expect("registry is bijective");
    if let Some(path) = std::env::var_os("WEN_CORE_WRITE_SKIN_MAP") {
        std::fs::write(&path, regenerated.to_json()).expect("write WEN_CORE_WRITE_SKIN_MAP");
        println!("SKIN_MAP_WRITTEN={}", regenerated.to_json().len());
        return;
    }
    let skin_map = SkinMap::from_json(SKIN_MAP_JSON).expect("wen/wen-core/skin_map.json parses");
    skin_map
        .verify_registry(&ws_zh.skin_registry)
        .expect("skin_map.json agrees with the elaborated registry");
    assert_eq!(
        regenerated.to_json(),
        SKIN_MAP_JSON,
        "wen/wen-core/skin_map.json is stale; regenerate it from SkinMap::from_registry(..).to_json()"
    );
    assert_eq!(skin_map, regenerated);
    let en_globals: Vec<&str> = skin_map
        .symbols()
        .filter(|(zh, en)| zh != en)
        .map(|(_, en)| en)
        .chain(skin_map.coalesces().map(|h| h.en.as_str()))
        .collect();
    let zh_globals: Vec<&str> = skin_map
        .symbols()
        .filter(|(zh, en)| zh != en)
        .map(|(zh, _)| zh)
        .collect();
    let mut binder_registry = SkinRegistry::new();
    let zh_refs: Vec<&Module> = zh.iter().collect();
    binder_registry.register_modules(&zh_refs).expect("registry over zh modules");

    let pure_zh_src: Vec<String> =
        zh.iter().map(|m| project_module_pure(m, &ws_zh.skin_registry, Skin::Zh)).collect();
    let pure_en_src: Vec<String> =
        zh.iter().map(|m| project_module_pure(m, &ws_zh.skin_registry, Skin::En)).collect();
    for (i, (src_zh, src_en)) in pure_zh_src.iter().zip(&pure_en_src).enumerate() {
        let cjk = src_en.chars().filter(|c| ('\u{4E00}'..='\u{9FFF}').contains(c)).count();
        assert_eq!(cjk, 0, "pure En module {} carries {} CJK character(s)", i, cjk);
        assert_eq!(src_zh.matches('|').count(), 0, "pure Zh module {} carries `|`", i);
        let zh_atoms = atoms(src_zh);
        for g in &en_globals {
            assert!(!zh_atoms.contains(g), "pure Zh module {} names English global `{}`", i, g);
        }
        let en_atoms = atoms(src_en);
        for g in &zh_globals {
            assert!(!en_atoms.contains(g), "pure En module {} names Chinese global `{}`", i, g);
        }
    }
    let parse_pure = |srcs: &[String], skin: Skin, what: &str| -> [Module; 4] {
        core::array::from_fn(|i| {
            parse_module_with_skin_map(&srcs[i], skin, &skin_map)
                .unwrap_or_else(|e| panic!("parse {} module {}: {}", what, i, e))
        })
    };
    let elab_pure = |mods: &[Module; 4], what: &str| -> (ElaboratedWorkspace, KernelBudget) {
        let mut budget = KernelBudget::default();
        let refs: Vec<&Module> = mods.iter().collect();
        let ws = Elaborator::elaborate_modules_with_skin_map(&refs, &skin_map, &mut budget)
            .unwrap_or_else(|e| panic!("elaborate {} with SkinMap: {}", what, e));
        (ws, budget)
    };
    let pzh = parse_pure(&pure_zh_src, Skin::Zh, "pure zh");
    let pen = parse_pure(&pure_en_src, Skin::En, "pure en");
    let (ws_pzh, mut budget_pzh) = elab_pure(&pzh, "pure zh");
    let (ws_pen, mut budget_pen) = elab_pure(&pen, "pure en");
    let prt_src: Vec<String> =
        pen.iter().map(|m| project_module_pure(m, &ws_pen.skin_registry, Skin::Zh)).collect();
    assert_eq!(prt_src, pure_zh_src, "pure zh -> pure en -> pure zh is not the identity on text");
    let prt = parse_pure(&prt_src, Skin::Zh, "pure rt zh");
    let (ws_prt, mut budget_prt) = elab_pure(&prt, "pure rt zh");
    // Contracts agree up to skin: same node IDs and handles, same owned/law ConstIds.
    let contracts = |ws: &ElaboratedWorkspace| -> Vec<(String, String, String, Vec<u32>)> {
        ws.coalesces
            .iter()
            .map(|c| {
                let ids = c
                    .owns
                    .iter()
                    .chain(&c.laws)
                    .map(|n| ws.resolve_id(n).expect("contract member id"))
                    .collect();
                (c.node_id.clone(), c.zh_handle.clone(), c.en_handle.clone(), ids)
            })
            .collect()
    };
    let c_ref = contracts(&ws_zh);
    for (what, ws) in [("pure zh", &ws_pzh), ("pure en", &ws_pen), ("pure rt zh", &ws_prt)] {
        assert_eq!(contracts(ws), c_ref, "coalescence contracts differ in {}", what);
    }
    let mut pure_roots = 0usize;
    let pure_root_names = [
        "nat_scale_satisfies_laws",
        "neutral_pair_gfp_viability",
        "finite_prefix_not_entails",
        "param_indep_not_entails",
        "zi_coherence_iff_yun_no_split",
        "tier5_emergence_master",
    ]
    .into_iter()
    .chain(C3_KEY_THEOREMS);
    for root in pure_root_names {
        let id = ws_zh.resolve_id(root).expect("root id");
        let d = ws_zh.env.get(id).expect("decl");
        for ws in [&ws_pzh, &ws_pen, &ws_prt] {
            assert_eq!(ws.resolve_id(root), Some(id), "`{}` has another ConstId", root);
        }
        let (b0, g0) = ws_zh.bundle_and_goal_for(id).expect("inline zh bundle");
        let (b1, g1) = ws_pzh.bundle_and_goal_for(id).expect("pure zh bundle");
        let (b2, g2) = ws_pen.bundle_and_goal_for(id).expect("pure en bundle");
        let (b3, g3) = ws_prt.bundle_and_goal_for(id).expect("pure rt bundle");
        let c0 = encode_dcert_v2(&b0, &mut budget_zh).expect("encode inline zh");
        let c1 = encode_dcert_v2(&b1, &mut budget_pzh).expect("encode pure zh");
        let c2 = encode_dcert_v2(&b2, &mut budget_pen).expect("encode pure en");
        let c3 = encode_dcert_v2(&b3, &mut budget_prt).expect("encode pure rt");
        assert!(c1.starts_with(b"DCERT\x02"), "{}: not a DCERT\\x02 certificate", d.name);
        assert_eq!(c1, c2, "DCERT differs for `{}` (pure zh vs pure en)", d.name);
        assert_eq!(c1, c3, "DCERT differs for `{}` (pure zh vs pure rt zh)", d.name);
        assert_eq!(c0, c1, "DCERT differs for `{}` (inline vs pure)", d.name);
        assert_eq!(Sha256::digest(&c1), Sha256::digest(&c2));
        assert_eq!(Sha256::digest(&c1), Sha256::digest(&c3));
        let e0 = encode_goal_v2(&g0, &mut budget_zh).expect("goal inline zh");
        let e1 = encode_goal_v2(&g1, &mut budget_pzh).expect("goal pure zh");
        let e2 = encode_goal_v2(&g2, &mut budget_pen).expect("goal pure en");
        let e3 = encode_goal_v2(&g3, &mut budget_prt).expect("goal pure rt");
        assert!(e1.starts_with(b"DGOAL\x02"), "{}: not a DGOAL\\x02 goal", d.name);
        assert_eq!(e1, e2, "DGOAL differs for `{}` (pure zh vs pure en)", d.name);
        assert_eq!(e1, e3, "DGOAL differs for `{}` (pure zh vs pure rt zh)", d.name);
        assert_eq!(e0, e1, "DGOAL differs for `{}` (inline vs pure)", d.name);
        pure_roots += 1;
    }
    println!(
        "PURE_SKIN_ROUNDTRIP theorems={} symbols={} coalesce_handles={} en_bytes={} zh_bytes={}",
        pure_roots,
        skin_map.symbol_count(),
        skin_map.coalesce_count(),
        pure_en_src.iter().map(String::len).sum::<usize>(),
        pure_zh_src.iter().map(String::len).sum::<usize>()
    );

    // The spine master's certificate fingerprint, identical in both skins.
    let id = ws_zh.resolve_id("tier6_full_spine_master").expect("master id");
    let (b, _) = ws_zh.bundle_and_goal_for(id).expect("master bundle");
    let cert = encode_dcert_v2(&b, &mut budget_zh).expect("encode master cert");
    let hex: String = Sha256::digest(&cert).iter().map(|b| format!("{:02x}", b)).collect();
    println!("TIER6_MASTER_DCERT_BYTES={} SHA256={}", cert.len(), hex);
}

/// Atom tokens of a projected source: maximal runs between whitespace and `()[]:|"`; string
/// literals (coalescence handles) are kept whole, so a handle is one atom.
fn atoms(src: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = src;
    while let Some(start) = rest.find(|c: char| !(c.is_whitespace() || "()[]:|".contains(c))) {
        rest = &rest[start..];
        let end = if let Some(stripped) = rest.strip_prefix('"') {
            stripped.find('"').map(|e| e + 2).unwrap_or(rest.len())
        } else {
            rest.find(|c: char| c.is_whitespace() || "()[]:|\"".contains(c))
                .unwrap_or(rest.len())
        };
        out.push(rest[..end].trim_matches('"'));
        rest = &rest[end..];
    }
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Check the leverage identities of every contract (mirrors `EarnsCoalescence` with
/// `c_ref = 1`, `c_drift = 0`).
fn assert_leverage_identities(n: &VerifiedCoalesceNode) {
    assert_eq!(n.def_cost, n.raw_kernel_nodes, "{}: def_cost", n.node_id);
    assert_eq!(
        n.downstream_coalesced_cost,
        n.def_cost + n.downstream_uses,
        "{}: coalesced",
        n.node_id
    );
    assert_eq!(
        n.earns_leverage,
        n.downstream_coalesced_cost < n.downstream_inline_cost,
        "{}: earns_leverage",
        n.node_id
    );
    assert_eq!(n.is_terminal, n.downstream_uses == 0, "{}: is_terminal", n.node_id);
    assert_eq!(
        n.net_savings,
        n.downstream_inline_cost
            .saturating_sub(n.downstream_coalesced_cost),
        "{}: net_savings",
        n.node_id
    );
    assert_eq!(n.earns_leverage, n.net_savings > 0, "{}: savings sign", n.node_id);
    assert_eq!(
        n.coalesced_nodes,
        1 + n.owned_ids.len() as u64 + n.law_ids.len() as u64,
        "{}: coalesced_nodes",
        n.node_id
    );
    if n.downstream_coalesced_cost > 0 {
        assert_eq!(
            n.leverage_ratio_x100,
            n.downstream_inline_cost * 100 / n.downstream_coalesced_cost,
            "{}: ratio",
            n.node_id
        );
    }
    if n.is_terminal {
        assert!(!n.earns_leverage, "{}: a terminal contract cannot earn", n.node_id);
        assert_eq!(n.downstream_inline_cost, 0, "{}: terminal inline cost", n.node_id);
    } else {
        // Razor 3 admitted only contracts with some site inlining to more than `c_ref = 1`.
        assert!(
            n.downstream_inline_cost > n.downstream_uses,
            "{}: zero-leverage alias slipped through",
            n.node_id
        );
    }
}

#[test]
fn gate4_lean4_export_and_mdl_json_report() {
    let (ws, mut budget) = elaborate_zh();

    // --- Workspace-level pure S1 Lean 4 export ---
    let export = export_workspace_pure_s1_with_report(&ws, &mut budget)
        .expect("export workspace pure S1 Lean 4");
    let lean_src = &export.source;
    assert!(lean_src.starts_with("-- Auto-generated by daoli-wen-core"));
    assert!(lean_src.contains("\nimport Init\n"));
    assert!(lean_src.contains("namespace WenCoreExport"));
    assert!(lean_src.trim_end().ends_with("end WenCoreExport"));
    assert!(!lean_src.contains("\naxiom "));
    assert!(!lean_src.contains("sorry"));

    let exported_theorems: Vec<&str> = lean_src
        .lines()
        .filter_map(|line| {
            line.strip_prefix("theorem ").and_then(|rest| {
                rest.split(|c: char| c.is_whitespace() || c == '.' || c == ':').next()
            })
        })
        .collect();

    // Tainted firewalls stay out; every pure-S1 theorem (all of 00..03) goes in.
    for tainted in ["finite_prefix_not_entails", "param_indep_not_entails"] {
        assert!(!exported_theorems.contains(&tainted), "{} exported", tainted);
        assert!(
            export
                .excluded
                .iter()
                .any(|(n, r)| n == tainted && *r == ExclusionReason::Tainted),
            "{} not excluded as tainted",
            tainted
        );
    }
    assert_eq!(
        export.excluded.len(),
        2,
        "only the two firewalls may be excluded: {:?}",
        export.excluded
    );
    let mut pure_theorem_count = 0usize;
    for &id in ws.env.decl_order() {
        let d = ws.env.get(id).expect("decl");
        if matches!(d.kind, daoli_kernel_v2::DeclKindV2::Theorem { .. }) && d.taint.is_pure_s1() {
            pure_theorem_count += 1;
            assert!(
                exported_theorems.contains(&d.name.as_str()),
                "pure S1 theorem `{}` missing from export",
                d.name
            );
        }
    }
    assert_eq!(exported_theorems.len(), pure_theorem_count);
    for name in ["tier6_full_spine_master", "tier5_emergence_master", "add_comm"]
        .into_iter()
        .chain(C3_KEY_THEOREMS)
    {
        assert!(exported_theorems.contains(&name), "{} not exported", name);
    }
    println!(
        "EXPORTED_DECLS={} EXPORTED_THEOREMS={} EXCLUDED={:?}",
        export.exported.len(),
        exported_theorems.len(),
        export.excluded
    );

    if let Some(export_path) = std::env::var_os("WEN_CORE_EXPORT_PATH") {
        std::fs::write(&export_path, lean_src).expect("write WEN_CORE_EXPORT_PATH");
        println!("LEAN_EXPORT_WRITTEN={}", lean_src.len());
        // Compiling here would run Lean while Cargo is alive; it is opt-in so the export can be
        // checked separately with `LEAN_NUM_THREADS=1 lean -DwarningAsError=true <file>`.
        if std::env::var_os("WEN_CORE_LEAN_CHECK").is_some() {
            let out = std::process::Command::new("lean")
                .env("LEAN_NUM_THREADS", "1")
                .arg("-DwarningAsError=true")
                .arg(&export_path)
                .output()
                .expect("run lean");
            assert!(
                out.status.success(),
                "lean rejected the export:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            println!("LEAN_CHECK=PASS");
        }
    }

    // --- Reuse-aware MDL report under the strict EarnsCoalescence gate ---
    let report = verify_coalescence_strict(&ws).expect("strict coalescence C0..C3");
    let ids: Vec<&str> = report.nodes.iter().map(|n| n.node_id.as_str()).collect();
    assert_eq!(ids, CONTRACT_IDS);
    for n in &report.nodes {
        assert_leverage_identities(n);
        assert!(
            n.is_terminal || n.earns_leverage,
            "{} is cited but does not earn leverage",
            n.node_id
        );
    }
    // `立封` barriers: `C1-INT-RAT` owns the sealed scale `封量` (`sealed_nat_scale`).
    assert!(report.total_opaque_barriers >= 1, "no 立封 opaque barrier in 00..03");
    assert_eq!(
        report.total_opaque_barriers,
        report.nodes.iter().map(|n| n.opaque_barrier_count).sum::<u64>()
    );
    let sealed = ws.resolve_id("sealed_nat_scale").expect("sealed_nat_scale id");
    assert!(matches!(
        ws.env.get(sealed).map(|d| &d.kind),
        Some(daoli_kernel_v2::DeclKindV2::Def { transparent: false, .. })
    ));
    let int_rat = report.nodes.iter().find(|n| n.node_id == "C1-INT-RAT").expect("C1-INT-RAT");
    assert_eq!(int_rat.opaque_barrier_count, 1);
    assert!(int_rat.owned_ids.contains(&sealed));
    println!(
        "OPAQUE_BARRIERS total={} per_node={:?}",
        report.total_opaque_barriers,
        report
            .nodes
            .iter()
            .filter(|n| n.opaque_barrier_count > 0)
            .map(|n| (n.node_id.as_str(), n.opaque_barrier_count))
            .collect::<Vec<_>>()
    );
    let terminal: Vec<&str> = report
        .nodes
        .iter()
        .filter(|n| n.is_terminal)
        .map(|n| n.node_id.as_str())
        .collect();
    println!("TERMINAL_NODES={:?}", terminal);
    // Honest outcome: the two firewalls are S2/S3-tainted, so no pure-S1 declaration may cite
    // them; every other contract is cited and earns.
    assert_eq!(terminal, ["C2-FIREWALL"]);

    let mut json = String::from("{\n  \"nodes\": [\n");
    for (idx, n) in report.nodes.iter().enumerate() {
        let comma = if idx + 1 < report.nodes.len() { "," } else { "" };
        json.push_str(&format!(
            "    {{\"node_id\": {}, \"zh_handle\": {}, \"en_handle\": {}, \"owned_const_count\": {}, \"law_count\": {}, \"raw_kernel_nodes\": {}, \"raw_expanded_nodes\": {}, \"coalesced_nodes\": {}, \"def_cost\": {}, \"downstream_uses\": {}, \"downstream_inline_cost\": {}, \"downstream_coalesced_cost\": {}, \"net_savings\": {}, \"leverage_ratio\": {}, \"earns_leverage\": {}, \"is_terminal\": {}}}{}\n",
            json_escape(&n.node_id),
            json_escape(&n.zh_handle),
            json_escape(&n.en_handle),
            n.owned_ids.len(),
            n.law_ids.len(),
            n.raw_kernel_nodes,
            n.raw_expanded_nodes,
            n.coalesced_nodes,
            n.def_cost,
            n.downstream_uses,
            n.downstream_inline_cost,
            n.downstream_coalesced_cost,
            n.net_savings,
            json_escape(&format_ratio_x100(n.leverage_ratio_x100)),
            n.earns_leverage,
            n.is_terminal,
            comma
        ));
    }
    json.push_str(&format!(
        "  ],\n  \"totals\": {{\n    \"node_count\": {},\n    \"earning_node_count\": {},\n    \"terminal_node_count\": {},\n    \"def_cost\": {},\n    \"downstream_uses\": {},\n    \"downstream_inline_cost\": {},\n    \"downstream_coalesced_cost\": {},\n    \"net_savings\": {},\n    \"workspace_kernel_nodes\": {},\n    \"workspace_expanded_nodes\": {},\n    \"workspace_expansion_ratio\": {},\n    \"opaque_barriers\": {}\n  }}\n}}",
        report.nodes.len(),
        report.earning_node_count,
        report.terminal_node_count,
        report.total_def_cost,
        report.total_downstream_uses,
        report.total_downstream_inline_cost,
        report.total_downstream_coalesced_cost,
        report.total_net_savings,
        report.total_kernel_nodes,
        report.total_expanded_nodes,
        json_escape(&format_ratio_x100(report.total_expansion_ratio_x100)),
        report.total_opaque_barriers
    ));
    println!("MDL_JSON_START\n{}\nMDL_JSON_END", json);

    // The spec JSON must carry exactly these measurements.
    for n in &report.nodes {
        let id_key = format!("\"id\": \"{}\"", n.node_id);
        let at = SPEC_JSON
            .find(&id_key)
            .unwrap_or_else(|| panic!("{} missing from compression_tree_v1.json", n.node_id));
        let expected = format!(
            "\"mdl_stats\": {{ \"def_cost\": {}, \"downstream_uses\": {}, \"downstream_inline_cost\": {}, \"downstream_coalesced_cost\": {}, \"net_savings\": {}, \"leverage_ratio\": \"{}\", \"earns_leverage\": {}, \"is_terminal\": {}, \"measured\": true }}",
            n.def_cost,
            n.downstream_uses,
            n.downstream_inline_cost,
            n.downstream_coalesced_cost,
            n.net_savings,
            format_ratio_x100(n.leverage_ratio_x100),
            n.earns_leverage,
            n.is_terminal
        );
        let node_text = &SPEC_JSON[at..];
        let node_end = node_text.find("\n    }").unwrap_or(node_text.len());
        assert!(
            node_text[..node_end].contains(&expected),
            "compression_tree_v1.json mdl_stats for {} is stale; expected {}",
            n.node_id,
            expected
        );
    }

    assert_eq!(
        report.total_expansion_ratio_x100,
        report.total_expanded_nodes * 100 / report.total_kernel_nodes
    );
    assert!(report.total_expanded_nodes >= report.total_kernel_nodes);
    assert_eq!(
        report.earning_node_count as usize,
        report.nodes.iter().filter(|n| n.earns_leverage).count()
    );
    assert_eq!(report.terminal_node_count as usize, terminal.len());
    let totals_expected = format!("\"opaque_barriers\": {}", report.total_opaque_barriers);
    assert!(
        SPEC_JSON.contains(&totals_expected),
        "compression_tree_v1.json mdl_accounting.totals must carry {}",
        totals_expected
    );

}

/// Razor 3 across the range of uses: an unused alias is terminal and admitted; a cited 1-node
/// alias is rejected however often it is cited; a body worth naming, cited often, earns.
#[test]
fn gate5_zero_leverage_alias_razor() {
    const BASE: &str = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立定 别名|alias (理) () : 理境 := 真)
        (立律 别名立|alias_intro (理) () : 别名 := 真立)
        (凝 [C-ALIAS : "别" | "C-ALIAS"] (辖 别名) (律 别名立))
    "#;

    let elab = |extra: &str| {
        let src = format!("{}\n{}", BASE, extra);
        let m = parse_module(&src, Skin::Zh).expect("parse razor module");
        let mut budget = KernelBudget::default();
        Elaborator::elaborate_modules(&[&m], &mut budget).expect("elab razor module")
    };

    // Unused alias: k = 0, terminal, admitted (it never pretends to earn).
    let unused = verify_coalescence_strict(&elab("")).expect("terminal alias is admitted");
    let n = &unused.nodes[0];
    assert_leverage_identities(n);
    assert!(n.is_terminal && !n.earns_leverage && n.net_savings == 0);

    // Cited once or many times: every site inlines to one node, so it is rejected.
    for extra in [
        "(立律 用一|use_once (理) () : 真 := 别名立)",
        "(立律 用甲|use_a (理) () : 真 := 别名立)
         (立律 用乙|use_b (理) () : 真 := 别名立)
         (立律 用丙|use_c (理) () : 真 := 别名立)
         (立律 用丁|use_d (理) () : 真 := 别名立)",
    ] {
        assert!(matches!(
            verify_coalescence(&elab(extra)),
            Err(WenCoreError::Coalesce { .. })
        ));
    }

    // A body worth naming, cited often, earns leverage and passes the strict gate.
    const BIG: &str = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立定 大|big (理) () : 理境 := (箭 真 真 真 真 真 真))
        (立律 大立|big_intro (理) () : 大 := (函 ([a : 真] [b : 真] [c : 真] [d : 真] [e : 真]) 真立))
        (凝 [C-BIG : "大契" | "C-BIG"] (辖 大) (律 大立))
        (立律 用甲|use_a (理) () : (箭 真 真 真 真 真 真) := 大立)
        (立律 用乙|use_b (理) () : (箭 真 真 真 真 真 真) := 大立)
        (立律 用丙|use_c (理) () : (箭 真 真 真 真 真 真) := 大立)
        (立律 用丁|use_d (理) () : (箭 真 真 真 真 真 真) := 大立)
        (立定 甲|ka (理) () : 理境 := (箭 大 大))
        (立定 乙|kb (理) () : 理境 := (箭 大 大 大))
    "#;
    let m = parse_module(BIG, Skin::Zh).expect("parse big module");
    let mut budget = KernelBudget::default();
    let ws = Elaborator::elaborate_modules(&[&m], &mut budget).expect("elab big module");
    let big = verify_coalescence_strict(&ws).expect("coalesce big").nodes[0].clone();
    assert_leverage_identities(&big);
    assert_eq!(big.downstream_uses, 9);
    assert!(big.earns_leverage, "{:?}", big);
    assert!(big.net_savings > 0);
}
