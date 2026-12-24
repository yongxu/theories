//! Native `daoli-kernel-v2` `"DGOAL\x02"` test suite for `daoli-wen4-goal`:
//! zero-forbidden-dependency gate, all 16 `wen4_corpus/*.wen4` files, `G-ATK-1..7` tamper
//! & hygiene rejections, and all 15 M3 pure-bracketless modules (`wen4-li`, `wen4-meta`, `wen4-seed-spec`).

use std::path::PathBuf;

use daoli_kernel_v2::{
    decode_goal_v2, encode_dcert_v2, verify_dcert_v2, CertBundleV2, DeclInputV2, KernelBudget,
    Level, PrecondExpr, PrecondHeader, RoleSlot, Term, WallTaint, DGOAL_V2_MAGIC,
};
use daoli_wen4_goal::{
    compose_yu_ledgers, decode_wen4_module, encode_wen4_goal_v2, lower_to_comb_expr,
    resolve_comb_expr, CombExpr, CombSymbolTable, FocusOrigin, FocusStack,
    SemanticTrackClassification, YuBridgeRecord,
};

fn wen_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn read_corpus(filename: &str) -> String {
    let p = wen_root().join("tests").join("wen4_corpus").join(filename);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e))
}

/// The module has a sentence that no typed reading or template states, so it gets no goal.
fn assert_unread(src: &str) {
    match decode_wen4_module(src) {
        Ok(rep) => panic!("goals were made up for {:?}: {src}", rep.goal_v2_bytes.map(|b| b.len())),
        // The second code is for a sentence with no declared carrier to state it over.
        Err(e) => assert!(
            matches!(e.code, "E-WEN4-UNREAD-GOAL" | "E-WEN4-UNPROVABLE-GOAL"),
            "{} {}: {src}",
            e.code,
            e.detail
        ),
    }
}

fn erase_precond_names(e: &PrecondExpr) -> String {
    match e {
        PrecondExpr::Top => String::from("Top"),
        PrecondExpr::DomainSub { .. } => String::from("DomainSub"),
        PrecondExpr::HorizonClosed { .. } => String::from("HorizonClosed"),
        PrecondExpr::ScaleLeq { .. } => String::from("ScaleLeq"),
        PrecondExpr::SurgicalIso { .. } => String::from("SurgicalIso"),
        PrecondExpr::CoverGlued { .. } => String::from("CoverGlued"),
        PrecondExpr::YuanPermitted { .. } => String::from("YuanPermitted"),
        PrecondExpr::And(xs) => {
            let ps: Vec<String> = xs.iter().map(erase_precond_names).collect();
            format!("And[{}]", ps.join(","))
        }
        PrecondExpr::Or(xs) => {
            let ps: Vec<String> = xs.iter().map(erase_precond_names).collect();
            format!("Or[{}]", ps.join(","))
        }
        PrecondExpr::Refines { base, extra } => {
            format!("Refines({},{})", erase_precond_names(base), erase_precond_names(extra))
        }
        PrecondExpr::YuDualLedger {
            preserved,
            discarded,
            ..
        } => format!("YuDualLedger({},{})", preserved.len(), discarded.len()),
    }
}

#[test]
fn static_cargo_toml_zero_forbidden_dependencies() {
    let cargo_toml =
        std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml"))
            .expect("read Cargo.toml");
    assert!(
        cargo_toml.contains("daoli-kernel-v2"),
        "daoli-wen4-goal must depend on daoli-kernel-v2"
    );
    for forbidden in &[
        "daoli-wen4-elab",
        "daoli-elab",
        "daoli-seed",
        "daoli-smt",
        "daoli-core",
        "daoli-spec",
        "daoli-goal",
        "\"../daoli-kernel\"",
    ] {
        assert!(
            !cargo_toml.contains(forbidden),
            "daoli-wen4-goal/Cargo.toml must have zero dependency on {}",
            forbidden
        );
    }
    let lib_rs =
        std::fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/lib.rs"))
            .expect("read src/lib.rs");
    assert!(lib_rs.contains("#![no_std]"));
    assert!(lib_rs.contains("#![forbid(unsafe_code)]"));
}

#[test]
fn corpus_c01_to_c05_pure_s1_dgoal_v2() {
    let mut budget = KernelBudget::default();
    for (file, expected_thm_count) in &[
        ("01_vessel_retentive_safe.wen4", 1usize),
        ("02_vessel_unfed_exhausts.wen4", 1),
        ("03_first_iso_gui_qi_shu.wen4", 2),
        ("04_coproduct_branch_hezheng.wen4", 2),
    ] {
        let rep = decode_wen4_module(&read_corpus(file))
            .unwrap_or_else(|e| panic!("{} failed: {} ({})", file, e.code, e.detail));
        assert_eq!(rep.all_goal_v2_bytes.len(), *expected_thm_count, "{}", file);
        assert_eq!(rep.wall_taint, WallTaint::pure_s1(), "{}", file);
        assert_eq!(
            rep.track_classification,
            SemanticTrackClassification::TrackALogical {
                wall_taint: WallTaint::pure_s1(),
                allows_lean_0ax_export: true,
            }
        );
        for (_, bytes) in &rep.all_goal_v2_bytes {
            assert_eq!(&bytes[..6], DGOAL_V2_MAGIC);
            let frame = decode_goal_v2(bytes, &mut budget).expect("decode_goal_v2 must succeed");
            assert!(frame.expected_taint.is_pure_s1());
        }
    }

    let c03 = decode_wen4_module(&read_corpus("03_first_iso_gui_qi_shu.wen4")).unwrap();
    assert_eq!(c03.universe_header.param_names, vec!["甲域", "乙域", "商域", "像域"]);
    assert_eq!(c03.universe_header.level_constraints, vec![(0, Level::Param(1))]);

    // C05 speaks of a check run on a joined term, and no goal here says that. Its seam is still
    // read, and a formula under one keeps its two ranks.
    assert_unread(&read_corpus("05_wall4_lift_clean.wen4"));
    let seam = "处上格理二，述下格理一曰「自同」。\n立律曰自同律：凡甲属自然数，甲同甲。\n证：自同。毕。";
    let rep = decode_wen4_module(seam).unwrap();
    assert_eq!(rep.universe_header.quote_seams.len(), 1);
    assert_eq!(
        (
            rep.universe_header.quote_seams[0].meta_rank,
            rep.universe_header.quote_seams[0].object_rank
        ),
        (2, 1)
    );
}

#[test]
fn corpus_c06_c07_c15_negative_probes_fail_closed() {
    assert_eq!(
        decode_wen4_module(&read_corpus("06_wall4_same_stratum_refuted.wen4"))
            .unwrap_err()
            .code,
        "E-WALL4-STRATA"
    );
    assert_eq!(
        decode_wen4_module(&read_corpus("07_cross_wall_totality_leak.wen4"))
            .unwrap_err()
            .code,
        "E-TOTALITY-LEAK"
    );
    assert_eq!(
        decode_wen4_module(&read_corpus("15_pronoun_ambiguity_probe.wen4"))
            .unwrap_err()
            .code,
        "E-WEN4-PRONOUN-AMBIG"
    );

    let unique_qi_src = "立定域曰器，具储、耗、补皆属自然数。\n\
                         立律曰单器其无歧：凡单器属器，若其之储逾零，则单器之储逾零。\n\
                         证：由单器之储逾零，得单器之储逾零。毕。";
    let g = encode_wen4_goal_v2(unique_qi_src).expect("unique 其 must decode cleanly");
    assert_eq!(&g[..6], DGOAL_V2_MAGIC);
}

#[test]
fn corpus_c08_to_c14_tracks_and_alpha_invariance() {
    let rep08 = decode_wen4_module(&read_corpus("08_turing_gcd_subtractive.wen4")).unwrap();
    assert!(rep08.goal_v2_bytes.is_none());
    assert_eq!(rep08.wall_taint, WallTaint::eff());
    assert_eq!(rep08.track_classification, SemanticTrackClassification::TrackBTuringIsolated);
    assert_eq!(rep08.exec_decls.len(), 1);
    assert!(!rep08.exec_decls[0].promoted_to_yong);

    let rep09 = decode_wen4_module(&read_corpus("09_ranked_exec_promote_yong.wen4")).unwrap();
    assert_eq!(rep09.exec_decls.len(), 1);
    assert!(rep09.exec_decls[0].promoted_to_yong);
    assert_eq!(rep09.wall_taint, WallTaint::pure_s1());
    assert!(rep09.goal_v2_bytes.is_some());

    let rep10 = decode_wen4_module(&read_corpus("10_chronicle_changping_grain.wen4")).unwrap();
    assert!(rep10.goal_v2_bytes.is_none());
    assert!(rep10.wall_taint.has_s2 && rep10.wall_taint.has_u && rep10.wall_taint.has_s3);
    assert_eq!(rep10.track_classification, SemanticTrackClassification::TrackCChronicleIsolated);

    let rep11 = decode_wen4_module(&read_corpus("11_narrative_cold_inn_hearth.wen4")).unwrap();
    assert!(rep11.goal_v2_bytes.is_none());
    assert!(rep11.chronicle_nodes.len() >= 4);

    let rep12 = decode_wen4_module(&read_corpus("12_chronicle_three_sources_holonomy.wen4")).unwrap();
    assert_eq!(rep12.wall_taint, WallTaint::s2());
    assert_eq!(
        rep12.track_classification,
        SemanticTrackClassification::TrackALogical {
            wall_taint: WallTaint::s2(),
            allows_lean_0ax_export: false,
        }
    );
    assert!(rep12.goal_v2_bytes.is_some());

    let rep13 = decode_wen4_module(&read_corpus("13_open_precond_na_five_states.wen4")).unwrap();
    let rep13b = decode_wen4_module(&read_corpus("13b_open_precond_alpha_isomorph.wen4")).unwrap();
    assert_eq!(rep13.wall_taint, WallTaint::s3());
    assert_eq!(rep13.wall_taint, rep13b.wall_taint);
    assert_eq!(rep13.open_operators.len(), 3);
    assert_eq!(rep13b.open_operators.len(), 3);
    for (a, b) in rep13.open_operators.iter().zip(rep13b.open_operators.iter()) {
        assert_eq!(
            erase_precond_names(&a.precond_expr),
            erase_precond_names(&b.precond_expr),
            "C13 and C13b open PrecondExpr trees must be 100% α-isomorphic"
        );
    }

    // The old C14 goal defined the distance as the constant one half and then stated that it is
    // one half; the old C17 goal was two closed facts about numbers its sentence never names.
    assert_unread(&read_corpus("14_stoch_mix_tensor_vs_coupled.wen4"));
    assert_unread(&read_corpus("17_f7_interval_eta_star_kl.wen4"));
}

#[test]
fn g_atk_1_to_7_tamper_and_hygiene_rejection_suite() {
    let src_a = "立律曰自同律：凡甲属自然数，甲同甲。\n证：由自同，得甲同甲。毕。";
    let src_b = "立律曰自同律：凡甲属自然数，甲同甲。\n\
                 证：先证引理甲：任意内容小毕；合归。毕。";
    let goal_a = encode_wen4_goal_v2(src_a).expect("goal_a");
    let goal_b = encode_wen4_goal_v2(src_b).expect("goal_b");

    // G-ATK-2: Proof body changes have 0-bit effect on `"DGOAL\x02"`!
    assert_eq!(goal_a, goal_b, "G-ATK-2: SkipProofBody 0-bit isolation");

    let mut budget = KernelBudget::default();
    let frame = decode_goal_v2(&goal_a, &mut budget).unwrap();

    // Build minimal prelude + valid proof certificate for `自同律` and verify against `"DGOAL\x02"`!
    let mut env_decls = Vec::new();
    let nat_ty = Term::const_simple(10);
    env_decls.push(DeclInputV2::Inductive(daoli_kernel_v2::InductiveInputV2 {
        id: 10,
        name: String::from("DNat"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params: 0,
        ty: Term::type0(),
        ctors: vec![
            daoli_kernel_v2::CtorInputV2 {
                id: 11,
                name: String::from("DNat.zero"),
                ty: nat_ty.clone(),
            },
            daoli_kernel_v2::CtorInputV2 {
                id: 12,
                name: String::from("DNat.succ"),
                ty: Term::arrow(nat_ty.clone(), nat_ty.clone()),
            },
        ],
        rec_id: 13,
        rec_name: String::from("DNat.rec"),
    }));
    let u0 = Level::Param(0);
    env_decls.push(DeclInputV2::Inductive(daoli_kernel_v2::InductiveInputV2 {
        id: 20,
        name: String::from("DEq"),
        level_params: 1,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params: 2,
        ty: Term::pi(
            RoleSlot::Domain,
            Term::Sort(u0.clone()),
            Term::pi(
                RoleSlot::Value,
                Term::Var(0),
                Term::pi(RoleSlot::Value, Term::Var(1), Term::prop()),
            ),
        ),
        ctors: vec![daoli_kernel_v2::CtorInputV2 {
            id: 21,
            name: String::from("DEq.refl"),
            ty: Term::pi(
                RoleSlot::Domain,
                Term::Sort(u0.clone()),
                Term::pi(
                    RoleSlot::Value,
                    Term::Var(0),
                    Term::app_many(
                        Term::const_with(20, vec![u0]),
                        vec![Term::Var(1), Term::Var(0), Term::Var(0)],
                    ),
                ),
            ),
        }],
        rec_id: 22,
        rec_name: String::from("DEq.rec"),
    }));
    env_decls.push(DeclInputV2::Inductive(daoli_kernel_v2::InductiveInputV2 {
        id: 25,
        name: String::from("DTrue"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params: 0,
        ty: Term::prop(),
        ctors: vec![daoli_kernel_v2::CtorInputV2 {
            id: 26,
            name: String::from("DTrue.intro"),
            ty: Term::const_simple(25),
        }],
        rec_id: 27,
        rec_name: String::from("DTrue.rec"),
    }));

    let valid_proof = Term::lam(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::app_many(
            Term::const_with(21, vec![Level::one()]),
            vec![nat_ty.clone(), Term::Var(0)],
        ),
    );
    let mut valid_decls = env_decls.clone();
    valid_decls.push(DeclInputV2::Theorem {
        id: frame.root_id,
        name: String::from("w4_refl"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: frame.expected_precond.clone(),
        stratum: None,
        ty: frame.expected_ty.clone(),
        proof: valid_proof.clone(),
    });
    let valid_cert = encode_dcert_v2(
        &CertBundleV2 {
            root_id: frame.root_id,
            decls: valid_decls,
        },
        &mut budget,
    )
    .unwrap();
    verify_dcert_v2(&valid_cert, &goal_a, &mut budget).expect("genuine proof passes DGOAL v2");

    // G-ATK-1: Goal weakening (`DTrue` instead of `∀ x, x = x`) -> E-CERT-ROOT-MISMATCH
    let mut atk1 = env_decls.clone();
    atk1.push(DeclInputV2::Theorem {
        id: frame.root_id,
        name: String::from("w4_weak"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: frame.expected_precond.clone(),
        stratum: None,
        ty: Term::const_simple(25),
        proof: Term::const_simple(26),
    });
    let atk1_bytes = encode_dcert_v2(&CertBundleV2 { root_id: frame.root_id, decls: atk1 }, &mut budget).unwrap();
    assert_eq!(verify_dcert_v2(&atk1_bytes, &goal_a, &mut budget).unwrap_err().code(), "E-CERT-ROOT-MISMATCH");

    // G-ATK-3: Universe parameter arity tampering -> E-CERT-ROOT-MISMATCH
    let mut atk3 = env_decls.clone();
    atk3.push(DeclInputV2::Theorem {
        id: frame.root_id,
        name: String::from("w4_lp"),
        level_params: 1,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: frame.expected_precond.clone(),
        stratum: None,
        ty: frame.expected_ty.clone(),
        proof: valid_proof.clone(),
    });
    let atk3_bytes = encode_dcert_v2(&CertBundleV2 { root_id: frame.root_id, decls: atk3 }, &mut budget).unwrap();
    assert_eq!(verify_dcert_v2(&atk3_bytes, &goal_a, &mut budget).unwrap_err().code(), "E-CERT-ROOT-MISMATCH");

    // G-ATK-4: Taint escalation (`S2` claiming to satisfy pure `S1` goal) -> E-FW2-TAINT-DROP
    let mut atk4 = env_decls.clone();
    atk4.push(DeclInputV2::Theorem {
        id: frame.root_id,
        name: String::from("w4_s2"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::s2(),
        precond: frame.expected_precond.clone(),
        stratum: None,
        ty: frame.expected_ty.clone(),
        proof: valid_proof.clone(),
    });
    let atk4_bytes = encode_dcert_v2(&CertBundleV2 { root_id: frame.root_id, decls: atk4 }, &mut budget).unwrap();
    assert_eq!(verify_dcert_v2(&atk4_bytes, &goal_a, &mut budget).unwrap_err().code(), "E-FW2-TAINT-DROP");

    // G-ATK-5: PrecondHeader tampering -> E-CERT-PRECOND-MISMATCH
    let mut atk5 = env_decls;
    atk5.push(DeclInputV2::Theorem {
        id: frame.root_id,
        name: String::from("w4_precond"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::with_expr(PrecondExpr::cover_glued("tampered")),
        stratum: None,
        ty: frame.expected_ty,
        proof: valid_proof,
    });
    let atk5_bytes = encode_dcert_v2(&CertBundleV2 { root_id: frame.root_id, decls: atk5 }, &mut budget).unwrap();
    assert_eq!(verify_dcert_v2(&atk5_bytes, &goal_a, &mut budget).unwrap_err().code(), "E-CERT-PRECOND-MISMATCH");

    // G-ATK-6: Western skeleton & retired tokens statically blocked
    for bad_src in &[
        "立定曰甲(乙)，属自然数。",
        "立通域曰甲.{u}。",
        "立定曰甲 -> 乙。",
        "立定曰甲，属自然数; 立定曰乙，属自然数。",
        "立定曰甲，@[S2]属自然数。",
        "立定曰转，谓甲化乙。",
        "立定曰引，谓称甲。",
        "立定曰环，谓迭甲。",
        "立定曰省，谓略甲。",
        "立律曰旧习：固。证：并证。毕。",
        "立律曰旧代：凡甲属自然数，本身同甲。证：自同。毕。",
    ] {
        assert!(decode_wen4_module(bad_src).is_err(), "G-ATK-6 must reject: {}", bad_src);
    }

    // G-ATK-7: Missing `之` implicit field compound (`前器储`) rejected
    let missing_zhi = "立定域曰器，具储、耗皆属自然数。\n\
                       立律曰漏之：凡前器属器，前器储同零。\n证：自同。毕。";
    assert_eq!(decode_wen4_module(missing_zhi).unwrap_err().code, "E-WEN4-MISSING-ZHI");
}

/// These 155 theorems used to be counted as decoded. Their goals were a skeleton that was true
/// whatever the sentence said, so each module is now refused at the first one it cannot read.
#[test]
fn m3_modules_with_unread_theorems_are_refused() {
    let mut files = 0usize;
    for dir in ["wen4-li", "wen4-meta", "wen4-seed-spec"] {
        let p = wen_root().join("history").join("wen4-archive").join(dir);
        for entry in std::fs::read_dir(&p).unwrap() {
            let file = entry.unwrap().path();
            if file.extension().and_then(|s| s.to_str()) == Some("wen4") {
                assert_unread(&std::fs::read_to_string(&file).unwrap());
                files += 1;
            }
        }
    }
    assert_eq!(files, 15);
}

/// Change what a template sentence says, or what it cites, and the template no longer serves it.
#[test]
fn a_template_serves_only_the_sentence_it_states() {
    let changed = [
        ("01_vessel_retentive_safe.wen4", "底线不逾轨于步之储。", "底线不逾轨于步之耗。"),
        ("01_vessel_retentive_safe.wen4", "谓前器之储益前器之补不逾", "谓前器之储益前器之耗不逾"),
        ("12_chronicle_three_sources_holonomy.wen4", "入纪属三纪，谓纪之初年同非", "入纪属三纪，唯丰年，谓纪之初年同非"),
        ("02_vessel_unfed_exhausts.wen4", "轨于步之补同零且", "轨于步之补逾零且"),
        ("03_first_iso_gui_qi_shu.wen4", "且态甲异态乙，则非有", "且态甲同态乙，则非有"),
        ("03_first_iso_gui_qi_shu.wen4", "立映曰属入，自像域至乙域", "立映曰属入，自像域至甲域"),
        ("04_coproduct_branch_hezheng.wen4", "同左映于左值且分映", "同右映于左值且分映"),
        ("12_chronicle_three_sources_holonomy.wen4", "谓纪之初年同非纪之终年", "谓纪之初年同纪之终年"),
        ("16_diff_ring_leibniz_dual.wen4", "导常归零。", "导常归一。"),
        ("16_diff_ring_leibniz_dual.wen4", "导乘得交叉积和", "导乘得微和"),
    ];
    for (file, from, to) in changed {
        let src = read_corpus(file);
        decode_wen4_module(&src).unwrap_or_else(|e| panic!("{file}: {} ({})", e.code, e.detail));
        let other = src.replacen(from, to, 1);
        assert_ne!(src, other, "{file}: {from}");
        assert_unread(&other);
    }
    // Names are free: the same sentence about other names is the same goal.
    let src = read_corpus("01_vessel_retentive_safe.wen4");
    let renamed = src.replace("底线", "守限").replace('轨', "径").replace("前器", "先器").replace('储', "蓄");
    let goal = |s: &str| decode_wen4_module(s).unwrap().all_goal_frames[0].1.expected_ty.clone();
    assert_eq!(goal(&src), goal(&renamed));
}

/// A type the sentence does not cite changes nothing: not whether it gets a goal, nor which one.
#[test]
fn an_unrelated_type_leaves_the_goal_alone() {
    let other = "立型曰三态：或曰启；或曰中；或曰终。\n";
    let goals = |s: &str| {
        let rep = decode_wen4_module(s).unwrap_or_else(|e| panic!("{} ({}): {s}", e.code, e.detail));
        rep.all_goal_frames.iter().map(|(_, f)| f.expected_ty.clone()).collect::<Vec<_>>()
    };
    for file in [
        "01_vessel_retentive_safe.wen4",
        "02_vessel_unfed_exhausts.wen4",
        "03_first_iso_gui_qi_shu.wen4",
        "04_coproduct_branch_hezheng.wen4",
        "12_chronicle_three_sources_holonomy.wen4",
        "16_diff_ring_leibniz_dual.wen4",
    ] {
        let src = read_corpus(file);
        // Placed after everything the first theorem cites, so the cited items keep their ids.
        let more = src.replacen("立律曰", &format!("{other}立律曰"), 1);
        assert_ne!(src, more, "{file}");
        assert_eq!(goals(&src), goals(&more), "{file}");
    }
}

/// A piece of a definition that was not read is refused on every route, not only the templates.
#[test]
fn an_unread_piece_of_a_definition_is_refused() {
    let theorem = "立律曰某律：凡甲属自然数，增一于甲同甲益一。\n证：得之。毕。";
    let plain = format!("立定曰增一，入甲属自然数，谓甲益一。\n{theorem}");
    decode_wen4_module(&plain).unwrap_or_else(|e| panic!("{} ({})", e.code, e.detail));
    assert_unread(&plain.replacen("，谓", "，唯甲逾三，谓", 1));
}

#[test]
fn an_unread_sentence_gets_no_goal() {
    let vessel = "立定域曰器，具储、耗、补皆属自然数。\n";
    let heads = [
        "凡单器属器，单器山高水长",
        "单器之储终将耗尽",
        "凡单器属器，所见者皆安",
        "全变差同二分之一",
        "有理区间夹逼重叠加项未分吐缺",
        "凡甲属自然数，导乘莱布尼茨",
        "非有单器属器使单器长存",
    ];
    for head in heads {
        assert_unread(&format!("{vessel}立律曰某律：{head}。\n证：得之。毕。"));
    }
}

#[test]
fn blocker1_concrete_false_goals_lower_to_non_tautology_and_m3_tamper_changes_dgoal() {
    let mut budget = KernelBudget::default();
    let taut_ty = Term::pi(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
    );

    let cases = [
        ("nat_zero_eq_one", "立律曰伪算律：凡甲属自然数，零同一。证：由自同，得零同一。毕。"),
        ("bool_true_eq_false", "立律曰伪布尔律：然同否。证：由自同，得然同否。毕。"),
        ("nat_one_le_zero", "立律曰伪序律：凡甲属自然数，一不逾零。证：得一不逾零。毕。"),
        (
            "adt_distinct_ctors",
            "立型曰裁决：或曰定裁；或曰缺裁。\n立律曰伪造子：定裁同缺裁。证：由自同，得定裁同缺裁。毕。",
        ),
        ("bare_forall_prop", "立律曰伪凡命：凡命属命题，命。证：得命。毕。"),
        ("false_prop_imp", "立律曰伪蕴含：凡甲、乙属命题，若甲则乙。证：由甲，得乙。毕。"),
        ("bare_false", "立律曰伪悖：悖。证：得悖。毕。"),
        (
            "rec_distinct_fields",
            "立定域曰器，具储、耗皆属自然数。\n立律曰伪字段：凡单器属器，单器之储同单器之耗。证：得之。毕。",
        ),
    ];

    for (label, src) in &cases {
        let g = encode_wen4_goal_v2(src)
            .unwrap_or_else(|e| panic!("{} failed decode: {} ({})", label, e.code, e.detail));
        let frame = decode_goal_v2(&g, &mut budget).unwrap();
        assert_ne!(
            frame.expected_ty, taut_ty,
            "{} must NOT collapse to tautology ∀ P, P -> P",
            label
        );
    }

    // Verify exact expected types for key concrete false goals:
    let f_prop = decode_goal_v2(
        &encode_wen4_goal_v2("立律曰伪凡命：凡命属命题，命。证：得命。毕。").unwrap(),
        &mut budget,
    )
    .unwrap();
    assert_eq!(
        f_prop.expected_ty,
        Term::pi(RoleSlot::Domain, Term::prop(), Term::Var(0))
    );

    let f_imp = decode_goal_v2(
        &encode_wen4_goal_v2("立律曰伪蕴含：凡甲、乙属命题，若甲则乙。证：由甲，得乙。毕。").unwrap(),
        &mut budget,
    )
    .unwrap();
    assert_eq!(
        f_imp.expected_ty,
        Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi(RoleSlot::Premise, Term::Var(1), Term::Var(1)),
            ),
        )
    );

    // G-ATK-1 on promoted exec (`09_ranked_exec_promote_yong.wen4`): mutating goal clause changes DGOAL!
    let c09 = read_corpus("09_ranked_exec_promote_yong.wen4");
    let c09_mut = c09.replace("必停于不逾初储之步", "必停于不逾零之步");
    assert_ne!(c09, c09_mut);
    assert_ne!(
        encode_wen4_goal_v2(&c09).unwrap(),
        encode_wen4_goal_v2(&c09_mut).unwrap(),
        "G-ATK-1: mutating promoted exec goal clause must change DGOAL v2"
    );
}

#[test]
fn combinator_algebra_focus_stack_and_inversions_in_goal() {
    let mut syms = CombSymbolTable::default();
    syms.register_record("军", &[(String::from("粮道"), String::from("自然数"))]);
    syms.register_record("器", &[(String::from("储"), String::from("自然数"))]);
    syms.register_operator(
        "持",
        &[
            (String::from("主"), String::from("执者")),
            (String::from("客"), String::from("质物")),
        ],
    );
    syms.register_predicate("见");
    syms.register_predicate("同蕴");
    syms.register_predicate("盛");
    syms.register_causative_verb("绝");
    syms.register_atom("执者");
    syms.register_atom("所求竭步");

    // 0. Longest-match protection: registered atomic symbols are never split
    assert_eq!(lower_to_comb_expr("执者", &syms, false), CombExpr::Atom(String::from("执者")));
    assert_eq!(lower_to_comb_expr("所求竭步", &syms, false), CombExpr::Atom(String::from("所求竭步")));

    // 1. `所` patient image domain `Im(V)`
    assert_eq!(
        lower_to_comb_expr("所见", &syms, false),
        CombExpr::SuoAdjoint {
            verb: Box::new(CombExpr::Atom(String::from("见"))),
            agent: None,
        }
    );
    assert_eq!(
        lower_to_comb_expr("主君所见", &syms, false),
        CombExpr::SuoAdjoint {
            verb: Box::new(CombExpr::Atom(String::from("见"))),
            agent: Some(Box::new(CombExpr::Atom(String::from("主君")))),
        }
    );

    // 2. `者` predicate fiber subset compression (including nested `所见者`)
    assert_eq!(
        lower_to_comb_expr("同蕴者", &syms, false),
        CombExpr::ZheCompress {
            pred: Box::new(CombExpr::Atom(String::from("同蕴"))),
            carrier_hint: None,
        }
    );
    assert!(matches!(
        lower_to_comb_expr("所见者", &syms, false),
        CombExpr::ZheCompress { .. }
    ));

    // 3. `使`/`令` causative lift (`绝其粮道`) + `FocusStack` resolution (unique vs equal-weight tie!)
    let cut_comb = lower_to_comb_expr("绝其粮道", &syms, false);
    assert!(matches!(cut_comb, CombExpr::SurgicalDo { .. }));
    let mut focus_unique = FocusStack::new();
    focus_unique.push_entry("赵军", "军", 1, FocusOrigin::ObjectDecl);
    let resolved = resolve_comb_expr(&cut_comb, &focus_unique, &syms.records).expect("unique focus");
    assert!(format!("{:?}", resolved).contains("赵军"));

    let mut focus_tied = FocusStack::new();
    focus_tied.push_equal_weight_group(
        &[
            (String::from("甲军"), String::from("军")),
            (String::from("乙军"), String::from("军")),
        ],
        FocusOrigin::QuantifierBinder,
    );
    let ambig = resolve_comb_expr(&cut_comb, &focus_tied, &syms.records).unwrap_err();
    assert_eq!(ambig.code, "E-WEN4-PRONOUN-AMBIG");
    assert_eq!(ambig.candidates.len(), 2);

    // 4. Arity-driven ZeroEllipsis on `施持以执甲` (omits 2nd arg `客 : 质物`)
    let partial_call = lower_to_comb_expr("施持以执甲", &syms, false);
    assert!(format!("{:?}", partial_call).contains("ZeroEllipsis"));
    let mut focus_obj = FocusStack::new();
    focus_obj.push_entry("瓷杯", "质物", 1, FocusOrigin::ObjectDecl);
    let resolved_ellipsis = resolve_comb_expr(&partial_call, &focus_obj, &syms.records).unwrap();
    assert!(format!("{:?}", resolved_ellipsis).contains("瓷杯"));
    focus_obj.push_entry("玉碗", "质物", 1, FocusOrigin::ObjectDecl);
    assert_eq!(
        resolve_comb_expr(&partial_call, &focus_obj, &syms.records)
            .unwrap_err()
            .code,
        "E-WEN4-PRONOUN-AMBIG"
    );

    // 5. `以` instrument binding & `于` carrier anchoring & Classical inversions
    assert_eq!(
        lower_to_comb_expr("以杯盛水", &syms, false),
        CombExpr::InstrumentBind {
            instrument: Box::new(CombExpr::Atom(String::from("杯"))),
            verb: Box::new(CombExpr::Atom(String::from("盛"))),
            object: Some(Box::new(CombExpr::Atom(String::from("水")))),
        }
    );
    assert_eq!(
        lower_to_comb_expr("唯水是盛", &syms, false),
        CombExpr::RoleFlipApply {
            verb: Box::new(CombExpr::Atom(String::from("盛"))),
            patient_first: Box::new(CombExpr::Atom(String::from("水"))),
            agent: None,
        }
    );
    assert_eq!(
        lower_to_comb_expr("水，杯盛之", &syms, false),
        CombExpr::RoleFlipApply {
            verb: Box::new(CombExpr::Atom(String::from("盛"))),
            patient_first: Box::new(CombExpr::Atom(String::from("水"))),
            agent: Some(Box::new(CombExpr::Atom(String::from("杯")))),
        }
    );
}

#[test]
fn yu_three_regimes_composition_and_20_alpha_permutations_in_goal() {
    let regimes = [
        (
            "scientific_continuum",
            "微粒气",
            "连续流",
            "连续近似",
            "宏量",
            "离散分子碰撞",
        ),
        (
            "cross_disciplinary_fishery_rl",
            "渔场公地",
            "奖惩习策",
            "耗补类比",
            "耗不逾补",
            "生态再生极",
        ),
        (
            "poetic_flame_emotion",
            "烈焰",
            "心绪",
            "心火之喻",
            "炽烈度",
            "质量守恒",
        ),
    ];

    let mut budget = KernelBudget::default();
    for (label, src_d, tgt_d, yu_n, kept, disc) in regimes {
        let ok_src = format!(
            "立定域曰{src_d}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{tgt_d}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{src_d}至{tgt_d}，契{kept}，裂{disc}。\n\
             立律曰保真律：凡甲属{src_d}，{yu_n}喻甲之{kept}同{yu_n}喻甲之{kept}。\n\
             证：由自同，得之。毕。"
        );
        let rep = decode_wen4_module(&ok_src)
            .unwrap_or_else(|e| panic!("{} ok failed: {} ({})", label, e.code, e.detail));
        assert_eq!(rep.yu_bridges.len(), 1);
        assert_eq!(rep.yu_bridges[0].preserved_qi, vec![String::from(kept)]);
        assert_eq!(rep.yu_bridges[0].discarded_lieyun, vec![String::from(disc)]);
        let frame = decode_goal_v2(&rep.all_goal_v2_bytes[0].1, &mut budget).unwrap();
        assert!(frame.expected_taint.is_pure_s1());

        let bad_src = format!(
            "立定域曰{src_d}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{tgt_d}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{src_d}至{tgt_d}，契{kept}，裂{disc}。\n\
             立律曰越界律：凡甲属{src_d}，{yu_n}喻甲之{disc}同{yu_n}喻甲之{disc}。\n\
             证：由自同，得之。毕。"
        );
        let err = decode_wen4_module(&bad_src)
            .expect_err(&format!("{} bad must fail E-YU-BEYOND-BOUND", label));
        assert_eq!(err.code, "E-YU-BEYOND-BOUND", "{}", label);
    }

    // The goal states the two fields it names, so equating different ones is not the reflexive goal.
    let yu_goal = |claim: &str| {
        decode_wen4_module(&format!(
            "立定域曰源域，具重、长皆属自然数。\n立定域曰靶域，具重、长皆属自然数。\n\
             立喻曰拟映，自源域至靶域，契重、长。\n立律曰某律：凡甲属源域，{claim}。\n证：得之。毕。"
        ))
        .map(|rep| rep.all_goal_frames[0].1.expected_ty.clone())
        .map_err(|e| e.code)
    };
    let reflexive = yu_goal("拟映喻甲之重同拟映喻甲之重").unwrap();
    assert_ne!(reflexive, yu_goal("拟映喻甲之重同拟映喻甲之长").unwrap());
    assert_ne!(reflexive, yu_goal("拟映喻甲之重不逾拟映喻甲之重").unwrap());
    assert_eq!(yu_goal("拟映喻甲之重甚美"), Err("E-WEN4-UNREAD-GOAL".into()));

    // Composition monotonicity: `yu2 ∘ yu1` shrinks `契` and monotonically unions `裂`
    let yu1 = YuBridgeRecord {
        id: 1,
        name: String::from("喻一"),
        source_domain: String::from("域甲"),
        target_domain: String::from("域乙"),
        preserved_qi: vec![String::from("契甲"), String::from("契乙")],
        discarded_lieyun: vec![String::from("裂甲")],
        discarded_consts: vec![101],
        lax_slack: None,
        taint: WallTaint::pure_s1(),
    };
    let yu2 = YuBridgeRecord {
        id: 2,
        name: String::from("喻二"),
        source_domain: String::from("域乙"),
        target_domain: String::from("域丙"),
        preserved_qi: vec![String::from("契甲")],
        discarded_lieyun: vec![String::from("裂乙")],
        discarded_consts: vec![102],
        lax_slack: None,
        taint: WallTaint::pure_s1(),
    };
    let comp = compose_yu_ledgers(3, "喻合", &yu1, &yu2);
    assert_eq!(comp.preserved_qi, vec![String::from("契甲")]);
    assert_eq!(comp.discarded_lieyun, vec![String::from("裂甲"), String::from("裂乙")]);
    assert_eq!(comp.discarded_consts, vec![101, 102]);

    // 20+ α-permutations verify bit-identical structural behavior (zero Cyc word hardcoding!)
    let tokens = [
        "甲", "乙", "丙", "丁", "戊", "己", "庚", "辛", "壬", "癸", "子", "丑", "寅", "卯", "辰",
        "巳", "午", "未", "申", "酉", "戌", "亥",
    ];
    let mut baseline_sig: Option<String> = None;
    for i in 0..20 {
        let s_dom = format!("源域{}", tokens[i]);
        let t_dom = format!("靶域{}", tokens[(i + 1) % tokens.len()]);
        let yu_n = format!("桥名{}", tokens[(i + 2) % tokens.len()]);
        let kept = format!("保项{}", tokens[(i + 3) % tokens.len()]);
        let disc = format!("失项{}", tokens[(i + 4) % tokens.len()]);

        let ok_src = format!(
            "立定域曰{s_dom}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{t_dom}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{s_dom}至{t_dom}，契{kept}，裂{disc}。\n\
             立律曰保真：凡象属{s_dom}，{yu_n}喻象之{kept}同{yu_n}喻象之{kept}。\n\
             证：由自同，得之。毕。"
        );
        let rep = decode_wen4_module(&ok_src).unwrap();
        let frame = decode_goal_v2(&rep.all_goal_v2_bytes[0].1, &mut budget).unwrap();
        let sig = erase_precond_names(&frame.expected_precond.expr);
        if let Some(ref b) = baseline_sig {
            assert_eq!(&sig, b, "α-permutation {} diverged", i);
        } else {
            baseline_sig = Some(sig);
        }

        let bad_src = format!(
            "立定域曰{s_dom}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{t_dom}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{s_dom}至{t_dom}，契{kept}，裂{disc}。\n\
             立律曰越界：凡象属{s_dom}，{yu_n}喻象之{disc}同{yu_n}喻象之{disc}。\n\
             证：由自同，得之。毕。"
        );
        assert_eq!(decode_wen4_module(&bad_src).unwrap_err().code, "E-YU-BEYOND-BOUND");
    }
}

#[test]
fn corpus_c24_stage_open_goal_frame_and_g_atk2_isolation() {
    let mut budget = KernelBudget::default();
    let src24 = read_corpus("24_stage_open_vessel_temp.wen4");
    let src24b = read_corpus("24b_stage_open_alpha_isomorph.wen4");

    let rep24 = decode_wen4_module(&src24).expect("C24 goal decode");
    let rep24b = decode_wen4_module(&src24b).expect("C24b goal decode");
    assert_eq!(rep24.all_goal_v2_bytes.len(), 1);
    assert_eq!(rep24b.all_goal_v2_bytes.len(), 1);
    assert_eq!(rep24.wall_taint, WallTaint::pure_s1());
    assert_eq!(rep24b.wall_taint, WallTaint::pure_s1());

    let f24 = &rep24.all_goal_frames[0].1;
    let f24b = &rep24b.all_goal_frames[0].1;
    assert_eq!(f24.root_id, f24b.root_id);
    assert_eq!(f24.expected_ty, f24b.expected_ty);
    assert_eq!(f24.expected_taint, f24b.expected_taint);

    // G-ATK-2 proof isolation: changing 截面/破盲/覆验 clauses leaves DGOAL\x02 bit-for-bit identical!
    let mutated_proof = src24.replace("破盲同器异温", "破盲空").replace("覆验环贯", "覆验环戾");
    let rep_mut = decode_wen4_module(&mutated_proof).expect("C24 goal with altered proof");
    assert_eq!(
        rep24.all_goal_v2_bytes[0].1,
        rep_mut.all_goal_v2_bytes[0].1,
        "DGOAL v2 must ignore StageOpen proof witnesses"
    );

    // S2-parked StageOpen (`隶验`) reflects `WallTaint::s2()` in GoalFrameV2
    let s2_src = "立定域曰器，具储、耗皆属自然数。\n\
                  立开维曰试开，隶验，由器开维至热器域，唯于可感支增温，截面恒保，破盲同器异温，覆验环戾。";
    let rep_s2 = decode_wen4_module(s2_src).expect("S2 StageOpen goal decode");
    assert_eq!(rep_s2.wall_taint, WallTaint::s2());
    let g_s2 = decode_goal_v2(&rep_s2.all_goal_v2_bytes[0].1, &mut budget).unwrap();
    assert!(g_s2.expected_taint.has_s2);
    assert!(!g_s2.expected_taint.is_pure_s1());
}

#[test]
fn c19_general_composite_diff_dgoal_v2_and_tamper() {
    let orig = read_corpus("19_general_composite_diff_chain.wen4");
    let rep = decode_wen4_module(&orig).expect("19_general_composite_diff_chain.wen4 must decode");
    assert_eq!(rep.all_goal_v2_bytes.len(), 4);
    assert_eq!(
        rep.track_classification,
        SemanticTrackClassification::TrackALogical {
            wall_taint: WallTaint::pure_s1(),
            allows_lean_0ax_export: true,
        }
    );
    let mut budget = KernelBudget::default();
    for (name, bytes) in &rep.all_goal_v2_bytes {
        let frame = decode_goal_v2(bytes, &mut budget)
            .unwrap_or_else(|e| panic!("failed to decode {}: {:?}", name, e));
        assert!(frame.expected_taint.is_pure_s1());
    }

    // Mutating any derivative coefficient changes `"DGOAL\x02"` root digest (G-ATK-1 tamper sensitivity)
    let mut_src = orig.replace("十乘甲", "九乘甲");
    let mut_rep = decode_wen4_module(&mut_src).unwrap();
    assert_ne!(
        rep.all_goal_v2_bytes[2].1,
        mut_rep.all_goal_v2_bytes[2].1,
        "mutating chain-rule RHS must alter DGOAL v2 bytes"
    );

    // Domain guard fails closed even inside goal scanner
    assert_eq!(
        decode_wen4_module("立律曰禁：凡甲属自然数，以甲导取对零同零。证：合证禁。毕。")
            .unwrap_err()
            .code,
        "E-WEN4-DIFF-DOMAIN-GUARD"
    );
}

#[test]
fn corpus_c25_and_c26_dep_tactics_dgoal_v2() {
    let mut budget = KernelBudget::default();
    let s25 = read_corpus("25_dep_tactics_list_tree_induction.wen4");
    let r25 = decode_wen4_module(&s25).expect("C25 goal decode");
    assert_eq!(r25.all_goal_v2_bytes.len(), 5);
    assert_eq!(
        r25.track_classification,
        SemanticTrackClassification::TrackALogical {
            wall_taint: WallTaint::pure_s1(),
            allows_lean_0ax_export: true,
        }
    );
    for (name, bytes) in &r25.all_goal_v2_bytes {
        let f = decode_goal_v2(bytes, &mut budget).unwrap();
        assert!(f.expected_taint.is_pure_s1(), "C25::{} must be pure S1", name);
    }
    // G-ATK-2 proof isolation: gutting proof body must preserve `"DGOAL\x02"` identically
    let mut_proof_25 = s25.replace(
        "由左归，易「镜树于「镜树于左」」为「左」，由右归，易「镜树于「镜树于右」」为「右」，得自同",
        "得自同",
    );
    let r25_mut = decode_wen4_module(&mut_proof_25).expect("C25 goal ignores proof body");
    assert_eq!(r25.all_goal_v2_bytes, r25_mut.all_goal_v2_bytes);

    let s26 = read_corpus("26_dep_tactics_logic_cut_cases.wen4");
    let r26 = decode_wen4_module(&s26).expect("C26 goal decode");
    assert_eq!(r26.all_goal_v2_bytes.len(), 7);
    for (name, bytes) in &r26.all_goal_v2_bytes {
        let f = decode_goal_v2(bytes, &mut budget).unwrap();
        assert!(f.expected_taint.is_pure_s1(), "C26::{} must be pure S1", name);
    }
}

// ---------------------------------------------------------------------------------------------
// Line C Steps 4–5: cross-file `引`, `module_loader`, C27–C30 and the import fail-closed probes.
// The proof-side half (DCERT parity, `verify_dcert_v2`, Lean 0-axiom) lives in
// `daoli-wen4-elab/tests/corpus_tests.rs`; this crate never depends on the elaborator.
// ---------------------------------------------------------------------------------------------

use daoli_wen4_goal::{decode_wen4_module_with_resolver, MapModuleResolver, NoopModuleResolver};

const WENLI_LIB: &str = "理数基库";

fn read_wen_lib(name: &str) -> String {
    let p = wen_root().join("lib").join(format!("{name}.wen4"));
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e))
}

fn wenli_resolver() -> MapModuleResolver {
    MapModuleResolver::new().with_module(WENLI_LIB, read_wen_lib(WENLI_LIB))
}

const DIAMOND_BASE: &str = "立律曰基正和：凡甲、乙属有理，若零严不及甲且零严不及乙则零严不及甲益乙。\n\
                            证：算得零严不及甲益乙。毕。";
const DIAMOND_LEFT: &str = "引基库。\n立律曰左正倍：凡甲属有理，若零严不及甲则零严不及二乘甲。\n\
                            证：算得零严不及二乘甲。毕。";
const DIAMOND_RIGHT: &str = "引「基库」。\n立律曰右整进：凡甲、乙属整数，若甲严不及乙则甲益一不逾乙。\n\
                             证：算得甲益一不逾乙。毕。";
const DIAMOND_ROOT: &str = "引左库。\n引「右库」。\n\
                            立律曰根用基：凡丙、丁属有理，若零严不及丙且零严不及丁则零严不及丙益丁。\n\
                            证：由基正和。毕。\n\
                            立律曰根用左：凡丙属有理，若零严不及丙则零严不及二乘丙。\n\
                            证：由左正倍得零严不及二乘丙。毕。\n\
                            立律曰根用右：凡丙、丁属整数，若丙严不及丁则丙益一不逾丁。\n\
                            证：由右整进得丙益一不逾丁。毕。";

fn diamond_resolver() -> MapModuleResolver {
    MapModuleResolver::new()
        .with_module("基库", DIAMOND_BASE)
        .with_module("左库", DIAMOND_LEFT)
        .with_module("右库", DIAMOND_RIGHT)
}

#[test]
fn module_loader_self_contained_sha256_and_resolution_consistency() {
    use daoli_kernel_v2::Sha256;
    use daoli_wen4_goal::module_loader::{
        check_import_taint, dedup_imports, load_import_closure, ImportError, ModuleResolver,
        E_IMPORT_CYCLE, E_IMPORT_NOT_FOUND, E_IMPORT_TAINT_LEAK,
    };

    let here = include_str!("../src/module_loader.rs");
    let digest = Sha256::digest(here.as_bytes());
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex, "e364c4787d95a91e2e2a1078eb1ff5327f81868f68498a77df144fd44f27ab92",
        "module_loader.rs SHA-256 changed; update pinned digest intentionally after review"
    );
    assert!(here.contains("#![forbid(unsafe_code)]"));
    assert!(!here.contains("HashMap") && !here.contains("f32") && !here.contains("f64"));

    // Self-contained module-resolution consistency checks (zero cross-crate filesystem coupling).
    assert_eq!(
        dedup_imports(vec![
            String::from("乙"),
            String::from("甲"),
            String::from("乙"),
            String::from("丙"),
        ]),
        vec![String::from("乙"), String::from("甲"), String::from("丙")]
    );

    let resolver = diamond_resolver();
    let root_imports = vec![String::from("左库"), String::from("右库"), String::from("左库")];
    let load_once = || {
        load_import_closure(&root_imports, &resolver, |name, src| -> Result<(usize, Vec<String>), ImportError> {
            let mut deps = Vec::new();
            for line in src.lines() {
                if let Some(m) = daoli_wen4_goal::lex::parse_import_sentence(line.trim_end_matches('。')) {
                    deps.push(m);
                }
            }
            Ok((name.len(), deps))
        })
    };
    let run1 = load_once().expect("diamond closure succeeds");
    let run2 = load_once().expect("diamond closure deterministic");
    let names1: Vec<&str> = run1.iter().map(|m| m.name.as_str()).collect();
    let names2: Vec<&str> = run2.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(names1, vec!["基库", "左库", "右库"]);
    assert_eq!(names1, names2);
    assert_eq!(resolver.resolve("基库"), Some(DIAMOND_BASE));

    let missing_err = load_import_closure(
        &[String::from("不存在")],
        &NoopModuleResolver,
        |_, _| -> Result<((), Vec<String>), ImportError> { Ok(((), Vec::new())) },
    )
    .unwrap_err();
    assert_eq!(missing_err.code, E_IMPORT_NOT_FOUND);

    let cyc_resolver = MapModuleResolver::new()
        .with_module("甲", "引乙。")
        .with_module("乙", "引甲。");
    let cyc_err = load_import_closure(
        &[String::from("甲")],
        &cyc_resolver,
        |_, src| -> Result<((), Vec<String>), ImportError> {
            let deps = src
                .lines()
                .filter_map(|l| daoli_wen4_goal::lex::parse_import_sentence(l.trim_end_matches('。')))
                .collect();
            Ok(((), deps))
        },
    )
    .unwrap_err();
    assert_eq!(cyc_err.code, E_IMPORT_CYCLE);

    let leak_err = check_import_taint(
        "纯理根",
        WallTaint::pure_s1(),
        true,
        &[(String::from("验库"), WallTaint::s2())],
    )
    .unwrap_err();
    assert_eq!(leak_err.code, E_IMPORT_TAINT_LEAK);
}

#[test]
fn corpus_c27_to_c30_decode_dgoal_v2() {
    for (file, n) in [
        ("27_signed_rat_diff_quotient.wen4", 13usize),
        ("28_farkas_linear_ineq_certs.wen4", 13),
    ] {
        let rep = decode_wen4_module(&read_corpus(file))
            .unwrap_or_else(|e| panic!("{file}: {} ({})", e.code, e.detail));
        assert_eq!(rep.all_goal_v2_bytes.len(), n, "{file}");
        assert!(rep.wall_taint.is_pure_s1(), "{file}");
        assert!(rep.imported_modules.is_empty(), "{file}");
        for (name, frame) in &rep.all_goal_frames {
            assert!(frame.expected_taint.is_pure_s1(), "{file}::{name}");
        }
        for (name, bytes) in &rep.all_goal_v2_bytes {
            assert!(bytes.starts_with(DGOAL_V2_MAGIC), "{file}::{name}");
            let mut b = KernelBudget::default();
            decode_goal_v2(bytes, &mut b).unwrap_or_else(|e| panic!("{file}::{name}: {e:?}"));
        }
    }

    // The library itself is a pure 理 module of nine theorems.
    let lib = decode_wen4_module(&read_wen_lib(WENLI_LIB)).unwrap();
    assert_eq!(lib.all_goal_v2_bytes.len(), 9);
    assert!(lib.wall_taint.is_pure_s1());

    // C29 emits only its own seven theorems; the library's nine are loaded, not re-emitted.
    let c29 = read_corpus("29_cross_file_import_wenli_lib.wen4");
    let rep = decode_wen4_module_with_resolver(&c29, &wenli_resolver()).unwrap();
    assert_eq!(rep.imported_modules, vec![WENLI_LIB.to_string()]);
    assert_eq!(rep.all_goal_v2_bytes.len(), 7);
    assert!(rep.wall_taint.is_pure_s1());
    assert!(rep.all_goal_frames.iter().all(|(_, f)| f.root_id >= 200));
    // Root frames come after every library declaration: the library's own ids are all smaller.
    let lib_max = lib.all_goal_frames.iter().map(|(_, f)| f.root_id).max().unwrap();
    assert!(rep.all_goal_frames.iter().all(|(_, f)| f.root_id > lib_max));
    // Deterministic: a second decode is byte-identical.
    let again = decode_wen4_module_with_resolver(&c29, &wenli_resolver()).unwrap();
    assert_eq!(rep.all_goal_v2_bytes, again.all_goal_v2_bytes);

    // C30 (setoid 易 along 整数/有理 equations — under casts, 立定曰 functions, recursions,
    // 导, 或, 有, 凡 — and 非 by citation): twenty-two root theorems.
    let c30 = read_corpus("30_cross_file_setoid_rewrite_and_negation.wen4");
    let rep30 = decode_wen4_module_with_resolver(&c30, &wenli_resolver()).unwrap();
    assert_eq!(rep30.imported_modules, vec![WENLI_LIB.to_string()]);
    assert_eq!(rep30.all_goal_v2_bytes.len(), 22);
    assert!(rep30.wall_taint.is_pure_s1());
    assert!(rep30.all_goal_frames.iter().all(|(_, f)| f.root_id > lib_max));
    assert_eq!(decode_wen4_module(&c30).unwrap_err().code, "E-WEN4-IMPORT-NOT-FOUND");
}

#[test]
fn import_diamond_loads_base_once_in_topological_order() {
    let rep = decode_wen4_module_with_resolver(DIAMOND_ROOT, &diamond_resolver()).unwrap();
    assert_eq!(rep.imported_modules, vec!["基库", "左库", "右库"]);
    assert_eq!(rep.all_goal_v2_bytes.len(), 3);
    let names: Vec<&str> = rep.all_goal_frames.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(names, vec!["根用基", "根用左", "根用右"]);
    // Base, Left, Right each own exactly one theorem id (200, 201, 202): Base is never reloaded.
    let ids: Vec<u32> = rep.all_goal_frames.iter().map(|(_, f)| f.root_id).collect();
    assert_eq!(ids, vec![203, 204, 205]);

    // Import order is source order: swapping the root's two `引` swaps Left and Right only.
    let swapped = DIAMOND_ROOT.replacen("引左库。\n引「右库」。", "引「右库」。\n引左库。", 1);
    let rep2 = decode_wen4_module_with_resolver(&swapped, &diamond_resolver()).unwrap();
    assert_eq!(rep2.imported_modules, vec!["基库", "右库", "左库"]);

    // A duplicated `引` is loaded once.
    let dup = format!("引左库。\n{DIAMOND_ROOT}");
    let rep3 = decode_wen4_module_with_resolver(&dup, &diamond_resolver()).unwrap();
    assert_eq!(rep3.imported_modules, rep.imported_modules);
    assert_eq!(rep3.all_goal_v2_bytes, rep.all_goal_v2_bytes);
}

#[test]
fn import_probes_fail_closed_in_goal() {
    // Probe 1: literal zero denominators.
    for bad in [
        "立律曰零母失：零分之三同零。\n证：算得零分之三同零。毕。",
        "立律曰零母失二：凡甲属有理，甲益零分之一同甲。\n证：算得甲益零分之一同甲。毕。",
    ] {
        assert_eq!(decode_wen4_module(bad).unwrap_err().code, "E-WEN4-DIFF-ZERO-DENOM", "{bad}");
    }

    // Probe 7: missing imports.
    let missing = "引无此库。\n立律曰整零：凡甲属整数，甲益零同甲。\n证：算得甲益零同甲。毕。";
    assert_eq!(decode_wen4_module(missing).unwrap_err().code, "E-WEN4-IMPORT-NOT-FOUND");
    assert_eq!(
        decode_wen4_module_with_resolver(missing, &wenli_resolver()).unwrap_err().code,
        "E-WEN4-IMPORT-NOT-FOUND"
    );
    let c29 = read_corpus("29_cross_file_import_wenli_lib.wen4");
    let err = decode_wen4_module(&c29).unwrap_err();
    assert_eq!(err.code, "E-WEN4-IMPORT-NOT-FOUND");
    assert!(err.detail.contains(WENLI_LIB), "{}", err.detail);
    assert_eq!(
        decode_wen4_module_with_resolver(&c29, &NoopModuleResolver).unwrap_err().code,
        "E-WEN4-IMPORT-NOT-FOUND"
    );
    // A transitive dependency that is missing fails the same way.
    let partial = MapModuleResolver::new().with_module("左库", DIAMOND_LEFT);
    let err = decode_wen4_module_with_resolver("引左库。", &partial).unwrap_err();
    assert_eq!(err.code, "E-WEN4-IMPORT-NOT-FOUND");
    assert!(err.detail.contains("基库"), "{}", err.detail);

    // Probe 8: cycles (`甲 -> 乙 -> 甲`, and a self-import).
    let cyc = MapModuleResolver::new()
        .with_module("甲", "引乙。\n立律曰甲律：凡甲属整数，甲益零同甲。\n证：算得甲益零同甲。毕。")
        .with_module("乙", "引甲。")
        .with_module("丙", "引丙。");
    let err = decode_wen4_module_with_resolver("引甲。", &cyc).unwrap_err();
    assert_eq!(err.code, "E-WEN4-IMPORT-CYCLE");
    assert!(err.detail.contains("甲 → 乙 → 甲"), "{}", err.detail);
    assert_eq!(
        decode_wen4_module_with_resolver("引丙。", &cyc).unwrap_err().code,
        "E-WEN4-IMPORT-CYCLE"
    );

    // Probe 9: wall-taint firewall.
    let tainted = MapModuleResolver::new()
        .with_module("闻库", "闻曰「或言此数恒正」，隶闻，附于传闻贴片。")
        .with_module("验库", "立纪年曰今岁，隶验，史源为田野记录。")
        .with_module("愿库", "愿曰「当护生民」，隶愿，独不推义。")
        .with_module("转库", "引闻库。\n闻曰「转述之言」，隶闻，附于传闻贴片。");
    let pure_thm = "立律曰整零：凡甲属整数，甲益零同甲。\n证：算得甲益零同甲。毕。";
    for dep in ["闻库", "验库", "愿库", "转库"] {
        // Pure 理 root with a theorem, and a pure root with no theorem at all.
        for root in [format!("引{dep}。\n{pure_thm}"), format!("引「{dep}」。")] {
            let err = decode_wen4_module_with_resolver(&root, &tainted).unwrap_err();
            assert_eq!(err.code, "E-WEN4-IMPORT-TAINT-LEAK", "{root}: {}", err.detail);
        }
    }
    // A pure library importing a tainted module leaks even when the root is tainted itself.
    let laundering = MapModuleResolver::new()
        .with_module("闻库", "闻曰「或言此数恒正」，隶闻，附于传闻贴片。")
        .with_module("净库", format!("引闻库。\n{pure_thm}"));
    let root = "引净库。\n闻曰「根亦闻之」，隶闻，附于传闻贴片。";
    assert_eq!(
        decode_wen4_module_with_resolver(root, &laundering).unwrap_err().code,
        "E-WEN4-IMPORT-TAINT-LEAK"
    );
    // A root that declares the same wall itself and states no pure 理 theorem may import it,
    // and carries the joined taint; with a pure theorem beside it, it leaks again.
    let honest = "引闻库。\n闻曰「复闻之」，隶闻，附于传闻贴片。";
    let rep = decode_wen4_module_with_resolver(honest, &tainted).unwrap();
    assert!(rep.wall_taint.has_u && !rep.wall_taint.is_pure_s1());
    assert_eq!(rep.imported_modules, vec!["闻库"]);
    assert_eq!(
        decode_wen4_module_with_resolver(&format!("{honest}\n{pure_thm}"), &tainted)
            .unwrap_err()
            .code,
        "E-WEN4-IMPORT-TAINT-LEAK"
    );
    // A different wall is not covered by the importer's own: 闻 does not license 验.
    assert_eq!(
        decode_wen4_module_with_resolver("引验库。\n闻曰「复闻之」，隶闻，附于传闻贴片。", &tainted)
            .unwrap_err()
            .code,
        "E-WEN4-IMPORT-TAINT-LEAK"
    );

    // `引` must be a bare or quoted CJK name; other `引…` sentences keep their old meaning.
    assert_eq!(
        daoli_wen4_goal::lex::parse_import_sentence("引「理数基库」"),
        Some(String::from("理数基库"))
    );
    assert_eq!(daoli_wen4_goal::lex::parse_import_sentence("引甲，乙"), None);
    assert_eq!(daoli_wen4_goal::lex::parse_import_sentence("引"), None);
}
