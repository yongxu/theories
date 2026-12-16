//! Native `daoli-kernel-v2` `"DGOAL\x02"` test suite for `daoli-wen4-goal`:
//! zero-forbidden-dependency gate, all 16 `wen4_corpus/*.wen4` files, `G-ATK-1..7` tamper
//! & hygiene rejections, and all 15 M3 pure-bracketless modules (`wen4-li`, `wen4-meta`, `wen4-seed-spec`).

use std::path::PathBuf;

use daoli_kernel_v2::{
    decode_goal_v2, encode_dcert_v2, verify_dcert_v2, CertBundleV2, DeclInputV2, KernelBudget,
    Level, PrecondExpr, PrecondHeader, RoleSlot, Term, WallTaint, DGOAL_V2_MAGIC,
};
use daoli_wen4_goal::{
    decode_wen4_module, encode_wen4_goal_v2, SemanticTrackClassification,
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

fn erase_precond_names(e: &PrecondExpr) -> String {
    match e {
        PrecondExpr::Top => String::from("Top"),
        PrecondExpr::DomainSub { .. } => String::from("DomainSub"),
        PrecondExpr::HorizonClosed { .. } => String::from("HorizonClosed"),
        PrecondExpr::ScaleLeq { .. } => String::from("ScaleLeq"),
        PrecondExpr::SurgicalIso { .. } => String::from("SurgicalIso"),
        PrecondExpr::CoverGlued { .. } => String::from("CoverGlued"),
        PrecondExpr::YuanPermitted { .. } => String::from("YuanPermitted"),
        PrecondExpr::AnalogyPreserved {
            preserved, dropped, ..
        } => format!("AnalogyPreserved({},{})", preserved.len(), dropped.len()),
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
        ("05_wall4_lift_clean.wen4", 1),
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

    let c05 = decode_wen4_module(&read_corpus("05_wall4_lift_clean.wen4")).unwrap();
    assert_eq!(c05.universe_header.quote_seams.len(), 1);
    assert_eq!(
        (
            c05.universe_header.quote_seams[0].meta_rank,
            c05.universe_header.quote_seams[0].object_rank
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

    let rep14 = decode_wen4_module(&read_corpus("14_stoch_mix_tensor_vs_coupled.wen4")).unwrap();
    assert_eq!(rep14.wall_taint, WallTaint::pure_s1());
    assert!(rep14.goal_v2_bytes.is_some());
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

#[test]
fn m3_all_15_pure_bracketless_modules_decode_dgoal_v2() {
    let dirs = ["wen4-li", "wen4-meta", "wen4-seed-spec"];
    let mut total_files = 0usize;
    let mut total_theorems = 0usize;
    let mut wall4_meta_files = 0usize;
    let mut budget = KernelBudget::default();

    for dir in dirs {
        let p = wen_root().join(dir);
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&p)
            .unwrap()
            .filter_map(|e| e.ok().map(|x| x.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("wen4"))
            .collect();
        entries.sort();
        for file in entries {
            let src = std::fs::read_to_string(&file).unwrap();
            let rep = decode_wen4_module(&src)
                .unwrap_or_else(|e| panic!("M3 {} failed: {} ({})", file.display(), e.code, e.detail));
            assert!(!rep.all_goal_v2_bytes.is_empty(), "{} has no theorems", file.display());
            if dir == "wen4-meta" {
                assert_eq!(rep.universe_header.quote_seams.len(), 1, "{}", file.display());
                assert_eq!(rep.universe_header.quote_seams[0].meta_rank, 2);
                assert_eq!(rep.universe_header.quote_seams[0].object_rank, 1);
                wall4_meta_files += 1;
            }
            for (_, bytes) in &rep.all_goal_v2_bytes {
                assert_eq!(&bytes[..6], DGOAL_V2_MAGIC);
                let frame = decode_goal_v2(bytes, &mut budget).unwrap();
                assert!(frame.expected_taint.is_pure_s1());
            }
            // P-NO-LOSSY: No two distinct theorems in the same M3 file may collapse to identical frames!
            for i in 0..rep.all_goal_v2_bytes.len() {
                for j in (i + 1)..rep.all_goal_v2_bytes.len() {
                    let fi = decode_goal_v2(&rep.all_goal_v2_bytes[i].1, &mut budget).unwrap();
                    let fj = decode_goal_v2(&rep.all_goal_v2_bytes[j].1, &mut budget).unwrap();
                    assert_ne!(
                        (&fi.expected_ty, &fi.expected_precond),
                        (&fj.expected_ty, &fj.expected_precond),
                        "M3 {} theorems '{}' and '{}' collapsed to identical goal frames",
                        file.display(),
                        rep.all_goal_v2_bytes[i].0,
                        rep.all_goal_v2_bytes[j].0
                    );
                }
            }
            total_files += 1;
            total_theorems += rep.all_goal_v2_bytes.len();
        }
    }
    assert_eq!(total_files, 15);
    assert_eq!(wall4_meta_files, 6);
    assert_eq!(total_theorems, 155);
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

    // G-ATK-1 on M3 module (`wen4-li/文理子蕴.wen4`): mutating any word in goal changes DGOAL; mutating proof does not!
    let m3_src = std::fs::read_to_string(wen_root().join("wen4-li").join("文理子蕴.wen4")).unwrap();
    let m3_mut_goal = m3_src.replace("宏子连贯当且仅当子蕴无裂", "宏子连贯当且仅当子蕴有裂");
    assert_ne!(m3_src, m3_mut_goal);
    let orig_rep = decode_wen4_module(&m3_src).unwrap();
    let mut_rep = decode_wen4_module(&m3_mut_goal).unwrap();
    let orig_g = &orig_rep.all_goal_v2_bytes.iter().find(|(n, _)| n == "子蕴精确对偶主律").unwrap().1;
    let mut_g = &mut_rep.all_goal_v2_bytes.iter().find(|(n, _)| n == "子蕴精确对偶主律").unwrap().1;
    assert_ne!(orig_g, mut_g, "G-ATK-1: M3 goal mutation must change DGOAL v2");
}

#[test]
fn corpus_c16_to_c20_syntax_combinators_focus_stack_and_decl09_metaphor_yu() {
    let mut budget = KernelBudget::default();

    // C19: `所` + `者` pure S1 DGOAL\x02
    let rep16 = decode_wen4_module(&read_corpus("19_syntax_suo_zhe_combinators.wen4"))
        .expect("C19 DGOAL v2 decode");
    assert_eq!(rep16.wall_taint, WallTaint::pure_s1());
    assert_eq!(rep16.all_goal_v2_bytes.len(), 1);
    assert_eq!(&rep16.all_goal_v2_bytes[0].1[..6], DGOAL_V2_MAGIC);
    let f16 = decode_goal_v2(&rep16.all_goal_v2_bytes[0].1, &mut budget).unwrap();
    assert!(f16.expected_taint.is_pure_s1());

    // C20: `使/令` + `以` mediator closure DGOAL report
    let rep17 = decode_wen4_module(&read_corpus("20_syntax_shi_causative_yi_mediator.wen4"))
        .expect("C20 decode");
    assert_eq!(rep17.open_operators.len(), 1);

    // C21: `I × 临` FocusStack unique top -> 退临 rollback -> tied top `E-WEN4-ELLIPSIS-AMBIG`
    let rep18 = decode_wen4_module(&read_corpus("21_focus_stack_qi_ellipsis_and_ambig.wen4"))
        .expect("C21 probe decode");
    assert_eq!(rep18.lin_sandbox_rollbacks, 1);
    assert_eq!(rep18.focus_outcomes.len(), 3);
    assert_eq!(rep18.focus_outcomes[0].resolved_name.as_deref(), Some("甲炉"));
    assert_eq!(rep18.focus_outcomes[0].error_code, None);
    assert_eq!(
        rep18.focus_outcomes[1].error_code,
        Some("E-WEN4-ELLIPSIS-AMBIG")
    );
    assert_eq!(
        rep18.focus_outcomes[2].error_code,
        Some("E-WEN4-ELLIPSIS-AMBIG")
    );

    // Strict fail-closed `E-WEN4-ELLIPSIS-AMBIG` when zero-ellipsis or tied FocusStack appears in a theorem
    let tied_ellipsis_thm = "立定域曰炉灶，具炭储、火温皆属自然数。\n\
                             令乙炉属炉灶、丙炉属炉灶。\n\
                             立律曰零省歧义：零省之炭储逾零。\n\
                             证：由乙炉之炭储逾零，得零省之炭储逾零。毕。";
    assert_eq!(
        decode_wen4_module(tied_ellipsis_thm).unwrap_err().code,
        "E-WEN4-ELLIPSIS-AMBIG"
    );

    // C22 & C22b: DECL-09 `立喻曰`, chained composition (`preserved` intersects, `dropped` unions), and α-invariance
    let rep19 = decode_wen4_module(&read_corpus("22_metaphor_yu_fidelity_and_overreach.wen4"))
        .expect("C22 decode");
    let rep19b = decode_wen4_module(&read_corpus("22b_metaphor_yu_alpha_isomorph.wen4"))
        .expect("C22b decode");
    assert_eq!(rep19.analogy_bridges.len(), 3);
    assert_eq!(rep19b.analogy_bridges.len(), 3);
    assert_eq!(rep19.analogy_bridges[2].preserved.len(), 1);
    assert_eq!(rep19.analogy_bridges[2].dropped.len(), 3);
    assert_eq!(
        rep19.analogy_outcomes.iter().map(|o| (o.is_preserved, o.error_code)).collect::<Vec<_>>(),
        vec![
            (true, None),
            (false, Some("E-YU-OUT-OF-FIDELITY")),
            (false, Some("E-YU-UNAUDITED-DIM")),
        ]
    );
    assert_eq!(
        rep19.analogy_outcomes.iter().map(|o| (o.is_preserved, o.error_code)).collect::<Vec<_>>(),
        rep19b.analogy_outcomes.iter().map(|o| (o.is_preserved, o.error_code)).collect::<Vec<_>>(),
        "C19 and C19b analogy outcomes must be 100% α-invariant"
    );
    assert_eq!(
        erase_precond_names(&rep19.goal_frame.as_ref().unwrap().expected_precond.expr),
        erase_precond_names(&rep19b.goal_frame.as_ref().unwrap().expected_precond.expr),
        "C19 and C19b PrecondExpr trees must be 100% α-isomorphic"
    );

    // Fail-closed `E-YU-OUT-OF-FIDELITY` on positive overreach theorem without refutation
    let overreach_src = "立定域曰甲域，具甲维、乙维皆属自然数。\n\
                         立定域曰乙域，具甲维、乙维皆属自然数。\n\
                         立定曰甲保账，属甲域之维集，含甲维。\n\
                         立定曰甲舍账，属甲域之维集，含乙维。\n\
                         立喻曰喻一，自甲域拟乙域，保甲保账，舍甲舍账。\n\
                         立律曰强推舍维：依喻一移推甲域之乙维至乙域。\n\
                         证：由乙维，得移推归定。毕。";
    assert_eq!(
        decode_wen4_module(overreach_src).unwrap_err().code,
        "E-YU-OUT-OF-FIDELITY"
    );

    // C23: Full syntax combinators + DECL-09 `喻` classical fusion
    let rep20 = decode_wen4_module(&read_corpus("23_syntax_metaphor_classical_fusion.wen4"))
        .expect("C23 decode");
    assert_eq!(rep20.wall_taint, WallTaint::pure_s1());
    assert_eq!(rep20.analogy_bridges.len(), 1);
    assert_eq!(rep20.focus_outcomes.len(), 1);
    assert_eq!(rep20.focus_outcomes[0].resolved_name.as_deref(), Some("东宇"));
    assert_eq!(rep20.all_goal_v2_bytes.len(), 1);

    // G-ATK-1 tamper check on C23: mutating goal clause changes DGOAL v2
    let c20 = read_corpus("23_syntax_metaphor_classical_fusion.wen4");
    let c20_mut = c20.replace("均载分力落于工宇保账", "基稳承重落于工宇保账");
    assert_ne!(c20, c20_mut);
    assert_ne!(
        encode_wen4_goal_v2(&c20).unwrap(),
        encode_wen4_goal_v2(&c20_mut).unwrap(),
        "G-ATK-1: C20 goal mutation must change DGOAL v2"
    );
}
