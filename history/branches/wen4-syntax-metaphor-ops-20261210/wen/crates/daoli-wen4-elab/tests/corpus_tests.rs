//! Comprehensive integration test suite covering ALL 16 Wen 4.0 corpus files
//! (`01`..`15` + `13b`), four-wall isolation, halting promotion, F3/F5 exact arithmetic,
//! α-renaming invariance, G-ATK tamper resistance, and pure `理 [S1]` Lean 4 export.

use std::fs;
use std::path::PathBuf;

use daoli_kernel_v2::{
    export_v2_to_lean4, verify_dcert_v2, verify_dcert_v2_against_goal, DeclInputV2, GoalFrameV2,
    KernelBudget, PrecondExpr, PrecondHeader, Term, Totality, WallTaint, DCERT_V2_MAGIC,
    DGOAL_V2_MAGIC,
};
use daoli_wen4_elab::{
    elaborate_wen4_module, run_exec_stmts_with_fuel, EpistemicVerdict, ExecRunResult, ProofStep,
};

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/wen4_corpus")
}

fn load_corpus(filename: &str) -> String {
    let path = corpus_dir().join(filename);
    fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e))
}

fn assert_pure_s1_verified_and_exported(filename: &str, min_theorems: usize) {
    let src = load_corpus(filename);
    // Independent goal decode via `daoli-wen4-goal` (strips proof bodies via `SkipProofBody`,
    // zero dependency on `daoli-wen4-elab`).
    let goal_rep = daoli_wen4_goal::decode_wen4_module(&src)
        .unwrap_or_else(|e| panic!("{} daoli-wen4-goal failed: {} ({})", filename, e.code, e.detail));
    let report = elaborate_wen4_module(&src)
        .unwrap_or_else(|e| panic!("{} failed elaboration: {}", filename, e));
    assert!(
        report.theorems.len() >= min_theorems,
        "{}: expected at least {} verified theorems, got {}",
        filename,
        min_theorems,
        report.theorems.len()
    );
    assert_eq!(
        goal_rep.all_goal_v2_bytes.len(),
        report.theorems.len(),
        "{}: goal count mismatch between daoli-wen4-goal and daoli-wen4-elab",
        filename
    );
    for (idx, thm) in report.theorems.iter().enumerate() {
        let (goal_name, indep_goal_bytes) = &goal_rep.all_goal_v2_bytes[idx];
        let (_, indep_goal_frame) = &goal_rep.all_goal_frames[idx];
        assert_eq!(goal_name, &thm.name);
        assert_eq!(&thm.dcert_v2_bytes[..6], DCERT_V2_MAGIC);
        assert_eq!(&indep_goal_bytes[..6], DGOAL_V2_MAGIC);
        assert!(
            thm.wall_taint.is_pure_s1(),
            "{}::{} must be pure S1, got {:?}",
            filename,
            thm.name,
            thm.wall_taint
        );

        // TRUE INDEPENDENT CROSS-CRATE VERIFICATION:
        // `daoli-wen4-elab` `"DCERT\x02"` verified directly against `daoli-wen4-goal` `"DGOAL\x02"`!
        let mut b1 = KernelBudget::default();
        let v1 = verify_dcert_v2(&thm.dcert_v2_bytes, indep_goal_bytes, &mut b1)
            .unwrap_or_else(|e| {
                panic!(
                    "{}::{} cross-crate verify_dcert_v2(elab, goal) failed: {:?}",
                    filename, thm.name, e
                )
            });
        let mut b2 = KernelBudget::default();
        let _v2 = verify_dcert_v2_against_goal(&thm.dcert_v2_bytes, indep_goal_frame, &mut b2)
            .unwrap_or_else(|e| {
                panic!(
                    "{}::{} cross-crate verify_dcert_v2_against_goal failed: {:?}",
                    filename, thm.name, e
                )
            });

        // Native zero-rewrite `daoli_kernel_v2::export_v2_to_lean4` output!
        let lean = thm
            .lean4_source
            .as_ref()
            .unwrap_or_else(|| panic!("{}::{} missing pure S1 Lean 4 export", filename, thm.name));
        assert!(lean.contains("import Init"));
        assert!(!lean.contains("\naxiom "));
        assert!(!lean.contains("sorry"));

        let mut b3 = KernelBudget::default();
        let lean_direct = export_v2_to_lean4(&v1.env, v1.root_id, &mut b3)
            .expect("direct export_v2_to_lean4 must succeed");
        assert_eq!(lean, &lean_direct);
    }
}

#[test]
fn c01_vessel_retentive_safe() {
    assert_pure_s1_verified_and_exported("01_vessel_retentive_safe.wen4", 1);
    let rep = elaborate_wen4_module(&load_corpus("01_vessel_retentive_safe.wen4")).unwrap();
    assert!(matches!(
        rep.theorems[0].proof_steps.first(),
        Some(ProofStep::Induction { .. })
    ));
}

#[test]
fn c02_vessel_unfed_exhausts() {
    assert_pure_s1_verified_and_exported("02_vessel_unfed_exhausts.wen4", 1);
    let rep = elaborate_wen4_module(&load_corpus("02_vessel_unfed_exhausts.wen4")).unwrap();
    assert!(rep.theorems[0]
        .proof_steps
        .iter()
        .any(|s| matches!(s, ProofStep::LocalLet { .. })));
    assert!(rep.theorems[0]
        .proof_steps
        .iter()
        .any(|s| matches!(s, ProofStep::Induction { .. })));
}

#[test]
fn c03_first_iso_gui_qi_shu() {
    assert_pure_s1_verified_and_exported("03_first_iso_gui_qi_shu.wen4", 2);
    let rep = elaborate_wen4_module(&load_corpus("03_first_iso_gui_qi_shu.wen4")).unwrap();
    // Shared 30-line universe header assigns Level::Param(0..3) and Leq(0, 1)
    assert_eq!(rep.universe_header.param_names.len(), 4);
    assert_eq!(rep.universe_header.level_constraints.len(), 1);
    assert!(matches!(
        rep.theorems[1].proof_steps.first(),
        Some(ProofStep::Refutation { .. })
    ));
}

#[test]
fn c04_coproduct_branch_hezheng() {
    assert_pure_s1_verified_and_exported("04_coproduct_branch_hezheng.wen4", 2);
    let rep = elaborate_wen4_module(&load_corpus("04_coproduct_branch_hezheng.wen4")).unwrap();
    assert!(matches!(
        rep.theorems[1].proof_steps.first(),
        Some(ProofStep::CaseSplit { .. })
    ));
}

#[test]
fn c05_wall4_lift_clean() {
    assert_pure_s1_verified_and_exported("05_wall4_lift_clean.wen4", 1);
    let rep = elaborate_wen4_module(&load_corpus("05_wall4_lift_clean.wen4")).unwrap();
    assert_eq!(rep.universe_header.quote_seams.len(), 1);
    let seam = &rep.universe_header.quote_seams[0];
    assert_eq!((seam.meta_rank, seam.object_rank), (2, 1));
}

#[test]
fn c06_wall4_same_stratum_refuted() {
    let err = elaborate_wen4_module(&load_corpus("06_wall4_same_stratum_refuted.wen4"))
        .expect_err("same-stratum Wall-4 self-quote MUST fail with E-WALL4-STRATA");
    assert_eq!(err.code, "E-WALL4-STRATA");
}

#[test]
fn c07_cross_wall_totality_leak() {
    let err = elaborate_wen4_module(&load_corpus("07_cross_wall_totality_leak.wen4"))
        .expect_err("citing unpromoted 立运曰 in 立律曰 MUST fail with E-TOTALITY-LEAK");
    assert_eq!(err.code, "E-TOTALITY-LEAK");
}

#[test]
fn c08_turing_gcd_subtractive() {
    let rep = elaborate_wen4_module(&load_corpus("08_turing_gcd_subtractive.wen4"))
        .expect("Track B Turing ExecDecl must register cleanly");
    assert_eq!(rep.exec_decls.len(), 1);
    assert!(rep.module_taint.has_eff);
    let exec = &rep.exec_decls[0];
    let decl = rep.env.get(exec.id).unwrap();
    assert_eq!(decl.totality, Totality::PartialExec);
    assert!(decl.taint.has_eff);

    // Exporting unpromoted `运` to Lean 4 MUST be rejected with E-EXPORT-TAINTED.
    let mut b = KernelBudget::default();
    let exp_err = export_v2_to_lean4(&rep.env, exec.id, &mut b).unwrap_err();
    assert_eq!(exp_err.code(), "E-EXPORT-TAINTED");

    // Bounded-fuel execution: gcd(12, 8) with fuel 20 -> 4; insufficient fuel 1 -> OutOfFuelQue (`缺`).
    let res_ok = run_exec_stmts_with_fuel(&exec.params, &exec.stmts, &[12, 8, 20], 200).unwrap();
    assert_eq!(res_ok, ExecRunResult::Value(4));
    let res_que = run_exec_stmts_with_fuel(&exec.params, &exec.stmts, &[12, 8, 1], 200).unwrap();
    assert_eq!(res_que, ExecRunResult::OutOfFuelQue);
}

#[test]
fn c09_ranked_exec_promote_yong() {
    assert_pure_s1_verified_and_exported("09_ranked_exec_promote_yong.wen4", 1);
    let rep = elaborate_wen4_module(&load_corpus("09_ranked_exec_promote_yong.wen4")).unwrap();
    assert_eq!(rep.exec_decls.len(), 1);
    let promoted_id = rep.exec_decls[0]
        .promoted_id
        .expect("09 must lawfully promote ExecDecl to 用 via RankProof");
    let p_decl = rep.env.get(promoted_id).unwrap();
    assert_eq!(p_decl.totality, Totality::Total);
    assert!(p_decl.taint.is_pure_s1());
    let lean = rep.theorems[0].lean4_source.as_ref().unwrap();
    assert!(lean.contains("Lawfully promoted from ExecDecl via kernel-verified RankProof"));
}

#[test]
fn c10_chronicle_changping_grain() {
    let rep = elaborate_wen4_module(&load_corpus("10_chronicle_changping_grain.wen4"))
        .expect("Track C chronicle must elaborate cleanly");
    assert_eq!(rep.commentary_sidecar.len(), 2);
    assert_eq!(rep.hearsay_notices.len(), 1);
    assert_eq!(rep.stance_decls.len(), 1);
    assert!(rep.module_taint.has_s2);
    assert!(rep.module_taint.has_u);
    assert!(rep.module_taint.has_s3);
    assert!(rep.atlas_holonomy_detected);

    // Verify `闻` and `愿` are isolated in kernel Env and refused for pure S1 Lean export.
    let (wen_id, _) = &rep.hearsay_notices[0];
    let (yuan_id, _) = &rep.stance_decls[0];
    assert!(rep.env.get(*wen_id).unwrap().taint.has_u);
    assert!(rep.env.get(*yuan_id).unwrap().taint.has_s3);
    let mut b = KernelBudget::default();
    assert_eq!(
        export_v2_to_lean4(&rep.env, *wen_id, &mut b).unwrap_err().code(),
        "E-EXPORT-TAINTED"
    );
    assert_eq!(
        export_v2_to_lean4(&rep.env, *yuan_id, &mut b).unwrap_err().code(),
        "E-EXPORT-TAINTED"
    );
}

#[test]
fn c11_narrative_cold_inn_hearth() {
    let rep = elaborate_wen4_module(&load_corpus("11_narrative_cold_inn_hearth.wen4"))
        .expect("Track C narrative with dual windows & Lin sandbox must elaborate cleanly");
    assert_eq!(rep.commentary_sidecar.len(), 1);
    assert!(rep.fiber_split_detected);
    assert_eq!(rep.lin_sandbox_rollbacks, 1);
    assert!(rep.fiber_closed_restored);
    // Commentary `辞曰「…」` must NEVER taint S1!
    assert!(!rep.module_taint.has_u);
    assert!(!rep.module_taint.has_s3);
    assert!(!rep.module_taint.has_eff);
}

#[test]
fn c12_chronicle_three_sources_holonomy() {
    let src = load_corpus("12_chronicle_three_sources_holonomy.wen4");
    let goal_rep = daoli_wen4_goal::decode_wen4_module(&src).unwrap();
    let rep = elaborate_wen4_module(&src)
        .expect("Track A + C holonomy refutation must elaborate and verify cleanly");
    assert!(rep.atlas_holonomy_detected);
    assert_eq!(rep.commentary_sidecar.len(), 1);
    assert_eq!(rep.theorems.len(), 1);
    assert_eq!(goal_rep.all_goal_v2_bytes.len(), 1);

    let thm = &rep.theorems[0];
    let (_, indep_goal_bytes) = &goal_rep.all_goal_v2_bytes[0];
    assert!(thm.wall_taint.has_s2);
    assert!(
        thm.lean4_source.is_none(),
        "S2 empirical conditional theorem must NOT export as unconditional pure S1 Lean 4"
    );

    let mut b = KernelBudget::default();
    let v = verify_dcert_v2(&thm.dcert_v2_bytes, indep_goal_bytes, &mut b)
        .expect("S2 holonomy theorem must pass independent cross-crate DGOAL v2 verification");
    assert!(v.root_taint.has_s2);
    assert_eq!(
        export_v2_to_lean4(&v.env, v.root_id, &mut b).unwrap_err().code(),
        "E-EXPORT-TAINTED"
    );
}

#[test]
fn c13_and_c13b_open_precond_five_states_and_strict_alpha_invariance() {
    let rep13 = elaborate_wen4_module(&load_corpus("13_open_precond_na_five_states.wen4"))
        .expect("C13 must elaborate cleanly");
    let rep13b = elaborate_wen4_module(&load_corpus("13b_open_precond_alpha_isomorph.wen4"))
        .expect("C13b must elaborate cleanly");

    // Both register 3 antitone-refined operators verified natively by `daoli-kernel-v2`!
    assert_eq!(rep13.open_ops.len(), 3);
    assert_eq!(rep13b.open_ops.len(), 3);
    assert_eq!(rep13.stance_decls.len(), 1);
    assert_eq!(rep13b.stance_decls.len(), 1);

    // Check exact 7 evaluation steps covering all 5 states:
    // [定, 缺(MISSING_CLOSURE_MEDIATOR), 定(after mediator), 逾(BigRat deficit), 悖(ORTHOGONAL_DOMAIN_EMPTY), 定(after bridge), 定 + S3愿警]
    assert_eq!(rep13.precond_outcomes.len(), 7);
    assert_eq!(rep13.precond_outcomes[0].physical_verdict, EpistemicVerdict::Ding);
    assert_eq!(rep13.precond_outcomes[1].physical_verdict, EpistemicVerdict::Que);
    assert_eq!(rep13.precond_outcomes[1].error_code, Some("MISSING_CLOSURE_MEDIATOR"));
    assert_eq!(rep13.precond_outcomes[2].physical_verdict, EpistemicVerdict::Ding);
    assert_eq!(rep13.precond_outcomes[3].physical_verdict, EpistemicVerdict::Yu);
    assert!(rep13.precond_outcomes[3].scale_deficit.is_some());
    assert_eq!(rep13.precond_outcomes[4].physical_verdict, EpistemicVerdict::Bei);
    assert_eq!(rep13.precond_outcomes[4].error_code, Some("ORTHOGONAL_DOMAIN_EMPTY"));
    assert_eq!(rep13.precond_outcomes[5].physical_verdict, EpistemicVerdict::Ding);
    assert_eq!(rep13.precond_outcomes[6].physical_verdict, EpistemicVerdict::Ding);
    assert!(rep13.precond_outcomes[6].has_s3_yuan_warning);

    // ANTI-CYC IRON GATE: 100% α-renaming invariance between C13 and C13b!
    assert_eq!(
        rep13.precond_slab.alpha_canonical_signature(),
        rep13b.precond_slab.alpha_canonical_signature(),
        "C13 and C13b MUST produce 100% identical α-canonical precondition verdict sequences"
    );
}

#[test]
fn c14_stoch_mix_tensor_vs_coupled() {
    assert_pure_s1_verified_and_exported("14_stoch_mix_tensor_vs_coupled.wen4", 1);
}

#[test]
fn c15_pronoun_ambiguity_probe() {
    let err = elaborate_wen4_module(&load_corpus("15_pronoun_ambiguity_probe.wen4"))
        .expect_err("dual same-domain pronoun '其' MUST fail with E-WEN4-PRONOUN-AMBIG");
    assert_eq!(err.code, "E-WEN4-PRONOUN-AMBIG");
}

#[test]
fn c16_diff_ring_leibniz_dual() {
    assert_pure_s1_verified_and_exported("16_diff_ring_leibniz_dual.wen4", 3);
}

#[test]
fn c17_f7_interval_eta_star_kl() {
    assert_pure_s1_verified_and_exported("17_f7_interval_eta_star_kl.wen4", 1);
}

#[test]
fn c18_guitu_smooth_descent_bridge() {
    let src = load_corpus("18_guitu_smooth_descent_bridge.wen4");
    let goal_rep = daoli_wen4_goal::decode_wen4_module(&src).unwrap();
    let report = elaborate_wen4_module(&src).unwrap();
    assert_eq!(report.host_bridges.len(), 1);
    assert_eq!(report.theorems.len(), 1);
    assert_eq!(goal_rep.all_goal_v2_bytes.len(), 1);

    let thm = &report.theorems[0];
    assert!(thm.wall_taint.is_pure_s1());
    assert!(thm.uses_host_analysis, "18 must mark uses_host_analysis=true");
    assert!(thm.lean4_source.is_none(), "strict import Init source must be None");
    assert_eq!(thm.lean4_export_error.as_deref(), Some("E-EXPORT-HOST-AXIOMS"));
    let analysis_src = thm
        .analysis_lean4_source
        .as_ref()
        .expect("18 must provide anchored analysis_lean4_source");
    assert!(analysis_src.contains("import Dao.Analysis.Dynamics"));
    assert!(analysis_src.contains("@Dao.Analysis.Dynamics.smoothStepDescent"));
    assert!(!analysis_src.contains("sorry"));
    let out_dir = std::env::temp_dir().join("daoli_wen4_elab_lean_check");
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(out_dir.join("18_guitu_smooth_descent_bridge.lean"), analysis_src).unwrap();

    let mut b = KernelBudget::default();
    let verified = verify_dcert_v2(
        &thm.dcert_v2_bytes,
        &goal_rep.all_goal_v2_bytes[0].1,
        &mut b,
    )
    .unwrap();
    assert!(verified.uses_host_analysis);
    let err = export_v2_to_lean4(&verified.env, verified.root_id, &mut b).unwrap_err();
    assert_eq!(err.code(), "E-EXPORT-HOST-AXIOMS");
}

#[test]
fn negative_hygiene_wall3_and_g_atk_tamper_guards() {
    // 1. Western skeleton rejected
    let e_west = elaborate_wen4_module("立定域曰器(储)。").unwrap_err();
    assert_eq!(e_west.code, "E-WEN4-WESTERN-SKELETON");

    // 2. Retired tokens rejected (`称/迭/略/谬/并证/本身` and standalone `化`)
    for bad in [
        "立定域曰称器，具储属自然数。",
        "立定域曰器，具储属自然数。立定曰并证，属自然数。",
        "立定域曰器，具储属自然数。立定曰化器，属自然数。",
    ] {
        let err = elaborate_wen4_module(bad).unwrap_err();
        assert_eq!(err.code, "E-WEN4-RETIRED-TOKEN", "expected retired token rejection on {}", bad);
    }

    // 3. Wall-3 unguarded DNE rejected
    let bad_dne = "立通域曰命题。立律曰强排中：命题。证：反设非命题：由双否消，遂悖。毕。";
    let e_dne = elaborate_wen4_module(bad_dne).unwrap_err();
    assert_eq!(e_dne.code, "E-WALL3-NO-DEC-DNE");

    // 4. `归图曰` host bridge parses cleanly
    let bridge = elaborate_wen4_module("归图曰实分析桥，隶理，寄宿主，验于分析桩。").unwrap();
    assert_eq!(bridge.host_bridges.len(), 1);

    // 5. G-ATK tamper on goal frame (`PrecondHeader` mismatch) caught by `daoli-kernel-v2`!
    let rep = elaborate_wen4_module(&load_corpus("01_vessel_retentive_safe.wen4")).unwrap();
    let thm = &rep.theorems[0];
    let tampered_goal = GoalFrameV2 {
        expected_precond: PrecondHeader::with_expr(PrecondExpr::cover_glued("forged")),
        ..thm.goal_frame.clone()
    };
    let mut b = KernelBudget::default();
    let g_err = verify_dcert_v2_against_goal(&thm.dcert_v2_bytes, &tampered_goal, &mut b).unwrap_err();
    assert_eq!(g_err.code(), "E-CERT-PRECOND-MISMATCH");

    // 6. Native `daoli-kernel-v2` Wall-4 `Term::Quote(2, 2, ...)` rejected with `E-WALL4-STRATA`!
    let mut env = rep.env.clone();
    let bad_quote = DeclInputV2::Theorem {
        id: 9999,
        name: String::from("bad_quote_test"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: Some(2),
        ty: Term::const_simple(daoli_wen4_elab::prelude::CID_TRUE),
        proof: Term::quote(2, 2, Term::const_simple(daoli_wen4_elab::prelude::CID_TRUE_INTRO)),
    };
    let q_err = env.add_decl(bad_quote, &mut b).unwrap_err();
    assert_eq!(q_err.code(), "E-WALL4-STRATA");
}

#[test]
fn pure_s1_lean4_exports_compile_standalone_with_import_init() {
    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists());
    let Some(lean_path) = lean_bin else {
        return;
    };

    let pure_s1_files = [
        "01_vessel_retentive_safe.wen4",
        "02_vessel_unfed_exhausts.wen4",
        "03_first_iso_gui_qi_shu.wen4",
        "04_coproduct_branch_hezheng.wen4",
        "05_wall4_lift_clean.wen4",
        "09_ranked_exec_promote_yong.wen4",
        "14_stoch_mix_tensor_vs_coupled.wen4",
        "16_diff_ring_leibniz_dual.wen4",
        "17_f7_interval_eta_star_kl.wen4",
        "19_syntax_suo_zhe_combinators.wen4",
        "22_metaphor_yu_fidelity_and_overreach.wen4",
        "22b_metaphor_yu_alpha_isomorph.wen4",
        "23_syntax_metaphor_classical_fusion.wen4",
    ];

    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_lean_check");
    fs::create_dir_all(&tmp_dir).unwrap();

    for filename in pure_s1_files {
        let rep = elaborate_wen4_module(&load_corpus(filename)).unwrap();
        for (idx, thm) in rep.theorems.iter().enumerate() {
            let lean_src = thm
                .lean4_source
                .as_ref()
                .unwrap_or_else(|| panic!("{}::{} missing lean4_source", filename, thm.name));
            let out_file = tmp_dir.join(format!("{}_{}.lean", filename.replace('.', "_"), idx));
            fs::write(&out_file, lean_src).unwrap();
            let output = std::process::Command::new(&lean_path)
                .arg(&out_file)
                .output()
                .expect("failed to invoke lean");
            assert!(
                output.status.success(),
                "Lean 4 failed on {}::{} ({}):\nSTDOUT:\n{}\nSTDERR:\n{}",
                filename,
                thm.name,
                out_file.display(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn m3_all_15_modules_cross_verified_goal_x_elab_and_g_atk_rejected() {
    let wen_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dirs = ["wen4-li", "wen4-meta", "wen4-seed-spec"];
    let mut total_files = 0usize;
    let mut total_theorems = 0usize;
    let mut wall4_meta_files = 0usize;
    let mut promoted_exec_count = 0usize;

    for dir in dirs {
        let p = wen_root.join(dir);
        let mut entries: Vec<PathBuf> = fs::read_dir(&p)
            .unwrap()
            .filter_map(|e| e.ok().map(|x| x.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("wen4"))
            .collect();
        entries.sort();

        for file in entries {
            let src = fs::read_to_string(&file).unwrap();
            let goal_rep = daoli_wen4_goal::decode_wen4_module(&src).unwrap_or_else(|e| {
                panic!("M3 goal decode failed on {}: {} ({})", file.display(), e.code, e.detail)
            });
            let elab_rep = elaborate_wen4_module(&src).unwrap_or_else(|e| {
                panic!("M3 elab failed on {}: {}", file.display(), e)
            });

            assert_eq!(
                goal_rep.all_goal_v2_bytes.len(),
                elab_rep.theorems.len(),
                "theorem count mismatch on {}",
                file.display()
            );
            assert!(!elab_rep.theorems.is_empty(), "empty theorems on {}", file.display());

            if dir == "wen4-meta" {
                assert_eq!(goal_rep.universe_header.quote_seams.len(), 1);
                assert_eq!(elab_rep.universe_header.quote_seams.len(), 1);
                assert_eq!(
                    (
                        elab_rep.universe_header.quote_seams[0].meta_rank,
                        elab_rep.universe_header.quote_seams[0].object_rank
                    ),
                    (2, 1)
                );
                wall4_meta_files += 1;
            }
            for ex in &elab_rep.exec_decls {
                if ex.promoted_id.is_some() {
                    promoted_exec_count += 1;
                }
            }

            // Independently cross-verify EVERY theorem (`daoli-wen4-elab` DCERT v2 × `daoli-wen4-goal` DGOAL v2)!
            for (idx, thm) in elab_rep.theorems.iter().enumerate() {
                let (goal_name, indep_goal_bytes) = &goal_rep.all_goal_v2_bytes[idx];
                let (_, indep_goal_frame) = &goal_rep.all_goal_frames[idx];
                assert_eq!(goal_name, &thm.name);

                let mut b1 = KernelBudget::default();
                let v = verify_dcert_v2(&thm.dcert_v2_bytes, indep_goal_bytes, &mut b1)
                    .unwrap_or_else(|e| {
                        panic!(
                            "M3 cross-verify failed on {}::{}: {:?}",
                            file.display(),
                            thm.name,
                            e
                        )
                    });
                let mut b2 = KernelBudget::default();
                let _ = verify_dcert_v2_against_goal(&thm.dcert_v2_bytes, indep_goal_frame, &mut b2)
                    .unwrap();
                assert!(v.root_taint.is_pure_s1());
                assert!(thm.lean4_source.as_ref().unwrap().contains("import Init"));
            }

            // G-ATK tamper check on the root certificate of each M3 module:
            let last_thm = elab_rep.theorems.last().unwrap();
            let last_goal_frame = &goal_rep.all_goal_frames.last().unwrap().1;
            let tampered = GoalFrameV2 {
                expected_precond: PrecondHeader::with_expr(PrecondExpr::cover_glued("g_atk_m3")),
                ..last_goal_frame.clone()
            };
            let mut tb = KernelBudget::default();
            let err = verify_dcert_v2_against_goal(&last_thm.dcert_v2_bytes, &tampered, &mut tb)
                .unwrap_err();
            assert_eq!(err.code(), "E-CERT-PRECOND-MISMATCH");

            total_files += 1;
            total_theorems += elab_rep.theorems.len();
        }
    }

    assert_eq!(total_files, 15, "must cover all 15 M3 .wen4 modules");
    assert_eq!(wall4_meta_files, 6, "must cover all 6/6 Wall-4 wen4-meta modules");
    assert_eq!(total_theorems, 155, "must cross-verify all 155 M3 main theorems");
    assert_eq!(promoted_exec_count, 1, "停机升格可靠.wen4 must lawfully promote 算器步 -> 用");

    // Also compile a representative M3 Wall-4 meta theorem & promoted exec theorem with real Lean 4!
    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists());
    if let Some(lean_path) = lean_bin {
        let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_m3_lean_check");
        fs::create_dir_all(&tmp_dir).unwrap();
        for rel in ["wen4-meta/停机升格可靠.wen4", "wen4-meta/格壁不干涉.wen4", "wen4-li/文理覆贯.wen4"] {
            let src = fs::read_to_string(wen_root.join(rel)).unwrap();
            let rep = elaborate_wen4_module(&src).unwrap();
            let last = rep.theorems.last().unwrap();
            let out_file = tmp_dir.join(format!("{}.lean", rel.replace(['/', '.'], "_")));
            fs::write(&out_file, last.lean4_source.as_ref().unwrap()).unwrap();
            let output = std::process::Command::new(&lean_path)
                .arg(&out_file)
                .output()
                .expect("failed to invoke lean");
            assert!(
                output.status.success(),
                "Lean 4 failed on M3 {}:\nSTDOUT:\n{}\nSTDERR:\n{}",
                rel,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn blocker1_false_theorems_fail_closed_and_positive_concrete_theorems_cross_verify() {
    // 1. ALL false/unprovable concrete theorems MUST fail closed with `E-WEN4-UNPROVABLE-GOAL`!
    let false_cases = [
        ("nat_zero_eq_one", "立律曰伪算律：凡甲属自然数，零同一。证：由自同，得零同一。毕。"),
        ("bool_true_eq_false", "立律曰伪布尔律：然同否。证：由自同，得然同否。毕。"),
        ("nat_one_le_zero", "立律曰伪序律：凡甲属自然数，一不逾零。证：得一不逾零。毕。"),
        (
            "adt_distinct_ctors",
            "立型曰裁决：或曰定裁；或曰缺裁。\n立律曰伪造子：定裁同缺裁。证：由自同，得定裁同缺裁。毕。",
        ),
        ("bare_forall_prop", "立律曰伪凡命：凡命属命题，命。证：得命。毕。"),
        ("false_prop_imp", "立律曰伪蕴含：凡甲、乙属命题，若甲则乙。证：由甲，得乙。毕。"),
        ("classical_dne", "立律曰无双否消：凡甲属命题，若非非甲则甲。证：得甲。毕。"),
        ("classical_lem", "立律曰无排中：凡甲属命题，甲或非甲。证：得甲。毕。"),
        ("bare_false", "立律曰伪悖：悖。证：得悖。毕。"),
        (
            "rec_distinct_fields",
            "立定域曰器，具储、耗皆属自然数。\n立律曰伪字段：凡单器属器，单器之储同单器之耗。证：得之。毕。",
        ),
        (
            "rec_qi_false_imp",
            "立定域曰器，具储、耗皆属自然数。\n立律曰伪其蕴：凡单器属器，若其之储逾零，则单器之耗逾零。证：得之。毕。",
        ),
        (
            "wall4_smuggled_false_nat",
            "处上格理二，述下格理一曰「探针」。\n立律曰元伪算：凡甲属自然数，零同一。证：得之。毕。",
        ),
        ("unanchored_claim", "立律曰空言：无中生有。证：得之。毕。"),
    ];

    for (label, src) in &false_cases {
        let err = elaborate_wen4_module(src)
            .expect_err(&format!("false theorem '{}' MUST be rejected", label));
        assert_eq!(
            err.code, "E-WEN4-UNPROVABLE-GOAL",
            "false theorem '{}' must fail with E-WEN4-UNPROVABLE-GOAL, got {:?}",
            label, err
        );
    }

    // Empty proof body must be rejected (`E-WEN4-EMPTY-PROOF`)
    let empty_prf_err = elaborate_wen4_module("立律曰空证：零同零。证：毕。").unwrap_err();
    assert_eq!(empty_prf_err.code, "E-WEN4-EMPTY-PROOF");

    // 2. Positive concrete theorems MUST pass cross-crate `daoli-wen4-elab` × `daoli-wen4-goal`!
    let true_cases = [
        ("nat_0_eq_0", "立律曰零自同：零同零。证：由自同，得零同零。毕。"),
        ("nat_add", "立律曰二益一同三：二益一同三。证：算得二益一同三。毕。"),
        ("nat_le", "立律曰零不逾一：零不逾一。证：算得零不逾一。毕。"),
        ("nat_gt", "立律曰一逾零：一逾零。证：算得一逾零。毕。"),
        ("nat_ne", "立律曰零异一：零异一。证：反设零同一：遂悖。毕。"),
        ("bool_refl", "立律曰然自同：然同然。证：由自同，得然同然。毕。"),
        ("bool_ne", "立律曰然异否：然异否。证：反设然同否：遂悖。毕。"),
        ("bool_bnot_ne", "立律曰然否反转：凡值属然否，非值异于值。证：反设非值同值：遂悖。毕。"),
        (
            "adt_same_ctor",
            "立型曰裁决：或曰定裁；或曰缺裁。\n立律曰定裁自同：定裁同定裁。证：由自同，得定裁同定裁。毕。",
        ),
        (
            "adt_distinct_ne",
            "立型曰裁决：或曰定裁；或曰缺裁。\n立律曰定裁异缺裁：定裁异缺裁。证：反设定裁同缺裁：遂悖。毕。",
        ),
        ("prop_id", "立律曰命自蕴：凡甲属命题，若甲则甲。证：由甲，得甲。毕。"),
        ("prop_and_l", "立律曰合取析左：凡甲、乙属命题，若甲且乙则甲。证：由甲且乙，得甲。毕。"),
        ("prop_dne_intro", "立律曰双否入：凡甲属命题，若甲则非非甲。证：由甲，得非非甲。毕。"),
        (
            "rec_qi_true_imp",
            "立定域曰器，具储、耗皆属自然数。\n立律曰单器其无歧：凡单器属器，若其之储逾零，则单器之储逾零。证：由单器之储逾零，得单器之储逾零。毕。",
        ),
    ];

    for (label, src) in &true_cases {
        let elab_rep = elaborate_wen4_module(src)
            .unwrap_or_else(|e| panic!("true case '{}' elab failed: {}", label, e));
        let goal_rep = daoli_wen4_goal::decode_wen4_module(src)
            .unwrap_or_else(|e| panic!("true case '{}' goal failed: {} ({})", label, e.code, e.detail));
        let thm = &elab_rep.theorems[0];
        let mut b = KernelBudget::default();
        verify_dcert_v2(&thm.dcert_v2_bytes, &goal_rep.all_goal_v2_bytes[0].1, &mut b)
            .unwrap_or_else(|e| panic!("true case '{}' cross-verify failed: {:?}", label, e));
        assert!(thm.lean4_source.as_ref().unwrap().contains("import Init"));
    }
}

#[test]
fn blocker1_m3_and_promoted_exec_g_atk1_tamper_and_swap_rejected() {
    let wen_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");

    // 1. M3 `wen4-li/文理子蕴.wen4`: mutating a single char in `<goal_clause>` MUST fail `verify_dcert_v2`!
    let src_ziyun = fs::read_to_string(wen_root.join("wen4-li/文理子蕴.wen4")).unwrap();
    let elab_ziyun = elaborate_wen4_module(&src_ziyun).unwrap();
    let mutated_ziyun = src_ziyun.replace("宏子连贯当且仅当子蕴无裂", "宏子连贯当且仅当子蕴有裂");
    assert_ne!(src_ziyun, mutated_ziyun);
    let goal_mut_ziyun = daoli_wen4_goal::decode_wen4_module(&mutated_ziyun).unwrap();
    let idx = elab_ziyun
        .theorems
        .iter()
        .position(|t| t.name == "子蕴精确对偶主律")
        .unwrap();
    let mut b = KernelBudget::default();
    let err = verify_dcert_v2(
        &elab_ziyun.theorems[idx].dcert_v2_bytes,
        &goal_mut_ziyun.all_goal_v2_bytes[idx].1,
        &mut b,
    )
    .unwrap_err();
    assert!(
        err.code() == "E-CERT-PRECOND-MISMATCH" || err.code() == "E-CERT-ROOT-MISMATCH",
        "M3 G-ATK-1 goal mutation must be rejected, got {:?}",
        err
    );

    // 2. Cross-theorem swap inside M3 module: Theorem 0 DCERT vs Theorem 1 DGOAL MUST FAIL!
    let goal_orig_ziyun = daoli_wen4_goal::decode_wen4_module(&src_ziyun).unwrap();
    let mut b_swap = KernelBudget::default();
    let swap_err = verify_dcert_v2(
        &elab_ziyun.theorems[0].dcert_v2_bytes,
        &goal_orig_ziyun.all_goal_v2_bytes[1].1,
        &mut b_swap,
    )
    .unwrap_err();
    assert!(
        swap_err.code() == "E-CERT-ROOT-MISMATCH" || swap_err.code() == "E-CERT-PRECOND-MISMATCH",
        "M3 cross-theorem swap must be rejected, got {:?}",
        swap_err
    );

    // 3. M3 Wall-4 `wen4-meta/停机升格可靠.wen4`: mutating promoted-exec `<goal_clause>` MUST FAIL!
    let src_halt = fs::read_to_string(wen_root.join("wen4-meta/停机升格可靠.wen4")).unwrap();
    let elab_halt = elaborate_wen4_module(&src_halt).unwrap();
    let mut_halt = src_halt.replace("必停于不逾初储之步", "必停于不逾零之步");
    assert_ne!(src_halt, mut_halt);
    let goal_mut_halt = daoli_wen4_goal::decode_wen4_module(&mut_halt).unwrap();
    let p_idx = elab_halt
        .theorems
        .iter()
        .position(|t| t.name == "算器步凭现储良基秩升格为用")
        .unwrap();
    let mut b_halt = KernelBudget::default();
    let halt_err = verify_dcert_v2(
        &elab_halt.theorems[p_idx].dcert_v2_bytes,
        &goal_mut_halt.all_goal_v2_bytes[p_idx].1,
        &mut b_halt,
    )
    .unwrap_err();
    assert!(
        halt_err.code() == "E-CERT-PRECOND-MISMATCH" || halt_err.code() == "E-CERT-ROOT-MISMATCH",
        "promoted exec G-ATK-1 goal mutation must be rejected, got {:?}",
        halt_err
    );

    // 4. M3 `G-ATK-2` (`SkipProofBody`): mutating proof body keeps `"DGOAL\x02"` bit-for-bit identical!
    let proof_mut_ziyun = src_ziyun.replace("直违宏子连贯定义，遂悖小毕", "直违前设，遂悖小毕");
    assert_ne!(src_ziyun, proof_mut_ziyun);
    let goal_proof_mut = daoli_wen4_goal::decode_wen4_module(&proof_mut_ziyun).unwrap();
    assert_eq!(
        goal_orig_ziyun.all_goal_v2_bytes[idx].1,
        goal_proof_mut.all_goal_v2_bytes[idx].1,
        "G-ATK-2: mutating M3 proof body must leave DGOAL v2 bit-for-bit identical"
    );
}

#[test]
fn corpus_c16_to_c20_and_19b_syntax_combinators_metaphor_yu_and_g_atk1() {
    // 1. C19 (`所`/`者` pure S1 cross-verified DCERT\x02 × DGOAL\x02 + Lean 4 0-ax export)
    assert_pure_s1_verified_and_exported("19_syntax_suo_zhe_combinators.wen4", 1);

    // Reversed `者` inequality in C19 must fail closed (`E-WEN4-UNPROVABLE-GOAL`)
    let c16_false = load_corpus("19_syntax_suo_zhe_combinators.wen4")
        .replace("则丙之储逾丙之耗", "则丙之耗逾丙之储");
    assert_eq!(
        elaborate_wen4_module(&c16_false).unwrap_err().code,
        "E-WEN4-UNPROVABLE-GOAL"
    );

    // 2. C20 (`使`/`令` causative surgical lift + `以` mediator closure resolution)
    let rep17 = elaborate_wen4_module(&load_corpus("20_syntax_shi_causative_yi_mediator.wen4"))
        .expect("C20 must elaborate cleanly");
    assert_eq!(rep17.precond_outcomes.len(), 2);
    assert_eq!(rep17.precond_outcomes[0].physical_verdict, EpistemicVerdict::Que);
    assert_eq!(
        rep17.precond_outcomes[0].error_code,
        Some("MISSING_CLOSURE_MEDIATOR")
    );
    assert_eq!(rep17.precond_outcomes[1].physical_verdict, EpistemicVerdict::Ding);
    assert_eq!(rep17.precond_outcomes[1].error_code, None);

    // 3. C21 (`I × 临` FocusStack unique top -> 退临 rollback -> tied top `E-WEN4-ELLIPSIS-AMBIG`)
    let rep18 = elaborate_wen4_module(&load_corpus("21_focus_stack_qi_ellipsis_and_ambig.wen4"))
        .expect("C21 probe must elaborate cleanly");
    assert_eq!(rep18.lin_sandbox_rollbacks, 1);
    assert_eq!(rep18.focus_outcomes.len(), 3);
    assert_eq!(rep18.focus_outcomes[0].verdict, EpistemicVerdict::Ding);
    assert_eq!(rep18.focus_outcomes[0].resolved_name.as_deref(), Some("甲炉"));
    assert_eq!(rep18.focus_outcomes[1].verdict, EpistemicVerdict::Que);
    assert_eq!(
        rep18.focus_outcomes[1].error_code,
        Some("E-WEN4-ELLIPSIS-AMBIG")
    );
    assert_eq!(rep18.focus_outcomes[2].verdict, EpistemicVerdict::Que);
    assert_eq!(
        rep18.focus_outcomes[2].error_code,
        Some("E-WEN4-ELLIPSIS-AMBIG")
    );

    // Non-probe theorem with tied FocusStack / zero-ellipsis MUST fail closed with `E-WEN4-ELLIPSIS-AMBIG`
    let tied_ellipsis_thm = "立定域曰炉灶，具炭储、火温皆属自然数。\n\
                             令乙炉属炉灶、丙炉属炉灶。\n\
                             立律曰零省歧义：零省之炭储逾零。\n\
                             证：由乙炉之炭储逾零，得零省之炭储逾零。毕。";
    assert_eq!(
        elaborate_wen4_module(tied_ellipsis_thm).unwrap_err().code,
        "E-WEN4-ELLIPSIS-AMBIG"
    );

    // 4. C22 & C22b (`DECL-09 立喻曰` dual ledger, chained composition, α-invariance, cross-verified theorem)
    assert_pure_s1_verified_and_exported("22_metaphor_yu_fidelity_and_overreach.wen4", 1);
    assert_pure_s1_verified_and_exported("22b_metaphor_yu_alpha_isomorph.wen4", 1);
    let rep19 = elaborate_wen4_module(&load_corpus("22_metaphor_yu_fidelity_and_overreach.wen4")).unwrap();
    let rep19b = elaborate_wen4_module(&load_corpus("22b_metaphor_yu_alpha_isomorph.wen4")).unwrap();
    assert_eq!(rep19.analogy_bridges.len(), 3);
    assert_eq!(rep19b.analogy_bridges.len(), 3);
    assert_eq!(rep19.analogy_outcomes.len(), 3);
    assert_eq!(rep19.analogy_outcomes[0].verdict, EpistemicVerdict::Ding);
    assert_eq!(rep19.analogy_outcomes[1].verdict, EpistemicVerdict::Bei);
    assert_eq!(
        rep19.analogy_outcomes[1].error_code,
        Some("E-YU-OUT-OF-FIDELITY")
    );
    assert_eq!(rep19.analogy_outcomes[2].verdict, EpistemicVerdict::Que);
    assert_eq!(
        rep19.analogy_outcomes[2].error_code,
        Some("E-YU-UNAUDITED-DIM")
    );
    assert_eq!(
        rep19.alpha_canonical_analogy_signature(),
        rep19b.alpha_canonical_analogy_signature(),
        "C19 and C19b MUST produce 100% identical α-canonical analogy verdict sequences"
    );

    // Positive overreach theorem & unaudited dim theorem fail closed
    let overreach_thm = "立定域曰甲域，具甲维、乙维皆属自然数。\n\
                         立定域曰乙域，具甲维、乙维皆属自然数。\n\
                         立定曰甲保账，属甲域之维集，含甲维。\n\
                         立定曰甲舍账，属甲域之维集，含乙维。\n\
                         立喻曰喻一，自甲域拟乙域，保甲保账，舍甲舍账。\n\
                         立律曰强推舍维：依喻一移推甲域之乙维至乙域。\n\
                         证：由乙维，得移推归定。毕。";
    assert_eq!(
        elaborate_wen4_module(overreach_thm).unwrap_err().code,
        "E-YU-OUT-OF-FIDELITY"
    );
    let unaudited_thm = "立定域曰甲域，具甲维、乙维、丙维皆属自然数。\n\
                         立定域曰乙域，具甲维、乙维、丙维皆属自然数。\n\
                         立定曰甲保账，属甲域之维集，含甲维。\n\
                         立定曰甲舍账，属甲域之维集，含乙维。\n\
                         立喻曰喻一，自甲域拟乙域，保甲保账，舍甲舍账。\n\
                         立律曰推未审维：依喻一移推乙域之丙维。\n\
                         证：由丙维，得移推归定。毕。";
    assert_eq!(
        elaborate_wen4_module(unaudited_thm).unwrap_err().code,
        "E-YU-UNAUDITED-DIM"
    );

    // 5. C23 (Full 6 syntax combinators + `DECL-09 喻` fusion cross-verified + G-ATK-1 tamper rejection)
    assert_pure_s1_verified_and_exported("23_syntax_metaphor_classical_fusion.wen4", 1);
    let c20_src = load_corpus("23_syntax_metaphor_classical_fusion.wen4");
    let rep20 = elaborate_wen4_module(&c20_src).unwrap();
    assert_eq!(rep20.commentary_sidecar.len(), 1);
    assert_eq!(rep20.focus_outcomes.len(), 1);
    assert_eq!(rep20.focus_outcomes[0].resolved_name.as_deref(), Some("东宇"));
    assert_eq!(rep20.precond_outcomes.len(), 1);
    assert_eq!(rep20.precond_outcomes[0].physical_verdict, EpistemicVerdict::Ding);

    // G-ATK-1 tamper checks on C19 and C20: mutating goal clause or AnalogyPreserved precondition is rejected!
    let c20_mut = c20_src.replace("均载分力落于工宇保账", "基稳承重落于工宇保账");
    let goal20_mut = daoli_wen4_goal::decode_wen4_module(&c20_mut).unwrap();
    let mut tb = KernelBudget::default();
    let g_atk_err = verify_dcert_v2(
        &rep20.theorems[0].dcert_v2_bytes,
        &goal20_mut.all_goal_v2_bytes[0].1,
        &mut tb,
    )
    .unwrap_err();
    assert!(
        g_atk_err.code() == "E-CERT-PRECOND-MISMATCH"
            || g_atk_err.code() == "E-CERT-ROOT-MISMATCH",
        "C20 G-ATK-1 tamper must fail closed, got {:?}",
        g_atk_err
    );

    let tampered_analogy_goal = GoalFrameV2 {
        expected_precond: PrecondHeader::with_expr(PrecondExpr::analogy_preserved(
            "构宇邦制喻",
            vec![String::from("木脆裂断")],
            vec![],
        )),
        ..rep20.theorems[0].goal_frame.clone()
    };
    let mut tb2 = KernelBudget::default();
    assert_eq!(
        verify_dcert_v2_against_goal(&rep20.theorems[0].dcert_v2_bytes, &tampered_analogy_goal, &mut tb2)
            .unwrap_err()
            .code(),
        "E-CERT-PRECOND-MISMATCH"
    );
}
