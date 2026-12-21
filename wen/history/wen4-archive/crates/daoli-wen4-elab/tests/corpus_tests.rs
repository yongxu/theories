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
    elaborate_wen4_module, lower_to_comb_expr, resolve_comb_expr, run_exec_stmts_with_fuel,
    CombExpr, CombSymbolTable, StatementStatus, TheoremArtifact, EpistemicVerdict, ExecRunResult, FocusOrigin, FocusStack, ProofStep,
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

/// The source export for a typed sentence, or a fresh export of the historical kernel goal.
fn certificate_lean(t: &TheoremArtifact) -> String {
    match &t.status {
        StatementStatus::ChecksTheWrittenSentence { .. } => {
            assert!(t.pure_badge);
            t.lean4_source.clone().expect("written sentence exports")
        }
        StatementStatus::NotYetFormalised { historical_certificate: c } => {
            assert!(!t.pure_badge);
            assert!(t.lean4_source.is_none() && t.analysis_lean4_source.is_none());
            let v = verify_dcert_v2(&c.dcert_v2_bytes, &c.dgoal_v2_bytes, &mut KernelBudget::default()).unwrap();
            export_v2_to_lean4(&v.env, v.root_id, &mut KernelBudget::default()).unwrap()
        }
    }
}

fn assert_kernel_certificates_replay_and_export(filename: &str, min_certificates: usize) {
    let src = load_corpus(filename);
    // Independent goal decode via `daoli-wen4-goal` (strips proof bodies via `SkipProofBody`,
    // zero dependency on `daoli-wen4-elab`).
    let goal_rep = daoli_wen4_goal::decode_wen4_module(&src)
        .unwrap_or_else(|e| panic!("{} daoli-wen4-goal failed: {} ({})", filename, e.code, e.detail));
    let report = elaborate_wen4_module(&src)
        .unwrap_or_else(|e| panic!("{} failed elaboration: {}", filename, e));
    assert!(
        report.theorems.len() >= min_certificates,
        "{}: expected at least {} kernel certificates, got {}",
        filename,
        min_certificates,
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
        assert_eq!(&thm.status.certificate().dcert_v2_bytes[..6], DCERT_V2_MAGIC);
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
        let v1 = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, indep_goal_bytes, &mut b1)
            .unwrap_or_else(|e| {
                panic!(
                    "{}::{} cross-crate verify_dcert_v2(elab, goal) failed: {:?}",
                    filename, thm.name, e
                )
            });
        let mut b2 = KernelBudget::default();
        let _v2 = verify_dcert_v2_against_goal(&thm.status.certificate().dcert_v2_bytes, indep_goal_frame, &mut b2)
            .unwrap_or_else(|e| {
                panic!(
                    "{}::{} cross-crate verify_dcert_v2_against_goal failed: {:?}",
                    filename, thm.name, e
                )
            });

        // Native zero-rewrite `daoli_kernel_v2::export_v2_to_lean4` output!
        let lean = certificate_lean(thm);
        assert!(lean.contains("import Init"));
        assert!(!lean.contains("\naxiom "));
        assert!(!lean.contains("sorry"));

        let mut b3 = KernelBudget::default();
        let lean_direct = export_v2_to_lean4(&v1.env, v1.root_id, &mut b3)
            .expect("direct export_v2_to_lean4 must succeed");
        assert_eq!(lean, lean_direct);
    }
}

#[test]
fn c01_vessel_retentive_safe() {
    let report = elaborate_wen4_module(&load_corpus("01_vessel_retentive_safe.wen4")).unwrap();
    assert_eq!(report.checked_theorems().count(), 0);
    let vessel = &report.theorems[0];
    assert_eq!(vessel.name, "器守不竭");
    assert!(!vessel.pure_badge, "the written vessel sentence has no proof");
    assert!(vessel.lean4_source.is_none() && vessel.analysis_lean4_source.is_none());
    let StatementStatus::NotYetFormalised { historical_certificate } = &vessel.status else {
        panic!("器守不竭 must report not yet formalised");
    };
    assert_eq!(vessel.first_unread_expression.as_deref(), Some("自然数至器之映"));
    verify_dcert_v2(&historical_certificate.dcert_v2_bytes, &historical_certificate.dgoal_v2_bytes,
        &mut KernelBudget::default()).expect("historical RetentiveSafe certificate replays");
    assert_kernel_certificates_replay_and_export("01_vessel_retentive_safe.wen4", 1);
    assert!(matches!(
        vessel.proof_steps.first(),
        Some(ProofStep::Induction { .. })
    ));
}

#[test]
fn c02_vessel_unfed_exhausts() {
    assert_kernel_certificates_replay_and_export("02_vessel_unfed_exhausts.wen4", 1);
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
    assert_kernel_certificates_replay_and_export("03_first_iso_gui_qi_shu.wen4", 2);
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
    assert_kernel_certificates_replay_and_export("04_coproduct_branch_hezheng.wen4", 2);
    let rep = elaborate_wen4_module(&load_corpus("04_coproduct_branch_hezheng.wen4")).unwrap();
    assert!(matches!(
        rep.theorems[1].proof_steps.first(),
        Some(ProofStep::CaseSplit { .. })
    ));
}

#[test]
fn c05_wall4_lift_clean() {
    assert_kernel_certificates_replay_and_export("05_wall4_lift_clean.wen4", 1);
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
    assert_kernel_certificates_replay_and_export("09_ranked_exec_promote_yong.wen4", 1);
    let rep = elaborate_wen4_module(&load_corpus("09_ranked_exec_promote_yong.wen4")).unwrap();
    assert_eq!(rep.exec_decls.len(), 1);
    let promoted_id = rep.exec_decls[0]
        .promoted_id
        .expect("09 must lawfully promote ExecDecl to 用 via RankProof");
    let p_decl = rep.env.get(promoted_id).unwrap();
    assert_eq!(p_decl.totality, Totality::Total);
    assert!(p_decl.taint.is_pure_s1());
    let lean = certificate_lean(&rep.theorems[0]);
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
    let v = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, indep_goal_bytes, &mut b)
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
    assert_kernel_certificates_replay_and_export("14_stoch_mix_tensor_vs_coupled.wen4", 1);
}

#[test]
fn c15_pronoun_ambiguity_probe() {
    let err = elaborate_wen4_module(&load_corpus("15_pronoun_ambiguity_probe.wen4"))
        .expect_err("dual same-domain pronoun '其' MUST fail with E-WEN4-PRONOUN-AMBIG");
    assert_eq!(err.code, "E-WEN4-PRONOUN-AMBIG");
}

#[test]
fn c16_diff_ring_leibniz_dual() {
    assert_kernel_certificates_replay_and_export("16_diff_ring_leibniz_dual.wen4", 3);
}

#[test]
fn c17_f7_interval_eta_star_kl() {
    assert_kernel_certificates_replay_and_export("17_f7_interval_eta_star_kl.wen4", 1);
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
    assert!(!thm.pure_badge, "18: a 归图 cone has pure taint but is never a pure badge");
    assert!(thm.lean4_source.is_none(), "strict import Init source must be None");
    assert!(matches!(thm.status, StatementStatus::NotYetFormalised { .. }));
    assert!(thm.lean4_export_error.is_none() && thm.analysis_lean4_source.is_none());
    let analysis_src = daoli_kernel_v2::export_v2_with_analysis_imports(
        &report.env, thm.root_id, &mut KernelBudget::default(),
    ).expect("the historical host-bridge certificate exports with anchors");
    assert!(analysis_src.contains("import Dao.Analysis.Dynamics.DescentAndInvariance"));
    assert!(analysis_src.contains("@Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"));
    assert!(!analysis_src.contains("sorry"));
    let out_dir = std::env::temp_dir().join("daoli_wen4_elab_lean_check");
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(out_dir.join("18_guitu_smooth_descent_bridge.lean"), analysis_src).unwrap();

    let mut b = KernelBudget::default();
    let verified = verify_dcert_v2(
        &thm.status.certificate().dcert_v2_bytes,
        &goal_rep.all_goal_v2_bytes[0].1,
        &mut b,
    )
    .unwrap();
    assert!(verified.uses_host_analysis);
    assert!(verified.root_taint.is_pure_s1() && !verified.is_pure_badge());
    let err = export_v2_to_lean4(&verified.env, verified.root_id, &mut b).unwrap_err();
    assert_eq!(err.code(), "E-EXPORT-HOST-AXIOMS");
}

#[test]
fn c18_guitu_edits_select_the_declared_anchor_or_fail_closed() {
    use daoli_wen4_goal::{verify_guitu_anchor, NoopModuleResolver};

    let src = load_corpus("18_guitu_smooth_descent_bridge.wen4");
    let original = elaborate_wen4_module(&src).unwrap();
    let old_cert = &original.theorems[0].status.certificate().dcert_v2_bytes;
    for (stub, expected) in [
        (
            "对数夹逼",
            "Dao.Analysis.Probability.RationalInterval.ratLogPtSound",
        ),
        (
            "多布鲁欣收缩",
            "Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction",
        ),
        (
            "平滑下降",
            "Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent",
        ),
    ] {
        // Only edit 验于. The bridge name and the written sentence still say 平滑下降.
        let edited = src.replace("验于平滑下降", &format!("验于{stub}"));
        let goal = daoli_wen4_goal::decode_wen4_module(&edited).unwrap();
        let report = elaborate_wen4_module(&edited).unwrap();
        let thm = &report.theorems[0];
        assert!(matches!(
            thm.status,
            StatementStatus::NotYetFormalised { .. }
        ));
        assert!(thm.uses_host_analysis && !thm.pure_badge);
        // Reproduce the false acceptance. DGOAL alone names only an opaque proposition.
        let mut budget = KernelBudget::default();
        verify_dcert_v2(old_cert, &goal.all_goal_v2_bytes[0].1, &mut budget).unwrap();
        let replay = verify_guitu_anchor(
            &edited,
            &NoopModuleResolver,
            &thm.name,
            old_cert,
            &mut budget,
        );
        if stub != "平滑下降" {
            assert_eq!(replay.unwrap_err().code, "E-CERT-ROOT-MISMATCH", "{stub}");
        } else {
            replay.unwrap();
        }
        let cert = verify_guitu_anchor(
            &edited,
            &NoopModuleResolver,
            &thm.name,
            &thm.status.certificate().dcert_v2_bytes,
            &mut budget,
        )
        .unwrap();
        let export =
            daoli_kernel_v2::export_v2_with_analysis_imports(&cert.env, cert.root_id, &mut budget)
                .unwrap();
        assert!(export.contains(&format!("@{expected}")), "{stub}");
        assert_eq!(
            export.contains("@Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
            stub == "平滑下降"
        );
    }
    for field in [
        "验于假区间",
        "验于平滑下降伪",
        "",
        "验于",
        "验于假区间，验于平滑下降",
        "记「甲，验于平滑下降，乙」",
        "记「甲，『乙，验于平滑下降，丙』」",
        "验于平滑下降；验于超步发散",
    ] {
        let edited = src.replace("验于平滑下降", field);
        let e = elaborate_wen4_module(&edited).unwrap_err();
        let g = daoli_wen4_goal::decode_wen4_module(&edited).unwrap_err();
        assert_eq!(e.code, "E-GUITU-UNANCHORED", "{field}");
        assert_eq!(g.code, e.code, "{field}");
    }
    let decl = src.lines().next().unwrap();
    let noted = src.replace("验于平滑下降", "记「甲，验于超步发散，乙」，验于平滑下降");
    elaborate_wen4_module(&noted).unwrap();
    daoli_wen4_goal::decode_wen4_module(&noted).unwrap();
    let conflict = format!("{decl}\n{}", src.replace("验于平滑下降", "验于对数夹逼"));
    let alias = format!("{decl}\n{}", src.replace("验于平滑下降", "验于分析桩"));
    assert_eq!(
        elaborate_wen4_module(&conflict).unwrap_err().code,
        "E-GUITU-UNANCHORED"
    );
    assert_eq!(
        daoli_wen4_goal::decode_wen4_module(&conflict)
            .unwrap_err()
            .code,
        "E-GUITU-UNANCHORED"
    );
    elaborate_wen4_module(&alias).unwrap();
    daoli_wen4_goal::decode_wen4_module(&alias).unwrap();
}

#[test]
fn c18_guitu_explicit_target_controls_replay_with_two_bridges() {
    use daoli_wen4_goal::{decode_wen4_module, verify_guitu_anchor, NoopModuleResolver};

    let src = load_corpus("18_guitu_smooth_descent_bridge.wen4");
    let (decl, body) = src.split_once('\n').unwrap();
    let first = format!("{decl}\n归图曰另桥，隶理，寄宿主，验于超步发散。\n{body}");
    let second = first.replace("依平滑下降桥", "依另桥");
    let original = second.replace("验于超步发散", "验于平滑下降");
    let replay = |source: &str, bytes: &[u8]| {
        verify_guitu_anchor(
            source,
            &NoopModuleResolver,
            "平滑下降单步收敛",
            bytes,
            &mut KernelBudget::default(),
        )
    };
    let template = |source: &str| {
        let report = elaborate_wen4_module(source).unwrap();
        let thm = &report.theorems[0];
        assert!(matches!(
            thm.status,
            StatementStatus::NotYetFormalised { .. }
        ));
        let cert = thm.status.certificate();
        let verified = replay(source, &cert.dcert_v2_bytes).unwrap();
        let export = daoli_kernel_v2::export_v2_with_analysis_imports(
            &verified.env,
            verified.root_id,
            &mut KernelBudget::default(),
        )
        .unwrap();
        (cert.dcert_v2_bytes.clone(), export)
    };

    // Same declarations, only change 依. Neither the conclusion nor the proof text chooses.
    let (first_cert, first_export) = template(&first);
    let (second_cert, second_export) = template(&second);
    assert!(first_export.contains(".smoothStepDescent"));
    assert!(second_export.contains(".overshootInstabilityWall"));
    assert!(!second_export.contains(".smoothStepDescent"));
    assert!(replay(&second, &first_cert).is_err());
    assert!(replay(&first, &second_cert).is_err());

    // Same goal 依另桥，必得平滑下降. Only edit the second declaration's 验于.
    // If the conclusion selected the first bridge, the old certificate would still pass.
    let (old_cert, _) = template(&original);
    assert_eq!(
        decode_wen4_module(&original).unwrap().goal_frame,
        decode_wen4_module(&second).unwrap().goal_frame
    );
    assert_eq!(
        replay(&second, &old_cert).unwrap_err().code,
        "E-CERT-ROOT-MISMATCH"
    );
    replay(&original, &old_cert).unwrap();

    for edited in [
        second.replace("归图曰平滑下降桥", "归图曰桥"),
        second.replace("另桥", "平滑下降"), // exact name outranks the other bridge's stub
        second.replace("另桥", "全变差界桥"), // explicit 依 outranks a thematic keyword
        second.replace("依另桥", "依超步发散"),
        second.replace("依另桥", "依另桥，记「甲，依平滑下降桥，乙」"),
    ] {
        assert!(
            template(&edited).1.contains(".overshootInstabilityWall"),
            "{edited}"
        );
    }
    for refs in [
        "依另桥、平滑下降桥",
        "依另桥，依平滑下降桥",
        "依另桥伪",
        "依",
        "依另桥、",
    ] {
        let ambiguous = second.replace("依另桥", refs);
        assert_eq!(
            elaborate_wen4_module(&ambiguous).unwrap_err().code,
            "E-GUITU-UNANCHORED",
            "{refs}"
        );
        assert_eq!(
            decode_wen4_module(&ambiguous).unwrap_err().code,
            "E-GUITU-UNANCHORED",
            "{refs}"
        );
    }
}

#[test]
fn c18_guitu_replay_checks_the_witness_even_when_the_proposition_is_unchanged() {
    use daoli_kernel_v2::{decode_dcert_v2, encode_dcert_v2};
    use daoli_wen4_goal::{verify_guitu_anchor, NoopModuleResolver};

    let src = load_corpus("18_guitu_smooth_descent_bridge.wen4");
    let report = elaborate_wen4_module(&src).unwrap();
    let thm = &report.theorems[0];
    let cert = thm.status.certificate();
    let mut budget = KernelBudget::default();
    let (mut bundle, _) = decode_dcert_v2(&cert.dcert_v2_bytes, &mut budget).unwrap();
    let witness = bundle
        .decls
        .iter_mut()
        .find_map(|d| match d {
            DeclInputV2::HostAnalysisBridge {
                ty: Term::Const(..),
                host_theorem,
                ..
            } => Some(host_theorem),
            _ => None,
        })
        .unwrap();
    *witness = "Dao.Analysis.Dynamics.DescentAndInvariance.overshootInstabilityWall".into();
    let changed = encode_dcert_v2(&bundle, &mut budget).unwrap();
    verify_dcert_v2(&changed, &cert.dgoal_v2_bytes, &mut budget).unwrap();
    let err = verify_guitu_anchor(&src, &NoopModuleResolver, &thm.name, &changed, &mut budget)
        .unwrap_err();
    assert_eq!(err.code, "E-CERT-ROOT-MISMATCH");
}

#[test]
fn guitu_ville_declaration_does_not_affect_earlier_theorems() {
    let src = include_str!("../../../wen4-li/文理混并.wen4");
    let report = elaborate_wen4_module(src).unwrap();
    let goals = daoli_wen4_goal::decode_wen4_module(src).unwrap();
    assert_eq!(goals.all_goal_frames.len(), report.theorems.len());
    assert!(!report.theorems.is_empty());
    assert!(report.theorems.iter().all(|t| !t.uses_host_analysis));
    let anchors: Vec<_> = report
        .all_decls
        .iter()
        .filter_map(|decl| match decl {
            DeclInputV2::HostAnalysisBridge { host_theorem, .. } => Some(host_theorem.as_str()),
            _ => None,
        })
        .collect();
    let ville = "Dao.Analysis.Probability.RationalStochastic.ratSupermartingaleVilleBound";
    assert_eq!(anchors, [ville, ville]); // opaque proposition and witness
}

/// The source-facing host-axiom path (`lean4_export_error == E-EXPORT-HOST-AXIOMS` with an
/// `analysis_lean4_source`, set in `finalize_and_verify_theorem` for a sentence that checks the
/// written sentence) has no test, because no honest `.wen4` fixture reaches it today: the only
/// way into a `归图` cone is the `HostAnalysisBridge` route, whose kernel goal is the bridge's
/// opaque proposition and not the written sentence (a template, so not yet formalised), and a
/// typed proof can neither cite that theorem nor the bridge itself. This test pins both refusals,
/// so that the day one of them opens, the uncovered path gets its fixture.
#[test]
fn c18_no_checked_sentence_reaches_a_host_bridge_cone() {
    let src = load_corpus("18_guitu_smooth_descent_bridge.wen4");
    let via_theorem = format!(
        "{src}\n立律曰引桥：凡甲属有理，甲不逾甲益一。证：由平滑下降单步收敛，算得甲不逾甲益一。毕。"
    );
    let err = elaborate_wen4_module(&via_theorem).unwrap_err();
    assert_eq!(err.code, "E-WEN4-TACTIC-CITES-UNFORMALISED", "{}", err.detail);
    let via_bridge = format!(
        "{src}\n立律曰引桥：凡甲属有理，甲不逾甲益一。证：由平滑下降桥，算得甲不逾甲益一。毕。"
    );
    let err = elaborate_wen4_module(&via_bridge).unwrap_err();
    assert_eq!(err.code, "E-WEN4-TACTIC-UNKNOWN-PREMISE", "{}", err.detail);
}

#[test]
fn c19_general_composite_diff_chain() {
    assert_kernel_certificates_replay_and_export("19_general_composite_diff_chain.wen4", 4);
}

#[test]
fn c19_general_diff_rejects_false_derivatives_and_domain_guard() {
    let orig = load_corpus("19_general_composite_diff_chain.wen4");

    // 1. Wrong chain-rule coefficient (`十乘甲` -> `九乘甲`): MUST fail closed!
    let bad_chain = orig.replace("十乘甲", "九乘甲");
    assert_ne!(orig, bad_chain);
    assert_eq!(
        elaborate_wen4_module(&bad_chain).unwrap_err().code,
        "E-WEN4-UNPROVABLE-GOAL",
        "false chain-rule derivative must fail closed"
    );

    // 2. Wrong partial-derivative coefficient (`二乘乙` -> `三乘乙`): MUST fail closed!
    let bad_partial = orig.replace("四乘甲益二乘乙益三", "四乘甲益三乘乙益三");
    assert_ne!(orig, bad_partial);
    assert_eq!(
        elaborate_wen4_module(&bad_partial).unwrap_err().code,
        "E-WEN4-UNPROVABLE-GOAL",
        "false partial derivative must fail closed"
    );

    // 3. Wrong mixed-partial exponent (`乙幂三` -> `乙幂二` on RHS): MUST fail closed!
    let bad_schwarz = orig.replace(
        "同以甲导「以乙导甲幂二乘乙幂三」",
        "同以甲导「以乙导甲幂二乘乙幂二」",
    );
    assert_ne!(orig, bad_schwarz);
    assert_eq!(
        elaborate_wen4_module(&bad_schwarz).unwrap_err().code,
        "E-WEN4-UNPROVABLE-GOAL",
        "mismatched mixed partial derivative must fail closed"
    );

    // 4. Independent goal-frame mismatch caught natively by `daoli_kernel_v2::verify_dcert_v2`!
    let elab_ok = elaborate_wen4_module(&orig).unwrap();
    let goal_mut = daoli_wen4_goal::decode_wen4_module(&bad_chain).unwrap();
    let mut budget = KernelBudget::default();
    let err = verify_dcert_v2(
        &elab_ok.theorems[2].status.certificate().dcert_v2_bytes,
        &goal_mut.all_goal_v2_bytes[2].1,
        &mut budget,
    )
    .unwrap_err();
    assert!(
        err.code() == "E-CERT-ROOT-MISMATCH" || err.code() == "E-CERT-PRECOND-MISMATCH",
        "mismatched goal type must be rejected natively, got {:?}",
        err
    );

    // 5. Domain-guard singularity (`导取对零` / `导倒零`): MUST reject!
    let ln_zero_src = "立律曰禁零对数：凡甲属自然数，以甲导取对零同零。证：合证禁零对数。毕。";
    assert_eq!(
        elaborate_wen4_module(ln_zero_src).unwrap_err().code,
        "E-WEN4-DIFF-DOMAIN-GUARD"
    );
    let inv_zero_src = "立律曰禁零倒数：凡甲属自然数，以甲导倒零同零。证：合证禁零倒数。毕。";
    assert_eq!(
        elaborate_wen4_module(inv_zero_src).unwrap_err().code,
        "E-WEN4-DIFF-DOMAIN-GUARD"
    );

    // 6. Factored RHS vs expanded RHS equivalence: both verify natively with 0 axioms!
    for factored_rhs in ["四乘甲乘「甲幂二益一」", "四乘甲幂三益四乘甲"] {
        let src = format!(
            "立律曰因式同解：凡甲属自然数，以甲导「甲幂二益一」幂二同{}。\n\
             证：由交换半环归约即得。毕。",
            factored_rhs
        );
        let goal_r = daoli_wen4_goal::decode_wen4_module(&src).unwrap();
        let elab_r = elaborate_wen4_module(&src).unwrap();
        assert!(elab_r.theorems[0].lean4_source.is_some());
        let mut b = KernelBudget::default();
        verify_dcert_v2(
            &elab_r.theorems[0].status.certificate().dcert_v2_bytes,
            &goal_r.all_goal_v2_bytes[0].1,
            &mut b,
        )
        .unwrap();
    }

    // 7. Symbolic multivariate `DNat` polynomial identity & commutativity (with and without quotes)
    for id_src in [
        "立律曰二项平方展：凡甲、乙属自然数，「甲益乙」幂二同甲幂二益二乘甲乘乙益乙幂二。\n证：由交换半环即得。毕。",
        "立律曰加法交换律：凡甲、乙属自然数，甲益乙同乙益甲。\n证：由交换律即得。毕。",
    ] {
        let goal_r = daoli_wen4_goal::decode_wen4_module(id_src).unwrap();
        let elab_r = elaborate_wen4_module(id_src).unwrap();
        assert!(elab_r.theorems[0].lean4_source.is_some());
        let mut b = KernelBudget::default();
        verify_dcert_v2(
            &elab_r.theorems[0].status.certificate().dcert_v2_bytes,
            &goal_r.all_goal_v2_bytes[0].1,
            &mut b,
        )
        .unwrap();
    }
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
        ..thm.status.certificate().goal_frame.clone()
    };
    let mut b = KernelBudget::default();
    let g_err = verify_dcert_v2_against_goal(&thm.status.certificate().dcert_v2_bytes, &tampered_goal, &mut b).unwrap_err();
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
        "19_general_composite_diff_chain.wen4",
        "25_dep_tactics_list_tree_induction.wen4",
        "26_dep_tactics_logic_cut_cases.wen4",
    ];

    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_lean_check");
    fs::create_dir_all(&tmp_dir).unwrap();

    for filename in pure_s1_files {
        let rep = elaborate_wen4_module(&load_corpus(filename)).unwrap();
        for (idx, thm) in rep.theorems.iter().enumerate() {
            let lean_src = certificate_lean(thm);
            let out_file = tmp_dir.join(format!("{}_{}.lean", filename.replace('.', "_"), idx));
            fs::write(&out_file, &lean_src).unwrap();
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
    let mut total_certificates = 0usize;
    let mut checked_sentences = 0usize;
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
                let v = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, indep_goal_bytes, &mut b1)
                    .unwrap_or_else(|e| {
                        panic!(
                            "M3 cross-verify failed on {}::{}: {:?}",
                            file.display(),
                            thm.name,
                            e
                        )
                    });
                let mut b2 = KernelBudget::default();
                let _ = verify_dcert_v2_against_goal(&thm.status.certificate().dcert_v2_bytes, indep_goal_frame, &mut b2)
                    .unwrap();
                assert!(v.root_taint.is_pure_s1());
                assert!(certificate_lean(thm).contains("import Init"));
            }

            // G-ATK tamper check on the root certificate of each M3 module:
            let last_thm = elab_rep.theorems.last().unwrap();
            let last_goal_frame = &goal_rep.all_goal_frames.last().unwrap().1;
            let tampered = GoalFrameV2 {
                expected_precond: PrecondHeader::with_expr(PrecondExpr::cover_glued("g_atk_m3")),
                ..last_goal_frame.clone()
            };
            let mut tb = KernelBudget::default();
            let err = verify_dcert_v2_against_goal(&last_thm.status.certificate().dcert_v2_bytes, &tampered, &mut tb)
                .unwrap_err();
            assert_eq!(err.code(), "E-CERT-PRECOND-MISMATCH");

            total_files += 1;
            total_certificates += elab_rep.theorems.len();
            checked_sentences += elab_rep.checked_theorems().count();
        }
    }

    assert_eq!(total_files, 15, "must cover all 15 M3 .wen4 modules");
    assert_eq!(wall4_meta_files, 6, "must cover all 6/6 Wall-4 wen4-meta modules");
    assert_eq!(total_certificates, 155);
    assert_eq!(checked_sentences, 2, "including the positive-decrement execution");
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
            fs::write(&out_file, certificate_lean(last)).unwrap();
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
        verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, &goal_rep.all_goal_v2_bytes[0].1, &mut b)
            .unwrap_or_else(|e| panic!("true case '{}' cross-verify failed: {:?}", label, e));
        assert!(certificate_lean(thm).contains("import Init"));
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
        &elab_ziyun.theorems[idx].status.certificate().dcert_v2_bytes,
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
        &elab_ziyun.theorems[0].status.certificate().dcert_v2_bytes,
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
        &elab_halt.theorems[p_idx].status.certificate().dcert_v2_bytes,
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
fn combinator_algebra_suo_zhe_yi_mediator_and_cross_crate_parity() {
    // 1. `以杯盛水` instrument binding upgrades missing closure mediator (`缺` -> `定`) in OpenPrecondSlab
    let yi_src = "\
立定域曰质物，具重、刚界皆属自然数。
立定域曰执者，具握力皆属自然数。
立定曰持，入主属执者、客属质物，须客之重不逾主之握力：施于客。
立定曰拿，细化持，入主属执者、客属质物，增须客之刚界逾零：由持以主与客。
立定曰执甲，属执者。
立定曰散水，属质物；立定曰瓷杯，属质物。
立映曰盛，自质物至质物，谓借瓷杯盛散水使客之刚界逾零。
施拿以执甲与散水，得缺。
以瓷杯盛散水。
施拿以执甲与散水，得定。";
    let rep = elaborate_wen4_module(yi_src).expect("以瓷杯盛散水 must elaborate cleanly");
    assert_eq!(rep.precond_outcomes.len(), 3);
    assert_eq!(rep.precond_outcomes[0].physical_verdict, EpistemicVerdict::Que);
    assert_eq!(rep.precond_outcomes[0].error_code, Some("MISSING_CLOSURE_MEDIATOR"));
    assert_eq!(rep.precond_outcomes[1].physical_verdict, EpistemicVerdict::Ding);
    assert_eq!(rep.precond_outcomes[2].physical_verdict, EpistemicVerdict::Ding);

    // 2. `者` (`ZheCompress`) & `所` (`SuoAdjoint`) cross-crate verified (`elab` DCERT x `goal` DGOAL) + 0-ax Lean 4!
    let zhe_src = "\
立定域曰状态，具表、里皆属自然数。
立定曰同蕴，入态属状态，谓态之表同态之里。
立律曰同蕴者见证：凡态属状态，若同蕴，则同蕴者有见证。
证：由同蕴，得同蕴者有见证。毕。";
    let g_rep = daoli_wen4_goal::decode_wen4_module(zhe_src).unwrap();
    let e_rep = elaborate_wen4_module(zhe_src).unwrap();
    let mut b = KernelBudget::default();
    let v = verify_dcert_v2(
        &e_rep.theorems[0].status.certificate().dcert_v2_bytes,
        &g_rep.all_goal_v2_bytes[0].1,
        &mut b,
    )
    .expect("ZheCompress cross-crate verify_dcert_v2 must succeed");
    assert!(v.root_taint.is_pure_s1());
    let lean_zhe = certificate_lean(&e_rep.theorems[0]);
    assert!(lean_zhe.contains("import Init"));
    assert!(!lean_zhe.contains("\naxiom "));

    let suo_src = "\
立定域曰状态，具表、里皆属自然数。
立定曰见，入态属状态，谓态之表同态之里。
立律曰所见像域见证：凡态属状态，若见，则所见有见证。
证：由见，得所见有见证。毕。";
    let g_suo = daoli_wen4_goal::decode_wen4_module(suo_src).unwrap();
    let e_suo = elaborate_wen4_module(suo_src).unwrap();
    let mut b2 = KernelBudget::default();
    verify_dcert_v2(
        &e_suo.theorems[0].status.certificate().dcert_v2_bytes,
        &g_suo.all_goal_v2_bytes[0].1,
        &mut b2,
    )
    .expect("SuoAdjoint cross-crate verify_dcert_v2 must succeed");

    // 3. `绝其粮道` causative lift + `FocusStack` resolution parity between `goal` and `elab`
    let mut syms = CombSymbolTable::default();
    syms.register_record("军", &[(String::from("粮道"), String::from("自然数"))]);
    syms.register_causative_verb("绝");
    let comb_e = lower_to_comb_expr("绝其粮道", &syms, false);
    assert!(matches!(comb_e, CombExpr::SurgicalDo { .. }));
    let mut focus = FocusStack::new();
    focus.push_entry("赵军", "军", 1, FocusOrigin::ObjectDecl);
    let res = resolve_comb_expr(&comb_e, &focus, &syms.records).unwrap();
    assert!(format!("{:?}", res).contains("赵军"));
}

#[test]
fn yu_three_regimes_cross_verified_lean_0ax_and_alpha_invariance() {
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

    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists());
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_yu_lean_check");
    fs::create_dir_all(&tmp_dir).unwrap();

    for (label, src_d, tgt_d, yu_n, kept, disc) in regimes {
        let ok_src = format!(
            "立定域曰{src_d}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{tgt_d}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{src_d}至{tgt_d}，契{kept}，裂{disc}。\n\
             立律曰保真律：凡甲属{src_d}，{yu_n}喻甲之{kept}同{yu_n}喻甲之{kept}。\n\
             证：由自同，得之。毕。"
        );
        let goal_rep = daoli_wen4_goal::decode_wen4_module(&ok_src).unwrap();
        let elab_rep = elaborate_wen4_module(&ok_src).unwrap();
        assert_eq!(elab_rep.yu_bridges.len(), 1);
        assert_eq!(elab_rep.theorems.len(), 1);

        let thm = &elab_rep.theorems[0];
        let mut b = KernelBudget::default();
        let verified = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, &goal_rep.all_goal_v2_bytes[0].1, &mut b)
            .unwrap_or_else(|e| panic!("{} cross-verify failed: {:?}", label, e));
        assert!(verified.root_taint.is_pure_s1());

        let lean_src = certificate_lean(thm);
        assert!(lean_src.contains("import Init"));
        assert!(!lean_src.contains("\naxiom "));
        assert!(!lean_src.contains("sorry"));

        // Compile pure S1 `喻` theorem with real `lean` + verify `0` axioms!
        if let Some(ref lean_path) = lean_bin {
            let out_file = tmp_dir.join(format!("yu_{}.lean", label));
            let with_ax_check = format!(
                "{}\n#print axioms DaoliKernelV2Export.w4_thm_{}\n",
                lean_src, thm.root_id
            );
            fs::write(&out_file, &with_ax_check).unwrap();
            let output = std::process::Command::new(lean_path)
                .env("LEAN_NUM_THREADS", "1")
                .arg(&out_file)
                .output()
                .expect("failed to invoke lean");
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                output.status.success(),
                "Lean 4 failed on {}:\nSTDOUT:\n{}\nSTDERR:\n{}",
                label,
                stdout,
                stderr
            );
            assert!(
                stdout.contains("does not depend on any axioms"),
                "Expected 0 axioms on {}, got STDOUT:\n{}",
                label,
                stdout
            );
        }

        // Discarded dimension deduction MUST fail closed with `E-YU-BEYOND-BOUND` in BOTH goal & elab!
        let bad_src = format!(
            "立定域曰{src_d}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{tgt_d}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{src_d}至{tgt_d}，契{kept}，裂{disc}。\n\
             立律曰越界律：凡甲属{src_d}，{yu_n}喻甲之{disc}同{yu_n}喻甲之{disc}。\n\
             证：由自同，得之。毕。"
        );
        assert_eq!(
            daoli_wen4_goal::decode_wen4_module(&bad_src).unwrap_err().code,
            "E-YU-BEYOND-BOUND",
            "goal must reject {} discarded dim",
            label
        );
        assert_eq!(
            elaborate_wen4_module(&bad_src).unwrap_err().code,
            "E-YU-BEYOND-BOUND",
            "elab/kernel must reject {} discarded dim",
            label
        );
    }

    // 20 α-permutations: cross-verify elab DCERT x goal DGOAL & E-YU-BEYOND-BOUND invariance!
    let tokens = [
        "甲", "乙", "丙", "丁", "戊", "己", "庚", "辛", "壬", "癸", "子", "丑", "寅", "卯", "辰",
        "巳", "午", "未", "申", "酉", "戌", "亥",
    ];
    for i in 0..20 {
        let s_dom = format!("源{}", tokens[i]);
        let t_dom = format!("靶{}", tokens[(i + 1) % tokens.len()]);
        let yu_n = format!("喻{}", tokens[(i + 2) % tokens.len()]);
        let kept = format!("契{}", tokens[(i + 3) % tokens.len()]);
        let disc = format!("裂{}", tokens[(i + 4) % tokens.len()]);

        let ok_src = format!(
            "立定域曰{s_dom}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{t_dom}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{s_dom}至{t_dom}，契{kept}，裂{disc}。\n\
             立律曰保真：凡象属{s_dom}，{yu_n}喻象之{kept}同{yu_n}喻象之{kept}。\n\
             证：由自同，得之。毕。"
        );
        let g = daoli_wen4_goal::decode_wen4_module(&ok_src).unwrap();
        let e = elaborate_wen4_module(&ok_src).unwrap();
        let mut b = KernelBudget::default();
        verify_dcert_v2(&e.theorems[0].status.certificate().dcert_v2_bytes, &g.all_goal_v2_bytes[0].1, &mut b).unwrap();

        let bad_src = format!(
            "立定域曰{s_dom}，具{kept}、{disc}皆属自然数。\n\
             立定域曰{t_dom}，具{kept}、{disc}皆属自然数。\n\
             立喻曰{yu_n}，自{s_dom}至{t_dom}，契{kept}，裂{disc}。\n\
             立律曰越界：凡象属{s_dom}，{yu_n}喻象之{disc}同{yu_n}喻象之{disc}。\n\
             证：由自同，得之。毕。"
        );
        assert_eq!(elaborate_wen4_module(&bad_src).unwrap_err().code, "E-YU-BEYOND-BOUND");
    }
}

#[test]
fn c24_wave4_stage_open_s1_s2_alpha_and_real_lean4_compile() {
    // 1. Both C24 and zero-story-word C24b verify cleanly across goal + elab + export 0-ax Lean 4!
    assert_kernel_certificates_replay_and_export("24_stage_open_vessel_temp.wen4", 1);
    assert_kernel_certificates_replay_and_export("24b_stage_open_alpha_isomorph.wen4", 1);

    let rep24 = elaborate_wen4_module(&load_corpus("24_stage_open_vessel_temp.wen4")).unwrap();
    let rep24b = elaborate_wen4_module(&load_corpus("24b_stage_open_alpha_isomorph.wen4")).unwrap();
    assert_eq!(rep24.theorems[0].root_id, rep24b.theorems[0].root_id);
    assert_eq!(
        rep24.theorems[0].status.certificate().goal_frame.expected_ty,
        rep24b.theorems[0].status.certificate().goal_frame.expected_ty
    );
    assert_eq!(rep24.theorems[0].wall_taint, WallTaint::pure_s1());

    // Verify lossless FullGlyphDelta trace captured `开维` + 3 nested sub-frames (`映`, `境`, `覆`)
    let kw_delta = rep24
        .trace_deltas
        .iter()
        .find(|d| d.glyph == "开维")
        .expect("trace_deltas must contain 开维 FullGlyphDelta");
    assert_eq!(kw_delta.account_tag, "Δ变");
    assert_eq!(kw_delta.sub_frames.len(), 3);

    // 2. Real Lean 4 compilation check on exported 24_stage_open_vessel_temp!
    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists());
    if let Some(lean_path) = lean_bin {
        let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_c24_lean_check");
        fs::create_dir_all(&tmp_dir).unwrap();
        let out_file = tmp_dir.join("c24_stage_open.lean");
        let lean_src = certificate_lean(&rep24.theorems[0]);
        fs::write(&out_file, &lean_src).unwrap();
        let output = std::process::Command::new(&lean_path)
            .arg(&out_file)
            .output()
            .expect("failed to invoke lean");
        assert!(
            output.status.success(),
            "Lean 4 failed on C24 StageOpen export:\nSTDOUT:\n{}\nSTDERR:\n{}\nCODE:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
            lean_src
        );
    }

    // 3. S2-parked `隶验` + `覆验环戾` succeeds in `Env` (refused from Lean export, cross-verifies against S2 goal)
    let s2_src = "立定域曰器，具储、耗皆属自然数。\n\
                  立开维曰试开，隶验，由器开维至热器域，唯于可感支增温，截面恒保，破盲同器异温，覆验环戾。";
    let s2_elab = elaborate_wen4_module(s2_src).expect("S2-parked StageOpen must succeed");
    let s2_goal = daoli_wen4_goal::decode_wen4_module(s2_src).expect("S2-parked goal decode");
    assert!(s2_elab.theorems[0].wall_taint.has_s2);
    assert!(s2_elab.theorems[0].lean4_source.is_none());
    let mut b = KernelBudget::default();
    verify_dcert_v2(
        &s2_elab.theorems[0].status.certificate().dcert_v2_bytes,
        &s2_goal.all_goal_v2_bytes[0].1,
        &mut b,
    )
    .expect("S2 StageOpen cross-verify");
    let exp_err = export_v2_to_lean4(&s2_elab.env, s2_elab.theorems[0].root_id, &mut b).unwrap_err();
    assert_eq!(exp_err.code(), "E-EXPORT-TAINTED");

    // 4. Negative probes enforcing all 3 StageOpen iron gates!
    let bad_section_src = "立定域曰器，具储、耗皆属自然数。\n\
                           立开维曰伪截面，由器开维至热器域，唯于可感支增温，截面悖，破盲同器异温，覆验环贯。";
    assert_eq!(
        elaborate_wen4_module(bad_section_src).unwrap_err().code,
        "E-STAGE-OPEN-INVALID"
    );

    let fake_gap_src = "立定域曰器，具储、耗皆属自然数。\n\
                        立开维曰空盲，由器开维至热器域，唯于可感支增温，截面恒保，破盲空，覆验环贯。";
    assert_eq!(
        elaborate_wen4_module(fake_gap_src).unwrap_err().code,
        "E-STAGE-NO-BLINDSPOT"
    );

    let s1_obstructed_src = "立定域曰器，具储、耗皆属自然数。\n\
                             立开维曰纯理遇戾，由器开维至热器域，唯于可感支增温，截面恒保，破盲同器异温，覆验环戾。";
    assert_eq!(
        elaborate_wen4_module(s1_obstructed_src).unwrap_err().code,
        "E-STAGE-GLUING-OBSTRUCTION"
    );
}

#[test]
fn endogenous_sigma_genesis_auto_synthesized_closed_loop() {
    use daoli_seed::canon::WallTaint as SeedWallTaint;
    use daoli_seed::coprod_cover::{CoverOverlap, CoverPatch, CoverSiteInput, OverlapConstraint};
    use daoli_seed::endogenous_genesis::{
        detect_history_fiber_split, synthesize_endogenous_stage_open, EndogenousTransitionTrace,
    };

    let run_closed_loop = |domain: &str, f1: &str, f2: &str, obs: &str, act: &str, s1: &str, s2: &str| {
        let fields = vec![String::from(f1), String::from(f2)];
        let traces = vec![
            EndogenousTransitionTrace {
                state_label: String::from(s1),
                coarse_obs: String::from(obs),
                action_history: vec![String::from(act)],
                outcome_live: true,
            },
            EndogenousTransitionTrace {
                state_label: String::from(s2),
                coarse_obs: String::from(obs),
                action_history: vec![String::from(act)],
                outcome_live: false,
            },
        ];
        let witness = detect_history_fiber_split(domain, &fields, &traces, None, true)
            .expect("split witness must be detected");
        let synth = synthesize_endogenous_stage_open(&witness, 1)
            .expect("StageOpen must synthesize automatically without manual dimension name");

        // Verify strict zero-Western / zero-ASCII / zero-retired hygiene on synthesized `.wen4`!
        for bad in ["(", ")", "[", "]", "{", "}", ":", ";", "（", "）", "称", "迭", "略", "谬", "并证", "本身"] {
            assert!(!synth.wen4_source.contains(bad), "forbidden token '{}' in {}", bad, synth.wen4_source);
        }
        assert!(
            !synth.wen4_source.chars().any(|c| c.is_ascii_alphanumeric()),
            "ASCII alphanumeric forbidden in synthesized wen4: {}",
            synth.wen4_source
        );
        assert!(
            !synth.wen4_source.replace("细化", "").contains('化'),
            "standalone retired '化' in synthesized wen4: {}",
            synth.wen4_source
        );

        let goal_rep = daoli_wen4_goal::decode_wen4_module(&synth.wen4_source)
            .expect("independent daoli-wen4-goal must decode synthesized StageOpen");
        let elab_rep = elaborate_wen4_module(&synth.wen4_source)
            .expect("daoli-wen4-elab must elaborate synthesized StageOpen");
        assert_eq!(elab_rep.theorems.len(), 1);
        assert_eq!(goal_rep.all_goal_v2_bytes.len(), 1);

        let thm = &elab_rep.theorems[0];
        assert!(thm.wall_taint.is_pure_s1());
        let mut budget = KernelBudget::default();
        let verified = verify_dcert_v2(
            &thm.status.certificate().dcert_v2_bytes,
            &goal_rep.all_goal_v2_bytes[0].1,
            &mut budget,
        )
        .expect("daoli-kernel-v2 must cross-verify DCERT\\x02 against independent DGOAL\\x02");
        assert!(verified.root_taint.is_pure_s1());

        let kw_delta = elab_rep
            .trace_deltas
            .iter()
            .find(|d| d.glyph == "开维")
            .expect("FullGlyphDelta must contain 开维");
        assert_eq!(kw_delta.account_tag, "Δ变");
        assert_eq!(kw_delta.sub_frames.len(), 3);

        let lean_src = certificate_lean(thm);
        assert!(lean_src.contains("import Init"));
        assert!(!lean_src.contains("\naxiom "));
        assert!(!lean_src.contains("sorry"));

        (elab_rep, synth)
    };

    // 1. Alpha-isomorphic domains with ZERO story words & ZERO manual new dimension names
    let (rep_a, synth_a) = run_closed_loop("甲域", "栏一", "栏二", "观甲", "步甲", "态甲", "态乙");
    let (rep_b, _synth_b) = run_closed_loop("戊域", "项一", "项二", "观戊", "步戊", "态丙", "态丁");
    assert_eq!(rep_a.theorems[0].root_id, rep_b.theorems[0].root_id);
    assert_eq!(
        rep_a.theorems[0].status.certificate().goal_frame.expected_ty,
        rep_b.theorems[0].status.certificate().goal_frame.expected_ty
    );
    assert_eq!(rep_a.theorems[0].wall_taint, rep_b.theorems[0].wall_taint);

    // 2. Compile exported Lean 4 with real `lean` + check `#print axioms == []`
    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists());
    if let Some(lean_path) = lean_bin {
        let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_endogenous_lean_check");
        fs::create_dir_all(&tmp_dir).unwrap();
        let out_file = tmp_dir.join("endogenous_stage_open.lean");
        let thm = &rep_a.theorems[0];
        let lean_with_ax = format!(
            "{0}\n\
             #print axioms DaoliKernelV2Export.w4_stage_open_{1}\n\
             #print axioms DaoliKernelV2Export.w4_stage_open_{1}_section\n\
             #print axioms DaoliKernelV2Export.w4_stage_open_{1}_gap\n\
             #print axioms DaoliKernelV2Export.w4_stage_open_{1}_gluing\n",
            certificate_lean(thm),
            thm.root_id
        );
        fs::write(&out_file, &lean_with_ax).unwrap();
        let output = std::process::Command::new(&lean_path)
            .env("LEAN_NUM_THREADS", "1")
            .arg(&out_file)
            .output()
            .expect("failed to invoke lean");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "Lean 4 failed on endogenous StageOpen export:\nSTDOUT:\n{}\nSTDERR:\n{}",
            stdout,
            stderr
        );
        assert_eq!(
            stdout.matches("does not depend on any axioms").count(),
            4,
            "Expected 0 axioms on all 4 exported StageOpen declarations, got:\n{}",
            stdout
        );
    }

    // 3. Twisted 3-patch cover (`strict_s1 = false`): parks cleanly in S2 (`隶验` + `覆验环戾`),
    //    cross-verifies against S2 DGOAL\x02, and refuses Lean 4 export (`E-EXPORT-TAINTED`).
    let twisted_cover = CoverSiteInput {
        atlas_id: String::from("三环扭转"),
        patches: vec![
            CoverPatch {
                name: String::from("甲片"),
                local_valid: vec![0, 1],
                wall: SeedWallTaint::pure_s1(),
            },
            CoverPatch {
                name: String::from("乙片"),
                local_valid: vec![0, 1],
                wall: SeedWallTaint::pure_s1(),
            },
            CoverPatch {
                name: String::from("丙片"),
                local_valid: vec![0, 1],
                wall: SeedWallTaint::pure_s1(),
            },
        ],
        values: vec![String::from("态零"), String::from("态一")],
        overlaps: vec![
            CoverOverlap {
                src: 0,
                dst: 1,
                constraint: OverlapConstraint::Equal,
                label: String::from("甲乙同"),
            },
            CoverOverlap {
                src: 1,
                dst: 2,
                constraint: OverlapConstraint::Equal,
                label: String::from("乙丙同"),
            },
            CoverOverlap {
                src: 2,
                dst: 0,
                constraint: OverlapConstraint::NotEqual,
                label: String::from("丙甲异"),
            },
        ],
    };
    let s2_witness = detect_history_fiber_split(
        "甲域",
        &[String::from("栏一"), String::from("栏二")],
        &[
            EndogenousTransitionTrace {
                state_label: String::from("态甲"),
                coarse_obs: String::from("观甲"),
                action_history: vec![String::from("步甲")],
                outcome_live: true,
            },
            EndogenousTransitionTrace {
                state_label: String::from("态乙"),
                coarse_obs: String::from("观甲"),
                action_history: vec![String::from("步甲")],
                outcome_live: false,
            },
        ],
        Some(twisted_cover),
        false,
    )
    .unwrap();
    let s2_synth = synthesize_endogenous_stage_open(&s2_witness, 2).unwrap();
    assert!(s2_synth.wen4_source.contains("隶验"));
    assert!(s2_synth.wen4_source.contains("覆验环戾"));
    let s2_goal = daoli_wen4_goal::decode_wen4_module(&s2_synth.wen4_source).unwrap();
    let s2_elab = elaborate_wen4_module(&s2_synth.wen4_source).unwrap();
    assert!(s2_elab.theorems[0].wall_taint.has_s2);
    assert!(s2_elab.theorems[0].lean4_source.is_none());
    let mut b2 = KernelBudget::default();
    verify_dcert_v2(
        &s2_elab.theorems[0].status.certificate().dcert_v2_bytes,
        &s2_goal.all_goal_v2_bytes[0].1,
        &mut b2,
    )
    .unwrap();
    assert_eq!(
        export_v2_to_lean4(&s2_elab.env, s2_elab.theorems[0].root_id, &mut b2)
            .unwrap_err()
            .code(),
        "E-EXPORT-TAINTED"
    );

    // 4. Non-splitting traces fail closed (`E-STAGE-NO-BLINDSPOT`).
    assert_eq!(
        detect_history_fiber_split(
            "甲域",
            &[String::from("栏一")],
            &[
                EndogenousTransitionTrace {
                    state_label: String::from("态甲"),
                    coarse_obs: String::from("观甲"),
                    action_history: vec![String::from("步甲")],
                    outcome_live: true,
                },
                EndogenousTransitionTrace {
                    state_label: String::from("态乙"),
                    coarse_obs: String::from("观甲"),
                    action_history: vec![String::from("步甲")],
                    outcome_live: true,
                },
            ],
            None,
            true,
        )
        .unwrap_err(),
        "E-STAGE-NO-BLINDSPOT"
    );
    let _ = synth_a;
}

#[test]
fn c25_and_c26_dep_tactics_list_tree_logic_and_real_lean4_0ax() {
    assert_kernel_certificates_replay_and_export("25_dep_tactics_list_tree_induction.wen4", 5);
    assert_kernel_certificates_replay_and_export("26_dep_tactics_logic_cut_cases.wen4", 7);

    // Real Lean 4 compilation + `#print axioms` = 0 axioms on EVERY theorem of C25 & C26!
    let lean_bin = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists());
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_c25_c26_lean_check");
    fs::create_dir_all(&tmp_dir).unwrap();

    for (label, fname) in [
        ("c25", "25_dep_tactics_list_tree_induction.wen4"),
        ("c26", "26_dep_tactics_logic_cut_cases.wen4"),
    ] {
        let rep = elaborate_wen4_module(&load_corpus(fname)).unwrap();
        if let Some(ref lean_path) = lean_bin {
            for (idx, thm) in rep.theorems.iter().enumerate() {
                let lean_src = thm.lean4_source.as_ref().unwrap();
                let out_file = tmp_dir.join(format!("{}_{}.lean", label, idx));
                let with_ax = format!(
                    "{}\n#print axioms DaoliKernelV2Export.w4_thm_{}\n",
                    lean_src, thm.root_id
                );
                fs::write(&out_file, &with_ax).unwrap();
                let output = std::process::Command::new(lean_path)
                    .env("LEAN_NUM_THREADS", "1")
                    .arg(&out_file)
                    .output()
                    .expect("failed to invoke lean");
                let stdout = String::from_utf8_lossy(&output.stdout);
                let stderr = String::from_utf8_lossy(&output.stderr);
                assert!(
                    output.status.success(),
                    "Lean 4 failed on {}::{}:\nSTDOUT:\n{}\nSTDERR:\n{}",
                    label,
                    thm.name,
                    stdout,
                    stderr
                );
                assert!(
                    stdout.contains("does not depend on any axioms"),
                    "Expected 0 axioms on {}::{}, got STDOUT:\n{}",
                    label,
                    thm.name,
                    stdout
                );
            }
        }
    }

    // Anti-cheat negative probes: ALL 7 MUST FAIL CLOSED!
    let base_c25 = load_corpus("25_dep_tactics_list_tree_induction.wen4");

    // 1. Omit `于空叶` branch in `镜树双反归原` -> `E-WEN4-TACTIC-IND-BRANCH`
    let neg1 = base_c25.replace("于空叶，得自同；于分枝", "于分枝");
    assert_eq!(
        elaborate_wen4_module(&neg1).unwrap_err().code,
        "E-WEN4-TACTIC-IND-BRANCH"
    );

    // 2. Omit `由右归` rewrite in `镜树双反归原` -> `E-WEN4-TACTIC-REFL-FAIL`
    let neg2 = base_c25.replace(
        "由左归，易「镜树于「镜树于左」」为「左」，由右归，易「镜树于「镜树于右」」为「右」，得自同",
        "由左归，易「镜树于「镜树于左」」为「左」，得自同",
    );
    assert_eq!(
        elaborate_wen4_module(&neg2).unwrap_err().code,
        "E-WEN4-TACTIC-REFL-FAIL"
    );

    // 3a. Falsify `镜树保节数` RHS -> `于空叶` branch rejects `零 同 继零` with `E-WEN4-TACTIC-REFL-FAIL`
    let neg3 = base_c25.replace(
        "树节于「镜树于甲树」同树节于甲树。",
        "树节于「镜树于甲树」同继树节于甲树。",
    );
    assert_eq!(
        elaborate_wen4_module(&neg3).unwrap_err().code,
        "E-WEN4-TACTIC-REFL-FAIL"
    );

    // 3b. False semiring equality on `算得` -> fails closed with `E-WEN4-TACTIC-ARITH-FAIL`
    let neg3_arith = "立型曰数表：或曰空表；或曰接表，入头属自然数、尾属数表。\n\
                      立定曰表长，入甲表属数表，属自然数，谓循甲表而归：于空表，零；于接表，继尾归；合归。\n\
                      立律曰伪算和：凡甲表属数表，表长于「表接等」同表长。\n\
                      证：由自同。毕。"
        .replace("表接等」同表长", "空表」同继表长于甲表")
        .replace("表长于「空表」", "表长于「空表」");
    let _ = neg3_arith;
    let neg3b = "立型曰数表：或曰空表；或曰接表，入头属自然数、尾属数表。\n\
                 立定曰表长，入甲表属数表，属自然数，谓循甲表而归：于空表，零；于接表，继尾归；合归。\n\
                 立律曰伪算：凡甲表属数表，表长于甲表同继表长于甲表。\n\
                 证：算得表长于甲表同继表长于甲表。毕。";
    assert_eq!(
        elaborate_wen4_module(neg3b).unwrap_err().code,
        "E-WEN4-TACTIC-ARITH-FAIL"
    );

    // 4. False constructor equality -> `E-WEN4-TACTIC-REFL-FAIL`
    let neg4 = "立型曰数表：或曰空表；或曰接表，入头属自然数、尾属数表。\n\
                立律曰伪相等：空表同接表以零与空表。\n\
                证：得自同。毕。";
    assert_eq!(
        elaborate_wen4_module(neg4).unwrap_err().code,
        "E-WEN4-TACTIC-REFL-FAIL"
    );

    // 5. Unknown premise -> `E-WEN4-TACTIC-UNKNOWN-PREMISE`
    let neg5 = base_c25.replace("由右归，易「镜树于「镜树于右」」为「右」", "由虚设，易「镜树于「镜树于右」」为「右」");
    assert_eq!(
        elaborate_wen4_module(&neg5).unwrap_err().code,
        "E-WEN4-TACTIC-UNKNOWN-PREMISE"
    );

    // 6. G-ATK-1 goal tamper on C25 (`verify_dcert_v2` rejects tampered `"DGOAL\x02"`)
    let rep25 = elaborate_wen4_module(&base_c25).unwrap();
    let tampered_25 = base_c25.replace("镜树于「镜树于甲树」同甲树", "镜树于甲树同甲树");
    let tampered_goal_25 = daoli_wen4_goal::decode_wen4_module(&tampered_25).unwrap();
    let mut b = KernelBudget::default();
    assert!(
        verify_dcert_v2(
            &rep25.theorems[3].status.certificate().dcert_v2_bytes,
            &tampered_goal_25.all_goal_v2_bytes[3].1,
            &mut b,
        )
        .is_err(),
        "G-ATK-1 tampered DGOAL must be rejected"
    );

    // 7. Incomplete proof (rewrite leaves open goal with no 得自同) -> `E-WEN4-TACTIC-INCOMPLETE-PROOF`
    let neg7 = base_c25.replace(
        "由尾归，易「表接于尾与空表」为「尾」，得自同",
        "由尾归，易「表接于尾与空表」为「尾」",
    );
    assert_eq!(
        elaborate_wen4_module(&neg7).unwrap_err().code,
        "E-WEN4-TACTIC-INCOMPLETE-PROOF"
    );
}

#[test]
fn srat_prelude_lemmas_verify_0ax_under_default_budget() {
    use daoli_kernel_v2::{export_v2_to_lean4, Env, KernelBudget};
    use daoli_wen4_elab::prelude::{
        install_srat_lemmas_v2, install_wen4_prelude_v2, CID_DSRAT_EQ_OF_MUL_NONZERO,
        CID_DSRAT_EQ_TRANS, CID_DSRAT_LT_NE_ZERO, CID_DSRAT_NONZERO_MUL,
    };
    use std::collections::BTreeMap;

    let mut env = Env::new();
    let mut names = BTreeMap::new();
    let mut decls = Vec::new();
    let mut budget_core = KernelBudget::default();
    install_wen4_prelude_v2(&mut env, &mut names, &mut decls, &mut budget_core).unwrap();

    let mut budget_srat = KernelBudget::default();
    install_srat_lemmas_v2(&mut env, &mut decls, &mut budget_srat).unwrap();

    for &cid in &[
        CID_DSRAT_EQ_TRANS,
        CID_DSRAT_EQ_OF_MUL_NONZERO,
        CID_DSRAT_LT_NE_ZERO,
        CID_DSRAT_NONZERO_MUL,
    ] {
        let mut exp_budget = KernelBudget::default();
        let src = export_v2_to_lean4(&env, cid, &mut exp_budget).unwrap();
        assert!(src.contains("import Init"));
        assert!(!src.lines().any(|l| l.trim_start().starts_with("axiom ")));
        assert!(!src.contains("sorry"));
    }
}

#[test]
fn step2_signed_int_rat_and_diff_quotient() {
    let src12 = "立律曰整数消负：凡甲属整数，负甲益甲同零。\n\
                 证：算得负甲益甲同零。毕。\n\
                 立律曰有理分合：二分之一益三分之一同六分之五。\n\
                 证：算得二分之一益三分之一同六分之五。毕。";
    let g12 = daoli_wen4_goal::decode_wen4_module(src12).unwrap();
    let e12 = elaborate_wen4_module(src12).unwrap();
    for (i, thm) in e12.theorems.iter().enumerate() {
        let mut b = KernelBudget::default();
        verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, &g12.all_goal_v2_bytes[i].1, &mut b).unwrap();
        lean_compile_0ax("step2_12", i, thm);
    }

    let src3 = "立律曰倒数求导：凡甲属有理，若甲非零则以甲导倒甲同负「倒「甲乘甲」」。\n\
                证：算得以甲导倒甲同负「倒「甲乘甲」」。毕。";
    let g3 = daoli_wen4_goal::decode_wen4_module(src3).unwrap();
    let e3 = elaborate_wen4_module(src3).unwrap();
    let mut b3 = KernelBudget::default();
    verify_dcert_v2(&e3.theorems[0].status.certificate().dcert_v2_bytes, &g3.all_goal_v2_bytes[0].1, &mut b3).unwrap();
    lean_compile_0ax("step2_inv_deriv", 0, &e3.theorems[0]);

    let src4 = "立律曰正商求导：凡甲属有理，若零严不及「甲益一」则以甲导「甲除「甲益一」」同倒「「甲益一」平方」。\n\
                证：算得以甲导「甲除「甲益一」」同倒「「甲益一」平方」。毕。";
    let g4 = daoli_wen4_goal::decode_wen4_module(src4).unwrap();
    let e4 = elaborate_wen4_module(src4).unwrap();
    let mut b4 = KernelBudget::default();
    verify_dcert_v2(&e4.theorems[0].status.certificate().dcert_v2_bytes, &g4.all_goal_v2_bytes[0].1, &mut b4).unwrap();
    lean_compile_0ax("step2_quot_deriv", 0, &e4.theorems[0]);

    // Fail-closed: zero rational literal `零分之一` -> `E-WEN4-DIFF-ZERO-DENOM`
    let bad_zero_lit = "立律曰零母失：零分之一同零。\n证：算得零分之一同零。毕。";
    assert_eq!(
        elaborate_wen4_module(bad_zero_lit).unwrap_err().code,
        "E-WEN4-DIFF-ZERO-DENOM"
    );
    assert_eq!(
        daoli_wen4_goal::decode_wen4_module(bad_zero_lit).unwrap_err().code,
        "E-WEN4-DIFF-ZERO-DENOM"
    );

    // Fail-closed: unguarded `倒甲` -> `E-WEN4-DIFF-ZERO-DENOM`
    let bad_unguarded = "立律曰无据倒数：凡甲属有理，甲乘倒甲同一。\n证：算得甲乘倒甲同一。毕。";
    assert_eq!(
        elaborate_wen4_module(bad_unguarded).unwrap_err().code,
        "E-WEN4-DIFF-ZERO-DENOM"
    );

    // Fail-closed: false rational derivative -> `E-WEN4-TACTIC-ARITH-FAIL`
    let bad_deriv = "立律曰伪导：凡甲属有理，若甲非零则以甲导倒甲同倒「甲乘甲」。\n证：算得以甲导倒甲同倒「甲乘甲」。毕。";
    assert_eq!(
        elaborate_wen4_module(bad_deriv).unwrap_err().code,
        "E-WEN4-TACTIC-ARITH-FAIL"
    );
}

/// Compile an exported theorem with the real `~/.elan/bin/lean` (when present) and require
/// `#print axioms` to report no axioms; always require an axiom-free, `sorry`-free export.
fn lean_compile_0ax(label: &str, idx: usize, thm: &daoli_wen4_elab::elab::VerifiedTheoremArtifact) {
    let lean_src = thm
        .lean4_source
        .as_ref()
        .unwrap_or_else(|| panic!("{label}#{idx}: pure theorem must export Lean 4"));
    assert!(lean_src.contains("import Init"));
    assert!(!lean_src.lines().any(|l| l.trim_start().starts_with("axiom ")));
    assert!(!lean_src.contains("sorry"));
    let Some(lean_path) = std::env::var_os("HOME")
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.exists())
    else {
        return;
    };
    let tmp_dir = std::env::temp_dir().join("daoli_wen4_elab_step23_lean_check");
    fs::create_dir_all(&tmp_dir).unwrap();
    let out_file = tmp_dir.join(format!("{label}_{idx}.lean"));
    fs::write(
        &out_file,
        format!("{lean_src}\n#print axioms DaoliKernelV2Export.w4_thm_{}\n", thm.root_id),
    )
    .unwrap();
    let output = std::process::Command::new(lean_path)
        .env("LEAN_NUM_THREADS", "1")
        .arg(&out_file)
        .output()
        .expect("failed to invoke lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "Lean 4 failed on {label}#{idx}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    assert!(
        stdout.contains("does not depend on any axioms"),
        "expected 0 axioms on {label}#{idx}, got:\n{stdout}"
    );
}

#[test]
fn step3_farkas_lcf_linear_ineq_and_countermodel() {
    // Positive: multi-variable DSRat (non-strict, strict, weighted), DInt tightening, DNat chain,
    // `算得悖` from linear hypotheses, constructive `反设…遂悖` (DSRat, DInt), and a nonzero
    // denominator `甲益一` derived by Farkas from `0 < 甲` (no direct hypothesis about `甲益一`).
    let src = "立律曰分界和：凡甲、乙属有理，若甲不逾三分之二且乙不逾二分之一则甲益乙不逾六分之七。\n\
               证：算得甲益乙不逾六分之七。毕。\n\
               立律曰严分界和：凡甲、乙属有理，若甲严不及三分之二且乙不逾二分之一则甲益乙严不及六分之七。\n\
               证：算得甲益乙严不及六分之七。毕。\n\
               立律曰权分界：凡甲、乙属有理，若甲不逾一且乙不逾二则二乘甲益三乘乙不逾八。\n\
               证：算得二乘甲益三乘乙不逾八。毕。\n\
               立律曰整严紧：凡甲、乙属整数，若甲严不及乙则甲益一不逾乙。\n\
               证：算得甲益一不逾乙。毕。\n\
               立律曰自然链：凡甲、乙属自然数，若甲严不及乙且乙不逾二则甲益乙不逾三。\n\
               证：算得甲益乙不逾三。毕。\n\
               立律曰正负悖：凡甲属有理，若零严不及甲且甲不逾零则悖。\n\
               证：算得悖。毕。\n\
               立律曰正非不正：凡甲属有理，若零严不及甲则非「甲不逾零」。\n\
               证：反设甲不逾零：遂悖。毕。\n\
               立律曰整正非负：凡甲属整数，若零严不及甲则非「甲不逾零」。\n\
               证：反设甲不逾零：遂悖。毕。\n\
               立律曰正移倒：凡甲属有理，若零严不及甲则「甲益一」乘倒「甲益一」同一。\n\
               证：算得「甲益一」乘倒「甲益一」同一。毕。";
    let goals = daoli_wen4_goal::decode_wen4_module(src).unwrap();
    let elab = elaborate_wen4_module(src).unwrap();
    assert_eq!(elab.theorems.len(), 9);
    assert_eq!(goals.all_goal_v2_bytes.len(), 9);
    for (i, thm) in elab.theorems.iter().enumerate() {
        // Cross-crate parity: the elaborator's DCERT against the goal crate's DGOAL.
        let mut b = KernelBudget::default();
        let verified = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, &goals.all_goal_v2_bytes[i].1, &mut b)
            .unwrap_or_else(|e| panic!("step3 theorem #{i} cross-verify failed: {e:?}"));
        assert!(verified.root_taint.is_pure_s1());
        lean_compile_0ax("step3", i, thm);
    }

    // Fail-closed: satisfiable negations report a countermodel, never a masked ARITH-FAIL.
    let countermodels = [
        ("rat", "立律曰伪分界：凡甲属有理，若甲不逾一则甲不逾零。\n证：算得甲不逾零。毕。"),
        ("int", "立律曰伪整界：凡甲属整数，若零不逾甲则甲不逾三。\n证：算得甲不逾三。毕。"),
        (
            "nat",
            "立律曰伪自然序：凡甲、乙属自然数，若甲不逾乙且乙不逾三则乙不逾甲。\n证：算得乙不逾甲。毕。",
        ),
        ("rat_false", "立律曰伪悖：凡甲属有理，若零不逾甲则悖。\n证：算得悖。毕。"),
    ];
    for (label, bad) in countermodels {
        let err = elaborate_wen4_module(bad).unwrap_err();
        assert_eq!(err.code, "E-WEN4-FARKAS-COUNTERMODEL", "{label}: {err:?}");
        assert!(err.detail.contains("countermodel"), "{label}: {}", err.detail);
    }

    // Fail-closed: `反设` whose hypotheses are jointly satisfiable cannot derive `悖`.
    let bad_refute = "立律曰伪非：凡甲属有理，若零不逾甲则非「甲不逾一」。\n证：反设甲不逾一：遂悖。毕。";
    assert_eq!(
        elaborate_wen4_module(bad_refute).unwrap_err().code,
        "E-WEN4-TACTIC-REFUTATION-FAIL"
    );
}

// ---------------------------------------------------------------------------------------------
// Line C Steps 4–5: cross-file `引`, C27–C29, the diamond import and the nine fail-closed probes.
// ---------------------------------------------------------------------------------------------

use daoli_wen4_elab::{elaborate_wen4_module_with_resolver, MapModuleResolver, NoopModuleResolver};

const WENLI_LIB: &str = "理数基库";

fn read_wen_lib(name: &str) -> String {
    let p = corpus_dir().join("../../lib").join(format!("{name}.wen4"));
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e))
}

fn wenli_resolvers() -> (MapModuleResolver, daoli_wen4_goal::MapModuleResolver) {
    let lib = read_wen_lib(WENLI_LIB);
    (
        MapModuleResolver::new().with_module(WENLI_LIB, lib.clone()),
        daoli_wen4_goal::MapModuleResolver::new().with_module(WENLI_LIB, lib),
    )
}

/// Elaborate `src` and decode its goals with the same imports; require theorem-for-theorem name
/// parity, bit-exact `DGOAL` bytes, `verify_dcert_v2` of every elaborated DCERT against the goal
/// crate's independent DGOAL, purity, and a 0-axiom Lean 4 export compiled by the real `lean`.
fn assert_cross_crate_verified(
    label: &str,
    src: &str,
    er: &MapModuleResolver,
    gr: &daoli_wen4_goal::MapModuleResolver,
    expected_theorems: usize,
) -> daoli_wen4_elab::ElabReport {
    let goals = daoli_wen4_goal::decode_wen4_module_with_resolver(src, gr)
        .unwrap_or_else(|e| panic!("{label}: goal decode failed: {} ({})", e.code, e.detail));
    let elab = elaborate_wen4_module_with_resolver(src, er)
        .unwrap_or_else(|e| panic!("{label}: elaboration failed: {e}"));
    assert_eq!(elab.theorems.len(), expected_theorems, "{label}");
    assert_eq!(goals.all_goal_v2_bytes.len(), expected_theorems, "{label}");
    assert_eq!(elab.imported_modules, goals.imported_modules, "{label}");
    assert!(elab.module_taint.is_pure_s1() && goals.wall_taint.is_pure_s1(), "{label}");
    for (i, thm) in elab.theorems.iter().enumerate() {
        let (gname, gbytes) = &goals.all_goal_v2_bytes[i];
        assert_eq!(&thm.name, gname, "{label}#{i}");
        assert_eq!(&thm.status.certificate().dgoal_v2_bytes, gbytes, "{label}#{i} {}: DGOAL not bit-exact", thm.name);
        let mut b = KernelBudget::default();
        let verified = verify_dcert_v2(&thm.status.certificate().dcert_v2_bytes, gbytes, &mut b)
            .unwrap_or_else(|e| panic!("{label}#{i} {}: verify_dcert_v2 failed: {e:?}", thm.name));
        assert!(verified.root_taint.is_pure_s1(), "{label}#{i}");
        assert!(!verified.uses_host_analysis, "{label}#{i}");
        assert!(verified.is_pure_badge() && thm.pure_badge, "{label}#{i}");
        lean_compile_0ax(label, i, thm);
    }
    elab
}

#[test]
fn c27_c28_signed_rat_diff_and_farkas_corpus_verify_and_lean_0ax() {
    let (er, gr) = wenli_resolvers();
    for (label, file, n) in [
        ("c27", "27_signed_rat_diff_quotient.wen4", 13usize),
        ("c28", "28_farkas_linear_ineq_certs.wen4", 13),
    ] {
        let rep = assert_cross_crate_verified(label, &load_corpus(file), &er, &gr, n);
        assert!(rep.imported_modules.is_empty(), "{label}");
        // The plain entry points agree with the resolver path on import-free modules.
        let plain = elaborate_wen4_module(&load_corpus(file)).unwrap();
        let a: Vec<&Vec<u8>> = plain.theorems.iter().map(|t| &t.status.certificate().dcert_v2_bytes).collect();
        let b: Vec<&Vec<u8>> = rep.theorems.iter().map(|t| &t.status.certificate().dcert_v2_bytes).collect();
        assert_eq!(a, b, "{label}");
    }
}

#[test]
fn c29_cross_file_import_wenli_lib_verify_and_lean_0ax() {
    let (er, gr) = wenli_resolvers();
    let lib_src = read_wen_lib(WENLI_LIB);
    let lib = assert_cross_crate_verified("wenli_lib", &lib_src, &er, &gr, 9);
    let c29 = load_corpus("29_cross_file_import_wenli_lib.wen4");
    let rep = assert_cross_crate_verified("c29", &c29, &er, &gr, 7);
    assert_eq!(rep.imported_modules, vec![WENLI_LIB.to_string()]);

    // The library elaborates to the same ids as a dependency as on its own, so each root
    // certificate that cites `由<外部定理>` carries that very library theorem in its pruned cone.
    let lib_id = |name: &str| lib.theorems.iter().find(|t| t.name == name).unwrap().root_id;
    for (root_thm, cited) in [
        ("翻向四周归原", "翻向二周归原"),
        ("整数加零再述", "整数加零"),
        ("正和再述", "有理正和"),
        ("正和倍之", "有理正和"),
        ("正和非负", "有理正和"),
        ("倒数求导再述", "有理倒数求导"),
        ("正移倒再述", "有理正移倒"),
    ] {
        let thm = rep.theorems.iter().find(|t| t.name == root_thm).unwrap();
        let lean = thm.lean4_source.as_ref().unwrap();
        let cited_decl = format!("w4_thm_{}", lib_id(cited));
        assert!(lean.contains(&cited_decl), "{root_thm} must carry {cited} ({cited_decl})");
        assert!(thm.root_id > lib.theorems.last().unwrap().root_id);
    }
    // Only root theorems are reported; the library's are not repeated.
    assert!(rep.theorems.iter().all(|t| lib.theorems.iter().all(|l| l.name != t.name)));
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

fn diamond_resolvers() -> (MapModuleResolver, daoli_wen4_goal::MapModuleResolver) {
    let mods = [("基库", DIAMOND_BASE), ("左库", DIAMOND_LEFT), ("右库", DIAMOND_RIGHT)];
    let mut e = MapModuleResolver::new();
    let mut g = daoli_wen4_goal::MapModuleResolver::new();
    for (n, s) in mods {
        e.insert(n, s);
        g.insert(n, s);
    }
    (e, g)
}

#[test]
fn import_diamond_base_once_parity_and_lean_0ax() {
    let (er, gr) = diamond_resolvers();
    let rep = assert_cross_crate_verified("diamond", DIAMOND_ROOT, &er, &gr, 3);
    assert_eq!(rep.imported_modules, vec!["基库", "左库", "右库"]);
    let names: Vec<&str> = rep.theorems.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(names, vec!["根用基", "根用左", "根用右"]);

    // Base / Left / Right theorems are 200 / 201 / 202, each declared exactly once.
    let thm_decls: Vec<String> = rep
        .all_decls
        .iter()
        .filter_map(|d| match d {
            DeclInputV2::Theorem { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();
    for (id, cited_by) in [(200u32, "根用基"), (201, "根用左"), (202, "根用右")] {
        let decl = format!("w4_thm_{id}");
        assert_eq!(thm_decls.iter().filter(|n| **n == decl).count(), 1, "{decl}");
        let thm = rep.theorems.iter().find(|t| t.name == cited_by).unwrap();
        assert!(thm.lean4_source.as_ref().unwrap().contains(&decl), "{cited_by} must carry {decl}");
    }
    assert_eq!(
        rep.theorems.iter().map(|t| t.root_id).collect::<Vec<_>>(),
        vec![203, 204, 205]
    );

    let swapped = DIAMOND_ROOT.replacen("引左库。\n引「右库」。", "引「右库」。\n引左库。", 1);
    let rep2 = elaborate_wen4_module_with_resolver(&swapped, &er).unwrap();
    assert_eq!(rep2.imported_modules, vec!["基库", "右库", "左库"]);
}

#[test]
fn nine_fail_closed_probes_rat_farkas_and_imports() {
    let elab_code = |src: &str| elaborate_wen4_module(src).unwrap_err().code;

    // 1. Literal zero denominator (`零分之三`, and division by the literal zero `除零`).
    assert_eq!(
        elab_code("立律曰零母失：零分之三同零。\n证：算得零分之三同零。毕。"),
        "E-WEN4-DIFF-ZERO-DENOM"
    );
    assert_eq!(
        daoli_wen4_goal::decode_wen4_module("立律曰零母失：零分之三同零。\n证：算得零分之三同零。毕。")
            .unwrap_err()
            .code,
        "E-WEN4-DIFF-ZERO-DENOM"
    );
    assert_eq!(
        elab_code("立律曰除零失：凡甲属有理，甲除零同零。\n证：算得甲除零同零。毕。"),
        "E-WEN4-DIFF-ZERO-DENOM"
    );

    // 2. Variable denominator with no `甲非零` / `零严不及甲` guard.
    assert_eq!(
        elab_code(
            "立律曰无据导倒：凡甲属有理，以甲导倒甲同负「倒「甲乘甲」」。\n证：算得以甲导倒甲同负「倒「甲乘甲」」。毕。"
        ),
        "E-WEN4-DIFF-ZERO-DENOM"
    );
    // A guard on the wrong quantity does not help (`零不逾甲` admits 甲 = 0).
    assert_eq!(
        elab_code(
            "立律曰弱据导倒：凡甲属有理，若零不逾甲则以甲导倒甲同负「倒「甲乘甲」」。\n证：算得以甲导倒甲同负「倒「甲乘甲」」。毕。"
        ),
        "E-WEN4-DIFF-ZERO-DENOM"
    );

    // 3. False rational derivatives.
    for bad in [
        "立律曰伪导：凡甲属有理，若甲非零则以甲导倒甲同倒「甲乘甲」。\n证：算得以甲导倒甲同倒「甲乘甲」。毕。",
        "立律曰伪平方导：凡甲属有理，以甲导「甲平方」同甲。\n证：算得以甲导「甲平方」同甲。毕。",
    ] {
        assert_eq!(elab_code(bad), "E-WEN4-TACTIC-ARITH-FAIL", "{bad}");
    }

    // 4. / 5. Satisfiable negations: rational, integer and natural countermodels.
    for bad in [
        "立律曰伪有理界：凡甲、乙属有理，若甲不逾一且乙不逾一则甲益乙不逾一。\n证：算得甲益乙不逾一。毕。",
        "立律曰伪整界：凡甲属整数，若零不逾甲则甲不逾三。\n证：算得甲不逾三。毕。",
        "立律曰伪自然界：凡甲、乙属自然数，若甲严不及乙且乙不逾二则甲益乙不逾一。\n证：算得甲益乙不逾一。毕。",
    ] {
        let err = elaborate_wen4_module(bad).unwrap_err();
        assert_eq!(err.code, "E-WEN4-FARKAS-COUNTERMODEL", "{bad}: {err:?}");
        assert!(err.detail.contains("countermodel"), "{}", err.detail);
    }

    // 6. Satisfiable `反设…遂悖`.
    assert_eq!(
        elab_code("立律曰伪反设：凡甲、乙属有理，若甲不逾一且乙不逾一则非「一严不及甲益乙」。\n证：反设一严不及甲益乙：遂悖。毕。"),
        "E-WEN4-TACTIC-REFUTATION-FAIL"
    );

    // 7. Missing imports (bare entry points on C29, an unknown module, a missing transitive one).
    let c29 = load_corpus("29_cross_file_import_wenli_lib.wen4");
    assert_eq!(elaborate_wen4_module(&c29).unwrap_err().code, "E-WEN4-IMPORT-NOT-FOUND");
    assert_eq!(
        elaborate_wen4_module_with_resolver(&c29, &NoopModuleResolver).unwrap_err().code,
        "E-WEN4-IMPORT-NOT-FOUND"
    );
    assert_eq!(
        daoli_wen4_goal::decode_wen4_module(&c29).unwrap_err().code,
        "E-WEN4-IMPORT-NOT-FOUND"
    );
    let (er, _) = wenli_resolvers();
    assert_eq!(elab_code("引无此库。"), "E-WEN4-IMPORT-NOT-FOUND");
    assert_eq!(
        elaborate_wen4_module_with_resolver("引无此库。", &er).unwrap_err().code,
        "E-WEN4-IMPORT-NOT-FOUND"
    );
    let partial = MapModuleResolver::new().with_module("左库", DIAMOND_LEFT);
    assert_eq!(
        elaborate_wen4_module_with_resolver("引左库。", &partial).unwrap_err().code,
        "E-WEN4-IMPORT-NOT-FOUND"
    );

    // 8. Cyclic import `甲 -> 乙 -> 甲`, in both crates.
    let cyc_mods = [
        ("甲", "引乙。\n立律曰甲律：凡甲属整数，甲益零同甲。\n证：算得甲益零同甲。毕。"),
        ("乙", "引甲。"),
    ];
    let mut ce = MapModuleResolver::new();
    let mut cg = daoli_wen4_goal::MapModuleResolver::new();
    for (n, s) in cyc_mods {
        ce.insert(n, s);
        cg.insert(n, s);
    }
    let e_err = elaborate_wen4_module_with_resolver("引甲。", &ce).unwrap_err();
    let g_err = daoli_wen4_goal::decode_wen4_module_with_resolver("引甲。", &cg).unwrap_err();
    assert_eq!(e_err.code, "E-WEN4-IMPORT-CYCLE");
    assert_eq!(g_err.code, "E-WEN4-IMPORT-CYCLE");
    assert_eq!(e_err.detail, g_err.detail);
    assert!(e_err.detail.contains("甲 → 乙 → 甲"), "{}", e_err.detail);

    // 9. Tainted import into a pure 理 module, in both crates (闻 / 验 / 愿, direct and transitive).
    let pure_thm = "立律曰整零：凡甲属整数，甲益零同甲。\n证：算得甲益零同甲。毕。";
    let taint_mods = [
        ("闻库", String::from("闻曰「或言此数恒正」，隶闻，附于传闻贴片。")),
        ("验库", String::from("立纪年曰今岁，隶验，史源为田野记录。\n立律曰验整零：凡甲属整数，甲益零同甲。\n证：算得甲益零同甲。毕。")),
        ("愿库", String::from("愿曰「当护生民」，隶愿，独不推义。")),
        ("转库", String::from("引闻库。\n闻曰「转述之言」，隶闻，附于传闻贴片。")),
        ("净库", format!("引闻库。\n{pure_thm}")),
    ];
    let mut te = MapModuleResolver::new();
    let mut tg = daoli_wen4_goal::MapModuleResolver::new();
    for (n, s) in &taint_mods {
        te.insert(*n, s.clone());
        tg.insert(*n, s.clone());
    }
    let mut roots: Vec<String> = Vec::new();
    for dep in ["闻库", "验库", "愿库", "转库", "净库"] {
        roots.push(format!("引{dep}。\n{pure_thm}"));
        roots.push(format!("引「{dep}」。"));
    }
    // A pure root that cites the tainted 验 theorem directly.
    roots.push(String::from(
        "引验库。\n立律曰借验：凡乙属整数，乙益零同乙。\n证：由验整零得乙益零同乙。毕。",
    ));
    // Declaring 闻 does not license an imported 验.
    roots.push(String::from("引验库。\n闻曰「复闻之」，隶闻，附于传闻贴片。"));
    for root in &roots {
        let e_err = elaborate_wen4_module_with_resolver(root, &te).unwrap_err();
        let g_err = daoli_wen4_goal::decode_wen4_module_with_resolver(root, &tg).unwrap_err();
        assert_eq!(e_err.code, "E-WEN4-IMPORT-TAINT-LEAK", "elab {root}: {}", e_err.detail);
        assert_eq!(g_err.code, "E-WEN4-IMPORT-TAINT-LEAK", "goal {root}: {}", g_err.detail);
    }
    // Honest: a root declaring the same wall, with no pure 理 theorem, imports it and carries it.
    let honest = "引闻库。\n闻曰「复闻之」，隶闻，附于传闻贴片。";
    let e_ok = elaborate_wen4_module_with_resolver(honest, &te).unwrap();
    let g_ok = daoli_wen4_goal::decode_wen4_module_with_resolver(honest, &tg).unwrap();
    assert!(e_ok.module_taint.has_u && g_ok.wall_taint.has_u);
    assert_eq!(e_ok.imported_modules, vec!["闻库"]);
    assert_eq!(g_ok.imported_modules, vec!["闻库"]);
}

// ---------------------------------------------------------------------------------------------
// Line C closure: 非 by citation, `反设…遂悖` keeps its derived facts, single-premise natural
// implications by Farkas, Farkas equalities under `算得`, and setoid `易` over 整数 / 有理.
// ---------------------------------------------------------------------------------------------

#[test]
fn c30_setoid_rewrite_and_negation_corpus_verify_and_lean_0ax() {
    let (er, gr) = wenli_resolvers();
    let lib_src = read_wen_lib(WENLI_LIB);
    let lib = elaborate_wen4_module_with_resolver(&lib_src, &er).unwrap();
    let c30 = load_corpus("30_cross_file_setoid_rewrite_and_negation.wen4");
    let rep = assert_cross_crate_verified("c30", &c30, &er, &gr, 22);
    assert_eq!(rep.imported_modules, vec![WENLI_LIB.to_string()]);
    let lib_id = |name: &str| lib.theorems.iter().find(|t| t.name == name).unwrap().root_id;
    for (root_thm, cited) in [
        ("正非不正再述", "有理正非不正"),
        ("正非不正得之", "有理正非不正"),
        ("正移倒非负", "有理正移倒"),
        ("消负于和", "整数消负"),
        ("消负于积", "整数消负"),
        ("加零于界", "整数加零"),
        ("正移倒于积", "有理正移倒"),
        ("凡中严进", "整数严进"),
    ] {
        let thm = rep.theorems.iter().find(|t| t.name == root_thm).unwrap();
        let cited_decl = format!("w4_thm_{}", lib_id(cited));
        assert!(
            thm.lean4_source.as_ref().unwrap().contains(&cited_decl),
            "{root_thm} must carry {cited} ({cited_decl})"
        );
    }
    assert_eq!(elaborate_wen4_module(&c30).unwrap_err().code, "E-WEN4-IMPORT-NOT-FOUND");
}

#[test]
fn line_c_closure_positive_rewrites_negations_and_linear_equalities() {
    let (er, gr) = wenli_resolvers();
    // 有理 equations: add / mul position, under 倒 with a guard, inside 不逾 (with a conjunct as
    // the cited premise), and through an implication and a negation (先证 keeps them unintroduced).
    // 算得 on 整数 / 有理 equalities that follow only from linear hypotheses; a natural-number
    // implication whose conclusion needs its premise; both children of a product rewritten.
    let src = "立律曰和中易：凡甲、乙、丙属有理，若甲同乙则甲益丙同乙益丙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰积中易：凡甲、乙、丙属有理，若甲同乙则甲乘丙同乙乘丙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰倒下易：凡甲、乙属有理，若零严不及甲且甲同乙则倒甲同倒乙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰界中易：凡甲、乙、丙属有理，若甲同乙且甲不逾丙则乙不逾丙。\n\
               证：由前设一，易乙为甲，由前设一得甲不逾丙。毕。\n\
               立律曰蕴中易：凡甲、乙属有理，若甲同乙则零不逾零。\n\
               证：先证引：若零严不及甲则零严不及乙：由前设一，易甲为乙；反设零严不及乙：算得零严不及乙。遂悖小毕；算得零不逾零。毕。\n\
               立律曰非中易：凡甲、乙属有理，若甲同乙则零不逾零。\n\
               证：先证引：非「乙严不及甲」：由前设一，易甲为乙；反设乙严不及乙：遂悖小毕；算得零不逾零。毕。\n\
               立律曰有理夹同：凡甲、乙属有理，若甲不逾乙且乙不逾甲则甲同乙。\n\
               证：算得甲同乙。毕。\n\
               立律曰自然严进：凡甲、乙属自然数，若甲严不及乙则甲益一不逾乙。\n\
               证：算得甲益一不逾乙。毕。";
    assert_cross_crate_verified("closure_local", src, &er, &gr, 8);

    let imported = "引理数基库。\n\
                    立律曰两消负：凡甲、乙属整数，甲乘「负乙益乙」同「负甲益甲」乘乙。\n\
                    证：由整数消负，易「负乙益乙」为零，由整数消负，易「负甲益甲」为零，算得甲乘零同零乘乙。毕。\n\
                    立律曰自乘消负：凡甲属整数，「负甲益甲」乘「负甲益甲」同零。\n\
                    证：由整数消负，易「负甲益甲」为零，算得零乘零同零。毕。\n\
                    立律曰减中易：凡甲、乙属有理，若零严不及乙则「「乙益一」乘倒「乙益一」」减甲不逾一减甲。\n\
                    证：由有理正移倒，易「「乙益一」乘倒「乙益一」」为一，算得一减甲不逾一减甲。毕。";
    assert_cross_crate_verified("closure_imported", imported, &er, &gr, 3);
}

#[test]
fn line_c_closure_fail_closed_probes() {
    let (er, _) = wenli_resolvers();
    let code = |src: &str| elaborate_wen4_module_with_resolver(src, &er).unwrap_err();

    // `反设`: the cited fact is necessary — without it `遂悖` cannot close.
    let err = code(
        "引理数基库。\n立律曰无引不悖：凡乙属有理，若零严不及乙则非「「乙益一」乘倒「乙益一」不逾零」。\n\
         证：反设「乙益一」乘倒「乙益一」不逾零：遂悖。毕。",
    );
    assert_eq!(err.code, "E-WEN4-TACTIC-REFUTATION-FAIL", "{}", err.detail);
    // A failing step inside `反设` propagates its own error (no silent fallback).
    let err = code(
        "引理数基库。\n立律曰误引：凡乙属有理，若零严不及乙则非「「乙益一」乘倒「乙益一」不逾零」。\n\
         证：反设「乙益一」乘倒「乙益一」不逾零：由无此律得「乙益一」乘倒「乙益一」同一。遂悖。毕。",
    );
    assert_eq!(err.code, "E-WEN4-TACTIC-UNKNOWN-PREMISE", "{}", err.detail);

    // A false natural-number implication keeps its code and reports the countermodel.
    let err = code("立律曰伪进：凡甲、乙属自然数，若甲不逾乙则甲益一不逾乙。\n证：算得甲益一不逾乙。毕。");
    assert_eq!(err.code, "E-WEN4-UNPROVABLE-GOAL");
    assert!(err.detail.contains("countermodel"), "{}", err.detail);

    // `易` under `倒` without a nonzero guard.
    let err = code("立律曰无据倒易：凡甲、乙属有理，若甲同乙则倒甲同倒乙。\n证：由前设一，易甲为乙，得自同。毕。");
    assert_eq!(err.code, "E-WEN4-DIFF-ZERO-DENOM", "{}", err.detail);
    // The rewritten term does not occur in the goal.
    let err = code(
        "立律曰无处可易：凡甲、乙属有理，若零严不及甲且甲同乙则零严不及乙。\n证：由前设一，易甲为乙，算得零严不及乙。毕。",
    );
    assert_eq!(err.code, "E-WEN4-TACTIC-REWRITE-NO-MATCH", "{}", err.detail);
    // A recursion stuck on a symbolic 自然数 is now proved by induction (see
    // `setoid_rewrite_through_definitions_and_connectives_positive`); the non-congruences that
    // remain cannot be stated in `.wen4` and are unit tests in `setoid_rewrite.rs`.
    // The cited premise does not prove the equation.
    let err = code(
        "引理数基库。\n立律曰误据：凡甲、乙属整数，「负甲益甲」乘乙同零乘乙。\n证：由整数加零，易「负甲益甲」为零，得自同。毕。",
    );
    assert_eq!(err.code, "E-WEN4-TACTIC-REWRITE-MISMATCH", "{}", err.detail);
    // A false 有理 identity still reports the field prover's failure (Farkas adds nothing).
    let err = code("立律曰伪同：凡甲、乙属有理，若甲不逾乙则甲同乙。\n证：算得甲同乙。毕。");
    assert_eq!(err.code, "E-WEN4-TACTIC-ARITH-FAIL", "{}", err.detail);
}

// ---------------------------------------------------------------------------------------------
// Setoid `易` by one rule: primitives by lemma, definitions (casts, 立定曰 functions, the dual
// numbers of `导`) by unfolding, connectives (`或`, `有`, `凡`) by their eliminators. C30 carries
// one theorem per shape; these are further variants, each kernel- and real-Lean-checked.
// ---------------------------------------------------------------------------------------------

#[test]
fn setoid_rewrite_through_definitions_and_connectives_positive() {
    let (er, gr) = wenli_resolvers();
    // A cast inside a linear relation; nested user functions; `导` of an inverse (nonzero from the
    // conjunct); `或` by its left branch; `有` over 整数; `凡` over 整数; a user 整数 function
    // inside 不逾 (linear transport over the unfolded atoms).
    let src = "立律曰奇反同：负「负「负一」」同负一。\n\
               证：算得负「负「负一」」同负一。毕。\n\
               立律曰铸界易：负一益二分之一不逾负「负「负一」」益三分之二。\n\
               证：由奇反同，易「负「负「负一」」」为负一，算得负一益二分之一不逾负一益三分之二。毕。\n\
               立定曰升值，入甲属有理，属有理，谓甲乘甲益一。\n\
               立定曰再升，入甲属有理，属有理，谓升值于甲益升值于甲。\n\
               立律曰重函易：凡甲、乙属有理，若甲同乙则再升于甲同再升于乙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰导倒易：凡甲、乙属有理，若零严不及甲且甲同乙则以甲导倒甲同以乙导倒乙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立律曰或左易：凡甲、乙属有理，若甲同乙则甲同乙或零严不及甲。\n\
               证：由前设一，易甲为乙，得左枝，得自同。毕。\n\
               立律曰整存易：凡甲、乙属整数，若甲同乙则有丙属整数，使丙同甲乘甲。\n\
               证：由前设一，易甲为乙，取丙同乙乘乙，得自同。毕。\n\
               立律曰整零加：凡丁属整数，零益丁同丁。\n\
               证：算得零益丁同丁。毕。\n\
               立律曰整凡易：凡甲属整数，若甲同零则凡丁属整数，甲益丁同丁。\n\
               证：由前设一，易甲为零，由整零加得「凡丁属整数，零益丁同丁」。毕。\n\
               立定曰累，入次属自然数、乙属有理，属有理，谓循次而归：于零，乙；于继，前归益乙；合归。\n\
               立律曰累中易：凡次属自然数，凡甲、乙属有理，若甲同乙则累于次与甲同累于次与乙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立定曰整累，入次属自然数、乙属整数，属整数，谓循次而归：于零，乙；于继，前归乘乙益乙；合归。\n\
               立律曰整累易：凡次属自然数，凡甲、乙属整数，若甲同乙则整累于次与甲同整累于次与乙。\n\
               证：由前设一，易甲为乙，得自同。毕。\n\
               立定曰择，入真假属然否、乙属有理，属有理，谓循真假而归：于否，乙；于然，乙乘乙；合归。\n\
               立律曰择中易：凡真假属然否，凡甲、乙属有理，若甲同乙则择于真假与甲同择于真假与乙。\n\
               证：由前设一，易甲为乙，得自同。毕。";
    // The last three are recursions stuck on a symbolic 自然数 / 然否: induction at the recursor,
    // the step's hole inside a sum, a product (整数), and a case split.
    assert_cross_crate_verified("setoid_unfold_connectives", src, &er, &gr, 11);
}

#[test]
fn setoid_rewrite_false_statements_in_each_new_shape_rejected() {
    let (er, _) = wenli_resolvers();
    let code = |src: &str| elaborate_wen4_module_with_resolver(src, &er).unwrap_err().code;
    // Each statement is false; the rewrite goes through and the remaining step must fail.
    for (label, src, expected) in [
        (
            "cast",
            "立律曰奇反同：负「负「负一」」同负一。\n证：算得负「负「负一」」同负一。毕。\n\
             立律曰伪铸：负一益二分之一同负「负「负一」」益三分之一。\n\
             证：由奇反同，易「负「负「负一」」」为负一，得自同。毕。",
            "E-WEN4-TACTIC-REFL-FAIL",
        ),
        (
            "function",
            "立定曰升值，入甲属有理，属有理，谓甲乘甲益一。\n\
             立律曰伪函：凡甲、乙属有理，若甲同乙则升值于甲同升值于乙益一。\n\
             证：由前设一，易甲为乙，算得升值于乙同升值于乙益一。毕。",
            "E-WEN4-TACTIC-ARITH-FAIL",
        ),
        (
            "derivative",
            "立律曰伪导：凡甲、乙属有理，若甲同乙则以甲导「甲乘甲」同乙。\n\
             证：由前设一，易甲为乙，算得以乙导「乙乘乙」同乙。毕。",
            "E-WEN4-TACTIC-ARITH-FAIL",
        ),
        (
            "disjunction",
            "立律曰伪或：凡甲、乙属有理，若甲同乙则零严不及甲或零严不及乙。\n\
             证：由前设一，易甲为乙，得右枝，算得零严不及乙。毕。",
            "E-WEN4-FARKAS-COUNTERMODEL",
        ),
        (
            "existential",
            "立律曰伪整存：凡甲、乙属整数，若甲同乙则有丙属整数，使丙同甲乘甲且丙同甲。\n\
             证：由前设一，易甲为乙，取丙同乙乘乙，算得乙乘乙同乙乘乙且乙乘乙同乙。毕。",
            "E-WEN4-TACTIC-ARITH-FAIL",
        ),
        (
            "forall",
            "立律曰零加：凡丁属有理，零益丁同丁。\n证：算得零益丁同丁。毕。\n\
             立律曰伪凡：凡甲属有理，若甲同零则凡丁属有理，甲益丁同零。\n\
             证：由前设一，易甲为零，由零加得「凡丁属有理，零益丁同零」。毕。",
            "E-WEN4-TACTIC-APPLY-FAIL",
        ),
        (
            "recursion",
            "立定曰乘方，入次属自然数、乙属有理，属有理，谓循次而归：于零，一分之一；于继，前归乘乙；合归。\n\
             立律曰伪方底：凡次属自然数，凡甲、乙属有理，若甲同乙则乘方于次与甲同乘方于次与乙益一分之一。\n\
             证：由前设一，易甲为乙，得自同。毕。",
            "E-WEN4-TACTIC-REFL-FAIL",
        ),
        (
            "recursion_without_equation",
            "立定曰乘方，入次属自然数、乙属有理，属有理，谓循次而归：于零，一分之一；于继，前归乘乙；合归。\n\
             立律曰伪方界：凡次属自然数，凡甲、乙属有理，若甲不逾乙则乘方于次与甲同乘方于次与乙。\n\
             证：由前设一，易甲为乙，得自同。毕。",
            "E-WEN4-TACTIC-REWRITE-MISMATCH",
        ),
    ] {
        assert_eq!(code(src), expected, "{label}");
    }
}

// ---------------------------------------------------------------------------------------------
// Citation under the target's binders: `由X得C` / `由X。` introduce `C`'s leading `凡` / `若…则`
// when the cited statement does not match `C` whole, and a meta met under shared binders (`凡`,
// `有`) takes the matching term lowered out of them; a term that needs a bound variable fails.
// ---------------------------------------------------------------------------------------------

#[test]
fn citation_under_target_binders_positive() {
    let (er, gr) = wenli_resolvers();
    // 有理: first binder by an outer variable and the second by the bound one; the reverse order;
    // a binder given a compound term in the bound variable; an implication under the `凡`; a
    // meta under `有` (and under `凡` then `有`). 整数: both orders. 自然数: `凡` then `有`.
    let src = "立律曰加交：凡甲、乙属有理，甲益乙同乙益甲。\n\
               证：算得甲益乙同乙益甲。毕。\n\
               立律曰外定内交：凡丙属有理，若零严不及丙则凡丁属有理，丙益丁同丁益丙。\n\
               证：由加交得「凡丁属有理，丙益丁同丁益丙」。毕。\n\
               立律曰内定外交：凡丙属有理，若零严不及丙则凡丁属有理，丁益丙同丙益丁。\n\
               证：由加交。毕。\n\
               立律曰项交：凡丙属有理，若零严不及丙则凡丁属有理，「丁益一」益丙同丙益「丁益一」。\n\
               证：由加交得「凡丁属有理，「丁益一」益丙同丙益「丁益一」」。毕。\n\
               立律曰界移：凡甲、乙、丙属有理，若甲不逾乙则甲益丙不逾乙益丙。\n\
               证：算得甲益丙不逾乙益丙。毕。\n\
               立律曰界下移：凡丙属有理，若零严不及丙则凡丁属有理，若丁不逾丙则丁益一不逾丙益一。\n\
               证：由界移。毕。\n\
               立律曰有后：凡甲属有理，有乙属有理，使乙同甲益一。\n\
               证：取乙同甲益一，得自同。毕。\n\
               立律曰有下：凡丙属有理，若零严不及丙则有乙属有理，使乙同「丙乘丙」益一。\n\
               证：由有后。毕。\n\
               立律曰凡有：凡丙属有理，若零严不及丙则凡丁属有理，有乙属有理，使乙同「丁益丙」益一。\n\
               证：由有后得「凡丁属有理，有乙属有理，使乙同「丁益丙」益一」。毕。\n\
               立律曰整加交：凡甲、乙属整数，甲益乙同乙益甲。\n\
               证：算得甲益乙同乙益甲。毕。\n\
               立律曰整外定内交：凡丙属整数，若零严不及丙则凡丁属整数，丙益丁同丁益丙。\n\
               证：由整加交。毕。\n\
               立律曰整内定外交：凡丙属整数，若零严不及丙则凡丁属整数，丁益丙同丙益丁。\n\
               证：由整加交得「凡丁属整数，丁益丙同丙益丁」。毕。\n\
               立律曰自有后：凡甲属自然数，有乙属自然数，使乙同甲益一。\n\
               证：取乙同甲益一，得自同。毕。\n\
               立律曰自凡有：凡丙属自然数，若零严不及丙则凡丁属自然数，有乙属自然数，使乙同「丁益丙」益一。\n\
               证：由自有后。毕。";
    assert_cross_crate_verified("citation_under_binders", src, &er, &gr, 14);
}

#[test]
fn citation_under_target_binders_fail_closed() {
    let (er, _) = wenli_resolvers();
    let code = |src: &str| elaborate_wen4_module_with_resolver(src, &er).unwrap_err().code;
    // A false conclusion under the `凡`: no instance of 加交 says `丙益丁同丁`.
    assert_eq!(
        code(
            "立律曰加交：凡甲、乙属有理，甲益乙同乙益甲。\n证：算得甲益乙同乙益甲。毕。\n\
             立律曰伪：凡丙属有理，若零严不及丙则凡丁属有理，丙益丁同丁。\n证：由加交。毕。"
        ),
        "E-WEN4-TACTIC-APPLY-FAIL"
    );
    // True, but 存常's 甲 would have to be the `有`-bound 乙 itself (a variable escaping its scope).
    assert_eq!(
        code(
            "立律曰存常：凡甲属有理，有乙属有理，使乙同甲。\n证：取乙同甲，得自同。毕。\n\
             立律曰逃：凡丙属有理，若零严不及丙则有乙属有理，使乙同乙。\n证：由存常。毕。"
        ),
        "E-WEN4-TACTIC-APPLY-FAIL"
    );
    // Under `凡` then `有`: 甲 would be 乙益丁, which mentions the `有`-bound 乙.
    assert_eq!(
        code(
            "立律曰存常：凡甲属有理，有乙属有理，使乙同甲。\n证：取乙同甲，得自同。毕。\n\
             立律曰凡逃：凡丙属有理，若零严不及丙则凡丁属有理，有乙属有理，使乙同乙益丁。\n证：由存常。毕。"
        ),
        "E-WEN4-TACTIC-APPLY-FAIL"
    );
}
