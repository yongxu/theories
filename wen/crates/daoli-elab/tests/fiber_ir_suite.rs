use daoli_elab::bundle::{compile_and_verify, compile_and_verify_detailed};
use daoli_elab::fiber_ir::{
    DebtSlot, DebtTelescope, EpistemicStatus, FiberError, FiberMode, FiberUnit, GateCheck,
    LueGuard, SealGate, SealOutcome, StaticFiberKind, StepRetired, OVERALL_FW1_CERTIFICATION,
};
use daoli_kernel::{verify_dcert_against_goal_bundle, KernelBudget, Term};

#[test]
fn fiber_mode_wall4_and_mode_hom_laws() {
    assert!(FiberMode::strict_quote_ok(0, 1));
    assert!(FiberMode::strict_quote_ok(2, 5));
    assert!(!FiberMode::strict_quote_ok(0, 0));
    assert!(!FiberMode::strict_quote_ok(1, 1));
    assert!(!FiberMode::strict_quote_ok(2, 1));

    // Exact WenLi.Laws.ModeHom relation
    assert!(FiberMode::mode_hom(FiberMode::Li(0), FiberMode::Li(0)));
    assert!(FiberMode::mode_hom(FiberMode::Li(0), FiberMode::Li(2)));
    assert!(!FiberMode::mode_hom(FiberMode::Li(2), FiberMode::Li(1)));
    assert!(FiberMode::mode_hom(FiberMode::Li(0), FiberMode::Yan));
    assert!(FiberMode::mode_hom(FiberMode::Yan, FiberMode::Yan));
    assert!(FiberMode::mode_hom(FiberMode::Yuan, FiberMode::Yuan));
    assert!(FiberMode::mode_hom(FiberMode::Du, FiberMode::Du));

    // Forbidden cross-mode transitions
    assert!(!FiberMode::mode_hom(FiberMode::Yan, FiberMode::Li(0)));
    assert!(!FiberMode::mode_hom(FiberMode::Li(0), FiberMode::Yuan));
    assert!(!FiberMode::mode_hom(FiberMode::Yan, FiberMode::Yuan));
    assert!(!FiberMode::mode_hom(FiberMode::Yuan, FiberMode::Li(0)));
    assert!(!FiberMode::mode_hom(FiberMode::Du, FiberMode::Li(0)));
    assert!(!FiberMode::mode_hom(FiberMode::Li(0), FiberMode::Du));
    assert!(!FiberMode::mode_hom(FiberMode::Du, FiberMode::Yan));
    assert!(!FiberMode::mode_hom(FiberMode::Du, FiberMode::Yuan));

    // Wall-3 Du isolation on join
    assert_eq!(FiberMode::Du.join(FiberMode::Du), Ok(FiberMode::Du));
    for other in [
        FiberMode::Li(0),
        FiberMode::Li(1),
        FiberMode::Yan,
        FiberMode::Yuan,
    ] {
        assert_eq!(
            FiberMode::Du.join(other).unwrap_err().code(),
            "E-WALL3-DU-ISOLATED"
        );
        assert_eq!(
            other.join(FiberMode::Du).unwrap_err().code(),
            "E-WALL3-DU-ISOLATED"
        );
    }
    assert_eq!(FiberMode::Li(1).join(FiberMode::Yan), Ok(FiberMode::Yan));
    assert_eq!(FiberMode::Yan.join(FiberMode::Yuan), Ok(FiberMode::Yuan));
}

#[test]
fn lue_guard_shift_reopens_que_and_probe_subst_discharges() {
    let mut unit = FiberUnit::clean_s1("stone_or_pine");
    unit.mode = FiberMode::Li(0);
    unit.fiber_kind = StaticFiberKind::LueV;
    unit.epistemic = EpistemicStatus::Lue;
    unit.lue_guards.push(LueGuard {
        scope: String::from("境:常规岩崖"),
        predicate: String::from("anchored_solid"),
        requires_probe: false,
        invalidated_by_horizons: vec![String::from("腐根"), String::from("移境")],
        active_horizon: String::from("境:常规岩崖"),
        closed: true,
        mode: FiberMode::Li(0),
    });

    // Non-invalidating horizon preserves closed guard
    assert!(!unit.shift_horizon("境:晴朗岩崖").unwrap());
    assert!(unit.lue_guards[0].closed);

    // Invalidating horizon triggers shift_reopens_que -> closed=false + spawns typed DebtSlot
    assert!(unit.shift_horizon("移境:松动岩体").unwrap());
    assert!(!unit.lue_guards[0].closed);
    assert_eq!(unit.fiber_kind, StaticFiberKind::QueV);
    assert_eq!(unit.epistemic, EpistemicStatus::Que);
    assert_eq!(unit.telescope.open_len(), 1);
    let spawned = &unit.telescope.slots[0];
    assert_eq!(spawned.slot, "?horizon_shift:境:常规岩崖");
    assert_eq!(spawned.kind, "horizon_shift_invalidation");

    // ProbeSubst discharges reopened guard + debt back to DingV
    assert!(unit
        .discharge_probe("?horizon_shift:境:常规岩崖", "ProbeSubst:verified_bedrock")
        .unwrap());
    assert!(unit.lue_guards[0].closed);
    assert_eq!(unit.telescope.open_len(), 0);
    assert_eq!(unit.fiber_kind, StaticFiberKind::DingV);
    assert_eq!(unit.epistemic, EpistemicStatus::Ding);
}

#[test]
fn debt_telescope_acyclic_guard_and_lossless_omission_lift() {
    let mut tel = DebtTelescope::new();
    tel.push_debt(DebtSlot {
        slot: String::from("?a"),
        kind: String::from("missing_premise"),
        ty_expr: String::from("命"),
        mode: FiberMode::Li(0),
        depends_on: vec![String::from("?b")],
        requires_probe: false,
        auto_pi_close: true,
        resolved_by: None,
        constraint: String::from("a depends on b"),
    })
    .unwrap();

    // Direct cycle ?b -> ?a must be rejected with E_CIRCULAR_DISCHARGE
    let err = tel
        .push_debt(DebtSlot {
            slot: String::from("?b"),
            kind: String::from("missing_premise"),
            ty_expr: String::from("命"),
            mode: FiberMode::Li(0),
            depends_on: vec![String::from("?a")],
            requires_probe: false,
            auto_pi_close: true,
            resolved_by: None,
            constraint: String::from("b depends on a"),
        })
        .unwrap_err();
    assert!(matches!(err, FiberError::CircularDischarge(_)));
    assert_eq!(err.code(), "E_CIRCULAR_DISCHARGE");

    // Self-loop rejected
    let self_err = tel
        .push_debt(DebtSlot {
            slot: String::from("?self"),
            kind: String::from("missing_premise"),
            ty_expr: String::from("命"),
            mode: FiberMode::Li(0),
            depends_on: vec![String::from("?self")],
            requires_probe: false,
            auto_pi_close: true,
            resolved_by: None,
            constraint: String::from("self loop"),
        })
        .unwrap_err();
    assert_eq!(self_err.code(), "E_CIRCULAR_DISCHARGE");

    // Lossless lift from real E-OPEN-LOCUS OmissionReport
    let open_src = "序。\n律 open_hole : 凡 (P : 命), P -> P 证\n  入 P hp、确 待证。";
    let (_, rep_opt) = compile_and_verify_detailed(open_src, None, false).unwrap_err();
    let rep = rep_opt.expect("open hole must emit OmissionReport");
    assert!(!rep.needs_guidance.is_empty());
    let lifted = DebtTelescope::from_omission_report(&rep);
    assert_eq!(lifted.open_len(), rep.needs_guidance.len());
    assert_eq!(lifted.preserved_count, rep.preserved_count);
    assert_eq!(lifted.safely_omitted_count, rep.safely_omitted_count);
    assert!(lifted.all_open_clean_s1());
    let pi_prefix = lifted.to_pi_prefix_wen();
    assert!(pi_prefix.starts_with("∀ ("), "got {}", pi_prefix);

    // Kernel-level close_clean_s1_term wraps Term::Pi
    let closed_term = lifted.close_clean_s1_term(Term::prop()).unwrap();
    assert!(matches!(closed_term, Term::Pi { .. }));
}

#[test]
fn seal_gate_enforces_all_barriers_deterministically() {
    let valid_s1_src = "序。\n律 s1_id : 凡 (P : 命), P -> P 证\n  入 P hp、确 hp。";

    // 1. Yan (S2) -> E-SEAL-S2-EMPIRICAL (NEVER_CERTIFIED_BY_FINITE_LOGS)
    let mut s2_unit = FiberUnit::clean_s1("s2_case");
    s2_unit.mode = FiberMode::Yan;
    match SealGate::new(s2_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, detail } => {
            assert_eq!(code, "E-SEAL-S2-EMPIRICAL");
            assert!(detail.contains(OVERALL_FW1_CERTIFICATION));
        }
        other => panic!("expected Refused E-SEAL-S2-EMPIRICAL, got {:?}", other),
    }

    // 2. Yuan (S3) -> E-SEAL-S3-NORMATIVE (独 ⊭)
    let mut s3_unit = FiberUnit::clean_s1("s3_case");
    s3_unit.mode = FiberMode::Yuan;
    match SealGate::new(s3_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, detail } => {
            assert_eq!(code, "E-SEAL-S3-NORMATIVE");
            assert!(detail.contains("独 ⊭"));
        }
        other => panic!("expected Refused E-SEAL-S3-NORMATIVE, got {:?}", other),
    }

    // 3. Du (U) -> E-READ-IMPORT
    let mut u_unit = FiberUnit::clean_s1("u_case");
    u_unit.mode = FiberMode::Du;
    match SealGate::new(u_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, .. } => assert_eq!(code, "E-READ-IMPORT"),
        other => panic!("expected Refused E-READ-IMPORT, got {:?}", other),
    }

    // 4. StepRetired -> E-SEAL-STEP-RETIRED
    let mut ret_unit = FiberUnit::clean_s1("ret_case");
    ret_unit.retired_steps.push(StepRetired {
        predicate: String::from("intact(铁索)=true"),
        step_label: String::from("索断乃坠"),
        footprint: vec![String::from("稳(铁索)")],
    });
    match SealGate::new(ret_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, .. } => assert_eq!(code, "E-SEAL-STEP-RETIRED"),
        other => panic!("expected Refused E-SEAL-STEP-RETIRED, got {:?}", other),
    }

    // 5. Unclosed LueGuard -> E-SEAL-UNCLOSED-LUE
    let mut lue_unit = FiberUnit::clean_s1("lue_case");
    lue_unit.lue_guards.push(LueGuard {
        scope: String::from("境:崖松"),
        predicate: String::from("anchored"),
        requires_probe: true,
        invalidated_by_horizons: vec![String::from("腐根")],
        active_horizon: String::from("腐根"),
        closed: false,
        mode: FiberMode::Li(0),
    });
    match SealGate::new(lue_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, .. } => assert_eq!(code, "E-SEAL-UNCLOSED-LUE"),
        other => panic!("expected Refused E-SEAL-UNCLOSED-LUE, got {:?}", other),
    }

    // 6. Unmapped 如 (?op_如) -> E-SEAL-UNMAPPED-RU
    let mut ru_unit = FiberUnit::clean_s1("ru_case");
    ru_unit.unmapped_tokens.push(String::from("如"));
    ru_unit
        .telescope
        .push_debt(DebtSlot {
            slot: String::from("?op_如"),
            kind: String::from("unmapped_yet"),
            ty_expr: String::from("命"),
            mode: FiberMode::Yan,
            depends_on: Vec::new(),
            requires_probe: true,
            auto_pi_close: false,
            resolved_by: None,
            constraint: String::from("Rule 2"),
        })
        .unwrap();
    match SealGate::new(ru_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, .. } => assert_eq!(code, "E-SEAL-UNMAPPED-RU"),
        other => panic!("expected Refused E-SEAL-UNMAPPED-RU, got {:?}", other),
    }

    // 7. Wall-4 quote_level >= ambient_level -> E-WALL4-STRATA
    let mut w4_bad = FiberUnit::clean_s1("w4_bad");
    w4_bad.mode = FiberMode::Li(1);
    w4_bad.quote_level = Some(1);
    w4_bad.ambient_level = Some(1);
    match SealGate::new(w4_bad).try_seal(valid_s1_src, None, false) {
        SealOutcome::Refused { code, .. } => assert_eq!(code, "E-WALL4-STRATA"),
        other => panic!("expected Refused E-WALL4-STRATA, got {:?}", other),
    }

    // 8. QueV open debt without auto_pi_close -> NeedsProbe (E-OPEN-LOCUS)
    let mut que_unit = FiberUnit::clean_s1("que_case");
    que_unit.fiber_kind = StaticFiberKind::QueV;
    que_unit.epistemic = EpistemicStatus::Que;
    que_unit
        .telescope
        .push_debt(DebtSlot {
            slot: String::from("?c1"),
            kind: String::from("missing_premise"),
            ty_expr: String::from("命"),
            mode: FiberMode::Li(0),
            depends_on: Vec::new(),
            requires_probe: false,
            auto_pi_close: false,
            resolved_by: None,
            constraint: String::from("open"),
        })
        .unwrap();
    match SealGate::new(que_unit).try_seal(valid_s1_src, None, false) {
        SealOutcome::NeedsProbe {
            code,
            telescope,
            pi_prefix_wen,
            ..
        } => {
            assert_eq!(code, "E-OPEN-LOCUS");
            assert_eq!(telescope.open_len(), 1);
            assert_eq!(pi_prefix_wen, "∀ (c1 : 命), ");
        }
        other => panic!("expected NeedsProbe E-OPEN-LOCUS, got {:?}", other),
    }

    // 9. Source-level taint smuggling rejected even when FiberUnit claims Li(0)
    let sneaky_u_src = "序。\n读 sneaky_u : 命 := 命。";
    match SealGate::new(FiberUnit::clean_s1("sneaky")).try_seal(sneaky_u_src, None, false) {
        SealOutcome::Refused { .. } => {}
        other => panic!("expected Refused on sneaky non-S1 source, got {:?}", other),
    }
}

#[test]
fn seal_gate_clean_s1_and_pi_closed_compile_through_frozen_kernel() {
    // 1. Direct clean S1 with Wall-4 StrictQuote(0 < 1) -> DCERT\x01 + daoli-goal + FiberReport
    let mut unit = FiberUnit::clean_s1("wall4_s1");
    unit.mode = FiberMode::Li(1);
    unit.quote_level = Some(0);
    unit.ambient_level = Some(1);
    let src = "序。\n律 s1_wall4_ok : 凡 (P : 命), P -> P 证\n  入 P hp、确 hp。";
    match SealGate::new(unit).try_seal(src, None, true) {
        SealOutcome::Sealed {
            proof, pi_closed, ..
        } => {
            assert!(!pi_closed);
            assert!(proof.dcert_bytes.starts_with(b"DCERT\x01"));
            assert_eq!(proof.goal_origin, "daoli-goal");
            assert!(proof.verified.root_eff.is_clean_s1());
            assert!(proof.lean4.as_deref().unwrap().contains("#print axioms "));
            assert!(proof.fiber_report.sealable_s1);
            assert!(!proof.fiber_report.pi_closed);

            let (v, _) = verify_dcert_against_goal_bundle(
                &proof.dcert_bytes,
                &proof.goal_bytes,
                &mut KernelBudget::default(),
            )
            .unwrap();
            assert_eq!(v.sha256, proof.verified.sha256);
        }
        other => panic!("expected Sealed, got {:?}", other),
    }

    // 2. Clean S1 with open debts + auto_pi_close = true -> closeCleanS1DebtWithPi -> DCERT\x01 + daoli-goal
    let mut pi_unit = FiberUnit::clean_s1("p3_pi_closed");
    pi_unit.fiber_kind = StaticFiberKind::QueV;
    pi_unit.epistemic = EpistemicStatus::Que;
    pi_unit.auto_pi_close = true;
    for slot in ["?c1", "?c2"] {
        pi_unit
            .telescope
            .push_debt(DebtSlot {
                slot: String::from(slot),
                kind: String::from("missing_premise"),
                ty_expr: String::from("命"),
                mode: FiberMode::Li(0),
                depends_on: Vec::new(),
                requires_probe: false,
                auto_pi_close: true,
                resolved_by: None,
                constraint: String::from("P3_gluing_component"),
            })
            .unwrap();
    }
    assert!(matches!(
        SealGate::new(pi_unit.clone()).inspect(),
        GateCheck::Sealable {
            pi_closed: true,
            ..
        }
    ));
    let templated_src =
        "序。\n律 pi_closed_s1 : {{PI_PREFIX}}c1 -> c2 -> c1 证\n  入 c1 c2 h1 h2、确 h1。";
    match SealGate::new(pi_unit).try_seal(templated_src, None, true) {
        SealOutcome::Sealed {
            proof,
            pi_closed,
            pi_prefix_wen,
            closed_debt_slots,
            effective_source,
        } => {
            assert!(pi_closed);
            assert_eq!(pi_prefix_wen, "∀ (c1 : 命) (c2 : 命), ");
            assert_eq!(closed_debt_slots, vec!["?c1", "?c2"]);
            assert!(effective_source.contains("∀ (c1 : 命) (c2 : 命), "));
            assert!(proof.dcert_bytes.starts_with(b"DCERT\x01"));
            assert_eq!(proof.goal_origin, "daoli-goal");
            assert!(proof.fiber_report.pi_closed);
            assert!(proof.lean4.as_deref().unwrap().contains("#print axioms "));
        }
        other => panic!("expected Sealed with Pi closure, got {:?}", other),
    }

    // 3. Direct compile_and_verify also populates fiber_report alongside omission_report
    let direct = compile_and_verify(src, None, false).unwrap();
    assert!(direct.fiber_report.sealable_s1);
    assert_eq!(direct.fiber_report.epistemic, EpistemicStatus::Ding);
    assert_eq!(direct.fiber_report.fiber_kind, StaticFiberKind::DingV);
}
