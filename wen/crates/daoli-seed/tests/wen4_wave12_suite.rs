//! Wave 1 & Wave 2 Comprehensive Verification Suite (`daoli-seed`):
//! - Wave 1: Causal Poset (`先/隔`), cycle rejection (`CAUSAL_CYCLE`), proper-time reverse
//!   triangle, hidden causal path refuting `隔` (`CAUSAL_PATH_REFUTES_SPACELIKE`), spacelike
//!   disjoint footprints commuting (`ORDER_INDEPENDENT_COMMUTE`) vs conflicting, and exact
//!   `BigRat` M-matrix cyclic feedback (`互饲`: `SMALL_GAIN_CONTRACTIVE` vs
//!   `FEEDBACK_SMALL_GAIN_ESCAPE`).
//! - Wave 2: Exact `ℚ(√2, i)` Quantum `F6` (`对易/扰测/换位/序守/溯复`) — `[X, Z] ≠ 0`,
//!   mandatory non-empty `WriteFootprint.includes_measurement_backaction` + `QueSubkind::ContextIncompatible`
//!   on disturbing `扰测`, commutant drain blind to local partial trace (`COMMUTANT_DRAIN_BLIND_TO_LOCAL`),
//!   exact Bell CHSH `2√2` (`8 > 4`), sequential-product fixed face (`序守`), and hard refusal
//!   of naive classical Pinsker–KL transfer (`E-QUANTUM-NO-CLASSICAL-PINSKER`).
//! - α-permutation invariance (zero story words) across both `Op 16` & `Op 17` and `Op 10`
//!   bracketless Wen clauses + `verify_fold_replay_exact` bit-exact replay.

use std::collections::BTreeSet;

use daoli_core::json::{self, Value as V};
use daoli_seed::bigrat::BigRat;
use daoli_seed::canon::{EpistemicVerdict, QueSubkind};
use daoli_seed::causal_poset::{
    eval_cyclic_feedback, CausalPosetDag, CyclicFeedbackSpec, FramedActionSpec,
};
use daoli_seed::live_engine::{
    update_session_text, verify_fold_replay_exact, SeedEngine, SessionWorkspace, UpdateOptions,
};
use daoli_seed::quantum_f6::{
    apply_luders_measurement, check_bell_chsh, check_commutant_boundary, check_commute,
    check_petz_recovery, diag_state, env_reset_kraus, mixed_a_with_env1, pauli_x, pauli_z,
    plus_state, proj_z0, proj_z1, run_seq_prod_chain, QRoot2I,
};

fn call_engine(eng: &mut SeedEngine, op: u32, payload: &V) -> V {
    let raw = eng.invoke_op(op, json::stringify(payload).as_bytes());
    let s = std::str::from_utf8(&raw).expect("valid utf8");
    json::parse(s).unwrap_or_else(|e| panic!("invalid json ({e}): {s}"))
}

#[test]
fn wave1_causal_poset_cycle_spacelike_and_footprints() {
    // 1. Cycle detection rejects immediately with `CAUSAL_CYCLE`
    let cyc_dag = CausalPosetDag::new(
        ["甲".into(), "乙".into(), "丙".into()],
        vec![
            ("甲".into(), "乙".into()),
            ("乙".into(), "丙".into()),
            ("丙".into(), "甲".into()),
        ],
    );
    let cyc_err = cyc_dag.validate_acyclic().unwrap_err();
    assert_eq!(cyc_err.code, "CAUSAL_CYCLE");
    assert!(!cyc_err.cycle_path.is_empty());

    // 2. Proper-time reverse triangle on diamond DAG: e0 -> e1 -> e3, e0 -> e3
    let dag = CausalPosetDag::new(
        ["事零".into(), "事一".into(), "事二".into(), "事三".into()],
        vec![
            ("事零".into(), "事一".into()),
            ("事一".into(), "事三".into()),
            ("事零".into(), "事二".into()),
        ],
    );
    let pt = dag.verify_reverse_triangle("事零", "事一", "事三").unwrap();
    assert!(pt.holds);
    assert_eq!(pt.tau_ab, 1);
    assert_eq!(pt.tau_bc, 1);
    assert_eq!(pt.tau_ac, 2);

    // 3. True spacelike (`事一 ⊥ 事二`) vs hidden causal chain refutation (`事零 ≺ 事一 ≺ 事三`)
    let sp_ok = dag.check_spacelike_claim("事一", "事二");
    assert!(sp_ok.is_spacelike);
    assert_eq!(sp_ok.verdict, EpistemicVerdict::Ding);
    assert_eq!(sp_ok.code, "SPACELIKE_VERIFIED");

    let sp_refuted = dag.check_spacelike_claim("事零", "事三");
    assert!(!sp_refuted.is_spacelike);
    assert_eq!(sp_refuted.verdict, EpistemicVerdict::Bei);
    assert_eq!(sp_refuted.code, "CAUSAL_PATH_REFUTES_SPACELIKE");
    assert_eq!(
        sp_refuted.refuting_path,
        vec!["事零".to_string(), "事一".to_string(), "事三".to_string()]
    );

    // 4. Spacelike disjoint footprints commute vs conflicting shared write slot
    let act1 = FramedActionSpec {
        name: "算甲".into(),
        event: "事一".into(),
        read_slots: BTreeSet::new(),
        write_slots: ["栏甲".into()].into_iter().collect(),
    };
    let act2 = FramedActionSpec {
        name: "算乙".into(),
        event: "事二".into(),
        read_slots: BTreeSet::new(),
        write_slots: ["栏乙".into()].into_iter().collect(),
    };
    let res_comm = dag.check_spacelike_footprints_commute(&act1, &act2);
    assert!(res_comm.commutes);
    assert_eq!(res_comm.verdict, EpistemicVerdict::Ding);
    assert_eq!(res_comm.code, "ORDER_INDEPENDENT_COMMUTE");

    let act2_conflict = FramedActionSpec {
        name: "算丙".into(),
        event: "事二".into(),
        read_slots: ["栏甲".into()].into_iter().collect(),
        write_slots: ["栏丙".into()].into_iter().collect(),
    };
    let res_conflict = dag.check_spacelike_footprints_commute(&act1, &act2_conflict);
    assert!(!res_conflict.commutes);
    assert_eq!(res_conflict.verdict, EpistemicVerdict::Bei);
    assert_eq!(res_conflict.code, "CONCURRENT_FOOTPRINT_CONFLICT");
    assert_eq!(res_conflict.conflicting_slots, vec!["栏甲".to_string()]);
}

#[test]
fn wave1_cyclic_feedback_exact_bigrat_small_gain_and_m_matrix() {
    // 2-node contractive: g12 = 1/2, g21 = 1/3, gamma = 1/6 < 1, b = [1, 1]
    // x1 = (1 + 1/2) / (5/6) = 9/5, x2 = (1 + 1/3) / (5/6) = 8/5
    let spec_ok = CyclicFeedbackSpec::two_node(
        "环甲",
        "环乙",
        BigRat::from_decimal_or_frac("1/2").unwrap(),
        BigRat::from_decimal_or_frac("1/3").unwrap(),
        BigRat::one(),
        BigRat::one(),
    );
    let r_ok = eval_cyclic_feedback(&spec_ok).unwrap();
    assert!(r_ok.stable);
    assert_eq!(r_ok.verdict, EpistemicVerdict::Ding);
    assert_eq!(r_ok.code, "SMALL_GAIN_CONTRACTIVE");
    assert_eq!(r_ok.loop_gain_product.unwrap().to_display(), "1/6");
    let fp = r_ok.fixed_point.unwrap();
    assert_eq!(fp[0].to_display(), "9/5");
    assert_eq!(fp[1].to_display(), "8/5");

    // 2-node runaway: g12 = 2, g21 = 1 => gamma = 2 >= 1
    let spec_esc = CyclicFeedbackSpec::two_node(
        "环甲",
        "环乙",
        BigRat::from_i64(2),
        BigRat::one(),
        BigRat::one(),
        BigRat::one(),
    );
    let r_esc = eval_cyclic_feedback(&spec_esc).unwrap();
    assert!(!r_esc.stable);
    assert_eq!(r_esc.verdict, EpistemicVerdict::Yu);
    assert_eq!(r_esc.code, "FEEDBACK_SMALL_GAIN_ESCAPE");
    assert!(r_esc.rollout_trace.len() >= 3);

    // 3-node M-matrix check
    let spec_3 = CyclicFeedbackSpec {
        labels: vec!["甲".into(), "乙".into(), "丙".into()],
        gain_matrix: vec![
            vec![
                BigRat::zero(),
                BigRat::from_decimal_or_frac("1/4").unwrap(),
                BigRat::zero(),
            ],
            vec![
                BigRat::zero(),
                BigRat::zero(),
                BigRat::from_decimal_or_frac("1/4").unwrap(),
            ],
            vec![
                BigRat::from_decimal_or_frac("1/4").unwrap(),
                BigRat::zero(),
                BigRat::zero(),
            ],
        ],
        drive: vec![BigRat::from_i64(3); 3],
        initial_state: vec![BigRat::one(); 3],
        rollout_steps: 3,
    };
    let r3 = eval_cyclic_feedback(&spec_3).unwrap();
    assert!(r3.stable);
    assert!(r3.leading_minors_positive);
    assert_eq!(r3.fixed_point.unwrap()[0].to_display(), "4");
}

#[test]
fn wave2_quantum_f6_commute_backaction_commutant_chsh_seq_petz() {
    // 1. [X, Z] != 0
    let cm_xz = check_commute(&pauli_x(), &pauli_z()).unwrap();
    assert!(!cm_xz.commutes);
    assert_eq!(cm_xz.verdict, EpistemicVerdict::Que);
    assert_eq!(cm_xz.que_subkind, Some(QueSubkind::ContextIncompatible));
    assert!(!cm_xz.commutator.is_zero());

    let cm_zz = check_commute(&pauli_z(), &pauli_z()).unwrap();
    assert!(cm_zz.commutes);
    assert_eq!(cm_zz.verdict, EpistemicVerdict::Ding);

    // 2. Lüders measurement on |+⟩ disturbs -> mandatory back-action flag + ContextIncompatible
    let lud_dist = apply_luders_measurement(&plus_state(), &proj_z0(), &proj_z1()).unwrap();
    assert!(lud_dist.disturbed);
    assert!(lud_dist.includes_measurement_backaction);
    assert_eq!(lud_dist.verdict, EpistemicVerdict::Que);
    assert_eq!(lud_dist.que_subkind, Some(QueSubkind::ContextIncompatible));
    assert_eq!(lud_dist.code, "QUANTUM_MEASUREMENT_BACKACTION");

    // Diagonal state is undisturbed -> back-action false
    let diag = diag_state(BigRat::from_decimal_or_frac("1/2").unwrap()).unwrap();
    let lud_diag = apply_luders_measurement(&diag, &proj_z0(), &proj_z1()).unwrap();
    assert!(!lud_diag.disturbed);
    assert!(!lud_diag.includes_measurement_backaction);
    assert_eq!(lud_diag.verdict, EpistemicVerdict::Ding);

    // 3. Commutant reset drain blind to local partial trace
    let kraus = env_reset_kraus().unwrap();
    let comm_rep = check_commutant_boundary(&pauli_x(), &kraus, &mixed_a_with_env1()).unwrap();
    assert!(comm_rep.all_kraus_commute_with_local);
    assert!(comm_rep.local_reduced_invariant);
    assert!(comm_rep.global_state_changed);
    assert_eq!(comm_rep.verdict, EpistemicVerdict::Bi);
    assert_eq!(comm_rep.code, "COMMUTANT_DRAIN_BLIND_TO_LOCAL");

    // 4. Bell CHSH = 2√2 exactly (8 > 4)
    let bell = check_bell_chsh().unwrap();
    assert_eq!(
        bell.expectation,
        QRoot2I::new(
            BigRat::zero(),
            BigRat::from_i64(2),
            BigRat::zero(),
            BigRat::zero()
        )
    );
    assert_eq!(bell.expectation_squared_rat.to_display(), "8");
    assert_eq!(bell.classical_bound_squared_rat.to_display(), "4");
    assert!(bell.exceeds_classical_bound);

    // 5. Sequential product fixed face
    let g = proj_z0();
    let sp = run_seq_prod_chain(&g, &[proj_z0(), proj_z1()], &g, 3).unwrap();
    assert!(sp.fixed_face_holds);
    assert_eq!(sp.face_expectation, QRoot2I::one());
    assert_eq!(sp.verdict, EpistemicVerdict::Ding);

    // 6. Petz recovery & hard classical Pinsker-KL refusal
    let petz_diag = check_petz_recovery(
        BigRat::from_decimal_or_frac("1/3").unwrap(),
        "diag",
        false,
    )
    .unwrap();
    assert!(petz_diag.exact_prior_fixed);
    assert_eq!(petz_diag.verdict, EpistemicVerdict::Ding);

    let petz_refused = check_petz_recovery(
        BigRat::from_decimal_or_frac("1/2").unwrap(),
        "plus",
        true,
    )
    .unwrap();
    assert!(petz_refused.classical_pinsker_refused);
    assert_eq!(petz_refused.verdict, EpistemicVerdict::Bei);
    assert_eq!(petz_refused.error_code, "E-QUANTUM-NO-CLASSICAL-PINSKER");
}

#[test]
fn wave12_op16_op17_op10_bracketless_alpha_and_exact_replay() {
    let mut eng = SeedEngine::new();

    // Op 17 alpha-renamed spacelike & cyclic feedback
    let r16_sp = call_engine(
        &mut eng,
        17,
        &V::object(&[
            ("session_id", V::from("w12")),
            ("mode", V::from("spacelike_claim")),
            (
                "events",
                V::Array(vec![V::from("α"), V::from("β"), V::from("γ")]),
            ),
            (
                "edges",
                V::Array(vec![V::Array(vec![V::from("α"), V::from("β")])]),
            ),
            ("a", V::from("β")),
            ("b", V::from("γ")),
        ]),
    );
    assert_eq!(r16_sp.get("ok"), Some(&V::Bool(true)));
    assert_eq!(r16_sp.get("is_spacelike"), Some(&V::Bool(true)));
    assert_eq!(r16_sp.str("verdict"), Some("定"));

    // Op 18 Lüders back-action footprint enforcement
    let r17_lud = call_engine(
        &mut eng,
        18,
        &V::object(&[
            ("session_id", V::from("w12")),
            ("mode", V::from("luders_measure")),
            ("rho", V::from("plus")),
            ("proj0", V::from("P0")),
            ("proj1", V::from("P1")),
        ]),
    );
    assert_eq!(r17_lud.get("ok"), Some(&V::Bool(true)));
    assert_eq!(r17_lud.get("disturbed"), Some(&V::Bool(true)));
    assert_eq!(
        r17_lud.get("includes_measurement_backaction"),
        Some(&V::Bool(true))
    );
    assert_eq!(
        r17_lud.get("footprint").and_then(|f| f.get("includes_measurement_backaction")),
        Some(&V::Bool(true))
    );

    // Op 18 Bell CHSH + Petz refusal
    let r17_bell = call_engine(
        &mut eng,
        18,
        &V::object(&[("session_id", V::from("w12")), ("mode", V::from("bell_chsh"))]),
    );
    assert_eq!(r17_bell.get("exceeds_classical_bound"), Some(&V::Bool(true)));

    let r17_petz = call_engine(
        &mut eng,
        18,
        &V::object(&[
            ("session_id", V::from("w12")),
            ("mode", V::from("petz_recovery")),
            ("state_kind", V::from("plus")),
            ("prior_p", V::from("1/2")),
            ("request_classical_pinsker", V::Bool(true)),
        ]),
    );
    assert_eq!(
        r17_petz.str("error_code"),
        Some("E-QUANTUM-NO-CLASSICAL-PINSKER")
    );

    // Pure bracketless Op 10 document + verify_fold_replay_exact
    let src = "\
立先序曰甲始先于甲终。
判隔曰甲终与乙孤。
判隔曰甲始与甲终。
互饲曰端甲与端乙，增益二分之一与三分之一。
互饲曰端丙与端丁，增益二与一。
对易曰横旋与纵旋。
扰测曰共态。
换位曰盲抽测。
换位曰双弦环戾。
序守曰不变量。
溯复曰共态直套古典界。";

    let mut ws = SessionWorkspace::new("op10_w12");
    update_session_text(&mut ws, src, &UpdateOptions::default());
    let frames = ws.slab.view().frames();
    assert_eq!(frames.len(), 11);

    // Verify 扰测 frame carries `includes_measurement_backaction = true`
    let raoce = frames.iter().find(|f| f.glyph == "扰测").unwrap();
    assert!(raoce.footprint.includes_measurement_backaction);
    assert_eq!(raoce.delta_info.que_subkind, Some(QueSubkind::ContextIncompatible));
    assert_eq!(
        raoce.delta_info.error_code.as_deref(),
        Some("QUANTUM_MEASUREMENT_BACKACTION")
    );

    // Verify fold replay is 100% bit-identical
    let (actual, replayed) = verify_fold_replay_exact(&ws).unwrap();
    assert_eq!(actual, replayed);
}
