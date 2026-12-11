//! A posit is refused under pure 理 [S1].
//!
//! An `AnalogyBridge` is a constant with a type and no value. Before this gate a bridge
//! declared pure into an empty type was admitted, a pure theorem proved the empty
//! proposition from it, and `verify_dcert_v2` returned OK with pure root taint; only the Lean
//! exporter refused later. Now admission (`Env::add_decl`, hence `verify_dcert_v2`) constructs
//! and type-checks an inhabitant of the bridge's type, by the same construction the exporter
//! emits, and refuses the bridge with `E-POSIT-UNDER-LI` when there is none.
//!
//! A bridge under a non-pure wall stays a posit under that wall; the wall gates pass its taint
//! to every dependant, so no pure theorem can rest on it. A `HostAnalysisBridge` stays
//! admissible and flagged, and a cone containing one is never a pure badge
//! (`VerifiedCertV2::is_pure_badge`).

use daoli_kernel_v2::*;

const EMPTY: ConstId = 1;
const EMPTY_REC: ConstId = 2;
const NAT: ConstId = 3;
const NAT_ZERO: ConstId = 4;
const NAT_SUCC: ConstId = 5;
const NAT_REC: ConstId = 6;
const BRIDGE: ConstId = 20;
const ROOT: ConstId = 30;

fn empty_prop() -> DeclInputV2 {
    DeclInputV2::Inductive(InductiveInputV2 {
        id: EMPTY,
        name: "False".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params: 0,
        ty: Term::prop(),
        ctors: vec![],
        rec_id: EMPTY_REC,
        rec_name: "False.rec".into(),
    })
}

fn nat_decl() -> DeclInputV2 {
    let nat = Term::const_simple(NAT);
    DeclInputV2::Inductive(InductiveInputV2 {
        id: NAT,
        name: "Nat".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params: 0,
        ty: Term::type0(),
        ctors: vec![
            CtorInputV2 { id: NAT_ZERO, name: "Nat.zero".into(), ty: nat.clone() },
            CtorInputV2 { id: NAT_SUCC, name: "Nat.succ".into(), ty: Term::arrow(nat.clone(), nat) },
        ],
        rec_id: NAT_REC,
        rec_name: "Nat.rec".into(),
    })
}

fn analogy(name: &str, taint: WallTaint, ty: Term) -> DeclInputV2 {
    DeclInputV2::AnalogyBridge {
        id: BRIDGE,
        name: name.into(),
        level_params: 0,
        level_constraints: vec![],
        taint,
        precond: PrecondHeader::top(),
        ty,
        source_domain: "A".into(),
        target_domain: "B".into(),
        preserved_qi: vec![],
        discarded_lieyun: vec![],
        discarded_consts: vec![],
    }
}

fn host(ty: Term) -> DeclInputV2 {
    DeclInputV2::HostAnalysisBridge {
        id: BRIDGE,
        name: "boomHost".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        host_module: "Dao.Analysis.Fake".into(),
        host_theorem: "Dao.Analysis.Fake.doesNotExist".into(),
        axiom_profile: "none".into(),
    }
}

/// `provesFalse : False := bridge` under the given wall.
fn thm_from_bridge(taint: WallTaint) -> DeclInputV2 {
    DeclInputV2::Theorem {
        id: ROOT,
        name: "provesFalse".into(),
        level_params: 0,
        level_constraints: vec![],
        taint,
        precond: PrecondHeader::top(),
        stratum: None,
        ty: Term::const_simple(EMPTY),
        proof: Term::const_simple(BRIDGE),
    }
}

fn add_all(decls: &[DeclInputV2]) -> Result<Env, KernelErrorV2> {
    let mut env = Env::new();
    let mut b = KernelBudget::default();
    for d in decls {
        env.add_decl(d.clone(), &mut b)?;
    }
    Ok(env)
}

fn verify(decls: Vec<DeclInputV2>, taint: WallTaint, ty: Term) -> Result<VerifiedCertV2, KernelErrorV2> {
    let mut b = KernelBudget::default();
    let bundle = CertBundleV2 { root_id: ROOT, decls };
    let goal = GoalFrameV2 {
        root_id: ROOT,
        expected_level_params: 0,
        expected_taint: taint,
        expected_precond: PrecondHeader::top(),
        expected_ty: ty,
    };
    let cb = encode_dcert_v2(&bundle, &mut b).unwrap();
    let gb = encode_goal_v2(&goal, &mut b).unwrap();
    verify_dcert_v2(&cb, &gb, &mut KernelBudget::default())
}

#[test]
fn empty_type_bridge_is_refused_at_admission() {
    let err = add_all(&[empty_prop(), analogy("boomBridge", WallTaint::pure_s1(), Term::const_simple(EMPTY))])
        .unwrap_err();
    assert_eq!(err.code(), "E-POSIT-UNDER-LI");
    assert_eq!(err, KernelErrorV2::PositUnderLi { id: BRIDGE, name: "boomBridge".into() });
    let msg = format!("{err}");
    assert!(msg.starts_with("E-POSIT-UNDER-LI") && msg.contains("boomBridge"), "{msg}");

    // A function type into the empty type, from an inhabited source, has no witness either.
    let err = add_all(&[
        empty_prop(),
        nat_decl(),
        analogy("natToFalse", WallTaint::pure_s1(), Term::arrow(Term::const_simple(NAT), Term::const_simple(EMPTY))),
    ])
    .unwrap_err();
    assert_eq!(err.code(), "E-POSIT-UNDER-LI");
}

#[test]
fn empty_type_bridge_is_refused_by_verify_dcert_v2() {
    let decls = vec![
        empty_prop(),
        analogy("boomBridge", WallTaint::pure_s1(), Term::const_simple(EMPTY)),
        thm_from_bridge(WallTaint::pure_s1()),
    ];
    let err = verify(decls, WallTaint::pure_s1(), Term::const_simple(EMPTY)).unwrap_err();
    assert_eq!(err.code(), "E-POSIT-UNDER-LI");
}

#[test]
fn inhabited_pure_bridge_is_accepted_as_before() {
    // The bridge shape of `src/lib.rs` (`continuumBridge : Nat → Nat`), used by a pure def.
    let nat = Term::const_simple(NAT);
    let nat_to_nat = Term::arrow(nat.clone(), nat.clone());
    let use_it = DeclInputV2::Def {
        id: ROOT,
        name: "viaBridge".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty: nat_to_nat.clone(),
        val: Term::const_simple(BRIDGE),
        transparent: true,
    };
    let decls = vec![nat_decl(), analogy("continuumBridge", WallTaint::pure_s1(), nat_to_nat.clone()), use_it];
    let env = add_all(&decls).unwrap();
    let v = verify(decls, WallTaint::pure_s1(), nat_to_nat).unwrap();
    assert!(v.root_taint.is_pure_s1() && !v.uses_host_analysis);
    assert!(v.is_pure_badge());

    // Admission and export use one construction: the exporter writes the witness it found.
    let lean = export_v2_to_lean4(&env, ROOT, &mut KernelBudget::default()).unwrap();
    assert!(lean.contains("def continuumBridge"), "{lean}");
    let mut b = KernelBudget::default();
    match construct_posit_inhabitant(&env, &env.get(BRIDGE).unwrap().ty, &mut b).unwrap() {
        Some(PositInhabitant::Witness(w)) => {
            check_closed_term(&env, &w, &env.get(BRIDGE).unwrap().ty, &mut b).unwrap();
        }
        other => panic!("expected a witness, got {other:?}"),
    }

    // A bridge whose type ends in a sort is inhabited by a fresh empty family (what export writes).
    let env = add_all(&[analogy("propFormer", WallTaint::pure_s1(), Term::prop())]).unwrap();
    assert_eq!(
        construct_posit_inhabitant(&env, &Term::prop(), &mut KernelBudget::default()).unwrap(),
        Some(PositInhabitant::TypeFormer)
    );
}

#[test]
fn non_pure_bridge_stays_a_posit_under_its_wall_and_cannot_give_a_pure_theorem() {
    // 验 [S2]: admitted; a pure theorem from it is refused; an S2 theorem from it keeps S2.
    let s2_bridge = analogy("observedBridge", WallTaint::s2(), Term::const_simple(EMPTY));
    add_all(&[empty_prop(), s2_bridge.clone()]).unwrap();
    let err = add_all(&[empty_prop(), s2_bridge.clone(), thm_from_bridge(WallTaint::pure_s1())]).unwrap_err();
    assert_eq!(err.code(), "E-FW2-TAINT-DROP");
    let err = verify(
        vec![empty_prop(), s2_bridge.clone(), thm_from_bridge(WallTaint::pure_s1())],
        WallTaint::pure_s1(),
        Term::const_simple(EMPTY),
    )
    .unwrap_err();
    assert_eq!(err.code(), "E-FW2-TAINT-DROP");
    let v = verify(
        vec![empty_prop(), s2_bridge, thm_from_bridge(WallTaint::s2())],
        WallTaint::s2(),
        Term::const_simple(EMPTY),
    )
    .unwrap();
    assert!(v.root_taint.has_s2 && !v.root_taint.is_pure_s1());
    assert!(!v.is_pure_badge());
    // An S2 goal frame cannot be passed off as pure either.
    let err = verify(
        vec![
            empty_prop(),
            analogy("observedBridge", WallTaint::s2(), Term::const_simple(EMPTY)),
            thm_from_bridge(WallTaint::s2()),
        ],
        WallTaint::pure_s1(),
        Term::const_simple(EMPTY),
    )
    .unwrap_err();
    assert_eq!(err.code(), "E-FW2-TAINT-DROP");

    // 愿 [S3]: a pure theorem from it is refused as smuggling.
    let s3_bridge = analogy("stanceBridge", WallTaint::s3(), Term::const_simple(EMPTY));
    let err = add_all(&[empty_prop(), s3_bridge, thm_from_bridge(WallTaint::pure_s1())]).unwrap_err();
    assert_eq!(err.code(), "E-FW2-SMUGGLE");
}

#[test]
fn host_bridge_cone_is_never_a_pure_badge() {
    let decls = vec![empty_prop(), host(Term::const_simple(EMPTY)), thm_from_bridge(WallTaint::pure_s1())];
    let v = verify(decls, WallTaint::pure_s1(), Term::const_simple(EMPTY)).unwrap();
    // Taint alone still reads pure: that is exactly why taint alone must not decide.
    assert!(v.root_taint.is_pure_s1());
    assert!(v.uses_host_analysis);
    assert!(!v.is_pure_badge());

    // An inhabited host-bridge type changes nothing: the anchor is unchecked by the kernel.
    let nat = Term::const_simple(NAT);
    let use_it = DeclInputV2::Def {
        id: ROOT,
        name: "viaHost".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty: nat.clone(),
        val: Term::const_simple(BRIDGE),
        transparent: true,
    };
    let v = verify(vec![nat_decl(), host(nat.clone()), use_it], WallTaint::pure_s1(), nat).unwrap();
    assert!(v.root_taint.is_pure_s1() && v.uses_host_analysis && !v.is_pure_badge());
}

/// A pure `viaParent : Nat := Nat.zero` whose precondition refines `parent`.
fn refining_def(id: ConstId, parent: ConstId) -> DeclInputV2 {
    DeclInputV2::Def {
        id,
        name: "viaParent".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::refining(parent, PrecondExpr::Top),
        stratum: None,
        ty: Term::const_simple(NAT),
        val: Term::const_simple(NAT_ZERO),
        transparent: true,
    }
}

fn verify_refining(decls: Vec<DeclInputV2>, parent: ConstId) -> Result<VerifiedCertV2, KernelErrorV2> {
    let mut b = KernelBudget::default();
    let bundle = CertBundleV2 { root_id: ROOT, decls };
    let goal = GoalFrameV2 {
        root_id: ROOT,
        expected_level_params: 0,
        expected_taint: WallTaint::pure_s1(),
        expected_precond: PrecondHeader::refining(parent, PrecondExpr::Top),
        expected_ty: Term::const_simple(NAT),
    };
    let cb = encode_dcert_v2(&bundle, &mut b).unwrap();
    let gb = encode_goal_v2(&goal, &mut b).unwrap();
    verify_dcert_v2(&cb, &gb, &mut KernelBudget::default())
}

/// The cone behind the pure badge follows a declaration's refinement parent, as admission does:
/// a definition whose own value is pure is not a pure badge when the declaration it refines is a
/// host bridge or a tainted posit. The goal-bound and the goal-free badge agree.
#[test]
fn refinement_parent_is_in_the_badge_cone() {
    let nat = Term::const_simple(NAT);
    // A host bridge, reached only through the parent edge.
    let decls = vec![nat_decl(), host(nat.clone()), refining_def(ROOT, BRIDGE)];
    let env = add_all(&decls).unwrap();
    assert!(!env.get(ROOT).unwrap().uses_host_analysis);
    assert!(!env_root_pure_badge(&env, ROOT, &mut KernelBudget::default()));
    let v = verify_refining(decls, BRIDGE).unwrap();
    assert!(v.root_taint.is_pure_s1());
    assert!(!v.is_pure_badge());

    // A tainted posit (验 [S2]) as the parent.
    let decls = vec![nat_decl(), analogy("observedParent", WallTaint::s2(), nat.clone()), refining_def(ROOT, BRIDGE)];
    let env = add_all(&decls).unwrap();
    assert!(!env_root_pure_badge(&env, ROOT, &mut KernelBudget::default()));
    let v = verify_refining(decls, BRIDGE).unwrap();
    assert!(v.root_taint.is_pure_s1());
    assert!(!v.is_pure_badge());

    // Control: a pure, inhabited parent leaves the badge pure.
    let decls = vec![nat_decl(), analogy("pureParent", WallTaint::pure_s1(), nat.clone()), refining_def(ROOT, BRIDGE)];
    let env = add_all(&decls).unwrap();
    assert!(env_root_pure_badge(&env, ROOT, &mut KernelBudget::default()));
    assert!(verify_refining(decls, BRIDGE).unwrap().is_pure_badge());
}

/// Only the original execution body names the helper. Its value, the total
/// replacement and the rank evidence are all free of host constants.
#[test]
fn promoted_badge_follows_the_original_body_through_a_refinement() {
    const HELPER: ConstId = 21;
    let nat = Term::const_simple(NAT);
    let empty = Term::const_simple(EMPTY);
    let promoted = DeclInputV2::ExecDecl {
        id: ROOT,
        name: "promoted".into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::eff(),
        precond: PrecondHeader::top(),
        ty: nat.clone(),
        exec_body: Term::const_simple(HELPER),
        rank_proof: Some(RankProof {
            total_val: Term::const_simple(NAT_ZERO),
            rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
            descent_prop: Term::pi(RoleSlot::Value, empty.clone(), empty.clone()),
            descent_proof: Term::lam(RoleSlot::Value, empty, Term::Var(0)),
        }),
    };
    for (parent, pure) in [
        (host(nat.clone()), false),
        (analogy("pureParent", WallTaint::pure_s1(), nat.clone()), true),
    ] {
        let decls = vec![empty_prop(), nat_decl(), parent, refining_def(HELPER, BRIDGE), promoted.clone()];
        let v = verify(decls, WallTaint::pure_s1(), nat.clone()).unwrap();
        assert!(!v.env.get(HELPER).unwrap().uses_host_analysis);
        assert_eq!(v.is_pure_badge(), pure);
        assert_eq!(env_root_pure_badge(&v.env, ROOT, &mut KernelBudget::default()), pure);
        if pure {
            let lean = export_v2_to_lean4(&v.env, ROOT, &mut KernelBudget::default()).unwrap();
            assert!(lean.contains("def viaParent"), "missing original execution dependency");
        }
    }
}
