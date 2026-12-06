//! Independent `daoli-goal` negative controls (`G-ATK-1..4`) and positive goal-syntax parity tests.

use daoli_goal::{
    encode_goal_bundle, encode_goal_bundle_with_guitu, GuituEntry, GuituKind, PRELUDE_DCERT,
};
use daoli_kernel::{
    decode_dcert, encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput,
    KernelBudget, KernelError, Level, RoleSlot, TaintEffect, Term,
};

fn replace_root_decl(bundle: &mut CertBundle, f: impl FnOnce(&mut DeclInput)) {
    for d in &mut bundle.decls {
        let id = match d {
            DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
            _ => continue,
        };
        if id == bundle.root_id {
            f(d);
            return;
        }
    }
    panic!("root decl {} not found", bundle.root_id);
}

#[test]
fn prelude_dcert_decodes_expected_ids_1_to_35() {
    let (bundle, _) = decode_dcert(PRELUDE_DCERT, &mut KernelBudget::default()).unwrap();
    assert_eq!(bundle.root_id, 35);
    let ids: Vec<u32> = bundle
        .decls
        .iter()
        .map(|d| match d {
            DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
            DeclInput::Inductive(i) => i.id,
            DeclInput::Offer { id, .. } | DeclInput::Reading { id, .. } => *id,
        })
        .collect();
    assert_eq!(ids, vec![1, 10, 14, 15, 16, 20, 23, 25, 28, 31, 35]);
}

#[test]
fn g_atk_1_altered_theorem_conclusion_rejected() {
    let src = r#"
prelude;
theorem t_id : forall (P : Prop), P -> P := by {
  intro P h;
  exact h;
};
"#;
    let goal_bytes = encode_goal_bundle(src).unwrap();
    let (mut bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    let alt_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Premise, Term::var(0), Term::const_simple(25)),
    );
    let alt_proof = Term::lam_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::lam_clean(RoleSlot::Premise, Term::var(0), Term::const_simple(26)),
    );
    replace_root_decl(&mut bundle, |d| {
        if let DeclInput::Thm { ty, proof, .. } = d {
            *ty = alt_ty;
            *proof = alt_proof;
        }
    });
    let tampered_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn g_atk_2_tampered_s2_offer_and_goal_mismatch_rejected() {
    let src = r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
offer alt (id := 2) : "alt";
def tainted_helper [S2@1] : DBool := btrue;
theorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by {
  exact (let _ := tainted_helper in DEq.refl btrue);
};
"#;
    let goal_bytes = encode_goal_bundle(src).unwrap();
    let (mut bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    let s2_2 = TaintEffect::s2([2].into_iter().collect());
    for d in &mut bundle.decls {
        if let DeclInput::Def {
            id,
            declared_eff,
            ..
        } = d
        {
            if *id == 40 {
                *declared_eff = s2_2.clone();
            }
        }
    }
    replace_root_decl(&mut bundle, |d| {
        if let DeclInput::Thm {
            declared_eff,
            proof,
            ..
        } = d
        {
            *declared_eff = s2_2;
            *proof = Term::let_in(
                Term::const_simple(1),
                Term::const_simple(40),
                Term::app(
                    Term::app(Term::const_with(21, vec![Level::one()], vec![]), Term::const_simple(1)),
                    Term::const_simple(3),
                ),
            );
        }
    });
    let tampered_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn g_atk_3_swapped_ctor_arg_or_binder_order_rejected() {
    let orig = r#"
prelude;
inductive Pair (A B : Type) : Type where
| mk (fst : A) (snd : B) : Pair A B;
theorem pair_ok : DEq (Type 0) (Pair DBool DNat) (Pair DBool DNat) := by {
  rfl;
};
"#;
    let swapped = r#"
prelude;
inductive Pair (A B : Type) : Type where
| mk (fst : B) (snd : A) : Pair A B;
theorem pair_ok : DEq (Type 0) (Pair DBool DNat) (Pair DBool DNat) := by {
  rfl;
};
"#;
    let goal_bytes = encode_goal_bundle(orig).unwrap();
    let (mut swapped_bundle, _) =
        decode_dcert(&encode_goal_bundle(swapped).unwrap(), &mut KernelBudget::default()).unwrap();
    replace_root_decl(&mut swapped_bundle, |d| {
        if let DeclInput::Thm { proof, .. } = d {
            let pair_app = Term::app(
                Term::app(Term::const_simple(40), Term::const_simple(1)),
                Term::const_simple(10),
            );
            *proof = Term::app(
                Term::app(Term::const_with(21, vec![Level::succ(Level::one())], vec![]), Term::type0()),
                pair_app,
            );
        }
    });
    let tampered_bytes = encode_dcert(&swapped_bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn g_atk_4_mutated_universe_constraints_or_guitu_stub_rejected() {
    // Part A: Mutated universe level constraints on root theorem
    let poly_src = r#"
prelude;
theorem poly_u.{u} : DEq.{u + 2} (Sort (u + 1)) (Sort u) (Sort u) := by {
  rfl;
};
"#;
    let goal_bytes = encode_goal_bundle(poly_src).unwrap();
    let (mut bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    replace_root_decl(&mut bundle, |d| {
        if let DeclInput::Thm {
            level_constraints,
            proof,
            ..
        } = d
        {
            level_constraints.push((0, Level::one()));
            *proof = Term::app(
                Term::app(
                    Term::const_with(21, vec![Level::succ(Level::succ(Level::Param(0)))], vec![]),
                    Term::sort(Level::succ(Level::Param(0))),
                ),
                Term::sort(Level::Param(0)),
            );
        }
    });
    let tampered_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");

    // Part B: Mutated 归图 stub signature vs original 归图 goal
    let hilbert = GuituEntry {
        symbol: String::from("Hilbert"),
        kind: GuituKind::DomainStub,
        register: String::from("理"),
        role: String::from("影"),
        dep_tier: String::from("Mathlib"),
        expr: String::from("域桩(内积完备线性空间)"),
        host_lean_only: true,
    };
    let g_src = r#"
prelude;
归图 Hilbert : Type 0 := 域桩("内积完备线性空间");
theorem hilbert_refl : DEq (Type 0) Hilbert Hilbert := by { rfl; };
"#;
    let g_goal = encode_goal_bundle_with_guitu(g_src, &[hilbert.clone()]).unwrap();
    let (mut g_bundle, _) = decode_dcert(&g_goal, &mut KernelBudget::default()).unwrap();
    for d in &mut g_bundle.decls {
        if let DeclInput::Def { name, ty, val, .. } = d {
            if name == "Hilbert" {
                *ty = Term::sort(Level::succ(Level::one()));
                *val = Term::type0();
            }
        }
    }
    replace_root_decl(&mut g_bundle, |d| {
        if let DeclInput::Thm { ty, proof, .. } = d {
            let type1 = Term::sort(Level::succ(Level::one()));
            *ty = Term::app(
                Term::app(
                    Term::app(
                        Term::const_with(20, vec![Level::succ(Level::succ(Level::one()))], vec![]),
                        type1.clone(),
                    ),
                    Term::const_simple(40),
                ),
                Term::const_simple(40),
            );
            *proof = Term::app(
                Term::app(
                    Term::const_with(21, vec![Level::succ(Level::succ(Level::one()))], vec![]),
                    type1,
                ),
                Term::const_simple(40),
            );
        }
    });
    let g_tampered = encode_dcert(&g_bundle, &mut KernelBudget::default()).unwrap();
    let g_err = verify_dcert_against_goal_bundle(
        &g_tampered,
        &g_goal,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(g_err, KernelError::CertRootGoalMismatch);
    assert_eq!(g_err.code(), "E-CERT-ROOT-MISMATCH");

    let bad_empty = encode_goal_bundle("prelude; 归图 Hilbert : Type 0 := 域桩(\"\");");
    assert_eq!(bad_empty.unwrap_err().code, "E-GUITU-UNANCHORED");
    let bad_card = GuituEntry {
        register: String::new(),
        ..hilbert
    };
    assert_eq!(
        encode_goal_bundle_with_guitu("prelude; theorem t : DTrue := DTrue.intro;", &[bad_card])
            .unwrap_err()
            .code,
        "E-GUITU-MISSING"
    );
}

#[test]
fn positive_regression_and_struct_class_syntax() {
    for src in [
        "prelude; def poly_id {A : Type} (x : A) : A := x; theorem poly_id_true : DEq DBool (poly_id btrue) btrue := by { rfl; };",
        "序; 术 恒等 {甲 : Type} (乙 : 甲) : 甲 := 乙; 律 恒等真 [理] : 恒等 btrue 同于 btrue := 证 { 自反 };",
        "prelude; offer shengsheng (id := 1) : \"open\"; def tainted_bool [S2@1] : DBool := btrue; theorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by { exact (let _ := tainted_bool in DEq.refl btrue); };",
        "序; 构 Pair : Type := (fst : DBool) (snd : DNat); 律 pair_fst : DEq DBool (Pair.fst (Pair.mk btrue 0)) btrue := 证 { 自反 };",
        "序; 类 Carrier : Type 1 := (carrier : Type); 律 cls_ok : DEq (Type 0) (Carrier.carrier (Carrier.mk DBool)) DBool := 证 { 自反 };",
    ] {
        let bytes = encode_goal_bundle(src).unwrap();
        let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
        assert!(bundle.root_id >= 40);
    }
}

#[test]
fn challenger_regressions_cap_tactic_def_and_guitu_stubs() {
    use daoli_kernel::Stratum;

    // 1. Finding #2: huge numeric literal hits budget cap cleanly instead of OOM/stack overflow.
    let num_err = encode_goal_bundle("prelude; theorem big : DEq DNat 100000 100000 := by { rfl; };")
        .unwrap_err();
    assert_eq!(num_err.code, "E-LIMIT:MEMORY_BUDGET");

    // 2. Finding #3: non-root `def := by { exact e; }` works, other non-root tactic defs fail cleanly.
    let ok_tactic_def = encode_goal_bundle(
        "prelude; def h : DBool := by { exact btrue; }; theorem t : DEq DBool h btrue := by { rfl; };",
    )
    .unwrap();
    let (td_bundle, _) = decode_dcert(&ok_tactic_def, &mut KernelBudget::default()).unwrap();
    assert!(td_bundle.root_id >= 41);

    let bad_tactic_def = encode_goal_bundle(
        "prelude; def h : DEq DBool btrue btrue := by { rfl; }; theorem t : DTrue := DTrue.intro;",
    )
    .unwrap_err();
    assert_eq!(bad_tactic_def.code, "E-GOAL-NONROOT-TACTIC-DEF");

    // 3. Finding #4: `U`/`公` rejected, `S3`/`S3_EmptyDyn`/`向` keep S3 (never S1), `Type 1` stub works, S1 laundering fails.
    let base_stub = GuituEntry {
        symbol: String::from("Stub"),
        kind: GuituKind::DomainStub,
        register: String::from("理"),
        role: String::from("影"),
        dep_tier: String::from("Mathlib"),
        expr: String::from("域桩(anchor)"),
        host_lean_only: true,
    };
    for (tier, reg) in [("U", "理"), ("Mathlib", "公")] {
        let g = GuituEntry {
            dep_tier: String::from(tier),
            register: String::from(reg),
            ..base_stub.clone()
        };
        let err = encode_goal_bundle_with_guitu("prelude; theorem t : DTrue := DTrue.intro;", &[g])
            .unwrap_err();
        assert_eq!(err.code, "E-READ-IMPORT");
    }

    for (tier, reg) in [("S3", "理"), ("S3_EmptyDyn", "理"), ("Mathlib", "向")] {
        let g = GuituEntry {
            dep_tier: String::from(tier),
            register: String::from(reg),
            ..base_stub.clone()
        };
        let bytes =
            encode_goal_bundle_with_guitu("prelude; theorem t : DTrue := DTrue.intro;", &[g])
                .unwrap();
        let (b, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
        let stub_decl = b
            .decls
            .iter()
            .find(|d| matches!(d, DeclInput::Def { name, .. } if name == "Stub"))
            .expect("Stub installed");
        match stub_decl {
            DeclInput::Def { declared_eff, .. } => assert_eq!(declared_eff.stratum, Stratum::S3),
            _ => unreachable!(),
        }
    }

    let type1_stub = encode_goal_bundle(
        "prelude; 归图 Space1 : Type 1 := 域桩(\"higher\"); theorem t : DEq (Type 1) Space1 Space1 := by { rfl; };",
    )
    .unwrap();
    let (t1b, _) = decode_dcert(&type1_stub, &mut KernelBudget::default()).unwrap();
    assert!(t1b.root_id >= 41);

    let s3_g = GuituEntry {
        dep_tier: String::from("S3"),
        register: String::from("向"),
        ..base_stub
    };
    let launder_err = encode_goal_bundle_with_guitu(
        "prelude; 归图 Stub [S1] : Type 0 := 域桩(\"anchor\"); theorem t : DTrue := DTrue.intro;",
        &[s3_g],
    )
    .unwrap_err();
    assert_eq!(launder_err.code, "E-FW2-TAINT-DROP");
}

#[test]
fn opus_p1_unbalanced_brackets_and_cumulative_alloc_guard() {
    // 1. Unclosed '(' inside theorem body cannot hide later invalid declarations.
    let e1 = encode_goal_bundle(
        "prelude; theorem Y : DTrue := by { exact (DTrue.intro; }; theorem T : DFalse := by { exact magic; };",
    )
    .unwrap_err();
    assert_eq!(e1.code, "E-ELAB-SYNTAX");

    // 2. Unbalanced '(' in offer params cannot hide later declarations.
    let e2 = encode_goal_bundle(
        "prelude; offer p ( ( ); theorem T : DTrue := by { exact DTrue.intro; };",
    )
    .unwrap_err();
    assert_eq!(e2.code, "E-ELAB-SYNTAX");

    // 3. Nested balanced parens in offer params work cleanly.
    let ok = encode_goal_bundle(
        "prelude; offer p (id (1)) : \"ok\"; theorem T : DTrue := DTrue.intro;",
    )
    .unwrap();
    let (b, _) = decode_dcert(&ok, &mut KernelBudget::default()).unwrap();
    assert!(b.root_id >= 40);

    // 4. Many 512 literals hit cumulative KernelBudget allocation limit instead of OOM.
    let mut big_src = String::from("prelude; ");
    for i in 0..550 {
        big_src.push_str(&format!("def n{i} : DNat := 512; "));
    }
    big_src.push_str("theorem t : DTrue := DTrue.intro;");
    let oom_err = encode_goal_bundle(&big_src).unwrap_err();
    assert_eq!(oom_err.code, "E-LIMIT:MEMORY_BUDGET");
}

#[test]
fn route_a_goal_script_boundaries_and_quotes() {
    let ok_quote = encode_goal_bundle(
        "prelude; offer W (id := 1) : 「生生」; def ΔR : DNat := 0; theorem T : DTrue := DTrue.intro;",
    )
    .unwrap();
    let (bundle, _) = decode_dcert(&ok_quote, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= 40);

    let err_unbal = encode_goal_bundle("prelude; offer W (id := 1) : 「生生; theorem T : DTrue := DTrue.intro;")
        .unwrap_err();
    assert_eq!(err_unbal.code, "E-ELAB-SYNTAX");
}
