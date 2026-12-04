//! Comprehensive unit & wall-witness tests for `daoli-elab`.

use daoli_elab::{compile_and_verify, run_wall_suite, ElabError, CGG_OP8_HOOK_IDS};
use daoli_kernel::{encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput, KernelBudget, KernelError, RoleSlot, Stratum, TaintEffect, Term, Totality};

#[test]
fn wall_witness_suite_all_cases_pass() {
    let (report, compiled) = run_wall_suite(true);
    let mut bad = Vec::new();
    for c in &report.cases {
        if !c.passed {
            bad.push(format!("{}(inside={},verdict={},code={},detail={})", c.id, c.inside_wall, c.verdict, c.code, c.detail));
        }
    }
    assert!(bad.is_empty(), "wall witness failures: {:?}", bad);
    assert_eq!(report.passed, report.total);
    assert!(compiled.len() >= 10);
    for (id, p) in compiled {
        let lean = p.lean4.as_ref().expect("lean4 exported");
        assert!(lean.contains("#print axioms "), "missing #print axioms for {}", id);
    }
}

#[test]
fn tri_surface_en_zh_wen_all_elaborate_and_verify() {
    let en = r#"
prelude;
theorem id_en : forall (P : Prop), P -> P := by {
  intro P h;
  exact h;
};
"#;
    let zh = r#"
序;
定理 恒等中 : 凡 (甲 : 命), 甲 即 甲 := 以证 {
  引入 甲 证甲;
  确证 证甲;
};
"#;
    let wen = r#"
序;
律 恒等文 [理] : 凡 (甲 : 命), 甲 即 甲 := 证 { 引 甲 证甲; 正 证甲 };
"#;
    for (label, src) in [("en", en), ("zh", zh), ("wen", wen)] {
        let res = compile_and_verify(src, None, true).expect(label);
        assert_eq!(res.root_eff, TaintEffect::clean_s1(), "{}", label);
        assert!(res.lean4.unwrap().contains("#print axioms "));
    }
}

#[test]
fn lcf_tactic_against_independent_goal_bundle_and_wrong_goal_rejection() {
    // Build an independent goal bundle for `forall (P Q : Prop), P -> Q -> P`.
    let goal_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Premise,
                Term::var(1),
                Term::pi_clean(RoleSlot::Premise, Term::var(1), Term::var(3)),
            ),
        ),
    );
    let goal_bundle = CertBundle {
        root_id: 1,
        decls: vec![DeclInput::Thm {
            id: 1,
            name: String::from("const_k"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: goal_ty,
            proof: Term::prop(),
            level_constraints: vec![],
        }],
    };
    let goal_bytes = encode_dcert(&goal_bundle, &mut KernelBudget::default()).unwrap();

    // Solve it using standalone LCF tactic script against `goal_bytes`!
    let res = compile_and_verify("by { intro P Q hp hq; exact hp }", Some(&goal_bytes), true).unwrap();
    assert_eq!(res.root_id, 1);
    assert_eq!(res.root_eff.stratum, Stratum::S1);

    // Wrong tactic script must fail before/at kernel!
    let bad = compile_and_verify("by { intro P Q hp hq; exact hq }", Some(&goal_bytes), false);
    assert!(bad.is_err());

    // Wrong goal bundle against valid proof cert must fail at daoli_kernel!
    let wrong_goal_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Premise, Term::var(0), Term::var(1)),
    );
    let wrong_goal = encode_dcert(
        &CertBundle {
            root_id: 1,
            decls: vec![DeclInput::Thm {
                id: 1,
                name: String::from("const_k"),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: wrong_goal_ty,
                proof: Term::prop(),
                level_constraints: vec![],
            }],
        },
        &mut KernelBudget::default(),
    )
    .unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(&res.dcert_bytes, &wrong_goal, &mut KernelBudget::default())
            .unwrap_err(),
        KernelError::CertRootGoalMismatch
    );
}

#[test]
fn miller_pattern_unification_vs_non_miller_wall() {
    // Miller pattern: `(?F : DNat -> DNat) x = DNat.succ x` solves `?F := fun x => DNat.succ x`!
    let miller_ok = compile_and_verify(
        r#"
prelude;
def miller_ok : DNat -> DNat := by {
  exact (let F : DNat -> DNat := _;
         unify_check (fun (x : DNat) => F x) (fun (x : DNat) => DNat.succ x) in F);
};
"#,
        None,
        false,
    );
    assert!(miller_ok.is_ok(), "{:?}", miller_ok);

    // Non-Miller: `(?F : DNat -> DNat) (DNat.succ DNat.zero) = DNat.succ DNat.zero` -> WALL_UNDECIDABLE_DELEGATE!
    let err = compile_and_verify(
        r#"
prelude;
theorem non_miller : forall (x : DNat), DNat := by {
  intro x;
  unify ((_ : DNat -> DNat) (DNat.succ DNat.zero)) with (DNat.succ DNat.zero);
  exact x;
};
"#,
        None,
        false,
    )
    .unwrap_err();
    assert!(matches!(err, ElabError::HigherOrderUnification(_)));
    assert_eq!(err.verdict(), "WALL_UNDECIDABLE_DELEGATE");
    assert_eq!(err.code(), "E-ELAB-HIGHER-ORDER-UNIFICATION");
}

#[test]
fn inductive_nat_and_bool_proofs_and_implicits() {
    let src = r#"
prelude;
def poly_id {A : Type} (x : A) : A := x;
theorem nat_add_succ_right : forall (n m : DNat), dadd n (DNat.succ m) = DNat.succ (dadd n m) := by {
  intro n m;
  induction n;
  rfl;
  rw ih;
  rfl;
};
"#;
    let res = compile_and_verify(src, None, true).unwrap();
    assert!(res.lean4.unwrap().contains("theorem nat_add_succ_right"));
}

#[test]
fn cgg_op8_hooks_elaborate_and_verify() {
    for id in CGG_OP8_HOOK_IDS {
        let outcome = daoli_elab::elaborate_cgg_hook(id, true)
            .unwrap_or_else(|e| panic!("hook {} failed: {:?}", id, e));
        assert!(outcome.proof.dcert_bytes.starts_with(b"DCERT\x01"));
        let lean = outcome.proof.lean4.as_ref().expect("lean4 exported");
        assert!(lean.contains("#print axioms "), "missing axioms line for {}", outcome.spec.id);
    }
}
