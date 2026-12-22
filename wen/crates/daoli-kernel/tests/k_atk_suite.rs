//! Adversarial & Soundness Test Suite (`K-ATK-1..11` + `SHA-256` NIST vectors + `Nat/Eq/Acc` proofs).

use std::collections::BTreeSet;

use daoli_kernel::{
    check_constraints_acyclic, decode_dcert, encode_dcert, export_env_to_lean4, is_def_eq_with_ctx,
    level_can_be_zero, level_eq, level_leq, verify_dcert_against_goal_bundle, whnf_with_ctx, CertBundle, CtorInput,
    DeclInput, DeclKind, Env, InductiveInput, KernelBudget, KernelError, Level, MetadataTable,
    RoleSlot, Sha256, Stratum, TaintEffect, Term, Totality,
};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}

fn add_bool(env: &mut Env, budget: &mut KernelBudget) {
    // id=1: Bool : Type 0; ctors: 2=false, 3=true; rec=4
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 1,
            name: "DBool".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::type0(),
            ctors: vec![
                CtorInput {
                    id: 2,
                    name: "bfalse".into(),
                    ty: Term::const_simple(1),
                },
                CtorInput {
                    id: 3,
                    name: "btrue".into(),
                    ty: Term::const_simple(1),
                },
            ],
            rec_id: 4,
            rec_name: "DBool.rec".into(),
            level_constraints: vec![],
        }),
        budget,
    )
    .expect("DBool inductive should check");
}

fn nat_decl() -> DeclInput {
    // id=10: DNat : Type 0; ctors: 11=zero, 12=succ; rec=13
    DeclInput::Inductive(InductiveInput {
        id: 10,
        name: "DNat".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 0,
        mutual_count: 1,
        ty: Term::type0(),
        ctors: vec![
            CtorInput {
                id: 11,
                name: "zero".into(),
                ty: Term::const_simple(10),
            },
            CtorInput {
                id: 12,
                name: "succ".into(),
                ty: Term::pi_clean(
                    RoleSlot::Domain,
                    Term::const_simple(10),
                    Term::const_simple(10),
                ),
            },
        ],
        rec_id: 13,
        rec_name: "DNat.rec".into(),
        level_constraints: vec![],
    })
}

fn eq_decl() -> DeclInput {
    // id=20: DEq.{u} (A : Sort u) (a : A) : A -> Prop; ctor 21=refl; rec=22
    // Params: A (Sort Param 0), a (Var 0). Index: b (Var 1). Result: Prop.
    let eq_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::sort(Level::param(0)),
        Term::pi_clean(
            RoleSlot::Value,
            Term::var(0),
            Term::pi_clean(RoleSlot::Value, Term::var(1), Term::prop()),
        ),
    );
    // refl : Pi (A : Sort u) (a : A), DEq.{u} A a a
    let refl_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::sort(Level::param(0)),
        Term::pi_clean(
            RoleSlot::Value,
            Term::var(0),
            Term::app(
                Term::app(
                    Term::app(
                        Term::const_with(20, vec![Level::param(0)], vec![]),
                        Term::var(1),
                    ),
                    Term::var(0),
                ),
                Term::var(0),
            ),
        ),
    );
    DeclInput::Inductive(InductiveInput {
        id: 20,
        name: "DEq".into(),
        level_params: 1,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        num_params: 2,
        mutual_count: 1,
        ty: eq_ty,
        ctors: vec![CtorInput {
            id: 21,
            name: "refl".into(),
            ty: refl_ty,
        }],
        rec_id: 22,
        rec_name: "DEq.rec".into(),
        level_constraints: vec![],
    })
}

fn nat_lit(n: u32) -> Term {
    let mut t = Term::const_simple(11);
    for _ in 0..n {
        t = Term::app(Term::const_simple(12), t);
    }
    t
}

#[test]
fn test_sha256_nist_vectors() {
    assert_eq!(
        hex(&Sha256::digest(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(&Sha256::digest(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        hex(&Sha256::digest(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn k_atk_1_universe_algebra_and_cycles() {
    let mut b = KernelBudget::default();
    let u = Level::param(0);
    let v = Level::param(1);

    // max u 1 == 1 MUST BE FALSE (catches {0, 1}-only evaluation bug!)
    assert!(!level_eq(&Level::max(u.clone(), Level::one()), &Level::one(), &mut b).unwrap());
    assert!(!level_leq(&Level::max(u.clone(), Level::one()), &Level::one(), &mut b).unwrap());

    // max (succ u) 1 == succ u MUST BE TRUE
    assert!(level_eq(
        &Level::max(Level::succ(u.clone()), Level::one()),
        &Level::succ(u.clone()),
        &mut b
    )
    .unwrap());

    // imax u (succ v) == max u (succ v) MUST BE TRUE
    assert!(level_eq(
        &Level::imax(u.clone(), Level::succ(v.clone())),
        &Level::max(u.clone(), Level::succ(v.clone())),
        &mut b
    )
    .unwrap());

    // u == succ u MUST BE FALSE
    assert!(!level_eq(&u, &Level::succ(u.clone()), &mut b).unwrap());

    // can_be_zero checks
    assert!(level_can_be_zero(&Level::imax(Level::one(), u.clone()), &mut b).unwrap());
    assert!(level_can_be_zero(&u, &mut b).unwrap());
    assert!(!level_can_be_zero(&Level::succ(u.clone()), &mut b).unwrap());

    // Cyclic constraints u = succ u and mutual cycle u = v /\ v = succ u MUST fail!
    assert_eq!(
        check_constraints_acyclic(&[(0, Level::succ(Level::param(0)))], &mut b),
        Err(KernelError::LevelCycle)
    );
    assert_eq!(
        check_constraints_acyclic(
            &[(0, Level::param(1)), (1, Level::succ(Level::param(0)))],
            &mut b
        ),
        Err(KernelError::LevelCycle)
    );
}

#[test]
fn k_atk_2_strict_positivity_aliases_and_mutual_nested() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();

    // Transparent alias: def Neg (X : Type 0) : Type 0 := X -> Prop
    // Wait: (X -> Prop) has type Sort (imax 1 0) = Prop (Sort 0), which is a Term::Sort(Zero) -> Type 0!
    env.add_decl(
        DeclInput::Def {
            id: 50,
            name: "NegAlias".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::pi_clean(RoleSlot::Domain, Term::type0(), Term::type0()),
            val: Term::lam_clean(
                RoleSlot::Domain,
                Term::type0(),
                Term::pi_clean(RoleSlot::Domain, Term::var(0), Term::prop()),
            ),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .expect("NegAlias checks");

    // 1. Negative occurrence hidden behind transparent alias `NegAlias Bad -> Bad`
    let err = env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 51,
            name: "BadAlias".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::type0(),
            ctors: vec![CtorInput {
                id: 52,
                name: "mk".into(),
                ty: Term::pi_clean(
                    RoleSlot::Domain,
                    Term::app(Term::const_simple(50), Term::const_simple(51)),
                    Term::const_simple(51),
                ),
            }],
            rec_id: 53,
            rec_name: "BadAlias.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    );
    assert_eq!(err, Err(KernelError::NonStrictlyPositive));

    // 2. Mutual inductive rejected in v1
    let err_mut = env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 60,
            name: "MutInd".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 2,
            ty: Term::type0(),
            ctors: vec![],
            rec_id: 61,
            rec_name: "MutInd.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    );
    assert_eq!(err_mut, Err(KernelError::UnsupportedMutualOrNested));

    // 3. Nested inductive `Box Nest -> Nest` rejected in v1
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 70,
            name: "BoxT".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 1,
            mutual_count: 1,
            ty: Term::pi_clean(RoleSlot::Domain, Term::type0(), Term::type0()),
            ctors: vec![CtorInput {
                id: 71,
                name: "mk".into(),
                ty: Term::pi_clean(
                    RoleSlot::Domain,
                    Term::type0(),
                    Term::pi_clean(
                        RoleSlot::Value,
                        Term::var(0),
                        Term::app(Term::const_simple(70), Term::var(1)),
                    ),
                ),
            }],
            rec_id: 72,
            rec_name: "BoxT.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .expect("BoxT checks");

    let err_nest = env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 73,
            name: "Nest".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::type0(),
            ctors: vec![CtorInput {
                id: 74,
                name: "mk".into(),
                ty: Term::pi_clean(
                    RoleSlot::Domain,
                    Term::app(Term::const_simple(70), Term::const_simple(73)),
                    Term::const_simple(73),
                ),
            }],
            rec_id: 75,
            rec_name: "Nest.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    );
    assert_eq!(err_nest, Err(KernelError::UnsupportedMutualOrNested));
}

#[test]
fn k_atk_3_subsingleton_elimination_lean4_rule() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    add_bool(&mut env, &mut b);
    env.add_decl(eq_decl(), &mut b).unwrap();

    // 1. Or : Prop -> Prop -> Prop (2 constructors -> large elim FORBIDDEN)
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 30,
            name: "DOr".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: Term::pi_clean(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop()),
            ),
            ctors: vec![
                CtorInput {
                    id: 31,
                    name: "inl".into(),
                    ty: Term::pi_clean(
                        RoleSlot::Domain,
                        Term::prop(),
                        Term::pi_clean(
                            RoleSlot::Domain,
                            Term::prop(),
                            Term::pi_clean(
                                RoleSlot::Proof,
                                Term::var(1),
                                Term::app(
                                    Term::app(Term::const_simple(30), Term::var(2)),
                                    Term::var(1),
                                ),
                            ),
                        ),
                    ),
                },
                CtorInput {
                    id: 32,
                    name: "inr".into(),
                    ty: Term::pi_clean(
                        RoleSlot::Domain,
                        Term::prop(),
                        Term::pi_clean(
                            RoleSlot::Domain,
                            Term::prop(),
                            Term::pi_clean(
                                RoleSlot::Proof,
                                Term::var(0),
                                Term::app(
                                    Term::app(Term::const_simple(30), Term::var(2)),
                                    Term::var(1),
                                ),
                            ),
                        ),
                    ),
                },
            ],
            rec_id: 33,
            rec_name: "DOr.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .expect("DOr checks");
    let DeclKind::Inductive(or_info) = &env.get(30).unwrap().kind else {
        panic!("expected inductive");
    };
    assert!(!or_info.allows_large_elim, "DOr must forbid large elim");
    assert_eq!(env.get(33).unwrap().level_params, 0);

    // 2. Wrapped-index constructor: `Wrap (f : DBool -> DBool) : DBool -> Prop`
    //    `mk (b : DBool) : Wrap f (f b)` -> MUST FORBID large elim (Lean 4 inductive.cpp:440-495)!
    let bool_to_bool = Term::pi_clean(
        RoleSlot::Domain,
        Term::const_simple(1),
        Term::const_simple(1),
    );
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 34,
            name: "Wrap".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 1,
            mutual_count: 1,
            ty: Term::pi_clean(
                RoleSlot::Domain,
                bool_to_bool.clone(),
                Term::pi_clean(RoleSlot::Value, Term::const_simple(1), Term::prop()),
            ),
            ctors: vec![CtorInput {
                id: 35,
                name: "mk".into(),
                ty: Term::pi_clean(
                    RoleSlot::Domain,
                    bool_to_bool,
                    Term::pi_clean(
                        RoleSlot::Value,
                        Term::const_simple(1),
                        Term::app(
                            Term::app(Term::const_simple(34), Term::var(1)),
                            Term::app(Term::var(1), Term::var(0)), // f b (wrapped!)
                        ),
                    ),
                ),
            }],
            rec_id: 36,
            rec_name: "Wrap.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .expect("Wrap checks");
    let DeclKind::Inductive(wrap_info) = &env.get(34).unwrap().kind else {
        panic!("expected inductive");
    };
    assert!(
        !wrap_info.allows_large_elim,
        "Wrap with `mk (b : Bool) : Wrap f (f b)` MUST forbid large elim!"
    );

    // 3. Polymorphic Sort u inductive with 2 ctors CAN specialize to Sort 0 -> MUST forbid large elim!
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 37,
            name: "PolyTwo".into(),
            level_params: 1,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::sort(Level::param(0)),
            ctors: vec![
                CtorInput {
                    id: 38,
                    name: "c0".into(),
                    ty: Term::const_with(37, vec![Level::param(0)], vec![]),
                },
                CtorInput {
                    id: 39,
                    name: "c1".into(),
                    ty: Term::const_with(37, vec![Level::param(0)], vec![]),
                },
            ],
            rec_id: 40,
            rec_name: "PolyTwo.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .expect("PolyTwo checks");
    let DeclKind::Inductive(poly_info) = &env.get(37).unwrap().kind else {
        panic!("expected inductive");
    };
    assert!(
        !poly_info.allows_large_elim,
        "PolyTwo : Sort u can specialize to Sort 0 so must forbid large elim"
    );

    // 4. DEq (1 ctor, 0 non-param fields) and DFalse (0 ctors) MUST ALLOW large elim!
    let DeclKind::Inductive(eq_info) = &env.get(20).unwrap().kind else {
        panic!("expected inductive");
    };
    assert!(eq_info.allows_large_elim, "DEq must allow large elim");
}

#[test]
fn k_atk_4_partial_exiled_from_logical_env() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    add_bool(&mut env, &mut b);

    let err = env.add_decl(
        DeclInput::Def {
            id: 100,
            name: "boom".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Partial,
            ty: Term::const_simple(1),
            val: Term::const_simple(2),
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    );
    assert_eq!(err, Err(KernelError::PartialInLogicalEnv));
}

#[test]
fn k_atk_5_6_7_8_taint_lattice_closure_dead_let_u_and_offers() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    add_bool(&mut env, &mut b);

    // K-ATK-6: Non-subset BTreeSet comparison `{1}` vs `{2}` must be incomparable (NOT lexicographic!).
    let eff_v1 = TaintEffect::s2([1u32].into_iter().collect());
    let eff_v2 = TaintEffect::s2([2u32].into_iter().collect());
    let eff_v12 = TaintEffect::s2([1u32, 2u32].into_iter().collect());
    assert!(!eff_v1.le_taint(&eff_v2));
    assert!(!eff_v2.le_taint(&eff_v1));
    assert!(eff_v1.le_taint(&eff_v12));
    assert!(eff_v2.le_taint(&eff_v12));
    assert!(!TaintEffect::reading_u().le_taint(&eff_v12));
    assert!(!TaintEffect::clean_s1().le_taint(&TaintEffect::reading_u()));

    // Register a genuine S2@{1} constant: `val_v1 : DBool @[S2@{1}]`
    env.add_decl(
        DeclInput::Def {
            id: 101,
            name: "val_v1".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: eff_v1.clone(),
            totality: Totality::Total,
            ty: Term::const_simple(1),
            val: Term::const_simple(3),
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    )
    .expect("val_v1 checks");

    // K-ATK-5a: Dead `let p := val_v1 in bfalse` claiming clean [S1] MUST FAIL `TaintDrop`!
    let dead_let = env.add_decl(
        DeclInput::Def {
            id: 102,
            name: "dead_let_drop".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::const_simple(1),
            val: Term::let_in(
                Term::const_simple(1),
                Term::const_simple(101),
                Term::const_simple(2),
            ),
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    );
    assert_eq!(dead_let, Err(KernelError::TaintDrop));

    // K-ATK-5b: Closure capturing `val_v1` while claiming `capture_eff = S1` inside an S2@{1} decl
    // MUST FAIL `CaptureEffMismatch`!
    let sneaky_closure = env.add_decl(
        DeclInput::Def {
            id: 103,
            name: "sneaky_thunk".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: eff_v1.clone(),
            totality: Totality::Total,
            ty: Term::pi_clean(
                RoleSlot::Domain,
                Term::const_simple(1),
                Term::const_simple(1),
            ),
            val: Term::Lam {
                role: RoleSlot::Domain,
                dom_eff: TaintEffect::clean_s1(),
                capture_eff: TaintEffect::clean_s1(), // lies about capturing val_v1!
                dom: Box::new(Term::const_simple(1)),
                body: Box::new(Term::const_simple(101)),
            },
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    );
    assert_eq!(sneaky_closure, Err(KernelError::CaptureEffMismatch));

    // K-ATK-5c: Callback domain mismatch: passing `val_v1` to `fun (x : DBool @ S1) => x` MUST fail!
    let id_s1 = Term::lam_clean(RoleSlot::Domain, Term::const_simple(1), Term::var(0));
    let dom_mismatch = env.add_decl(
        DeclInput::Def {
            id: 104,
            name: "dom_mismatch".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: eff_v1.clone(),
            totality: Totality::Total,
            ty: Term::const_simple(1),
            val: Term::app(id_s1, Term::const_simple(101)),
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    );
    assert_eq!(dom_mismatch, Err(KernelError::DomEffMismatch));

    // K-ATK-6b: Declaring [S1] with non-empty offers `{1}` MUST fail `TaintDrop`!
    let mut bad_s1_offers = BTreeSet::new();
    bad_s1_offers.insert(1);
    let bad_s1 = env.add_decl(
        DeclInput::Def {
            id: 105,
            name: "bad_s1".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect {
                stratum: Stratum::S1,
                offers: bad_s1_offers,
                eff_vars: BTreeSet::new(),
            },
            totality: Totality::Total,
            ty: Term::const_simple(1),
            val: Term::const_simple(2),
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    );
    assert_eq!(bad_s1, Err(KernelError::TaintDrop));

    // K-ATK-7: `[U]` reading in binder type or Reading decl in logical Env MUST fail `ReadImport`!
    let u_in_sig = env.add_decl(
        DeclInput::Def {
            id: 106,
            name: "u_leak".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::Pi {
                role: RoleSlot::Domain,
                dom_eff: TaintEffect::reading_u(),
                latent_eff: TaintEffect::clean_s1(),
                dom: Box::new(Term::const_simple(1)),
                cod: Box::new(Term::const_simple(1)),
            },
            val: Term::Lam {
                role: RoleSlot::Domain,
                dom_eff: TaintEffect::reading_u(),
                capture_eff: TaintEffect::clean_s1(),
                dom: Box::new(Term::const_simple(1)),
                body: Box::new(Term::var(0)),
            },
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    );
    assert_eq!(u_in_sig, Err(KernelError::ReadImport));
    assert_eq!(
        env.add_decl(
            DeclInput::Reading {
                id: 1,
                name: "r1".into(),
                summary: "reading".into(),
            },
            &mut b
        ),
        Err(KernelError::ReadImport)
    );

    // K-ATK-8: Bodyless `[S3]` Offer CANNOT enter logical `Env` and CANNOT carry `lean_anchors`!
    assert_eq!(
        env.add_decl(
            DeclInput::Offer {
                id: 1,
                name: "shengsheng".into(),
                summary: "keep future open".into(),
                has_lean_anchors: false,
            },
            &mut b
        ),
        Err(KernelError::OfferInLogicalEnv)
    );
    assert_eq!(
        env.add_decl(
            DeclInput::Offer {
                id: 1,
                name: "shengsheng".into(),
                summary: "keep future open".into(),
                has_lean_anchors: true,
            },
            &mut b
        ),
        Err(KernelError::OfferLeanAnchor)
    );
    let mut meta = MetadataTable::new();
    assert_eq!(
        meta.register_offer(1, "v".into(), "s".into(), true),
        Err(KernelError::OfferLeanAnchor)
    );
    assert!(meta.register_offer(1, "v".into(), "s".into(), false).is_ok());
}

fn arithmetic_bundle() -> CertBundle {
    // Define `add : DNat -> DNat -> DNat` using `DNat.rec.{1}`!
    // add = fun (n : DNat) (m : DNat) =>
    //   DNat.rec.{1} (fun _ => DNat) m (fun (_ : DNat) (ih : DNat) => succ ih) n
    let nat_ty = Term::const_simple(10);
    let add_ty = Term::pi_clean(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::pi_clean(RoleSlot::Value, nat_ty.clone(), nat_ty.clone()),
    );
    let motive = Term::lam_clean(RoleSlot::Value, nat_ty.clone(), nat_ty.clone());
    let succ_minor = Term::lam_clean(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::lam_clean(
            RoleSlot::Premise,
            nat_ty.clone(),
            Term::app(Term::const_simple(12), Term::var(0)),
        ),
    );
    let add_body = Term::lam_clean(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::lam_clean(
            RoleSlot::Value,
            nat_ty.clone(),
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::const_with(13, vec![Level::one()], vec![]),
                            motive,
                        ),
                        Term::var(0), // m
                    ),
                    succ_minor,
                ),
                Term::var(1), // n
            ),
        ),
    );
    let add = DeclInput::Def {
        id: 14,
        name: "dadd".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty: add_ty,
        val: add_body,
        transparent: true,
        level_constraints: vec![],
    };

    // Prove theorem `add_2_3_eq_5 : DEq.{1} DNat (dadd 2 3) 5 := DEq.refl.{1} DNat 5`!
    let add_2_3 = Term::app(Term::app(Term::const_simple(14), nat_lit(2)), nat_lit(3));
    let thm_ty = Term::app(
        Term::app(
            Term::app(Term::const_with(20, vec![Level::one()], vec![]), nat_ty.clone()),
            add_2_3,
        ),
        nat_lit(5),
    );
    let thm_proof = Term::app(
        Term::app(Term::const_with(21, vec![Level::one()], vec![]), nat_ty.clone()),
        nat_lit(5),
    );
    let theorem = DeclInput::Thm {
        id: 25,
        name: "add_2_3_eq_5".into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty: thm_ty,
        proof: thm_proof,
        level_constraints: vec![],
    };
    CertBundle { root_id: 25, decls: vec![nat_decl(), eq_decl(), add, theorem] }
}

#[test]
fn k_atk_9_acc_rec_callback() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    add_bool(&mut env, &mut b);
    env.add_decl(nat_decl(), &mut b).unwrap();

    // id=40: DAcc (A : Type 0) (R : A -> A -> Prop) : A -> Prop
    // ctor 41=intro : Pi (A : Type 0) (R : A -> A -> Prop) (x : A) (h : Pi (y : A) (r : R y x), DAcc A R y), DAcc A R x
    // rec=42
    let r_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::var(0),
        Term::pi_clean(RoleSlot::Domain, Term::var(1), Term::prop()),
    );
    let acc_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::type0(),
        Term::pi_clean(
            RoleSlot::Domain,
            r_ty.clone(),
            Term::pi_clean(RoleSlot::Value, Term::var(1), Term::prop()),
        ),
    );
    let h_ty = Term::pi_clean(
        RoleSlot::Value,
        Term::var(2), // A
        Term::pi_clean(
            RoleSlot::Proof,
            Term::app(Term::app(Term::var(2), Term::var(0)), Term::var(1)), // R y x
            Term::app(
                Term::app(Term::app(Term::const_simple(40), Term::var(4)), Term::var(3)),
                Term::var(1), // y
            ),
        ),
    );
    let intro_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::type0(),
        Term::pi_clean(
            RoleSlot::Domain,
            r_ty,
            Term::pi_clean(
                RoleSlot::Value,
                Term::var(1),
                Term::pi_clean(
                    RoleSlot::Proof,
                    h_ty,
                    Term::app(
                        Term::app(Term::app(Term::const_simple(40), Term::var(3)), Term::var(2)),
                        Term::var(1), // x (bare whole index var!)
                    ),
                ),
            ),
        ),
    );
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 40,
            name: "DAcc".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: acc_ty,
            ctors: vec![CtorInput {
                id: 41,
                name: "intro".into(),
                ty: intro_ty,
            }],
            rec_id: 42,
            rec_name: "DAcc.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .expect("DAcc inductive must check");
    let DeclKind::Inductive(acc_info) = &env.get(40).unwrap().kind else {
        panic!("expected inductive");
    };
    assert!(acc_info.allows_large_elim, "DAcc MUST allow large elim!");

    check_acc_depth(&mut env);
    let lean = export_env_to_lean4(&env, 53).unwrap();
    assert!(lean.contains("inductive DAcc "));
}

#[test]
fn k_atk_10_shared_budget_level_explosion_and_deep_skewed_tree() {
    // 1. Zero-term-reduction universe branch explosion with two structurally
    //    different-but-equal levels (16 distinct params in IMax RHS!) so the
    //    structural fast-path does not bypass `compare_branches`.
    let mut lvl1 = Level::param(0);
    let mut lvl2 = Level::param(0);
    for i in 1..16u32 {
        lvl1 = Level::imax(Level::one(), Level::max(lvl1, Level::param(i)));
        lvl2 = Level::imax(Level::one(), Level::max(Level::param(i), lvl2));
    }
    let mut tight = KernelBudget::tight(100_000, 64, 1_000_000, 512);
    // Identical level takes structural fast-path with zero branch charges.
    assert_eq!(level_eq(&lvl1, &lvl1, &mut tight), Ok(true));
    assert_eq!(tight.level_branches, 0);
    // Structurally different-but-equal levels exercise branch splitting and hit the cap.
    let res = level_eq(&lvl1, &lvl2, &mut tight);
    assert_eq!(res, Err(KernelError::LimitLevelBranch));

    // 63+ branch parameters rejected upfront.
    let mut lvl63 = Level::param(0);
    for i in 1..63u32 {
        lvl63 = Level::imax(Level::one(), Level::max(lvl63, Level::param(i)));
    }
    let mut large_br = KernelBudget::default();
    assert_eq!(level_eq(&lvl63, &Level::succ(lvl63.clone()), &mut large_br), Err(KernelError::LimitLevelBranch));

    // 2. 5,000-deep skewed Let tree: fails cleanly on max_depth=512, succeeds iteratively on max_depth=6000!
    let mut deep = Term::prop();
    for _ in 0..5_000 {
        deep = Term::let_in(Term::type0(), Term::prop(), deep);
    }
    let env = Env::new();
    let mut b_small = KernelBudget::tight(100_000, 64, 1_000_000, 512);
    assert_eq!(
        whnf_with_ctx(&env, &[], &deep, &mut b_small),
        Err(KernelError::LimitDepth)
    );

    let mut b_large = KernelBudget::default();
    b_large.max_depth = 6_000;
    b_large.max_traversals = 20_000_000;
    b_large.max_alloc_bytes = 64 * 1024 * 1024;
    let shifted = deep.shift(0, 0, &mut b_large);
    assert!(shifted.is_ok(), "5,000-deep iterative traversal must not stack overflow!");
}

#[test]
fn k_atk_11_dcert_root_binding_tamper_trailing_and_wrong_goal() {
    let mut b = KernelBudget::default();
    let nat_ty = Term::const_simple(10);
    let goal_0_eq_0 = Term::app(
        Term::app(
            Term::app(Term::const_with(20, vec![Level::one()], vec![]), nat_ty.clone()),
            nat_lit(0),
        ),
        nat_lit(0),
    );
    let wrong_goal_0_eq_1 = Term::app(
        Term::app(
            Term::app(Term::const_with(20, vec![Level::one()], vec![]), nat_ty.clone()),
            nat_lit(0),
        ),
        nat_lit(1),
    );

    let bundle = CertBundle {
        root_id: 25,
        decls: vec![
            nat_decl(),
            eq_decl(),
            DeclInput::Thm {
                id: 25,
                name: "zero_eq_zero".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: goal_0_eq_0.clone(),
                proof: Term::app(
                    Term::app(Term::const_with(21, vec![Level::one()], vec![]), nat_ty),
                    nat_lit(0),
                ),
                level_constraints: vec![],
            },
        ],
    };

    let bytes = encode_dcert(&bundle, &mut b).expect("encode dcert");

    // 1. Valid goal -> PASS
    let mut b1 = KernelBudget::default();
    let (v, env) = verify_dcert_against_goal_bundle(&bytes, &bytes, &mut b1)
        .expect("valid cert must pass");
    assert_eq!(v.root_id, 25);
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &nat_lit(0), &nat_lit(0), &mut b1).unwrap());

    // 2. Wrong expected root goal -> MUST FAIL `CertRootGoalMismatch`!
    let mut wrong_bundle = bundle.clone();
    let DeclInput::Thm { ty, .. } = wrong_bundle.decls.last_mut().unwrap() else { unreachable!() };
    *ty = wrong_goal_0_eq_1;
    let wrong = encode_dcert(&wrong_bundle, &mut b).unwrap();
    let mut b2 = KernelBudget::default();
    assert_eq!(
        verify_dcert_against_goal_bundle(&bytes, &wrong, &mut b2).unwrap_err(),
        KernelError::CertRootGoalMismatch
    );

    // 3. Bit-flipped payload -> MUST FAIL `CertBadChecksum`!
    let mut tampered = bytes.clone();
    tampered[12] ^= 0xff;
    let mut b3 = KernelBudget::default();
    assert_eq!(
        decode_dcert(&tampered, &mut b3).unwrap_err(),
        KernelError::CertBadChecksum
    );

    // 4. Trailing garbage byte (even with recomputed checksum!) -> MUST FAIL `CertTrailingBytes`!
    let payload_len = bytes.len() - 32;
    let mut with_extra = bytes[..payload_len].to_vec();
    with_extra.push(0x42);
    let new_hash = Sha256::digest(&with_extra);
    with_extra.extend_from_slice(&new_hash);
    let mut b4 = KernelBudget::default();
    assert_eq!(
        decode_dcert(&with_extra, &mut b4).unwrap_err(),
        KernelError::CertTrailingBytes { extra: 1 }
    );

    // 5. Duplicate ConstId -> MUST FAIL `DuplicateConstId`!
    let mut dup_bundle = bundle.clone();
    dup_bundle.decls.push(bundle.decls[2].clone());
    let dup_bytes = encode_dcert(&dup_bundle, &mut KernelBudget::default()).unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(
            &dup_bytes,
            &bytes,
            &mut KernelBudget::default()
        )
        .unwrap_err(),
        KernelError::DuplicateConstId { id: 25 }
    );

    // 6. Forward reference -> MUST FAIL `ForwardConstRef`!
    let fwd_bundle = CertBundle {
        root_id: 1,
        decls: vec![DeclInput::Def {
            id: 1,
            name: "fwd".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::const_simple(99),
            val: Term::const_simple(99),
            transparent: false,
            level_constraints: vec![],
        }],
    };
    let fwd_bytes = encode_dcert(&fwd_bundle, &mut KernelBudget::default()).unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(
            &fwd_bytes,
            &bytes,
            &mut KernelBudget::default()
        )
        .unwrap_err(),
        KernelError::ForwardConstRef {
            caller: 1,
            target: 99
        }
    );
}

fn apps<const N: usize>(head: Term, args: [Term; N]) -> Term {
    args.into_iter().fold(head, Term::app)
}

fn definition(id: u32, name: &str, ty: Term, val: Term) -> DeclInput {
    DeclInput::Def {
        id,
        name: name.into(),
        level_params: 0,
        eff_params: 0,
        declared_eff: TaintEffect::clean_s1(),
        totality: Totality::Total,
        ty,
        val,
        transparent: true,
        level_constraints: vec![],
    }
}

fn check_acc_depth(env: &mut Env) {
    let c = Term::const_simple;
    let v = Term::var;
    let lam = |dom, body| Term::lam_clean(RoleSlot::Value, dom, body);
    let pi = |dom, body| Term::pi_clean(RoleSlot::Value, dom, body);
    let cases = |motive, no, yes, x| {
        apps(Term::const_with(4, vec![Level::one()], vec![]), [motive, no, yes, x])
    };
    let mut define = |id, name, ty, val| {
        env.add_decl(definition(id, name, ty, val), &mut KernelBudget::default()).unwrap();
    };

    // R y false = False, R y true = (false = y), both in their Church encoding.
    // Thus the only edge is false < true. An edge transports any predicate of false to y.
    let predicate = pi(c(1), Term::prop());
    let empty = pi(Term::prop(), v(0));
    let equal_false_y = pi(predicate.clone(), pi(Term::app(v(0), c(2)), Term::app(v(1), v(3))));
    define(50, "edge", pi(c(1), pi(c(1), Term::prop())),
        lam(c(1), lam(c(1), cases(lam(c(1), Term::prop()), empty, equal_false_y, v(0)))));
    let edge = |y, x| apps(c(50), [y, x]);
    let edge_proof = lam(predicate, lam(Term::app(v(0), c(2)), v(0)));
    define(51, "false_lt_true", edge(c(2), c(3)), edge_proof);

    let acc = |x| apps(c(40), [c(1), c(50), x]);
    let intro = |x, h| apps(c(41), [c(1), c(50), x, h]);
    // No predecessor at false. At true, transport the false witness along the edge.
    let h0 = lam(c(1), lam(edge(v(0), c(2)), Term::app(v(0), acc(v(1)))));
    define(52, "acc_false", acc(c(2)), intro(c(2), h0));
    let h1 = lam(c(1), lam(edge(v(0), c(3)), apps(v(0), [lam(c(1), acc(v(0))), c(52)])));
    define(53, "acc_true", acc(c(3)), intro(c(3), h1));

    // The step returns one at the leaf and succ (ih false false_lt_true) at true.
    let ih_ty = |x_under_y| pi(c(1), pi(edge(v(0), x_under_y), c(10)));
    let branch_ty = lam(c(1), pi(ih_ty(v(1)), c(10)));
    let leaf = lam(ih_ty(c(2)), nat_lit(1));
    let parent = lam(ih_ty(c(3)), Term::app(c(12), apps(v(0), [c(2), c(51)])));
    let h_ty = pi(c(1), pi(edge(v(0), v(1)), acc(v(1))));
    let step = lam(c(1), lam(h_ty, lam(ih_ty(v(2)),
        Term::app(cases(branch_ty, leaf, parent, v(2)), v(0)))));
    let motive = lam(c(1), lam(acc(v(0)), c(10)));
    for (index, witness, depth) in [(2, 52, 1), (3, 53, 2)] {
        let term = apps(Term::const_with(42, vec![Level::one()], vec![]),
            [c(1), c(50), motive.clone(), step.clone(), c(index), c(witness)]);
        let mut b = KernelBudget::default();
        daoli_kernel::check_closed_term(env, &term, &c(10), &TaintEffect::clean_s1(), &mut b)
            .expect("well-typed DAcc.rec.{1} application");
        let whnf = whnf_with_ctx(env, &[], &term, &mut b).unwrap();
        assert!(is_def_eq_with_ctx(env, &mut vec![], &whnf, &nat_lit(depth), &mut b).unwrap());
    }
}

#[test]
fn wasm_certificate_fixtures() {
    // Set DAOLI_FIXTURE_DIR to regenerate. The default run compares the wire bytes
    // with the checked-in vectors used directly by the standalone Node suite.
    let fixture_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let fixture = |name: &str, bundle: &CertBundle| {
        let bytes = encode_dcert(bundle, &mut KernelBudget::default()).unwrap();
        let file = format!("{name}.dcert");
        if let Some(dir) = std::env::var_os("DAOLI_FIXTURE_DIR") {
            std::fs::write(std::path::Path::new(&dir).join(file), &bytes).unwrap();
        } else {
            assert_eq!(std::fs::read(fixture_dir.join(file)).unwrap(), bytes, "{name}");
        }
        bytes
    };
    let valid = arithmetic_bundle();
    let cert = fixture("add_2_3_eq_5", &valid);
    let (_, env) = verify_dcert_against_goal_bundle(&cert, &cert, &mut KernelBudget::default()).unwrap();
    let lean = export_env_to_lean4(&env, valid.root_id).unwrap();
    assert!(lean.contains("set_option genInjectivity false"));
    assert!(lean.contains("#print axioms add_2_3_eq_5"));
    let mut goal = valid.clone();
    fixture("goal", &goal);
    // A well-typed change in the trusted vocabulary must fail even when the
    // identical certificate and goal previously passed conversion.
    let mut different = goal.clone();
    let add = different.decls.iter_mut().find_map(|decl| match decl {
        DeclInput::Def { transparent, .. } => Some(transparent),
        _ => None,
    }).unwrap();
    *add = !*add;
    let other = fixture("different_vocabulary", &different);
    assert_eq!(verify_dcert_against_goal_bundle(&cert, &other, &mut KernelBudget::default()).unwrap_err(),
               KernelError::CertRootGoalMismatch);
    let DeclInput::Thm { ty, .. } = goal.decls.last_mut().unwrap() else { unreachable!() };
    let Term::App(_, rhs) = ty else { unreachable!() };
    **rhs = nat_lit(6);
    fixture("wrong_goal", &goal);

    let zero = || definition(60, "value", Term::const_simple(10), nat_lit(0));
    let mut partial = zero();
    let DeclInput::Def { totality, .. } = &mut partial else { unreachable!() };
    *totality = Totality::Partial;
    let mut marked = zero();
    let DeclInput::Def { declared_eff, .. } = &mut marked else { unreachable!() };
    *declared_eff = TaintEffect::s2([1].into());
    let dead_let = definition(61, "dead_let", Term::const_simple(10),
        Term::let_in(Term::const_simple(10), Term::const_simple(60), nat_lit(0)));
    let mut signature = Term::pi_clean(RoleSlot::Value, Term::const_simple(10), Term::const_simple(10));
    let Term::Pi { dom_eff, .. } = &mut signature else { unreachable!() };
    *dom_eff = TaintEffect::reading_u();
    let leak = definition(60, "u_in_signature", signature,
        Term::lam_clean(RoleSlot::Value, Term::const_simple(10), Term::var(0)));
    let offer = DeclInput::Offer { id: 60, name: "offer".into(), summary: "keep the future open".into(),
        has_lean_anchors: false };
    for (name, extra) in [("partial", vec![partial]), ("dead_let", vec![marked, dead_let]),
                          ("u_leak", vec![leak]), ("offer", vec![offer])] {
        let mut bundle = valid.clone();
        bundle.decls.extend(extra);
        fixture(name, &bundle);
    }
}

#[test]
fn constructor_results_are_well_sorted_and_uniform() {
    for (arg, expected) in [(Term::var(0), "E-KERNEL-UNBOUND-VAR"), (Term::type0(), "E-KERNEL-TYPE-MISMATCH")] {
        let DeclInput::Inductive(mut ind) = nat_decl() else { unreachable!() };
        ind.ty = Term::pi_clean(RoleSlot::Value, Term::prop(), Term::type0());
        ind.ctors.truncate(1);
        ind.ctors[0].ty = Term::app(Term::const_simple(ind.id), arg);
        let mut env = Env::new();
        assert_eq!(env.add_decl(DeclInput::Inductive(ind), &mut KernelBudget::default()).unwrap_err().code(), expected);
        assert!(env.is_empty());
    }
    let DeclInput::Inductive(mut ind) = nat_decl() else { unreachable!() };
    ind.eff_params = 1;
    ind.ctors.truncate(1);
    ind.ctors[0].ty = Term::const_with(ind.id, vec![], vec![TaintEffect::clean_s1()]);
    assert_eq!(Env::new().add_decl(DeclInput::Inductive(ind), &mut KernelBudget::default()),
               Err(KernelError::InvalidInductiveHead));
}

#[test]
fn constraints_and_arities_are_bounded() {
    let DeclInput::Inductive(mut many) = nat_decl() else { unreachable!() };
    many.ctors.resize(257, many.ctors[0].clone());
    assert_eq!(Env::new().add_decl(DeclInput::Inductive(many), &mut KernelBudget::default()),
               Err(KernelError::LimitMemoryBudget));
    let DeclInput::Inductive(mut full) = nat_decl() else { unreachable!() };
    full.ctors.clear();
    full.level_params = 256;
    assert_eq!(Env::new().add_decl(DeclInput::Inductive(full), &mut KernelBudget::default()),
               Err(KernelError::LimitMemoryBudget));
    for (l, e, n, constraints, err) in [
        (257,0,0,vec![],KernelError::LimitMemoryBudget),
        (0,257,0,vec![],KernelError::LimitMemoryBudget),
        (0,0,u32::MAX,vec![],KernelError::LimitMemoryBudget),
        (1,0,0,vec![(1,Level::Zero)],KernelError::LevelParamOutOfScope {param:1,scope:1}),
        (1,0,0,vec![(0,Level::Param(1))],KernelError::LevelParamOutOfScope {param:1,scope:1}),
    ] {
        let DeclInput::Inductive(mut ind) = nat_decl() else { unreachable!() };
        ind.level_params=l; ind.eff_params=e; ind.num_params=n; ind.level_constraints=constraints;
        assert_eq!(Env::new().add_decl(DeclInput::Inductive(ind), &mut KernelBudget::default()), Err(err));
    }
}

#[test]
fn eta_checks_domain_and_effects_in_both_directions() {
    use daoli_kernel::check::LocalEntry;
    let effect = TaintEffect::s2([17].into());
    let pi = Term::Pi {role:RoleSlot::Value, dom_eff:effect.clone(), latent_eff:effect.clone(),
        dom:Box::new(Term::prop()), cod:Box::new(Term::prop())};
    let mut ctx = vec![LocalEntry {ty:pi, eff:effect.clone(), val:None}];
    for (dom,de,ce,ok) in [
        (Term::prop(), effect.clone(), effect.clone(), true),
        (Term::type0(), effect.clone(), effect.clone(), false),
        (Term::prop(), TaintEffect::clean_s1(), effect.clone(), false),
        (Term::prop(), effect.clone(), TaintEffect::clean_s1(), false),
    ] {
        let eta = Term::Lam {role:RoleSlot::Value, dom_eff:de, capture_eff:ce, dom:Box::new(dom),
                             body:Box::new(Term::app(Term::var(1),Term::var(0)))};
        let f=Term::var(0);
        for (a,b) in [(&eta,&f),(&f,&eta)] {
            assert_eq!(is_def_eq_with_ctx(&Env::new(), &mut ctx, a,b,&mut KernelBudget::default()),Ok(ok));
        }
    }
}

#[test]
fn exporter_resolves_identifiers_and_qualified_roots() {
    let DeclInput::Inductive(mut ind) = nat_decl() else { unreachable!() };
    ind.ctors[0].name="甲".into(); ind.ctors[1].name="DNat.乙".into();
    let mut env=Env::new();
    env.add_decl(DeclInput::Inductive(ind), &mut KernelBudget::default()).unwrap();
    let source=export_env_to_lean4(&env,12).unwrap();
    assert!(source.contains("#print axioms DNat.d__c12"));
    assert!(export_env_to_lean4(&env,13).unwrap().contains("#print axioms DNat.rec"));
}

#[test]
fn a_caller_goal_binds_dependencies_and_requires_a_value_root() {
    let bundle = arithmetic_bundle();
    let encode = |bundle: &CertBundle| encode_dcert(bundle, &mut KernelBudget::default()).unwrap();
    let goal = encode(&bundle);
    let verify = |cert: &[u8], goal: &[u8]| verify_dcert_against_goal_bundle(cert, goal, &mut KernelBudget::default());
    for id in [10, 11, 13] {
        let mut non_value = bundle.clone();
        non_value.root_id = id;
        assert_eq!(verify(&encode(&non_value), &goal).unwrap_err(), KernelError::CertRootGoalMismatch);
        assert_eq!(verify(&goal, &encode(&non_value)).unwrap_err(), KernelError::CertRootGoalMismatch);
    }
    let mut missing = bundle.clone();
    missing.decls = vec![missing.decls.pop().unwrap()];
    assert!(verify(&goal, &encode(&missing)).is_err());
    for effect_param in [true, false] {
        let mut arity = bundle.clone();
        let DeclInput::Thm { level_params, eff_params, .. } = arity.decls.last_mut().unwrap() else { unreachable!() };
        if effect_param { *eff_params += 1; } else { *level_params += 1; }
        assert_eq!(verify(&goal, &encode(&arity)).unwrap_err(), KernelError::CertRootGoalMismatch);
    }
}

#[test]
fn goal_bundle_binds_valid_level_constraints() {
    let mut dependency = definition(1, "P", Term::type0(), Term::prop());
    let DeclInput::Def { level_params, level_constraints, .. } = &mut dependency else { unreachable!() };
    *level_params = 1;
    *level_constraints = vec![(0, Level::Zero)];
    let root = definition(2, "root", Term::type0(), Term::const_with(1, vec![Level::one()], vec![]));
    let mut bundle = CertBundle { root_id: 2, decls: vec![dependency, root] };
    let encode = |b: &CertBundle| encode_dcert(b, &mut KernelBudget::default()).unwrap();
    let cert = encode(&bundle);
    let DeclInput::Def { level_constraints, .. } = &mut bundle.decls[0] else { unreachable!() };
    *level_constraints = vec![(0, Level::one())];
    let goal = encode(&bundle);
    for bytes in [&goal, &cert] {
        verify_dcert_against_goal_bundle(bytes, bytes, &mut KernelBudget::default()).unwrap();
    }
    assert_eq!(verify_dcert_against_goal_bundle(&cert, &goal, &mut KernelBudget::default()).unwrap_err(),
               KernelError::CertRootGoalMismatch);
}

#[test]
fn unused_ill_typed_let_cannot_disappear_from_an_inductive_telescope() {
    for constructor in [true, false] {
        let DeclInput::Inductive(mut ind) = nat_decl() else { unreachable!() };
        let ty = if constructor { &mut ind.ctors[1].ty } else { &mut ind.ty };
        *ty = Term::let_in(Term::prop(), Term::type0(), ty.clone());
        let mut env = Env::new();
        assert_eq!(env.add_decl(DeclInput::Inductive(ind), &mut KernelBudget::default()),
                   Err(KernelError::TypeMismatch));
        assert!(env.is_empty());
    }
}

#[test]
fn iota_passes_a_well_typed_effectful_callback_to_the_minor() {
    use daoli_kernel::{check::LocalEntry, infer_type_with_ctx};
    let mut env = Env::new();
    let mut budget = KernelBudget::default();
    add_bool(&mut env, &mut budget);
    let e = TaintEffect::eff_var(Stratum::S1, 0);
    let s2 = TaintEffect::s2([17].into());
    let bool_ty = Term::const_simple(1);
    let pi = |dom, cod, eff: &TaintEffect| Term::Pi {
        role: RoleSlot::Value, dom_eff: eff.clone(), latent_eff: eff.clone(),
        dom: Box::new(dom), cod: Box::new(cod),
    };
    let lam = |dom, body| Term::Lam {
        role: RoleSlot::Value, dom_eff: s2.clone(), capture_eff: s2.clone(),
        dom: Box::new(dom), body: Box::new(body),
    };
    let family = Term::const_with(10, vec![], vec![e.clone()]);
    let field = pi(bool_ty.clone(), family.clone(), &e);
    env.add_decl(DeclInput::Inductive(InductiveInput {
        id: 10, name: "Tree".into(), level_params: 0, eff_params: 1, declared_eff: e.clone(),
        num_params: 0, mutual_count: 1, ty: Term::type0(), level_constraints: vec![],
        ctors: vec![CtorInput { id: 11, name: "leaf".into(), ty: family.clone() },
                    CtorInput { id: 12, name: "node".into(), ty: pi(field, family, &e) }],
        rec_id: 13, rec_name: "Tree.rec".into(),
    }), &mut budget).unwrap();
    let tree = |id| Term::const_with(id, vec![], vec![s2.clone()]);
    let rec = Term::const_with(13, vec![Level::one()], vec![s2.clone()]);
    let prefix = apps(rec, [lam(tree(10), bool_ty.clone()), Term::const_simple(2)]);
    let major = Term::app(tree(12), lam(bool_ty.clone(), tree(11)));

    // First evaluate a closed minor that calls its IH all the way to the leaf.
    let callback_ty = pi(bool_ty.clone(), bool_ty.clone(), &s2);
    let minor = lam(pi(bool_ty.clone(), tree(10), &s2),
                    lam(callback_ty, Term::app(Term::var(0), Term::const_simple(3))));
    let closed = apps(prefix.clone(), [minor, major.clone()]);
    let normal = whnf_with_ctx(&env, &[], &closed, &mut budget).unwrap();
    assert_eq!(normal, Term::const_simple(2));
    for term in [&closed, &normal] {
        daoli_kernel::check_closed_term(&env, term, &bool_ty, &s2, &mut budget).unwrap();
    }

    // A neutral node minor leaves its two arguments visible after iota.
    let (ty, _) = infer_type_with_ctx(&env, &mut vec![], &prefix, &mut budget).unwrap();
    let Term::Pi { dom: minor_ty, .. } = whnf_with_ctx(&env, &[], &ty, &mut budget).unwrap() else { panic!() };
    let mut ctx = vec![LocalEntry { ty: *minor_ty, eff: s2.clone(), val: None }];
    let redex = apps(prefix, [Term::var(0), major]);
    let reduced = whnf_with_ctx(&env, &ctx, &redex, &mut budget).unwrap();
    let (minor, args) = reduced.unfold_apps(&mut budget).unwrap();
    assert_eq!(minor, &Term::var(0));
    assert_eq!(args.len(), 2);
    assert!(matches!(args[1], Term::Lam { capture_eff, .. } if capture_eff == &s2));
    for term in [&redex, &reduced] {
        let (ty, effect) = infer_type_with_ctx(&env, &mut ctx, term, &mut budget).unwrap();
        assert_eq!(effect, s2);
        assert!(is_def_eq_with_ctx(&env, &mut ctx, &ty, &bool_ty, &mut budget).unwrap());
    }
}

#[test]
fn lean_replays_early_definitions_named_like_family_members() {
    use std::{io::Write, process::{Command, Stdio}};
    let mut env = Env::new();
    let mut budget = KernelBudget::default();
    let DeclInput::Inductive(mut tree) = nat_decl() else { unreachable!() };
    tree.name = "Tree".into();
    let occupied = ["casesOn", "rec", "recOn", "noConfusion", "noConfusionType", "brecOn",
                    "below", "ibelow", "binductionOn", "zero"];
    for (i, suffix) in occupied.iter().enumerate() {
        let def = definition(100 + i as u32, &format!("Tree.{suffix}"), Term::type0(), Term::prop());
        env.add_decl(def, &mut budget).unwrap();
    }
    env.add_decl(DeclInput::Inductive(tree), &mut budget).unwrap();
    let mut root_ty = Term::type0();
    let mut root_val = Term::prop();
    for dep_id in (100u32..110).chain(core::iter::once(10u32)) {
        let c = Term::const_simple(dep_id);
        root_ty = Term::pi_clean(RoleSlot::Domain, c.clone(), root_ty);
        root_val = Term::lam_clean(RoleSlot::Domain, c, root_val);
    }
    env.add_decl(definition(199, "Tree.bundle_check", root_ty, root_val), &mut budget)
        .unwrap();
    let source = export_env_to_lean4(&env, 199).unwrap();
    for (i, suffix) in occupied.iter().enumerate() {
        assert!(source.contains(&format!("def Tree.{suffix}_c{} :", 100 + i)));
    }
    let lean = match std::env::var_os("DAOLI_LEAN") {
        // An explicit path must work: a wrong one fails below.
        Some(path) => std::path::PathBuf::from(path),
        None => {
            let path = std::path::PathBuf::from(std::env::var_os("HOME").unwrap())
                .join(".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean");
            if !path.exists() {
                // Written to stderr directly, because libtest hides `eprintln!` from a passing test.
                writeln!(std::io::stderr(),
                    "SKIPPED Lean replay in lean_replays_early_definitions_named_like_family_members: \
                     no Lean at {} and DAOLI_LEAN is unset (only the export text was checked)",
                    path.display()).unwrap();
                return;
            }
            path
        }
    };
    let version = Command::new(&lean).arg("--version").output().unwrap();
    assert!(String::from_utf8_lossy(&version.stdout).starts_with("Lean (version 4.30.0-rc2,"));
    let mut child = Command::new(lean).args(["-DwarningAsError=true", "--stdin"])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(source.as_bytes()).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("'DaoliKernelExport.Tree.bundle_check' does not depend on any axioms"));
}

#[test]
fn v1_1_fw2_lean_export_rejects_s2_s3_and_eff_params() {
    let mut b = KernelBudget::default();
    // [S2] definition rejected by Lean export
    let mut env_s2 = Env::new();
    env_s2
        .add_decl(
            DeclInput::Def {
                id: 1,
                name: "s2_def".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::s2([7].into()),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::prop(),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    assert_eq!(export_env_to_lean4(&env_s2, 1), Err(KernelError::TaintDrop));

    // Clean [S1] root whose `val` references eff_params=1 clean-[S1] helper in cone is rejected (TaintDrop)
    let mut env_ep_cone = Env::new();
    env_ep_cone
        .add_decl(
            DeclInput::Def {
                id: 1,
                name: "ep_helper".into(),
                level_params: 0,
                eff_params: 1,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::prop(),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    env_ep_cone
        .add_decl(
            DeclInput::Def {
                id: 2,
                name: "clean_calls_ep".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::Const(1, Box::new([]), Box::new([TaintEffect::clean_s1()])),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    assert_eq!(export_env_to_lean4(&env_ep_cone, 2), Err(KernelError::TaintDrop));

    // Clean [S1] root whose `ty` (not `val`) references eff_params=1 helper in cone is rejected (TaintDrop)
    env_ep_cone
        .add_decl(
            DeclInput::Def {
                id: 3,
                name: "ty_pulls_ep".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: Term::pi_clean(
                    RoleSlot::Domain,
                    Term::Const(1, Box::new([]), Box::new([TaintEffect::clean_s1()])),
                    Term::type0(),
                ),
                val: Term::lam_clean(
                    RoleSlot::Domain,
                    Term::Const(1, Box::new([]), Box::new([TaintEffect::clean_s1()])),
                    Term::prop(),
                ),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    assert_eq!(export_env_to_lean4(&env_ep_cone, 3), Err(KernelError::TaintDrop));

    // Unrelated clean [S1] root in the same Env alongside unreferenced [S2]/[S3] decls exports cleanly and omits them
    let mut env_cone = Env::new();
    env_cone
        .add_decl(
            DeclInput::Def {
                id: 1,
                name: "unreferenced_s3_secret".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::s3([9].into()),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::prop(),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    env_cone
        .add_decl(
            DeclInput::Def {
                id: 2,
                name: "clean_only".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::prop(),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    let clean_lean = export_env_to_lean4(&env_cone, 2).unwrap();
    assert!(clean_lean.contains("def clean_only :"));
    assert!(!clean_lean.contains("unreferenced_s3_secret"));

    // [S3] root whose `ty` references [S3] const in cone is rejected (OfferLeanAnchor)
    env_cone
        .add_decl(
            DeclInput::Def {
                id: 3,
                name: "ty_pulls_s3".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::s3([9].into()),
                totality: Totality::Total,
                ty: Term::Pi {
                    role: RoleSlot::Domain,
                    dom_eff: TaintEffect::s3([9].into()),
                    latent_eff: TaintEffect::s3([9].into()),
                    dom: Box::new(Term::const_simple(1)),
                    cod: Box::new(Term::type0()),
                },
                val: Term::Lam {
                    role: RoleSlot::Domain,
                    dom_eff: TaintEffect::s3([9].into()),
                    capture_eff: TaintEffect::s3([9].into()),
                    dom: Box::new(Term::const_simple(1)),
                    body: Box::new(Term::prop()),
                },
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    assert_eq!(
        export_env_to_lean4(&env_cone, 3),
        Err(KernelError::OfferLeanAnchor)
    );

    // [S3] definition rejected with OfferLeanAnchor
    let mut env_s3 = Env::new();
    env_s3
        .add_decl(
            DeclInput::Def {
                id: 1,
                name: "s3_def".into(),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::s3([9].into()),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::prop(),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    assert_eq!(
        export_env_to_lean4(&env_s3, 1),
        Err(KernelError::OfferLeanAnchor)
    );

    // Effect-polymorphic clean-S1 declaration (eff_params > 0) rejected
    let mut env_ep = Env::new();
    env_ep
        .add_decl(
            DeclInput::Def {
                id: 1,
                name: "ep_def".into(),
                level_params: 0,
                eff_params: 1,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: Term::type0(),
                val: Term::prop(),
                transparent: false,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    assert_eq!(export_env_to_lean4(&env_ep, 1), Err(KernelError::TaintDrop));
}

#[test]
fn v1_1_pi_before_app_or_exists_and_limit_propagation() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    add_bool(&mut env, &mut b);
    // DOr (P Q : Prop) : Prop | inl : P -> DOr P Q | inr : Q -> DOr P Q
    let dor_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop()),
    );
    let inl_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Proof,
                Term::var(1),
                Term::app(Term::app(Term::const_simple(30), Term::var(2)), Term::var(1)),
            ),
        ),
    );
    let inr_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Proof,
                Term::var(0),
                Term::app(Term::app(Term::const_simple(30), Term::var(2)), Term::var(1)),
            ),
        ),
    );
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 30,
            name: "DOr".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: dor_ty,
            ctors: vec![
                CtorInput { id: 31, name: "inl".into(), ty: inl_ty },
                CtorInput { id: 32, name: "inr".into(), ty: inr_ty },
            ],
            rec_id: 33,
            rec_name: "DOr.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .unwrap();

    // DTrue : Prop | intro : DTrue
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 40,
            name: "DTrue".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::prop(),
            ctors: vec![CtorInput {
                id: 41,
                name: "intro".into(),
                ty: Term::const_simple(40),
            }],
            rec_id: 42,
            rec_name: "DTrue.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .unwrap();

    // DEx (A : Type 0) (P : A -> Prop) : Prop | intro : (w : A) -> P w -> DEx A P
    let dex_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::type0(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::pi_clean(RoleSlot::Domain, Term::var(0), Term::prop()),
            Term::prop(),
        ),
    );
    let dex_intro_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::type0(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::pi_clean(RoleSlot::Domain, Term::var(0), Term::prop()),
            Term::pi_clean(
                RoleSlot::Witness,
                Term::var(1),
                Term::pi_clean(
                    RoleSlot::Proof,
                    Term::app(Term::var(1), Term::var(0)),
                    Term::app(Term::app(Term::const_simple(50), Term::var(3)), Term::var(2)),
                ),
            ),
        ),
    );
    env.add_decl(
        DeclInput::Inductive(InductiveInput {
            id: 50,
            name: "DEx".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: dex_ty,
            ctors: vec![CtorInput { id: 51, name: "intro".into(), ty: dex_intro_ty }],
            rec_id: 52,
            rec_name: "DEx.rec".into(),
            level_constraints: vec![],
        }),
        &mut b,
    )
    .unwrap();

    // 1. Or.inl vs Or.inr proofs of the same `DOr DTrue DTrue`
    let p_inl = Term::app(
        Term::app(Term::app(Term::const_simple(31), Term::const_simple(40)), Term::const_simple(40)),
        Term::const_simple(41),
    );
    let p_inr = Term::app(
        Term::app(Term::app(Term::const_simple(32), Term::const_simple(40)), Term::const_simple(40)),
        Term::const_simple(41),
    );
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &p_inl, &p_inr, &mut b).unwrap());

    // 2. Exists.intro with distinct witness args (`bfalse` vs `btrue` in `DBool : Type 0`)
    let pred = Term::lam_clean(RoleSlot::Domain, Term::const_simple(1), Term::const_simple(40));
    let ex1 = Term::app(
        Term::app(
            Term::app(Term::app(Term::const_simple(51), Term::const_simple(1)), pred.clone()),
            Term::const_simple(2), // bfalse
        ),
        Term::const_simple(41),
    );
    let ex2 = Term::app(
        Term::app(
            Term::app(Term::app(Term::const_simple(51), Term::const_simple(1)), pred),
            Term::const_simple(3), // btrue
        ),
        Term::const_simple(41),
    );
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &ex1, &ex2, &mut b).unwrap());

    // 3. Budget exhaustion inside PI probe MUST propagate `E-LIMIT`, never turn into `Ok(false)`!
    let mut tiny_steps = KernelBudget::tight(3, 64, 10_000, 512);
    let err = is_def_eq_with_ctx(&env, &mut vec![], &p_inl, &p_inr, &mut tiny_steps).unwrap_err();
    assert_eq!(err, KernelError::LimitSteps);
}

#[test]
fn v1_1_lazy_same_head_delta_tower_and_role_erasure() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    env.add_decl(nat_decl(), &mut b).unwrap();

    // Base `d0 (x : DNat) : DNat := x` (id = 100)
    // Tower `d_k (x : DNat) : DNat := d_{k-1} (d_{k-1} x)`? Actually `d_k (x : DNat) : DNat := let _ := d_{k-1} x; d_{k-1} x`
    // or binary `d_k (x y : DNat) : DNat := d_{k-1} (d_{k-1} x x) (d_{k-1} y y)` -> wait: `d_k x := pair/add(d_{k-1} x, d_{k-1} x)`!
    // Build `comb : DNat -> DNat -> DNat := fun a b => a` (id = 99), and
    // `d_0 x := x` (100), `d_n x := comb (d_{n-1} x) (d_{n-1} x)` (101..120)!
    let nat_ty = Term::const_simple(10);
    let nat_to_nat = Term::pi_clean(RoleSlot::Domain, nat_ty.clone(), nat_ty.clone());
    let nat2_to_nat = Term::pi_clean(RoleSlot::Domain, nat_ty.clone(), nat_to_nat.clone());
    env.add_decl(
        DeclInput::Def {
            id: 99,
            name: "comb".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: nat2_to_nat,
            val: Term::lam_clean(
                RoleSlot::Domain,
                nat_ty.clone(),
                Term::lam_clean(RoleSlot::Domain, nat_ty.clone(), Term::var(1)),
            ),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    env.add_decl(
        DeclInput::Def {
            id: 100,
            name: "d0".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: nat_to_nat.clone(),
            val: Term::lam_clean(RoleSlot::Domain, nat_ty.clone(), Term::var(0)),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    for k in 1..=20u32 {
        let prev = Term::const_simple(100 + k - 1);
        let call_prev = Term::app(prev, Term::var(0));
        let body = Term::app(Term::app(Term::const_simple(99), call_prev.clone()), call_prev);
        env.add_decl(
            DeclInput::Def {
                id: 100 + k,
                name: format!("d{k}"),
                level_params: 0,
                eff_params: 0,
                declared_eff: TaintEffect::clean_s1(),
                totality: Totality::Total,
                ty: nat_to_nat.clone(),
                val: Term::lam_clean(RoleSlot::Domain, nat_ty.clone(), body),
                transparent: true,
                level_constraints: vec![],
            },
            &mut b,
        )
        .unwrap();
    }

    // Equal leaves modulo beta: `(fun z => z) zero` vs `zero` under `d20` succeeds in O(1) steps!
    let beta_zero = Term::app(
        Term::lam_clean(RoleSlot::Domain, nat_ty.clone(), Term::var(0)),
        nat_lit(0),
    );
    let d20_lhs = Term::app(Term::const_simple(120), beta_zero);
    let d20_rhs = Term::app(Term::const_simple(120), nat_lit(0));
    let mut b_eq = KernelBudget::tight(50, 64, 5_000, 512);
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &d20_lhs, &d20_rhs, &mut b_eq).unwrap());

    // Unequal leaves `d20 0` vs `d20 1` returns `false` cleanly without 2^20 blowup!
    let d20_one = Term::app(Term::const_simple(120), nat_lit(1));
    let mut b_neq = KernelBudget::tight(2_000, 64, 50_000, 512);
    assert!(!is_def_eq_with_ctx(&env, &mut vec![], &d20_rhs, &d20_one, &mut b_neq).unwrap());

    // Constant function backtracking: `const_fn zero === const_fn one` (`OrElseDelta` fallback!)
    env.add_decl(
        DeclInput::Def {
            id: 130,
            name: "const_fn".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: nat_to_nat,
            val: Term::lam_clean(RoleSlot::Domain, nat_ty, nat_lit(0)),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    let c0 = Term::app(Term::const_simple(130), nat_lit(0));
    let c1 = Term::app(Term::const_simple(130), nat_lit(1));
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &c0, &c1, &mut b).unwrap());

    // RoleSlot erasure: `若 P 则 Q` (Premise) ≡ `P -> Q` (Domain/Value)
    let p_premise = Term::pi_clean(RoleSlot::Premise, Term::prop(), Term::prop());
    let p_domain = Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop());
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &p_premise, &p_domain, &mut b).unwrap());

    // Different-but-equal Levels
    let u = Level::param(0);
    let v = Level::param(1);
    assert!(level_eq(
        &Level::max(u.clone(), v.clone()),
        &Level::max(v, u),
        &mut b
    )
    .unwrap());
}

#[test]
fn v1_1_alloc_probe_rejects_headroom_exhaustion_before_work_cap() {
    fn tiny_probe() -> u64 {
        16
    }
    let mut b = KernelBudget::default().with_alloc_probe(tiny_probe);
    assert_eq!(b.max_alloc_bytes, 16 * 1024 * 1024);
    assert_eq!(b.charge_alloc(32), Err(KernelError::LimitMemoryBudget));
    assert_eq!(b.alloc_bytes, 0);
}

#[test]
fn v1_1_lean_export_charges_writer_growth_against_alloc_probe() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    let long_name: String = core::iter::repeat('a').take(4_096).collect();
    env.add_decl(
        DeclInput::Def {
            id: 1,
            name: long_name,
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::pi_clean(RoleSlot::Domain, Term::type0(), Term::type0()),
            val: Term::lam_clean(RoleSlot::Domain, Term::type0(), Term::var(0)),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    let mut app_tree = Term::app(Term::const_simple(1), Term::prop());
    for _ in 0..8 {
        app_tree = Term::app(Term::lam_clean(RoleSlot::Domain, Term::type0(), app_tree.clone()), Term::prop());
    }
    env.add_decl(
        DeclInput::Def {
            id: 2,
            name: "long_root".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::type0(),
            val: app_tree,
            transparent: false,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();

    fn small_export_probe() -> u64 {
        6_000
    }
    let mut tight = KernelBudget::default().with_alloc_probe(small_export_probe);
    assert_eq!(
        daoli_kernel::lean_export::export_env_to_lean4_with_budget(&env, 2, &mut tight),
        Err(KernelError::LimitMemoryBudget)
    );
}

#[test]
fn v1_1_failure_cache_lookup_meters_traversals() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    // Build `id_wrap : Type -> Type := fun x => x` and `const_prop : Type -> Type := fun _ => Prop`
    env.add_decl(
        DeclInput::Def {
            id: 10,
            name: "id_wrap".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::pi_clean(RoleSlot::Domain, Term::type0(), Term::type0()),
            val: Term::lam_clean(RoleSlot::Domain, Term::type0(), Term::var(0)),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    env.add_decl(
        DeclInput::Def {
            id: 11,
            name: "const_prop".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::pi_clean(RoleSlot::Domain, Term::type0(), Term::type0()),
            val: Term::lam_clean(RoleSlot::Domain, Term::type0(), Term::prop()),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    env.add_decl(
        DeclInput::Def {
            id: 12,
            name: "pair_type".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::pi_clean(
                RoleSlot::Domain,
                Term::type0(),
                Term::pi_clean(RoleSlot::Domain, Term::type0(), Term::type0()),
            ),
            val: Term::lam_clean(
                RoleSlot::Domain,
                Term::type0(),
                Term::lam_clean(RoleSlot::Domain, Term::type0(), Term::prop()),
            ),
            transparent: true,
            level_constraints: vec![],
        },
        &mut b,
    )
    .unwrap();
    // Deep Type term (~100 nodes) differing only at leaf
    let mut deep_a = Term::prop();
    let mut deep_b = Term::app(
        Term::lam_clean(RoleSlot::Domain, Term::type0(), Term::var(0)),
        Term::prop(),
    );
    for _ in 0..48 {
        deep_a = Term::app(Term::const_simple(11), deep_a);
        deep_b = Term::app(Term::const_simple(11), deep_b);
    }
    // Comparing `id_wrap deep_a` vs `id_wrap deep_b` (different leaf -> fails under `const_prop`, populates failed_cache),
    // then `pair_type (id_wrap deep_a) ...` hits failed_cache and meters traversals
    let w_a = Term::app(Term::const_simple(10), deep_a);
    let w_b = Term::app(Term::const_simple(10), deep_b);
    let mut probe_expr_l = Term::app(Term::const_simple(12), w_a.clone());
    let mut probe_expr_r = Term::app(Term::const_simple(12), w_b.clone());
    for _ in 0..8 {
        probe_expr_l = Term::app(probe_expr_l, Term::app(Term::const_simple(11), w_a.clone()));
        probe_expr_r = Term::app(probe_expr_r, Term::app(Term::const_simple(11), w_b.clone()));
        probe_expr_l = Term::app(Term::const_simple(12), probe_expr_l);
        probe_expr_r = Term::app(Term::const_simple(12), probe_expr_r);
    }
    let mut b_cnt = KernelBudget::tight(50_000, 64, 500_000, 512);
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &probe_expr_l, &probe_expr_r, &mut b_cnt).unwrap());
    // Must cleanly bound traversal work if tightly capped
    let mut b_tight = KernelBudget::tight(50_000, 64, 150, 512);
    assert_eq!(
        is_def_eq_with_ctx(&env, &mut vec![], &probe_expr_l, &probe_expr_r, &mut b_tight),
        Err(KernelError::LimitTraversal)
    );
}
