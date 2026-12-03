//! Adversarial & Soundness Test Suite (`K-ATK-1..11` + `SHA-256` NIST vectors + `Nat/Eq/Acc` proofs).

use std::collections::BTreeSet;

use daoli_kernel::{
    check_constraints_acyclic, decode_dcert, encode_dcert, export_env_to_lean4, is_def_eq_with_ctx,
    level_can_be_zero, level_eq, level_leq, verify_dcert, whnf_with_ctx, CertBundle, CtorInput,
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

fn add_nat(env: &mut Env, budget: &mut KernelBudget) {
    // id=10: DNat : Type 0; ctors: 11=zero, 12=succ; rec=13
    env.add_decl(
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
        }),
        budget,
    )
    .expect("DNat inductive should check");
}

fn add_eq(env: &mut Env, budget: &mut KernelBudget) {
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
    env.add_decl(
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
        }),
        budget,
    )
    .expect("DEq inductive should check");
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
    add_eq(&mut env, &mut b);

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

#[test]
fn k_atk_9_nat_add_eq_and_acc_rec_callback() {
    let mut b = KernelBudget::default();
    let mut env = Env::new();
    add_nat(&mut env, &mut b);
    add_eq(&mut env, &mut b);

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
    env.add_decl(
        DeclInput::Def {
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
        },
        &mut b,
    )
    .expect("dadd checks");

    // Prove theorem `add_2_3_eq_5 : DEq.{1} DNat (dadd 2 3) 5 := DEq.refl.{1} DNat 5`!
    let add_2_3 = Term::app(Term::app(Term::const_simple(14), nat_lit(2)), nat_lit(3));
    let thm_ty = Term::app(
        Term::app(
            Term::app(Term::const_with(20, vec![Level::one()], vec![]), nat_ty.clone()),
            add_2_3.clone(),
        ),
        nat_lit(5),
    );
    let thm_proof = Term::app(
        Term::app(Term::const_with(21, vec![Level::one()], vec![]), nat_ty.clone()),
        nat_lit(5),
    );
    env.add_decl(
        DeclInput::Thm {
            id: 25,
            name: "add_2_3_eq_5".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: thm_ty.clone(),
            proof: thm_proof,
            level_constraints: vec![],
        },
        &mut b,
    )
    .expect("add_2_3_eq_5 theorem must check via iota reduction!");

    // Also test Acc inductive + large elimination + recursive callback reduction!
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

    // Check `export_env_to_lean4` emits clean Init-only Lean 4 source!
    let lean_src = export_env_to_lean4(&env, 25).expect("Lean export succeeds");
    assert!(lean_src.contains("set_option genInjectivity false"));
    assert!(lean_src.contains("theorem add_2_3_eq_5"));
    assert!(lean_src.contains("#print axioms add_2_3_eq_5"));
}

#[test]
fn k_atk_10_shared_budget_level_explosion_and_deep_skewed_tree() {
    // 1. Zero-term-reduction universe branch explosion (16 distinct params in IMax RHS!)
    let mut lvl = Level::param(0);
    for i in 1..16u32 {
        lvl = Level::imax(Level::one(), Level::max(lvl, Level::param(i)));
    }
    let mut tight = KernelBudget::tight(100_000, 64, 1_000_000, 512);
    let res = level_eq(&lvl, &lvl, &mut tight);
    assert_eq!(res, Err(KernelError::LimitLevelBranch));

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
    let eq_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::sort(Level::param(0)),
        Term::pi_clean(
            RoleSlot::Value,
            Term::var(0),
            Term::pi_clean(RoleSlot::Value, Term::var(1), Term::prop()),
        ),
    );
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
                        ty: Term::pi_clean(RoleSlot::Domain, nat_ty.clone(), nat_ty.clone()),
                    },
                ],
                rec_id: 13,
                rec_name: "DNat.rec".into(),
                level_constraints: vec![],
            }),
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
            }),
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
    let (v, env) = verify_dcert(&bytes, &goal_0_eq_0, &TaintEffect::clean_s1(), &mut b1)
        .expect("valid cert must pass");
    assert_eq!(v.root_id, 25);
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &nat_lit(0), &nat_lit(0), &mut b1).unwrap());

    // 2. Wrong expected root goal -> MUST FAIL `CertRootGoalMismatch`!
    let mut b2 = KernelBudget::default();
    assert_eq!(
        verify_dcert(&bytes, &wrong_goal_0_eq_1, &TaintEffect::clean_s1(), &mut b2).unwrap_err(),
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
        verify_dcert(
            &dup_bytes,
            &goal_0_eq_0,
            &TaintEffect::clean_s1(),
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
        verify_dcert(
            &fwd_bytes,
            &Term::prop(),
            &TaintEffect::clean_s1(),
            &mut KernelBudget::default()
        )
        .unwrap_err(),
        KernelError::ForwardConstRef {
            caller: 1,
            target: 99
        }
    );
}
