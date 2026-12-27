//! `daoli-kernel-v2`: Independent, zero-dependency, `#![no_std]` + `alloc`,
//! `#![forbid(unsafe_code)]`, zero-float μCIC v2 micro-kernel natively supporting
//! Wen 4.0 (`05-wen4-first-principles`):
//!
//! - Native 4-dimensional orthogonal wall guard `WallTaint` (`has_s2 / has_s3 / has_u / has_eff`)
//! - Native multi-track declarations (`Def`, `Theorem`, `Inductive` incl. coproduct `Sum`,
//!   `ExecDecl` (`立运曰`), `ChronicleNotice` (`闻[U]`), `StanceDecl` (`愿[S3]`))
//! - Lawful kernel-checked `RankProof` promotion (`运` -> `用`)
//! - Native unbounded open precondition fiber headers (`PrecondExpr` / `PrecondHeader`)
//!   with antitone refinement verification and `G-ATK` root-goal binding
//! - Wall-4 strict stratification (`target_stratum < meta_stratum`, `E-WALL4-STRATA`)
//! - Lossless `"DCERT\x02"` / `"DGOAL\x02"` binary codec with SHA-256 integrity
//! - Pure `理 [S1]` `import Init` zero-axiom Lean 4 exporter (`export_v2_to_lean4`)

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod budget;
pub mod check;
pub mod dcert;
pub mod env;
pub mod error;
pub mod inhabit;
pub mod lean_export;
pub mod level;
pub mod precond;
pub mod sha256;
pub mod taint;
pub mod term;

pub use budget::KernelBudget;
pub use check::{
    check_closed_term, check_term_is_sort, infer_type_with_ctx, is_def_eq_with_ctx, whnf_with_ctx,
    LocalEntry,
};
pub use dcert::{
    decode_dcert_v2, decode_goal_v2, encode_dcert_v2, encode_goal_v2, env_root_pure_badge,
    verify_dcert_v2, verify_dcert_v2_against_goal, CertBundleV2, GoalFrameV2, VerifiedCertV2,
    DCERT_V2_MAGIC, DCERT_V2_VERSION, DGOAL_V2_MAGIC,
};
pub use env::{
    CtorInfo, CtorInputV2, DeclInputV2, DeclKindV2, DeclV2, Env, InductiveInfo, InductiveInputV2,
    RankProof, RecFieldInfo, RecInfo, StageOpenCert,
};
pub use error::KernelErrorV2;
pub use inhabit::{construct_posit_inhabitant, PositInhabitant};
pub use lean_export::{export_v2_to_lean4, export_v2_with_analysis_imports};
pub use level::{
    check_constraints_acyclic, level_can_be_zero, level_eq, level_is_always_zero, level_leq, Level,
};
pub use precond::{PrecondExpr, PrecondHeader};
pub use sha256::Sha256;
pub use taint::{Totality, WallTaint};
pub use term::{ConstId, RoleSlot, Term};

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;
    use alloc::vec;

    /// Helper: build a polymorphic coproduct `Sum.{u, v} (A : Type u) (B : Type v) : Type (max u v)`
    /// (`分` in `05-wen4-first-principles`) with `Sum.inl`, `Sum.inr`, and synthesized `Sum.rec`.
    fn sum_inductive_decl(ind_id: ConstId, inl_id: ConstId, inr_id: ConstId, rec_id: ConstId) -> DeclInputV2 {
        let u = Level::Param(0);
        let v = Level::Param(1);
        let type_u = Term::Sort(Level::succ(u.clone()));
        let type_v = Term::Sort(Level::succ(v.clone()));
        let type_max = Term::Sort(Level::succ(Level::max(u.clone(), v.clone())));

        // Sum : (A : Type u) -> (B : Type v) -> Type (max u v)
        let ind_ty = Term::pi(
            RoleSlot::Domain,
            type_u.clone(),
            Term::pi(RoleSlot::Domain, type_v.clone(), type_max),
        );

        // Sum.inl : (A : Type u) -> (B : Type v) -> A -> Sum.{u,v} A B
        // In context `[A(2), B(1), a(0)]`: Sum A B = App(App(Const(ind_id, [u,v]), Var(2)), Var(1))
        let sum_ab_3 = Term::app(
            Term::app(Term::const_with(ind_id, vec![u.clone(), v.clone()]), Term::Var(2)),
            Term::Var(1),
        );
        let inl_ty = Term::pi(
            RoleSlot::Domain,
            type_u.clone(),
            Term::pi(
                RoleSlot::Domain,
                type_v.clone(),
                Term::pi(RoleSlot::Value, Term::Var(1), sum_ab_3.clone()),
            ),
        );
        // Sum.inr : (A : Type u) -> (B : Type v) -> B -> Sum.{u,v} A B
        let inr_ty = Term::pi(
            RoleSlot::Domain,
            type_u,
            Term::pi(
                RoleSlot::Domain,
                type_v,
                Term::pi(RoleSlot::Value, Term::Var(0), sum_ab_3),
            ),
        );

        DeclInputV2::Inductive(InductiveInputV2 {
            id: ind_id,
            name: String::from("Sum"),
            level_params: 2,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: ind_ty,
            ctors: vec![
                CtorInputV2 {
                    id: inl_id,
                    name: String::from("Sum.inl"),
                    ty: inl_ty,
                },
                CtorInputV2 {
                    id: inr_id,
                    name: String::from("Sum.inr"),
                    ty: inr_ty,
                },
            ],
            rec_id,
            rec_name: String::from("Sum.rec"),
        })
    }

    /// Helper: build `Nat : Type 0` (`zero`, `succ`, `Nat.rec`).
    fn nat_inductive_decl(ind_id: ConstId, zero_id: ConstId, succ_id: ConstId, rec_id: ConstId) -> DeclInputV2 {
        let nat = Term::const_simple(ind_id);
        DeclInputV2::Inductive(InductiveInputV2 {
            id: ind_id,
            name: String::from("Nat"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: Term::type0(),
            ctors: vec![
                CtorInputV2 {
                    id: zero_id,
                    name: String::from("Nat.zero"),
                    ty: nat.clone(),
                },
                CtorInputV2 {
                    id: succ_id,
                    name: String::from("Nat.succ"),
                    ty: Term::arrow(nat.clone(), nat),
                },
            ],
            rec_id,
            rec_name: String::from("Nat.rec"),
        })
    }

    /// Helper: build `True : Prop` (`True.intro`, `True.rec`).
    fn true_inductive_decl(ind_id: ConstId, intro_id: ConstId, rec_id: ConstId) -> DeclInputV2 {
        DeclInputV2::Inductive(InductiveInputV2 {
            id: ind_id,
            name: String::from("True"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: Term::prop(),
            ctors: vec![CtorInputV2 {
                id: intro_id,
                name: String::from("True.intro"),
                ty: Term::const_simple(ind_id),
            }],
            rec_id,
            rec_name: String::from("True.rec"),
        })
    }

    /// Helper: build `Eq.{u} {A : Sort u} (a : A) : A -> Prop` (`Eq.refl`, `Eq.rec`).
    fn eq_inductive_decl(ind_id: ConstId, refl_id: ConstId, rec_id: ConstId) -> DeclInputV2 {
        let u = Level::Param(0);
        // Eq : (A : Sort u) -> (a : A) -> A -> Prop
        let ind_ty = Term::pi(
            RoleSlot::Domain,
            Term::Sort(u.clone()),
            Term::pi(
                RoleSlot::Value,
                Term::Var(0),
                Term::pi(RoleSlot::Value, Term::Var(1), Term::prop()),
            ),
        );
        // Eq.refl : (A : Sort u) -> (a : A) -> Eq.{u} A a a
        let refl_ret = Term::app(
            Term::app(
                Term::app(Term::const_with(ind_id, vec![u.clone()]), Term::Var(1)),
                Term::Var(0),
            ),
            Term::Var(0),
        );
        let refl_ty = Term::pi(
            RoleSlot::Domain,
            Term::Sort(u),
            Term::pi(RoleSlot::Value, Term::Var(0), refl_ret),
        );
        DeclInputV2::Inductive(InductiveInputV2 {
            id: ind_id,
            name: String::from("Eq"),
            level_params: 1,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 2,
            ty: ind_ty,
            ctors: vec![CtorInputV2 {
                id: refl_id,
                name: String::from("Eq.refl"),
                ty: refl_ty,
            }],
            rec_id,
            rec_name: String::from("Eq.rec"),
        })
    }

    #[test]
    fn test_wall_taint_lattice_laws() {
        let s1 = WallTaint::pure_s1();
        let s2 = WallTaint::s2();
        let s3 = WallTaint::s3();
        let u = WallTaint::u();
        let eff = WallTaint::eff();

        assert!(s1.is_pure_s1());
        assert!(!s2.is_pure_s1());
        assert!(!s3.is_pure_s1());
        assert!(!u.is_pure_s1());
        assert!(!eff.is_pure_s1());

        assert!(s1.le(s2));
        assert!(s1.le(eff));
        assert!(!s2.le(s3));
        assert!(!s3.le(s2));
        assert!(!eff.le(s1));

        let joined = s2.join(eff);
        assert!(s2.le(joined));
        assert!(eff.le(joined));
        assert_eq!(joined.discharge_eff(), s2);
        assert_eq!(eff.discharge_eff(), s1);
    }

    #[test]
    fn test_dcert_v2_roundtrip_and_tamper_rejection() {
        let mut budget = KernelBudget::default();
        // Theorem id_prop : ∀ (P : Prop), P -> P := fun P h => h
        let id_ty = Term::pi(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi(RoleSlot::Premise, Term::Var(0), Term::Var(1)),
        );
        let id_proof = Term::lam(
            RoleSlot::Domain,
            Term::prop(),
            Term::lam(RoleSlot::Premise, Term::Var(0), Term::Var(0)),
        );
        let bundle = CertBundleV2 {
            root_id: 1,
            decls: vec![DeclInputV2::Theorem {
                id: 1,
                name: String::from("idProp"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: id_ty.clone(),
                proof: id_proof,
            }],
        };
        let goal = GoalFrameV2 {
            root_id: 1,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::top(),
            expected_ty: id_ty,
        };

        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).expect("encode cert");
        let goal_bytes = encode_goal_v2(&goal, &mut budget).expect("encode goal");
        assert_eq!(&cert_bytes[..6], DCERT_V2_MAGIC);
        assert_eq!(&goal_bytes[..6], DGOAL_V2_MAGIC);

        let (decoded, _) = decode_dcert_v2(&cert_bytes, &mut budget).expect("decode cert");
        assert_eq!(decoded, bundle);

        let verified = verify_dcert_v2(&cert_bytes, &goal_bytes, &mut budget).expect("verify ok");
        assert_eq!(verified.root_id, 1);
        assert!(verified.root_taint.is_pure_s1());

        // Export pure S1 to Lean 4
        let lean_src = export_v2_to_lean4(&verified.env, 1, &mut budget).expect("export lean");
        assert!(lean_src.contains("import Init"));
        assert!(lean_src.contains("theorem idProp"));
        assert!(!lean_src.contains("\naxiom "));
        assert!(!lean_src.contains("sorry"));

        // 1-bit tamper -> E-CERT-BAD-CHECKSUM
        let mut tampered = cert_bytes.clone();
        tampered[12] ^= 0x01;
        let err = verify_dcert_v2(&tampered, &goal_bytes, &mut budget).unwrap_err();
        assert_eq!(err.code(), "E-CERT-BAD-CHECKSUM");

        // Trailing byte -> E-CERT-BAD-CHECKSUM (since trailer shifts) or trailing bytes on forged payload
        let mut with_extra_payload = cert_bytes[..cert_bytes.len() - 32].to_vec();
        with_extra_payload.push(0x99);
        let new_digest = Sha256::digest(&with_extra_payload);
        with_extra_payload.extend_from_slice(&new_digest);
        let err = decode_dcert_v2(&with_extra_payload, &mut budget).unwrap_err();
        assert_eq!(err.code(), "E-CERT-TRAILING-BYTES");
    }

    #[test]
    fn test_totality_leak_blocked_and_rank_proof_promotion_succeeds() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(nat_inductive_decl(1, 2, 3, 4), &mut budget).unwrap();
        env.add_decl(true_inductive_decl(5, 6, 7), &mut budget).unwrap();

        let nat = Term::const_simple(1);
        let nat_to_nat = Term::arrow(nat.clone(), nat.clone());

        // Register unpromoted Turing ExecDecl (`立运曰`, id=10): self-recursive loop.
        env.add_decl(
            DeclInputV2::ExecDecl {
                id: 10,
                name: String::from("unprovedLoop"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::eff(),
                precond: PrecondHeader::top(),
                ty: nat_to_nat.clone(),
                exec_body: Term::lam(
                    RoleSlot::Value,
                    nat.clone(),
                    Term::app(Term::const_simple(10), Term::Var(0)),
                ),
                rank_proof: None,
            },
            &mut budget,
        )
        .expect("unpromoted ExecDecl natively registers in Env with has_eff=true");

        let exec_decl = env.get(10).unwrap();
        assert_eq!(exec_decl.totality, Totality::PartialExec);
        assert!(exec_decl.taint.has_eff);

        // Attempting to export unpromoted ExecDecl to Lean 4 MUST be rejected.
        let exp_err = export_v2_to_lean4(&env, 10, &mut budget).unwrap_err();
        assert_eq!(exp_err.code(), "E-EXPORT-TAINTED");

        // Pure S1 theorem referencing unpromoted ExecDecl(10) MUST trigger E-TOTALITY-LEAK!
        let bad_thm = DeclInputV2::Theorem {
            id: 11,
            name: String::from("smuggleExec"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: nat.clone(),
            proof: Term::app(Term::const_simple(10), Term::const_simple(2)),
        };
        let leak_err = env.add_decl(bad_thm, &mut budget).unwrap_err();
        assert_eq!(leak_err.code(), "E-TOTALITY-LEAK");

        // Invalid RankProof (descent_proof has wrong type: Nat instead of True) MUST fail!
        let bad_rank_exec = DeclInputV2::ExecDecl {
            id: 12,
            name: String::from("badRankExec"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat.clone(),
            exec_body: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                descent_prop: Term::const_simple(5), // True : Prop
                descent_proof: Term::const_simple(2), // Nat.zero (WRONG!)
            }),
        };
        let rank_err = env.add_decl(bad_rank_exec, &mut budget).unwrap_err();
        assert_eq!(rank_err.code(), "E-RANK-PROOF-INVALID");

        // Valid RankProof promotes ExecDecl (`运` -> `用`, id=13) into pure `理 [S1]`!
        // Uses a quantified descent relation (`∀ n : Nat, True`) — bare `True` is rejected below.
        let valid_descent_prop = Term::pi(RoleSlot::Value, nat.clone(), Term::const_simple(5));
        let valid_descent_proof = Term::lam(RoleSlot::Value, nat.clone(), Term::const_simple(6));

        // 1. Vacuous bare `True` descent_prop MUST be rejected (E-RANK-PROOF-INVALID)!
        let vacuous_rank_exec = DeclInputV2::ExecDecl {
            id: 130,
            name: String::from("vacuousDescentExec"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat.clone(),
            exec_body: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                descent_prop: Term::const_simple(5),
                descent_proof: Term::const_simple(6),
            }),
        };
        assert_eq!(env.add_decl(vacuous_rank_exec, &mut budget).unwrap_err().code(), "E-RANK-PROOF-INVALID");

        // 2. Non-function `rank_fn` (Nat.zero) MUST be rejected (E-RANK-PROOF-INVALID)!
        let non_fn_rank_exec = DeclInputV2::ExecDecl {
            id: 131,
            name: String::from("nonFnRankExec"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat.clone(),
            exec_body: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::const_simple(2),
                descent_prop: valid_descent_prop.clone(),
                descent_proof: valid_descent_proof.clone(),
            }),
        };
        assert_eq!(env.add_decl(non_fn_rank_exec, &mut budget).unwrap_err().code(), "E-RANK-PROOF-INVALID");

        // 3. `exec_body` hiding out-of-scope Level::Param(999) MUST be rejected (E-LEVEL-PARAM-OUT-OF-SCOPE)!
        let bad_lvl_exec = DeclInputV2::ExecDecl {
            id: 132,
            name: String::from("badLvlExecBody"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat.clone(),
            exec_body: Term::lam(RoleSlot::Value, Term::Sort(Level::Param(999)), Term::Var(0)),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                descent_prop: valid_descent_prop.clone(),
                descent_proof: valid_descent_proof.clone(),
            }),
        };
        assert_eq!(env.add_decl(bad_lvl_exec, &mut budget).unwrap_err().code(), "E-LEVEL-PARAM-OUT-OF-SCOPE");

        // 4. `exec_body` hiding Wall-4 same-stratum Quote(2, 2, ...) MUST be rejected (E-WALL4-STRATA)!
        let bad_quote_exec = DeclInputV2::ExecDecl {
            id: 133,
            name: String::from("badQuoteExecBody"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat.clone(),
            exec_body: Term::quote(2, 2, Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0))),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                descent_prop: valid_descent_prop.clone(),
                descent_proof: valid_descent_proof.clone(),
            }),
        };
        assert_eq!(env.add_decl(bad_quote_exec, &mut budget).unwrap_err().code(), "E-WALL4-STRATA");

        // 5. `exec_body` hiding `闻[U]` ChronicleNotice MUST be rejected (E-READ-IMPORT)!
        env.add_decl(
            DeclInputV2::ChronicleNotice {
                id: 134,
                name: String::from("rumorForExecTest"),
                precond: PrecondHeader::top(),
                summary: String::from("hearsay"),
                source_tag: String::from("u"),
            },
            &mut budget,
        )
        .unwrap();
        let bad_u_exec = DeclInputV2::ExecDecl {
            id: 135,
            name: String::from("badHearsayExecBody"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat.clone(),
            exec_body: Term::lam(RoleSlot::Value, nat.clone(), Term::const_simple(134)),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                descent_prop: valid_descent_prop.clone(),
                descent_proof: valid_descent_proof.clone(),
            }),
        };
        assert_eq!(env.add_decl(bad_u_exec, &mut budget).unwrap_err().code(), "E-READ-IMPORT");

        let good_rank_exec = DeclInputV2::ExecDecl {
            id: 13,
            name: String::from("promotedCountdown"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::eff(),
            precond: PrecondHeader::top(),
            ty: nat_to_nat,
            exec_body: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
            rank_proof: Some(RankProof {
                total_val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                rank_fn: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                descent_prop: valid_descent_prop,
                descent_proof: valid_descent_proof,
            }),
        };
        env.add_decl(good_rank_exec, &mut budget)
            .expect("valid RankProof promotes ExecDecl to Total S1");

        let promoted = env.get(13).unwrap();
        assert_eq!(promoted.totality, Totality::Total);
        assert!(promoted.taint.is_pure_s1());

        // Pure S1 theorem referencing promoted `用` (13) succeeds AND exports to 0-ax Lean 4!
        env.add_decl(
            DeclInputV2::Theorem {
                id: 14,
                name: String::from("usePromoted"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: nat,
                proof: Term::app(Term::const_simple(13), Term::const_simple(2)),
            },
            &mut budget,
        )
        .expect("S1 theorem may reference promoted Total exec");

        let lean_src = export_v2_to_lean4(&env, 14, &mut budget).expect("export promoted cone");
        assert!(lean_src.contains("def promotedCountdown"));
        assert!(lean_src.contains("theorem usePromoted"));
    }

    #[test]
    fn test_four_walls_read_import_smuggle_and_taint_drop() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(true_inductive_decl(1, 2, 3), &mut budget).unwrap();

        // Native ChronicleNotice (`闻[U]`, id=10)
        env.add_decl(
            DeclInputV2::ChronicleNotice {
                id: 10,
                name: String::from("rumorRecord"),
                precond: PrecondHeader::top(),
                summary: String::from("unverified chronicle source"),
                source_tag: String::from("chronicle-u"),
            },
            &mut budget,
        )
        .unwrap();
        assert!(env.get(10).unwrap().taint.has_u);

        // Native StanceDecl (`愿[S3]`, id=11)
        env.add_decl(
            DeclInputV2::StanceDecl {
                id: 11,
                name: String::from("normativeStance"),
                precond: PrecondHeader::top(),
                summary: String::from("explicit normative stance"),
            },
            &mut budget,
        )
        .unwrap();
        assert!(env.get(11).unwrap().taint.has_s3);

        // Empirical S2 law (id=12)
        env.add_decl(
            DeclInputV2::Theorem {
                id: 12,
                name: String::from("empiricalObs"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::s2(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::const_simple(1),
                proof: Term::const_simple(2),
            },
            &mut budget,
        )
        .unwrap();

        // 1. S1 theorem referencing ChronicleNotice(10) -> E-READ-IMPORT
        let err_u = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 20,
                    name: String::from("badReadU"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::prop(),
                    proof: Term::const_simple(10),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_u.code(), "E-READ-IMPORT");

        // 2. S1 theorem referencing StanceDecl(11) -> E-FW2-SMUGGLE
        let err_s3 = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 21,
                    name: String::from("badSmuggleS3"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::prop(),
                    proof: Term::const_simple(11),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_s3.code(), "E-FW2-SMUGGLE");

        // 3. S1 theorem referencing empirical S2 decl(12) -> E-FW2-TAINT-DROP
        let err_s2 = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 22,
                    name: String::from("badDropS2"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::const_simple(1),
                    proof: Term::const_simple(12),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_s2.code(), "E-FW2-TAINT-DROP");

        // 4. Attempting to export S2 / S3 / U declarations to Lean 4 MUST be rejected.
        assert_eq!(export_v2_to_lean4(&env, 10, &mut budget).unwrap_err().code(), "E-EXPORT-TAINTED");
        assert_eq!(export_v2_to_lean4(&env, 11, &mut budget).unwrap_err().code(), "E-EXPORT-TAINTED");
        assert_eq!(export_v2_to_lean4(&env, 12, &mut budget).unwrap_err().code(), "E-EXPORT-TAINTED");
    }

    #[test]
    fn test_wall4_stratification_strict_order() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(true_inductive_decl(1, 2, 3), &mut budget).unwrap();

        // Valid stratified quote: stratum 2 quoting stratum 1 (`1 < 2`) succeeds!
        env.add_decl(
            DeclInputV2::Theorem {
                id: 10,
                name: String::from("liftStratum2Quotes1"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: Some(2),
                ty: Term::const_simple(1),
                proof: Term::quote(2, 1, Term::const_simple(2)),
            },
            &mut budget,
        )
        .expect("strict v < n quote passes");

        // Same-stratum self-quote (`2 >= 2`) MUST trigger E-WALL4-STRATA!
        let err_same = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 11,
                    name: String::from("sameStratumBad"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: Some(2),
                    ty: Term::const_simple(1),
                    proof: Term::quote(2, 2, Term::const_simple(2)),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_same.code(), "E-WALL4-STRATA");

        // Reverse-stratum quote (`3 >= 2`) MUST trigger E-WALL4-STRATA!
        let err_rev = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 12,
                    name: String::from("reverseStratumBad"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: Some(2),
                    ty: Term::const_simple(1),
                    proof: Term::quote(2, 3, Term::const_simple(2)),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_rev.code(), "E-WALL4-STRATA");
    }

    #[test]
    fn test_open_precond_header_refinement_and_g_atk_tamper_rejection() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(true_inductive_decl(1, 2, 3), &mut budget).unwrap();

        let hold_precond = PrecondExpr::and(vec![
            PrecondExpr::domain_sub("obj", "matter"),
            PrecondExpr::scale_leq("obj.weight", "holder.grip"),
        ]);
        let grasp_precond = PrecondExpr::refines(
            hold_precond.clone(),
            PrecondExpr::scale_leq("1", "obj.rigidity"),
        );

        // Parent operator (`持`, id=10)
        let parent_decl = DeclInputV2::Theorem {
            id: 10,
            name: String::from("opHold"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::with_expr(hold_precond.clone()),
            stratum: None,
            ty: Term::const_simple(1),
            proof: Term::const_simple(2),
        };
        env.add_decl(parent_decl.clone(), &mut budget).unwrap();

        // Valid antitone refinement (`拿` refines `持`, id=11) strengthens parent!
        let child_decl = DeclInputV2::Theorem {
            id: 11,
            name: String::from("opGrasp"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::refining(10, grasp_precond.clone()),
            stratum: None,
            ty: Term::const_simple(1),
            proof: Term::const_simple(2),
        };
        env.add_decl(child_decl.clone(), &mut budget)
            .expect("antitone refinement strengthening parent passes");

        // Invalid weakening refinement (`Top` claims to refine `hold_precond`, id=12) -> E-PRECOND-REFINE-WEAKEN!
        let bad_weaken = DeclInputV2::Theorem {
            id: 12,
            name: String::from("opWeakGrasp"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::refining(10, PrecondExpr::Top),
            stratum: None,
            ty: Term::const_simple(1),
            proof: Term::const_simple(2),
        };
        let err_w = env.add_decl(bad_weaken, &mut budget).unwrap_err();
        assert_eq!(err_w.code(), "E-PRECOND-REFINE-WEAKEN");

        // G-ATK precondition tampering: cert proves `opGrasp` with `grasp_precond`,
        // but goal frame expects `hold_precond` -> E-CERT-PRECOND-MISMATCH!
        let bundle = CertBundleV2 {
            root_id: 11,
            decls: vec![
                true_inductive_decl(1, 2, 3),
                parent_decl,
                child_decl,
            ],
        };
        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).unwrap();

        let exact_goal = GoalFrameV2 {
            root_id: 11,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::refining(10, grasp_precond),
            expected_ty: Term::const_simple(1),
        };
        let exact_goal_bytes = encode_goal_v2(&exact_goal, &mut budget).unwrap();
        verify_dcert_v2(&cert_bytes, &exact_goal_bytes, &mut budget)
            .expect("matching PrecondHeader passes");

        let tampered_goal = GoalFrameV2 {
            root_id: 11,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::with_expr(hold_precond),
            expected_ty: Term::const_simple(1),
        };
        let tampered_goal_bytes = encode_goal_v2(&tampered_goal, &mut budget).unwrap();
        let err_gatk = verify_dcert_v2(&cert_bytes, &tampered_goal_bytes, &mut budget).unwrap_err();
        assert_eq!(err_gatk.code(), "E-CERT-PRECOND-MISMATCH");
    }

    #[test]
    fn test_coproduct_sum_inductive_iota_reduction_and_lean_export() {
        let mut budget = KernelBudget::default();
        // Build Sum (ids 1..4), Eq (ids 5..7), and prove:
        // sumSwap : ∀ (A B : Type 0), Sum.{0,0} A B -> Sum.{0,0} B A
        // sumSwapInl : ∀ (A B : Type 0) (a : A), Eq.{1} (Sum.{0,0} B A) (sumSwap A B (Sum.inl A B a)) (Sum.inr B A a)
        // via ι-reduction of `Sum.rec`!
        let sum_decl = sum_inductive_decl(1, 2, 3, 4);
        let eq_decl = eq_inductive_decl(5, 6, 7);

        let sum_t0 = |a: Term, b: Term| {
            Term::app(
                Term::app(Term::const_with(1, vec![Level::Zero, Level::Zero]), a),
                b,
            )
        };
        let inl_t0 = |a: Term, b: Term, x: Term| {
            Term::app(
                Term::app(
                    Term::app(Term::const_with(2, vec![Level::Zero, Level::Zero]), a),
                    b,
                ),
                x,
            )
        };
        let inr_t0 = |a: Term, b: Term, y: Term| {
            Term::app(
                Term::app(
                    Term::app(Term::const_with(3, vec![Level::Zero, Level::Zero]), a),
                    b,
                ),
                y,
            )
        };

        // sumSwap : (A : Type 0) -> (B : Type 0) -> Sum A B -> Sum B A
        // Inside `[A(2), B(1), s(0)]`:
        // Sum.rec.{1, 0, 0} A B (fun _ : Sum A B => Sum B A)
        //   (fun a : A => Sum.inr B A a)
        //   (fun b : B => Sum.inl B A b)
        //   s
        let swap_ty = Term::pi(
            RoleSlot::Domain,
            Term::type0(),
            Term::pi(
                RoleSlot::Domain,
                Term::type0(),
                Term::pi(
                    RoleSlot::Value,
                    sum_t0(Term::Var(1), Term::Var(0)),
                    sum_t0(Term::Var(1), Term::Var(2)),
                ),
            ),
        );
        let motive = Term::lam(
            RoleSlot::Elim,
            sum_t0(Term::Var(2), Term::Var(1)),
            sum_t0(Term::Var(2), Term::Var(3)),
        );
        let minor_l = Term::lam(
            RoleSlot::Value,
            Term::Var(2),
            inr_t0(Term::Var(2), Term::Var(3), Term::Var(0)),
        );
        let minor_r = Term::lam(
            RoleSlot::Value,
            Term::Var(1),
            inl_t0(Term::Var(2), Term::Var(3), Term::Var(0)),
        );
        let rec_call = Term::app_many(
            Term::const_with(4, vec![Level::one(), Level::Zero, Level::Zero]),
            vec![Term::Var(2), Term::Var(1), motive, minor_l, minor_r, Term::Var(0)],
        );
        let swap_val = Term::lam(
            RoleSlot::Domain,
            Term::type0(),
            Term::lam(
                RoleSlot::Domain,
                Term::type0(),
                Term::lam(
                    RoleSlot::Value,
                    sum_t0(Term::Var(1), Term::Var(0)),
                    rec_call,
                ),
            ),
        );
        let swap_decl = DeclInputV2::Def {
            id: 8,
            name: String::from("sumSwap"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: swap_ty,
            val: swap_val,
            transparent: true,
        };

        // sumSwapInl : ∀ (A B : Type 0) (a : A),
        //   Eq.{1} (Sum B A) (sumSwap A B (Sum.inl A B a)) (Sum.inr B A a)
        // Proof: Eq.refl.{1} (Sum B A) (Sum.inr B A a) — checks ONLY if Sum.rec ι-reduces!
        let lhs = Term::app_many(
            Term::const_simple(8),
            vec![
                Term::Var(2),
                Term::Var(1),
                inl_t0(Term::Var(2), Term::Var(1), Term::Var(0)),
            ],
        );
        let rhs = inr_t0(Term::Var(1), Term::Var(2), Term::Var(0));
        let eq_ty = Term::app_many(
            Term::const_with(5, vec![Level::one()]),
            vec![sum_t0(Term::Var(1), Term::Var(2)), lhs, rhs.clone()],
        );
        let thm_ty = Term::pi(
            RoleSlot::Domain,
            Term::type0(),
            Term::pi(
                RoleSlot::Domain,
                Term::type0(),
                Term::pi(RoleSlot::Value, Term::Var(1), eq_ty),
            ),
        );
        let thm_proof = Term::lam(
            RoleSlot::Domain,
            Term::type0(),
            Term::lam(
                RoleSlot::Domain,
                Term::type0(),
                Term::lam(
                    RoleSlot::Value,
                    Term::Var(1),
                    Term::app_many(
                        Term::const_with(6, vec![Level::one()]),
                        vec![sum_t0(Term::Var(1), Term::Var(2)), rhs],
                    ),
                ),
            ),
        );
        let thm_decl = DeclInputV2::Theorem {
            id: 9,
            name: String::from("sumSwapInl"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: thm_ty.clone(),
            proof: thm_proof,
        };

        let bundle = CertBundleV2 {
            root_id: 9,
            decls: vec![sum_decl, eq_decl, swap_decl, thm_decl],
        };
        let goal = GoalFrameV2 {
            root_id: 9,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::top(),
            expected_ty: thm_ty,
        };

        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).unwrap();
        let goal_bytes = encode_goal_v2(&goal, &mut budget).unwrap();
        let verified = verify_dcert_v2(&cert_bytes, &goal_bytes, &mut budget)
            .expect("Sum inductive + Sum.rec iota reduction verified via DCERT v2");

        let lean_src = export_v2_to_lean4(&verified.env, 9, &mut budget).unwrap();
        assert!(lean_src.contains("inductive Sum.{u0, u1}"));
        assert!(lean_src.contains("def sumSwap"));
        assert!(lean_src.contains("theorem sumSwapInl"));
        assert!(!lean_src.contains("sorry"));
    }

    #[test]
    fn test_non_positive_inductive_rejected() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        // Bad : Type 0 with mk : (Bad -> Bad) -> Bad (negative occurrence of Bad!)
        let bad_ref = Term::const_simple(1);
        let neg_ctor = Term::arrow(Term::arrow(bad_ref.clone(), bad_ref.clone()), bad_ref);
        let err = env
            .add_decl(
                DeclInputV2::Inductive(InductiveInputV2 {
                    id: 1,
                    name: String::from("BadNeg"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    num_params: 0,
                    ty: Term::type0(),
                    ctors: vec![CtorInputV2 {
                        id: 2,
                        name: String::from("BadNeg.mk"),
                        ty: neg_ctor,
                    }],
                    rec_id: 3,
                    rec_name: String::from("BadNeg.rec"),
                }),
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err.code(), "E-NON-POSITIVE-INDUCTIVE");
    }

    #[test]
    fn test_nat_recursive_iota_reduction_via_nat_rec() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(nat_inductive_decl(1, 2, 3, 4), &mut budget).unwrap();
        env.add_decl(eq_inductive_decl(5, 6, 7), &mut budget).unwrap();

        let nat = Term::const_simple(1);
        let zero = Term::const_simple(2);
        let succ = |n: Term| Term::app(Term::const_simple(3), n);

        // natDouble : Nat -> Nat :=
        //   fun n => Nat.rec.{1} (fun _ : Nat => Nat) Nat.zero (fun _ ih => Nat.succ (Nat.succ ih)) n
        let double_body = Term::app_many(
            Term::const_with(4, vec![Level::one()]),
            vec![
                Term::lam(RoleSlot::Elim, nat.clone(), nat.clone()),
                zero.clone(),
                Term::lam(
                    RoleSlot::Value,
                    nat.clone(),
                    Term::lam(RoleSlot::Premise, nat.clone(), succ(succ(Term::Var(0)))),
                ),
                Term::Var(0),
            ],
        );
        env.add_decl(
            DeclInputV2::Def {
                id: 8,
                name: String::from("natDouble"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(nat.clone(), nat.clone()),
                val: Term::lam(RoleSlot::Value, nat.clone(), double_body),
                transparent: true,
            },
            &mut budget,
        )
        .expect("natDouble typechecks");

        // Prove Eq.{1} Nat (natDouble (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero)) by Eq.refl!
        let one = succ(zero.clone());
        let two = succ(one.clone());
        let eq_ty = Term::app_many(
            Term::const_with(5, vec![Level::one()]),
            vec![nat.clone(), Term::app(Term::const_simple(8), one), two.clone()],
        );
        let eq_proof = Term::app_many(Term::const_with(6, vec![Level::one()]), vec![nat, two]);
        env.add_decl(
            DeclInputV2::Theorem {
                id: 9,
                name: String::from("doubleOneEqTwo"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: eq_ty,
                proof: eq_proof,
            },
            &mut budget,
        )
        .expect("Nat.rec recursive iota reduction verifies Eq.refl");
    }

    #[test]
    fn test_prop_subsingleton_vs_non_subsingleton_large_elim() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(eq_inductive_decl(1, 2, 3), &mut budget).unwrap();

        // Eq is a Prop subsingleton -> allows_large_elim = true (level_params of Eq.rec = 2)
        if let DeclKindV2::Inductive(info) = &env.get(1).unwrap().kind {
            assert!(info.allows_large_elim);
        } else {
            panic!("expected inductive");
        }
        assert_eq!(env.get(3).unwrap().level_params, 2);

        // Or (A B : Prop) : Prop with two ctors (inl, inr) -> allows_large_elim = false (rec level_params = 0)
        let or_ab = Term::app(Term::app(Term::const_simple(10), Term::Var(2)), Term::Var(1));
        env.add_decl(
            DeclInputV2::Inductive(InductiveInputV2 {
                id: 10,
                name: String::from("Or"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                num_params: 2,
                ty: Term::arrow(Term::prop(), Term::arrow(Term::prop(), Term::prop())),
                ctors: vec![
                    CtorInputV2 {
                        id: 11,
                        name: String::from("Or.inl"),
                        ty: Term::pi(
                            RoleSlot::Domain,
                            Term::prop(),
                            Term::pi(
                                RoleSlot::Domain,
                                Term::prop(),
                                Term::pi(RoleSlot::Premise, Term::Var(1), or_ab.clone()),
                            ),
                        ),
                    },
                    CtorInputV2 {
                        id: 12,
                        name: String::from("Or.inr"),
                        ty: Term::pi(
                            RoleSlot::Domain,
                            Term::prop(),
                            Term::pi(
                                RoleSlot::Domain,
                                Term::prop(),
                                Term::pi(RoleSlot::Premise, Term::Var(0), or_ab),
                            ),
                        ),
                    },
                ],
                rec_id: 13,
                rec_name: String::from("Or.rec"),
            }),
            &mut budget,
        )
        .unwrap();

        if let DeclKindV2::Inductive(info) = &env.get(10).unwrap().kind {
            assert!(!info.allows_large_elim);
        } else {
            panic!("expected inductive");
        }
        assert_eq!(env.get(13).unwrap().level_params, 0);

        // Acc (A : Type 0) (r : A → A → Prop) : A → Prop
        // intro (x : A) (h : ∀ (y : A), r y x → Acc A r y) : Acc A r x
        // Non-Prop field `x` occurs literally as the return index -> allows_large_elim = true!
        let r_ty = Term::arrow(Term::Var(0), Term::arrow(Term::Var(1), Term::prop()));
        let acc_arity = Term::pi(
            RoleSlot::Domain,
            Term::type0(),
            Term::pi(
                RoleSlot::Domain,
                r_ty.clone(),
                Term::arrow(Term::Var(1), Term::prop()),
            ),
        );
        // Under (A, r, x, y, _ : r y x): A=Var(4), r=Var(3), y=Var(1)
        let acc_r_y = Term::app(
            Term::app(Term::app(Term::const_simple(20), Term::Var(4)), Term::Var(3)),
            Term::Var(1),
        );
        let r_y_x = Term::app(Term::app(Term::Var(2), Term::Var(0)), Term::Var(1));
        let h_ty = Term::pi(
            RoleSlot::Domain,
            Term::Var(2),
            Term::pi(RoleSlot::Premise, r_y_x, acc_r_y),
        );
        // Under (A, r, x, h): A=Var(3), r=Var(2), x=Var(1)
        let acc_r_x = Term::app(
            Term::app(Term::app(Term::const_simple(20), Term::Var(3)), Term::Var(2)),
            Term::Var(1),
        );
        let acc_intro_ty = Term::pi(
            RoleSlot::Domain,
            Term::type0(),
            Term::pi(
                RoleSlot::Domain,
                r_ty,
                Term::pi(
                    RoleSlot::Domain,
                    Term::Var(1),
                    Term::pi(RoleSlot::Premise, h_ty, acc_r_x),
                ),
            ),
        );
        env.add_decl(
            DeclInputV2::Inductive(InductiveInputV2 {
                id: 20,
                name: String::from("Acc"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                num_params: 2,
                ty: acc_arity,
                ctors: vec![CtorInputV2 {
                    id: 21,
                    name: String::from("Acc.intro"),
                    ty: acc_intro_ty,
                }],
                rec_id: 22,
                rec_name: String::from("Acc.rec"),
            }),
            &mut budget,
        )
        .unwrap();
        if let DeclKindV2::Inductive(info) = &env.get(20).unwrap().kind {
            assert!(info.allows_large_elim, "Acc must allow large elimination");
        } else {
            panic!("expected Acc inductive");
        }
        assert_eq!(env.get(22).unwrap().level_params, 1);
    }

    #[test]
    fn test_dcert_v2_g_atk_root_swap_and_taint_mismatch() {
        let mut budget = KernelBudget::default();
        let bundle = CertBundleV2 {
            root_id: 10,
            decls: vec![
                true_inductive_decl(1, 2, 3),
                DeclInputV2::Theorem {
                    id: 10,
                    name: String::from("s2Law"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::s2(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: Term::const_simple(1),
                    proof: Term::const_simple(2),
                },
            ],
        };
        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).unwrap();

        // Goal expects pure S1 -> E-FW2-TAINT-DROP
        let pure_goal = GoalFrameV2 {
            root_id: 10,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::top(),
            expected_ty: Term::const_simple(1),
        };
        let pure_goal_bytes = encode_goal_v2(&pure_goal, &mut budget).unwrap();
        assert_eq!(
            verify_dcert_v2(&cert_bytes, &pure_goal_bytes, &mut budget)
                .unwrap_err()
                .code(),
            "E-FW2-TAINT-DROP"
        );

        // Goal swaps root type to Prop instead of True -> E-CERT-ROOT-MISMATCH
        let wrong_ty_goal = GoalFrameV2 {
            root_id: 10,
            expected_level_params: 0,
            expected_taint: WallTaint::s2(),
            expected_precond: PrecondHeader::top(),
            expected_ty: Term::prop(),
        };
        let wrong_ty_bytes = encode_goal_v2(&wrong_ty_goal, &mut budget).unwrap();
        assert_eq!(
            verify_dcert_v2(&cert_bytes, &wrong_ty_bytes, &mut budget)
                .unwrap_err()
                .code(),
            "E-CERT-ROOT-MISMATCH"
        );
    }

    #[test]
    fn test_level_algebra_imax_and_constraint_cycle() {
        let mut budget = KernelBudget::default();
        let u = Level::Param(0);
        let v = Level::Param(1);

        assert!(level_eq(&Level::imax(u.clone(), Level::Zero), &Level::Zero, &mut budget).unwrap());
        assert!(level_eq(
            &Level::imax(u.clone(), Level::succ(v.clone())),
            &Level::max(u.clone(), Level::succ(v.clone())),
            &mut budget
        )
        .unwrap());
        assert!(level_leq(&u, &Level::max(u.clone(), v.clone()), &mut budget).unwrap());
        assert!(!level_leq(&Level::succ(u.clone()), &u, &mut budget).unwrap());

        let cyc_err = check_constraints_acyclic(&[(0, v), (1, u)], &mut budget).unwrap_err();
        assert_eq!(cyc_err.code(), "E-LEVEL-CONSTRAINT-CYCLE");
    }

    #[test]
    fn test_deep_unbounded_precond_expr_dcert_roundtrip() {
        let mut budget = KernelBudget::default();
        let deep = PrecondExpr::refines(
            PrecondExpr::and(vec![
                PrecondExpr::domain_sub("vessel", "physical_carrier"),
                PrecondExpr::horizon_closed("observer_window", "reserve_positive"),
                PrecondExpr::surgical_iso("supply_channel", "causal_cone"),
                PrecondExpr::cover_glued("three_source_atlas"),
                PrecondExpr::or(vec![
                    PrecondExpr::scale_leq("load", "grip_limit"),
                    PrecondExpr::yuan_permitted("shared_custody"),
                ]),
            ]),
            PrecondExpr::scale_leq("1", "rigidity"),
        );
        let header = PrecondHeader::with_expr(deep);
        let bundle = CertBundleV2 {
            root_id: 10,
            decls: vec![
                true_inductive_decl(1, 2, 3),
                DeclInputV2::Theorem {
                    id: 10,
                    name: String::from("deepPrecondThm"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: header.clone(),
                    stratum: None,
                    ty: Term::const_simple(1),
                    proof: Term::const_simple(2),
                },
            ],
        };
        let goal = GoalFrameV2 {
            root_id: 10,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: header.clone(),
            expected_ty: Term::const_simple(1),
        };
        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).unwrap();
        let goal_bytes = encode_goal_v2(&goal, &mut budget).unwrap();
        let verified = verify_dcert_v2(&cert_bytes, &goal_bytes, &mut budget).unwrap();
        assert_eq!(verified.root_precond, header);
        assert!(!verified.uses_host_analysis);
    }

    #[test]
    fn test_host_analysis_bridge_honest_export_and_dcert_roundtrip() {
        let mut budget = KernelBudget::default();
        let bridge_prop = DeclInputV2::HostAnalysisBridge {
            id: 100,
            name: String::from("smoothDescentProp"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::prop(),
            host_module: String::from("Dao.Analysis.Dynamics.DescentAndInvariance"),
            host_theorem: String::from("Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
            axiom_profile: String::from("mathlib_classical_standard"),
        };
        let bridge_wit = DeclInputV2::HostAnalysisBridge {
            id: 101,
            name: String::from("smoothDescentWit"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::const_simple(100),
            host_module: String::from("Dao.Analysis.Dynamics.DescentAndInvariance"),
            host_theorem: String::from("Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
            axiom_profile: String::from("mathlib_classical_standard"),
        };
        let thm = DeclInputV2::Theorem {
            id: 102,
            name: String::from("derivedDescentClaim"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::const_simple(100),
            proof: Term::const_simple(101),
        };
        let bundle = CertBundleV2 {
            root_id: 102,
            decls: vec![bridge_prop, bridge_wit, thm],
        };
        let goal = GoalFrameV2 {
            root_id: 102,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::top(),
            expected_ty: Term::const_simple(100),
        };
        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).unwrap();
        let goal_bytes = encode_goal_v2(&goal, &mut budget).unwrap();
        let verified = verify_dcert_v2(&cert_bytes, &goal_bytes, &mut budget).unwrap();
        assert!(verified.uses_host_analysis);
        assert!(verified.root_taint.is_pure_s1());

        // P-GUITU-HONEST: `import Init` zero-axiom exporter MUST fail closed.
        let err = export_v2_to_lean4(&verified.env, 102, &mut budget).unwrap_err();
        assert_eq!(err.code(), "E-EXPORT-HOST-AXIOMS");

        // Anchored analysis exporter emits `import Dao.Analysis.Dynamics.DescentAndInvariance` with ZERO `axiom` / `sorry`.
        let analysis_src =
            export_v2_with_analysis_imports(&verified.env, 102, &mut budget).unwrap();
        assert!(analysis_src.contains("import Dao.Analysis.Dynamics.DescentAndInvariance"));
        assert!(analysis_src.contains("@Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"));
        assert!(!analysis_src.contains("axiom "));
        assert!(!analysis_src.contains("sorry"));
    }

    #[test]
    fn test_yu_dual_ledger_antitone_strengthening_and_dcert_roundtrip() {
        let mut budget = KernelBudget::default();
        let parent = PrecondExpr::yu_dual_ledger(
            "yuBridgeA",
            vec![String::from("inv_p1")],
            vec![String::from("disc_d1")],
        );
        let child_valid = PrecondExpr::yu_dual_ledger(
            "yuBridgeA",
            vec![String::from("inv_p1"), String::from("inv_p2")],
            vec![String::from("disc_d1"), String::from("disc_d2")],
        );
        let child_missing_disc = PrecondExpr::yu_dual_ledger(
            "yuBridgeA",
            vec![String::from("inv_p1")],
            vec![],
        );
        let child_diff_name = PrecondExpr::yu_dual_ledger(
            "yuBridgeB",
            vec![String::from("inv_p1")],
            vec![String::from("disc_d1")],
        );

        assert!(child_valid.strengthens(&parent, &mut budget).unwrap());
        assert!(!child_missing_disc.strengthens(&parent, &mut budget).unwrap());
        assert!(!child_diff_name.strengthens(&parent, &mut budget).unwrap());

        // Roundtrip AnalogyBridge (tag 7) + YuDualLedger (tag 10) inside DCERT v2 / DGOAL v2.
        let nat = Term::const_simple(1);
        let bridge_decl = DeclInputV2::AnalogyBridge {
            id: 10,
            name: String::from("yuBridgeA"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::with_expr(parent.clone()),
            ty: Term::arrow(nat.clone(), nat.clone()),
            source_domain: String::from("SrcDom"),
            target_domain: String::from("TgtDom"),
            preserved_qi: vec![String::from("inv_p1")],
            discarded_lieyun: vec![String::from("disc_d1")],
            discarded_consts: vec![],
        };
        let thm_decl = DeclInputV2::Theorem {
            id: 11,
            name: String::from("useYuBridgePreserved"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::refining(10, child_valid.clone()),
            stratum: None,
            ty: nat.clone(),
            proof: Term::app(Term::const_simple(10), Term::const_simple(2)),
        };
        let bundle = CertBundleV2 {
            root_id: 11,
            decls: vec![nat_inductive_decl(1, 2, 3, 4), bridge_decl, thm_decl],
        };
        let goal = GoalFrameV2 {
            root_id: 11,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::refining(10, child_valid),
            expected_ty: nat,
        };
        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).unwrap();
        let goal_bytes = encode_goal_v2(&goal, &mut budget).unwrap();
        let (decoded, _) = decode_dcert_v2(&cert_bytes, &mut budget).unwrap();
        assert_eq!(decoded, bundle);

        let verified = verify_dcert_v2(&cert_bytes, &goal_bytes, &mut budget).unwrap();
        let lean_src = export_v2_to_lean4(&verified.env, 11, &mut budget).unwrap();
        assert!(lean_src.contains("import Init"));
        assert!(lean_src.contains("def yuBridgeA"));
        assert!(lean_src.contains("theorem useYuBridgePreserved"));
        assert!(!lean_src.contains("\naxiom "));
        assert!(!lean_src.contains("sorry"));
    }

    #[test]
    fn test_yu_beyond_bound_transitive_enforcement_and_tainted_export_gate() {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        env.add_decl(nat_inductive_decl(1, 2, 3, 4), &mut budget).unwrap();
        env.add_decl(true_inductive_decl(5, 6, 7), &mut budget).unwrap();

        let nat = Term::const_simple(1);
        // Preserved invariant def (id=10) and discarded micro-fiber def (id=11)
        env.add_decl(
            DeclInputV2::Def {
                id: 10,
                name: String::from("macroMomentum"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(nat.clone(), nat.clone()),
                val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                transparent: true,
            },
            &mut budget,
        )
        .unwrap();
        env.add_decl(
            DeclInputV2::Def {
                id: 11,
                name: String::from("alphaRenamedSecretMicro"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(nat.clone(), nat.clone()),
                val: Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                transparent: true,
            },
            &mut budget,
        )
        .unwrap();
        // Helper Def (id=12) indirectly wrapping discarded const 11 (indirection bypass attempt!)
        env.add_decl(
            DeclInputV2::Def {
                id: 12,
                name: String::from("innocentHelper"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(nat.clone(), nat.clone()),
                val: Term::lam(
                    RoleSlot::Value,
                    nat.clone(),
                    Term::app(Term::const_simple(11), Term::Var(0)),
                ),
                transparent: true,
            },
            &mut budget,
        )
        .unwrap();

        // Register pure S1 AnalogyBridge (id=20) with discarded_consts = [11] and discarded_lieyun = ["discreteCollision"]
        env.add_decl(
            DeclInputV2::AnalogyBridge {
                id: 20,
                name: String::from("continuumBridge"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::with_expr(PrecondExpr::yu_dual_ledger(
                    "continuumBridge",
                    vec![String::from("macroMomentum")],
                    vec![String::from("discreteCollision")],
                )),
                ty: Term::arrow(nat.clone(), nat.clone()),
                source_domain: String::from("MicroGas"),
                target_domain: String::from("ContinuumFluid"),
                preserved_qi: vec![String::from("macroMomentum")],
                discarded_lieyun: vec![String::from("discreteCollision")],
                discarded_consts: vec![11],
            },
            &mut budget,
        )
        .unwrap();

        // 1. Safe theorem touching ONLY preserved invariant (10) via bridge (20) PASSES!
        env.add_decl(
            DeclInputV2::Theorem {
                id: 30,
                name: String::from("safeMacroThm"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: nat.clone(),
                proof: Term::app(
                    Term::const_simple(10),
                    Term::app(Term::const_simple(20), Term::const_simple(2)),
                ),
            },
            &mut budget,
        )
        .expect("preserved invariant deduction must pass");

        // 2. Direct reference to discarded const (11) with bridge (20) -> E-YU-BEYOND-BOUND!
        let err_direct = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 31,
                    name: String::from("directDiscardedThm"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: nat.clone(),
                    proof: Term::app(
                        Term::const_simple(11),
                        Term::app(Term::const_simple(20), Term::const_simple(2)),
                    ),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_direct.code(), "E-YU-BEYOND-BOUND");

        // 3. Helper-Def indirection (12 -> 11) with bridge (20) -> E-YU-BEYOND-BOUND!
        let err_indirect = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 32,
                    name: String::from("indirectHelperBypass"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    ty: nat.clone(),
                    proof: Term::app(
                        Term::const_simple(12),
                        Term::app(Term::const_simple(20), Term::const_simple(2)),
                    ),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_indirect.code(), "E-YU-BEYOND-BOUND");

        // 4. PrecondExpr leaf referencing discarded dimension -> E-YU-BEYOND-BOUND!
        let err_precond = env
            .add_decl(
                DeclInputV2::Theorem {
                    id: 33,
                    name: String::from("precondDiscardedBypass"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::with_expr(PrecondExpr::and(vec![
                        PrecondExpr::yu_dual_ledger(
                            "continuumBridge",
                            vec![String::from("macroMomentum")],
                            vec![String::from("discreteCollision")],
                        ),
                        PrecondExpr::scale_leq("fluid.discreteCollision", "1"),
                    ])),
                    stratum: None,
                    ty: Term::const_simple(5),
                    proof: Term::const_simple(6),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_precond.code(), "E-YU-BEYOND-BOUND");

        // 5. Empirical S2 AnalogyBridge registers cleanly with S2 taint, yet Lean 4 export is refused!
        env.add_decl(
            DeclInputV2::AnalogyBridge {
                id: 40,
                name: String::from("empiricalYuBridge"),
                level_params: 0,
                level_constraints: vec![],
                taint: WallTaint::s2(),
                precond: PrecondHeader::top(),
                ty: Term::arrow(nat.clone(), nat),
                source_domain: String::from("SrcS2"),
                target_domain: String::from("TgtS2"),
                preserved_qi: vec![String::from("p")],
                discarded_lieyun: vec![String::from("d")],
                discarded_consts: vec![],
            },
            &mut budget,
        )
        .unwrap();
        let exp_err = export_v2_to_lean4(&env, 40, &mut budget).unwrap_err();
        assert_eq!(exp_err.code(), "E-EXPORT-TAINTED");
    }

    #[test]
    fn test_stage_open_s1_s2_and_three_ticket_rejections() {
        let mut budget = KernelBudget::default();
        let nat_id = 1;
        let zero_id = 2;
        let succ_id = 3;
        let nat_rec = 4;
        let true_id = 5;
        let true_intro = 6;
        let true_rec = 7;
        let eq_id = 8;
        let eq_refl = 9;
        let eq_rec = 10;
        let pair_id = 11;
        let pair_mk = 12;
        let pair_rec = 13;
        let fst_id = 14;
        let snd_id = 15;

        let nat = Term::const_simple(nat_id);
        let pair = Term::const_simple(pair_id);
        let one = Term::app(Term::const_simple(succ_id), Term::const_simple(zero_id));

        let pair_ind = DeclInputV2::Inductive(InductiveInputV2 {
            id: pair_id,
            name: String::from("StagePair"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            num_params: 0,
            ty: Term::type0(),
            ctors: vec![CtorInputV2 {
                id: pair_mk,
                name: String::from("StagePair.mk"),
                ty: Term::arrow(nat.clone(), Term::arrow(nat.clone(), pair.clone())),
            }],
            rec_id: pair_rec,
            rec_name: String::from("StagePair.rec"),
        });

        let fst_def = DeclInputV2::Def {
            id: fst_id,
            name: String::from("stageFst"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::arrow(pair.clone(), nat.clone()),
            val: Term::lam(
                RoleSlot::Value,
                pair.clone(),
                Term::app_many(
                    Term::const_with(pair_rec, vec![Level::one()]),
                    vec![
                        Term::lam(RoleSlot::Motive, pair.clone(), nat.clone()),
                        Term::lam(
                            RoleSlot::Value,
                            nat.clone(),
                            Term::lam(RoleSlot::Value, nat.clone(), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
            transparent: true,
        };

        let snd_def = DeclInputV2::Def {
            id: snd_id,
            name: String::from("stageSnd"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::arrow(pair.clone(), nat.clone()),
            val: Term::lam(
                RoleSlot::Value,
                pair.clone(),
                Term::app_many(
                    Term::const_with(pair_rec, vec![Level::one()]),
                    vec![
                        Term::lam(RoleSlot::Motive, pair.clone(), nat.clone()),
                        Term::lam(
                            RoleSlot::Value,
                            nat.clone(),
                            Term::lam(RoleSlot::Value, nat.clone(), Term::Var(0)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
            transparent: true,
        };

        let eq_nat = |lhs: Term, rhs: Term| {
            Term::app_many(
                Term::const_with(eq_id, vec![Level::one()]),
                vec![nat.clone(), lhs, rhs],
            )
        };
        let eq_refl_nat = |x: Term| {
            Term::app_many(
                Term::const_with(eq_refl, vec![Level::one()]),
                vec![nat.clone(), x],
            )
        };

        let embed_state = Term::lam(
            RoleSlot::Value,
            nat.clone(),
            Term::app_many(
                Term::const_simple(pair_mk),
                vec![Term::Var(0), Term::const_simple(zero_id)],
            ),
        );
        let proj_state = Term::const_simple(fst_id);

        // ∀ (s : Nat), Eq.{1} Nat (stageFst (embed_state s)) s
        let section_prop = Term::pi(
            RoleSlot::Value,
            nat.clone(),
            eq_nat(
                Term::app(
                    Term::const_simple(fst_id),
                    Term::app(embed_state.clone(), Term::Var(0)),
                ),
                Term::Var(0),
            ),
        );
        let section_proof = Term::lam(RoleSlot::Value, nat.clone(), eq_refl_nat(Term::Var(0)));

        // Non-vacuous gapNew proposition: stageSnd separates (mk 0 1) from 0 while stageFst agrees
        let mk_0_1 = Term::app_many(
            Term::const_simple(pair_mk),
            vec![Term::const_simple(zero_id), one.clone()],
        );
        let gap_prop = eq_nat(Term::app(Term::const_simple(snd_id), mk_0_1), one.clone());
        let gap_proof = eq_refl_nat(one.clone());

        let gluing_prop = Term::pi(
            RoleSlot::Value,
            nat.clone(),
            eq_nat(
                Term::app(
                    Term::const_simple(fst_id),
                    Term::app_many(
                        Term::const_simple(pair_mk),
                        vec![Term::Var(0), one.clone()],
                    ),
                ),
                Term::Var(0),
            ),
        );
        let gluing_proof = Term::lam(RoleSlot::Value, nat.clone(), eq_refl_nat(Term::Var(0)));

        let base_decls = vec![
            nat_inductive_decl(nat_id, zero_id, succ_id, nat_rec),
            true_inductive_decl(true_id, true_intro, true_rec),
            eq_inductive_decl(eq_id, eq_refl, eq_rec),
            pair_ind,
            fst_def,
            snd_def,
        ];

        // 1. Valid pure S1 StageOpen + DCERT\x02 roundtrip + Lean 4 zero-axiom export
        let valid_cert = StageOpenCert {
            proj_state: proj_state.clone(),
            embed_state: embed_state.clone(),
            section_prop: section_prop.clone(),
            section_proof: section_proof.clone(),
            gap_prop: gap_prop.clone(),
            gap_proof: gap_proof.clone(),
            gluing_prop: Some(gluing_prop.clone()),
            gluing_proof: Some(gluing_proof.clone()),
        };
        let mut s1_decls = base_decls.clone();
        s1_decls.push(DeclInputV2::StageOpen {
            id: 20,
            name: String::from("kaiweiVesselTemp"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            from_stage: nat.clone(),
            to_stage_ty: pair.clone(),
            cert: valid_cert.clone(),
        });
        let bundle = CertBundleV2 {
            root_id: 20,
            decls: s1_decls,
        };
        let cert_bytes = encode_dcert_v2(&bundle, &mut budget).expect("encode StageOpen");
        let (decoded, _) = decode_dcert_v2(&cert_bytes, &mut budget).expect("decode StageOpen");
        assert_eq!(decoded, bundle);

        let goal = GoalFrameV2 {
            root_id: 20,
            expected_level_params: 0,
            expected_taint: WallTaint::pure_s1(),
            expected_precond: PrecondHeader::top(),
            expected_ty: Term::arrow(nat.clone(), pair.clone()),
        };
        let goal_bytes = encode_goal_v2(&goal, &mut budget).expect("encode StageOpen goal");
        let verified = verify_dcert_v2(&cert_bytes, &goal_bytes, &mut budget).expect("verify S1 StageOpen");
        assert!(verified.root_taint.is_pure_s1());
        let lean_src = export_v2_to_lean4(&verified.env, 20, &mut budget).expect("export S1 StageOpen");
        assert!(lean_src.contains("def kaiweiVesselTemp"));
        assert!(lean_src.contains("theorem kaiweiVesselTemp_section"));
        assert!(lean_src.contains("theorem kaiweiVesselTemp_gap"));
        assert!(lean_src.contains("theorem kaiweiVesselTemp_gluing"));

        // 2. Bad section proof -> E-STAGE-OPEN-INVALID
        let mut bad_sec_env = Env::new();
        for d in &base_decls {
            bad_sec_env.add_decl(d.clone(), &mut budget).unwrap();
        }
        let mut bad_sec_cert = valid_cert.clone();
        bad_sec_cert.section_prop = Term::pi(
            RoleSlot::Value,
            nat.clone(),
            eq_nat(Term::Var(0), one.clone()),
        );
        let err_sec = bad_sec_env
            .add_decl(
                DeclInputV2::StageOpen {
                    id: 20,
                    name: String::from("badSec"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    from_stage: nat.clone(),
                    to_stage_ty: pair.clone(),
                    cert: bad_sec_cert,
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_sec.code(), "E-STAGE-OPEN-INVALID");

        // 3. Fake bare True blindspot -> E-STAGE-NO-BLINDSPOT
        let mut fake_gap_env = Env::new();
        for d in &base_decls {
            fake_gap_env.add_decl(d.clone(), &mut budget).unwrap();
        }
        let mut fake_gap_cert = valid_cert.clone();
        fake_gap_cert.gap_prop = Term::const_simple(true_id);
        fake_gap_cert.gap_proof = Term::const_simple(true_intro);
        let err_gap = fake_gap_env
            .add_decl(
                DeclInputV2::StageOpen {
                    id: 20,
                    name: String::from("fakeGap"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    from_stage: nat.clone(),
                    to_stage_ty: pair.clone(),
                    cert: fake_gap_cert,
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_gap.code(), "E-STAGE-NO-BLINDSPOT");

        // 4. Pure S1 missing P3 gluing -> E-STAGE-GLUING-OBSTRUCTION
        let mut no_glue_env = Env::new();
        for d in &base_decls {
            no_glue_env.add_decl(d.clone(), &mut budget).unwrap();
        }
        let mut no_glue_cert = valid_cert.clone();
        no_glue_cert.gluing_prop = None;
        no_glue_cert.gluing_proof = None;
        let err_glue = no_glue_env
            .add_decl(
                DeclInputV2::StageOpen {
                    id: 20,
                    name: String::from("missingGlueS1"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    from_stage: nat.clone(),
                    to_stage_ty: pair.clone(),
                    cert: no_glue_cert.clone(),
                },
                &mut budget,
            )
            .unwrap_err();
        assert_eq!(err_glue.code(), "E-STAGE-GLUING-OBSTRUCTION");

        // 5. S2-parked StageOpen (`promoted_s1 == false`): accepted in Env, refused from Lean export!
        let mut s2_env = Env::new();
        for d in &base_decls {
            s2_env.add_decl(d.clone(), &mut budget).unwrap();
        }
        s2_env
            .add_decl(
                DeclInputV2::StageOpen {
                    id: 20,
                    name: String::from("parkedS2"),
                    level_params: 0,
                    level_constraints: vec![],
                    taint: WallTaint::s2(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    from_stage: nat,
                    to_stage_ty: pair,
                    cert: no_glue_cert,
                },
                &mut budget,
            )
            .expect("S2-parked StageOpen must succeed");
        match &s2_env.get(20).unwrap().kind {
            DeclKindV2::StageOpen { promoted_s1, .. } => assert!(!promoted_s1),
            other => panic!("expected StageOpen, got {:?}", other),
        }
        let export_err = export_v2_to_lean4(&s2_env, 20, &mut budget).unwrap_err();
        assert_eq!(export_err.code(), "E-EXPORT-TAINTED");
    }
}
