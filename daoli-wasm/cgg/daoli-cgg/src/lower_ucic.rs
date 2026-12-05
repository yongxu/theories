//! Real `daoli-kernel` (`Daoli-μCIC`) compiler backend for CGG v1.0.
//!
//! Seeds a checked 0-axiom CGG prelude in `daoli_kernel::Env`, lowers checked
//! CGG theorems/expressions into `"DCERT\x01"` binary certificates verified by
//! `daoli_kernel::verify_dcert_against_goal_bundle`, and exports checked Lean 4 code.
//!
//! Subtlety vs. `UCICLowering.lean`:
//! - `UCICLowering.lean` (`v1`) maps `ClassPack -> k4FiberPin`, `Reify -> raw Lam`,
//!   and `Redup -> k5Reach` over a flat `ucicTaint` helper without `DomEff` checking.
//! - `daoli-cgg` aligns with Wall 3 M2/M3A (`CombinatorSymbol::combinator_symbol()` in
//!   `ir.rs`: `ClassPack -> K4ExactSummary`, `Reify -> K1Lam`, `Redup -> K5Gfp`,
//!   `MetaLift -> K6cQuoteWall4`) and lowers all 23 `ConstId 1..=23` combinators to
//!   pairwise-distinct, effect-polymorphic `daoli-kernel` μCIC definitions whose
//!   `DomEff` and `CaptureEff` invariants are verified by `daoli_kernel`.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, CtorInput,
    DeclInput, Env, InductiveInput, KernelBudget, Level, RoleSlot as KRole, Stratum as KStratum,
    TaintEffect, Term, Totality,
};

use crate::checker;
use crate::ir::{
    CGGExpr, CheckReport, CombinatorSymbol, Diagnostic, RoleSlot, RoleSubTag, SenseTag, Taint,
    TimeAtom, ALL_COMBINATOR_SYMBOLS,
};
use crate::json::Value;

/// Named M3A `UCICLowering.lean` `ConstId 1..=23` combinator declarations sit at
/// IDs `1..=23`; supporting CGG equality/dynamics prelude declarations follow at `24..=34`.
pub const CONST_EQ: u32 = 24;
pub const CONST_EQ_REFL: u32 = 25;
pub const CONST_EQ_REC: u32 = 26;
pub const CONST_DYN_OBJ: u32 = 27;
pub const CONST_REIFY_DYN: u32 = 28;
pub const CONST_UNFOLD_DYN: u32 = 29;
pub const CONST_REL: u32 = 30;
pub const CONST_CLOSED: u32 = 31;
pub const CONST_REIFY_UNFOLD_THM: u32 = 32;
pub const CONST_CLOSED_SELF_THM: u32 = 33;
pub const CONST_COMPILED_WITNESS: u32 = 34;

fn s1() -> TaintEffect {
    TaintEffect::clean_s1()
}

fn s2_clean() -> TaintEffect {
    TaintEffect::s2(BTreeSet::new())
}

fn eff_param(stratum: KStratum, vars: &[u32]) -> TaintEffect {
    let mut eff_vars = BTreeSet::new();
    for &v in vars {
        eff_vars.insert(v);
    }
    TaintEffect {
        stratum,
        offers: BTreeSet::new(),
        eff_vars,
    }
}

fn join_eff(a: &TaintEffect, b: &TaintEffect) -> TaintEffect {
    if a.stratum == KStratum::U || b.stratum == KStratum::U {
        return TaintEffect::reading_u();
    }
    a.join(b).unwrap_or_else(|_| TaintEffect::reading_u())
}

pub fn combinator_const_id(sym: CombinatorSymbol) -> u32 {
    sym.const_id()
}

fn pi_e(role: KRole, dom_eff: TaintEffect, latent_eff: TaintEffect, dom: Term, cod: Term) -> Term {
    Term::Pi {
        role,
        dom_eff,
        latent_eff,
        dom: Box::new(dom),
        cod: Box::new(cod),
    }
}

fn lam_e(
    role: KRole,
    dom_eff: TaintEffect,
    capture_eff: TaintEffect,
    dom: Term,
    body: Term,
) -> Term {
    Term::Lam {
        role,
        dom_eff,
        capture_eff,
        dom: Box::new(dom),
        body: Box::new(body),
    }
}

fn pi(role: KRole, dom: Term, cod: Term) -> Term {
    pi_e(role, s1(), s1(), dom, cod)
}

fn lam(role: KRole, dom: Term, body: Term) -> Term {
    lam_e(role, s1(), s1(), dom, body)
}

fn app(f: Term, a: Term) -> Term {
    Term::App(Box::new(f), Box::new(a))
}

fn let_in(dom: Term, val: Term, body: Term) -> Term {
    Term::Let {
        dom: Box::new(dom),
        val: Box::new(val),
        body: Box::new(body),
    }
}

fn arrow(dom: Term, cod: Term) -> Term {
    pi(KRole::Any, dom, cod)
}

fn c(id: u32, lvls: Vec<Level>) -> Term {
    Term::Const(id, lvls.into_boxed_slice(), Vec::new().into_boxed_slice())
}

fn c_eff(id: u32, effs: Vec<TaintEffect>) -> Term {
    Term::Const(id, Vec::new().into_boxed_slice(), effs.into_boxed_slice())
}

fn type0() -> Term {
    Term::Sort(Level::one())
}

fn prop() -> Term {
    Term::Sort(Level::Zero)
}

/// Church-encoded `Prop`-level pair `∀ (Q : Prop), (A -> A -> Q) -> Q` where `A` is `Var(a_idx)`.
fn church_pair_ty(a_idx: u32, eff: &TaintEffect) -> Term {
    let k_fn_ty = pi_e(
        KRole::Witness,
        eff.clone(),
        eff.clone(),
        Term::Var(a_idx + 1),
        pi_e(
            KRole::Value,
            eff.clone(),
            eff.clone(),
            Term::Var(a_idx + 2),
            Term::Var(2),
        ),
    );
    pi_e(
        KRole::Motive,
        s1(),
        eff.clone(),
        prop(),
        pi_e(KRole::Elim, eff.clone(), eff.clone(), k_fn_ty, Term::Var(1)),
    )
}

fn combinator_decl_spec(sym: CombinatorSymbol) -> (u32, TaintEffect, Term, Term) {
    let e0 = eff_param(KStratum::S1, &[0]);
    let e1 = eff_param(KStratum::S1, &[1]);
    let e01 = eff_param(KStratum::S1, &[0, 1]);
    let s2_e0 = eff_param(KStratum::S2, &[0]);
    let s3_e0 = eff_param(KStratum::S3, &[0]);

    match sym {
        // 1. Core.Root: (A : Prop) -> (x : A) -> A := fun A x => x
        CombinatorSymbol::CoreRoot => (
            1,
            e0.clone(),
            pi_e(
                KRole::Domain,
                s1(),
                e0.clone(),
                prop(),
                pi_e(KRole::Witness, e0.clone(), e0.clone(), Term::Var(0), Term::Var(1)),
            ),
            lam_e(
                KRole::Domain,
                s1(),
                e0.clone(),
                prop(),
                lam_e(KRole::Witness, e0.clone(), e0, Term::Var(0), Term::Var(0)),
            ),
        ),

        // 2. K1.Pi: (A : Prop) -> (d : A) -> (b : A -> A) -> A := fun A d b => b d
        CombinatorSymbol::K1Pi => {
            let b_ty = pi_e(
                KRole::Value,
                e0.clone(),
                e01.clone(),
                Term::Var(1),
                Term::Var(2),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Domain,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(KRole::Motive, e01.clone(), e01.clone(), b_ty.clone(), Term::Var(2)),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Domain,
                        e0,
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Motive,
                            e01.clone(),
                            e01,
                            b_ty,
                            app(Term::Var(0), Term::Var(1)),
                        ),
                    ),
                ),
            )
        }

        // 3. K1.Lam: (A : Prop) -> (x : A) -> (r : (A -> A) -> A) -> A := fun A x r => r (fun _ => x)
        CombinatorSymbol::K1Lam => {
            let inner_arr = pi_e(KRole::Value, s1(), e0.clone(), Term::Var(1), Term::Var(2));
            let r_ty = pi_e(
                KRole::Value,
                e0.clone(),
                e01.clone(),
                inner_arr,
                Term::Var(2),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Value,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(KRole::Motive, e01.clone(), e01.clone(), r_ty.clone(), Term::Var(2)),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Value,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Motive,
                            e01.clone(),
                            e01,
                            r_ty,
                            app(
                                Term::Var(0),
                                lam_e(KRole::Value, s1(), e0, Term::Var(2), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 4. K1.App: (A : Prop) -> (f : A -> A) -> (x : A) -> A := fun A f x => f x
        CombinatorSymbol::K1App => {
            let f_ty = pi_e(
                KRole::Value,
                e1.clone(),
                e01.clone(),
                Term::Var(0),
                Term::Var(1),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Proof,
                        e01.clone(),
                        e01.clone(),
                        f_ty.clone(),
                        pi_e(KRole::Value, e1.clone(), e01.clone(), Term::Var(1), Term::Var(2)),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Proof,
                        e01.clone(),
                        e01.clone(),
                        f_ty,
                        lam_e(
                            KRole::Value,
                            e1,
                            e01,
                            Term::Var(1),
                            app(Term::Var(1), Term::Var(0)),
                        ),
                    ),
                ),
            )
        }

        // 5. K1.Let: (A : Prop) -> (v : A) -> (f : A -> A -> A) -> A := fun A v f => let z := v in f z z
        CombinatorSymbol::K1Let => {
            let f_ty = pi_e(
                KRole::Value,
                e0.clone(),
                e01.clone(),
                Term::Var(1),
                pi_e(KRole::Value, e0.clone(), e01.clone(), Term::Var(2), Term::Var(3)),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Value,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(KRole::Elim, e1.clone(), e01.clone(), f_ty.clone(), Term::Var(2)),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Value,
                        e0,
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Elim,
                            e1,
                            e01,
                            f_ty,
                            let_in(
                                Term::Var(2),
                                Term::Var(1),
                                app(app(Term::Var(1), Term::Var(0)), Term::Var(0)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 6. K2.SigmaRefine: (A : Prop) -> (S : A -> Prop) -> (w : A) -> (pf : S w) -> A
        CombinatorSymbol::K2SigmaRefine => {
            let s_ty = pi_e(KRole::Domain, e0.clone(), s1(), Term::Var(0), prop());
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Motive,
                        e0.clone(),
                        e01.clone(),
                        s_ty.clone(),
                        pi_e(
                            KRole::Witness,
                            e0.clone(),
                            e01.clone(),
                            Term::Var(1),
                            pi_e(
                                KRole::Proof,
                                e1.clone(),
                                e01.clone(),
                                app(Term::Var(1), Term::Var(0)),
                                Term::Var(3),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Motive,
                        e0.clone(),
                        e01.clone(),
                        s_ty,
                        lam_e(
                            KRole::Witness,
                            e0,
                            e01.clone(),
                            Term::Var(1),
                            lam_e(
                                KRole::Proof,
                                e1,
                                e01,
                                app(Term::Var(1), Term::Var(0)),
                                let_in(app(Term::Var(2), Term::Var(1)), Term::Var(0), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 7. K2.Restrict: (A : Prop) -> (R : A -> Prop) -> (d : A) -> (b : A) -> (r_pf : R d) -> A
        CombinatorSymbol::K2Restrict => {
            let r_ty = pi_e(KRole::Domain, e0.clone(), s1(), Term::Var(0), prop());
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Premise,
                        e0.clone(),
                        e01.clone(),
                        r_ty.clone(),
                        pi_e(
                            KRole::Domain,
                            e0.clone(),
                            e01.clone(),
                            Term::Var(1),
                            pi_e(
                                KRole::Witness,
                                e1.clone(),
                                e01.clone(),
                                Term::Var(2),
                                pi_e(
                                    KRole::Proof,
                                    e0.clone(),
                                    e01.clone(),
                                    app(Term::Var(2), Term::Var(1)),
                                    Term::Var(4),
                                ),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Premise,
                        e0.clone(),
                        e01.clone(),
                        r_ty,
                        lam_e(
                            KRole::Domain,
                            e0.clone(),
                            e01.clone(),
                            Term::Var(1),
                            lam_e(
                                KRole::Witness,
                                e1,
                                e01.clone(),
                                Term::Var(2),
                                lam_e(
                                    KRole::Proof,
                                    e0,
                                    e01,
                                    app(Term::Var(2), Term::Var(1)),
                                    let_in(
                                        app(Term::Var(3), Term::Var(2)),
                                        Term::Var(0),
                                        Term::Var(2),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 8. K2.ProjDom: (A : Prop) -> (pair : Pair A) -> A := fun A pair => pair A (fun d c => d)
        CombinatorSymbol::K2ProjDom => {
            let p_ty = church_pair_ty(0, &e0);
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(KRole::Value, e0.clone(), e0.clone(), p_ty.clone(), Term::Var(1)),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Value,
                        e0.clone(),
                        e0.clone(),
                        p_ty,
                        app(
                            app(Term::Var(0), Term::Var(1)),
                            lam_e(
                                KRole::Witness,
                                e0.clone(),
                                e0.clone(),
                                Term::Var(1),
                                lam_e(KRole::Value, e0.clone(), e0, Term::Var(2), Term::Var(1)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 9. K2.ProjCod: (A : Prop) -> (pair : Pair A) -> (post : A -> A) -> A := fun A pair post => post (pair A (fun d c => c))
        CombinatorSymbol::K2ProjCod => {
            let p_ty = church_pair_ty(0, &e0);
            let post_ty = pi_e(KRole::Value, e0.clone(), e0.clone(), Term::Var(1), Term::Var(2));
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Elim,
                        e0.clone(),
                        e0.clone(),
                        p_ty.clone(),
                        pi_e(KRole::Value, e0.clone(), e0.clone(), post_ty.clone(), Term::Var(2)),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Elim,
                        e0.clone(),
                        e0.clone(),
                        p_ty,
                        lam_e(
                            KRole::Value,
                            e0.clone(),
                            e0.clone(),
                            post_ty,
                            app(
                                Term::Var(0),
                                app(
                                    app(Term::Var(1), Term::Var(2)),
                                    lam_e(
                                        KRole::Witness,
                                        e0.clone(),
                                        e0.clone(),
                                        Term::Var(2),
                                        lam_e(
                                            KRole::Value,
                                            e0.clone(),
                                            e0,
                                            Term::Var(3),
                                            Term::Var(0),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 10. K3.Prod: (A : Prop) -> (l : A) -> (r : A) -> Pair A := fun A l r Q k => k l r
        CombinatorSymbol::K3Prod => {
            let ret_pair_ty = church_pair_ty(2, &e01);
            let k_fn_ty = pi_e(
                KRole::Witness,
                e01.clone(),
                e01.clone(),
                Term::Var(3),
                pi_e(
                    KRole::Value,
                    e01.clone(),
                    e01.clone(),
                    Term::Var(4),
                    Term::Var(2),
                ),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Witness,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(KRole::Value, e1.clone(), e01.clone(), Term::Var(1), ret_pair_ty),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Witness,
                        e0,
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Value,
                            e1,
                            e01.clone(),
                            Term::Var(1),
                            lam_e(
                                KRole::Motive,
                                s1(),
                                e01.clone(),
                                prop(),
                                lam_e(
                                    KRole::Elim,
                                    e01.clone(),
                                    e01,
                                    k_fn_ty,
                                    app(app(Term::Var(0), Term::Var(3)), Term::Var(2)),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 11. K3.Meet: (A : Prop) -> (l : A) -> (r : A) -> (k : A -> A -> A) -> A := fun A l r k => k l r
        CombinatorSymbol::K3Meet => {
            let k_ty = pi_e(
                KRole::Witness,
                e0.clone(),
                e01.clone(),
                Term::Var(2),
                pi_e(KRole::Proof, e1.clone(), e01.clone(), Term::Var(3), Term::Var(4)),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Witness,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(
                            KRole::Proof,
                            e1.clone(),
                            e01.clone(),
                            Term::Var(1),
                            pi_e(KRole::Elim, e01.clone(), e01.clone(), k_ty.clone(), Term::Var(3)),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Witness,
                        e0,
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Proof,
                            e1,
                            e01.clone(),
                            Term::Var(1),
                            lam_e(
                                KRole::Elim,
                                e01.clone(),
                                e01,
                                k_ty,
                                app(app(Term::Var(0), Term::Var(2)), Term::Var(1)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 12. K3.Swap: (A : Prop) -> (pair : Pair A) -> Pair A := fun A pair Q k => pair Q (fun x y => k y x)
        CombinatorSymbol::K3Swap => {
            let in_pair_ty = church_pair_ty(0, &e0);
            let out_pair_ty = church_pair_ty(1, &e0);
            let k_fn_ty = pi_e(
                KRole::Witness,
                e0.clone(),
                e0.clone(),
                Term::Var(2),
                pi_e(KRole::Value, e0.clone(), e0.clone(), Term::Var(3), Term::Var(2)),
            );
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(KRole::Value, e0.clone(), e0.clone(), in_pair_ty.clone(), out_pair_ty),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Value,
                        e0.clone(),
                        e0.clone(),
                        in_pair_ty,
                        lam_e(
                            KRole::Motive,
                            s1(),
                            e0.clone(),
                            prop(),
                            lam_e(
                                KRole::Elim,
                                e0.clone(),
                                e0.clone(),
                                k_fn_ty,
                                app(
                                    app(Term::Var(2), Term::Var(1)),
                                    lam_e(
                                        KRole::Witness,
                                        e0.clone(),
                                        e0.clone(),
                                        Term::Var(3),
                                        lam_e(
                                            KRole::Value,
                                            e0.clone(),
                                            e0,
                                            Term::Var(4),
                                            app(app(Term::Var(2), Term::Var(0)), Term::Var(1)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 13. K4.ContextEq: (A : Prop) -> (Ctx : Prop) -> (ctx_w : Ctx) -> (obs : Ctx -> A) -> A
        CombinatorSymbol::K4ContextEq => {
            let obs_ty = pi_e(
                KRole::Premise,
                s1(),
                e0.clone(),
                Term::Var(1),
                Term::Var(3),
            );
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Premise,
                        s1(),
                        e0.clone(),
                        prop(),
                        pi_e(
                            KRole::Proof,
                            s1(),
                            e0.clone(),
                            Term::Var(0),
                            pi_e(KRole::Value, e0.clone(), e0.clone(), obs_ty.clone(), Term::Var(3)),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Premise,
                        s1(),
                        e0.clone(),
                        prop(),
                        lam_e(
                            KRole::Proof,
                            s1(),
                            e0.clone(),
                            Term::Var(0),
                            lam_e(
                                KRole::Value,
                                e0.clone(),
                                e0,
                                obs_ty,
                                app(Term::Var(0), Term::Var(1)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 14. K4.ExactSummary: (A Macro : Prop) -> (proj : A -> Macro) -> (lift : Macro -> A) -> (x : A) -> A
        CombinatorSymbol::K4ExactSummary => {
            let proj_ty = pi_e(KRole::Value, e0.clone(), e0.clone(), Term::Var(1), Term::Var(1));
            let lift_ty = pi_e(KRole::Value, e0.clone(), e0.clone(), Term::Var(1), Term::Var(3));
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Motive,
                        s1(),
                        e0.clone(),
                        prop(),
                        pi_e(
                            KRole::Value,
                            e0.clone(),
                            e0.clone(),
                            proj_ty.clone(),
                            pi_e(
                                KRole::Elim,
                                e0.clone(),
                                e0.clone(),
                                lift_ty.clone(),
                                pi_e(
                                    KRole::Witness,
                                    e0.clone(),
                                    e0.clone(),
                                    Term::Var(3),
                                    Term::Var(4),
                                ),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Motive,
                        s1(),
                        e0.clone(),
                        prop(),
                        lam_e(
                            KRole::Value,
                            e0.clone(),
                            e0.clone(),
                            proj_ty,
                            lam_e(
                                KRole::Elim,
                                e0.clone(),
                                e0.clone(),
                                lift_ty,
                                lam_e(
                                    KRole::Witness,
                                    e0.clone(),
                                    e0,
                                    Term::Var(3),
                                    app(Term::Var(1), app(Term::Var(2), Term::Var(0))),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 15. K4.FiberPin: (A B : Prop) -> (F : Prop -> A -> Prop) -> (x : A) -> (pin : F B x) -> A
        CombinatorSymbol::K4FiberPin => {
            let f_ty = arrow(prop(), pi_e(KRole::Witness, e0.clone(), s1(), Term::Var(2), prop()));
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Domain,
                        s1(),
                        e0.clone(),
                        prop(),
                        pi_e(
                            KRole::Motive,
                            e0.clone(),
                            e0.clone(),
                            f_ty.clone(),
                            pi_e(
                                KRole::Witness,
                                e0.clone(),
                                e0.clone(),
                                Term::Var(2),
                                pi_e(
                                    KRole::Proof,
                                    e0.clone(),
                                    e0.clone(),
                                    app(app(Term::Var(1), Term::Var(2)), Term::Var(0)),
                                    Term::Var(4),
                                ),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Domain,
                        s1(),
                        e0.clone(),
                        prop(),
                        lam_e(
                            KRole::Motive,
                            e0.clone(),
                            e0.clone(),
                            f_ty,
                            lam_e(
                                KRole::Witness,
                                e0.clone(),
                                e0.clone(),
                                Term::Var(2),
                                lam_e(
                                    KRole::Proof,
                                    e0.clone(),
                                    e0,
                                    app(app(Term::Var(1), Term::Var(2)), Term::Var(0)),
                                    let_in(
                                        app(app(Term::Var(2), Term::Var(3)), Term::Var(1)),
                                        Term::Var(0),
                                        Term::Var(2),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 16. K4.OpSeq: (A : Prop) -> (x : A) -> (f : A -> A) -> (g : A -> A) -> A := fun A x f g => g (f x)
        CombinatorSymbol::K4OpSeq => {
            let f_ty = pi_e(KRole::Value, e0.clone(), e01.clone(), Term::Var(1), Term::Var(2));
            let g_ty = pi_e(
                KRole::Value,
                e01.clone(),
                e01.clone(),
                Term::Var(2),
                Term::Var(3),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Witness,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(
                            KRole::Value,
                            e01.clone(),
                            e01.clone(),
                            f_ty.clone(),
                            pi_e(KRole::Elim, e1.clone(), e01.clone(), g_ty.clone(), Term::Var(3)),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Witness,
                        e0,
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Value,
                            e01.clone(),
                            e01.clone(),
                            f_ty,
                            lam_e(
                                KRole::Elim,
                                e1,
                                e01,
                                g_ty,
                                app(Term::Var(0), app(Term::Var(1), Term::Var(2))),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 17. K5.Lfp: (A : Prop) -> (step : (A -> A) -> A -> A) -> (base : A) -> A
        CombinatorSymbol::K5Lfp => {
            let id_ty = pi_e(KRole::Value, s1(), s1(), Term::Var(0), Term::Var(1));
            let step_cod = pi_e(
                KRole::Witness,
                e0.clone(),
                e0.clone(),
                Term::Var(1),
                Term::Var(2),
            );
            let step_ty = pi_e(KRole::Motive, s1(), e0.clone(), id_ty, step_cod);
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Motive,
                        e0.clone(),
                        e0.clone(),
                        step_ty.clone(),
                        pi_e(
                            KRole::Witness,
                            e0.clone(),
                            e0.clone(),
                            Term::Var(1),
                            Term::Var(2),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Motive,
                        e0.clone(),
                        e0.clone(),
                        step_ty,
                        lam_e(
                            KRole::Witness,
                            e0.clone(),
                            e0.clone(),
                            Term::Var(1),
                            app(
                                app(Term::Var(1), lam(KRole::Value, Term::Var(2), Term::Var(0))),
                                Term::Var(0),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 18. K5.Gfp: (A : Prop) -> (seed : A) -> (coalg : A -> (A -> A) -> A) -> A
        CombinatorSymbol::K5Gfp => {
            let obs_ty = pi_e(KRole::Value, s1(), s1(), Term::Var(2), Term::Var(3));
            let coalg_ty = pi_e(
                KRole::Witness,
                e0.clone(),
                e0.clone(),
                Term::Var(1),
                pi_e(KRole::Value, s1(), e0.clone(), obs_ty, Term::Var(3)),
            );
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Witness,
                        e0.clone(),
                        e0.clone(),
                        Term::Var(0),
                        pi_e(KRole::Motive, e0.clone(), e0.clone(), coalg_ty.clone(), Term::Var(2)),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Witness,
                        e0.clone(),
                        e0.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Motive,
                            e0.clone(),
                            e0.clone(),
                            coalg_ty,
                            app(
                                app(Term::Var(0), Term::Var(1)),
                                lam(KRole::Value, Term::Var(2), Term::Var(0)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 19. K5.Box: (A : Prop) -> (rel_w : A) -> (pred_fn : A -> A -> A) -> (w : A) -> A
        CombinatorSymbol::K5Box => {
            let pred_ty = pi_e(
                KRole::Premise,
                e0.clone(),
                e01.clone(),
                Term::Var(1),
                pi_e(KRole::Witness, e1.clone(), e01.clone(), Term::Var(2), Term::Var(3)),
            );
            (
                2,
                e01.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    pi_e(
                        KRole::Premise,
                        e0.clone(),
                        e01.clone(),
                        Term::Var(0),
                        pi_e(
                            KRole::Motive,
                            e01.clone(),
                            e01.clone(),
                            pred_ty.clone(),
                            pi_e(KRole::Witness, e1.clone(), e01.clone(), Term::Var(2), Term::Var(3)),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e01.clone(),
                    prop(),
                    lam_e(
                        KRole::Premise,
                        e0,
                        e01.clone(),
                        Term::Var(0),
                        lam_e(
                            KRole::Motive,
                            e01.clone(),
                            e01.clone(),
                            pred_ty,
                            lam_e(
                                KRole::Witness,
                                e1,
                                e01,
                                Term::Var(2),
                                app(app(Term::Var(1), Term::Var(2)), Term::Var(0)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 20. K5.Reach: (A : Prop) -> (Inv : A -> Prop) -> (s : A) -> (step : ∀ x, Inv x -> A) -> (h0 : Inv s) -> A
        CombinatorSymbol::K5Reach => {
            let inv_ty = pi_e(KRole::Domain, e0.clone(), s1(), Term::Var(0), prop());
            let step_ty = pi_e(
                KRole::Witness,
                e0.clone(),
                e0.clone(),
                Term::Var(2),
                pi_e(
                    KRole::Proof,
                    e0.clone(),
                    e0.clone(),
                    app(Term::Var(2), Term::Var(0)),
                    Term::Var(4),
                ),
            );
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Motive,
                        e0.clone(),
                        e0.clone(),
                        inv_ty.clone(),
                        pi_e(
                            KRole::Witness,
                            e0.clone(),
                            e0.clone(),
                            Term::Var(1),
                            pi_e(
                                KRole::Premise,
                                e0.clone(),
                                e0.clone(),
                                step_ty.clone(),
                                pi_e(
                                    KRole::Proof,
                                    e0.clone(),
                                    e0.clone(),
                                    app(Term::Var(2), Term::Var(1)),
                                    Term::Var(4),
                                ),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Motive,
                        e0.clone(),
                        e0.clone(),
                        inv_ty,
                        lam_e(
                            KRole::Witness,
                            e0.clone(),
                            e0.clone(),
                            Term::Var(1),
                            lam_e(
                                KRole::Premise,
                                e0.clone(),
                                e0.clone(),
                                step_ty,
                                lam_e(
                                    KRole::Proof,
                                    e0.clone(),
                                    e0.clone(),
                                    app(Term::Var(2), Term::Var(1)),
                                    app(app(Term::Var(1), Term::Var(2)), Term::Var(0)),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 21. K6a.MonitorFW1 (Stratum S2): (A Obs : Prop) -> (prefix_ev : Obs) -> (check_fn : Obs -> A -> A) -> (x : A) -> A
        CombinatorSymbol::K6aMonitorFW1 => {
            let check_ty = pi_e(
                KRole::Premise,
                s1(),
                s2_e0.clone(),
                Term::Var(1),
                pi_e(KRole::Witness, e0.clone(), s2_e0.clone(), Term::Var(3), Term::Var(4)),
            );
            (
                1,
                s2_e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    s2_e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Premise,
                        s1(),
                        s2_e0.clone(),
                        prop(),
                        pi_e(
                            KRole::Proof,
                            s1(),
                            s2_e0.clone(),
                            Term::Var(0),
                            pi_e(
                                KRole::Elim,
                                s2_e0.clone(),
                                s2_e0.clone(),
                                check_ty.clone(),
                                pi_e(
                                    KRole::Witness,
                                    e0.clone(),
                                    s2_e0.clone(),
                                    Term::Var(3),
                                    Term::Var(4),
                                ),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    s2_e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Premise,
                        s1(),
                        s2_e0.clone(),
                        prop(),
                        lam_e(
                            KRole::Proof,
                            s1(),
                            s2_e0.clone(),
                            Term::Var(0),
                            lam_e(
                                KRole::Elim,
                                s2_e0.clone(),
                                s2_e0.clone(),
                                check_ty,
                                lam_e(
                                    KRole::Witness,
                                    e0,
                                    s2_e0,
                                    Term::Var(3),
                                    app(app(Term::Var(1), Term::Var(2)), Term::Var(0)),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 22. K6b.OfferFW2 (Stratum S3): (A V : Prop) -> (orientation : V) -> (body : V -> A) -> A
        CombinatorSymbol::K6bOfferFW2 => {
            let body_ty = pi_e(
                KRole::Any,
                e0.clone(),
                s3_e0.clone(),
                Term::Var(1),
                Term::Var(3),
            );
            (
                1,
                s3_e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    s3_e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Motive,
                        s1(),
                        s3_e0.clone(),
                        prop(),
                        pi_e(
                            KRole::Any,
                            e0.clone(),
                            s3_e0.clone(),
                            Term::Var(0),
                            pi_e(
                                KRole::Elim,
                                s3_e0.clone(),
                                s3_e0.clone(),
                                body_ty.clone(),
                                Term::Var(3),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    s3_e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Motive,
                        s1(),
                        s3_e0.clone(),
                        prop(),
                        lam_e(
                            KRole::Any,
                            e0,
                            s3_e0.clone(),
                            Term::Var(0),
                            lam_e(
                                KRole::Elim,
                                s3_e0.clone(),
                                s3_e0,
                                body_ty,
                                app(Term::Var(0), Term::Var(1)),
                            ),
                        ),
                    ),
                ),
            )
        }

        // 23. K6c.QuoteWall4 (Stratum S1, isolated from U): (A Quoted : Prop) -> (quote_lift : (Quoted -> Quoted) -> A) -> (inner : Quoted -> Quoted) -> A
        CombinatorSymbol::K6cQuoteWall4 => {
            let q_arr_2 = pi(KRole::Value, Term::Var(0), Term::Var(1));
            let q_arr_3 = pi(KRole::Value, Term::Var(1), Term::Var(2));
            let lift_ty = pi_e(KRole::Elim, e0.clone(), e0.clone(), q_arr_2, Term::Var(2));
            (
                1,
                e0.clone(),
                pi_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    pi_e(
                        KRole::Any,
                        s1(),
                        e0.clone(),
                        prop(),
                        pi_e(
                            KRole::Elim,
                            e0.clone(),
                            e0.clone(),
                            lift_ty.clone(),
                            pi_e(
                                KRole::Value,
                                e0.clone(),
                                e0.clone(),
                                q_arr_3.clone(),
                                Term::Var(3),
                            ),
                        ),
                    ),
                ),
                lam_e(
                    KRole::Domain,
                    s1(),
                    e0.clone(),
                    prop(),
                    lam_e(
                        KRole::Any,
                        s1(),
                        e0.clone(),
                        prop(),
                        lam_e(
                            KRole::Elim,
                            e0.clone(),
                            e0.clone(),
                            lift_ty,
                            lam_e(
                                KRole::Value,
                                e0.clone(),
                                e0,
                                q_arr_3,
                                app(Term::Var(1), Term::Var(0)),
                            ),
                        ),
                    ),
                ),
            )
        }
    }
}

pub fn cgg_prelude_decls() -> Vec<DeclInput> {
    let mut decls = Vec::with_capacity(ALL_COMBINATOR_SYMBOLS.len() + 7);
    for &sym in ALL_COMBINATOR_SYMBOLS.iter() {
        let cid = sym.const_id();
        let (eff_params, declared_eff, ty, val) = combinator_decl_spec(sym);
        decls.push(DeclInput::Def {
            id: cid,
            name: String::from(sym.kernel_decl_name()),
            level_params: 0,
            eff_params,
            declared_eff,
            totality: Totality::Total,
            ty,
            val,
            transparent: true,
            level_constraints: vec![],
        });
    }

    let u0 = Level::Param(0);
    let eq_ind = DeclInput::Inductive(InductiveInput {
        id: CONST_EQ,
        name: String::from("CGGEq"),
        level_params: 1,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 2,
        mutual_count: 1,
        ty: pi(
            KRole::Domain,
            Term::Sort(u0.clone()),
            pi(
                KRole::Value,
                Term::Var(0),
                pi(KRole::Value, Term::Var(1), prop()),
            ),
        ),
        ctors: vec![CtorInput {
            id: CONST_EQ_REFL,
            name: String::from("CGGEq.refl"),
            ty: pi(
                KRole::Domain,
                Term::Sort(u0.clone()),
                pi(
                    KRole::Value,
                    Term::Var(0),
                    app(
                        app(
                            app(c(CONST_EQ, vec![u0.clone()]), Term::Var(1)),
                            Term::Var(0),
                        ),
                        Term::Var(0),
                    ),
                ),
            ),
        }],
        rec_id: CONST_EQ_REC,
        rec_name: String::from("CGGEq.rec"),
        level_constraints: vec![],
    });

    // DynObj : Type 0 -> Type 0 -> Type 0 := fun A B => A -> B
    let dyn_obj = DeclInput::Def {
        id: CONST_DYN_OBJ,
        name: String::from("CGGDynObj"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: arrow(type0(), arrow(type0(), type0())),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Domain,
                type0(),
                arrow(Term::Var(1), Term::Var(1)),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // reify_dyn : ∀ (A B : Type 0), (A -> B) -> DynObj A B := fun A B f => f
    let reify_dyn = DeclInput::Def {
        id: CONST_REIFY_DYN,
        name: String::from("reifyDyn"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: pi(
            KRole::Domain,
            type0(),
            pi(
                KRole::Domain,
                type0(),
                arrow(
                    arrow(Term::Var(1), Term::Var(1)),
                    app(app(c(CONST_DYN_OBJ, vec![]), Term::Var(2)), Term::Var(1)),
                ),
            ),
        ),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Domain,
                type0(),
                lam(
                    KRole::Value,
                    arrow(Term::Var(1), Term::Var(1)),
                    Term::Var(0),
                ),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // unfold_dyn : ∀ (A B : Type 0), DynObj A B -> (A -> B) := fun A B o => o
    let unfold_dyn = DeclInput::Def {
        id: CONST_UNFOLD_DYN,
        name: String::from("unfoldDyn"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: pi(
            KRole::Domain,
            type0(),
            pi(
                KRole::Domain,
                type0(),
                arrow(
                    app(app(c(CONST_DYN_OBJ, vec![]), Term::Var(1)), Term::Var(0)),
                    arrow(Term::Var(2), Term::Var(2)),
                ),
            ),
        ),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Domain,
                type0(),
                lam(
                    KRole::Value,
                    app(app(c(CONST_DYN_OBJ, vec![]), Term::Var(1)), Term::Var(0)),
                    Term::Var(0),
                ),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // Rel : Type 0 -> Type 0 := fun A => A -> A -> Prop
    let rel_def = DeclInput::Def {
        id: CONST_REL,
        name: String::from("CGGRel"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: arrow(type0(), type0()),
        val: lam(
            KRole::Domain,
            type0(),
            arrow(Term::Var(0), arrow(Term::Var(1), prop())),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // Closed : ∀ (A : Type 0), Rel A -> (A -> Prop) -> Prop
    let closed_def = DeclInput::Def {
        id: CONST_CLOSED,
        name: String::from("CGGClosed"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: pi(
            KRole::Domain,
            type0(),
            arrow(
                app(c(CONST_REL, vec![]), Term::Var(0)),
                arrow(arrow(Term::Var(1), prop()), prop()),
            ),
        ),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Value,
                app(c(CONST_REL, vec![]), Term::Var(0)),
                lam(
                    KRole::Value,
                    arrow(Term::Var(1), prop()),
                    pi(
                        KRole::Value,
                        Term::Var(2),
                        pi(
                            KRole::Value,
                            Term::Var(3),
                            arrow(
                                app(Term::Var(2), Term::Var(1)),
                                arrow(
                                    app(app(Term::Var(4), Term::Var(2)), Term::Var(1)),
                                    app(Term::Var(4), Term::Var(2)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // Theorem reify_unfold_id : ∀ (A B : Type 0) (f : A -> B), CGGEq.{1} (A -> B) (unfoldDyn A B (reifyDyn A B f)) f
    let fn_ty = arrow(Term::Var(2), Term::Var(2));
    let reify_app = app(
        app(app(c(CONST_REIFY_DYN, vec![]), Term::Var(2)), Term::Var(1)),
        Term::Var(0),
    );
    let unfold_app = app(
        app(app(c(CONST_UNFOLD_DYN, vec![]), Term::Var(2)), Term::Var(1)),
        reify_app,
    );
    let reify_thm_ty = pi(
        KRole::Domain,
        type0(),
        pi(
            KRole::Domain,
            type0(),
            pi(
                KRole::Value,
                arrow(Term::Var(1), Term::Var(1)),
                app(
                    app(
                        app(c(CONST_EQ, vec![Level::one()]), fn_ty),
                        unfold_app,
                    ),
                    Term::Var(0),
                ),
            ),
        ),
    );
    let reify_thm_proof = lam(
        KRole::Domain,
        type0(),
        lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Value,
                arrow(Term::Var(1), Term::Var(1)),
                app(
                    app(c(CONST_EQ_REFL, vec![Level::one()]), arrow(Term::Var(2), Term::Var(2))),
                    Term::Var(0),
                ),
            ),
        ),
    );
    let reify_thm = DeclInput::Thm {
        id: CONST_REIFY_UNFOLD_THM,
        name: String::from("reify_unfold_id"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: reify_thm_ty,
        proof: reify_thm_proof,
        level_constraints: vec![],
    };

    decls.extend([eq_ind, dyn_obj, reify_dyn, unfold_dyn, rel_def, closed_def, reify_thm]);
    decls
}

pub fn build_cgg_kernel_env() -> Result<Env, Diagnostic> {
    let mut env = Env::new();
    let mut budget = KernelBudget::default();
    for decl in cgg_prelude_decls() {
        let label = match &decl {
            DeclInput::Def { id, name, .. }
            | DeclInput::Thm { id, name, .. } => format!("{id}:{name}"),
            DeclInput::Inductive(ind) => format!("{}:{}", ind.id, ind.name),
            DeclInput::Offer { id, name, .. } | DeclInput::Reading { id, name, .. } => {
                format!("{id}:{name}")
            }
        };
        env.add_decl(decl, &mut budget).map_err(|e| {
            Diagnostic::err("E-CGG-KERNEL", format!("daoli-kernel prelude error on {label}: {e:?}"))
        })?;
    }
    Ok(env)
}

fn p_ref(depth: u32) -> Term {
    Term::Var(depth + 1)
}

fn h_ref(depth: u32) -> Term {
    Term::Var(depth)
}

fn child_pair(expr: &CGGExpr) -> (Option<&CGGExpr>, Option<&CGGExpr>) {
    match expr {
        CGGExpr::Seq(a, b)
        | CGGExpr::Meet(a, b)
        | CGGExpr::Prod(a, b)
        | CGGExpr::Implies(a, b) => (Some(a), Some(b)),
        CGGExpr::Guard { pred, base } => (Some(pred), Some(base)),
        CGGExpr::Restrict { domain, body } => (Some(domain), Some(body)),
        CGGExpr::ContPack { rel, class } => (Some(rel), Some(class)),
        CGGExpr::ClosedPack { rel, pred }
        | CGGExpr::BoxModal { rel, pred }
        | CGGExpr::DiaModal { rel, pred } => (Some(rel), Some(pred)),
        CGGExpr::Forall { dom, body, .. }
        | CGGExpr::Exists { dom, body, .. }
        | CGGExpr::TelescopePack { dom, body, .. } => (Some(dom), Some(body)),
        CGGExpr::MetaBundle { left, right, .. } | CGGExpr::UnmappedFrame { left, right } => {
            (Some(left), Some(right))
        }
        CGGExpr::ValenceAct { verb, target, .. } => (Some(verb), Some(target)),
        CGGExpr::ClockGate { obs, switch, .. } => (Some(obs), Some(switch)),
        CGGExpr::DistCross {
            subjects,
            predicates,
        } => (subjects.first(), predicates.first()),
        CGGExpr::SenseApp { args, .. } => (args.first(), args.get(1)),
        CGGExpr::RoleApp { fn_expr, arg, .. } => (Some(fn_expr), Some(arg)),
        CGGExpr::Converse(x)
        | CGGExpr::Mutual(x)
        | CGGExpr::DomProj(x)
        | CGGExpr::CodProj(x)
        | CGGExpr::Bearer(x)
        | CGGExpr::ClassPack(x)
        | CGGExpr::Reify(x)
        | CGGExpr::Unfold(x)
        | CGGExpr::Reach(x)
        | CGGExpr::Lfp(x)
        | CGGExpr::Gfp(x)
        | CGGExpr::Not(x)
        | CGGExpr::InfOften(x) => (Some(x), None),
        CGGExpr::QuotPack { inner, .. }
        | CGGExpr::Redup { inner, .. }
        | CGGExpr::AtCtx { inner, .. }
        | CGGExpr::Monitor { inner, .. }
        | CGGExpr::CatalyticStride { inner, .. }
        | CGGExpr::FreshRead { inner, .. }
        | CGGExpr::StaleRead { inner, .. }
        | CGGExpr::WitnessTag { inner, .. }
        | CGGExpr::LiveHandle { inner, .. }
        | CGGExpr::FrozenSymbol { inner, .. }
        | CGGExpr::FiberCast { inner, .. }
        | CGGExpr::TimeMark { inner, .. } => (Some(inner), None),
        CGGExpr::MetaLift { body, .. } | CGGExpr::QuoteGate { body, .. } => (Some(body), None),
        CGGExpr::RolePred { role } => (Some(role), None),
        CGGExpr::Var(_)
        | CGGExpr::Root { .. }
        | CGGExpr::OfferNode { .. }
        | CGGExpr::SelfCompleteClaim { .. }
        | CGGExpr::EternalCertClaim { .. }
        | CGGExpr::UnmappedYet { .. }
        | CGGExpr::IdiomDrift { .. }
        | CGGExpr::UnsplitDangClaim { .. }
        | CGGExpr::UnsplitChangClaim { .. } => (None, None),
    }
}

fn id_fn(dom: Term, eff: &TaintEffect) -> Term {
    lam_e(KRole::Value, eff.clone(), eff.clone(), dom, Term::Var(0))
}

fn mk_church_pair(p: Term, l: Term, e_l: &TaintEffect, r: Term, e_r: &TaintEffect) -> Term {
    app(
        app(
            app(
                c_eff(CombinatorSymbol::K3Prod.const_id(), vec![e_l.clone(), e_r.clone()]),
                p,
            ),
            l,
        ),
        r,
    )
}

fn lower_expr_proof(expr: &CGGExpr, depth: u32) -> (Term, TaintEffect) {
    if depth >= 64 {
        return (h_ref(depth), s1());
    }
    let sym = expr.combinator_symbol();
    let cid = sym.const_id();
    let p_cur = p_ref(depth);
    let h_cur = h_ref(depth);

    match sym {
        CombinatorSymbol::CoreRoot => {
            let eff = match expr {
                CGGExpr::Root { taint, .. } => taint.to_kernel(),
                _ => s1(),
            };
            let term = app(app(c_eff(cid, vec![eff.clone()]), p_cur), h_cur);
            (term, eff)
        }

        CombinatorSymbol::K1Pi => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = match c2 {
                Some(e) => lower_expr_proof(e, depth + 1),
                None => (h_ref(depth + 1), s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let b_lam = lam_e(KRole::Domain, e1.clone(), e_tot.clone(), p_cur.clone(), p2);
            let term = app(app(app(c_eff(cid, vec![e1, e2]), p_cur), p1), b_lam);
            (term, e_tot)
        }

        CombinatorSymbol::K1Lam => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = match c2 {
                Some(e) => lower_expr_proof(e, depth + 1),
                None => (h_ref(depth + 1), s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let inner_arr = pi_e(KRole::Value, s1(), e1.clone(), p_cur.clone(), p_ref(depth + 1));
            let r_body = if c2.is_some() {
                let_in(
                    p_ref(depth + 1),
                    p2,
                    app(Term::Var(1), h_ref(depth + 2)),
                )
            } else {
                app(Term::Var(0), h_ref(depth + 1))
            };
            let r_lam = lam_e(KRole::Value, e1.clone(), e_tot.clone(), inner_arr, r_body);
            let term = app(app(app(c_eff(cid, vec![e1, e2]), p_cur), p1), r_lam);
            (term, e_tot)
        }

        CombinatorSymbol::K1App => match expr {
            CGGExpr::RoleApp { role, fn_expr, arg } => {
                let (a_proof, e_a) = lower_expr_proof(arg, depth);
                let (f_proof, e_f) = lower_expr_proof(fn_expr, depth + 1);
                let e_tot = join_eff(&e_f, &e_a);
                let f_lam = lam_e(
                    role.to_kernel(),
                    e_a.clone(),
                    e_tot.clone(),
                    p_cur.clone(),
                    f_proof,
                );
                let term = app(app(app(c_eff(cid, vec![e_f, e_a]), p_cur), f_lam), a_proof);
                (term, e_tot)
            }
            CGGExpr::Implies(a, b) | CGGExpr::ValenceAct { verb: a, target: b, .. } => {
                let (p_a, e_a) = lower_expr_proof(a, depth);
                let (p_b, e_b) = lower_expr_proof(b, depth + 1);
                let e_tot = join_eff(&e_b, &e_a);
                let f_lam = lam_e(KRole::Premise, e_a.clone(), e_tot.clone(), p_cur.clone(), p_b);
                let term = app(app(app(c_eff(cid, vec![e_b, e_a]), p_cur), f_lam), p_a);
                (term, e_tot)
            }
            CGGExpr::SenseApp { args, .. } if args.len() >= 2 => {
                let (p_a, e_a) = lower_expr_proof(&args[0], depth);
                let (p_b, e_b) = lower_expr_proof(&args[1], depth + 1);
                let e_tot = join_eff(&e_b, &e_a);
                let f_lam = lam_e(KRole::Premise, e_a.clone(), e_tot.clone(), p_cur.clone(), p_b);
                let term = app(app(app(c_eff(cid, vec![e_b, e_a]), p_cur), f_lam), p_a);
                (term, e_tot)
            }
            CGGExpr::RolePred { role } => {
                let (p1, e1) = lower_expr_proof(role, depth);
                let e_s3 = join_eff(&Taint::s3_offer(0).to_kernel(), &e1);
                let f_lam = id_fn(p_cur.clone(), &e_s3);
                let term = app(
                    app(app(c_eff(cid, vec![s1(), e_s3.clone()]), p_cur), f_lam),
                    p1,
                );
                (term, e_s3)
            }
            _ => {
                let (c1, _) = child_pair(expr);
                let (p1, e1) = match c1 {
                    Some(e) => lower_expr_proof(e, depth),
                    None => (h_cur, s1()),
                };
                let f_lam = id_fn(p_cur.clone(), &e1);
                let term = app(
                    app(app(c_eff(cid, vec![s1(), e1.clone()]), p_cur), f_lam),
                    p1,
                );
                (term, e1)
            }
        },

        CombinatorSymbol::K1Let => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = match c2 {
                Some(e) => lower_expr_proof(e, depth + 2),
                None => (Term::Var(0), s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let f_lam = lam_e(
                KRole::Value,
                e1.clone(),
                e_tot.clone(),
                p_cur.clone(),
                lam_e(
                    KRole::Value,
                    e1.clone(),
                    e_tot.clone(),
                    p_ref(depth + 1),
                    if c2.is_some() { p2 } else { Term::Var(0) },
                ),
            );
            let term = app(app(app(c_eff(cid, vec![e1, e2]), p_cur), p1), f_lam);
            (term, e_tot)
        }

        CombinatorSymbol::K2SigmaRefine => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let s_pred = lam_e(KRole::Domain, e1.clone(), s1(), p_cur.clone(), p_ref(depth + 1));
            let term = app(
                app(
                    app(
                        app(c_eff(cid, vec![e1.clone(), e1.clone()]), p_cur),
                        s_pred,
                    ),
                    p1.clone(),
                ),
                p1,
            );
            (term, e1)
        }

        CombinatorSymbol::K2Restrict => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = match c2 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let r_pred = lam_e(KRole::Domain, e1.clone(), s1(), p_cur.clone(), p_ref(depth + 1));
            let term = app(
                app(
                    app(
                        app(app(c_eff(cid, vec![e1.clone(), e2]), p_cur), r_pred),
                        p1.clone(),
                    ),
                    p2,
                ),
                p1,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K2ProjDom => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let pair = mk_church_pair(p_cur.clone(), p1, &e1, h_cur, &s1());
            let term = app(app(c_eff(cid, vec![e1.clone()]), p_cur), pair);
            (term, e1)
        }

        CombinatorSymbol::K2ProjCod => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let pair = mk_church_pair(p_cur.clone(), h_cur, &s1(), p1, &e1);
            let post = id_fn(p_cur.clone(), &e1);
            let term = app(app(app(c_eff(cid, vec![e1.clone()]), p_cur), pair), post);
            (term, e1)
        }

        CombinatorSymbol::K3Prod => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = match c2 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let pair = mk_church_pair(p_cur.clone(), p1, &e1, p2, &e2);
            let term = app(
                app(
                    c_eff(CombinatorSymbol::K2ProjDom.const_id(), vec![e_tot.clone()]),
                    p_cur,
                ),
                pair,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K3Meet => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = match c2 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let k_fn = lam_e(
                KRole::Witness,
                e1.clone(),
                e_tot.clone(),
                p_cur.clone(),
                lam_e(
                    KRole::Proof,
                    e2.clone(),
                    e_tot.clone(),
                    p_ref(depth + 1),
                    Term::Var(0),
                ),
            );
            let term = app(
                app(app(app(c_eff(cid, vec![e1, e2]), p_cur), p1), p2),
                k_fn,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K3Swap => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let pair = mk_church_pair(p_cur.clone(), p1, &e1, h_cur, &s1());
            let swapped = app(app(c_eff(cid, vec![e1.clone()]), p_cur.clone()), pair);
            let post = id_fn(p_cur.clone(), &e1);
            let term = app(
                app(
                    app(
                        c_eff(CombinatorSymbol::K2ProjCod.const_id(), vec![e1.clone()]),
                        p_cur,
                    ),
                    swapped,
                ),
                post,
            );
            (term, e1)
        }

        CombinatorSymbol::K4ContextEq => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth + 1),
                None => (h_ref(depth + 1), s1()),
            };
            let eff = match expr {
                CGGExpr::StaleRead { .. } => join_eff(&s2_clean(), &e1),
                _ => e1,
            };
            let obs = lam_e(KRole::Premise, s1(), eff.clone(), p_cur.clone(), p1);
            let term = app(
                app(
                    app(app(c_eff(cid, vec![eff.clone()]), p_cur.clone()), p_cur),
                    h_cur,
                ),
                obs,
            );
            (term, eff)
        }

        CombinatorSymbol::K4ExactSummary => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let (p2_opt, e2) = match c2 {
                Some(e) => {
                    let (p2, e2) = lower_expr_proof(e, depth + 1);
                    (Some(p2), e2)
                }
                None => (None, s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let proj = id_fn(p_cur.clone(), &e_tot);
            let lift_body = match p2_opt {
                Some(p2) => let_in(p_ref(depth + 1), p2, Term::Var(1)),
                None => Term::Var(0),
            };
            let lift = lam_e(
                KRole::Value,
                e_tot.clone(),
                e_tot.clone(),
                p_cur.clone(),
                lift_body,
            );
            let term = app(
                app(
                    app(
                        app(
                            app(c_eff(cid, vec![e_tot.clone()]), p_cur.clone()),
                            p_cur,
                        ),
                        proj,
                    ),
                    lift,
                ),
                p1,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K4FiberPin => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2_opt, e2) = match c2 {
                Some(e) => {
                    let (p2, e2) = lower_expr_proof(e, depth);
                    (Some(p2), e2)
                }
                None => (None, s1()),
            };
            let base_eff = match expr {
                CGGExpr::TimeMark {
                    atom: TimeAtom::Ji,
                    ..
                } => s2_clean(),
                _ => s1(),
            };
            let e_tot = join_eff(&base_eff, &join_eff(&e1, &e2));
            let f_pred = lam(
                KRole::Domain,
                prop(),
                lam_e(KRole::Witness, e_tot.clone(), s1(), p_ref(depth + 1), p_ref(depth + 2)),
            );
            let pin = p2_opt.unwrap_or_else(|| p1.clone());
            let term = app(
                app(
                    app(
                        app(
                            app(c_eff(cid, vec![e_tot.clone()]), p_cur.clone()),
                            p_cur,
                        ),
                        f_pred,
                    ),
                    p1,
                ),
                pin,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K4OpSeq => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let (p2_opt, e2) = match c2 {
                Some(e) => {
                    let (p2, e2) = lower_expr_proof(e, depth + 1);
                    (Some(p2), e2)
                }
                None => (None, s1()),
            };
            let e_tot = join_eff(&e1, &e2);
            let f_lam = id_fn(p_cur.clone(), &e1);
            let g_body = p2_opt.unwrap_or(Term::Var(0));
            let g_lam = lam_e(KRole::Value, e_tot.clone(), e_tot.clone(), p_cur.clone(), g_body);
            let term = app(
                app(
                    app(app(c_eff(cid, vec![e1, e2]), p_cur), p1),
                    f_lam,
                ),
                g_lam,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K5Lfp => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let id_ty = pi(KRole::Value, p_cur.clone(), p_ref(depth + 1));
            let step = lam_e(
                KRole::Motive,
                s1(),
                e1.clone(),
                id_ty,
                lam_e(
                    KRole::Witness,
                    e1.clone(),
                    e1.clone(),
                    p_ref(depth + 1),
                    let_in(
                        p_ref(depth + 2),
                        app(Term::Var(1), h_ref(depth + 2)),
                        Term::Var(1),
                    ),
                ),
            );
            let term = app(app(app(c_eff(cid, vec![e1.clone()]), p_cur), step), p1);
            (term, e1)
        }

        CombinatorSymbol::K5Gfp => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let obs_ty = pi(KRole::Value, p_ref(depth + 1), p_ref(depth + 2));
            let coalg = lam_e(
                KRole::Witness,
                e1.clone(),
                e1.clone(),
                p_cur.clone(),
                lam_e(
                    KRole::Value,
                    s1(),
                    e1.clone(),
                    obs_ty,
                    let_in(
                        p_ref(depth + 2),
                        app(Term::Var(0), h_ref(depth + 2)),
                        Term::Var(2),
                    ),
                ),
            );
            let term = app(app(app(c_eff(cid, vec![e1.clone()]), p_cur), p1), coalg);
            (term, e1)
        }

        CombinatorSymbol::K5Box => {
            let (c1, c2) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let (p2, e2) = if let CGGExpr::ClockGate { fail, .. } = expr {
                let (p_fail, e_fail) = lower_expr_proof(fail, depth);
                let (p2_inner, e2_inner) = lower_expr_proof(c2.unwrap_or(fail), depth + 1);
                (let_in(p_cur.clone(), p_fail, p2_inner), join_eff(&e2_inner, &e_fail))
            } else {
                match c2 {
                    Some(e) => lower_expr_proof(e, depth),
                    None => (h_cur, s1()),
                }
            };
            let e_tot = join_eff(&e1, &e2);
            let pred_fn = lam_e(
                KRole::Premise,
                e1.clone(),
                e_tot.clone(),
                p_cur.clone(),
                lam_e(
                    KRole::Witness,
                    e2.clone(),
                    e_tot.clone(),
                    p_ref(depth + 1),
                    Term::Var(0),
                ),
            );
            let term = app(
                app(app(app(c_eff(cid, vec![e1, e2]), p_cur), p1), pred_fn),
                p2,
            );
            (term, e_tot)
        }

        CombinatorSymbol::K5Reach => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let inv = lam_e(KRole::Motive, e1.clone(), s1(), p_cur.clone(), p_ref(depth + 1));
            let step = lam_e(
                KRole::Witness,
                e1.clone(),
                e1.clone(),
                p_cur.clone(),
                lam_e(
                    KRole::Proof,
                    e1.clone(),
                    e1.clone(),
                    p_ref(depth + 1),
                    Term::Var(1),
                ),
            );
            let term = app(
                app(
                    app(
                        app(app(c_eff(cid, vec![e1.clone()]), p_cur), inv),
                        p1.clone(),
                    ),
                    step,
                ),
                p1,
            );
            (term, e1)
        }

        CombinatorSymbol::K6aMonitorFW1 => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur.clone(), s1()),
            };
            let s2_tot = join_eff(&s2_clean(), &e1);
            let check_fn = lam_e(
                KRole::Premise,
                s1(),
                s2_tot.clone(),
                p_cur.clone(),
                lam_e(
                    KRole::Witness,
                    e1.clone(),
                    s2_tot.clone(),
                    p_ref(depth + 1),
                    Term::Var(0),
                ),
            );
            let term = app(
                app(
                    app(
                        app(app(c_eff(cid, vec![e1]), p_cur.clone()), p_cur),
                        h_cur,
                    ),
                    check_fn,
                ),
                p1,
            );
            (term, s2_tot)
        }

        CombinatorSymbol::K6bOfferFW2 => {
            if let CGGExpr::SenseApp {
                sense: SenseTag::DuDeclHead,
                ..
            } = expr
            {
                return (
                    app(app(c_eff(cid, vec![TaintEffect::reading_u()]), p_cur), h_cur),
                    TaintEffect::reading_u(),
                );
            }
            let offer_id = match expr {
                CGGExpr::OfferNode { id, .. } => *id,
                _ => 0,
            };
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth),
                None => (h_cur, s1()),
            };
            let s3_tot = join_eff(&Taint::s3_offer(offer_id).to_kernel(), &e1);
            let body_fn = lam_e(
                KRole::Any,
                s3_tot.clone(),
                s3_tot.clone(),
                p_cur.clone(),
                Term::Var(0),
            );
            let term = app(
                app(
                    app(
                        app(c_eff(cid, vec![s3_tot.clone()]), p_cur.clone()),
                        p_cur,
                    ),
                    p1,
                ),
                body_fn,
            );
            (term, s3_tot)
        }

        CombinatorSymbol::K6cQuoteWall4 => {
            let (c1, _) = child_pair(expr);
            let (p1, e1) = match c1 {
                Some(e) => lower_expr_proof(e, depth + 1),
                None => (h_ref(depth + 1), s1()),
            };
            let q_arr = pi(KRole::Value, p_cur.clone(), p_ref(depth + 1));
            let lift_body = let_in(
                p_ref(depth + 1),
                p1,
                app(Term::Var(1), h_ref(depth + 2)),
            );
            let quote_lift = lam_e(KRole::Elim, s1(), e1.clone(), q_arr, lift_body);
            let inner = id_fn(p_cur.clone(), &s1());
            let term = app(
                app(
                    app(
                        app(c_eff(cid, vec![e1.clone()]), p_cur.clone()),
                        p_cur,
                    ),
                    quote_lift,
                ),
                inner,
            );
            (term, e1)
        }
    }
}

/// Record the lossless `RoleSlot` `11 ↔ 8` retraction trace for every `RoleApp` in `expr`.
pub fn collect_role_retraction_trace(expr: &CGGExpr) -> Vec<(RoleSlot, KRole, RoleSubTag)> {
    let mut out = Vec::new();
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        if let CGGExpr::RoleApp { role, .. } = node {
            out.push((*role, role.to_kernel(), role.sub_tag()));
        }
        let (c1, c2) = child_pair(node);
        if let Some(right) = c2 {
            stack.push(right);
        }
        if let Some(left) = c1 {
            stack.push(left);
        }
    }
    out
}

/// Lower a CGG expression to a `daoli-kernel` `Term` using named `ConstId 1..=23` combinators
/// and retracted 8-slot `RoleSlot` binders, preserving taint stratum/offers:
/// `fun (P : Prop) (h : P) => <const_id_proof>` with `capture_eff = report.taint`.
pub fn expr_to_ucic_term(expr: &CGGExpr) -> Term {
    let report = checker::check(expr);
    let (proof_body, lowered_eff) = lower_expr_proof(expr, 0);
    let k_eff = join_eff(&report.taint.to_kernel(), &lowered_eff);
    Term::Lam {
        role: KRole::Domain,
        dom_eff: s1(),
        capture_eff: k_eff.clone(),
        dom: Box::new(prop()),
        body: Box::new(Term::Lam {
            role: KRole::Witness,
            dom_eff: s1(),
            capture_eff: k_eff,
            dom: Box::new(Term::Var(0)),
            body: Box::new(proof_body),
        }),
    }
}

pub struct KernelBundleOutput {
    pub report: CheckReport,
    pub dcert_bytes: Vec<u8>,
    pub sha256_hex: String,
    pub steps_used: u64,
    pub lean4_source: String,
}

impl KernelBundleOutput {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("ok", Value::Bool(true)),
            ("report", self.report.to_json()),
            ("dcert_len", Value::number(self.dcert_bytes.len())),
            ("sha256", Value::from(self.sha256_hex.as_str())),
            ("steps_used", Value::u64_num(self.steps_used)),
            ("lean4_source", Value::from(self.lean4_source.as_str())),
        ])
    }
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

/// Compile, type-check, emit `"DCERT\x01"`, verify against independent goal bundle
/// in `daoli-kernel`, and export checked Lean 4 source.
pub fn compile_and_verify_kernel(expr: &CGGExpr) -> Result<KernelBundleOutput, Diagnostic> {
    let report = checker::check(expr);
    if !report.ok {
        return Err(report
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| Diagnostic::err("E-CGG-ILL-TYPED", "Check failed")));
    }

    // Verify taint safety against daoli-kernel rules before lowering:
    report.taint.forbid_reading_u()?;
    let k_eff = report.taint.to_kernel();
    if k_eff.stratum == KStratum::U {
        return Err(Diagnostic::err("E-CGG-FW2-TAINT", "Reading [U] cannot enter logical kernel"));
    }

    let mut decls = cgg_prelude_decls();
    let witness_ty = Term::Pi {
        role: KRole::Domain,
        dom_eff: s1(),
        latent_eff: k_eff.clone(),
        dom: Box::new(prop()),
        cod: Box::new(Term::Pi {
            role: KRole::Witness,
            dom_eff: s1(),
            latent_eff: k_eff.clone(),
            dom: Box::new(Term::Var(0)),
            cod: Box::new(Term::Var(1)),
        }),
    };
    let witness_val = expr_to_ucic_term(expr);

    // Note: `Thm` in `daoli-kernel` requires its type to have `Sort 0` (`Prop`),
    // and `(x : Prop) -> Prop` has sort `IMax 1 0 = 0` (`Sort 0`), so it is a valid `Prop`!
    // Wait: `S1` clean expressions certify at `declared_eff = s1()`, while `S2`/`S3` expressions
    // certify at their exact `k_eff` bound.
    let declared_eff = Taint::clean_s1().join(&report.taint).to_kernel();
    let witness_decl = DeclInput::Thm {
        id: CONST_COMPILED_WITNESS,
        name: String::from("cgg_compiled_witness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: declared_eff.clone(),
        totality: Totality::Total,
        ty: witness_ty.clone(),
        proof: witness_val,
        level_constraints: vec![],
    };

    let goal_placeholder = DeclInput::Thm {
        id: CONST_COMPILED_WITNESS,
        name: String::from("cgg_compiled_witness"),
        level_params: 0,
        eff_params: 0,
        declared_eff,
        totality: Totality::Total,
        ty: witness_ty,
        proof: prop(), // ignored in goal bundle
        level_constraints: vec![],
    };

    let mut goal_decls = decls.clone();
    goal_decls.push(goal_placeholder);
    decls.push(witness_decl);

    let mut budget = KernelBudget::default();
    let cert_bytes = encode_dcert(
        &CertBundle {
            root_id: CONST_COMPILED_WITNESS,
            decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode_dcert failed: {e:?}")))?;

    let goal_bytes = encode_dcert(
        &CertBundle {
            root_id: CONST_COMPILED_WITNESS,
            decls: goal_decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode goal failed: {e:?}")))?;

    let (verified, env) = verify_dcert_against_goal_bundle(&cert_bytes, &goal_bytes, &mut budget)
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("kernel verification failed: {e:?}")))?;

    let lean4_source = export_env_to_lean4(&env, CONST_REIFY_UNFOLD_THM).map_err(|e| {
        Diagnostic::err("E-CGG-KERNEL", format!("export_env_to_lean4 failed: {e:?}"))
    })?;

    Ok(KernelBundleOutput {
        report,
        dcert_bytes: cert_bytes,
        sha256_hex: hex_bytes(&verified.sha256),
        steps_used: verified.steps_used,
        lean4_source,
    })
}
