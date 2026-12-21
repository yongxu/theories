//! Zero-axiom ordered-field proofs for `DSRat` (`CID 185, 187..194`), installed
//! at the tail of `install_wen4_prelude_v2`.

use alloc::{vec, vec::Vec};
use daoli_kernel_v2::{DeclInputV2, Env, KernelBudget, Level, LocalEntry, RoleSlot, Term};

use crate::diff_expr::{prove_term_semiring_eq, prove_term_semiring_eq_keep_var_den};
use crate::error::Wen4ElabError;
use crate::prelude::{
    apps, bool_ty, dsrat, dsrat_eq_ty, dsrat_lt_ty, eq_ty, le_ty, lt_ty, nat, not_ty, or_ty,
    pure_thm, push_decl, succ, zero, CID_ADD, CID_ADD_SUCC_LEFT, CID_BFALSE, CID_BOOL_REC,
    CID_BTRUE, CID_DNAT_EQ_OF_ADD_RIGHT, CID_DNAT_EQ_OF_MUL_SUCC, CID_DNAT_LE_ANTISYMM,
    CID_DNAT_LE_EXISTS_ADD, CID_DNAT_LT_BOOL, CID_DNAT_LT_BOOL_FALSE, CID_DNAT_LT_BOOL_TRUE,
    CID_DSRAT_EQ_CONGR_MUL, CID_DSRAT_EQ_OF_MUL_NONZERO, CID_DSRAT_EQ_REFL, CID_DSRAT_EQ_SYMM,
    CID_DSRAT_EQ_TRANS, CID_DSRAT_LT_NE_ZERO, CID_DSRAT_MUL_INV, CID_DSRAT_NEG_LT_NE_ZERO,
    CID_DSRAT_NONZERO_MUL, CID_DSUB_ADD_CANCEL, CID_EQ_CONGR_ARG, CID_EQ_REC, CID_EQ_SYMM,
    CID_EQ_TRANS, CID_EXISTS, CID_EXISTS_REC, CID_FALSE, CID_FALSE_REC, CID_INT, CID_INT_MK,
    CID_INT_MUL, CID_INT_NEG_PART, CID_INT_OF_NAT, CID_INT_POS, CID_INT_REC, CID_LE_DEC,
    CID_LT_IRREFL, CID_MUL, CID_MUL_ASSOC, CID_MUL_COMM, CID_NAT_CONGR2, CID_OR_REC, CID_PRED,
    CID_SRAT_DEN_PRED, CID_SRAT_DEN_VAL, CID_SRAT_INV, CID_SRAT_MK, CID_SRAT_MUL, CID_SRAT_NUM,
    CID_SRAT_OF_NAT, CID_SRAT_REC, CID_SUB,
};

#[inline]
fn sh_t(t: &Term, delta: u32) -> Term {
    t.shift(delta, 0, &mut KernelBudget::default()).expect("shift")
}

#[inline]
fn add(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_ADD), vec![a, b])
}

#[inline]
fn mul(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_MUL), vec![a, b])
}

#[inline]
fn sub(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_SUB), vec![a, b])
}

#[inline]
fn pred_n(a: Term) -> Term {
    Term::app(Term::const_simple(CID_PRED), a)
}

#[inline]
fn eq_nat(l: Term, r: Term) -> Term {
    eq_ty(Level::one(), nat(), l, r)
}

#[inline]
fn eq_bool(l: Term, r: Term) -> Term {
    eq_ty(Level::one(), bool_ty(), l, r)
}

#[inline]
fn symm_nat(x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
        vec![nat(), x, y, h],
    )
}

#[inline]
fn trans_nat(x: Term, y: Term, z: Term, h1: Term, h2: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
        vec![nat(), x, y, z, h1, h2],
    )
}

#[inline]
fn congr_nat(f: Term, x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
        vec![nat(), nat(), f, x, y, h],
    )
}

#[inline]
fn transport_eq0(
    ty: Term,
    from: Term,
    motive: Term,
    pf: Term,
    to: Term,
    h_eq: Term,
) -> Term {
    apps(
        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
        vec![ty, from, motive, pf, to, h_eq],
    )
}

#[inline]
fn q_of(p: Term, n: Term, dp: Term) -> Term {
    apps(
        Term::const_simple(CID_SRAT_MK),
        vec![apps(Term::const_simple(CID_INT_MK), vec![p, n]), dp],
    )
}

#[inline]
fn srat_zero() -> Term {
    Term::app(Term::const_simple(CID_SRAT_OF_NAT), zero())
}

#[inline]
fn srat_one() -> Term {
    Term::app(Term::const_simple(CID_SRAT_OF_NAT), succ(zero()))
}

#[inline]
fn den_v(q: Term) -> Term {
    Term::app(Term::const_simple(CID_SRAT_DEN_VAL), q)
}

#[inline]
fn s_pos(q: Term) -> Term {
    Term::app(
        Term::const_simple(CID_INT_POS),
        Term::app(Term::const_simple(CID_SRAT_NUM), q),
    )
}

#[inline]
fn s_neg(q: Term) -> Term {
    Term::app(
        Term::const_simple(CID_INT_NEG_PART),
        Term::app(Term::const_simple(CID_SRAT_NUM), q),
    )
}

#[inline]
fn srat_eq_lhs(a: Term, b: Term) -> Term {
    add(
        Term::app(
            Term::const_simple(CID_INT_POS),
            apps(
                Term::const_simple(CID_INT_MUL),
                vec![
                    Term::app(Term::const_simple(CID_SRAT_NUM), a.clone()),
                    Term::app(Term::const_simple(CID_INT_OF_NAT), den_v(b.clone())),
                ],
            ),
        ),
        Term::app(
            Term::const_simple(CID_INT_NEG_PART),
            apps(
                Term::const_simple(CID_INT_MUL),
                vec![
                    Term::app(Term::const_simple(CID_SRAT_NUM), b),
                    Term::app(Term::const_simple(CID_INT_OF_NAT), den_v(a)),
                ],
            ),
        ),
    )
}

#[inline]
fn srat_eq_rhs(a: Term, b: Term) -> Term {
    srat_eq_lhs(b, a)
}

fn prove_nat_poly(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: Term,
    rhs: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    prove_term_semiring_eq(env, ctx, &lhs, &rhs, budget)?.ok_or_else(|| {
        Wen4ElabError::new("E-WEN4-PRELUDE", "prelude srat semiring equality failed")
    })
}

fn prove_nat_poly_den(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: Term,
    rhs: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    prove_term_semiring_eq_keep_var_den(env, ctx, &lhs, &rhs, budget)?.ok_or_else(|| {
        Wen4ElabError::new("E-WEN4-PRELUDE", "prelude srat semiring equality failed (den)")
    })
}

fn dsrat_eq_of_parts(
    a: &Term,
    b: &Term,
    eq_pos: Term,
    eq_neg: Term,
    eq_den: Term,
) -> Term {
    let congr2_add = |l1: Term, r1: Term, l2: Term, r2: Term, h1: Term, h2: Term| {
        apps(
            Term::const_simple(CID_NAT_CONGR2),
            vec![Term::const_simple(CID_ADD), l1, r1, l2, r2, h1, h2],
        )
    };
    let congr2_mul = |l1: Term, r1: Term, l2: Term, r2: Term, h1: Term, h2: Term| {
        apps(
            Term::const_simple(CID_NAT_CONGR2),
            vec![Term::const_simple(CID_MUL), l1, r1, l2, r2, h1, h2],
        )
    };
    let pa = s_pos(a.clone());
    let na = s_neg(a.clone());
    let da = den_v(a.clone());
    let pb = s_pos(b.clone());
    let nb = s_neg(b.clone());
    let db = den_v(b.clone());
    let eq_den_ba = symm_nat(da.clone(), db.clone(), eq_den.clone());
    let eq_pos_ba = symm_nat(pa.clone(), pb.clone(), eq_pos.clone());
    let eq_neg_ba = symm_nat(na.clone(), nb.clone(), eq_neg.clone());

    let p_l1 = congr2_mul(pa.clone(), pb.clone(), db.clone(), da.clone(), eq_pos, eq_den_ba);
    let p_l2 = congr_nat(
        Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), zero())),
        na.clone(),
        nb.clone(),
        eq_neg,
    );
    let p_left = congr2_add(
        mul(pa.clone(), db.clone()),
        mul(pb.clone(), da.clone()),
        mul(na.clone(), zero()),
        mul(nb.clone(), zero()),
        p_l1,
        p_l2,
    );

    let p_r1 = congr_nat(
        Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), zero())),
        pb.clone(),
        pa.clone(),
        eq_pos_ba,
    );
    let p_r2 = congr2_mul(nb.clone(), na.clone(), da.clone(), db.clone(), eq_neg_ba, eq_den);
    let p_right = congr2_add(
        mul(pb.clone(), zero()),
        mul(pa.clone(), zero()),
        mul(nb.clone(), da.clone()),
        mul(na.clone(), db.clone()),
        p_r1,
        p_r2,
    );

    congr2_add(
        add(mul(pa.clone(), db.clone()), mul(na.clone(), zero())),
        add(mul(pb.clone(), da.clone()), mul(nb.clone(), zero())),
        add(mul(pb, zero()), mul(nb, da)),
        add(mul(pa, zero()), mul(na, db)),
        p_left,
        p_right,
    )
}

fn srat_eq_lhs_explicit(a: &Term, db: Term, b: &Term, da: Term) -> Term {
    add(
        Term::app(
            Term::const_simple(CID_INT_POS),
            apps(
                Term::const_simple(CID_INT_MUL),
                vec![
                    Term::app(Term::const_simple(CID_SRAT_NUM), a.clone()),
                    Term::app(Term::const_simple(CID_INT_OF_NAT), db),
                ],
            ),
        ),
        Term::app(
            Term::const_simple(CID_INT_NEG_PART),
            apps(
                Term::const_simple(CID_INT_MUL),
                vec![
                    Term::app(Term::const_simple(CID_SRAT_NUM), b.clone()),
                    Term::app(Term::const_simple(CID_INT_OF_NAT), da),
                ],
            ),
        ),
    )
}

#[allow(clippy::too_many_arguments)]
fn rewrite_srat_eq_lhs_dens(
    a: &Term,
    b: &Term,
    da_new: Term,
    eq_da: Term,
    db_new: Term,
    eq_db: Term,
    budget: &mut KernelBudget,
) -> Result<(Term, Term), Wen4ElabError> {
    let a_num_s1 = Term::app(Term::const_simple(CID_SRAT_NUM), a.shift(1, 0, budget)?);
    let b_num_s1 = Term::app(Term::const_simple(CID_SRAT_NUM), b.shift(1, 0, budget)?);
    let iof_v0 = Term::app(Term::const_simple(CID_INT_OF_NAT), Term::Var(0));
    let da_old = den_v(a.clone());
    let db_old = den_v(b.clone());
    let lhs_old = srat_eq_lhs(a.clone(), b.clone());
    let lhs_new = srat_eq_lhs_explicit(a, db_new.clone(), b, da_new.clone());
    let l_old = Term::app(
        Term::const_simple(CID_INT_POS),
        apps(
            Term::const_simple(CID_INT_MUL),
            vec![
                Term::app(Term::const_simple(CID_SRAT_NUM), a.clone()),
                Term::app(Term::const_simple(CID_INT_OF_NAT), db_old.clone()),
            ],
        ),
    );
    let l_new = Term::app(
        Term::const_simple(CID_INT_POS),
        apps(
            Term::const_simple(CID_INT_MUL),
            vec![
                Term::app(Term::const_simple(CID_SRAT_NUM), a.clone()),
                Term::app(Term::const_simple(CID_INT_OF_NAT), db_new.clone()),
            ],
        ),
    );
    let r_old = Term::app(
        Term::const_simple(CID_INT_NEG_PART),
        apps(
            Term::const_simple(CID_INT_MUL),
            vec![
                Term::app(Term::const_simple(CID_SRAT_NUM), b.clone()),
                Term::app(Term::const_simple(CID_INT_OF_NAT), da_old.clone()),
            ],
        ),
    );
    let r_new = Term::app(
        Term::const_simple(CID_INT_NEG_PART),
        apps(
            Term::const_simple(CID_INT_MUL),
            vec![
                Term::app(Term::const_simple(CID_SRAT_NUM), b.clone()),
                Term::app(Term::const_simple(CID_INT_OF_NAT), da_new.clone()),
            ],
        ),
    );
    let _ = lhs_old;
    let pf_l = congr_nat(
        Term::lam(
            RoleSlot::Value,
            nat(),
            Term::app(
                Term::const_simple(CID_INT_POS),
                apps(Term::const_simple(CID_INT_MUL), vec![a_num_s1, iof_v0.clone()]),
            ),
        ),
        db_old,
        db_new,
        eq_db,
    );
    let pf_r = congr_nat(
        Term::lam(
            RoleSlot::Value,
            nat(),
            Term::app(
                Term::const_simple(CID_INT_NEG_PART),
                apps(Term::const_simple(CID_INT_MUL), vec![b_num_s1, iof_v0]),
            ),
        ),
        da_old,
        da_new,
        eq_da,
    );
    let pf = apps(
        Term::const_simple(CID_NAT_CONGR2),
        vec![Term::const_simple(CID_ADD), l_old, l_new, r_old, r_new, pf_l, pf_r],
    );
    Ok((lhs_new, pf))
}

fn split_add_pair(t: &Term) -> (Term, Term) {
    match t {
        Term::App(f, b) => match f.as_ref() {
            Term::App(_, a) => (a.as_ref().clone(), b.as_ref().clone()),
            _ => unreachable!(),
        },
        _ => unreachable!(),
    }
}

fn elim_srat_last_binder<FGoal, FBody>(
    mk_goal: FGoal,
    build_core: FBody,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError>
where
    FGoal: Fn(Term, u32) -> Term,
    FBody: FnOnce(u32, &mut KernelBudget) -> Result<Term, Wen4ElabError>,
{
    let motive_srat = Term::lam(RoleSlot::Value, dsrat(), mk_goal(Term::Var(0), 1));
    let motive_dint = Term::lam(
        RoleSlot::Value,
        Term::const_simple(CID_INT),
        mk_goal(
            apps(Term::const_simple(CID_SRAT_MK), vec![Term::Var(0), Term::Var(1)]),
            4,
        ),
    );
    let core = build_core(4, budget)?;
    let minor_dint = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(RoleSlot::Value, nat(), core),
    );
    let minor_srat = Term::lam(
        RoleSlot::Value,
        Term::const_simple(CID_INT),
        Term::lam(
            RoleSlot::Value,
            nat(),
            apps(
                Term::const_with(CID_INT_REC, vec![Level::Zero]),
                vec![motive_dint, minor_dint, Term::Var(1)],
            ),
        ),
    );
    Ok(apps(
        Term::const_with(CID_SRAT_REC, vec![Level::Zero]),
        vec![motive_srat, minor_srat, Term::Var(0)],
    ))
}

#[allow(clippy::too_many_arguments)]
fn split_nonzero_pn<FGoal, FPos, FNeg>(
    env: &Env,
    ctx: &[LocalEntry],
    p_idx_from_end: usize,
    n_idx_from_end: usize,
    dp_idx_from_end: usize,
    nz_idx_from_end: usize,
    goal_builder: FGoal,
    pos_builder: FPos,
    neg_builder: FNeg,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError>
where
    FGoal: Fn(u32) -> Term,
    FPos: FnOnce(&[LocalEntry], u32, u32, &mut KernelBudget) -> Result<Term, Wen4ElabError>,
    FNeg: FnOnce(&[LocalEntry], u32, u32, &mut KernelBudget) -> Result<Term, Wen4ElabError>,
{
    let p = Term::Var(p_idx_from_end as u32);
    let n = Term::Var(n_idx_from_end as u32);

    let pos_arm = {
        let mut c1 = ctx.to_vec();
        c1.push(LocalEntry {
            ty: lt_ty(n.clone(), p.clone()),
            val: None,
        });
        let n1 = Term::Var((n_idx_from_end + 1) as u32);
        let p1 = Term::Var((p_idx_from_end + 1) as u32);
        let ex_pred = Term::lam(
            RoleSlot::Value,
            nat(),
            eq_nat(
                add(succ(n1.shift(1, 0, budget)?), Term::Var(0)),
                p1.shift(1, 0, budget)?,
            ),
        );
        let mut c2 = c1;
        c2.push(LocalEntry { ty: nat(), val: None });
        c2.push(LocalEntry {
            ty: eq_nat(
                add(succ(Term::Var((n_idx_from_end + 2) as u32)), Term::Var(0)),
                Term::Var((p_idx_from_end + 2) as u32),
            ),
            val: None,
        });
        let k_var = Term::Var(1);
        let n_in2 = Term::Var((n_idx_from_end + 3) as u32);
        let p_in2 = Term::Var((p_idx_from_end + 3) as u32);
        let eq_nsucck_ty = eq_nat(add(n_in2.clone(), succ(k_var.clone())), p_in2.clone());
        let h_add_succ_k = trans_nat(
            add(n_in2.clone(), succ(k_var.clone())),
            add(succ(n_in2.clone()), k_var.clone()),
            p_in2,
            symm_nat(
                add(succ(n_in2.clone()), k_var.clone()),
                add(n_in2.clone(), succ(k_var.clone())),
                apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![n_in2, k_var]),
            ),
            Term::Var(0),
        );
        let mut c3 = c2;
        c3.push(LocalEntry {
            ty: eq_nsucck_ty.clone(),
            val: None,
        });
        let inner = pos_builder(&c3, 4, 2, budget)?;
        let wrapped_let = Term::app(Term::lam(RoleSlot::Premise, eq_nsucck_ty, inner), h_add_succ_k);
        let ex_ty1 = apps(Term::const_with(CID_EXISTS, vec![Level::one()]), vec![nat(), ex_pred.clone()]);
        let rec_body = apps(
            Term::const_with(CID_EXISTS_REC, vec![Level::one()]),
            vec![
                nat(),
                ex_pred,
                Term::lam(RoleSlot::Motive, ex_ty1, goal_builder(2)),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        eq_nat(
                            add(succ(Term::Var((n_idx_from_end + 2) as u32)), Term::Var(0)),
                            Term::Var((p_idx_from_end + 2) as u32),
                        ),
                        wrapped_let,
                    ),
                ),
                apps(
                    Term::const_simple(CID_DNAT_LE_EXISTS_ADD),
                    vec![succ(n1), p1, Term::Var(0)],
                ),
            ],
        );
        Term::lam(RoleSlot::Premise, lt_ty(n.clone(), p.clone()), rec_body)
    };

    let nonpos_arm = {
        let mut c1 = ctx.to_vec();
        c1.push(LocalEntry {
            ty: le_ty(p.clone(), n.clone()),
            val: None,
        });
        let p1 = Term::Var((p_idx_from_end + 1) as u32);
        let n1 = Term::Var((n_idx_from_end + 1) as u32);

        let eq_sub = {
            let mut c_eq = c1.clone();
            c_eq.push(LocalEntry {
                ty: le_ty(n1.clone(), p1.clone()),
                val: None,
            });
            let p2 = Term::Var((p_idx_from_end + 2) as u32);
            let n2 = Term::Var((n_idx_from_end + 2) as u32);
            let dp2 = Term::Var((dp_idx_from_end + 2) as u32);
            let nz2 = Term::Var((nz_idx_from_end + 2) as u32);
            let eq_pn = apps(
                Term::const_simple(CID_DNAT_LE_ANTISYMM),
                vec![p2.clone(), n2.clone(), Term::Var(1), Term::Var(0)],
            );
            let q_nn = q_of(n2.clone(), n2.clone(), dp2);
            let pf_nn = prove_nat_poly(
                env,
                &c_eq,
                srat_eq_lhs(q_nn.clone(), srat_zero()),
                srat_eq_rhs(q_nn, srat_zero()),
                budget,
            )?;
            let pf_q0 = transport_eq0(
                nat(),
                n2.clone(),
                Term::lam(
                    RoleSlot::Value,
                    nat(),
                    Term::lam(
                        RoleSlot::Premise,
                        eq_nat(Term::Var((n_idx_from_end + 3) as u32), Term::Var(0)),
                        dsrat_eq_ty(
                            q_of(
                                Term::Var(1),
                                Term::Var((n_idx_from_end + 4) as u32),
                                Term::Var((dp_idx_from_end + 4) as u32),
                            ),
                            srat_zero(),
                        ),
                    ),
                ),
                pf_nn,
                p2.clone(),
                symm_nat(p2, n2, eq_pn),
            );
            Term::lam(
                RoleSlot::Premise,
                le_ty(n1.clone(), p1.clone()),
                apps(
                    Term::const_with(CID_FALSE_REC, vec![Level::Zero]),
                    vec![
                        Term::lam(
                            RoleSlot::Premise,
                            Term::const_simple(CID_FALSE),
                            goal_builder(3),
                        ),
                        Term::app(nz2, pf_q0),
                    ],
                ),
            )
        };

        let lt_sub = {
            let mut c2 = c1;
            c2.push(LocalEntry {
                ty: lt_ty(p1.clone(), n1.clone()),
                val: None,
            });
            let p2 = Term::Var((p_idx_from_end + 2) as u32);
            let n2 = Term::Var((n_idx_from_end + 2) as u32);
            let ex_pred = Term::lam(
                RoleSlot::Value,
                nat(),
                eq_nat(
                    add(succ(p2.shift(1, 0, budget)?), Term::Var(0)),
                    n2.shift(1, 0, budget)?,
                ),
            );
            let mut c3 = c2;
            c3.push(LocalEntry { ty: nat(), val: None });
            c3.push(LocalEntry {
                ty: eq_nat(
                    add(succ(Term::Var((p_idx_from_end + 3) as u32)), Term::Var(0)),
                    Term::Var((n_idx_from_end + 3) as u32),
                ),
                val: None,
            });
            let k_var = Term::Var(1);
            let p_in3 = Term::Var((p_idx_from_end + 4) as u32);
            let n_in3 = Term::Var((n_idx_from_end + 4) as u32);
            let eq_psucck_ty = eq_nat(add(p_in3.clone(), succ(k_var.clone())), n_in3.clone());
            let h_add_succ_k = trans_nat(
                add(p_in3.clone(), succ(k_var.clone())),
                add(succ(p_in3.clone()), k_var.clone()),
                n_in3,
                symm_nat(
                    add(succ(p_in3.clone()), k_var.clone()),
                    add(p_in3.clone(), succ(k_var.clone())),
                    apps(Term::const_simple(CID_ADD_SUCC_LEFT), vec![p_in3, k_var]),
                ),
                Term::Var(0),
            );
            let mut c4 = c3;
            c4.push(LocalEntry {
                ty: eq_psucck_ty.clone(),
                val: None,
            });
            let inner = neg_builder(&c4, 5, 2, budget)?;
            let wrapped_let =
                Term::app(Term::lam(RoleSlot::Premise, eq_psucck_ty, inner), h_add_succ_k);
            let ex_ty2 = apps(Term::const_with(CID_EXISTS, vec![Level::one()]), vec![nat(), ex_pred.clone()]);
            Term::lam(
                RoleSlot::Premise,
                lt_ty(p1.clone(), n1.clone()),
                apps(
                    Term::const_with(CID_EXISTS_REC, vec![Level::one()]),
                    vec![
                        nat(),
                        ex_pred,
                        Term::lam(RoleSlot::Motive, ex_ty2, goal_builder(3)),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(
                                RoleSlot::Premise,
                                eq_nat(
                                    add(succ(Term::Var((p_idx_from_end + 3) as u32)), Term::Var(0)),
                                    Term::Var((n_idx_from_end + 3) as u32),
                                ),
                                wrapped_let,
                            ),
                        ),
                        apps(
                            Term::const_simple(CID_DNAT_LE_EXISTS_ADD),
                            vec![succ(p2), n2, Term::Var(0)],
                        ),
                    ],
                ),
            )
        };

        Term::lam(
            RoleSlot::Premise,
            le_ty(p.clone(), n.clone()),
            apps(
                Term::const_simple(CID_OR_REC),
                vec![
                    le_ty(n1.clone(), p1.clone()),
                    lt_ty(p1.clone(), n1.clone()),
                    Term::lam(
                        RoleSlot::Motive,
                        or_ty(le_ty(n1.clone(), p1.clone()), lt_ty(p1.clone(), n1.clone())),
                        goal_builder(2),
                    ),
                    eq_sub,
                    lt_sub,
                    apps(Term::const_simple(CID_LE_DEC), vec![n1, p1]),
                ],
            ),
        )
    };

    Ok(apps(
        Term::const_simple(CID_OR_REC),
        vec![
            le_ty(p.clone(), n.clone()),
            lt_ty(n.clone(), p.clone()),
            Term::lam(
                RoleSlot::Motive,
                or_ty(le_ty(p.clone(), n.clone()), lt_ty(n, p)),
                goal_builder(1),
            ),
            nonpos_arm,
            pos_arm,
            apps(
                Term::const_simple(CID_LE_DEC),
                vec![Term::Var(p_idx_from_end as u32), Term::Var(n_idx_from_end as u32)],
            ),
        ],
    ))
}

#[allow(clippy::too_many_arguments)]
fn build_congr_mul_step(
    env: &Env,
    ctx: &[LocalEntry],
    x: Term,
    b_l: Term,
    b_r: Term,
    hb_eq: Term,
    lhs_q: Term,
    rhs_q: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let hb_sym = symm_nat(
        srat_eq_lhs(b_l.clone(), b_r.clone()),
        srat_eq_rhs(b_l.clone(), b_r.clone()),
        hb_eq.clone(),
    );
    let coeff_pos = mul(s_pos(x.clone()), den_v(x.clone())).shift(1, 0, budget)?;
    let coeff_neg = mul(s_neg(x.clone()), den_v(x.clone())).shift(1, 0, budget)?;
    let p_pos = congr_nat(
        Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), coeff_pos)),
        srat_eq_lhs(b_l.clone(), b_r.clone()),
        srat_eq_rhs(b_l.clone(), b_r.clone()),
        hb_eq,
    );
    let p_neg = congr_nat(
        Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), coeff_neg)),
        srat_eq_rhs(b_l.clone(), b_r.clone()),
        srat_eq_lhs(b_l.clone(), b_r.clone()),
        hb_sym,
    );
    let ml = add(
        mul(srat_eq_lhs(b_l.clone(), b_r.clone()), mul(s_pos(x.clone()), den_v(x.clone()))),
        mul(srat_eq_rhs(b_l.clone(), b_r.clone()), mul(s_neg(x.clone()), den_v(x.clone()))),
    );
    let mr = add(
        mul(srat_eq_rhs(b_l.clone(), b_r.clone()), mul(s_pos(x.clone()), den_v(x.clone()))),
        mul(srat_eq_lhs(b_l.clone(), b_r.clone()), mul(s_neg(x.clone()), den_v(x.clone()))),
    );
    let (ml_a, ml_b) = split_add_pair(&ml);
    let (mr_a, mr_b) = split_add_pair(&mr);
    let m_eq = apps(
        Term::const_simple(CID_NAT_CONGR2),
        vec![Term::const_simple(CID_ADD), ml_a, mr_a, ml_b, mr_b, p_pos, p_neg],
    );
    let d_l = mul(den_v(x.clone()), den_v(b_l.clone()));
    let d_r = mul(den_v(x), den_v(b_r));
    let eq_dl = prove_nat_poly(env, ctx, den_v(lhs_q.clone()), d_l.clone(), budget)?;
    let eq_dr = prove_nat_poly(env, ctx, den_v(rhs_q.clone()), d_r.clone(), budget)?;
    let (lhs_p, eq_lhs_p) = rewrite_srat_eq_lhs_dens(
        &lhs_q,
        &rhs_q,
        d_l.clone(),
        eq_dl.clone(),
        d_r.clone(),
        eq_dr.clone(),
        budget,
    )?;
    let (rhs_p, eq_rhs_p) = rewrite_srat_eq_lhs_dens(
        &rhs_q,
        &lhs_q,
        d_r,
        eq_dr,
        d_l,
        eq_dl,
        budget,
    )?;
    let eq_l_mid = prove_nat_poly_den(env, ctx, lhs_p.clone(), ml.clone(), budget)?;
    let eq_r_mid = prove_nat_poly_den(env, ctx, mr.clone(), rhs_p.clone(), budget)?;
    let eq_l = trans_nat(srat_eq_lhs(lhs_q.clone(), rhs_q.clone()), lhs_p, ml.clone(), eq_lhs_p, eq_l_mid);
    let eq_r = trans_nat(
        mr.clone(),
        rhs_p.clone(),
        srat_eq_rhs(lhs_q.clone(), rhs_q.clone()),
        eq_r_mid,
        symm_nat(srat_eq_rhs(lhs_q.clone(), rhs_q.clone()), rhs_p, eq_rhs_p),
    );
    let step12 = trans_nat(srat_eq_lhs(lhs_q.clone(), rhs_q.clone()), ml, mr.clone(), eq_l, m_eq);
    Ok(trans_nat(
        srat_eq_lhs(lhs_q.clone(), rhs_q.clone()),
        mr,
        srat_eq_rhs(lhs_q, rhs_q),
        step12,
        eq_r,
    ))
}

pub(crate) fn install_srat_field_lemmas(
    env: &mut Env,
    decls: &mut Vec<DeclInputV2>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    // 1. dsrat_eq_trans (CID_DSRAT_EQ_TRANS = 185)
    {
        let ctx = vec![
            LocalEntry { ty: dsrat(), val: None },
            LocalEntry { ty: dsrat(), val: None },
            LocalEntry { ty: dsrat(), val: None },
            LocalEntry { ty: dsrat_eq_ty(Term::Var(2), Term::Var(1)), val: None },
            LocalEntry { ty: dsrat_eq_ty(Term::Var(2), Term::Var(1)), val: None },
        ];
        let (a, b, c, hab, hbc) = (Term::Var(4), Term::Var(3), Term::Var(2), Term::Var(1), Term::Var(0));
        let ha_dc = congr_nat(
            Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), den_v(Term::Var(3)))),
            srat_eq_lhs(a.clone(), b.clone()),
            srat_eq_rhs(a.clone(), b.clone()),
            hab,
        );
        let hb_da = congr_nat(
            Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), den_v(Term::Var(5)))),
            srat_eq_lhs(b.clone(), c.clone()),
            srat_eq_rhs(b.clone(), c.clone()),
            hbc,
        );
        let raw_l = add(
            mul(srat_eq_lhs(a.clone(), b.clone()), den_v(c.clone())),
            mul(srat_eq_lhs(b.clone(), c.clone()), den_v(a.clone())),
        );
        let raw_r = add(
            mul(srat_eq_rhs(a.clone(), b.clone()), den_v(c.clone())),
            mul(srat_eq_rhs(b.clone(), c.clone()), den_v(a.clone())),
        );
        let sum_eq = apps(
            Term::const_simple(CID_NAT_CONGR2),
            vec![
                Term::const_simple(CID_ADD),
                mul(srat_eq_lhs(a.clone(), b.clone()), den_v(c.clone())),
                mul(srat_eq_rhs(a.clone(), b.clone()), den_v(c.clone())),
                mul(srat_eq_lhs(b.clone(), c.clone()), den_v(a.clone())),
                mul(srat_eq_rhs(b.clone(), c.clone()), den_v(a.clone())),
                ha_dc,
                hb_da,
            ],
        );
        let common_c = mul(add(s_pos(b.clone()), s_neg(b.clone())), mul(den_v(a.clone()), den_v(c.clone())));
        let fact_l = add(mul(den_v(b.clone()), srat_eq_lhs(a.clone(), c.clone())), common_c.clone());
        let fact_r = add(mul(den_v(b.clone()), srat_eq_rhs(a.clone(), c.clone())), common_c.clone());
        let eq_fl = prove_nat_poly_den(env, &ctx, fact_l.clone(), raw_l.clone(), budget)?;
        let eq_fr = prove_nat_poly_den(env, &ctx, raw_r.clone(), fact_r.clone(), budget)?;
        let step12 = trans_nat(fact_l.clone(), raw_l, raw_r.clone(), eq_fl, sum_eq);
        let step123 = trans_nat(fact_l, raw_r, fact_r, step12, eq_fr);
        let cancel_add = apps(
            Term::const_simple(CID_DNAT_EQ_OF_ADD_RIGHT),
            vec![
                common_c,
                mul(den_v(b.clone()), srat_eq_lhs(a.clone(), c.clone())),
                mul(den_v(b.clone()), srat_eq_rhs(a.clone(), c.clone())),
                step123,
            ],
        );
        let dp_b = Term::app(Term::const_simple(CID_SRAT_DEN_PRED), b);
        let pf = apps(
            Term::const_simple(CID_DNAT_EQ_OF_MUL_SUCC),
            vec![dp_b, srat_eq_lhs(a.clone(), c.clone()), srat_eq_rhs(a, c), cancel_add],
        );
        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_EQ_TRANS,
                "dsrat_eq_trans",
                0,
                Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Premise, dsrat_eq_ty(Term::Var(2), Term::Var(1)), Term::pi(RoleSlot::Premise, dsrat_eq_ty(Term::Var(2), Term::Var(1)), dsrat_eq_ty(Term::Var(4), Term::Var(2))))))),
                Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Premise, dsrat_eq_ty(Term::Var(2), Term::Var(1)), Term::lam(RoleSlot::Premise, dsrat_eq_ty(Term::Var(2), Term::Var(1)), pf))))),
            ),
            budget,
        )?;
    }

    // 2. dsrat_eq_congr_mul (CID_DSRAT_EQ_CONGR_MUL = 192)
    // Shrunk via `dsrat_eq_of_parts` (`lam_mul_comm`) + single `build_congr_mul_step` (`lam_mul_left`).
    {
        let smul = |x: Term, y: Term| apps(Term::const_simple(CID_SRAT_MUL), vec![x, y]);
        let srat_trans = |x: Term, y: Term, z: Term, h1: Term, h2: Term| {
            apps(Term::const_simple(CID_DSRAT_EQ_TRANS), vec![x, y, z, h1, h2])
        };

        let ty_mul_comm = Term::pi(
            RoleSlot::Value,
            dsrat(),
            Term::pi(
                RoleSlot::Value,
                dsrat(),
                dsrat_eq_ty(smul(Term::Var(1), Term::Var(0)), smul(Term::Var(0), Term::Var(1))),
            ),
        );
        let lam_mul_comm = {
            let ctx2 = vec![
                LocalEntry { ty: dsrat(), val: None },
                LocalEntry { ty: dsrat(), val: None },
            ];
            let (x, y) = (Term::Var(1), Term::Var(0));
            let xy = smul(x.clone(), y.clone());
            let yx = smul(y.clone(), x.clone());
            let eq_pos = prove_nat_poly(env, &ctx2, s_pos(xy.clone()), s_pos(yx.clone()), budget)?;
            let eq_neg = prove_nat_poly(env, &ctx2, s_neg(xy.clone()), s_neg(yx.clone()), budget)?;
            let eq_dxy = prove_nat_poly(env, &ctx2, den_v(xy.clone()), mul(den_v(x.clone()), den_v(y.clone())), budget)?;
            let eq_dyx = prove_nat_poly(env, &ctx2, den_v(yx.clone()), mul(den_v(y.clone()), den_v(x.clone())), budget)?;
            let eq_den = trans_nat(
                den_v(xy.clone()),
                mul(den_v(x.clone()), den_v(y.clone())),
                den_v(yx.clone()),
                eq_dxy,
                trans_nat(
                    mul(den_v(x.clone()), den_v(y.clone())),
                    mul(den_v(y.clone()), den_v(x.clone())),
                    den_v(yx.clone()),
                    apps(Term::const_simple(CID_MUL_COMM), vec![den_v(x), den_v(y)]),
                    symm_nat(den_v(yx.clone()), mul(den_v(Term::Var(0)), den_v(Term::Var(1))), eq_dyx),
                ),
            );
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    dsrat_eq_of_parts(&xy, &yx, eq_pos, eq_neg, eq_den),
                ),
            )
        };

        let ty_mul_left = Term::pi(
            RoleSlot::Value,
            dsrat(),
            Term::pi(
                RoleSlot::Value,
                dsrat(),
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Premise,
                        dsrat_eq_ty(Term::Var(1), Term::Var(0)),
                        dsrat_eq_ty(
                            smul(Term::Var(3), Term::Var(2)),
                            smul(Term::Var(3), Term::Var(1)),
                        ),
                    ),
                ),
            ),
        );
        let lam_mul_left = {
            let ctx4 = vec![
                LocalEntry { ty: dsrat(), val: None },
                LocalEntry { ty: dsrat(), val: None },
                LocalEntry { ty: dsrat(), val: None },
                LocalEntry { ty: dsrat_eq_ty(Term::Var(1), Term::Var(0)), val: None },
            ];
            let (x, b1, b2, hb) = (Term::Var(3), Term::Var(2), Term::Var(1), Term::Var(0));
            let pf = build_congr_mul_step(
                env,
                &ctx4,
                x.clone(),
                b1.clone(),
                b2.clone(),
                hb,
                smul(x.clone(), b1),
                smul(x, b2),
                budget,
            )?;
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    Term::lam(
                        RoleSlot::Value,
                        dsrat(),
                        Term::lam(
                            RoleSlot::Premise,
                            dsrat_eq_ty(Term::Var(1), Term::Var(0)),
                            pf,
                        ),
                    ),
                ),
            )
        };

        let (a1, a2, b1, b2, ha, hb) = (
            Term::Var(7),
            Term::Var(6),
            Term::Var(5),
            Term::Var(4),
            Term::Var(3),
            Term::Var(2),
        );
        let (f_comm, f_left) = (Term::Var(1), Term::Var(0));
        let a1b1 = smul(a1.clone(), b1.clone());
        let a1b2 = smul(a1.clone(), b2.clone());
        let b2a1 = smul(b2.clone(), a1.clone());
        let b2a2 = smul(b2.clone(), a2.clone());
        let a2b2 = smul(a2.clone(), b2.clone());

        let s1 = apps(f_left.clone(), vec![a1.clone(), b1, b2.clone(), hb]);
        let s2 = apps(f_comm.clone(), vec![a1.clone(), b2.clone()]);
        let s3 = apps(f_left, vec![b2.clone(), a1, a2.clone(), ha]);
        let s4 = apps(f_comm, vec![b2, a2]);

        let c12 = srat_trans(a1b1.clone(), a1b2, b2a1.clone(), s1, s2);
        let c13 = srat_trans(a1b1.clone(), b2a1, b2a2.clone(), c12, s3);
        let pf_inner = srat_trans(a1b1, b2a2, a2b2, c13, s4);
        let pf_mul = apps(
            Term::lam(
                RoleSlot::Premise,
                ty_mul_comm,
                Term::lam(RoleSlot::Premise, ty_mul_left, pf_inner),
            ),
            vec![lam_mul_comm, lam_mul_left],
        );
        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_EQ_CONGR_MUL,
                "dsrat_eq_congr_mul",
                0,
                Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Value, dsrat(), Term::pi(RoleSlot::Premise, dsrat_eq_ty(Term::Var(3), Term::Var(2)), Term::pi(RoleSlot::Premise, dsrat_eq_ty(Term::Var(2), Term::Var(1)), dsrat_eq_ty(apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(5), Term::Var(3)]), apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(4), Term::Var(2)])))))))),
                Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Premise, dsrat_eq_ty(Term::Var(3), Term::Var(2)), Term::lam(RoleSlot::Premise, dsrat_eq_ty(Term::Var(2), Term::Var(1)), pf_mul)))))),
            ),
            budget,
        )?;
    }

    // 3. dsrat_mul_inv (CID_DSRAT_MUL_INV = 187)
    {
        let body = elim_srat_last_binder(
            |q, _| {
                let q1 = sh_t(&q, 1);
                Term::pi(
                    RoleSlot::Premise,
                    not_ty(dsrat_eq_ty(q, srat_zero())),
                    dsrat_eq_ty(
                        apps(Term::const_simple(CID_SRAT_MUL), vec![q1.clone(), Term::app(Term::const_simple(CID_SRAT_INV), q1)]),
                        srat_one(),
                    ),
                )
            },
            |_extra, bdg| {
                let q0 = q_of(Term::Var(1), Term::Var(0), Term::Var(2));
                let nz_ty = not_ty(dsrat_eq_ty(q0, srat_zero()));
                let ctx = vec![
                    LocalEntry { ty: dsrat(), val: None },
                    LocalEntry { ty: Term::const_simple(CID_INT), val: None },
                    LocalEntry { ty: nat(), val: None },
                    LocalEntry { ty: nat(), val: None },
                    LocalEntry { ty: nat(), val: None },
                    LocalEntry { ty: nz_ty.clone(), val: None },
                ];
                let tri = split_nonzero_pn(
                    env,
                    &ctx,
                    2,
                    1,
                    3,
                    0,
                    |sh| {
                        let q_s = q_of(Term::Var(2 + sh), Term::Var(1 + sh), Term::Var(3 + sh));
                        dsrat_eq_ty(
                            apps(Term::const_simple(CID_SRAT_MUL), vec![q_s.clone(), Term::app(Term::const_simple(CID_SRAT_INV), q_s)]),
                            srat_one(),
                        )
                    },
                    |c3, sh, k_idx, bdg2| {
                        let dp = Term::Var(3 + sh);
                        let p = Term::Var(2 + sh);
                        let n = Term::Var(1 + sh);
                        let k = Term::Var(k_idx);
                        let eq_k = Term::Var(0);
                        let p_new = add(n.clone(), succ(k.clone()));
                        let q_pos = q_of(p_new.clone(), n.clone(), dp.clone());
                        let q_inv_s = q_of(succ(dp.clone()), zero(), k.clone());
                        let mul_s = apps(Term::const_simple(CID_SRAT_MUL), vec![q_pos, q_inv_s]);
                        let pf_s = prove_nat_poly(env, c3, srat_eq_lhs(mul_s.clone(), srat_one()), srat_eq_rhs(mul_s, srat_one()), bdg2)?;

                        let eq_sub = apps(Term::const_simple(CID_DSUB_ADD_CANCEL), vec![n.clone(), succ(k.clone())]);
                        let pf_sub = transport_eq0(
                            nat(),
                            succ(k.clone()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(succ(Term::Var(k_idx + 1)), Term::Var(0)),
                                    dsrat_eq_ty(
                                        apps(
                                            Term::const_simple(CID_SRAT_MUL),
                                            vec![
                                                q_of(add(Term::Var(1 + sh + 2), succ(Term::Var(k_idx + 2))), Term::Var(1 + sh + 2), Term::Var(3 + sh + 2)),
                                                q_of(succ(Term::Var(3 + sh + 2)), zero(), pred_n(Term::Var(1))),
                                            ],
                                        ),
                                        srat_one(),
                                    ),
                                ),
                            ),
                            pf_s,
                            sub(p_new.clone(), n.clone()),
                            symm_nat(sub(p_new.clone(), n.clone()), succ(k.clone()), eq_sub),
                        );

                        let eq_ltb = apps(Term::const_simple(CID_DNAT_LT_BOOL_TRUE), vec![n.clone(), k]);
                        let inv_with_b = |b_t: Term, d_extra: u32| {
                            let dp_d = Term::Var(3 + sh + d_extra);
                            let n_d = Term::Var(1 + sh + d_extra);
                            let k_d = Term::Var(k_idx + d_extra);
                            let pn_d = add(n_d.clone(), succ(k_d));
                            let d_val = succ(dp_d);
                            apps(
                                Term::const_with(CID_BOOL_REC, vec![Level::one()]),
                                vec![
                                    Term::lam(RoleSlot::Value, bool_ty(), dsrat()),
                                    q_of(zero(), d_val.clone(), pred_n(sub(n_d.clone(), pn_d.clone()))),
                                    q_of(d_val, zero(), pred_n(sub(pn_d, n_d))),
                                    b_t,
                                ],
                            )
                        };
                        let pf_pnew = apps(
                            Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                            vec![
                                bool_ty(),
                                Term::const_simple(CID_BTRUE),
                                Term::lam(
                                    RoleSlot::Value,
                                    bool_ty(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_bool(Term::const_simple(CID_BTRUE), Term::Var(0)),
                                        dsrat_eq_ty(
                                            apps(
                                                Term::const_simple(CID_SRAT_MUL),
                                                vec![
                                                    q_of(add(Term::Var(1 + sh + 2), succ(Term::Var(k_idx + 2))), Term::Var(1 + sh + 2), Term::Var(3 + sh + 2)),
                                                    inv_with_b(Term::Var(1), 2),
                                                ],
                                            ),
                                            srat_one(),
                                        ),
                                    ),
                                ),
                                pf_sub,
                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![n.clone(), p_new.clone()]),
                                apps(
                                    Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                                    vec![bool_ty(), apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![n, p_new.clone()]), Term::const_simple(CID_BTRUE), eq_ltb],
                                ),
                            ],
                        );

                        Ok(transport_eq0(
                            nat(),
                            p_new,
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(add(Term::Var(1 + sh + 1), succ(Term::Var(k_idx + 1))), Term::Var(0)),
                                    dsrat_eq_ty(
                                        apps(
                                            Term::const_simple(CID_SRAT_MUL),
                                            vec![
                                                q_of(Term::Var(1), Term::Var(1 + sh + 2), Term::Var(3 + sh + 2)),
                                                Term::app(Term::const_simple(CID_SRAT_INV), q_of(Term::Var(1), Term::Var(1 + sh + 2), Term::Var(3 + sh + 2))),
                                            ],
                                        ),
                                        srat_one(),
                                    ),
                                ),
                            ),
                            pf_pnew,
                            p,
                            eq_k,
                        ))
                    },
                    |c4, sh, k_idx, bdg2| {
                        let dp = Term::Var(3 + sh);
                        let p = Term::Var(2 + sh);
                        let n = Term::Var(1 + sh);
                        let k = Term::Var(k_idx);
                        let eq_k = Term::Var(0);
                        let n_new = add(p.clone(), succ(k.clone()));
                        let q_neg = q_of(p.clone(), n_new.clone(), dp.clone());
                        let q_inv_s = q_of(zero(), succ(dp), k.clone());
                        let mul_s = apps(Term::const_simple(CID_SRAT_MUL), vec![q_neg, q_inv_s]);
                        let pf_s = prove_nat_poly(env, c4, srat_eq_lhs(mul_s.clone(), srat_one()), srat_eq_rhs(mul_s, srat_one()), bdg2)?;

                        let eq_sub = apps(Term::const_simple(CID_DSUB_ADD_CANCEL), vec![p.clone(), succ(k.clone())]);
                        let pf_sub = transport_eq0(
                            nat(),
                            succ(k.clone()),
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(succ(Term::Var(k_idx + 1)), Term::Var(0)),
                                    dsrat_eq_ty(
                                        apps(
                                            Term::const_simple(CID_SRAT_MUL),
                                            vec![
                                                q_of(Term::Var(2 + sh + 2), add(Term::Var(2 + sh + 2), succ(Term::Var(k_idx + 2))), Term::Var(3 + sh + 2)),
                                                q_of(zero(), succ(Term::Var(3 + sh + 2)), pred_n(Term::Var(1))),
                                            ],
                                        ),
                                        srat_one(),
                                    ),
                                ),
                            ),
                            pf_s,
                            sub(n_new.clone(), p.clone()),
                            symm_nat(sub(n_new.clone(), p.clone()), succ(k.clone()), eq_sub),
                        );

                        let eq_ltb = apps(Term::const_simple(CID_DNAT_LT_BOOL_FALSE), vec![p.clone(), succ(k)]);
                        let inv_with_b = |b_t: Term, d_extra: u32| {
                            let dp_d = Term::Var(3 + sh + d_extra);
                            let p_d = Term::Var(2 + sh + d_extra);
                            let k_d = Term::Var(k_idx + d_extra);
                            let nn_d = add(p_d.clone(), succ(k_d));
                            let d_val = succ(dp_d);
                            apps(
                                Term::const_with(CID_BOOL_REC, vec![Level::one()]),
                                vec![
                                    Term::lam(RoleSlot::Value, bool_ty(), dsrat()),
                                    q_of(zero(), d_val.clone(), pred_n(sub(nn_d.clone(), p_d.clone()))),
                                    q_of(d_val, zero(), pred_n(sub(p_d, nn_d))),
                                    b_t,
                                ],
                            )
                        };
                        let pf_nnew = apps(
                            Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
                            vec![
                                bool_ty(),
                                Term::const_simple(CID_BFALSE),
                                Term::lam(
                                    RoleSlot::Value,
                                    bool_ty(),
                                    Term::lam(
                                        RoleSlot::Premise,
                                        eq_bool(Term::const_simple(CID_BFALSE), Term::Var(0)),
                                        dsrat_eq_ty(
                                            apps(
                                                Term::const_simple(CID_SRAT_MUL),
                                                vec![
                                                    q_of(Term::Var(2 + sh + 2), add(Term::Var(2 + sh + 2), succ(Term::Var(k_idx + 2))), Term::Var(3 + sh + 2)),
                                                    inv_with_b(Term::Var(1), 2),
                                                ],
                                            ),
                                            srat_one(),
                                        ),
                                    ),
                                ),
                                pf_sub,
                                apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![n_new.clone(), p.clone()]),
                                apps(
                                    Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                                    vec![bool_ty(), apps(Term::const_simple(CID_DNAT_LT_BOOL), vec![n_new.clone(), p]), Term::const_simple(CID_BFALSE), eq_ltb],
                                ),
                            ],
                        );

                        Ok(transport_eq0(
                            nat(),
                            n_new,
                            Term::lam(
                                RoleSlot::Value,
                                nat(),
                                Term::lam(
                                    RoleSlot::Premise,
                                    eq_nat(add(Term::Var(2 + sh + 1), succ(Term::Var(k_idx + 1))), Term::Var(0)),
                                    dsrat_eq_ty(
                                        apps(
                                            Term::const_simple(CID_SRAT_MUL),
                                            vec![
                                                q_of(Term::Var(2 + sh + 2), Term::Var(1), Term::Var(3 + sh + 2)),
                                                Term::app(Term::const_simple(CID_SRAT_INV), q_of(Term::Var(2 + sh + 2), Term::Var(1), Term::Var(3 + sh + 2))),
                                            ],
                                        ),
                                        srat_one(),
                                    ),
                                ),
                            ),
                            pf_nnew,
                            n,
                            eq_k,
                        ))
                    },
                    bdg,
                )?;
                Ok(Term::lam(RoleSlot::Premise, nz_ty, tri))
            },
            budget,
        )?;
        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_MUL_INV,
                "dsrat_mul_inv",
                0,
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Premise,
                        not_ty(dsrat_eq_ty(Term::Var(0), srat_zero())),
                        dsrat_eq_ty(
                            apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(1), Term::app(Term::const_simple(CID_SRAT_INV), Term::Var(1))]),
                            srat_one(),
                        ),
                    ),
                ),
                Term::lam(RoleSlot::Value, dsrat(), body),
            ),
            budget,
        )?;
    }

    // 4. dsrat_eq_of_mul_nonzero (CID_DSRAT_EQ_OF_MUL_NONZERO = 188)
    // Proved algebraically from `dsrat_mul_inv` + `dsrat_eq_congr_mul` + `dsrat_eq_trans`:
    //   a == 1*a == (d * d⁻¹)*a == d⁻¹*(d*a) == d⁻¹*(d*b) == (d * d⁻¹)*b == 1*b == b.
    {
        let srat_refl = |t: Term| Term::app(Term::const_simple(CID_DSRAT_EQ_REFL), t);
        let srat_symm = |x: Term, y: Term, h: Term| apps(Term::const_simple(CID_DSRAT_EQ_SYMM), vec![x, y, h]);
        let srat_trans = |x: Term, y: Term, z: Term, h1: Term, h2: Term| {
            apps(Term::const_simple(CID_DSRAT_EQ_TRANS), vec![x, y, z, h1, h2])
        };
        let srat_cmul = |a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term| {
            apps(Term::const_simple(CID_DSRAT_EQ_CONGR_MUL), vec![a1, a2, b1, b2, ha, hb])
        };
        let smul = |x: Term, y: Term| apps(Term::const_simple(CID_SRAT_MUL), vec![x, y]);

        // Helper 1: `∀ x, DSRatEq x (1 * x)` via `dsrat_eq_of_parts` (1 variable, zero den cross-mul!)
        let lam_one_left = {
            let ctx1 = vec![LocalEntry { ty: dsrat(), val: None }];
            let x = Term::Var(0);
            let one_x = smul(srat_one(), x.clone());
            let eq_pos = prove_nat_poly(env, &ctx1, s_pos(x.clone()), s_pos(one_x.clone()), budget)?;
            let eq_neg = prove_nat_poly(env, &ctx1, s_neg(x.clone()), s_neg(one_x.clone()), budget)?;
            let eq_den = prove_nat_poly(env, &ctx1, den_v(x.clone()), den_v(one_x.clone()), budget)?;
            let pf = dsrat_eq_of_parts(&x, &one_x, eq_pos, eq_neg, eq_den);
            Term::lam(RoleSlot::Value, dsrat(), pf)
        };

        // Helper 2: `∀ d u x, DSRatEq ((d * u) * x) (u * (d * x))` via `dsrat_eq_of_parts`
        let lam_assoc_comm = {
            let ctx3 = vec![
                LocalEntry { ty: dsrat(), val: None },
                LocalEntry { ty: dsrat(), val: None },
                LocalEntry { ty: dsrat(), val: None },
            ];
            let (d, u, x) = (Term::Var(2), Term::Var(1), Term::Var(0));
            let du = smul(d.clone(), u.clone());
            let dx = smul(d.clone(), x.clone());
            let du_x = smul(du.clone(), x.clone());
            let u_dx = smul(u.clone(), dx.clone());

            let eq_pos = prove_nat_poly(env, &ctx3, s_pos(du_x.clone()), s_pos(u_dx.clone()), budget)?;
            let eq_neg = prove_nat_poly(env, &ctx3, s_neg(du_x.clone()), s_neg(u_dx.clone()), budget)?;

            let eq_du = prove_nat_poly(env, &ctx3, den_v(du.clone()), mul(den_v(d.clone()), den_v(u.clone())), budget)?;
            let eq_dux_1 = prove_nat_poly(env, &ctx3, den_v(du_x.clone()), mul(den_v(du.clone()), den_v(x.clone())), budget)?;
            let eq_dux_2 = congr_nat(
                Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), den_v(Term::Var(1)))),
                den_v(du),
                mul(den_v(d.clone()), den_v(u.clone())),
                eq_du,
            );
            let d_du_x = mul(mul(den_v(d.clone()), den_v(u.clone())), den_v(x.clone()));
            let eq_d_du_x = trans_nat(den_v(du_x.clone()), mul(den_v(smul(d.clone(), u.clone())), den_v(x.clone())), d_du_x.clone(), eq_dux_1, eq_dux_2);

            let eq_dx = prove_nat_poly(env, &ctx3, den_v(dx.clone()), mul(den_v(d.clone()), den_v(x.clone())), budget)?;
            let eq_udx_1 = prove_nat_poly(env, &ctx3, den_v(u_dx.clone()), mul(den_v(u.clone()), den_v(dx.clone())), budget)?;
            let eq_udx_2 = congr_nat(
                Term::lam(RoleSlot::Value, nat(), mul(den_v(Term::Var(2)), Term::Var(0))),
                den_v(dx),
                mul(den_v(d.clone()), den_v(x.clone())),
                eq_dx,
            );
            let d_u_dx = mul(den_v(u.clone()), mul(den_v(d.clone()), den_v(x.clone())));
            let eq_d_u_dx = trans_nat(den_v(u_dx.clone()), mul(den_v(u.clone()), den_v(smul(Term::Var(2), Term::Var(0)))), d_u_dx.clone(), eq_udx_1, eq_udx_2);

            let mid_udx = mul(mul(den_v(u.clone()), den_v(d.clone())), den_v(x.clone()));
            let eq_swap_du = congr_nat(
                Term::lam(RoleSlot::Value, nat(), mul(Term::Var(0), den_v(Term::Var(1)))),
                mul(den_v(d.clone()), den_v(u.clone())),
                mul(den_v(u.clone()), den_v(d.clone())),
                apps(Term::const_simple(CID_MUL_COMM), vec![den_v(d.clone()), den_v(u.clone())]),
            );
            let eq_assoc_d = apps(
                Term::const_simple(CID_MUL_ASSOC),
                vec![den_v(u.clone()), den_v(d), den_v(x)],
            );
            let eq_den_mid = trans_nat(d_du_x.clone(), mid_udx, d_u_dx.clone(), eq_swap_du, eq_assoc_d);
            let eq_den = trans_nat(
                den_v(du_x.clone()),
                d_du_x,
                den_v(u_dx.clone()),
                eq_d_du_x,
                trans_nat(
                    mul(mul(den_v(Term::Var(2)), den_v(Term::Var(1))), den_v(Term::Var(0))),
                    d_u_dx.clone(),
                    den_v(u_dx.clone()),
                    eq_den_mid,
                    symm_nat(den_v(u_dx.clone()), d_u_dx, eq_d_u_dx),
                ),
            );
            let pf = dsrat_eq_of_parts(&du_x, &u_dx, eq_pos, eq_neg, eq_den);
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(RoleSlot::Value, dsrat(), Term::lam(RoleSlot::Value, dsrat(), pf)),
            )
        };
        let ty_one_left = Term::pi(
            RoleSlot::Value,
            dsrat(),
            dsrat_eq_ty(Term::Var(0), smul(srat_one(), Term::Var(0))),
        );
        let ty_assoc_comm = Term::pi(
            RoleSlot::Value,
            dsrat(),
            Term::pi(
                RoleSlot::Value,
                dsrat(),
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    dsrat_eq_ty(
                        smul(smul(Term::Var(2), Term::Var(1)), Term::Var(0)),
                        smul(Term::Var(1), smul(Term::Var(2), Term::Var(0))),
                    ),
                ),
            ),
        );

        let (d, a, b, hnz, heq) = (Term::Var(6), Term::Var(5), Term::Var(4), Term::Var(3), Term::Var(2));
        let (f_one, f_assoc) = (Term::Var(1), Term::Var(0));
        let dinv = Term::app(Term::const_simple(CID_SRAT_INV), d.clone());
        let h_ddinv = apps(Term::const_simple(CID_DSRAT_MUL_INV), vec![d.clone(), hnz]);
        let ddinv = smul(d.clone(), dinv.clone());

        let one_a = smul(srat_one(), a.clone());
        let ddinv_a = smul(ddinv.clone(), a.clone());
        let dinv_da = smul(dinv.clone(), smul(d.clone(), a.clone()));
        let dinv_db = smul(dinv.clone(), smul(d.clone(), b.clone()));
        let ddinv_b = smul(ddinv.clone(), b.clone());
        let one_b = smul(srat_one(), b.clone());

        let p1 = Term::app(f_one.clone(), a.clone());
        let p2 = srat_cmul(
            srat_one(),
            ddinv.clone(),
            a.clone(),
            a.clone(),
            srat_symm(ddinv.clone(), srat_one(), h_ddinv.clone()),
            srat_refl(a.clone()),
        );
        let p3 = apps(f_assoc.clone(), vec![d.clone(), dinv.clone(), a.clone()]);
        let p4 = srat_cmul(
            dinv.clone(),
            dinv.clone(),
            smul(d.clone(), a.clone()),
            smul(d.clone(), b.clone()),
            srat_refl(dinv.clone()),
            heq,
        );
        let p5 = srat_symm(
            ddinv_b.clone(),
            dinv_db.clone(),
            apps(f_assoc, vec![d, dinv, b.clone()]),
        );
        let p6 = srat_cmul(
            ddinv,
            srat_one(),
            b.clone(),
            b.clone(),
            h_ddinv,
            srat_refl(b.clone()),
        );
        let p7 = srat_symm(b.clone(), one_b.clone(), Term::app(f_one, b.clone()));

        let c12 = srat_trans(a.clone(), one_a, ddinv_a.clone(), p1, p2);
        let c13 = srat_trans(a.clone(), ddinv_a, dinv_da.clone(), c12, p3);
        let c14 = srat_trans(a.clone(), dinv_da, dinv_db.clone(), c13, p4);
        let c15 = srat_trans(a.clone(), dinv_db, ddinv_b.clone(), c14, p5);
        let c16 = srat_trans(a.clone(), ddinv_b, one_b.clone(), c15, p6);
        let pf_inner = srat_trans(a, one_b, b, c16, p7);
        let pf_final = apps(
            Term::lam(
                RoleSlot::Premise,
                ty_one_left,
                Term::lam(RoleSlot::Premise, ty_assoc_comm, pf_inner),
            ),
            vec![lam_one_left, lam_assoc_comm],
        );

        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_EQ_OF_MUL_NONZERO,
                "dsrat_eq_of_mul_nonzero",
                0,
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Value,
                        dsrat(),
                        Term::pi(
                            RoleSlot::Value,
                            dsrat(),
                            Term::pi(
                                RoleSlot::Premise,
                                not_ty(dsrat_eq_ty(Term::Var(2), srat_zero())),
                                Term::pi(
                                    RoleSlot::Premise,
                                    dsrat_eq_ty(
                                        apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(3), Term::Var(2)]),
                                        apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(3), Term::Var(1)]),
                                    ),
                                    dsrat_eq_ty(Term::Var(3), Term::Var(2)),
                                ),
                            ),
                        ),
                    ),
                ),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    Term::lam(
                        RoleSlot::Value,
                        dsrat(),
                        Term::lam(
                            RoleSlot::Value,
                            dsrat(),
                            Term::lam(
                                RoleSlot::Premise,
                                not_ty(dsrat_eq_ty(Term::Var(2), srat_zero())),
                                Term::lam(
                                    RoleSlot::Premise,
                                    dsrat_eq_ty(
                                        apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(3), Term::Var(2)]),
                                        apps(Term::const_simple(CID_SRAT_MUL), vec![Term::Var(3), Term::Var(1)]),
                                    ),
                                    pf_final,
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            budget,
        )?;
    }

    // 5. dsrat_nonzero_mul (CID_DSRAT_NONZERO_MUL = 189)
    // Proved in 4 lines directly from `CID_DSRAT_EQ_OF_MUL_NONZERO`:
    //   `a*b == 0 == a*0` => (`a != 0`) `b == 0` => `hb b_eq_0 : False`.
    {
        let smul = |x: Term, y: Term| apps(Term::const_simple(CID_SRAT_MUL), vec![x, y]);
        let ha_ty = not_ty(dsrat_eq_ty(Term::Var(1), srat_zero()));
        let hb_ty = not_ty(dsrat_eq_ty(Term::Var(1), srat_zero()));
        let ctx5 = vec![
            LocalEntry { ty: dsrat(), val: None },
            LocalEntry { ty: dsrat(), val: None },
            LocalEntry { ty: not_ty(dsrat_eq_ty(Term::Var(1), srat_zero())), val: None },
            LocalEntry { ty: not_ty(dsrat_eq_ty(Term::Var(1), srat_zero())), val: None },
            LocalEntry { ty: dsrat_eq_ty(smul(Term::Var(3), Term::Var(2)), srat_zero()), val: None },
        ];
        let (a, b, ha, hb, hab) = (Term::Var(4), Term::Var(3), Term::Var(2), Term::Var(1), Term::Var(0));
        let a0 = smul(a.clone(), srat_zero());
        let pf_0_eq_a0 = prove_nat_poly_den(
            env,
            &ctx5,
            srat_eq_lhs(srat_zero(), a0.clone()),
            srat_eq_rhs(srat_zero(), a0.clone()),
            budget,
        )?;
        let h_ab_a0 = apps(
            Term::const_simple(CID_DSRAT_EQ_TRANS),
            vec![smul(a.clone(), b.clone()), srat_zero(), a0, hab, pf_0_eq_a0],
        );
        let h_b0 = apps(
            Term::const_simple(CID_DSRAT_EQ_OF_MUL_NONZERO),
            vec![a, b, srat_zero(), ha, h_ab_a0],
        );
        let pf = Term::app(hb, h_b0);
        let ab_eq_0_ty = dsrat_eq_ty(smul(Term::Var(3), Term::Var(2)), srat_zero());
        let proof_term = Term::lam(
            RoleSlot::Value,
            dsrat(),
            Term::lam(
                RoleSlot::Value,
                dsrat(),
                Term::lam(
                    RoleSlot::Premise,
                    ha_ty.clone(),
                    Term::lam(
                        RoleSlot::Premise,
                        hb_ty.clone(),
                        Term::lam(RoleSlot::Premise, ab_eq_0_ty, pf),
                    ),
                ),
            ),
        );
        push_decl(
            env,
            decls,
            pure_thm(
                CID_DSRAT_NONZERO_MUL,
                "dsrat_nonzero_mul",
                0,
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Value,
                        dsrat(),
                        Term::pi(
                            RoleSlot::Premise,
                            ha_ty,
                            Term::pi(
                                RoleSlot::Premise,
                                hb_ty,
                                not_ty(dsrat_eq_ty(smul(Term::Var(3), Term::Var(2)), srat_zero())),
                            ),
                        ),
                    ),
                ),
                proof_term,
            ),
            budget,
        )?;
    }

    // 6 & 7. dsrat_lt_ne_zero (193) & dsrat_neg_lt_ne_zero (194)
    for &(cid, name, pos_first) in &[
        (CID_DSRAT_LT_NE_ZERO, "dsrat_lt_ne_zero", true),
        (CID_DSRAT_NEG_LT_NE_ZERO, "dsrat_neg_lt_ne_zero", false),
    ] {
        let lt_hyp_ty = if pos_first {
            dsrat_lt_ty(srat_zero(), Term::Var(0))
        } else {
            dsrat_lt_ty(Term::Var(0), srat_zero())
        };
        let eq_hyp_ty = dsrat_eq_ty(Term::Var(1), srat_zero());
        let a = Term::Var(2);
        let h_lt = Term::Var(1);
        let h_eq = Term::Var(0);
        let (lt_l, lt_r) = if pos_first {
            (srat_eq_lhs(srat_zero(), a.clone()), srat_eq_rhs(srat_zero(), a.clone()))
        } else {
            (srat_eq_lhs(a.clone(), srat_zero()), srat_eq_rhs(a.clone(), srat_zero()))
        };
        let eq_l = srat_eq_lhs(a.clone(), srat_zero());
        let eq_r = srat_eq_rhs(a, srat_zero());
        let h_eq_lr = if pos_first { symm_nat(eq_l, eq_r, h_eq) } else { h_eq };
        let h_irrefl = transport_eq0(
            nat(),
            lt_l.clone(),
            Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    eq_nat(lt_l.shift(1, 0, budget)?, Term::Var(0)),
                    lt_ty(Term::Var(1), lt_r.shift(2, 0, budget)?),
                ),
            ),
            h_lt,
            lt_r.clone(),
            h_eq_lr,
        );
        let pf = Term::app(Term::app(Term::const_simple(CID_LT_IRREFL), lt_r), h_irrefl);
        push_decl(
            env,
            decls,
            pure_thm(
                cid,
                name,
                0,
                Term::pi(
                    RoleSlot::Value,
                    dsrat(),
                    Term::pi(
                        RoleSlot::Premise,
                        lt_hyp_ty.clone(),
                        not_ty(dsrat_eq_ty(Term::Var(1), srat_zero())),
                    ),
                ),
                Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    Term::lam(
                        RoleSlot::Premise,
                        lt_hyp_ty,
                        Term::lam(RoleSlot::Premise, eq_hyp_ty, pf),
                    ),
                ),
            ),
            budget,
        )?;
    }

    Ok(())
}
