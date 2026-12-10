//! Setoid rewriting `由X，易A为B` along an equation over 整数 (`DIntEq`) or 有理 (`DSRatEq`).
//!
//! `同` over these carriers is a setoid relation, not Leibniz `DEq`, so `DEq.rec` cannot move a
//! goal along it. Instead the goal `M[A]` is rewritten to `M[B]`, the remaining steps prove
//! `M[B]`, and `M[A]` is recovered by [`transport_rewrite`]:
//!
//! - **Congruence** `T[A] ≈ T[B]` by structural recursion on the carrier term: the hole is the
//!   cited proof `h`; 有理 `dsrat_add/neg/mul` use the prelude congruence lemmas,
//!   `dsrat_sub/div/pow` unfold one head step definitionally, and `dsrat_inv` is rebuilt from
//!   `dsrat_mul_inv` + `dsrat_eq_of_mul_nonzero` with a proved nonzero denominator
//!   (`E-WEN4-DIFF-ZERO-DENOM` otherwise); 整数 `dint_add/sub/neg` follow linearly (Farkas glue)
//!   and `dint_mul` by an inline `DNat` semiring + Leibniz-congruence proof.
//! - **Transport** of a carrier relation (`不逾`/`严不及`/`同`) by linear reasoning from the new
//!   goal's proof and the two side congruences (有理 `同` directly by symmetry and transitivity);
//!   implications, negations and conjunctions are transported part by part.
//!
//! Every other operator above the hole fails closed with `E-WEN4-TACTIC-REWRITE-UNSUPPORTED`.

use alloc::{format, string::String, vec, vec::Vec};
use daoli_kernel_v2::{Env, KernelBudget, Level, LocalEntry, RoleSlot, Term};

use crate::diff_expr::prove_term_semiring_eq_keep_var_den;
use crate::error::Wen4ElabError;
use crate::farkas_lcf::{classify_rel, prove_linear_with_facts, Carrier, Rel};
use crate::prelude::{
    apps, dint_eq_ty, dsrat_eq_ty, eq_ty, nat, CID_ADD, CID_AND, CID_AND_CONJ, CID_AND_LEFT,
    CID_AND_RIGHT, CID_DSRAT_EQ_OF_MUL_NONZERO, CID_DSRAT_MUL_INV, CID_EQ_CONGR_ARG, CID_EQ_SYMM,
    CID_EQ_TRANS, CID_FALSE, CID_INT_ADD, CID_INT_MUL, CID_INT_NEG, CID_INT_NEG_PART, CID_INT_POS,
    CID_INT_SUB, CID_MUL, CID_NOT, CID_SRAT_ADD, CID_SRAT_DIV, CID_SRAT_INV, CID_SRAT_MUL,
    CID_SRAT_NEG, CID_SRAT_POW, CID_SRAT_SUB,
};
use crate::rat_diff_expr::{
    ascribe, dint_eq_lhs_nat, lift_eq_to_nonzero, srat_congr_add, srat_congr_mul,
    srat_congr_neg, srat_inv, srat_mul, srat_one, srat_refl, srat_symm, srat_trans,
    try_prove_dsrat_nonzero, whnf_srat_ops,
};

/// Error code for a rewrite position or goal shape this module does not transport.
pub const E_REWRITE_UNSUPPORTED: &str = "E-WEN4-TACTIC-REWRITE-UNSUPPORTED";

/// The rewritten equation: `h : a ≈ b` over `car` (整数 or 有理), all in the current context.
pub(crate) struct Hole {
    pub car: Carrier,
    pub a: Term,
    pub b: Term,
    pub h: Term,
}

impl Hole {
    fn shift1(&self, budget: &mut KernelBudget) -> Result<Hole, Wen4ElabError> {
        Ok(Hole {
            car: self.car,
            a: self.a.shift(1, 0, budget)?,
            b: self.b.shift(1, 0, budget)?,
            h: self.h.shift(1, 0, budget)?,
        })
    }
}

/// The carrier equality `x ≈ y` (`DEq DNat`, `DIntEq`, `DSRatEq`).
pub(crate) fn carrier_eq(car: Carrier, x: Term, y: Term) -> Term {
    match car {
        Carrier::Nat => eq_ty(Level::one(), nat(), x, y),
        Carrier::Int => dint_eq_ty(x, y),
        Carrier::Rat => dsrat_eq_ty(x, y),
    }
}

/// `DIntEq y x` from `h : DIntEq x y` (Leibniz symmetry of the unfolded `DNat` equation).
pub(crate) fn dint_symm(x: &Term, y: &Term, h: Term) -> Term {
    ascribe(
        dint_eq_ty(y.clone(), x.clone()),
        symm_nat(dint_eq_lhs_nat(x, y), dint_eq_lhs_nat(y, x), h),
    )
}

fn unsupported(env: &Env, head: &Term, what: &str) -> Wen4ElabError {
    let op = match head {
        Term::Const(cid, _) => env
            .get(*cid)
            .map(|d| d.name.clone())
            .unwrap_or_else(|| format!("#{cid}")),
        Term::Var(i) => format!("local #{i}"),
        _ => String::from("non-constant head"),
    };
    Wen4ElabError::new(
        E_REWRITE_UNSUPPORTED,
        format!("易 along a 整数/有理 equation: {what} under operator `{op}` is not supported"),
    )
}

fn eq_nat(l: Term, r: Term) -> Term {
    eq_ty(Level::one(), nat(), l, r)
}

fn symm_nat(x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
        vec![nat(), x, y, h],
    )
}

fn trans_nat(x: Term, y: Term, z: Term, h1: Term, h2: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
        vec![nat(), x, y, z, h1, h2],
    )
}

fn congr_nat(f: Term, x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
        vec![nat(), nat(), f, x, y, h],
    )
}

fn add_n(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_ADD), vec![a, b])
}

fn mul_n(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_MUL), vec![a, b])
}

fn ipos(z: &Term) -> Term {
    Term::app(Term::const_simple(CID_INT_POS), z.clone())
}

fn ineg(z: &Term) -> Term {
    Term::app(Term::const_simple(CID_INT_NEG_PART), z.clone())
}

fn arith_fail(what: &str) -> Wen4ElabError {
    Wen4ElabError::new("E-WEN4-TACTIC-ARITH-FAIL", format!("易 along a 整数/有理 equation: {what}"))
}

/// Proof of `old ≈ new` over `car`, where `new` is `old` with the hole `a` replaced by `b`;
/// `Ok(None)` when the two are syntactically equal (no hole below).
fn congr(
    env: &Env,
    ctx: &[LocalEntry],
    car: Carrier,
    old: &Term,
    new: &Term,
    hole: &Hole,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if old == new {
        return Ok(None);
    }
    if car == hole.car && *old == hole.a && *new == hole.b {
        return Ok(Some(hole.h.clone()));
    }
    let (oh, oargs) = old.collect_app_spine();
    let (nh, nargs) = new.collect_app_spine();
    let op = match oh {
        Term::Const(cid, _) if oh == nh && oargs.len() == nargs.len() => Some(*cid),
        _ => None,
    };
    let o: Vec<Term> = oargs.iter().map(|t| (*t).clone()).collect();
    let n: Vec<Term> = nargs.iter().map(|t| (*t).clone()).collect();
    match (car, op, o.len()) {
        (Carrier::Rat, Some(CID_SRAT_ADD | CID_SRAT_MUL), 2) => {
            let cx = congr(env, ctx, car, &o[0], &n[0], hole, budget)?.unwrap_or_else(|| srat_refl(o[0].clone()));
            let cy = congr(env, ctx, car, &o[1], &n[1], hole, budget)?.unwrap_or_else(|| srat_refl(o[1].clone()));
            let [x, y]: [Term; 2] = o.try_into().map_err(|_| arith_fail("arity"))?;
            let [x2, y2]: [Term; 2] = n.try_into().map_err(|_| arith_fail("arity"))?;
            Ok(Some(if op == Some(CID_SRAT_ADD) {
                srat_congr_add(x, x2, y, y2, cx, cy)
            } else {
                srat_congr_mul(x, x2, y, y2, cx, cy)
            }))
        }
        (Carrier::Rat, Some(CID_SRAT_NEG), 1) => {
            let Some(cx) = congr(env, ctx, car, &o[0], &n[0], hole, budget)? else {
                return Ok(None);
            };
            Ok(Some(srat_congr_neg(o[0].clone(), n[0].clone(), cx)))
        }
        (Carrier::Rat, Some(CID_SRAT_SUB | CID_SRAT_DIV | CID_SRAT_POW), _) => {
            // Definitional unfolding into `dsrat_add/neg/mul/inv`, one head at a time.
            let wo = whnf_srat_ops(env, ctx, old, budget)?;
            let wn = whnf_srat_ops(env, ctx, new, budget)?;
            if wo == *old {
                return Err(unsupported(env, oh, "a stuck definition"));
            }
            let pf = congr(env, ctx, car, &wo, &wn, hole, budget)?.unwrap_or_else(|| srat_refl(wo.clone()));
            Ok(Some(ascribe(dsrat_eq_ty(old.clone(), new.clone()), pf)))
        }
        (Carrier::Rat, Some(CID_SRAT_INV), 1) => {
            let (x, x2) = (&o[0], &n[0]);
            let Some(cx) = congr(env, ctx, car, x, x2, hole, budget)? else {
                return Ok(None);
            };
            Ok(Some(inv_congr(env, ctx, x, x2, cx, budget)?))
        }
        (Carrier::Int, Some(CID_INT_ADD | CID_INT_SUB | CID_INT_NEG), _) => {
            // Linear: the children's equations entail the node's by Farkas.
            let mut facts = Vec::new();
            for (x, x2) in o.iter().zip(n.iter()) {
                if let Some(cx) = congr(env, ctx, car, x, x2, hole, budget)? {
                    facts.push((cx, dint_eq_ty(x.clone(), x2.clone())));
                }
            }
            let goal = dint_eq_ty(old.clone(), new.clone());
            let pf = prove_linear_with_facts(env, ctx, &facts, &goal, budget)?
                .ok_or_else(|| arith_fail("linear congruence failed"))?;
            Ok(Some(pf))
        }
        (Carrier::Int, Some(CID_INT_MUL), 2) => {
            let cx = congr(env, ctx, car, &o[0], &n[0], hole, budget)?;
            let cy = congr(env, ctx, car, &o[1], &n[1], hole, budget)?;
            let (x, y, x2, y2) = (&o[0], &o[1], &n[0], &n[1]);
            match (cx, cy) {
                (None, None) => Ok(None),
                (Some(cx), None) => Ok(Some(int_mul_left(env, ctx, x, x2, y, cx, budget)?)),
                (None, Some(cy)) => Ok(Some(int_mul_right(env, ctx, x, y, y2, cy, budget)?)),
                (Some(cx), Some(cy)) => {
                    // `x·y ≈ x'·y ≈ x'·y'`, joined linearly over the product atoms.
                    let mid = apps(Term::const_simple(CID_INT_MUL), vec![x2.clone(), y.clone()]);
                    let p1 = int_mul_left(env, ctx, x, x2, y, cx, budget)?;
                    let p2 = int_mul_right(env, ctx, x2, y, y2, cy, budget)?;
                    let facts = vec![
                        (p1, dint_eq_ty(old.clone(), mid.clone())),
                        (p2, dint_eq_ty(mid, new.clone())),
                    ];
                    let goal = dint_eq_ty(old.clone(), new.clone());
                    let pf = prove_linear_with_facts(env, ctx, &facts, &goal, budget)?
                        .ok_or_else(|| arith_fail("product transitivity failed"))?;
                    Ok(Some(pf))
                }
            }
        }
        _ => Err(unsupported(env, oh, "the rewritten term occurs")),
    }
}

/// `inv x ≈ inv x'` from `cx : x ≈ x'`: with `x ≠ 0` (proved, or lifted from `x' ≠ 0`),
/// `x·inv x ≈ 1 ≈ x'·inv x' ≈ x·inv x'`, then cancel `x` (`dsrat_eq_of_mul_nonzero`).
fn inv_congr(
    env: &Env,
    ctx: &[LocalEntry],
    x: &Term,
    x2: &Term,
    cx: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let nz = match try_prove_dsrat_nonzero(env, ctx, x, budget, 0)? {
        Some(p) => p,
        None => match try_prove_dsrat_nonzero(env, ctx, x2, budget, 0)? {
            Some(p2) => lift_eq_to_nonzero(env, ctx, x, x2, p2, cx.clone(), budget)?,
            None => {
                return Err(Wen4ElabError::new(
                    "E-WEN4-DIFF-ZERO-DENOM",
                    "易 under 倒: the rewritten denominator is not provably nonzero",
                ))
            }
        },
    };
    let x2_x = srat_symm(x.clone(), x2.clone(), cx);
    let nz2 = lift_eq_to_nonzero(env, ctx, x2, x, nz.clone(), x2_x.clone(), budget)?;
    let (ix, ix2) = (srat_inv(x.clone()), srat_inv(x2.clone()));
    let x_ix = srat_mul(x.clone(), ix.clone());
    let x_ix2 = srat_mul(x.clone(), ix2.clone());
    let x2_ix2 = srat_mul(x2.clone(), ix2.clone());
    let mi = apps(Term::const_simple(CID_DSRAT_MUL_INV), vec![x.clone(), nz.clone()]);
    let mi2 = apps(Term::const_simple(CID_DSRAT_MUL_INV), vec![x2.clone(), nz2]);
    let c = srat_congr_mul(x2.clone(), x.clone(), ix2.clone(), ix2.clone(), x2_x, srat_refl(ix2.clone()));
    let one_to = srat_trans(
        srat_one(),
        x2_ix2.clone(),
        x_ix2.clone(),
        srat_symm(x2_ix2.clone(), srat_one(), mi2),
        c,
    );
    let h = srat_trans(x_ix, srat_one(), x_ix2, mi, one_to);
    Ok(apps(
        Term::const_simple(CID_DSRAT_EQ_OF_MUL_NONZERO),
        vec![x.clone(), ix, ix2, nz, h],
    ))
}

/// `DIntEq (x·y) (x'·y)` from `cx : DIntEq x x'`. With `U = pos x + neg x'`, `V = pos x' + neg x`
/// (`cx : U = V` unfolded): `pos(x·y) + neg(x'·y) = pos y·U + neg y·V → pos y·V + neg y·V →
/// pos y·V + neg y·U = pos(x'·y) + neg(x·y)` (semiring, congruence, congruence, semiring).
fn int_mul_left(
    env: &Env,
    ctx: &[LocalEntry],
    x: &Term,
    x2: &Term,
    y: &Term,
    cx: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let imul = |a: &Term, b: &Term| apps(Term::const_simple(CID_INT_MUL), vec![a.clone(), b.clone()]);
    let (old, new) = (imul(x, y), imul(x2, y));
    let u = add_n(ipos(x), ineg(x2));
    let v = add_n(ipos(x2), ineg(x));
    let pf = swap_two_products(env, ctx, ipos(y), ineg(y), u, v, cx, &old, &new, budget)?;
    Ok(ascribe(dint_eq_ty(old, new), pf))
}

/// `DIntEq (x·y) (x·y')` from `cy : DIntEq y y'`; mirror of [`int_mul_left`] with multipliers
/// `pos x`, `neg x` and `U = pos y + neg y'`, `V = pos y' + neg y`.
fn int_mul_right(
    env: &Env,
    ctx: &[LocalEntry],
    x: &Term,
    y: &Term,
    y2: &Term,
    cy: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let imul = |a: &Term, b: &Term| apps(Term::const_simple(CID_INT_MUL), vec![a.clone(), b.clone()]);
    let (old, new) = (imul(x, y), imul(x, y2));
    let u = add_n(ipos(y), ineg(y2));
    let v = add_n(ipos(y2), ineg(y));
    let pf = swap_two_products(env, ctx, ipos(x), ineg(x), u, v, cy, &old, &new, budget)?;
    Ok(ascribe(dint_eq_ty(old, new), pf))
}

/// `DEq DNat (pos old + neg new) (pos new + neg old)` through `m1·U + m2·V` and `m1·V + m2·U`,
/// given `e : U = V`.
#[allow(clippy::too_many_arguments)]
fn swap_two_products(
    env: &Env,
    ctx: &[LocalEntry],
    m1: Term,
    m2: Term,
    u: Term,
    v: Term,
    e: Term,
    old: &Term,
    new: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let lhs = dint_eq_lhs_nat(old, new);
    let rhs = dint_eq_lhs_nat(new, old);
    let e = ascribe(eq_nat(u.clone(), v.clone()), e);
    let m1_1 = m1.shift(1, 0, budget)?;
    let m2_1 = m2.shift(1, 0, budget)?;
    let v_1 = v.shift(1, 0, budget)?;
    let p1 = add_n(mul_n(m1.clone(), u.clone()), mul_n(m2.clone(), v.clone()));
    let p2 = add_n(mul_n(m1.clone(), v.clone()), mul_n(m2.clone(), v.clone()));
    let p3 = add_n(mul_n(m1, v.clone()), mul_n(m2, u.clone()));
    let s1 = prove_term_semiring_eq_keep_var_den(env, ctx, &lhs, &p1, budget)?
        .ok_or_else(|| arith_fail("product expansion failed"))?;
    let f1 = Term::lam(
        RoleSlot::Value,
        nat(),
        add_n(mul_n(m1_1.clone(), Term::Var(0)), mul_n(m2_1.clone(), v_1.clone())),
    );
    let s2 = congr_nat(f1, u.clone(), v.clone(), e.clone());
    let f2 = Term::lam(
        RoleSlot::Value,
        nat(),
        add_n(mul_n(m1_1, v_1), mul_n(m2_1, Term::Var(0))),
    );
    let s3 = congr_nat(f2, v.clone(), u.clone(), symm_nat(u, v, e));
    let s4 = prove_term_semiring_eq_keep_var_den(env, ctx, &p3, &rhs, budget)?
        .ok_or_else(|| arith_fail("product contraction failed"))?;
    let tail = trans_nat(p2.clone(), p3.clone(), rhs.clone(), s3, s4);
    let mid = trans_nat(p1.clone(), p2, rhs.clone(), s2, tail);
    Ok(trans_nat(lhs, p1, rhs, s1, mid))
}

fn as_implication(t: &Term) -> Option<(Term, Term)> {
    match t {
        Term::Pi { dom, cod, .. } => Some((dom.as_ref().clone(), cod.as_ref().clone())),
        Term::App(f, p) if matches!(f.as_ref(), Term::Const(CID_NOT, _)) => {
            Some((p.as_ref().clone(), Term::const_simple(CID_FALSE)))
        }
        _ => None,
    }
}

fn as_conjunction(t: &Term) -> Option<(Term, Term)> {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_AND, _), [p, q]) => Some(((*p).clone(), (*q).clone())),
        _ => None,
    }
}

fn mentions_var0(t: &Term) -> bool {
    fn go(t: &Term, d: u32) -> bool {
        match t {
            Term::Var(i) => *i == d,
            Term::Sort(_) | Term::Const(..) => false,
            Term::Pi { dom, cod: b, .. } | Term::Lam { dom, body: b, .. } => go(dom, d) || go(b, d + 1),
            Term::App(f, a) => go(f, d) || go(a, d),
            Term::Let { dom, val, body } => go(dom, d) || go(val, d) || go(body, d + 1),
            Term::Quote { inner, .. } => go(inner, d),
        }
    }
    go(t, 0)
}

/// From `have_pf : have` derive `want`, where the two propositions differ only by the hole
/// (`want` holds `a` when `want_is_old`, else `b`).
#[allow(clippy::too_many_arguments)]
fn convert(
    env: &Env,
    ctx: &[LocalEntry],
    have: &Term,
    have_pf: Term,
    want: &Term,
    want_is_old: bool,
    hole: &Hole,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    if have == want {
        return Ok(have_pf);
    }
    if let (Some((cw, rw, wl, wr)), Some((ch, rh, hl, hr))) = (classify_rel(want), classify_rel(have)) {
        if cw == ch && rw == rh {
            let (ol, nl) = if want_is_old { (&wl, &hl) } else { (&hl, &wl) };
            let (or, nr) = if want_is_old { (&wr, &hr) } else { (&hr, &wr) };
            let cl = congr(env, ctx, cw, ol, nl, hole, budget)?;
            let cr = congr(env, ctx, cw, or, nr, hole, budget)?;
            if cw == Carrier::Rat && rw == Rel::Eq {
                // `wl ≈ hl ≈ hr ≈ wr` by the setoid lemmas (no linearization of opaque atoms).
                let orient = |c: Option<Term>, w: &Term, h: &Term| match c {
                    None => srat_refl(w.clone()),
                    Some(p) if want_is_old => p,
                    Some(p) => srat_symm(h.clone(), w.clone(), p),
                };
                let cl_w = orient(cl, &wl, &hl);
                let cr_w = orient(cr, &wr, &hr);
                let hr_wr = srat_symm(wr.clone(), hr.clone(), cr_w);
                let inner = srat_trans(hl.clone(), hr.clone(), wr.clone(), have_pf, hr_wr);
                return Ok(ascribe(want.clone(), srat_trans(wl, hl, wr, cl_w, inner)));
            }
            let mut facts = vec![(have_pf, have.clone())];
            if let Some(p) = cl {
                facts.push((p, carrier_eq(cw, ol.clone(), nl.clone())));
            }
            if let Some(p) = cr {
                facts.push((p, carrier_eq(cw, or.clone(), nr.clone())));
            }
            return prove_linear_with_facts(env, ctx, &facts, want, budget)?
                .ok_or_else(|| arith_fail("linear transport of the relation failed"));
        }
    }
    if let (Some((wd, wc)), Some((hd, hc))) = (as_implication(want), as_implication(have)) {
        if mentions_var0(&wc) || mentions_var0(&hc) {
            return Err(Wen4ElabError::new(
                E_REWRITE_UNSUPPORTED,
                "易 along a 整数/有理 equation: a dependent implication is not supported",
            ));
        }
        // `λ (p : wd). convert(have_pf (convert p : hd)) : wc`; the antecedent goes the other way.
        let mut ctx2 = ctx.to_vec();
        ctx2.push(LocalEntry {
            ty: wd.clone(),
            val: None,
        });
        let hole1 = hole.shift1(budget)?;
        let wd1 = wd.shift(1, 0, budget)?;
        let hd1 = hd.shift(1, 0, budget)?;
        let arg = convert(env, &ctx2, &wd1, Term::Var(0), &hd1, !want_is_old, &hole1, budget)?;
        let applied = Term::app(have_pf.shift(1, 0, budget)?, arg);
        let body = convert(env, &ctx2, &hc, applied, &wc, want_is_old, &hole1, budget)?;
        return Ok(Term::lam(RoleSlot::Premise, wd, body));
    }
    if let (Some((wa, wb)), Some((ha, hb))) = (as_conjunction(want), as_conjunction(have)) {
        let left = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![ha.clone(), hb.clone(), have_pf.clone()],
        );
        let right = apps(Term::const_simple(CID_AND_RIGHT), vec![ha.clone(), hb.clone(), have_pf]);
        let pa = convert(env, ctx, &ha, left, &wa, want_is_old, hole, budget)?;
        let pb = convert(env, ctx, &hb, right, &wb, want_is_old, hole, budget)?;
        return Ok(apps(Term::const_simple(CID_AND_CONJ), vec![wa, wb, pa, pb]));
    }
    let head = want.collect_app_spine().0.clone();
    Err(unsupported(env, &head, "a goal that is not a 不逾/严不及/同 relation, implication, negation or conjunction"))
}

/// Recover the stated goal `old_goal` (`M[a]`) from `new_pf : new_goal` (`M[b]`).
pub(crate) fn transport_rewrite(
    env: &Env,
    ctx: &[LocalEntry],
    old_goal: &Term,
    new_goal: &Term,
    new_pf: Term,
    hole: &Hole,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    convert(env, ctx, new_goal, new_pf, old_goal, true, hole, budget)
}
