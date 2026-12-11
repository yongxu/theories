//! Zero-axiom `DInt` & `DSRat` (signed rational + `Dual_Q` differential) prover.
//!
//! Unfolds `Dual_Q` (`CID 156..163`), `dsrat_sub`, `dsrat_div`, and bounded `dsrat_pow`
//! definitionally into `{dsrat_add, dsrat_neg, dsrat_mul, dsrat_inv}`, discharges EVERY
//! inverted denominator semantically (`prove_dsrat_nonzero`, failing closed with
//! `E-WEN4-DIFF-ZERO-DENOM` when missing), clears all denominators via
//! `CID_DSRAT_MUL_INV` / `CID_DSRAT_EQ_OF_MUL_NONZERO`, and discharges the remaining
//! denominator-free polynomial identity in 0-ax μCIC via `prove_term_semiring_eq_keep_var_den`.

use alloc::{vec, vec::Vec};
use daoli_kernel_v2::{
    is_def_eq_with_ctx, whnf_with_ctx, ConstId, Env, KernelBudget, Level,
    LocalEntry, RoleSlot, Term,
};

use crate::diff_expr::prove_term_semiring_eq_keep_var_den;
use crate::error::Wen4ElabError;
use crate::prelude::{
    apps, dsrat, dsrat_eq_ty, dsrat_lt_ty, eq_refl, eq_ty, nat, succ, zero, CID_ADD, CID_DSRAT_EQ_CONGR_ADD,
    CID_DSRAT_EQ_CONGR_MUL, CID_DSRAT_EQ_CONGR_NEG, CID_DSRAT_EQ_OF_MUL_NONZERO, CID_DSRAT_EQ_REFL,
    CID_DSRAT_EQ_SYMM, CID_DSRAT_EQ_TRANS, CID_DSRAT_LT_NE_ZERO, CID_DSRAT_MUL_INV,
    CID_DSRAT_NEG_LT_NE_ZERO, CID_DSRAT_NONZERO_MUL, CID_DUAL_Q_ADD, CID_DUAL_Q_FST,
    CID_DUAL_Q_INV, CID_DUAL_Q_MUL, CID_DUAL_Q_NEG, CID_DUAL_Q_POW, CID_DUAL_Q_SND,
    CID_DUAL_Q_SUB, CID_EQ_CONGR_ARG, CID_EQ_REC, CID_EQ_SYMM, CID_EQ_TRANS, CID_INT_EQ,
    CID_INT_MUL,
    CID_INT_NEG_PART, CID_INT_OF_NAT, CID_INT_POS, CID_INT_SUB,
    CID_NAT_REC, CID_PAIR0_MK, CID_PAIR0_REC, CID_SRAT_ADD, CID_SRAT_DEN_VAL, CID_SRAT_DIV,
    CID_SRAT_INV, CID_SRAT_LT, CID_SRAT_MUL, CID_SRAT_NEG, CID_SRAT_NUM, CID_SRAT_OF_NAT,
    CID_SRAT_POW, CID_SRAT_SUB, CID_SUCC, CID_SUCC_NE_ZERO, CID_ZERO, USER_CONST_FLOOR,
};

#[inline]
fn add_nat(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_ADD), vec![a, b])
}

#[inline]
fn srat_zero() -> Term {
    Term::app(Term::const_simple(CID_SRAT_OF_NAT), zero())
}

#[inline]
pub(crate) fn srat_one() -> Term {
    Term::app(Term::const_simple(CID_SRAT_OF_NAT), succ(zero()))
}

#[inline]
fn srat_add(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_SRAT_ADD), vec![a, b])
}

#[inline]
fn srat_neg(a: Term) -> Term {
    Term::app(Term::const_simple(CID_SRAT_NEG), a)
}

#[inline]
pub(crate) fn srat_mul(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_SRAT_MUL), vec![a, b])
}

#[inline]
pub(crate) fn srat_refl(a: Term) -> Term {
    Term::app(Term::const_simple(CID_DSRAT_EQ_REFL), a)
}

#[inline]
pub(crate) fn srat_symm(a: Term, b: Term, h: Term) -> Term {
    apps(Term::const_simple(CID_DSRAT_EQ_SYMM), vec![a, b, h])
}

#[inline]
pub(crate) fn srat_trans(a: Term, b: Term, c: Term, h1: Term, h2: Term) -> Term {
    apps(
        Term::const_simple(CID_DSRAT_EQ_TRANS),
        vec![a, b, c, h1, h2],
    )
}

#[inline]
pub(crate) fn srat_congr_neg(a: Term, b: Term, h: Term) -> Term {
    apps(Term::const_simple(CID_DSRAT_EQ_CONGR_NEG), vec![a, b, h])
}

#[inline]
pub(crate) fn srat_congr_add(a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term) -> Term {
    apps(
        Term::const_simple(CID_DSRAT_EQ_CONGR_ADD),
        vec![a1, a2, b1, b2, ha, hb],
    )
}

#[inline]
pub(crate) fn srat_congr_mul(a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term) -> Term {
    apps(
        Term::const_simple(CID_DSRAT_EQ_CONGR_MUL),
        vec![a1, a2, b1, b2, ha, hb],
    )
}

pub fn decompose_dint_eq(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(CID_INT_EQ, _)) && args.len() == 2 {
        Some((args[0], args[1]))
    } else {
        None
    }
}

pub fn decompose_dsrat_eq(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(c, _) if *c == crate::prelude::CID_SRAT_EQ) && args.len() == 2 {
        Some((args[0], args[1]))
    } else {
        None
    }
}

fn decompose_ground_nat(t: &Term) -> Option<u32> {
    let mut cur = t;
    let mut n = 0u32;
    loop {
        match cur {
            Term::Const(CID_ZERO, _) => return Some(n),
            Term::App(f, a) if matches!(**f, Term::Const(CID_SUCC, _)) => {
                n = n.checked_add(1)?;
                cur = a;
            }
            _ => return None,
        }
    }
}

fn srat_eq_lhs_nat(a: &Term, b: &Term) -> Term {
    add_nat(
        Term::app(
            Term::const_simple(CID_INT_POS),
            apps(
                Term::const_simple(CID_INT_MUL),
                vec![
                    Term::app(Term::const_simple(CID_SRAT_NUM), a.clone()),
                    Term::app(
                        Term::const_simple(CID_INT_OF_NAT),
                        Term::app(Term::const_simple(CID_SRAT_DEN_VAL), b.clone()),
                    ),
                ],
            ),
        ),
        Term::app(
            Term::const_simple(CID_INT_NEG_PART),
            apps(
                Term::const_simple(CID_INT_MUL),
                vec![
                    Term::app(Term::const_simple(CID_SRAT_NUM), b.clone()),
                    Term::app(
                        Term::const_simple(CID_INT_OF_NAT),
                        Term::app(Term::const_simple(CID_SRAT_DEN_VAL), a.clone()),
                    ),
                ],
            ),
        ),
    )
}

pub(crate) fn dint_eq_lhs_nat(a: &Term, b: &Term) -> Term {
    add_nat(
        Term::app(Term::const_simple(CID_INT_POS), a.clone()),
        Term::app(Term::const_simple(CID_INT_NEG_PART), b.clone()),
    )
}

/// Prove `DIntEq lhs rhs` in 0-ax μCIC via `prove_term_semiring_eq_keep_var_den`.
pub fn prove_dint_eq_with_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let nl = dint_eq_lhs_nat(lhs, rhs);
    let nr = dint_eq_lhs_nat(rhs, lhs);
    prove_term_semiring_eq_keep_var_den(env, ctx, &nl, &nr, budget)
}

/// `true` iff `t` mentions a de Bruijn variable that is free at binder depth `depth`.
pub(crate) fn has_loose_var(t: &Term, depth: u32) -> bool {
    match t {
        Term::Var(i) => *i >= depth,
        Term::Sort(_) | Term::Const(..) => false,
        Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
            has_loose_var(dom, depth) || has_loose_var(body, depth + 1)
        }
        Term::App(f, a) => has_loose_var(f, depth) || has_loose_var(a, depth),
        Term::Let { dom, val, body } => {
            has_loose_var(dom, depth) || has_loose_var(val, depth) || has_loose_var(body, depth + 1)
        }
        Term::Quote { inner, .. } => has_loose_var(inner, depth),
    }
}

/// Replace every maximal non-ring `DSRat` subterm that mentions a free variable by a fresh
/// abstract atom (`Var(k - 1 - j)` for the `j`-th atom of `k`), descending only through
/// `dsrat_add/sub/mul/neg`. Closed subterms (literals) stay in place.
fn abstract_srat_atoms(t: &Term, atoms: &mut Vec<Term>) -> Term {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_SRAT_ADD | CID_SRAT_SUB | CID_SRAT_MUL, _), [a, b]) => {
            let na = abstract_srat_atoms(a, atoms);
            let nb = abstract_srat_atoms(b, atoms);
            apps(hd.clone(), vec![na, nb])
        }
        (Term::Const(CID_SRAT_NEG, _), [a]) => Term::app(hd.clone(), abstract_srat_atoms(a, atoms)),
        _ if !has_loose_var(t, 0) => t.clone(),
        _ => {
            let j = match atoms.iter().position(|x| x == t) {
                Some(j) => j,
                None => {
                    atoms.push(t.clone());
                    atoms.len() - 1
                }
            };
            // Placeholder index; renumbered once the atom count `k` is known.
            Term::Var(u32::MAX - j as u32)
        }
    }
}

fn renumber_atoms(t: &Term, k: u32) -> Term {
    match t {
        Term::Var(i) if *i > u32::MAX - k => Term::Var(k - 1 - (u32::MAX - *i)),
        Term::App(f, a) => Term::app(renumber_atoms(f, k), renumber_atoms(a, k)),
        other => other.clone(),
    }
}

/// `(fun (h : ty) => h) pf : ty` — pins the inferred type syntactically so instantiating a
/// generic lemma never forces the kernel to re-reduce its atoms.
pub(crate) fn ascribe(ty: Term, pf: Term) -> Term {
    Term::app(Term::lam(RoleSlot::Premise, ty, Term::Var(0)), pf)
}

/// Prove denominator-free `DSRatEq lhs rhs` in 0-ax μCIC.
///
/// Every opaque `DSRat` atom (variables, `dsrat_inv d`, user terms) is first abstracted into a
/// fresh variable, so the `DNat` semiring identity is decided over `pos/neg (num v)` and
/// `den_val v` atoms only (compound `den_val` factor definitionally into products of atomic
/// `den_val`s inside `prove_term_semiring_eq_keep_var_den`). The generic proof is ascribed its
/// `DSRatEq` type and applied to the atoms, so the kernel checks it once over plain variables.
pub fn prove_dsrat_poly_eq(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let mut atoms = Vec::new();
    let al = abstract_srat_atoms(lhs, &mut atoms);
    let ar = abstract_srat_atoms(rhs, &mut atoms);
    let k = atoms.len() as u32;
    let gl = renumber_atoms(&al, k);
    let gr = renumber_atoms(&ar, k);
    let gctx = vec![
        LocalEntry {
            ty: dsrat(),
            val: None,
        };
        atoms.len()
    ];
    let nl = srat_eq_lhs_nat(&gl, &gr);
    let nr = srat_eq_lhs_nat(&gr, &gl);
    if let Some(pf) = prove_term_semiring_eq_keep_var_den(env, &gctx, &nl, &nr, budget)? {
        let mut lam = ascribe(dsrat_eq_ty(gl, gr), pf);
        for _ in 0..k {
            lam = Term::lam(RoleSlot::Value, dsrat(), lam);
        }
        return Ok(Some(ascribe(
            dsrat_eq_ty(lhs.clone(), rhs.clone()),
            apps(lam, atoms),
        )));
    }
    // Fallback: atoms whose ring structure lives below `DSRat` (e.g. `dsrat_of_nat n`).
    let nl = srat_eq_lhs_nat(lhs, rhs);
    let nr = srat_eq_lhs_nat(rhs, lhs);
    Ok(prove_term_semiring_eq_keep_var_den(env, ctx, &nl, &nr, budget)?
        .map(|pf| ascribe(dsrat_eq_ty(lhs.clone(), rhs.clone()), pf)))
}

fn should_unfold_in_srat_norm(cid: ConstId) -> bool {
    cid >= USER_CONST_FLOOR
        || matches!(
            cid,
            CID_DUAL_Q_FST
                | CID_DUAL_Q_SND
                | CID_DUAL_Q_ADD
                | CID_DUAL_Q_NEG
                | CID_DUAL_Q_SUB
                | CID_DUAL_Q_MUL
                | CID_DUAL_Q_INV
                | CID_DUAL_Q_POW
                | CID_SRAT_SUB
                | CID_SRAT_DIV
                | CID_SRAT_POW
                | CID_INT_SUB
        )
}

/// Head-reduce β/Let/ι(DPair0.rec, DNat.rec)/δ(Dual_Q, sub, div, pow, user Defs) without unfolding
/// `dsrat_add/neg/mul/inv` or `DSRat` constructors.
pub(crate) fn whnf_srat_ops(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let mut cur = term.clone();
    for _ in 0..512 {
        budget.charge_step()?;
        let (hd, args) = cur.collect_app_spine();
        match hd {
            Term::Lam { body, .. } if !args.is_empty() => {
                let mut next = body.subst_var(0, args[0], budget)?;
                for a in &args[1..] {
                    next = Term::app(next, (*a).clone());
                }
                cur = next;
                continue;
            }
            Term::Let { val, body, .. } if args.is_empty() => {
                cur = body.subst_var(0, val, budget)?;
                continue;
            }
            Term::Var(db) if args.is_empty() => {
                let idx = ctx.len().checked_sub(1 + *db as usize);
                if let Some(i) = idx {
                    if let Some(val) = &ctx[i].val {
                        cur = val.shift(*db + 1, 0, budget)?;
                        continue;
                    }
                }
                break;
            }
            Term::Const(cid, _) => {
                if *cid == CID_PAIR0_REC && args.len() >= 5 {
                    let major = whnf_srat_ops(env, ctx, args[4], budget)?;
                    let (mh, margs) = major.collect_app_spine();
                    if matches!(mh, Term::Const(CID_PAIR0_MK, _)) && margs.len() == 4 {
                        let mut next = apps(args[3].clone(), vec![margs[2].clone(), margs[3].clone()]);
                        for extra in &args[5..] {
                            next = Term::app(next, (*extra).clone());
                        }
                        cur = next;
                        continue;
                    }
                }
                if *cid == CID_NAT_REC && args.len() >= 4 {
                    let mut major = whnf_srat_ops(env, ctx, args[3], budget)?;
                    // A `dadd a b` major (e.g. the exponent of `x^(n + k)`) is exposed as
                    // `succ (dadd a c)` / `a` when `b` is `succ c` / `0`; a stuck `a` replaces the
                    // major so that `x^(n + 0)` and `x^n` normalise to the same atom.
                    if let Some(m) = whnf_dadd_major(env, ctx, &major, budget)? {
                        let (mh, _) = m.collect_app_spine();
                        if !matches!(mh, Term::Const(CID_ZERO | CID_SUCC, _)) {
                            let mut next = apps(hd.clone(), vec![args[0].clone(), args[1].clone(), args[2].clone(), m]);
                            for extra in &args[4..] {
                                next = Term::app(next, (*extra).clone());
                            }
                            cur = next;
                            continue;
                        }
                        major = m;
                    }
                    let (mh, margs) = major.collect_app_spine();
                    if matches!(mh, Term::Const(CID_ZERO, _)) && margs.is_empty() {
                        let mut next = args[1].clone();
                        for extra in &args[4..] {
                            next = Term::app(next, (*extra).clone());
                        }
                        cur = next;
                        continue;
                    }
                    if matches!(mh, Term::Const(CID_SUCC, _)) && margs.len() == 1 {
                        let n_prev = margs[0].clone();
                        let rec_rec = Term::app(
                            Term::app(
                                Term::app(Term::app(hd.clone(), args[0].clone()), args[1].clone()),
                                args[2].clone(),
                            ),
                            n_prev.clone(),
                        );
                        let mut next = apps(args[2].clone(), vec![n_prev, rec_rec]);
                        for extra in &args[4..] {
                            next = Term::app(next, (*extra).clone());
                        }
                        cur = next;
                        continue;
                    }
                }
                if should_unfold_in_srat_norm(*cid) {
                    if let Some(decl) = env.get(*cid) {
                        if let daoli_kernel_v2::DeclKindV2::Def {
                            val,
                            transparent: true,
                        } = &decl.kind
                        {
                            let mut next = val.clone();
                            for a in args {
                                next = Term::app(next, a.clone());
                            }
                            cur = next;
                            continue;
                        }
                    }
                }
                break;
            }
            _ => break,
        }
    }
    Ok(cur)
}

/// `dadd a b` with `b` reducing to `0` / `succ c` is definitionally `a` / `succ (dadd a c)`
/// (`dadd` recurses on its right argument); `None` when `t` is not such a `dadd`.
fn whnf_dadd_major(
    env: &Env,
    ctx: &[LocalEntry],
    t: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let (hd, args) = t.collect_app_spine();
    let (Term::Const(CID_ADD, _), [a, b]) = (hd, args.as_slice()) else {
        return Ok(None);
    };
    let b = whnf_srat_ops(env, ctx, b, budget)?;
    let b = whnf_dadd_major(env, ctx, &b, budget)?.unwrap_or(b);
    let (bh, bargs) = b.collect_app_spine();
    match (bh, bargs.as_slice()) {
        (Term::Const(CID_ZERO, _), []) => {
            let a = whnf_srat_ops(env, ctx, a, budget)?;
            Ok(Some(whnf_dadd_major(env, ctx, &a, budget)?.unwrap_or(a)))
        }
        (Term::Const(CID_SUCC, _), [c]) => Ok(Some(succ(add_nat((*a).clone(), (*c).clone())))),
        _ => Ok(None),
    }
}

fn deq_dsrat_trans(x: Term, y: Term, z: Term, h1: Term, h2: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
        vec![dsrat(), x, y, z, h1, h2],
    )
}

fn deq_dsrat_congr(f: Term, x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
        vec![dsrat(), dsrat(), f, x, y, h],
    )
}

/// Compose optional Leibniz steps `x = y` and `y = z` (`None` = syntactic identity).
fn deq_then(x: &Term, y: &Term, z: &Term, h1: Option<Term>, h2: Option<Term>) -> Option<Term> {
    match (h1, h2) {
        (None, h) | (h, None) => h,
        (Some(h1), Some(h2)) => Some(deq_dsrat_trans(x.clone(), y.clone(), z.clone(), h1, h2)),
    }
}

/// Recursively normalize `Dual_Q`, `dsrat_sub`, `dsrat_div`, `dsrat_pow` into
/// `{dsrat_add, dsrat_neg, dsrat_mul, dsrat_inv}`, returning the normal form together with a
/// Leibniz proof `DEq DSRat term norm` (`None` when nothing changed).
///
/// The proof is congruence-structured: every `refl` step relates a term to one of its own head
/// reducts, so the kernel's whnf-first conversion meets syntactic equality after a few head steps
/// instead of expanding whole `DNat` encodings on both sides.
pub fn normalize_srat_term_pf(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<(Term, Option<Term>), Wen4ElabError> {
    let head_norm = whnf_srat_ops(env, ctx, term, budget)?;
    let e_head = if head_norm == *term {
        None
    } else {
        Some(eq_refl(Level::one(), dsrat(), term.clone()))
    };
    let (hd, args) = head_norm.collect_app_spine();
    let (out, e_args) = match (hd, args.as_slice()) {
        (Term::Const(c, _), [a, b]) if *c == CID_SRAT_ADD || *c == CID_SRAT_MUL => {
            let (na, ea) = normalize_srat_term_pf(env, ctx, a, budget)?;
            let (nb, eb) = normalize_srat_term_pf(env, ctx, b, budget)?;
            let mid = apps(hd.clone(), vec![na.clone(), (*b).clone()]);
            let out = apps(hd.clone(), vec![na.clone(), nb.clone()]);
            // `op a b = op na b` via `fun z => op z b`; `op na b = op na nb` via `op na`.
            let s1 = ea.map(|ea| -> Result<Term, Wen4ElabError> {
                let f = Term::lam(
                    RoleSlot::Value,
                    dsrat(),
                    apps(hd.clone(), vec![Term::Var(0), (*b).shift(1, 0, budget)?]),
                );
                Ok(deq_dsrat_congr(f, (*a).clone(), na.clone(), ea))
            });
            let s1 = s1.transpose()?;
            let s2 = eb.map(|eb| {
                deq_dsrat_congr(Term::app(hd.clone(), na.clone()), (*b).clone(), nb.clone(), eb)
            });
            (out.clone(), deq_then(&head_norm, &mid, &out, s1, s2))
        }
        (Term::Const(c, _), [a]) if *c == CID_SRAT_NEG || *c == CID_SRAT_INV => {
            let (na, ea) = normalize_srat_term_pf(env, ctx, a, budget)?;
            let out = Term::app(hd.clone(), na.clone());
            let e = ea.map(|ea| deq_dsrat_congr(hd.clone(), (*a).clone(), na, ea));
            (out, e)
        }
        _ => (head_norm.clone(), None),
    };
    Ok((out.clone(), deq_then(term, &head_norm, &out, e_head, e_args)))
}

/// Normal form only (see `normalize_srat_term_pf`).
pub fn normalize_srat_term(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    Ok(normalize_srat_term_pf(env, ctx, term, budget)?.0)
}

fn collect_invs_postorder(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    out: &mut Vec<Term>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let (hd, args) = term.collect_app_spine();
    for a in &args {
        collect_invs_postorder(env, ctx, a, out, budget)?;
    }
    if matches!(hd, Term::Const(CID_SRAT_INV, _)) && args.len() == 1 {
        let d = args[0];
        let mut exists = false;
        for existing in out.iter() {
            if is_def_eq_with_ctx(env, ctx, existing, d, budget)? {
                exists = true;
                break;
            }
        }
        if !exists {
            out.push(d.clone());
        }
    }
    Ok(())
}

fn decompose_not_term(t: &Term) -> Option<Term> {
    match t {
        Term::App(f, a) if matches!(**f, Term::Const(crate::prelude::CID_NOT, _)) => {
            Some(a.as_ref().clone())
        }
        Term::Pi { dom, cod, .. } if matches!(**cod, Term::Const(crate::prelude::CID_FALSE, _)) => {
            Some(dom.as_ref().clone())
        }
        _ => None,
    }
}

fn decompose_dsrat_lt(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(CID_SRAT_LT, _)) && args.len() == 2 {
        Some((args[0], args[1]))
    } else {
        None
    }
}

pub(crate) fn lift_eq_to_nonzero(
    _env: &Env,
    _ctx: &[LocalEntry],
    d: &Term,
    wit: &Term,
    pf_wit_ne_zero: Term,
    pf_d_eq_wit: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let d_s = d.shift(1, 0, budget)?;
    let wit_s = wit.shift(1, 0, budget)?;
    let z_s = srat_zero();
    let eq_sym = srat_symm(d_s.clone(), wit_s.clone(), pf_d_eq_wit.shift(1, 0, budget)?);
    let eq_trans = srat_trans(wit_s, d_s.clone(), z_s.clone(), eq_sym, Term::Var(0));
    let body = Term::app(pf_wit_ne_zero.shift(1, 0, budget)?, eq_trans);
    Ok(Term::lam(
        RoleSlot::Premise,
        dsrat_eq_ty(d.clone(), srat_zero()),
        body,
    ))
}

fn prove_ground_dsrat_nonzero(
    env: &Env,
    ctx: &[LocalEntry],
    d: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let lhs_nat = srat_eq_lhs_nat(d, &srat_zero());
    let rhs_nat = srat_eq_lhs_nat(&srat_zero(), d);
    let wl = whnf_with_ctx(env, ctx, &lhs_nat, budget)?;
    let wr = whnf_with_ctx(env, ctx, &rhs_nat, budget)?;
    if let (Some(va), Some(vb)) = (decompose_ground_nat(&wl), decompose_ground_nat(&wr)) {
        if va > vb {
            let (hd, args) = wl.collect_app_spine();
            if matches!(hd, Term::Const(CID_SUCC, _)) && args.len() == 1 {
                let body = apps(
                    Term::const_simple(CID_SUCC_NE_ZERO),
                    vec![args[0].clone(), Term::Var(0)],
                );
                return Ok(Some(Term::lam(
                    RoleSlot::Premise,
                    dsrat_eq_ty(d.clone(), srat_zero()),
                    body,
                )));
            }
        } else if vb > va {
            let (hd, args) = wr.collect_app_spine();
            if matches!(hd, Term::Const(CID_SUCC, _)) && args.len() == 1 {
                let pred = args[0].clone();
                let h_sym = apps(
                    Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                    vec![nat(), wl, wr.clone(), Term::Var(0)],
                );
                let body = apps(
                    Term::const_simple(CID_SUCC_NE_ZERO),
                    vec![pred, h_sym],
                );
                return Ok(Some(Term::lam(
                    RoleSlot::Premise,
                    dsrat_eq_ty(d.clone(), srat_zero()),
                    body,
                )));
            }
        }
    }
    Ok(None)
}

/// Semantically prove `¬(DSRatEq d 0)`. Returns `Ok(None)` if no constructive proof exists.
pub fn try_prove_dsrat_nonzero(
    env: &Env,
    ctx: &[LocalEntry],
    d: &Term,
    budget: &mut KernelBudget,
    depth: usize,
) -> Result<Option<Term>, Wen4ElabError> {
    if depth > 16 {
        return Ok(None);
    }

    // 1. Ground rational nonzero (`wl != wr` under WHNF).
    if let Some(pf) = prove_ground_dsrat_nonzero(env, ctx, d, budget)? {
        return Ok(Some(pf));
    }

    // 2. Context hypotheses (`not (DSRatEq a 0)`, `DSRatLt 0 a`, `DSRatLt a 0`).
    for db in 0..ctx.len() {
        let idx = ctx.len() - 1 - db;
        let ty = ctx[idx].entry_ty_shifted(db as u32, budget)?;
        let wit_term = Term::Var(db as u32);
        let tw = whnf_with_ctx(env, ctx, &ty, budget)?;
        if let Some(inner) = decompose_not_term(&ty).or_else(|| decompose_not_term(&tw)) {
            if let Some((a, b)) = decompose_dsrat_eq(&inner) {
                if prove_dsrat_poly_eq(env, ctx, b, &srat_zero(), budget)?.is_some() {
                    if is_def_eq_with_ctx(env, ctx, d, a, budget)? {
                        if is_def_eq_with_ctx(env, ctx, b, &srat_zero(), budget)? {
                            return Ok(Some(wit_term));
                        }
                    }
                    if let Some(pf_d_a) = prove_dsrat_poly_eq(env, ctx, d, a, budget)? {
                        let pf_b_0 = prove_dsrat_poly_eq(env, ctx, b, &srat_zero(), budget)?.unwrap();
                        let a_s = a.shift(1, 0, budget)?;
                        let b_s = b.shift(1, 0, budget)?;
                        let pf_a_ne_0 = Term::lam(
                            RoleSlot::Premise,
                            dsrat_eq_ty(a.clone(), srat_zero()),
                            Term::app(
                                wit_term.shift(1, 0, budget)?,
                                srat_trans(
                                    a_s,
                                    srat_zero(),
                                    b_s,
                                    Term::Var(0),
                                    srat_symm(
                                        b.shift(1, 0, budget)?,
                                        srat_zero(),
                                        pf_b_0.shift(1, 0, budget)?,
                                    ),
                                ),
                            ),
                        );
                        return Ok(Some(lift_eq_to_nonzero(
                            env, ctx, d, a, pf_a_ne_0, pf_d_a, budget,
                        )?));
                    }
                }
                if prove_dsrat_poly_eq(env, ctx, a, &srat_zero(), budget)?.is_some() {
                    if let Some(pf_d_b) = prove_dsrat_poly_eq(env, ctx, d, b, budget)? {
                        let pf_a_0 = prove_dsrat_poly_eq(env, ctx, a, &srat_zero(), budget)?.unwrap();
                        let a_s = a.shift(1, 0, budget)?;
                        let b_s = b.shift(1, 0, budget)?;
                        let pf_b_ne_0 = Term::lam(
                            RoleSlot::Premise,
                            dsrat_eq_ty(b.clone(), srat_zero()),
                            Term::app(
                                wit_term.shift(1, 0, budget)?,
                                srat_trans(
                                    a_s,
                                    srat_zero(),
                                    b_s.clone(),
                                    pf_a_0.shift(1, 0, budget)?,
                                    srat_symm(b_s, srat_zero(), Term::Var(0)),
                                ),
                            ),
                        );
                        return Ok(Some(lift_eq_to_nonzero(
                            env, ctx, d, b, pf_b_ne_0, pf_d_b, budget,
                        )?));
                    }
                }
            }
        }
        if let Some((a, b)) = decompose_dsrat_lt(&ty) {
            if let Some(pf_a0) = prove_dsrat_poly_eq(env, ctx, a, &srat_zero(), budget)? {
                // `a == 0` -> `0 < b`
                let h_0_lt_b = if is_def_eq_with_ctx(env, ctx, a, &srat_zero(), budget)? {
                    wit_term.clone()
                } else {
                    // Build `DSRatLt 0 b` by transporting along `a == 0`? Simpler: rewrite `DSRatLt` via `eq_rec` or Farkas.
                    // Try exact def_eq first; Farkas handles derived linear inequalities below!
                    let _ = pf_a0;
                    continue;
                };
                if let Some(pf_d_b) = prove_dsrat_poly_eq(env, ctx, d, b, budget)? {
                    let pf_b_ne_0 =
                        apps(Term::const_simple(CID_DSRAT_LT_NE_ZERO), vec![b.clone(), h_0_lt_b]);
                    if is_def_eq_with_ctx(env, ctx, d, b, budget)? {
                        return Ok(Some(pf_b_ne_0));
                    }
                    return Ok(Some(lift_eq_to_nonzero(
                        env, ctx, d, b, pf_b_ne_0, pf_d_b, budget,
                    )?));
                }
            }
            if is_def_eq_with_ctx(env, ctx, b, &srat_zero(), budget)? {
                if let Some(pf_d_a) = prove_dsrat_poly_eq(env, ctx, d, a, budget)? {
                    let pf_a_ne_0 = apps(
                        Term::const_simple(CID_DSRAT_NEG_LT_NE_ZERO),
                        vec![a.clone(), wit_term],
                    );
                    if is_def_eq_with_ctx(env, ctx, d, a, budget)? {
                        return Ok(Some(pf_a_ne_0));
                    }
                    return Ok(Some(lift_eq_to_nonzero(
                        env, ctx, d, a, pf_a_ne_0, pf_d_a, budget,
                    )?));
                }
            }
        }
    }

    // 3. Structural decomposition (`a * b`, `-a`, `inv a`).
    let (hd, args) = d.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_SRAT_MUL, _), [a, b]) => {
            if let (Some(pf_a), Some(pf_b)) = (
                try_prove_dsrat_nonzero(env, ctx, a, budget, depth + 1)?,
                try_prove_dsrat_nonzero(env, ctx, b, budget, depth + 1)?,
            ) {
                return Ok(Some(apps(
                    Term::const_simple(CID_DSRAT_NONZERO_MUL),
                    vec![(*a).clone(), (*b).clone(), pf_a, pf_b],
                )));
            }
        }
        (Term::Const(CID_SRAT_NEG, _), [a]) => {
            if let Some(pf_a) = try_prove_dsrat_nonzero(env, ctx, a, budget, depth + 1)? {
                let a_s = (*a).shift(1, 0, budget)?;
                let pf_a_s = pf_a.shift(1, 0, budget)?;
                let nn_a = srat_neg(srat_neg(a_s.clone()));
                let mut sub_ctx = ctx.to_vec();
                sub_ctx.push(LocalEntry {
                    ty: dsrat_eq_ty(d.clone(), srat_zero()),
                    val: None,
                });
                let pf_a_nn = prove_dsrat_poly_eq(env, &sub_ctx, &a_s, &nn_a, budget)?
                    .ok_or_else(|| {
                        Wen4ElabError::new("E-WEN4-DIFF-ZERO-DENOM", "double-neg reduction failed")
                    })?;
                let pf_n0_0 =
                    prove_dsrat_poly_eq(env, &sub_ctx, &srat_neg(srat_zero()), &srat_zero(), budget)?
                        .unwrap();
                let step1 = srat_congr_neg(srat_neg(a_s.clone()), srat_zero(), Term::Var(0));
                let step2 = srat_trans(nn_a.clone(), srat_neg(srat_zero()), srat_zero(), step1, pf_n0_0);
                let step_all = srat_trans(a_s, nn_a, srat_zero(), pf_a_nn, step2);
                return Ok(Some(Term::lam(
                    RoleSlot::Premise,
                    dsrat_eq_ty(d.clone(), srat_zero()),
                    Term::app(pf_a_s, step_all),
                )));
            }
        }
        (Term::Const(CID_SRAT_INV, _), [a]) => {
            if let Some(pf_a) = try_prove_dsrat_nonzero(env, ctx, a, budget, depth + 1)? {
                let a_s = (*a).shift(1, 0, budget)?;
                let pf_a_s = pf_a.shift(1, 0, budget)?;
                let inv_a_s = srat_inv(a_s.clone());
                let mut sub_ctx = ctx.to_vec();
                sub_ctx.push(LocalEntry {
                    ty: dsrat_eq_ty(d.clone(), srat_zero()),
                    val: None,
                });
                let one_eq_ai = srat_symm(
                    srat_mul(a_s.clone(), inv_a_s.clone()),
                    srat_one(),
                    apps(Term::const_simple(CID_DSRAT_MUL_INV), vec![a_s.clone(), pf_a_s]),
                );
                let ai_eq_a0 = srat_congr_mul(
                    a_s.clone(),
                    a_s.clone(),
                    inv_a_s.clone(),
                    srat_zero(),
                    srat_refl(a_s.clone()),
                    Term::Var(0),
                );
                let a0_eq_0 = prove_dsrat_poly_eq(
                    env,
                    &sub_ctx,
                    &srat_mul(a_s.clone(), srat_zero()),
                    &srat_zero(),
                    budget,
                )?
                .unwrap();
                let one_eq_0 = srat_trans(
                    srat_one(),
                    srat_mul(a_s.clone(), inv_a_s),
                    srat_zero(),
                    one_eq_ai,
                    srat_trans(
                        srat_mul(a_s.clone(), (*d).shift(1, 0, budget)?),
                        srat_mul(a_s, srat_zero()),
                        srat_zero(),
                        ai_eq_a0,
                        a0_eq_0,
                    ),
                );
                let pf_one_ne_0 = prove_ground_dsrat_nonzero(env, &sub_ctx, &srat_one(), budget)?
                    .ok_or_else(|| {
                        Wen4ElabError::new("E-WEN4-DIFF-ZERO-DENOM", "1 != 0 ground check failed")
                    })?;
                return Ok(Some(Term::lam(
                    RoleSlot::Premise,
                    dsrat_eq_ty(d.clone(), srat_zero()),
                    Term::app(pf_one_ne_0, one_eq_0),
                )));
            }
        }
        _ => {}
    }

    // 4. Farkas fallback: a linearly derived sign `0 < d` or `d < 0` from the context.
    let signs = [
        (dsrat_lt_ty(srat_zero(), d.clone()), CID_DSRAT_LT_NE_ZERO),
        (dsrat_lt_ty(d.clone(), srat_zero()), CID_DSRAT_NEG_LT_NE_ZERO),
    ];
    for (sign_ty, lemma) in signs {
        match crate::farkas_lcf::prove_linear_goal(env, ctx, &sign_ty, budget) {
            Ok(Some(h)) => {
                return Ok(Some(apps(Term::const_simple(lemma), vec![d.clone(), h])));
            }
            Ok(None) => {}
            Err(e)
                if e.code == "E-WEN4-FARKAS-COUNTERMODEL"
                    || e.code == "E-WEN4-TACTIC-ARITH-FAIL" => {}
            Err(e) => return Err(e),
        }
    }

    Ok(None)
}

#[inline]
pub(crate) fn srat_inv(a: Term) -> Term {
    Term::app(Term::const_simple(CID_SRAT_INV), a)
}

trait EntryTyShift {
    fn entry_ty_shifted(&self, db: u32, budget: &mut KernelBudget) -> Result<Term, Wen4ElabError>;
}

impl EntryTyShift for LocalEntry {
    fn entry_ty_shifted(&self, db: u32, budget: &mut KernelBudget) -> Result<Term, Wen4ElabError> {
        Ok(self.ty.shift(db + 1, 0, budget)?)
    }
}

fn pow_srat(base: &Term, exp: u32) -> Term {
    if exp == 0 {
        return srat_one();
    }
    let mut acc = base.clone();
    for _ in 1..exp {
        acc = srat_mul(base.clone(), acc);
    }
    acc
}

fn pow_nz_proof(d: &Term, h_nz: &Term, exp: u32) -> Term {
    let mut acc = h_nz.clone();
    let mut cur_t = d.clone();
    for _ in 1..exp {
        acc = apps(
            Term::const_simple(CID_DSRAT_NONZERO_MUL),
            vec![d.clone(), cur_t.clone(), h_nz.clone(), acc],
        );
        cur_t = srat_mul(d.clone(), cur_t);
    }
    acc
}

fn term_contains_inv(haystack: &Term, needle: &Term) -> bool {
    if haystack == needle {
        return true;
    }
    let (_, args) = haystack.collect_app_spine();
    args.iter().any(|a| term_contains_inv(a, needle))
}

/// Marker constants standing for once-bound generic `DSRat` laws while a proof is assembled.
/// They never reach the kernel: `Laws::close` replaces each by the de Bruijn variable of a
/// binder, so every law is kernel-checked ONCE per proof however often it is used.
const LAW_MARK_BASE: ConstId = 0xFFFF_FF00;

#[derive(Clone, Copy, PartialEq, Eq)]
enum LawKind {
    /// `∀ m a, m * a == a * m`
    MulComm = 0,
    /// `∀ m1 m2 a, (m1 * m2) * a == m1 * (m2 * a)`
    MulAssoc = 1,
    /// `∀ m a b, m * (a + b) == m * a + m * b`
    MulAdd = 2,
    /// `∀ m a, m * (-a) == -(m * a)`
    MulNeg = 3,
    /// `∀ m a b, m * (a * b) == a * (m * b)` (derived: assoc + comm)
    MulSwapRight = 4,
    /// `∀ m1 m2 a b, (m1 * m2) * (a * b) == (m1 * a) * (m2 * b)` (derived: assoc + swap)
    MulAssocBoth = 5,
}

impl LawKind {
    fn arity(self) -> usize {
        match self {
            LawKind::MulComm | LawKind::MulNeg => 2,
            LawKind::MulAssoc | LawKind::MulAdd | LawKind::MulSwapRight => 3,
            LawKind::MulAssocBoth => 4,
        }
    }
}

struct Laws {
    /// `(kind, statement, proof-with-markers)`, in dependency order (outermost `let` first).
    used: Vec<(LawKind, Term, Term)>,
}

impl Laws {
    fn new() -> Self {
        Self { used: Vec::new() }
    }

    fn marker(kind: LawKind) -> Term {
        Term::Const(LAW_MARK_BASE + kind as u32, vec![])
    }

    fn ensure(&mut self, env: &Env, kind: LawKind, budget: &mut KernelBudget) -> Result<(), Wen4ElabError> {
        if self.used.iter().any(|(k, _, _)| *k == kind) {
            return Ok(());
        }
        let v = |i: u32| Term::Var(i);
        let n = kind.arity();
        let poly = |l: Term, r: Term, budget: &mut KernelBudget| -> Result<(Term, Term, Term), Wen4ElabError> {
            let ctx = vec![
                LocalEntry {
                    ty: dsrat(),
                    val: None,
                };
                n
            ];
            let pf = prove_dsrat_poly_eq(env, &ctx, &l, &r, budget)?.ok_or_else(|| {
                Wen4ElabError::new("E-WEN4-TACTIC-ARITH-FAIL", "generic DSRat ring law failed")
            })?;
            Ok((l, r, pf))
        };
        let (l, r, body) = match kind {
            LawKind::MulComm => poly(srat_mul(v(1), v(0)), srat_mul(v(0), v(1)), budget)?,
            LawKind::MulAssoc => poly(
                srat_mul(srat_mul(v(2), v(1)), v(0)),
                srat_mul(v(2), srat_mul(v(1), v(0))),
                budget,
            )?,
            LawKind::MulAdd => poly(
                srat_mul(v(2), srat_add(v(1), v(0))),
                srat_add(srat_mul(v(2), v(1)), srat_mul(v(2), v(0))),
                budget,
            )?,
            LawKind::MulNeg => poly(
                srat_mul(v(1), srat_neg(v(0))),
                srat_neg(srat_mul(v(1), v(0))),
                budget,
            )?,
            LawKind::MulSwapRight => {
                self.ensure(env, LawKind::MulAssoc, budget)?;
                self.ensure(env, LawKind::MulComm, budget)?;
                let (m, a, b) = (v(2), v(1), v(0));
                let ma_b = srat_mul(srat_mul(m.clone(), a.clone()), b.clone());
                let am_b = srat_mul(srat_mul(a.clone(), m.clone()), b.clone());
                let l = srat_mul(m.clone(), srat_mul(a.clone(), b.clone()));
                let r = srat_mul(a.clone(), srat_mul(m.clone(), b.clone()));
                let s1 = srat_symm(
                    ma_b.clone(),
                    l.clone(),
                    apps(Self::marker(LawKind::MulAssoc), vec![m.clone(), a.clone(), b.clone()]),
                );
                let s2 = srat_congr_mul(
                    srat_mul(m.clone(), a.clone()),
                    srat_mul(a.clone(), m.clone()),
                    b.clone(),
                    b.clone(),
                    apps(Self::marker(LawKind::MulComm), vec![m.clone(), a.clone()]),
                    srat_refl(b.clone()),
                );
                let s3 = apps(Self::marker(LawKind::MulAssoc), vec![a, m, b]);
                let body = srat_trans(
                    l.clone(),
                    ma_b.clone(),
                    r.clone(),
                    s1,
                    srat_trans(ma_b, am_b, r.clone(), s2, s3),
                );
                (l, r, body)
            }
            LawKind::MulAssocBoth => {
                self.ensure(env, LawKind::MulAssoc, budget)?;
                self.ensure(env, LawKind::MulSwapRight, budget)?;
                let (m1, m2, a, b) = (v(3), v(2), v(1), v(0));
                let ab = srat_mul(a.clone(), b.clone());
                let m2b = srat_mul(m2.clone(), b.clone());
                let t1 = srat_mul(srat_mul(m1.clone(), m2.clone()), ab.clone());
                let t2 = srat_mul(m1.clone(), srat_mul(m2.clone(), ab.clone()));
                let t3 = srat_mul(m1.clone(), srat_mul(a.clone(), m2b.clone()));
                let t4 = srat_mul(srat_mul(m1.clone(), a.clone()), m2b.clone());
                let s1 = apps(Self::marker(LawKind::MulAssoc), vec![m1.clone(), m2.clone(), ab.clone()]);
                let s2 = srat_congr_mul(
                    m1.clone(),
                    m1.clone(),
                    srat_mul(m2.clone(), ab),
                    srat_mul(a.clone(), m2b.clone()),
                    srat_refl(m1.clone()),
                    apps(Self::marker(LawKind::MulSwapRight), vec![m2, a.clone(), b]),
                );
                let s3 = srat_symm(
                    t4.clone(),
                    t3.clone(),
                    apps(Self::marker(LawKind::MulAssoc), vec![m1, a, m2b]),
                );
                let body = srat_trans(
                    t1.clone(),
                    t2.clone(),
                    t4.clone(),
                    s1,
                    srat_trans(t2, t3, t4.clone(), s2, s3),
                );
                (t1, t4, body)
            }
        };
        let mut ty = dsrat_eq_ty(l, r);
        let mut pf = body;
        for _ in 0..n {
            ty = Term::pi(RoleSlot::Value, dsrat(), ty);
            pf = Term::lam(RoleSlot::Value, dsrat(), pf);
        }
        self.used.push((kind, ty, pf));
        Ok(())
    }

    fn apply(
        &mut self,
        env: &Env,
        kind: LawKind,
        args: Vec<Term>,
        budget: &mut KernelBudget,
    ) -> Result<Term, Wen4ElabError> {
        self.ensure(env, kind, budget)?;
        Ok(apps(Self::marker(kind), args))
    }

    fn replace_markers(&self, t: &Term, depth: u32, nlets: usize) -> Result<Term, Wen4ElabError> {
        Ok(match t {
            Term::Const(c, _) if *c >= LAW_MARK_BASE => {
                let kind_id = *c - LAW_MARK_BASE;
                let pos = self.used[..nlets]
                    .iter()
                    .position(|(k, _, _)| *k as u32 == kind_id)
                    .ok_or_else(|| {
                        Wen4ElabError::new("E-WEN4-TACTIC-ARITH-FAIL", "law marker used before its binder")
                    })?;
                Term::Var(depth + (nlets - 1 - pos) as u32)
            }
            Term::App(f, a) => Term::app(
                self.replace_markers(f, depth, nlets)?,
                self.replace_markers(a, depth, nlets)?,
            ),
            Term::Lam { role, dom, body } => Term::lam(
                *role,
                self.replace_markers(dom, depth, nlets)?,
                self.replace_markers(body, depth + 1, nlets)?,
            ),
            Term::Pi { role, dom, cod } => Term::pi(
                *role,
                self.replace_markers(dom, depth, nlets)?,
                self.replace_markers(cod, depth + 1, nlets)?,
            ),
            Term::Let { dom, val, body } => Term::let_in(
                self.replace_markers(dom, depth, nlets)?,
                self.replace_markers(val, depth, nlets)?,
                self.replace_markers(body, depth + 1, nlets)?,
            ),
            Term::Quote {
                meta_stratum,
                target_stratum,
                inner,
            } => Term::quote(
                *meta_stratum,
                *target_stratum,
                self.replace_markers(inner, depth, nlets)?,
            ),
            other => other.clone(),
        })
    }

    /// Bind every used law once around `pf` (a proof in the caller's context) as a beta-redex
    /// `(fun (law : ty) => body) law_pf`: the kernel checks `law_pf` once, and the binder's
    /// context entry carries only the small statement (a `let` would carry the whole proof
    /// into every context copy the kernel makes under binders).
    fn close(&self, pf: Term, budget: &mut KernelBudget) -> Result<Term, Wen4ElabError> {
        let n = self.used.len();
        if n == 0 {
            return Ok(pf);
        }
        let mut body = self.replace_markers(&pf.shift(n as u32, 0, budget)?, 0, n)?;
        for i in (0..n).rev() {
            let (_, ty, lpf) = &self.used[i];
            let val = self.replace_markers(lpf, 0, i)?;
            body = Term::app(Term::lam(RoleSlot::Premise, ty.clone(), body), val);
        }
        Ok(body)
    }
}

/// Clear all occurrences of `inv_target = dsrat_inv(d)` from `term`.
/// Returns `(k, cleared, pf)`:
/// - If `k == 0`, `cleared == term` and `pf : DSRatEq term term` (`refl`).
/// - If `k > 0`, `pf : DSRatEq (d^k * term) cleared`.
fn clear_single_inv(
    env: &Env,
    term: &Term,
    inv_target: &Term,
    d: &Term,
    h_d_nz: &Term,
    laws: &mut Laws,
    budget: &mut KernelBudget,
) -> Result<(u32, Term, Term), Wen4ElabError> {
    if !term_contains_inv(term, inv_target) {
        return Ok((0, term.clone(), srat_refl(term.clone())));
    }
    if term == inv_target {
        let pf = apps(
            Term::const_simple(CID_DSRAT_MUL_INV),
            vec![d.clone(), h_d_nz.clone()],
        );
        return Ok((1, srat_one(), pf));
    }

    let (hd, args) = term.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_SRAT_NEG, _), [a]) => {
            let (k, c_a, pf_a) = clear_single_inv(env, a, inv_target, d, h_d_nz, laws, budget)?;
            if k == 0 {
                return Ok((0, term.clone(), srat_refl(term.clone())));
            }
            let dk = pow_srat(d, k);
            let p1 = laws.apply(env, LawKind::MulNeg, vec![dk.clone(), (*a).clone()], budget)?;
            let lhs_inner = srat_mul(dk, (*a).clone());
            let p2 = srat_congr_neg(lhs_inner.clone(), c_a.clone(), pf_a);
            let full_l = srat_mul(pow_srat(d, k), term.clone());
            let full_r = srat_neg(c_a);
            let pf = srat_trans(full_l, srat_neg(lhs_inner), full_r.clone(), p1, p2);
            Ok((k, full_r, pf))
        }
        (Term::Const(CID_SRAT_ADD, _), [a, b]) => {
            let (k_a, c_a, pf_a) = clear_single_inv(env, a, inv_target, d, h_d_nz, laws, budget)?;
            let (k_b, c_b, pf_b) = clear_single_inv(env, b, inv_target, d, h_d_nz, laws, budget)?;
            if k_a == 0 && k_b == 0 {
                return Ok((0, term.clone(), srat_refl(term.clone())));
            }
            let k = k_a.max(k_b);
            let dk = pow_srat(d, k);
            let (final_ca, pf_a_scaled) =
                scale_branch_up(env, d, a, k_a, k, c_a, pf_a, laws, budget)?;
            let (final_cb, pf_b_scaled) =
                scale_branch_up(env, d, b, k_b, k, c_b, pf_b, laws, budget)?;
            let dist_pf = laws.apply(
                env,
                LawKind::MulAdd,
                vec![dk.clone(), (*a).clone(), (*b).clone()],
                budget,
            )?;
            let sum_mid = srat_add(srat_mul(dk.clone(), (*a).clone()), srat_mul(dk.clone(), (*b).clone()));
            let congr_pf = srat_congr_add(
                srat_mul(dk.clone(), (*a).clone()),
                final_ca.clone(),
                srat_mul(dk.clone(), (*b).clone()),
                final_cb.clone(),
                pf_a_scaled,
                pf_b_scaled,
            );
            let final_term = srat_add(final_ca, final_cb);
            let pf = srat_trans(
                srat_mul(dk, term.clone()),
                sum_mid,
                final_term.clone(),
                dist_pf,
                congr_pf,
            );
            Ok((k, final_term, pf))
        }
        (Term::Const(CID_SRAT_MUL, _), [a, b]) => {
            let (k_a, c_a, pf_a) = clear_single_inv(env, a, inv_target, d, h_d_nz, laws, budget)?;
            let (k_b, c_b, pf_b) = clear_single_inv(env, b, inv_target, d, h_d_nz, laws, budget)?;
            if k_a == 0 && k_b == 0 {
                return Ok((0, term.clone(), srat_refl(term.clone())));
            }
            if k_a > 0 && k_b == 0 {
                // `d^ka * (a * b) == (d^ka * a) * b == c_a * b`
                let dka = pow_srat(d, k_a);
                let assoc = laws.apply(
                    env,
                    LawKind::MulAssoc,
                    vec![dka.clone(), (*a).clone(), (*b).clone()],
                    budget,
                )?;
                let p1 = srat_symm(
                    srat_mul(srat_mul(dka.clone(), (*a).clone()), (*b).clone()),
                    srat_mul(dka.clone(), srat_mul((*a).clone(), (*b).clone())),
                    assoc,
                );
                let p2 = srat_congr_mul(
                    srat_mul(dka.clone(), (*a).clone()),
                    c_a.clone(),
                    (*b).clone(),
                    (*b).clone(),
                    pf_a,
                    srat_refl((*b).clone()),
                );
                let out_t = srat_mul(c_a, (*b).clone());
                let pf = srat_trans(
                    srat_mul(dka.clone(), term.clone()),
                    srat_mul(srat_mul(dka, (*a).clone()), (*b).clone()),
                    out_t.clone(),
                    p1,
                    p2,
                );
                return Ok((k_a, out_t, pf));
            }
            if k_a == 0 && k_b > 0 {
                let dkb = pow_srat(d, k_b);
                let p1 = laws.apply(
                    env,
                    LawKind::MulSwapRight,
                    vec![dkb.clone(), (*a).clone(), (*b).clone()],
                    budget,
                )?;
                let p2 = srat_congr_mul(
                    (*a).clone(),
                    (*a).clone(),
                    srat_mul(dkb.clone(), (*b).clone()),
                    c_b.clone(),
                    srat_refl((*a).clone()),
                    pf_b,
                );
                let out_t = srat_mul((*a).clone(), c_b);
                let pf = srat_trans(
                    srat_mul(dkb.clone(), term.clone()),
                    srat_mul((*a).clone(), srat_mul(dkb, (*b).clone())),
                    out_t.clone(),
                    p1,
                    p2,
                );
                return Ok((k_b, out_t, pf));
            }
            // Both `k_a > 0` and `k_b > 0`
            let k = k_a + k_b;
            let dk = pow_srat(d, k);
            let dka = pow_srat(d, k_a);
            let dkb = pow_srat(d, k_b);
            let eq_pow = prove_pow_split(env, d, k_a, k_b, laws, budget)?;
            let step_pow = srat_congr_mul(
                dk.clone(),
                srat_mul(dka.clone(), dkb.clone()),
                term.clone(),
                term.clone(),
                eq_pow,
                srat_refl(term.clone()),
            );
            let step_assoc = laws.apply(
                env,
                LawKind::MulAssocBoth,
                vec![dka.clone(), dkb.clone(), (*a).clone(), (*b).clone()],
                budget,
            )?;
            let step_congr = srat_congr_mul(
                srat_mul(dka.clone(), (*a).clone()),
                c_a.clone(),
                srat_mul(dkb.clone(), (*b).clone()),
                c_b.clone(),
                pf_a,
                pf_b,
            );
            let out_t = srat_mul(c_a, c_b);
            let mid1 = srat_mul(srat_mul(dka.clone(), dkb.clone()), term.clone());
            let mid2 = srat_mul(srat_mul(dka, (*a).clone()), srat_mul(dkb, (*b).clone()));
            let pf = srat_trans(
                srat_mul(dk, term.clone()),
                mid1.clone(),
                out_t.clone(),
                step_pow,
                srat_trans(mid1, mid2, out_t.clone(), step_assoc, step_congr),
            );
            Ok((k, out_t, pf))
        }
        _ => Err(Wen4ElabError::new(
            "E-WEN4-TACTIC-ARITH-FAIL",
            "cannot clear dsrat_inv inside opaque term",
        )),
    }
}

/// `d^(a+b) == d^a * d^b` for `a, b >= 1`, derived from `MulAssoc` alone (no polynomial work):
/// `pow_srat` is right-nested, so `d^(1+b)` IS `d * d^b` and each further step re-associates once.
fn prove_pow_split(
    env: &Env,
    d: &Term,
    k_a: u32,
    k_b: u32,
    laws: &mut Laws,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    if k_a == 0 || k_b == 0 {
        return Err(Wen4ElabError::new(
            "E-WEN4-TACTIC-ARITH-FAIL",
            "pow_split expects positive exponents",
        ));
    }
    if k_a == 1 {
        return Ok(srat_refl(pow_srat(d, 1 + k_b)));
    }
    let ih = prove_pow_split(env, d, k_a - 1, k_b, laws, budget)?;
    let p_rest = pow_srat(d, k_a - 1 + k_b);
    let pa1 = pow_srat(d, k_a - 1);
    let pb = pow_srat(d, k_b);
    let prod = srat_mul(pa1.clone(), pb.clone());
    let s1 = srat_congr_mul(d.clone(), d.clone(), p_rest.clone(), prod.clone(), srat_refl(d.clone()), ih);
    let assoc = laws.apply(env, LawKind::MulAssoc, vec![d.clone(), pa1.clone(), pb.clone()], budget)?;
    let lhs_assoc = srat_mul(srat_mul(d.clone(), pa1), pb);
    let mid = srat_mul(d.clone(), prod);
    let s2 = srat_symm(lhs_assoc.clone(), mid.clone(), assoc);
    Ok(srat_trans(pow_srat(d, k_a + k_b), mid, lhs_assoc, s1, s2))
}

fn scale_branch_up(
    env: &Env,
    d: &Term,
    branch: &Term,
    k_cur: u32,
    k_target: u32,
    c_cur: Term,
    pf_cur: Term,
    laws: &mut Laws,
    budget: &mut KernelBudget,
) -> Result<(Term, Term), Wen4ElabError> {
    if k_cur == k_target {
        return Ok((c_cur, pf_cur));
    }
    let dk_target = pow_srat(d, k_target);
    if k_cur == 0 {
        let scaled = srat_mul(dk_target, branch.clone());
        return Ok((scaled.clone(), srat_refl(scaled)));
    }
    let diff = k_target - k_cur;
    let d_diff = pow_srat(d, diff);
    let dk_cur = pow_srat(d, k_cur);
    let eq_pow = prove_pow_split(env, d, diff, k_cur, laws, budget)?;
    let step1 = srat_congr_mul(
        dk_target.clone(),
        srat_mul(d_diff.clone(), dk_cur.clone()),
        branch.clone(),
        branch.clone(),
        eq_pow,
        srat_refl(branch.clone()),
    );
    let step2 = laws.apply(
        env,
        LawKind::MulAssoc,
        vec![d_diff.clone(), dk_cur.clone(), branch.clone()],
        budget,
    )?;
    let step3 = srat_congr_mul(
        d_diff.clone(),
        d_diff.clone(),
        srat_mul(dk_cur.clone(), branch.clone()),
        c_cur.clone(),
        srat_refl(d_diff.clone()),
        pf_cur,
    );
    let scaled_term = srat_mul(d_diff.clone(), c_cur);
    let mid1 = srat_mul(srat_mul(d_diff.clone(), dk_cur.clone()), branch.clone());
    let mid2 = srat_mul(d_diff, srat_mul(dk_cur, branch.clone()));
    let pf = srat_trans(
        srat_mul(dk_target, branch.clone()),
        mid1.clone(),
        scaled_term.clone(),
        step1,
        srat_trans(mid1, mid2, scaled_term.clone(), step2, step3),
    );
    Ok((scaled_term, pf))
}

fn clear_all_invs_stepwise(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: Term,
    rhs: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let mut cur_l = lhs;
    let mut cur_r = rhs;

    // Collect & validate all denominators present in the initial normalized terms FIRST!
    let mut initial_invs = Vec::new();
    collect_invs_postorder(env, ctx, &cur_l, &mut initial_invs, budget)?;
    collect_invs_postorder(env, ctx, &cur_r, &mut initial_invs, budget)?;
    for d in &initial_invs {
        if try_prove_dsrat_nonzero(env, ctx, d, budget, 0)?.is_none() {
            return Err(Wen4ElabError::new(
                "E-WEN4-DIFF-ZERO-DENOM",
                "denominator in DSRat inverse/quotient could not be proved nonzero",
            ));
        }
    }

    if initial_invs.is_empty() {
        return prove_dsrat_poly_eq(env, ctx, &cur_l, &cur_r, budget)?.ok_or_else(|| {
            Wen4ElabError::new(
                "E-WEN4-TACTIC-ARITH-FAIL",
                "算得 rational identity is algebraically false",
            )
        });
    }

    let mut laws = Laws::new();

    // Split `dsrat_inv(a * b)` into `dsrat_inv(a) * dsrat_inv(b)` upfront so squares/products
    // like `(x+1)^(-2)` share the exact same denominator `x+1` as `lhs`.
    let mut prefix_eqs: Vec<(Term, Term, Term, Term, Term, Term)> = Vec::new();
    let (split_l, pf_split_l) = split_inv_muls(env, ctx, &cur_l, &mut laws, budget)?;
    let (split_r, pf_split_r) = split_inv_muls(env, ctx, &cur_r, &mut laws, budget)?;
    if split_l != cur_l || split_r != cur_r {
        prefix_eqs.push((
            cur_l.clone(),
            cur_r.clone(),
            split_l.clone(),
            split_r.clone(),
            pf_split_l,
            pf_split_r,
        ));
        cur_l = split_l;
        cur_r = split_r;
    }

    // Peel innermost `dsrat_inv(d)` iteratively; each step records
    // `mult * old_l == new_l`, `mult * old_r == new_r` with `mult = d^k != 0`.
    struct ClearStep {
        old_l: Term,
        old_r: Term,
        mult: Term,
        mult_nz_pf: Term,
        pf_l_eq: Term,
        pf_r_eq: Term,
        new_l: Term,
        new_r: Term,
    }
    let mut history: Vec<ClearStep> = Vec::new();

    loop {
        let mut cur_invs = Vec::new();
        collect_invs_postorder(env, ctx, &cur_l, &mut cur_invs, budget)?;
        collect_invs_postorder(env, ctx, &cur_r, &mut cur_invs, budget)?;
        if cur_invs.is_empty() {
            break;
        }
        if history.len() >= 16 {
            return Err(Wen4ElabError::new(
                "E-WEN4-TACTIC-ARITH-FAIL",
                "denominator clearing exceeded iteration bound",
            ));
        }
        // Pick first (innermost in postorder) denominator `d` that itself has no nested `dsrat_inv`.
        let mut chosen = None;
        for d in cur_invs {
            let mut inner = Vec::new();
            collect_invs_postorder(env, ctx, &d, &mut inner, budget)?;
            if inner.is_empty() {
                chosen = Some(d);
                break;
            }
        }
        let d = chosen.ok_or_else(|| {
            Wen4ElabError::new("E-WEN4-TACTIC-ARITH-FAIL", "no innermost denominator found")
        })?;
        let h_d_nz = try_prove_dsrat_nonzero(env, ctx, &d, budget, 0)?.ok_or_else(|| {
            Wen4ElabError::new(
                "E-WEN4-DIFF-ZERO-DENOM",
                "cleared denominator became unprovably nonzero",
            )
        })?;
        let inv_target = srat_inv(d.clone());
        let (k_l, c_l, pf_l) =
            clear_single_inv(env, &cur_l, &inv_target, &d, &h_d_nz, &mut laws, budget)?;
        let (k_r, c_r, pf_r) =
            clear_single_inv(env, &cur_r, &inv_target, &d, &h_d_nz, &mut laws, budget)?;
        let k = k_l.max(k_r);
        if k == 0 {
            return Err(Wen4ElabError::new(
                "E-WEN4-TACTIC-ARITH-FAIL",
                "inverse clearing made zero progress",
            ));
        }
        let mult = pow_srat(&d, k);
        let mult_nz_pf = pow_nz_proof(&d, &h_d_nz, k);
        let (new_l, pf_l_scaled) =
            scale_branch_up(env, &d, &cur_l, k_l, k, c_l, pf_l, &mut laws, budget)?;
        let (new_r, pf_r_scaled) =
            scale_branch_up(env, &d, &cur_r, k_r, k, c_r, pf_r, &mut laws, budget)?;
        history.push(ClearStep {
            old_l: cur_l,
            old_r: cur_r,
            mult,
            mult_nz_pf,
            pf_l_eq: pf_l_scaled,
            pf_r_eq: pf_r_scaled,
            new_l: new_l.clone(),
            new_r: new_r.clone(),
        });
        cur_l = new_l;
        cur_r = new_r;
    }

    let mut cur_pf = prove_dsrat_poly_eq(env, ctx, &cur_l, &cur_r, budget)?.ok_or_else(|| {
        Wen4ElabError::new(
            "E-WEN4-TACTIC-ARITH-FAIL",
            "算得 rational identity is algebraically false",
        )
    })?;

    for step in history.into_iter().rev() {
        let ClearStep {
            old_l,
            old_r,
            mult,
            mult_nz_pf,
            pf_l_eq,
            pf_r_eq,
            new_l,
            new_r,
        } = step;
        // `mult * old_l == new_l == new_r == mult * old_r`, then cancel the nonzero `mult`.
        let h_mul_eq = srat_trans(
            srat_mul(mult.clone(), old_l.clone()),
            new_l.clone(),
            srat_mul(mult.clone(), old_r.clone()),
            pf_l_eq,
            srat_trans(
                new_l,
                new_r.clone(),
                srat_mul(mult.clone(), old_r.clone()),
                cur_pf,
                srat_symm(srat_mul(mult.clone(), old_r.clone()), new_r, pf_r_eq),
            ),
        );
        cur_pf = apps(
            Term::const_simple(CID_DSRAT_EQ_OF_MUL_NONZERO),
            vec![mult, old_l, old_r, mult_nz_pf, h_mul_eq],
        );
    }

    for (orig_l, orig_r, split_l, split_r, pf_l, pf_r) in prefix_eqs.into_iter().rev() {
        cur_pf = srat_trans(
            orig_l.clone(),
            split_l.clone(),
            orig_r.clone(),
            pf_l,
            srat_trans(
                split_l,
                split_r.clone(),
                orig_r.clone(),
                cur_pf,
                srat_symm(orig_r, split_r, pf_r),
            ),
        );
    }

    laws.close(cur_pf, budget)
}

fn split_inv_muls(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    laws: &mut Laws,
    budget: &mut KernelBudget,
) -> Result<(Term, Term), Wen4ElabError> {
    let (hd, args) = term.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_SRAT_ADD, _), [a, b]) => {
            let (na, pfa) = split_inv_muls(env, ctx, a, laws, budget)?;
            let (nb, pfb) = split_inv_muls(env, ctx, b, laws, budget)?;
            if na == *(*a) && nb == *(*b) {
                return Ok((term.clone(), srat_refl(term.clone())));
            }
            let out = srat_add(na.clone(), nb.clone());
            Ok((
                out,
                srat_congr_add((*a).clone(), na, (*b).clone(), nb, pfa, pfb),
            ))
        }
        (Term::Const(CID_SRAT_NEG, _), [a]) => {
            let (na, pfa) = split_inv_muls(env, ctx, a, laws, budget)?;
            if na == *(*a) {
                return Ok((term.clone(), srat_refl(term.clone())));
            }
            let out = srat_neg(na.clone());
            Ok((out, srat_congr_neg((*a).clone(), na, pfa)))
        }
        (Term::Const(CID_SRAT_MUL, _), [a, b]) => {
            let (na, pfa) = split_inv_muls(env, ctx, a, laws, budget)?;
            let (nb, pfb) = split_inv_muls(env, ctx, b, laws, budget)?;
            if na == *(*a) && nb == *(*b) {
                return Ok((term.clone(), srat_refl(term.clone())));
            }
            let out = srat_mul(na.clone(), nb.clone());
            Ok((
                out,
                srat_congr_mul((*a).clone(), na, (*b).clone(), nb, pfa, pfb),
            ))
        }
        (Term::Const(CID_SRAT_INV, _), [inner]) => {
            let (ihd, iargs) = inner.collect_app_spine();
            if matches!(ihd, Term::Const(CID_SRAT_MUL, _)) && iargs.len() == 2 {
                let a = iargs[0];
                let b = iargs[1];
                if let (Some(ha_nz), Some(hb_nz)) = (
                    try_prove_dsrat_nonzero(env, ctx, a, budget, 0)?,
                    try_prove_dsrat_nonzero(env, ctx, b, budget, 0)?,
                ) {
                    let ab = (*inner).clone();
                    let h_ab_nz = apps(
                        Term::const_simple(CID_DSRAT_NONZERO_MUL),
                        vec![a.clone(), b.clone(), ha_nz.clone(), hb_nz.clone()],
                    );
                    let lhs = term.clone();
                    let inv_a = srat_inv(a.clone());
                    let inv_b = srat_inv(b.clone());
                    let rhs_raw = srat_mul(inv_a.clone(), inv_b.clone());
                    // `ab * inv(ab) == 1`
                    let mul_inv_ab = apps(
                        Term::const_simple(CID_DSRAT_MUL_INV),
                        vec![ab.clone(), h_ab_nz.clone()],
                    );
                    // `(inv_a * inv_b) * (a * b) == (inv_a * a) * (inv_b * b) == (a * inv_a) * (b * inv_b)`
                    let p_both = laws.apply(
                        env,
                        LawKind::MulAssocBoth,
                        vec![inv_a.clone(), inv_b.clone(), a.clone(), b.clone()],
                        budget,
                    )?;
                    let comm_a = laws.apply(env, LawKind::MulComm, vec![inv_a.clone(), a.clone()], budget)?;
                    let comm_b = laws.apply(env, LawKind::MulComm, vec![inv_b.clone(), b.clone()], budget)?;
                    let ia_a = srat_mul(inv_a.clone(), a.clone());
                    let ib_b = srat_mul(inv_b.clone(), b.clone());
                    let a_ia = srat_mul(a.clone(), inv_a.clone());
                    let b_ib = srat_mul(b.clone(), inv_b.clone());
                    let p_comm = srat_congr_mul(
                        ia_a.clone(),
                        a_ia.clone(),
                        ib_b.clone(),
                        b_ib.clone(),
                        comm_a,
                        comm_b,
                    );
                    let mid_both = srat_mul(ia_a, ib_b);
                    let mid_swap = srat_mul(a_ia.clone(), b_ib.clone());
                    let rearrange_pf = srat_trans(
                        srat_mul(rhs_raw.clone(), ab.clone()),
                        mid_both,
                        mid_swap.clone(),
                        p_both,
                        p_comm,
                    );
                    let p_a_inv = apps(
                        Term::const_simple(CID_DSRAT_MUL_INV),
                        vec![a.clone(), ha_nz],
                    );
                    let p_b_inv = apps(
                        Term::const_simple(CID_DSRAT_MUL_INV),
                        vec![b.clone(), hb_nz],
                    );
                    let p_ones_mul = srat_congr_mul(a_ia, srat_one(), b_ib, srat_one(), p_a_inv, p_b_inv);
                    let p_11_1 = prove_dsrat_poly_eq(
                        env,
                        ctx,
                        &srat_mul(srat_one(), srat_one()),
                        &srat_one(),
                        budget,
                    )?
                    .ok_or_else(|| Wen4ElabError::new("E-WEN4-TACTIC-ARITH-FAIL", "1 * 1 == 1 failed"))?;
                    let p_rhs_one = srat_trans(
                        srat_mul(rhs_raw.clone(), ab.clone()),
                        mid_swap.clone(),
                        srat_one(),
                        rearrange_pf,
                        srat_trans(
                            mid_swap,
                            srat_mul(srat_one(), srat_one()),
                            srat_one(),
                            p_ones_mul,
                            p_11_1,
                        ),
                    );
                    // `ab * lhs == 1 == rhs_raw * ab == ab * rhs_raw`, then cancel the nonzero `ab`.
                    let comm_rhs = laws.apply(env, LawKind::MulComm, vec![ab.clone(), rhs_raw.clone()], budget)?;
                    let ab_rhs_one = srat_trans(
                        srat_mul(ab.clone(), rhs_raw.clone()),
                        srat_mul(rhs_raw.clone(), ab.clone()),
                        srat_one(),
                        comm_rhs,
                        p_rhs_one,
                    );
                    let h_mul_eq = srat_trans(
                        srat_mul(ab.clone(), lhs.clone()),
                        srat_one(),
                        srat_mul(ab.clone(), rhs_raw.clone()),
                        mul_inv_ab,
                        srat_symm(srat_mul(ab.clone(), rhs_raw.clone()), srat_one(), ab_rhs_one),
                    );
                    let p_split = apps(
                        Term::const_simple(CID_DSRAT_EQ_OF_MUL_NONZERO),
                        vec![ab, lhs.clone(), rhs_raw.clone(), h_ab_nz, h_mul_eq],
                    );
                    let (na, pfa) = split_inv_muls(env, ctx, &inv_a, laws, budget)?;
                    let (nb, pfb) = split_inv_muls(env, ctx, &inv_b, laws, budget)?;
                    let final_rhs = srat_mul(na.clone(), nb.clone());
                    let p_congr = srat_congr_mul(inv_a, na, inv_b, nb, pfa, pfb);
                    return Ok((
                        final_rhs.clone(),
                        srat_trans(lhs, rhs_raw, final_rhs, p_split, p_congr),
                    ));
                }
            }
            Ok((term.clone(), srat_refl(term.clone())))
        }
        _ => Ok((term.clone(), srat_refl(term.clone()))),
    }
}

/// `DEq.rec` along `e_to_from : DEq DSRat to from` (symmetrized), turning `pf : motive from`
/// into `motive to` for the motive `fun (z : DSRat) (_ : DEq DSRat from z) => motive_body`.
fn transport_dsrat(
    from: Term,
    to: Term,
    e_to_from: Term,
    motive_body: Term,
    pf: Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let e_from_to = apps(
        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
        vec![dsrat(), to.clone(), from.clone(), e_to_from],
    );
    let motive = Term::lam(
        RoleSlot::Value,
        dsrat(),
        Term::lam(
            RoleSlot::Premise,
            eq_ty(Level::one(), dsrat(), from.shift(1, 0, budget)?, Term::Var(0)),
            motive_body,
        ),
    );
    Ok(apps(
        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
        vec![dsrat(), from, motive, pf, to, e_from_to],
    ))
}

/// Prove `DSRatEq lhs rhs` in 0-ax μCIC (handling `Dual_Q`, `dsrat_div`, `dsrat_inv`,
/// semantic denominator guards, and polynomials). Returns `Ok(Some(pf))` or explicit
/// `E-WEN4-DIFF-ZERO-DENOM` if a denominator is unprovably nonzero, or `E-WEN4-TACTIC-ARITH-FAIL`
/// if algebraically false.
pub fn prove_dsrat_eq_with_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let (lhs_norm, e_l) = normalize_srat_term_pf(env, ctx, lhs, budget)?;
    let (rhs_norm, e_r) = normalize_srat_term_pf(env, ctx, rhs, budget)?;
    let core = clear_all_invs_stepwise(env, ctx, lhs_norm.clone(), rhs_norm.clone(), budget)?;
    // Transport `DSRatEq lhs_norm rhs_norm` back to the stated `DSRatEq lhs rhs` along the
    // Leibniz normalization proofs (one `DEq.rec` per changed side).
    let mut pf = core;
    if let Some(e_l) = e_l {
        // motive `fun z _ => DSRatEq z rhs_norm`
        let body = dsrat_eq_ty(Term::Var(1), rhs_norm.shift(2, 0, budget)?);
        pf = ascribe(
            dsrat_eq_ty(lhs.clone(), rhs_norm.clone()),
            transport_dsrat(lhs_norm.clone(), lhs.clone(), e_l, body, pf, budget)?,
        );
    }
    if let Some(e_r) = e_r {
        // motive `fun z _ => DSRatEq lhs z`
        let body = dsrat_eq_ty(lhs.shift(2, 0, budget)?, Term::Var(1));
        pf = transport_dsrat(rhs_norm.clone(), rhs.clone(), e_r, body, pf, budget)?;
    }
    Ok(ascribe(dsrat_eq_ty(lhs.clone(), rhs.clone()), pf))
}
