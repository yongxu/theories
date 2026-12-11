//! Setoid rewriting `由X，易A为B` along an equation over 整数 (`DIntEq`) or 有理 (`DSRatEq`).
//!
//! `同` over these carriers is a setoid relation, not Leibniz `DEq`, so `DEq.rec` cannot move a
//! goal along it. Instead the goal `M[A]` is rewritten to `M[B]`, the remaining steps prove
//! `M[B]`, and `M[A]` is recovered by [`transport_rewrite`]. One rule per layer:
//!
//! - **Terms** (`congr`, `T[A] ≈ T[B]`): congruence is primitive only at the setoid's
//!   operations, which use their lemmas — 有理 `dsrat_add/mul/neg` (prelude congruences) and
//!   `dsrat_inv` (rebuilt from `dsrat_mul_inv` + `dsrat_eq_of_mul_nonzero` with a proved nonzero
//!   argument, `E-WEN4-DIFF-ZERO-DENOM` otherwise); 整数 `dint_add/sub/neg` (linear, Farkas glue)
//!   and `dint_mul` (`DNat` semiring + Leibniz congruence). Their bodies read `num/den` or
//!   `pos/neg` parts, which are not congruent one by one, so they are never unfolded. The
//!   constructor `DSRat.mk n d` with a shared denominator follows from `n ≈ n'` over 整数.
//!   Every other head is a definition — casts (`dsrat_of_int`, `dsrat_frac`, …), `dsrat_sub/div/pow`,
//!   the `dual_q_*` operations that `导` lowers to, user `立定曰` functions — and is unfolded
//!   (δ, then β/ζ/ι up to the next head, [`unfold_head`]) on both sides in lockstep; the proof
//!   for the reducts is re-ascribed to the stated, definitionally equal, type. Each child is
//!   taken at the carrier its operator gives it, so casts change carrier on the way down.
//!   A recursion stuck on a major premise without the hole (`dsrat_pow x n`, a recursive
//!   立定曰 function, a case split on a symbolic 然否) is proved by the same recursor into
//!   `Prop` (`rec_congr`): each minor gets one induction hypothesis per recursive field, used
//!   as an extra hole, so `congr` works with a list of holes.
//! - **Propositions** (`convert`): a carrier relation (`不逾`/`严不及`/`同`) is transported by
//!   linear reasoning from the new goal's proof and the side congruences (有理 `同` by symmetry
//!   and transitivity); every connective by its own eliminator and introduction — `且` by its
//!   projections, `或` by `DOr.rec` + `inl/inr`, `有` by `DExists.rec` + `intro` under the
//!   witness, `若…则`/`非` contravariantly in the premise, and `凡` pointwise under the binder;
//!   a defined proposition is unfolded one δ-step and retried.
//!
//! What stays `E-WEN4-TACTIC-REWRITE-UNSUPPORTED`, each with its reason:
//!
//! - the rewritten term is an argument of a local function or an opaque constant: an arbitrary
//!   function need not respect `同` (a non-theorem, not a gap);
//! - it reaches a projection or case analysis that does not respect `同` (`dint_pos`,
//!   `dint_neg_part`, `dsrat_num`, `dsrat_den_*`, a recursor's major premise, a 自然数 field such
//!   as a denominator) and reduction cannot remove it (a non-theorem in general);
//! - induction at a stuck recursor whose result is applied to further arguments, whose motive
//!   is not the constant carrier, or whose inductive has parameters, indices, universe
//!   parameters or dependent / higher-order fields — not attempted; the 立定曰 functions and
//!   prelude definitions reachable from `.wen4` produce none of these shapes;
//! - the hole is in the domain of a product whose body depends on that bound variable — not
//!   attempted; `.wen4` cannot state it (a `若` premise is never named in its conclusion, and a
//!   `凡` domain is a carrier, which holds no term).

use alloc::{format, string::String, vec, vec::Vec};
use daoli_kernel_v2::{DeclKindV2, Env, KernelBudget, Level, LocalEntry, RecInfo, RoleSlot, Term};

use crate::diff_expr::prove_term_semiring_eq_keep_var_den;
use crate::error::Wen4ElabError;
use crate::farkas_lcf::{classify_rel, prove_linear_with_facts, Carrier, Rel};
use crate::prelude::{
    apps, dint, dint_eq_ty, dsrat, dsrat_eq_ty, eq_refl, eq_ty, nat, succ, CID_ADD, CID_AND, CID_AND_CONJ,
    CID_AND_LEFT, CID_AND_RIGHT, CID_DSRAT_EQ_OF_MUL_NONZERO, CID_DSRAT_MUL_INV, CID_EQ_CONGR_ARG,
    CID_EQ_SYMM, CID_EQ_TRANS, CID_EXISTS, CID_EXISTS_INTRO, CID_EXISTS_REC, CID_FALSE, CID_INT_ADD,
    CID_INT_MUL, CID_INT_NEG, CID_INT_NEG_PART, CID_INT_OF_NAT, CID_INT_POS, CID_INT_SUB, CID_MUL,
    CID_NOT, CID_OR, CID_OR_INL, CID_OR_INR, CID_OR_REC, CID_SRAT_ADD, CID_SRAT_INV, CID_SRAT_MK,
    CID_SRAT_MUL, CID_SRAT_NEG,
};
use crate::rat_diff_expr::{
    ascribe, dint_eq_lhs_nat, lift_eq_to_nonzero, srat_congr_add, srat_congr_mul, srat_congr_neg,
    srat_inv, srat_mul, srat_one, srat_refl, srat_symm, srat_trans, try_prove_dsrat_nonzero,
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
    fn shift(&self, k: u32, budget: &mut KernelBudget) -> Result<Hole, Wen4ElabError> {
        Ok(Hole {
            car: self.car,
            a: self.a.shift(k, 0, budget)?,
            b: self.b.shift(k, 0, budget)?,
            h: self.h.shift(k, 0, budget)?,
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

/// `x ≈ x` over 整数 / 有理.
fn carrier_refl(car: Carrier, x: &Term) -> Term {
    match car {
        Carrier::Rat => srat_refl(x.clone()),
        _ => ascribe(
            dint_eq_ty(x.clone(), x.clone()),
            eq_refl(Level::one(), nat(), dint_eq_lhs_nat(x, x)),
        ),
    }
}

/// `DIntEq y x` from `h : DIntEq x y` (Leibniz symmetry of the unfolded `DNat` equation).
pub(crate) fn dint_symm(x: &Term, y: &Term, h: Term) -> Term {
    ascribe(
        dint_eq_ty(y.clone(), x.clone()),
        symm_nat(dint_eq_lhs_nat(x, y), dint_eq_lhs_nat(y, x), h),
    )
}

fn head_name(env: &Env, head: &Term) -> String {
    match head {
        Term::Const(cid, _) => env
            .get(*cid)
            .map(|d| d.name.clone())
            .unwrap_or_else(|| format!("#{cid}")),
        Term::Var(i) => format!("local #{i}"),
        _ => String::from("a non-constant head"),
    }
}

fn unsupported(detail: String) -> Wen4ElabError {
    Wen4ElabError::new(E_REWRITE_UNSUPPORTED, format!("易 along a 整数/有理 equation: {detail}"))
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

/// The setoid primitives: congruent by lemma, never unfolded.
fn is_primitive(cid: u32) -> bool {
    matches!(
        cid,
        CID_SRAT_ADD | CID_SRAT_NEG | CID_SRAT_MUL | CID_SRAT_INV | CID_INT_ADD | CID_INT_SUB
            | CID_INT_NEG | CID_INT_MUL
    )
}

/// Head-reduce `t` — β, ζ, local definitions, δ of every transparent definition except the
/// [`is_primitive`] operations, ι of a recursor whose major premise so reduces to a constructor —
/// until its head is a primitive, a constructor, a local, an opaque constant or a stuck recursor.
fn unfold_head(
    env: &Env,
    ctx: &[LocalEntry],
    t: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let mut cur = t.clone();
    loop {
        budget.charge_step()?;
        let (hd, args) = cur.collect_app_spine();
        let rest = |f: Term, from: usize| Term::app_many(f, args[from..].iter().map(|a| (*a).clone()));
        let next = match hd {
            Term::Lam { body, .. } if !args.is_empty() => rest(body.subst_var(0, args[0], budget)?, 1),
            Term::Let { val, body, .. } => rest(body.subst_var(0, val, budget)?, 0),
            Term::Var(db) => match ctx.len().checked_sub(1 + *db as usize).and_then(|i| ctx[i].val.as_ref()) {
                Some(val) => rest(val.shift(*db + 1, 0, budget)?, 0),
                None => break,
            },
            Term::Const(cid, _) if is_primitive(*cid) => break,
            Term::Const(cid, lvls) => match env.get(*cid).map(|d| &d.kind) {
                Some(DeclKindV2::Def { val, transparent: true }) => rest(val.subst_levels(lvls, budget)?, 0),
                Some(DeclKindV2::Recursor(info)) => match iota(env, ctx, info, hd, &args, budget)? {
                    Some(r) => r,
                    None => break,
                },
                _ => break,
            },
            _ => break,
        };
        cur = next;
    }
    Ok(cur)
}

/// One ι step of `rec args` when the major premise [`unfold_head`]s to a constructor (first-order
/// recursive fields, no indices — every inductive the 整数/有理 terms reach).
fn iota(
    env: &Env,
    ctx: &[LocalEntry],
    info: &RecInfo,
    rec: &Term,
    args: &[&Term],
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if info.num_indices != 0 || args.len() <= info.major_arg_pos {
        return Ok(None);
    }
    let major = unfold_head(env, ctx, args[info.major_arg_pos], budget)?;
    let (ch, cargs) = major.collect_app_spine();
    let Term::Const(ctor, _) = ch else {
        return Ok(None);
    };
    let Some(DeclKindV2::Ctor(ci)) = env.get(*ctor).map(|d| &d.kind) else {
        return Ok(None);
    };
    let (np, nf) = (ci.num_params as usize, ci.num_fields as usize);
    let minor = np + 1 + ci.ctor_idx as usize;
    if ci.ind_id != info.ind_id
        || cargs.len() != np + nf
        || minor >= info.major_arg_pos
        || ci.rec_fields.iter().any(|rf| rf.binder_count != 0 || !rf.target_indices.is_empty())
    {
        return Ok(None);
    }
    let fields = &cargs[np..];
    let mut out = Term::app_many(args[minor].clone(), fields.iter().map(|f| (*f).clone()));
    let prefix = &args[..np + 1 + info.num_minors as usize];
    for rf in &ci.rec_fields {
        let ih = Term::app(
            Term::app_many(rec.clone(), prefix.iter().map(|a| (*a).clone())),
            fields[rf.field_idx as usize].clone(),
        );
        out = Term::app(out, ih);
    }
    Ok(Some(Term::app_many(out, args[info.major_arg_pos + 1..].iter().map(|a| (*a).clone()))))
}

/// Why a reduced node with the hole below it has no congruence.
fn stuck(env: &Env, wo: &Term, wn: &Term, why: &str) -> Wen4ElabError {
    let (oh, oargs) = wo.collect_app_spine();
    let (_, nargs) = wn.collect_app_spine();
    let op = head_name(env, oh);
    let kind = match oh {
        Term::Const(cid, _) => env.get(*cid).map(|d| &d.kind),
        _ => None,
    };
    unsupported(match (oh, kind) {
        (Term::Var(_), _) => format!(
            "the rewritten term is an argument of `{op}`, a function variable: an arbitrary \
             function need not respect 同 (not a theorem)"
        ),
        (_, Some(DeclKindV2::Recursor(info))) => {
            let p = info.major_arg_pos;
            if oargs.get(p) != nargs.get(p) {
                format!(
                    "the rewritten term is the major premise of `{op}` — a projection or case \
                     analysis that is not a congruence for 同 over 整数/有理"
                )
            } else {
                format!("induction over `{op}` is not attempted: {why}")
            }
        }
        (_, Some(DeclKindV2::Ctor(_))) => format!(
            "the rewritten term reaches a 自然数 field of `{op}` (e.g. a denominator), which is \
             not a congruence for 同 over 整数/有理"
        ),
        (_, Some(DeclKindV2::Def { transparent: true, .. })) => {
            format!("`{op}` does not reduce in step on both sides of the rewrite; not a congruence here")
        }
        (Term::Const(..), _) => format!(
            "the rewritten term is an argument of `{op}`, an opaque constant: an arbitrary \
             function need not respect 同 (not a theorem)"
        ),
        _ => format!("`{op}` is not a congruence for 同 over 整数/有理"),
    })
}

/// Proof of `old ≈ new` over `car`, where `new` is `old` with the hole `a` replaced by `b`;
/// `Ok(None)` when the two are syntactically equal (no hole below).
fn congr(
    env: &Env,
    ctx: &[LocalEntry],
    car: Carrier,
    old: &Term,
    new: &Term,
    holes: &[Hole],
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if old == new {
        return Ok(None);
    }
    if let Some(h) = holes.iter().find(|h| h.car == car && *old == h.a && *new == h.b) {
        return Ok(Some(h.h.clone()));
    }
    if car == Carrier::Nat {
        return Err(unsupported(String::from(
            "the rewritten term reaches a 自然数-valued context, which is not a congruence for 同 \
             over 整数/有理",
        )));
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
            let cx = congr(env, ctx, car, &o[0], &n[0], holes, budget)?.unwrap_or_else(|| srat_refl(o[0].clone()));
            let cy = congr(env, ctx, car, &o[1], &n[1], holes, budget)?.unwrap_or_else(|| srat_refl(o[1].clone()));
            let [x, y]: [Term; 2] = o.try_into().map_err(|_| arith_fail("arity"))?;
            let [x2, y2]: [Term; 2] = n.try_into().map_err(|_| arith_fail("arity"))?;
            return Ok(Some(if op == Some(CID_SRAT_ADD) {
                srat_congr_add(x, x2, y, y2, cx, cy)
            } else {
                srat_congr_mul(x, x2, y, y2, cx, cy)
            }));
        }
        (Carrier::Rat, Some(CID_SRAT_NEG), 1) => {
            let Some(cx) = congr(env, ctx, car, &o[0], &n[0], holes, budget)? else {
                return Ok(None);
            };
            return Ok(Some(srat_congr_neg(o[0].clone(), n[0].clone(), cx)));
        }
        (Carrier::Rat, Some(CID_SRAT_INV), 1) => {
            let (x, x2) = (&o[0], &n[0]);
            let Some(cx) = congr(env, ctx, car, x, x2, holes, budget)? else {
                return Ok(None);
            };
            return Ok(Some(inv_congr(env, ctx, x, x2, cx, budget)?));
        }
        (Carrier::Rat, Some(CID_SRAT_MK), 2) if o[1] == n[1] => {
            // `DSRatEq (mk z d) (mk z' d)` is `DIntEq (z·D) (z'·D)` with `D = ↑(succ d)`.
            let Some(cz) = congr(env, ctx, Carrier::Int, &o[0], &n[0], holes, budget)? else {
                return Ok(None);
            };
            let den = Term::app(Term::const_simple(CID_INT_OF_NAT), succ(o[1].clone()));
            let pf = int_mul_left(env, ctx, &o[0], &n[0], &den, cz, budget)?;
            return Ok(Some(ascribe(dsrat_eq_ty(old.clone(), new.clone()), pf)));
        }
        (Carrier::Int, Some(CID_INT_ADD | CID_INT_SUB | CID_INT_NEG), _) => {
            // Linear: the children's equations entail the node's by Farkas.
            let mut facts = Vec::new();
            for (x, x2) in o.iter().zip(n.iter()) {
                if let Some(cx) = congr(env, ctx, car, x, x2, holes, budget)? {
                    facts.push((cx, dint_eq_ty(x.clone(), x2.clone())));
                }
            }
            let goal = dint_eq_ty(old.clone(), new.clone());
            let pf = prove_linear_with_facts(env, ctx, &facts, &goal, budget)?
                .ok_or_else(|| arith_fail("linear congruence failed"))?;
            return Ok(Some(pf));
        }
        (Carrier::Int, Some(CID_INT_MUL), 2) => {
            let cx = congr(env, ctx, car, &o[0], &n[0], holes, budget)?;
            let cy = congr(env, ctx, car, &o[1], &n[1], holes, budget)?;
            let (x, y, x2, y2) = (&o[0], &o[1], &n[0], &n[1]);
            return match (cx, cy) {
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
            };
        }
        _ => {}
    }
    // A definition: unfold both sides to their next head and re-ascribe the reducts' proof.
    let wo = unfold_head(env, ctx, old, budget)?;
    let wn = unfold_head(env, ctx, new, budget)?;
    if wo == *old && wn == *new {
        return match rec_congr(env, ctx, car, old, new, holes, budget)? {
            Ok(pf) => Ok(Some(pf)),
            Err(why) => Err(stuck(env, old, new, why)),
        };
    }
    let pf = match congr(env, ctx, car, &wo, &wn, holes, budget)? {
        Some(pf) => pf,
        None => carrier_refl(car, &wo),
    };
    Ok(Some(ascribe(carrier_eq(car, old.clone(), new.clone()), pf)))
}

/// Congruence at a recursor stuck on a major premise that holds no hole, with the hole in the
/// minor premises: `∀ n, R n ≈ R' n` by the same recursor into `Prop` — each minor binds the
/// constructor's fields and, per recursive field `f`, an induction hypothesis `R f ≈ R' f` that
/// joins the holes for the ι-reducts — applied at the major premise. `Err(why)` names a shape
/// that is not attempted (empty when the head is not such a recursor).
fn rec_congr(
    env: &Env,
    ctx: &[LocalEntry],
    car: Carrier,
    old: &Term,
    new: &Term,
    holes: &[Hole],
    budget: &mut KernelBudget,
) -> Result<Result<Term, &'static str>, Wen4ElabError> {
    let (oh, oargs) = old.collect_app_spine();
    let (nh, nargs) = new.collect_app_spine();
    let Term::Const(rec_id, _) = oh else {
        return Ok(Err(""));
    };
    let Some(DeclKindV2::Recursor(info)) = env.get(*rec_id).map(|d| &d.kind) else {
        return Ok(Err(""));
    };
    let p = info.major_arg_pos;
    if oh != nh || oargs.len() != nargs.len() || oargs.len() <= p {
        return Ok(Err("the recursor is not applied to its major premise"));
    }
    if oargs[p] != nargs[p] {
        return Ok(Err(""));
    }
    if oargs.len() != p + 1 {
        return Ok(Err("the recursion yields a function that is applied to further arguments"));
    }
    if info.num_indices != 0 || info.num_params != 0 || env.get(*rec_id).map(|d| d.level_params) != Some(1) {
        return Ok(Err("the inductive has parameters, indices or universe parameters"));
    }
    let carrier_ty = if car == Carrier::Rat { dsrat() } else { dint() };
    if oargs[0] != nargs[0] || !matches!(oargs[0], Term::Lam { body, .. } if **body == carrier_ty) {
        return Ok(Err("the motive is not the constant 整数/有理 carrier"));
    }
    let Some(DeclKindV2::Inductive(ind)) = env.get(info.ind_id).map(|d| &d.kind) else {
        return Ok(Err("the recursor's inductive is not declared"));
    };
    if ind.ctor_ids.len() != info.num_minors as usize {
        return Ok(Err("the recursor's minor premises do not match its constructors"));
    }
    // `R n` with the motive and minors of `args` lifted over `s` binders.
    let r_at = |args: &[&Term], s: u32, major: Term, budget: &mut KernelBudget| -> Result<Term, Wen4ElabError> {
        let mut t = oh.clone();
        for a in &args[..p] {
            t = Term::app(t, a.shift(s, 0, budget)?);
        }
        Ok(Term::app(t, major))
    };
    let ind_ty = Term::const_simple(info.ind_id);
    let motive = Term::lam(
        RoleSlot::Motive,
        ind_ty,
        carrier_eq(car, r_at(&oargs, 1, Term::Var(0), budget)?, r_at(&nargs, 1, Term::Var(0), budget)?),
    );
    let mut proof_args = vec![motive];
    for (c_idx, ctor) in ind.ctor_ids.iter().enumerate() {
        let Some(decl) = env.get(*ctor) else {
            return Ok(Err("a constructor is not declared"));
        };
        let DeclKindV2::Ctor(ci) = &decl.kind else {
            return Ok(Err("a constructor is not declared"));
        };
        if decl.level_params != 0
            || ci.num_params != 0
            || ci.fields.iter().any(|(_, ty)| crate::rat_diff_expr::has_loose_var(ty, 0))
            || ci.rec_fields.iter().any(|rf| rf.binder_count != 0 || !rf.target_indices.is_empty())
        {
            return Ok(Err("a constructor has dependent or higher-order fields"));
        }
        let (nf, r) = (ci.fields.len() as u32, ci.rec_fields.len() as u32);
        let d = nf + r;
        let mut ctx2 = ctx.to_vec();
        for (_, ty) in &ci.fields {
            ctx2.push(LocalEntry { ty: ty.clone(), val: None });
        }
        // Induction hypotheses, each typed in the context before it.
        let mut ih_tys = Vec::new();
        for (j, rf) in ci.rec_fields.iter().enumerate() {
            let f = Term::Var(j as u32 + nf - 1 - rf.field_idx);
            let s = nf + j as u32;
            let ty = carrier_eq(car, r_at(&oargs, s, f.clone(), budget)?, r_at(&nargs, s, f, budget)?);
            ctx2.push(LocalEntry { ty: ty.clone(), val: None });
            ih_tys.push(ty);
        }
        let fields: Vec<Term> = (0..nf).map(|i| Term::Var(r + nf - 1 - i)).collect();
        let mut holes2 = Vec::with_capacity(holes.len() + r as usize);
        for h in holes {
            holes2.push(h.shift(d, budget)?);
        }
        let (mut rec_old, mut rec_new) = (Vec::new(), Vec::new());
        for (j, rf) in ci.rec_fields.iter().enumerate() {
            let f = fields[rf.field_idx as usize].clone();
            let (a, b) = (r_at(&oargs, d, f.clone(), budget)?, r_at(&nargs, d, f, budget)?);
            holes2.push(Hole { car, a: a.clone(), b: b.clone(), h: Term::Var(r - 1 - j as u32) });
            rec_old.push(a);
            rec_new.push(b);
        }
        let reduct = |minor: &Term, recs: Vec<Term>, budget: &mut KernelBudget| -> Result<Term, Wen4ElabError> {
            let applied = Term::app_many(minor.shift(d, 0, budget)?, fields.iter().cloned().chain(recs));
            unfold_head(env, &ctx2, &applied, budget)
        };
        let ro = reduct(oargs[1 + c_idx], rec_old, budget)?;
        let rn = reduct(nargs[1 + c_idx], rec_new, budget)?;
        let ctor_app = Term::app_many(Term::const_simple(*ctor), fields.iter().cloned());
        let want = carrier_eq(car, r_at(&oargs, d, ctor_app.clone(), budget)?, r_at(&nargs, d, ctor_app, budget)?);
        let body = match congr(env, &ctx2, car, &ro, &rn, &holes2, budget)? {
            Some(pf) => pf,
            None => carrier_refl(car, &ro),
        };
        let mut minor = ascribe(want, body);
        for ty in ih_tys.into_iter().rev() {
            minor = Term::lam(RoleSlot::Premise, ty, minor);
        }
        for (role, ty) in ci.fields.iter().rev() {
            minor = Term::lam(*role, ty.clone(), minor);
        }
        proof_args.push(minor);
    }
    proof_args.push(oargs[p].clone());
    let pf = Term::app_many(Term::const_with(*rec_id, vec![Level::zero()]), proof_args);
    Ok(Ok(ascribe(carrier_eq(car, old.clone(), new.clone()), pf)))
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

/// `Π (x : dom). cod` (role kept), with `DNot P` read as `P → DFalse`.
fn as_pi(t: &Term) -> Option<(RoleSlot, Term, Term)> {
    match t {
        Term::Pi { role, dom, cod } => Some((*role, dom.as_ref().clone(), cod.as_ref().clone())),
        Term::App(f, p) if matches!(f.as_ref(), Term::Const(CID_NOT, _)) => {
            Some((RoleSlot::Premise, p.as_ref().clone(), Term::const_simple(CID_FALSE)))
        }
        _ => None,
    }
}

fn as_binary(t: &Term, cid: u32) -> Option<(Term, Term)> {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(c, _), [p, q]) if *c == cid => Some(((*p).clone(), (*q).clone())),
        _ => None,
    }
}

/// `DExists.{l} T P` as `(l, T, P)`.
fn as_exists(t: &Term) -> Option<(Vec<Level>, Term, Term)> {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_EXISTS, lv), [ty, p]) => Some((lv.clone(), (*ty).clone(), (*p).clone())),
        _ => None,
    }
}

/// `P x` for the predicate `P` of an existential, in the context extended by `x : T` (`Var 0`):
/// the body itself when `P` is a λ, else `P↑ x`.
fn pred_at_var0(p: &Term, budget: &mut KernelBudget) -> Result<Term, Wen4ElabError> {
    Ok(match p {
        Term::Lam { body, .. } => body.as_ref().clone(),
        _ => Term::app(p.shift(1, 0, budget)?, Term::Var(0)),
    })
}

/// One δ step at the head of `t` (a transparent definition), with the head β-redexes reduced.
fn delta_beta(env: &Env, t: &Term, budget: &mut KernelBudget) -> Result<Option<Term>, Wen4ElabError> {
    let (hd, args) = t.collect_app_spine();
    let Term::Const(cid, lvls) = hd else {
        return Ok(None);
    };
    let Some(DeclKindV2::Def { val, transparent: true }) = env.get(*cid).map(|d| &d.kind) else {
        return Ok(None);
    };
    let mut cur = val.subst_levels(lvls, budget)?;
    for a in args {
        cur = match cur {
            Term::Lam { body, .. } => body.subst_var(0, a, budget)?,
            other => Term::app(other, a.clone()),
        };
    }
    Ok(Some(cur))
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
            let cl = congr(env, ctx, cw, ol, nl, core::slice::from_ref(hole), budget)?;
            let cr = congr(env, ctx, cw, or, nr, core::slice::from_ref(hole), budget)?;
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
    if let (Some((role, wd, wc)), Some((_, hd, hc))) = (as_pi(want), as_pi(have)) {
        // `λ (x : wd). convert(have_pf (convert x : hd)) : wc`. Equal domains (every `凡`, and
        // a `若` premise without the hole) make it pointwise, dependent or not; otherwise the
        // premise is converted the other way, which needs a body that does not use it.
        let same_dom = wd == hd;
        if !same_dom && (mentions_var0(&wc) || mentions_var0(&hc)) {
            return Err(unsupported(String::from(
                "the rewritten term is in the domain of a product whose body depends on that \
                 bound variable (not attempted)",
            )));
        }
        let mut ctx2 = ctx.to_vec();
        ctx2.push(LocalEntry {
            ty: wd.clone(),
            val: None,
        });
        let hole1 = hole.shift(1, budget)?;
        let arg = if same_dom {
            Term::Var(0)
        } else {
            let wd1 = wd.shift(1, 0, budget)?;
            let hd1 = hd.shift(1, 0, budget)?;
            convert(env, &ctx2, &wd1, Term::Var(0), &hd1, !want_is_old, &hole1, budget)?
        };
        let applied = Term::app(have_pf.shift(1, 0, budget)?, arg);
        let body = convert(env, &ctx2, &hc, applied, &wc, want_is_old, &hole1, budget)?;
        return Ok(Term::lam(role, wd, body));
    }
    if let (Some((wa, wb)), Some((ha, hb))) = (as_binary(want, CID_AND), as_binary(have, CID_AND)) {
        let left = apps(
            Term::const_simple(CID_AND_LEFT),
            vec![ha.clone(), hb.clone(), have_pf.clone()],
        );
        let right = apps(Term::const_simple(CID_AND_RIGHT), vec![ha.clone(), hb.clone(), have_pf]);
        let pa = convert(env, ctx, &ha, left, &wa, want_is_old, hole, budget)?;
        let pb = convert(env, ctx, &hb, right, &wb, want_is_old, hole, budget)?;
        return Ok(apps(Term::const_simple(CID_AND_CONJ), vec![wa, wb, pa, pb]));
    }
    if let (Some((wa, wb)), Some((ha, hb))) = (as_binary(want, CID_OR), as_binary(have, CID_OR)) {
        // `DOr.rec ha hb (λ_. want) (λ p. inl (convert p)) (λ q. inr (convert q)) have_pf`.
        let hole1 = hole.shift(1, budget)?;
        let (wa1, wb1) = (wa.shift(1, 0, budget)?, wb.shift(1, 0, budget)?);
        let branch = |h: &Term, w: &Term, inj: u32, budget: &mut KernelBudget| -> Result<Term, Wen4ElabError> {
            let mut ctx2 = ctx.to_vec();
            ctx2.push(LocalEntry {
                ty: h.clone(),
                val: None,
            });
            let (h1, w1) = (h.shift(1, 0, budget)?, w.shift(1, 0, budget)?);
            let p = convert(env, &ctx2, &h1, Term::Var(0), &w1, want_is_old, &hole1, budget)?;
            Ok(Term::lam(
                RoleSlot::Premise,
                h.clone(),
                apps(Term::const_simple(inj), vec![wa1.clone(), wb1.clone(), p]),
            ))
        };
        let inl = branch(&ha, &wa, CID_OR_INL, budget)?;
        let inr = branch(&hb, &wb, CID_OR_INR, budget)?;
        let motive = Term::lam(RoleSlot::Premise, have.clone(), want.shift(1, 0, budget)?);
        return Ok(apps(Term::const_simple(CID_OR_REC), vec![ha, hb, motive, inl, inr, have_pf]));
    }
    if let (Some((lw, tw, pw)), Some((lh, th, ph))) = (as_exists(want), as_exists(have)) {
        if lw == lh && tw == th {
            // `DExists.rec T ph (λ_. want) (λ x (h : ph x). intro T pw x (convert h)) have_pf`.
            let mut ctx2 = ctx.to_vec();
            ctx2.push(LocalEntry {
                ty: tw.clone(),
                val: None,
            });
            let ph_x = pred_at_var0(&ph, budget)?;
            ctx2.push(LocalEntry {
                ty: ph_x.clone(),
                val: None,
            });
            let ph_x1 = ph_x.shift(1, 0, budget)?;
            let pw_x1 = pred_at_var0(&pw, budget)?.shift(1, 0, budget)?;
            let hole2 = hole.shift(2, budget)?;
            let body = convert(env, &ctx2, &ph_x1, Term::Var(0), &pw_x1, want_is_old, &hole2, budget)?;
            let intro = apps(
                Term::const_with(CID_EXISTS_INTRO, lw.clone()),
                vec![tw.shift(2, 0, budget)?, pw.shift(2, 0, budget)?, Term::Var(1), body],
            );
            let minor = Term::lam(RoleSlot::Value, tw.clone(), Term::lam(RoleSlot::Premise, ph_x, intro));
            let motive = Term::lam(RoleSlot::Motive, have.clone(), want.shift(1, 0, budget)?);
            return Ok(apps(
                Term::const_with(CID_EXISTS_REC, lw),
                vec![tw, ph, motive, minor, have_pf],
            ));
        }
    }
    // A defined proposition: one δ step on both sides, then retry.
    let (w2, h2) = (delta_beta(env, want, budget)?, delta_beta(env, have, budget)?);
    if w2.is_some() || h2.is_some() {
        let w2 = w2.unwrap_or_else(|| want.clone());
        let h2 = h2.unwrap_or_else(|| have.clone());
        let pf = convert(env, ctx, &h2, have_pf, &w2, want_is_old, hole, budget)?;
        return Ok(ascribe(want.clone(), pf));
    }
    let head = want.collect_app_spine().0.clone();
    Err(unsupported(format!(
        "a goal headed by `{}` is neither a 不逾/严不及/同 relation nor a connective",
        head_name(env, &head)
    )))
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

/// The residual non-congruences that `.wen4` cannot state directly (a function variable, a
/// projection, a 自然数 denominator) must fail closed with their reason.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::prelude::{dsrat, install_wen4_prelude_v2, CID_SRAT_DEN_PRED, CID_SRAT_FRAC, CID_SRAT_NUM};
    use alloc::collections::BTreeMap;

    /// `[f : 有理 → 有理, x y : 有理, h : x ≈ y]`; `M[x]` is transported from `M[y]`.
    fn transport_err(m: impl Fn(Term) -> Term) -> Wen4ElabError {
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        install_wen4_prelude_v2(&mut env, &mut BTreeMap::new(), &mut Vec::new(), &mut budget).unwrap();
        let entry = |ty: Term| LocalEntry { ty, val: None };
        let ctx = vec![
            entry(Term::arrow(dsrat(), dsrat())),
            entry(dsrat()),
            entry(dsrat()),
            entry(dsrat_eq_ty(Term::Var(1), Term::Var(0))),
        ];
        let (x, y) = (Term::Var(2), Term::Var(1));
        let hole = Hole { car: Carrier::Rat, a: x.clone(), b: y.clone(), h: Term::Var(0) };
        transport_rewrite(&env, &ctx, &m(x), &m(y), Term::Var(0), &hole, &mut budget).unwrap_err()
    }

    #[test]
    fn function_variable_projection_and_denominator_fail_closed() {
        let f = Term::Var(3);
        let err = transport_err(|t| dsrat_eq_ty(Term::app(f.clone(), t), Term::app(f.clone(), Term::Var(1))));
        assert_eq!(err.code, E_REWRITE_UNSUPPORTED);
        assert!(err.detail.contains("arbitrary function"), "{}", err.detail);

        let num = |t: Term| Term::app(Term::const_simple(CID_SRAT_NUM), t);
        let err = transport_err(|t| dint_eq_ty(num(t), num(Term::Var(1))));
        assert_eq!(err.code, E_REWRITE_UNSUPPORTED);
        assert!(err.detail.contains("major premise"), "{}", err.detail);

        let frac = |t: Term| {
            apps(
                Term::const_simple(CID_SRAT_FRAC),
                vec![
                    Term::app(Term::const_simple(CID_INT_OF_NAT), succ(crate::prelude::zero())),
                    Term::app(Term::const_simple(CID_SRAT_DEN_PRED), t),
                ],
            )
        };
        let err = transport_err(|t| dsrat_eq_ty(frac(t), frac(Term::Var(1))));
        assert_eq!(err.code, E_REWRITE_UNSUPPORTED);
        assert!(err.detail.contains("自然数 field"), "{}", err.detail);
    }

    /// A defined proposition (`P z := z 不逾 0` over 整数) is unfolded one δ step and transported;
    /// the result is checked by the kernel against `P x`.
    #[test]
    fn defined_proposition_unfolds_and_kernel_checks() {
        use crate::prelude::{dint, dint_le_ty, install_srat_lemmas_v2, USER_CONST_FLOOR};
        use daoli_kernel_v2::{infer_type_with_ctx, is_def_eq_with_ctx, DeclInputV2, PrecondHeader, WallTaint};
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        install_wen4_prelude_v2(&mut env, &mut BTreeMap::new(), &mut Vec::new(), &mut budget).unwrap();
        install_srat_lemmas_v2(&mut env, &mut Vec::new(), &mut budget).unwrap();
        let p_id = USER_CONST_FLOOR;
        let zero_i = Term::app(Term::const_simple(CID_INT_OF_NAT), crate::prelude::zero());
        env.add_decl(
            DeclInputV2::Def {
                id: p_id,
                name: String::from("w4_test_pred"),
                level_params: 0,
                level_constraints: Vec::new(),
                taint: WallTaint::pure_s1(),
                precond: PrecondHeader::top(),
                stratum: None,
                ty: Term::arrow(dint(), Term::prop()),
                val: Term::lam(RoleSlot::Value, dint(), dint_le_ty(Term::Var(0), zero_i)),
                transparent: true,
            },
            &mut budget,
        )
        .unwrap();
        let pred = |t: Term| Term::app(Term::const_simple(p_id), t);
        let entry = |ty: Term| LocalEntry { ty, val: None };
        // `[x y : 整数, h : x ≈ y, p : P y]`
        let ctx = vec![
            entry(dint()),
            entry(dint()),
            entry(dint_eq_ty(Term::Var(1), Term::Var(0))),
            entry(pred(Term::Var(1))),
        ];
        let hole = Hole { car: Carrier::Int, a: Term::Var(3), b: Term::Var(2), h: Term::Var(1) };
        let (old, new) = (pred(Term::Var(3)), pred(Term::Var(2)));
        let pf = transport_rewrite(&env, &ctx, &old, &new, Term::Var(0), &hole, &mut budget).unwrap();
        let ty = infer_type_with_ctx(&env, &ctx, &pf, &mut budget).unwrap();
        assert!(is_def_eq_with_ctx(&env, &ctx, &ty, &old, &mut budget).unwrap());
    }

    /// `dsrat_pow x n ≈ dsrat_pow y n` for a symbolic exponent `n` (`.wen4` exponents are
    /// literals): induction on `n` at the stuck `DNat.rec`, checked by the kernel.
    #[test]
    fn power_with_symbolic_exponent_by_induction_kernel_checks() {
        use crate::prelude::{install_srat_lemmas_v2, CID_SRAT_POW};
        use daoli_kernel_v2::{infer_type_with_ctx, is_def_eq_with_ctx};
        let mut budget = KernelBudget::default();
        let mut env = Env::new();
        install_wen4_prelude_v2(&mut env, &mut BTreeMap::new(), &mut Vec::new(), &mut budget).unwrap();
        install_srat_lemmas_v2(&mut env, &mut Vec::new(), &mut budget).unwrap();
        let entry = |ty: Term| LocalEntry { ty, val: None };
        // `[n : 自然数, x y : 有理, h : x ≈ y]`
        let ctx = vec![entry(nat()), entry(dsrat()), entry(dsrat()), entry(dsrat_eq_ty(Term::Var(1), Term::Var(0)))];
        let pow = |t: Term| apps(Term::const_simple(CID_SRAT_POW), vec![t, Term::Var(3)]);
        let hole = Hole { car: Carrier::Rat, a: Term::Var(2), b: Term::Var(1), h: Term::Var(0) };
        let old = dsrat_eq_ty(pow(Term::Var(2)), pow(Term::Var(1)));
        let new = dsrat_eq_ty(pow(Term::Var(1)), pow(Term::Var(1)));
        let pf = transport_rewrite(&env, &ctx, &old, &new, srat_refl(pow(Term::Var(1))), &hole, &mut budget).unwrap();
        let ty = infer_type_with_ctx(&env, &ctx, &pf, &mut budget).unwrap();
        assert!(is_def_eq_with_ctx(&env, &ctx, &ty, &old, &mut budget).unwrap());
    }
}
