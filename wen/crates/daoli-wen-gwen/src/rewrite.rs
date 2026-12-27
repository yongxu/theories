//! Strict + fluent single-step equational rewrite and predicate transport
//! engine for general Wen (`.gwen`), built on [`super::unify`] and [`Sem`].
//!
//! Capabilities:
//! - **Step A (strict direct)**: find a single-hole context `C[□]` (supporting
//!   simultaneous replacement of identical occurrences of `a ↦ b` with one
//!   `同映`) and unique instantiation of the leading `∀` binders of the equality
//!   lemma so that `C[a] ≡ lhs` and `C[b] ≡ rhs`.
//! - **Step B (fluent transparent unfold)**: if Step A finds zero matches,
//!   expand transparent (`Shown` only, never `Hidden`/`Opaque`) definitions in
//!   bounded outermost waves to expose the redex and retry matching.
//! - **Rule A1 ambiguity refusal**: if two or more genuinely distinct
//!   `(C[□], inst_args)` solutions produce the same `lhs -> rhs` step, fail
//!   closed with `E-GEN-REWRITE-AMBIGUOUS`, describing competing instantiations
//!   and advising explicit `由 换 (h arg)`.
//! - **Never skip 2 propositional rewrites in 1 step**: `C[a]` must be
//!   definitionally equal to `lhs` and `C[b]` must be definitionally equal to
//!   `rhs`.
//! - **Predicate transport** ([`plan_transport`]): abstracts `b` (or `a` when
//!   reversed) out of the expected goal into `P : A → Prop` for `同延`.
//!
//! Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::Level;

use daoli_wen_skin::engine::{Entry, Sem, SemBody};
use daoli_wen_skin::tm::{apps, deeper, inst, inst_univ, mk, shift, spine, GRef, Tm, STEPS_SPENT, T};

use super::unify::{fits, MetaCtx, ULevel, UTm, UnifyError};

/// Maximum number of transparent unfolding waves tried in Step B.
pub const MAX_REWRITE_UNFOLD_WAVES: usize = 16;

/// Maximum number of distinct solutions collected before stopping ambiguity check.
const MAX_SOLUTIONS_COLLECTED: usize = 8;

// ---------------------------------------------------------------------------
// Errors & public types
// ---------------------------------------------------------------------------

/// Diagnostic error from equational rewriting or predicate transport.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteError {
    pub code: &'static str,
    pub msg: String,
}

impl RewriteError {
    pub fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self { code, msg: msg.into() }
    }

    pub fn rewrite(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-REWRITE", msg)
    }

    pub fn ambiguous(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-REWRITE-AMBIGUOUS", msg)
    }

    pub fn eq_type(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-REWRITE-TYPE", msg)
    }
}

impl core::fmt::Display for RewriteError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.code, self.msg)
    }
}

/// Global references to the bootstrap equality family (`同`, `同对`, `同传`,
/// `同映`, `同延`). Note: `同反` (`Eq.refl`) is constructor 0 of `同`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EqCombinators {
    pub eq: GRef,
    pub eq_symm: GRef,
    pub eq_trans: GRef,
    pub eq_cong: GRef,
    pub eq_subst: GRef,
}

/// Structured result of planning a single-step rewrite or predicate transport.
#[derive(Clone, Debug)]
pub(crate) struct RewriteSolution {
    /// Complete kernel proof term ready for admission / elaboration.
    pub proof_tm: T,
    /// Instantiated arguments supplied to the leading `∀` binders of `eq_proof_tm`.
    #[cfg(test)]
    pub proof_args: Vec<T>,
    /// Whether `同对` (symmetry) was applied.
    #[cfg(test)]
    pub used_sym: bool,
    /// Whether Step B transparent unfolding was required.
    #[cfg(test)]
    pub unfolded: bool,
    /// Number of simultaneous occurrences replaced by this step.
    #[cfg(test)]
    pub occurrence_count: usize,
}

// ---------------------------------------------------------------------------
// Internal representation of an opened equality lemma
// ---------------------------------------------------------------------------

pub(super) struct OpenedEq {
    pub mctx: MetaCtx,
    pub arg_metas: Vec<UTm>,
    pub u_level: Level,
    pub carrier_ty: UTm,
    pub orig_a: UTm,
    pub orig_b: UTm,
}

/// Infer the type of `eq_proof_tm`, peel its leading `∀` binders into fresh
/// metavariables in a fresh [`MetaCtx`], and verify its head is `(@ 同 u) A a b`.
pub(super) fn open_eq_lemma(
    sem: &mut Sem,
    ctx: &[Entry],
    eq_gref: GRef,
    eq_proof_tm: &T,
) -> Result<OpenedEq, RewriteError> {
    let raw_ty = sem
        .infer(&mut ctx.to_vec(), eq_proof_tm, 0)
        .map_err(|e| RewriteError::eq_type(format!("failed to infer equality proof type: {e}")))?;
    let mut mctx = MetaCtx::new();
    let mut cur = UTm::from_tm(&raw_ty);
    let mut arg_metas = Vec::new();
    let base_len = ctx.len();

    for _ in 0..64 {
        // Reduce ground head to expose hidden `∀` behind transparent defs.
        if !cur.has_any_meta() {
            if let Ok(cur_tm) = cur.to_tm() {
                if let Ok(w) = sem.whnf(ctx, &cur_tm) {
                    cur = UTm::from_tm(&w);
                }
            }
        }
        match cur {
            UTm::Pi(dom, cod) => {
                let m = mctx.fresh_term_meta(base_len, (*dom).clone());
                let mu = UTm::Meta(m, vec![]);
                cur = cod.inst(&mu).map_err(|e| RewriteError::eq_type(e.msg))?;
                arg_metas.push(mu);
            }
            other => {
                cur = other;
                break;
            }
        }
    }

    let (head, sp) = cur.spine();
    let (u_level, carrier_ty, orig_a, orig_b) = match (head, sp.as_slice()) {
        (UTm::Const(g, ls), [a_ty, a, b]) if g == eq_gref && ls.len() == 1 => {
            let lv = match &ls[0] {
                ULevel::Meta(_) => {
                    return Err(RewriteError::eq_type(
                        "equality carrier universe level must be determined",
                    ));
                }
                other => other
                    .to_level()
                    .map_err(|e| RewriteError::eq_type(e.msg))?,
            };
            (lv, a_ty.clone(), a.clone(), b.clone())
        }
        _ => {
            return Err(RewriteError::eq_type(
                "expected an equality proof of type `∀ ..., (@ 同 u) A a b`",
            ));
        }
    };

    Ok(OpenedEq { mctx, arg_metas, u_level, carrier_ty, orig_a, orig_b })
}

// ---------------------------------------------------------------------------
// Path-based subterm collection & de Bruijn context abstraction
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NavStep {
    AppFun,
    AppArg,
    LamDom,
    LamBody,
    PiDom,
    PiBody,
    LetTy,
    LetVal,
    LetBody,
    FixTy,
    FixBody,
}

#[derive(Clone, Debug)]
pub(super) struct SubPos {
    pub path: Vec<NavStep>,
    /// The subterm shifted down by binder depth so it lives in the outer `ctx`.
    pub sub_outer: T,
}

/// Every place in `root`, each paid for: a search that stopped early could miss a second reading.
pub(super) fn collect_subpositions(root: &T, steps: &mut u64) -> Result<Vec<SubPos>, RewriteError> {
    let mut out = Vec::new();
    let mut path = Vec::new();
    collect_rec(root, 0, &mut path, &mut out, steps, 0)?;
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn collect_rec(
    t: &T,
    depth: u32,
    path: &mut Vec<NavStep>,
    out: &mut Vec<SubPos>,
    steps: &mut u64,
    rec_d: u32,
) -> Result<(), RewriteError> {
    let rec_d = deeper(rec_d).map_err(RewriteError::rewrite)?;
    daoli_wen_skin::tm::tick(steps).map_err(RewriteError::rewrite)?;

    if depth == 0 {
        out.push(SubPos { path: path.clone(), sub_outer: t.clone() });
    } else if let Ok(unshifted) = unshift_if_independent(t, depth, 0, 0, steps) {
        if let Some(sub_outer) = unshifted {
            out.push(SubPos { path: path.clone(), sub_outer });
        }
    }

    match &**t {
        Tm::App(f, a) => {
            path.push(NavStep::AppFun);
            collect_rec(f, depth, path, out, steps, rec_d)?;
            path.pop();
            path.push(NavStep::AppArg);
            collect_rec(a, depth, path, out, steps, rec_d)?;
            path.pop();
        }
        Tm::Lam(a, b) => {
            path.push(NavStep::LamDom);
            collect_rec(a, depth, path, out, steps, rec_d)?;
            path.pop();
            path.push(NavStep::LamBody);
            collect_rec(b, depth + 1, path, out, steps, rec_d)?;
            path.pop();
        }
        Tm::Pi(a, b) => {
            path.push(NavStep::PiDom);
            collect_rec(a, depth, path, out, steps, rec_d)?;
            path.pop();
            path.push(NavStep::PiBody);
            collect_rec(b, depth + 1, path, out, steps, rec_d)?;
            path.pop();
        }
        Tm::Let(ty, val, body) => {
            path.push(NavStep::LetTy);
            collect_rec(ty, depth, path, out, steps, rec_d)?;
            path.pop();
            path.push(NavStep::LetVal);
            collect_rec(val, depth, path, out, steps, rec_d)?;
            path.pop();
            path.push(NavStep::LetBody);
            collect_rec(body, depth + 1, path, out, steps, rec_d)?;
            path.pop();
        }
        Tm::Fix(ty, body) => {
            path.push(NavStep::FixTy);
            collect_rec(ty, depth, path, out, steps, rec_d)?;
            path.pop();
            path.push(NavStep::FixBody);
            collect_rec(body, depth + 1, path, out, steps, rec_d)?;
            path.pop();
        }
        Tm::Sort(_) | Tm::Var(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {}
    }
    Ok(())
}

/// Shift every free variable `>= cutoff + by` down by `by`.
/// Returns `Ok(None)` if any free variable lies in `[cutoff, cutoff + by)`.
fn unshift_if_independent(
    t: &T,
    by: u32,
    cutoff: u32,
    rec_d: u32,
    steps: &mut u64,
) -> Result<Option<T>, String> {
    if by == 0 {
        return Ok(Some(t.clone()));
    }
    let rec_d = deeper(rec_d)?;
    daoli_wen_skin::tm::tick(steps)?;
    Ok(match &**t {
        Tm::Var(i) if *i >= cutoff + by => Some(mk(Tm::Var(*i - by))),
        Tm::Var(i) if *i >= cutoff => None,
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
            Some(t.clone())
        }
        Tm::Pi(a, b) => match (
            unshift_if_independent(a, by, cutoff, rec_d, steps)?,
            unshift_if_independent(b, by, cutoff + 1, rec_d, steps)?,
        ) {
            (Some(x), Some(y)) => Some(mk(Tm::Pi(x, y))),
            _ => None,
        },
        Tm::Lam(a, b) => match (
            unshift_if_independent(a, by, cutoff, rec_d, steps)?,
            unshift_if_independent(b, by, cutoff + 1, rec_d, steps)?,
        ) {
            (Some(x), Some(y)) => Some(mk(Tm::Lam(x, y))),
            _ => None,
        },
        Tm::Fix(a, b) => match (
            unshift_if_independent(a, by, cutoff, rec_d, steps)?,
            unshift_if_independent(b, by, cutoff + 1, rec_d, steps)?,
        ) {
            (Some(x), Some(y)) => Some(mk(Tm::Fix(x, y))),
            _ => None,
        },
        Tm::App(f, a) => match (
            unshift_if_independent(f, by, cutoff, rec_d, steps)?,
            unshift_if_independent(a, by, cutoff, rec_d, steps)?,
        ) {
            (Some(x), Some(y)) => Some(mk(Tm::App(x, y))),
            _ => None,
        },
        Tm::Let(a, v, b) => match (
            unshift_if_independent(a, by, cutoff, rec_d, steps)?,
            unshift_if_independent(v, by, cutoff, rec_d, steps)?,
            unshift_if_independent(b, by, cutoff + 1, rec_d, steps)?,
        ) {
            (Some(x), Some(y), Some(z)) => Some(mk(Tm::Let(x, y, z))),
            _ => None,
        },
    })
}

/// Abstract every syntactic occurrence of `target` (which lives in outer `ctx`)
/// out of `t` into a new `Var(0)` slot (shifting all other free variables up by 1).
/// Returns `(body_under_new_binder, count_replaced)`.
fn abstract_all_occurrences(
    t: &T,
    target: &T,
    depth: u32,
    rec_d: u32,
    steps: &mut u64,
) -> Result<(T, usize), RewriteError> {
    let rec_d = deeper(rec_d).map_err(RewriteError::rewrite)?;
    daoli_wen_skin::tm::tick(steps).map_err(RewriteError::rewrite)?;

    let lifted_target = shift(target, depth, 0, rec_d, steps).map_err(RewriteError::rewrite)?;
    if **t == *lifted_target {
        return Ok((mk(Tm::Var(depth)), 1));
    }
    Ok(match &**t {
        Tm::Var(i) if *i >= depth => (mk(Tm::Var(*i + 1)), 0),
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
            (t.clone(), 0)
        }
        Tm::App(f, a) => {
            let (f2, c1) = abstract_all_occurrences(f, target, depth, rec_d, steps)?;
            let (a2, c2) = abstract_all_occurrences(a, target, depth, rec_d, steps)?;
            (mk(Tm::App(f2, a2)), c1 + c2)
        }
        Tm::Lam(a, b) => {
            let (a2, c1) = abstract_all_occurrences(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_occurrences(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Lam(a2, b2)), c1 + c2)
        }
        Tm::Pi(a, b) => {
            let (a2, c1) = abstract_all_occurrences(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_occurrences(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Pi(a2, b2)), c1 + c2)
        }
        Tm::Fix(a, b) => {
            let (a2, c1) = abstract_all_occurrences(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_occurrences(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Fix(a2, b2)), c1 + c2)
        }
        Tm::Let(a, v, b) => {
            let (a2, c1) = abstract_all_occurrences(a, target, depth, rec_d, steps)?;
            let (v2, c2) = abstract_all_occurrences(v, target, depth, rec_d, steps)?;
            let (b2, c3) = abstract_all_occurrences(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Let(a2, v2, b2)), c1 + c2 + c3)
        }
    })
}

/// Abstract ONLY the single subterm at `path` into `Var(0)` (shifting all other
/// free variables up by 1).
pub(super) fn abstract_at_path(
    t: &T,
    path: &[NavStep],
    depth: u32,
    rec_d: u32,
    steps: &mut u64,
) -> Result<T, RewriteError> {
    let rec_d = deeper(rec_d).map_err(RewriteError::rewrite)?;
    if path.is_empty() {
        return Ok(mk(Tm::Var(depth)));
    }
    let step = path[0];
    let rest = &path[1..];
    Ok(match (&**t, step) {
        (Tm::App(f, a), NavStep::AppFun) => mk(Tm::App(
            abstract_at_path(f, rest, depth, rec_d, steps)?,
            shift(a, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
        )),
        (Tm::App(f, a), NavStep::AppArg) => mk(Tm::App(
            shift(f, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            abstract_at_path(a, rest, depth, rec_d, steps)?,
        )),
        (Tm::Lam(a, b), NavStep::LamDom) => mk(Tm::Lam(
            abstract_at_path(a, rest, depth, rec_d, steps)?,
            shift(b, 1, depth + 1, rec_d, steps).map_err(RewriteError::rewrite)?,
        )),
        (Tm::Lam(a, b), NavStep::LamBody) => mk(Tm::Lam(
            shift(a, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            abstract_at_path(b, rest, depth + 1, rec_d, steps)?,
        )),
        (Tm::Pi(a, b), NavStep::PiDom) => mk(Tm::Pi(
            abstract_at_path(a, rest, depth, rec_d, steps)?,
            shift(b, 1, depth + 1, rec_d, steps).map_err(RewriteError::rewrite)?,
        )),
        (Tm::Pi(a, b), NavStep::PiBody) => mk(Tm::Pi(
            shift(a, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            abstract_at_path(b, rest, depth + 1, rec_d, steps)?,
        )),
        (Tm::Fix(a, b), NavStep::FixTy) => mk(Tm::Fix(
            abstract_at_path(a, rest, depth, rec_d, steps)?,
            shift(b, 1, depth + 1, rec_d, steps).map_err(RewriteError::rewrite)?,
        )),
        (Tm::Fix(a, b), NavStep::FixBody) => mk(Tm::Fix(
            shift(a, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            abstract_at_path(b, rest, depth + 1, rec_d, steps)?,
        )),
        (Tm::Let(a, v, b), NavStep::LetTy) => mk(Tm::Let(
            abstract_at_path(a, rest, depth, rec_d, steps)?,
            shift(v, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            shift(b, 1, depth + 1, rec_d, steps).map_err(RewriteError::rewrite)?,
        )),
        (Tm::Let(a, v, b), NavStep::LetVal) => mk(Tm::Let(
            shift(a, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            abstract_at_path(v, rest, depth, rec_d, steps)?,
            shift(b, 1, depth + 1, rec_d, steps).map_err(RewriteError::rewrite)?,
        )),
        (Tm::Let(a, v, b), NavStep::LetBody) => mk(Tm::Let(
            shift(a, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            shift(v, 1, depth, rec_d, steps).map_err(RewriteError::rewrite)?,
            abstract_at_path(b, rest, depth + 1, rec_d, steps)?,
        )),
        _ => return Err(RewriteError::rewrite("internal navigation path mismatch")),
    })
}

fn is_identity_body(body: &T) -> bool {
    matches!(**body, Tm::Var(0))
}

/// η-contract `λ x : A, f x` to `f` (unshifted by 1) when `Var(0)` does not occur free in `f`.
fn eta_contract_pred(carrier_ty: &T, body: &T, steps: &mut u64) -> T {
    if let Tm::App(f, a) = &**body {
        if matches!(**a, Tm::Var(0)) {
            if let Ok(Some(f_unshifted)) = unshift_if_independent(f, 1, 0, 0, steps) {
                return f_unshifted;
            }
        }
    }
    mk(Tm::Lam(carrier_ty.clone(), body.clone()))
}

// ---------------------------------------------------------------------------
// Bounded transparent unfolding (Step B: `Shown` definitions only)
// ---------------------------------------------------------------------------

/// Expand one outermost layer of transparent (`β`, `ζ`, `ι`, and `δ` on
/// `Shown` non-inductive items) redexes throughout `t`.
/// Never unfolds `Hidden` or `Posited` (`Opaque`) items.
pub(super) fn unfold_one_wave(sem: &mut Sem, ctx: &[Entry], t: &T, rec_d: u32) -> Result<(T, bool), RewriteError> {
    let rec_d = deeper(rec_d).map_err(RewriteError::rewrite)?;
    sem.tick().map_err(RewriteError::rewrite)?;

    let (h, args) = spine(t);
    match &*h {
        Tm::Lam(_, b) if !args.is_empty() => {
            let next = inst(b, &args[0], sem.steps()).map_err(RewriteError::rewrite)?;
            return Ok((apps(next, &args[1..]), true));
        }
        Tm::Let(_, v, b) => {
            let next = inst(b, v, sem.steps()).map_err(RewriteError::rewrite)?;
            return Ok((apps(next, &args), true));
        }
        Tm::Var(i) => {
            let idx = *i as usize;
            if let Some(v) = ctx.len().checked_sub(idx + 1).and_then(|k| ctx[k].val.clone()) {
                let sv = shift(&v, *i + 1, 0, rec_d, sem.steps()).map_err(RewriteError::rewrite)?;
                return Ok((apps(sv, &args), true));
            }
        }
        Tm::Const(g, ls) => {
            let item = sem.item(*g).map_err(RewriteError::rewrite)?;
            if let SemBody::Def(body) = &item.body {
                let ib = inst_univ(body, ls, None, rec_d, sem.steps()).map_err(RewriteError::rewrite)?;
                return Ok((apps(ib, &args), true));
            }
        }
        Tm::Rec(..) => {
            let w = sem.whnf(ctx, t).map_err(RewriteError::rewrite)?;
            if w != *t {
                return Ok((w, true));
            }
        }
        _ => {}
    }

    // No head redex: recurse into children (one wave).
    let mut changed = false;
    let out = match &**t {
        Tm::App(f, a) => {
            let (f2, cf) = unfold_one_wave(sem, ctx, f, rec_d)?;
            let (a2, ca) = unfold_one_wave(sem, ctx, a, rec_d)?;
            changed = cf || ca;
            mk(Tm::App(f2, a2))
        }
        Tm::Lam(a, b) => {
            let (a2, ca) = unfold_one_wave(sem, ctx, a, rec_d)?;
            let mut cx = ctx.to_vec();
            cx.push(Entry { ty: a.clone(), val: None });
            let (b2, cb) = unfold_one_wave(sem, &cx, b, rec_d)?;
            changed = ca || cb;
            mk(Tm::Lam(a2, b2))
        }
        Tm::Pi(a, b) => {
            let (a2, ca) = unfold_one_wave(sem, ctx, a, rec_d)?;
            let mut cx = ctx.to_vec();
            cx.push(Entry { ty: a.clone(), val: None });
            let (b2, cb) = unfold_one_wave(sem, &cx, b, rec_d)?;
            changed = ca || cb;
            mk(Tm::Pi(a2, b2))
        }
        Tm::Fix(a, b) => {
            let (a2, ca) = unfold_one_wave(sem, ctx, a, rec_d)?;
            let mut cx = ctx.to_vec();
            cx.push(Entry { ty: a.clone(), val: None });
            let (b2, cb) = unfold_one_wave(sem, &cx, b, rec_d)?;
            changed = ca || cb;
            mk(Tm::Fix(a2, b2))
        }
        Tm::Let(a, v, b) => {
            let (a2, ca) = unfold_one_wave(sem, ctx, a, rec_d)?;
            let (v2, cv) = unfold_one_wave(sem, ctx, v, rec_d)?;
            let mut cx = ctx.to_vec();
            cx.push(Entry { ty: a.clone(), val: Some(v.clone()) });
            let (b2, cb) = unfold_one_wave(sem, &cx, b, rec_d)?;
            changed = ca || cv || cb;
            mk(Tm::Let(a2, v2, b2))
        }
        _ => t.clone(),
    };
    Ok((out, changed))
}

/// Check definitional equality between two meta-free terms using `MetaCtx::unify_tm`
/// (which uses `Sem` strictly on `Shown` defs and bounded unfolding).
///
/// An error means a limit stopped the comparison: the terms may still be equal.
pub(super) fn def_eq_ground(sem: &mut Sem, ctx: &[Entry], a: &T, b: &T) -> Result<bool, UnifyError> {
    if **a == **b {
        return Ok(true);
    }
    let a = UTm::from_tm_paid(a, sem.steps())?;
    let b = UTm::from_tm_paid(b, sem.steps())?;
    fits(MetaCtx::new().unify_tm(sem, ctx, &a, &b))
}

// ---------------------------------------------------------------------------
// Candidate collection & ambiguity handling
// ---------------------------------------------------------------------------

#[derive(Clone)]
pub(super) struct RawCandidate {
    pub proof_args: Vec<T>,
    pub carrier_ty: T,
    pub orig_a: T,
    pub orig_b: T,
    pub src_val: T,
    pub dst_val: T,
    pub pred_body: T,
    pub occurrence_count: usize,
}

fn push_unique_candidate(cands: &mut Vec<RawCandidate>, cand: RawCandidate) {
    let dup = cands.iter().any(|c| {
        c.proof_args == cand.proof_args && c.pred_body == cand.pred_body
    });
    if !dup {
        cands.push(cand);
    }
}

fn format_ambiguous(action: &str, cands: &[RawCandidate], reverse: bool) -> RewriteError {
    let mut parts = Vec::new();
    for (i, c) in cands.iter().take(4).enumerate() {
        parts.push(format!(
            "  #{}: args={:?}, occurrences={}",
            i + 1,
            c.proof_args.len(),
            c.occurrence_count
        ));
    }
    let kw = if reverse { "逆换" } else { "换" };
    RewriteError::ambiguous(format!(
        "Rule A1 ambiguity in {action}: found {} distinct rewrite instantiation(s) for the same step:\n{}\nPlease pass explicit arguments via `由 {kw} (h arg)`.",
        cands.len(),
        parts.join("\n")
    ))
}

/// Search for single-step rewrite candidates `(C[□], inst_args)` matching
/// `lhs -> rhs` against the opened equality lemma.
#[allow(clippy::too_many_arguments)]
fn find_rewrite_candidates(
    sem: &mut Sem,
    ctx: &[Entry],
    opened: &OpenedEq,
    lhs: &T,
    rhs: &T,
    reverse: bool,
    allow_def_eq: bool,
) -> Result<Vec<RawCandidate>, RewriteError> {
    let (src_pat, dst_pat) = if reverse {
        (&opened.orig_b, &opened.orig_a)
    } else {
        (&opened.orig_a, &opened.orig_b)
    };

    let positions = collect_subpositions(lhs, sem.steps())?;
    let mut cands: Vec<RawCandidate> = Vec::new();
    let ctx_len = ctx.len();

    for pos in &positions {
        if cands.len() >= MAX_SOLUTIONS_COLLECTED {
            break;
        }
        let mut mctx = opened.mctx.clone();
        let sub_u = UTm::from_tm_paid(&pos.sub_outer, sem.steps()).map_err(undecided)?;
        let unify_res = if allow_def_eq {
            mctx.unify_tm(sem, ctx, src_pat, &sub_u)
        } else {
            mctx.unify_tm_strict(sem, ctx, src_pat, &sub_u)
        };
        if !fits(unify_res).map_err(undecided)? {
            continue;
        }
        // Require every leading `∀` meta to be solved (no guessing!).
        let Ok(proof_args) = opened
            .arg_metas
            .iter()
            .map(|m| mctx.zonk_tm_at(m, ctx_len))
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };
        let Ok(carrier_ty) = mctx.zonk_tm_at(&opened.carrier_ty, ctx_len) else {
            continue;
        };
        let Ok(orig_a) = mctx.zonk_tm_at(&opened.orig_a, ctx_len) else {
            continue;
        };
        let Ok(orig_b) = mctx.zonk_tm_at(&opened.orig_b, ctx_len) else {
            continue;
        };
        let (src_val, dst_val) = if reverse {
            (orig_b.clone(), orig_a.clone())
        } else {
            (orig_a.clone(), orig_b.clone())
        };

        // Option 1: Single-occurrence replacement at `pos.path`.
        if let Ok(single_body) = abstract_at_path(lhs, &pos.path, 0, 0, sem.steps()) {
            if let Ok(cand_rhs) = inst(&single_body, &dst_val, sem.steps()) {
                let matched = if allow_def_eq {
                    def_eq_ground(sem, ctx, &cand_rhs, rhs).map_err(undecided)?
                } else {
                    *cand_rhs == **rhs
                };
                if matched {
                    push_unique_candidate(
                        &mut cands,
                        RawCandidate {
                            proof_args: proof_args.clone(),
                            carrier_ty: carrier_ty.clone(),
                            orig_a: orig_a.clone(),
                            orig_b: orig_b.clone(),
                            src_val: src_val.clone(),
                            dst_val: dst_val.clone(),
                            pred_body: single_body,
                            occurrence_count: 1,
                        },
                    );
                }
            }
        }

        // Option 2: Simultaneous replacement of all identical occurrences of `src_val`.
        if let Ok((all_body, count)) = abstract_all_occurrences(lhs, &pos.sub_outer, 0, 0, sem.steps()) {
            if count >= 2 {
                if let Ok(cand_rhs) = inst(&all_body, &dst_val, sem.steps()) {
                    let matched = if allow_def_eq {
                        def_eq_ground(sem, ctx, &cand_rhs, rhs).map_err(undecided)?
                    } else {
                        *cand_rhs == **rhs
                    };
                    if matched {
                        push_unique_candidate(
                            &mut cands,
                            RawCandidate {
                                proof_args,
                                carrier_ty,
                                orig_a,
                                orig_b,
                                src_val,
                                dst_val,
                                pred_body: all_body,
                                occurrence_count: count,
                            },
                        );
                    }
                }
            }
        }
    }

    // Also try dst-guided check only if `src_pat` has no match directly against
    // `lhs` syntax: if `src_pat` matches `lhs` after `unify_tm` at root, wait —
    // `pos.path.is_empty()` is always first in `positions`, so root match with
    // full `unify_tm` (including transparent unfolding of `src_pat` / `lhs`) is
    // already covered! Notice we must ALSO verify `dst_pat` could unify if `src`
    // had left an unsolved meta that `dst` uniquely determines!
    if cands.is_empty() && !opened.arg_metas.is_empty() {
        let mut mctx = opened.mctx.clone();
        let l_res = if allow_def_eq {
            mctx.unify_tm(sem, ctx, src_pat, &UTm::from_tm(lhs))
        } else {
            mctx.unify_tm_strict(sem, ctx, src_pat, &UTm::from_tm(lhs))
        };
        let r_res = if allow_def_eq {
            mctx.unify_tm(sem, ctx, dst_pat, &UTm::from_tm(rhs))
        } else {
            mctx.unify_tm_strict(sem, ctx, dst_pat, &UTm::from_tm(rhs))
        };
        if fits(l_res).map_err(undecided)? && fits(r_res).map_err(undecided)? {
            if let (Ok(proof_args), Ok(carrier_ty), Ok(orig_a), Ok(orig_b)) = (
                opened
                    .arg_metas
                    .iter()
                    .map(|m| mctx.zonk_tm_at(m, ctx_len))
                    .collect::<Result<Vec<_>, _>>(),
                mctx.zonk_tm_at(&opened.carrier_ty, ctx_len),
                mctx.zonk_tm_at(&opened.orig_a, ctx_len),
                mctx.zonk_tm_at(&opened.orig_b, ctx_len),
            ) {
                let (src_val, dst_val) = if reverse {
                    (orig_b.clone(), orig_a.clone())
                } else {
                    (orig_a.clone(), orig_b.clone())
                };
                push_unique_candidate(
                    &mut cands,
                    RawCandidate {
                        proof_args,
                        carrier_ty,
                        orig_a,
                        orig_b,
                        src_val,
                        dst_val,
                        pred_body: mk(Tm::Var(0)),
                        occurrence_count: 1,
                    },
                );
            }
        }
    }

    // A step above that failed for want of budget may have hidden a second solution.
    if sem.exhausted() {
        return Err(RewriteError::rewrite(STEPS_SPENT));
    }
    Ok(cands)
}

/// A search that a limit cut short has not shown that there is one solution, or none.
fn undecided(e: UnifyError) -> RewriteError {
    RewriteError::rewrite(e.msg)
}

pub(super) fn finalize_rewrite(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    eq_proof_tm: &T,
    u_level: Level,
    lhs: &T,
    cand: RawCandidate,
    reverse: bool,
    unfolded: bool,
) -> Result<RewriteSolution, RewriteError> {
    #[cfg(not(test))]
    let _ = unfolded;
    let raw_h = apps(eq_proof_tm.clone(), &cand.proof_args);
    let oriented_h = if reverse {
        apps(
            mk(Tm::Const(comb.eq_symm, vec![u_level.clone()].into())),
            &[cand.carrier_ty.clone(), cand.orig_a, cand.orig_b, raw_h],
        )
    } else {
        raw_h
    };
    let context_pred = eta_contract_pred(&cand.carrier_ty, &cand.pred_body, sem.steps());

    let proof_tm = if is_identity_body(&cand.pred_body) {
        oriented_h
    } else {
        let mut cx = ctx.to_vec();
        let rhs_ty = sem
            .infer(&mut cx, lhs, 0)
            .map_err(|e| RewriteError::rewrite(format!("failed to infer target type for 同映: {e}")))?;
        let v_level = sem
            .sort_of(&mut cx, &rhs_ty)
            .map_err(|e| RewriteError::rewrite(format!("failed to infer target sort for 同映: {e}")))?;
        apps(
            mk(Tm::Const(comb.eq_cong, vec![u_level.clone(), v_level].into())),
            &[
                cand.carrier_ty.clone(),
                rhs_ty,
                context_pred.clone(),
                cand.src_val.clone(),
                cand.dst_val.clone(),
                oriented_h,
            ],
        )
    };

    Ok(RewriteSolution {
        proof_tm,
        #[cfg(test)]
        proof_args: cand.proof_args,
        #[cfg(test)]
        used_sym: reverse,
        #[cfg(test)]
        unfolded,
        #[cfg(test)]
        occurrence_count: cand.occurrence_count,
    })
}

// ---------------------------------------------------------------------------
// Public crate entry points
// ---------------------------------------------------------------------------

/// Plan a strict + fluent single-step equational rewrite `lhs = rhs` using
/// `eq_proof_tm : ∀ x..., (@ 同 u) A a b`.
///
/// - **Step A**: strict syntactic single-step matching (direct + simultaneous
///   occurrences).
/// - **Step B**: bounded transparent (`Shown` only) unfolding waves exposing
///   the single rewrite redex.
/// - **Rule A1**: rejects 2+ distinct solutions with `E-GEN-REWRITE-AMBIGUOUS`.
/// - **No 2-step jumps**: `C[a] ≡ lhs` and `C[b] ≡ rhs` must hold for one step.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_rewrite(
    sem: &mut Sem,
    ctx: &[Entry],
    eq_gref: GRef,
    lhs: &T,
    rhs: &T,
    eq_proof_tm: &T,
    reverse: bool,
    eq_combinators: EqCombinators,
) -> Result<RewriteSolution, RewriteError> {
    let opened = open_eq_lemma(sem, ctx, eq_gref, eq_proof_tm)?;

    // Step A: strict direct match (no unfolding of lhs/rhs).
    let strict_cands = find_rewrite_candidates(sem, ctx, &opened, lhs, rhs, reverse, false)?;
    if strict_cands.len() == 1 {
        let cand = strict_cands.into_iter().next().unwrap();
        return finalize_rewrite(
            sem,
            ctx,
            eq_combinators,
            eq_proof_tm,
            opened.u_level,
            lhs,
            cand,
            reverse,
            false,
        );
    }
    if strict_cands.len() > 1 {
        return Err(format_ambiguous("rewrite", &strict_cands, reverse));
    }

    // Step B: fluent transparent unfolding (`Shown` definitions only, bounded waves).
    // Wave 0 tries `allow_def_eq = true` immediately so a lemma whose own LHS/RHS
    // contains a transparent `Shown` definition (e.g. `∀ x, (g ∘ f) x = g x`) matches
    // even when `lhs` and `rhs` themselves have no further redexes to unfold.
    let mut cur_lhs = lhs.clone();
    let mut cur_rhs = rhs.clone();
    for wave in 0..=MAX_REWRITE_UNFOLD_WAVES {
        if wave > 0 {
            let (next_l, cl) = unfold_one_wave(sem, ctx, &cur_lhs, 0)?;
            let (next_r, cr) = unfold_one_wave(sem, ctx, &cur_rhs, 0)?;
            if !cl && !cr {
                break;
            }
            cur_lhs = next_l;
            cur_rhs = next_r;
        }
        let cands =
            find_rewrite_candidates(sem, ctx, &opened, &cur_lhs, &cur_rhs, reverse, true)?;
        if cands.len() == 1 {
            let cand = cands.into_iter().next().unwrap();
            return finalize_rewrite(
                sem,
                ctx,
                eq_combinators,
                eq_proof_tm,
                opened.u_level,
                lhs,
                cand,
                reverse,
                true,
            );
        }
        if cands.len() > 1 {
            return Err(format_ambiguous("rewrite (after transparent unfold)", &cands, reverse));
        }
    }

    Err(RewriteError::rewrite(format!(
        "no single-step {} rewrite matched lhs against rhs (refusing multi-step jumps or guessing)",
        if reverse { "reverse (逆换)" } else { "forward (换)" }
    )))
}

fn apply_utm_ctx(ctx_u: &UTm, arg: &UTm) -> Result<UTm, RewriteError> {
    match ctx_u {
        UTm::Lam(_, b) => b.inst(arg).map_err(|e| RewriteError::rewrite(e.msg)),
        _ => Ok(UTm::app(ctx_u.clone(), arg.clone())),
    }
}

fn beta_apply_tm_ctx(sem: &mut Sem, ctx_fn: &T, arg: &T) -> Result<T, RewriteError> {
    match &**ctx_fn {
        Tm::Lam(_, b) => inst(b, arg, sem.steps()).map_err(RewriteError::rewrite),
        _ => Ok(mk(Tm::App(ctx_fn.clone(), arg.clone()))),
    }
}

/// Extract a concrete (meta-free) carrier type hint from an equality lemma
/// `∀ ..., (@ 同 u) A a b`, if `A` does not depend on any leading `∀` binder.
pub(crate) fn eq_carrier_hint(sem: &mut Sem, ctx: &[Entry], eq_gref: GRef, eq_proof_tm: &T) -> Option<T> {
    let opened = open_eq_lemma(sem, ctx, eq_gref, eq_proof_tm).ok()?;
    opened.mctx.zonk_tm_at(&opened.carrier_ty, ctx.len()).ok()
}

/// Plan a contextual single-step equational rewrite `lhs = rhs` using an explicit
/// non-dependent context function `ctx_fn : A → B` (`由 换 eq 于 ctx` / `由 逆换 eq 于 ctx`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_contextual_rewrite(
    sem: &mut Sem,
    ctx: &[Entry],
    eq_gref: GRef,
    lhs: &T,
    rhs: &T,
    eq_proof_tm: &T,
    ctx_fn: &T,
    reverse: bool,
    comb: EqCombinators,
) -> Result<RewriteSolution, RewriteError> {
    let mut opened = open_eq_lemma(sem, ctx, eq_gref, eq_proof_tm)?;
    let mut cx = ctx.to_vec();
    let fn_ty = sem
        .infer(&mut cx, ctx_fn, 0)
        .map_err(|e| RewriteError::eq_type(format!("上下文函数类型推断失败: {e}")))?;
    let fn_w = sem
        .whnf(ctx, &fn_ty)
        .map_err(|e| RewriteError::eq_type(format!("上下文函数类型归约失败: {e}")))?;
    let Tm::Pi(dom_tm, cod_tm) = &*fn_w else {
        return Err(RewriteError::eq_type("「由 换 … 于 <ctx>」期望非依赖函数 `A → B`"));
    };
    let Some(cod_outer) = unshift_if_independent(cod_tm, 1, 0, 0, sem.steps())
        .map_err(RewriteError::eq_type)?
    else {
        return Err(RewriteError::eq_type(
            "「由 换 … 于 <ctx>」仅适用于非依赖函数 `A → B`；依赖谓词请改用「换 … 于 P 得 pf」",
        ));
    };

    let dom_u = UTm::from_tm_paid(dom_tm, sem.steps()).map_err(undecided)?;
    opened
        .mctx
        .unify_tm(sem, ctx, &dom_u, &opened.carrier_ty)
        .map_err(|e| RewriteError::eq_type(format!("上下文函数定义域与等式载体类型不匹配: {}", e.msg)))?;

    let (src_pat, dst_pat) = if reverse {
        (opened.orig_b.clone(), opened.orig_a.clone())
    } else {
        (opened.orig_a.clone(), opened.orig_b.clone())
    };
    let ctx_u = UTm::from_tm_paid(ctx_fn, sem.steps()).map_err(undecided)?;
    let lhs_u = UTm::from_tm_paid(lhs, sem.steps()).map_err(undecided)?;
    let rhs_u = UTm::from_tm_paid(rhs, sem.steps()).map_err(undecided)?;

    let ctx_src = apply_utm_ctx(&ctx_u, &src_pat)?;
    opened
        .mctx
        .unify_tm(sem, ctx, &ctx_src, &lhs_u)
        .map_err(|e| RewriteError::rewrite(format!("显式上下文 `ctx(src)` 与左式不等: {}", e.msg)))?;

    let ctx_dst = apply_utm_ctx(&ctx_u, &dst_pat)?;
    opened
        .mctx
        .unify_tm(sem, ctx, &ctx_dst, &rhs_u)
        .map_err(|e| RewriteError::rewrite(format!("显式上下文 `ctx(dst)` 与右式不等: {}", e.msg)))?;

    let ctx_len = ctx.len();
    let proof_args = opened
        .arg_metas
        .iter()
        .map(|m| opened.mctx.zonk_tm_at(m, ctx_len))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| {
            RewriteError::new(
                "E-GEN-UNSOLVED-META",
                format!("规则 A1 拒收：等式引理的前置量词参数未能由上下文唯一确定（{}）", e.msg),
            )
        })?;
    let carrier_ty = opened
        .mctx
        .zonk_tm_at(&opened.carrier_ty, ctx_len)
        .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
    let orig_a = opened
        .mctx
        .zonk_tm_at(&opened.orig_a, ctx_len)
        .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
    let orig_b = opened
        .mctx
        .zonk_tm_at(&opened.orig_b, ctx_len)
        .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;

    if sem.exhausted() {
        return Err(RewriteError::rewrite(STEPS_SPENT));
    }

    let (src_val, dst_val) = if reverse {
        (orig_b.clone(), orig_a.clone())
    } else {
        (orig_a.clone(), orig_b.clone())
    };
    let raw_h = apps(eq_proof_tm.clone(), &proof_args);
    let oriented_h = if reverse {
        apps(
            mk(Tm::Const(comb.eq_symm, vec![opened.u_level.clone()].into())),
            &[carrier_ty.clone(), orig_a, orig_b, raw_h],
        )
    } else {
        raw_h
    };
    let proof_tm = if matches!(&**ctx_fn, Tm::Lam(_, b) if is_identity_body(b)) {
        oriented_h
    } else {
        let v_level = sem
            .sort_of(&mut cx, &cod_outer)
            .map_err(|e| RewriteError::rewrite(format!("无法推断上下文返回类型宇宙阶: {e}")))?;
        apps(
            mk(Tm::Const(comb.eq_cong, vec![opened.u_level.clone(), v_level].into())),
            &[carrier_ty, cod_outer, ctx_fn.clone(), src_val, dst_val, oriented_h],
        )
    };

    Ok(RewriteSolution {
        proof_tm,
        #[cfg(test)]
        proof_args,
        #[cfg(test)]
        used_sym: reverse,
        #[cfg(test)]
        unfolded: false,
        #[cfg(test)]
        occurrence_count: 1,
    })
}

/// Plan a contextual predicate transport (`换 eq 于 pred 得 pf` / `逆换 eq 于 pred 得 pf`)
/// using an explicit predicate `pred : A → Prop` via `(@ 同延 u)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_contextual_transport(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    expected: &T,
    body_pf: &T,
    eq_proof_tm: &T,
    pred_fn: &T,
    reverse: bool,
) -> Result<RewriteSolution, RewriteError> {
    let body_ty = sem
        .infer(&mut ctx.to_vec(), body_pf, 0)
        .map_err(|e| RewriteError::rewrite(format!("failed to infer body proof type: {e}")))?;
    plan_contextual_transport_with_ty(
        sem,
        ctx,
        comb,
        expected,
        body_pf,
        &body_ty,
        eq_proof_tm,
        pred_fn,
        reverse,
    )
}

#[allow(clippy::too_many_arguments)]
fn plan_contextual_transport_with_ty(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    expected: &T,
    body_pf: &T,
    body_ty: &T,
    eq_proof_tm: &T,
    pred_fn: &T,
    reverse: bool,
) -> Result<RewriteSolution, RewriteError> {
    let mut opened = open_eq_lemma(sem, ctx, comb.eq, eq_proof_tm)?;
    let mut cx = ctx.to_vec();
    let fn_ty = sem
        .infer(&mut cx, pred_fn, 0)
        .map_err(|e| RewriteError::eq_type(format!("谓词类型推断失败: {e}")))?;
    let fn_w = sem
        .whnf(ctx, &fn_ty)
        .map_err(|e| RewriteError::eq_type(format!("谓词类型归约失败: {e}")))?;
    let Tm::Pi(dom_tm, cod_tm) = &*fn_w else {
        return Err(RewriteError::eq_type("「换 … 于 P 得 …」期望谓词 `P : A → 理境`"));
    };
    let mut inner_ctx = ctx.to_vec();
    inner_ctx.push(Entry { ty: dom_tm.clone(), val: None });
    let cod_w = sem
        .whnf(&inner_ctx, cod_tm)
        .map_err(|e| RewriteError::eq_type(format!("谓词返回类型归约失败: {e}")))?;
    if !matches!(*cod_w, Tm::Sort(Level::Zero)) {
        return Err(RewriteError::eq_type(
            "「换 … 于 P 得 …」要求谓词 `P : A → 理境`（返回类型非理境/Prop）",
        ));
    }

    let dom_u = UTm::from_tm_paid(dom_tm, sem.steps()).map_err(undecided)?;
    opened
        .mctx
        .unify_tm(sem, ctx, &dom_u, &opened.carrier_ty)
        .map_err(|e| RewriteError::eq_type(format!("谓词定义域与等式载体类型不匹配: {}", e.msg)))?;

    let (src_pat, dst_pat) = if reverse {
        (opened.orig_b.clone(), opened.orig_a.clone())
    } else {
        (opened.orig_a.clone(), opened.orig_b.clone())
    };
    let pred_u = UTm::from_tm_paid(pred_fn, sem.steps()).map_err(undecided)?;
    let body_ty_u = UTm::from_tm_paid(body_ty, sem.steps()).map_err(undecided)?;
    let exp_u = UTm::from_tm_paid(expected, sem.steps()).map_err(undecided)?;

    let pred_src = apply_utm_ctx(&pred_u, &src_pat)?;
    opened
        .mctx
        .unify_tm(sem, ctx, &pred_src, &body_ty_u)
        .map_err(|e| RewriteError::rewrite(format!("显式谓词 `P(src)` 与证明体类型不匹配: {}", e.msg)))?;

    let pred_dst = apply_utm_ctx(&pred_u, &dst_pat)?;
    opened
        .mctx
        .unify_tm(sem, ctx, &pred_dst, &exp_u)
        .map_err(|e| RewriteError::rewrite(format!("显式谓词 `P(dst)` 与期望目标不匹配: {}", e.msg)))?;

    let ctx_len = ctx.len();
    let proof_args = opened
        .arg_metas
        .iter()
        .map(|m| opened.mctx.zonk_tm_at(m, ctx_len))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| {
            RewriteError::new(
                "E-GEN-UNSOLVED-META",
                format!("规则 A1 拒收：等式引理的前置量词参数未能由谓词唯一确定（{}）", e.msg),
            )
        })?;
    let carrier_ty = opened
        .mctx
        .zonk_tm_at(&opened.carrier_ty, ctx_len)
        .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
    let orig_a = opened
        .mctx
        .zonk_tm_at(&opened.orig_a, ctx_len)
        .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
    let orig_b = opened
        .mctx
        .zonk_tm_at(&opened.orig_b, ctx_len)
        .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;

    if sem.exhausted() {
        return Err(RewriteError::rewrite(STEPS_SPENT));
    }

    let (src_val, dst_val) = if reverse {
        (orig_b.clone(), orig_a.clone())
    } else {
        (orig_a.clone(), orig_b.clone())
    };
    let raw_h = apps(eq_proof_tm.clone(), &proof_args);
    let oriented_h = if reverse {
        apps(
            mk(Tm::Const(comb.eq_symm, vec![opened.u_level.clone()].into())),
            &[carrier_ty.clone(), orig_a, orig_b, raw_h],
        )
    } else {
        raw_h
    };
    let proof_tm = apps(
        mk(Tm::Const(comb.eq_subst, vec![opened.u_level.clone()].into())),
        &[carrier_ty, pred_fn.clone(), src_val, dst_val, oriented_h, body_pf.clone()],
    );

    Ok(RewriteSolution {
        proof_tm,
        #[cfg(test)]
        proof_args,
        #[cfg(test)]
        used_sym: reverse,
        #[cfg(test)]
        unfolded: false,
        #[cfg(test)]
        occurrence_count: 1,
    })
}

/// Candidate for an intermediate (target-unknown) step in a rewrite/transport chain.
struct IntermediateCand {
    path: Vec<NavStep>,
    proof_args: Vec<T>,
    carrier_ty: T,
    orig_a: T,
    orig_b: T,
    src_val: T,
    dst_val: T,
    pred_body: T,
    next_cur: T,
}

/// Search `cur` for single-occurrence matches of `src_pat` without knowing the next
/// target term. Every distinct position or distinct instantiation counts as a separate
/// candidate so Rule A1 rejects `>= 2` matches (never guesses which occurrence!).
fn find_intermediate_candidates(
    sem: &mut Sem,
    ctx: &[Entry],
    opened: &OpenedEq,
    cur: &T,
    reverse: bool,
    allow_def_eq: bool,
) -> Result<Vec<IntermediateCand>, RewriteError> {
    let src_pat = if reverse { &opened.orig_b } else { &opened.orig_a };
    let positions = collect_subpositions(cur, sem.steps())?;
    let mut cands: Vec<IntermediateCand> = Vec::new();
    let ctx_len = ctx.len();

    for pos in &positions {
        if cands.len() >= MAX_SOLUTIONS_COLLECTED {
            break;
        }
        let mut mctx = opened.mctx.clone();
        let sub_u = UTm::from_tm_paid(&pos.sub_outer, sem.steps()).map_err(undecided)?;
        let unify_res = if allow_def_eq {
            mctx.unify_tm(sem, ctx, src_pat, &sub_u)
        } else {
            mctx.unify_tm_strict(sem, ctx, src_pat, &sub_u)
        };
        if !fits(unify_res).map_err(undecided)? {
            continue;
        }
        let Ok(proof_args) = opened
            .arg_metas
            .iter()
            .map(|m| mctx.zonk_tm_at(m, ctx_len))
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };
        let Ok(carrier_ty) = mctx.zonk_tm_at(&opened.carrier_ty, ctx_len) else {
            continue;
        };
        let Ok(orig_a) = mctx.zonk_tm_at(&opened.orig_a, ctx_len) else {
            continue;
        };
        let Ok(orig_b) = mctx.zonk_tm_at(&opened.orig_b, ctx_len) else {
            continue;
        };
        let (src_val, dst_val) = if reverse {
            (orig_b.clone(), orig_a.clone())
        } else {
            (orig_a.clone(), orig_b.clone())
        };
        let Ok(pred_body) = abstract_at_path(cur, &pos.path, 0, 0, sem.steps()) else {
            continue;
        };
        let Ok(next_cur) = inst(&pred_body, &dst_val, sem.steps()) else {
            continue;
        };
        let dup = cands.iter().any(|c| c.path == pos.path && c.proof_args == proof_args);
        if !dup {
            cands.push(IntermediateCand {
                path: pos.path.clone(),
                proof_args,
                carrier_ty,
                orig_a,
                orig_b,
                src_val,
                dst_val,
                pred_body,
                next_cur,
            });
        }
    }

    if sem.exhausted() {
        return Err(RewriteError::rewrite(STEPS_SPENT));
    }
    Ok(cands)
}

fn find_unique_intermediate(
    sem: &mut Sem,
    ctx: &[Entry],
    opened: &OpenedEq,
    cur: &T,
    reverse: bool,
    step_idx: usize,
) -> Result<IntermediateCand, RewriteError> {
    let strict = find_intermediate_candidates(sem, ctx, opened, cur, reverse, false)?;
    if strict.len() == 1 {
        return Ok(strict.into_iter().next().unwrap());
    }
    if strict.len() > 1 {
        return Err(RewriteError::ambiguous(format!(
            "Rule A1 拒收：换写链第 {} 步存在 {} 处匹配（多处出现或多组实例化），请在该项显式写「于 (λ z => ...)」指定替换位置",
            step_idx + 1,
            strict.len()
        )));
    }

    let mut cur_unfolded = cur.clone();
    for wave in 0..=MAX_REWRITE_UNFOLD_WAVES {
        if wave > 0 {
            let (next_c, changed) = unfold_one_wave(sem, ctx, &cur_unfolded, 0)?;
            if !changed {
                break;
            }
            cur_unfolded = next_c;
        }
        let cands = find_intermediate_candidates(sem, ctx, opened, &cur_unfolded, reverse, true)?;
        if cands.len() == 1 {
            return Ok(cands.into_iter().next().unwrap());
        }
        if cands.len() > 1 {
            return Err(RewriteError::ambiguous(format!(
                "Rule A1 拒收：换写链第 {} 步经透明展开后存在 {} 处匹配，请在该项显式写「于 (λ z => ...)」指定替换位置",
                step_idx + 1,
                cands.len()
            )));
        }
    }

    Err(RewriteError::rewrite(format!(
        "换写链第 {} 步在当前项中未找到匹配（请检查方向「逆」或补充实参/「于 <ctx>」）",
        step_idx + 1
    )))
}

/// Plan a sequential equational rewrite chain `由 换 [r_0, ..., r_{k-1}]` proving `lhs = rhs`.
/// Intermediate steps `0..k-1` require a strictly unique match (or explicit `于 <ctx>`)
/// under Rule A1; the final step `k-1` proves `cur_{k-1} = rhs`. All steps chain via `(@ 同传 u)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_rewrite_chain(
    sem: &mut Sem,
    ctx: &[Entry],
    eq_gref: GRef,
    lhs: &T,
    rhs: &T,
    items: &[(T, bool, Option<T>)],
    comb: EqCombinators,
) -> Result<RewriteSolution, RewriteError> {
    if items.is_empty() {
        return Err(RewriteError::rewrite("换写链不能为空"));
    }
    let mut cx = ctx.to_vec();
    let carrier_ty_all = sem
        .infer(&mut cx, lhs, 0)
        .map_err(|e| RewriteError::rewrite(format!("无法推断步证左式类型: {e}")))?;
    let sort_lvl_all = sem
        .sort_of(&mut cx, &carrier_ty_all)
        .map_err(|e| RewriteError::rewrite(format!("无法推断步证载体宇宙阶: {e}")))?;

    let mut cur = lhs.clone();
    let mut acc_pf: Option<T> = None;
    let last_idx = items.len() - 1;

    for (idx, (eq_tm, reverse, ctx_fn)) in items.iter().enumerate() {
        let (step_pf, next_cur) = if idx == last_idx {
            let sol = match ctx_fn {
                Some(cf) => plan_contextual_rewrite(
                    sem, ctx, eq_gref, &cur, rhs, eq_tm, cf, *reverse, comb,
                )?,
                None => plan_rewrite(sem, ctx, eq_gref, &cur, rhs, eq_tm, *reverse, comb)?,
            };
            (sol.proof_tm, rhs.clone())
        } else if let Some(cf) = ctx_fn {
            let mut opened = open_eq_lemma(sem, ctx, eq_gref, eq_tm)?;
            let fn_ty = sem
                .infer(&mut cx, cf, 0)
                .map_err(|e| RewriteError::eq_type(format!("上下文函数类型推断失败: {e}")))?;
            let fn_w = sem
                .whnf(ctx, &fn_ty)
                .map_err(|e| RewriteError::eq_type(format!("上下文函数类型归约失败: {e}")))?;
            let Tm::Pi(dom_tm, cod_tm) = &*fn_w else {
                return Err(RewriteError::eq_type("「换 […]」中「于 <ctx>」期望非依赖函数 `A → B`"));
            };
            let Some(cod_outer) = unshift_if_independent(cod_tm, 1, 0, 0, sem.steps())
                .map_err(RewriteError::eq_type)?
            else {
                return Err(RewriteError::eq_type("「换 […]」中「于 <ctx>」仅适用于非依赖函数 `A → B`"));
            };
            let dom_u = UTm::from_tm_paid(dom_tm, sem.steps()).map_err(undecided)?;
            opened
                .mctx
                .unify_tm(sem, ctx, &dom_u, &opened.carrier_ty)
                .map_err(|e| RewriteError::eq_type(format!("上下文函数定义域与等式载体类型不匹配: {}", e.msg)))?;
            let src_pat = if *reverse { opened.orig_b.clone() } else { opened.orig_a.clone() };
            let ctx_u = UTm::from_tm_paid(cf, sem.steps()).map_err(undecided)?;
            let cur_u = UTm::from_tm_paid(&cur, sem.steps()).map_err(undecided)?;
            let ctx_src = apply_utm_ctx(&ctx_u, &src_pat)?;
            opened
                .mctx
                .unify_tm(sem, ctx, &ctx_src, &cur_u)
                .map_err(|e| {
                    RewriteError::rewrite(format!(
                        "换写链第 {} 步显式上下文 `ctx(src)` 与当前式不等: {}",
                        idx + 1,
                        e.msg
                    ))
                })?;
            let ctx_len = ctx.len();
            let proof_args = opened
                .arg_metas
                .iter()
                .map(|m| opened.mctx.zonk_tm_at(m, ctx_len))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| {
                    RewriteError::new(
                        "E-GEN-UNSOLVED-META",
                        format!("规则 A1 拒收：换写链第 {} 步引理参数未决（{}）", idx + 1, e.msg),
                    )
                })?;
            let carrier_ty = opened
                .mctx
                .zonk_tm_at(&opened.carrier_ty, ctx_len)
                .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
            let orig_a = opened
                .mctx
                .zonk_tm_at(&opened.orig_a, ctx_len)
                .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
            let orig_b = opened
                .mctx
                .zonk_tm_at(&opened.orig_b, ctx_len)
                .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
            let (src_val, dst_val) = if *reverse {
                (orig_b.clone(), orig_a.clone())
            } else {
                (orig_a.clone(), orig_b.clone())
            };
            let raw_h = apps(eq_tm.clone(), &proof_args);
            let oriented_h = if *reverse {
                apps(
                    mk(Tm::Const(comb.eq_symm, vec![opened.u_level.clone()].into())),
                    &[carrier_ty.clone(), orig_a, orig_b, raw_h],
                )
            } else {
                raw_h
            };
            let step_pf = if matches!(&**cf, Tm::Lam(_, b) if is_identity_body(b)) {
                oriented_h
            } else {
                let v_level = sem
                    .sort_of(&mut cx, &cod_outer)
                    .map_err(|e| RewriteError::rewrite(format!("无法推断上下文返回类型宇宙阶: {e}")))?;
                apps(
                    mk(Tm::Const(comb.eq_cong, vec![opened.u_level.clone(), v_level].into())),
                    &[carrier_ty, cod_outer, cf.clone(), src_val, dst_val.clone(), oriented_h],
                )
            };
            let next_cur = beta_apply_tm_ctx(sem, cf, &dst_val)?;
            (step_pf, next_cur)
        } else {
            let opened = open_eq_lemma(sem, ctx, eq_gref, eq_tm)?;
            let cand = find_unique_intermediate(sem, ctx, &opened, &cur, *reverse, idx)?;
            let next_cur = cand.next_cur.clone();
            let raw = RawCandidate {
                proof_args: cand.proof_args,
                carrier_ty: cand.carrier_ty,
                orig_a: cand.orig_a,
                orig_b: cand.orig_b,
                src_val: cand.src_val,
                dst_val: cand.dst_val,
                pred_body: cand.pred_body,
                occurrence_count: 1,
            };
            let sol = finalize_rewrite(
                sem,
                ctx,
                comb,
                eq_tm,
                opened.u_level,
                &cur,
                raw,
                *reverse,
                false,
            )?;
            (sol.proof_tm, next_cur)
        };

        acc_pf = Some(match acc_pf {
            None => step_pf,
            Some(prev_pf) => apps(
                mk(Tm::Const(comb.eq_trans, vec![sort_lvl_all.clone()].into())),
                &[
                    carrier_ty_all.clone(),
                    lhs.clone(),
                    cur.clone(),
                    next_cur.clone(),
                    prev_pf,
                    step_pf,
                ],
            ),
        });
        cur = next_cur;
    }

    Ok(RewriteSolution {
        proof_tm: acc_pf.unwrap(),
        #[cfg(test)]
        proof_args: Vec::new(),
        #[cfg(test)]
        used_sym: false,
        #[cfg(test)]
        unfolded: false,
        #[cfg(test)]
        occurrence_count: items.len(),
    })
}

/// Plan a sequential predicate transport chain `换 [r_0, ..., r_{k-1}] 得 pf`,
/// transforming `pf` forward step-by-step via nested `(@ 同延 u)` to match `expected`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_transport_chain(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    expected: &T,
    body_pf: &T,
    items: &[(T, bool, Option<T>)],
) -> Result<RewriteSolution, RewriteError> {
    if items.is_empty() {
        return Err(RewriteError::rewrite("换写链不能为空"));
    }
    let mut cur_pf = body_pf.clone();
    let mut cur_ty = sem
        .infer(&mut ctx.to_vec(), body_pf, 0)
        .map_err(|e| RewriteError::rewrite(format!("failed to infer body proof type: {e}")))?;
    let last_idx = items.len() - 1;

    for (idx, (eq_tm, reverse, ctx_fn)) in items.iter().enumerate() {
        if idx == last_idx {
            let sol = match ctx_fn {
                Some(pred) => plan_contextual_transport_with_ty(
                    sem, ctx, comb, expected, &cur_pf, &cur_ty, eq_tm, pred, *reverse,
                )?,
                None => plan_transport_with_ty(
                    sem, ctx, comb, expected, &cur_pf, &cur_ty, eq_tm, *reverse,
                )?,
            };
            return Ok(sol);
        }

        if let Some(pred) = ctx_fn {
            let mut opened = open_eq_lemma(sem, ctx, comb.eq, eq_tm)?;
            let mut cx = ctx.to_vec();
            let fn_ty = sem
                .infer(&mut cx, pred, 0)
                .map_err(|e| RewriteError::eq_type(format!("谓词类型推断失败: {e}")))?;
            let fn_w = sem
                .whnf(ctx, &fn_ty)
                .map_err(|e| RewriteError::eq_type(format!("谓词类型归约失败: {e}")))?;
            let Tm::Pi(dom_tm, cod_tm) = &*fn_w else {
                return Err(RewriteError::eq_type("「换 […] 得 …」中「于 P」期望谓词 `P : A → 理境`"));
            };
            let mut inner_ctx = ctx.to_vec();
            inner_ctx.push(Entry { ty: dom_tm.clone(), val: None });
            let cod_w = sem
                .whnf(&inner_ctx, cod_tm)
                .map_err(|e| RewriteError::eq_type(format!("谓词返回类型归约失败: {e}")))?;
            if !matches!(*cod_w, Tm::Sort(Level::Zero)) {
                return Err(RewriteError::eq_type(
                    "「换 […] 得 …」中「于 P」要求谓词 `P : A → 理境`（返回类型非理境/Prop）",
                ));
            }
            let dom_u = UTm::from_tm_paid(dom_tm, sem.steps()).map_err(undecided)?;
            opened
                .mctx
                .unify_tm(sem, ctx, &dom_u, &opened.carrier_ty)
                .map_err(|e| RewriteError::eq_type(format!("谓词定义域与等式载体类型不匹配: {}", e.msg)))?;
            let src_pat = if *reverse { opened.orig_b.clone() } else { opened.orig_a.clone() };
            let pred_u = UTm::from_tm_paid(pred, sem.steps()).map_err(undecided)?;
            let cur_ty_u = UTm::from_tm_paid(&cur_ty, sem.steps()).map_err(undecided)?;
            let pred_src = apply_utm_ctx(&pred_u, &src_pat)?;
            opened
                .mctx
                .unify_tm(sem, ctx, &pred_src, &cur_ty_u)
                .map_err(|e| {
                    RewriteError::rewrite(format!(
                        "换写链第 {} 步显式谓词 `P(src)` 与当前证明类型不匹配: {}",
                        idx + 1,
                        e.msg
                    ))
                })?;
            let ctx_len = ctx.len();
            let proof_args = opened
                .arg_metas
                .iter()
                .map(|m| opened.mctx.zonk_tm_at(m, ctx_len))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| {
                    RewriteError::new(
                        "E-GEN-UNSOLVED-META",
                        format!("规则 A1 拒收：换写链第 {} 步引理参数未决（{}）", idx + 1, e.msg),
                    )
                })?;
            let carrier_ty = opened
                .mctx
                .zonk_tm_at(&opened.carrier_ty, ctx_len)
                .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
            let orig_a = opened
                .mctx
                .zonk_tm_at(&opened.orig_a, ctx_len)
                .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
            let orig_b = opened
                .mctx
                .zonk_tm_at(&opened.orig_b, ctx_len)
                .map_err(|e| RewriteError::new("E-GEN-UNSOLVED-META", e.msg))?;
            let (src_val, dst_val) = if *reverse {
                (orig_b.clone(), orig_a.clone())
            } else {
                (orig_a.clone(), orig_b.clone())
            };
            let raw_h = apps(eq_tm.clone(), &proof_args);
            let oriented_h = if *reverse {
                apps(
                    mk(Tm::Const(comb.eq_symm, vec![opened.u_level.clone()].into())),
                    &[carrier_ty.clone(), orig_a, orig_b, raw_h],
                )
            } else {
                raw_h
            };
            cur_pf = apps(
                mk(Tm::Const(comb.eq_subst, vec![opened.u_level.clone()].into())),
                &[carrier_ty, pred.clone(), src_val, dst_val.clone(), oriented_h, cur_pf],
            );
            cur_ty = beta_apply_tm_ctx(sem, pred, &dst_val)?;
        } else {
            let opened = open_eq_lemma(sem, ctx, comb.eq, eq_tm)?;
            let cand = find_unique_intermediate(sem, ctx, &opened, &cur_ty, *reverse, idx)?;
            let raw_h = apps(eq_tm.clone(), &cand.proof_args);
            let oriented_h = if *reverse {
                apps(
                    mk(Tm::Const(comb.eq_symm, vec![opened.u_level.clone()].into())),
                    &[cand.carrier_ty.clone(), cand.orig_a, cand.orig_b, raw_h],
                )
            } else {
                raw_h
            };
            let pred = eta_contract_pred(&cand.carrier_ty, &cand.pred_body, sem.steps());
            cur_pf = apps(
                mk(Tm::Const(comb.eq_subst, vec![opened.u_level.clone()].into())),
                &[cand.carrier_ty, pred, cand.src_val, cand.dst_val, oriented_h, cur_pf],
            );
            cur_ty = cand.next_cur;
        }
    }

    unreachable!("items is non-empty and last_idx always returns")
}

/// Plan a predicate transport (`换 h 得 pf` / `逆换 h 得 pf`) via `同延`:
/// abstracts `b` (or `a` when `reverse == true`) out of `expected` into
/// `P : A → Prop` such that `P[src] ≡ typeof(body_pf)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn plan_transport(
    sem: &mut Sem,
    ctx: &[Entry],
    eq_combinators: EqCombinators,
    expected: &T,
    body_pf: &T,
    eq_proof_tm: &T,
    reverse: bool,
) -> Result<RewriteSolution, RewriteError> {
    let body_ty = sem
        .infer(&mut ctx.to_vec(), body_pf, 0)
        .map_err(|e| RewriteError::rewrite(format!("failed to infer body proof type: {e}")))?;
    plan_transport_with_ty(
        sem,
        ctx,
        eq_combinators,
        expected,
        body_pf,
        &body_ty,
        eq_proof_tm,
        reverse,
    )
}

#[allow(clippy::too_many_arguments)]
fn plan_transport_with_ty(
    sem: &mut Sem,
    ctx: &[Entry],
    eq_combinators: EqCombinators,
    expected: &T,
    body_pf: &T,
    body_ty: &T,
    eq_proof_tm: &T,
    reverse: bool,
) -> Result<RewriteSolution, RewriteError> {
    let opened = open_eq_lemma(sem, ctx, eq_combinators.eq, eq_proof_tm)?;

    // Try Step A (strict goal) first, then Step B (bounded transparent unfold).
    let mut cur_expected = expected.clone();
    let mut cur_body_ty = body_ty.clone();

    for wave in 0..=MAX_REWRITE_UNFOLD_WAVES {
        if wave > 0 {
            let (ne, ce) = unfold_one_wave(sem, ctx, &cur_expected, 0)?;
            let (nb, cb) = unfold_one_wave(sem, ctx, &cur_body_ty, 0)?;
            if !ce && !cb {
                break;
            }
            cur_expected = ne;
            cur_body_ty = nb;
        }

        // For forward `换 h 得 pf` (`h : a = b`, `pf : P a`, goal `P b`),
        // abstract `b` out of `expected` and verify `P a ≡ body_ty`.
        // For reverse `逆换 h 得 pf` (`sym h : b = a`, `pf : P b`, goal `P a`),
        // abstract `a` out of `expected` and verify `P b ≡ body_ty`.
        let cands = find_rewrite_candidates(
            sem,
            ctx,
            &opened,
            &cur_expected,
            &cur_body_ty,
            !reverse,
            wave > 0,
        )?;
        if cands.len() == 1 {
            let cand = cands.into_iter().next().unwrap();
            let raw_h = apps(eq_proof_tm.clone(), &cand.proof_args);
            let oriented_h = if reverse {
                apps(
                    mk(Tm::Const(eq_combinators.eq_symm, vec![opened.u_level.clone()].into())),
                    &[cand.carrier_ty.clone(), cand.orig_a.clone(), cand.orig_b.clone(), raw_h],
                )
            } else {
                raw_h
            };
            // `cand` was searched with `!reverse`, so `cand.src_val` is the term
            // abstracted from `expected` (`b` for forward, `a` for reverse), and
            // `cand.dst_val` is the term matching `body_ty` (`a` for forward, `b` for reverse).
            let (h_lhs, h_rhs) = (cand.dst_val.clone(), cand.src_val.clone());
            let pred = eta_contract_pred(&cand.carrier_ty, &cand.pred_body, sem.steps());
            let proof_tm = apps(
                mk(Tm::Const(eq_combinators.eq_subst, vec![opened.u_level.clone()].into())),
                &[
                    cand.carrier_ty.clone(),
                    pred.clone(),
                    h_lhs.clone(),
                    h_rhs.clone(),
                    oriented_h,
                    body_pf.clone(),
                ],
            );
            return Ok(RewriteSolution {
                proof_tm,
                #[cfg(test)]
                proof_args: cand.proof_args,
                #[cfg(test)]
                used_sym: reverse,
                #[cfg(test)]
                unfolded: wave > 0,
                #[cfg(test)]
                occurrence_count: cand.occurrence_count,
            });
        }
        if cands.len() > 1 {
            return Err(format_ambiguous("transport", &cands, reverse));
        }
    }

    Err(RewriteError::rewrite(format!(
        "cannot abstract {} from expected goal to transport proof term",
        if reverse { "lhs (逆换)" } else { "rhs (换)" }
    )))
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use daoli_wen_skin::elab::admit_source;
    use daoli_wen_skin::keywords::Skin;
    use daoli_wen_skin::table::SkinSideTable;
    use daoli_wen_skin::tm::{app, mk};
    use daoli_wen_skin::STEP_BUDGET;
    use daoli_wen_li::WenLiLaw;
    use daoli_wen_ti::{Fuel, Store};

    const BOOTSTRAP: &str = include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");

    fn load_bootstrap() -> (Store<daoli_wen_li::Xing, WenLiLaw>, SkinSideTable) {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        admit_source(&mut store, &mut table, BOOTSTRAP, Skin::Zh, &mut fuel)
            .expect("bootstrap should admit");
        (store, table)
    }

    fn item_gref(table: &SkinSideTable, name: &str) -> GRef {
        let (face, item) = table.item_by_name(name).expect("item should exist");
        GRef::Ext(face, item.0)
    }

    fn eq_combs(table: &SkinSideTable) -> EqCombinators {
        let eq = item_gref(table, "同");
        EqCombinators {
            eq,
            eq_symm: item_gref(table, "同对"),
            eq_trans: item_gref(table, "同传"),
            eq_cong: item_gref(table, "同映"),
            eq_subst: item_gref(table, "同延"),
        }
    }

    fn mk_eq_ty(eq: GRef, u: Level, carrier: T, a: T, b: T) -> T {
        apps(mk(Tm::Const(eq, vec![u].into())), &[carrier, a, b])
    }

    fn check_proof_type(
        sem: &mut Sem,
        ctx: &[Entry],
        proof: &T,
        expected: &T,
    ) {
        let actual = sem.infer(&mut ctx.to_vec(), proof, 0).expect("proof should infer a type");
        assert!(
            def_eq_ground(sem, ctx, &actual, expected).unwrap(),
            "proof type mismatch:\n  actual:   {:?}\n  expected: {:?}",
            actual,
            expected
        );
    }

    #[test]
    fn a_spent_budget_is_not_an_answer() {
        let (store, table) = load_bootstrap();
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let prop = mk(Tm::Sort(Level::Zero));
        let mut sem = Sem::new(store.view());
        assert_eq!(def_eq_ground(&mut sem, &[], &nat, &prop), Ok(false));
        *sem.steps() = STEP_BUDGET;
        assert!(def_eq_ground(&mut sem, &[], &nat, &prop).unwrap_err().undecided());

        // x y : 数, h : x = y ⊢ x = y, found at the root without another step.
        let comb = eq_combs(&table);
        let one = Level::succ(Level::Zero);
        let var = |i| mk(Tm::Var(i));
        let ctx = vec![
            Entry { ty: nat.clone(), val: None },
            Entry { ty: nat.clone(), val: None },
            Entry { ty: mk_eq_ty(comb.eq, one, nat, var(1), var(0)), val: None },
        ];
        let search = |spent: u64| {
            let mut sem = Sem::new(store.view());
            let opened = open_eq_lemma(&mut sem, &ctx, comb.eq, &var(0)).unwrap();
            *sem.steps() += spent;
            find_rewrite_candidates(&mut sem, &ctx, &opened, &var(2), &var(1), false, false).map(|c| c.len())
        };
        assert_eq!(search(0), Ok(1));
        // Wherever the budget runs out, the search either finished or says that it did not.
        for left in 0..40 {
            match search(STEP_BUDGET - 200 + left * 5) {
                Ok(n) => assert_eq!(n, 1),
                Err(e) => assert_eq!(e.msg, STEPS_SPENT),
            }
        }
        assert!(search(STEP_BUDGET).is_err());
    }

    #[test]
    fn rewrite_direct_and_reversed() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let comb = eq_combs(&table);
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let succ = mk(Tm::Ctor(item_gref(&table, "数"), 1, vec![].into()));

        // Context: [a : 数, b : 数, h : a = b]
        // Indices: h=Var(0), b=Var(1), a=Var(2)
        let ctx = vec![
            Entry { ty: nat.clone(), val: None },
            Entry { ty: nat.clone(), val: None },
            Entry {
                ty: mk_eq_ty(comb.eq, Level::one(), nat.clone(), mk(Tm::Var(1)), mk(Tm::Var(0))),
                val: None,
            },
        ];
        let a = mk(Tm::Var(2));
        let b = mk(Tm::Var(1));
        let h = mk(Tm::Var(0));

        // Direct forward: succ a -> succ b
        let lhs = app(succ.clone(), a.clone());
        let rhs = app(succ.clone(), b.clone());
        let sol = plan_rewrite(&mut sem, &ctx, comb.eq, &lhs, &rhs, &h, false, comb)
            .expect("forward rewrite should succeed");
        assert!(!sol.used_sym);
        assert!(!sol.unfolded);
        assert_eq!(sol.occurrence_count, 1);
        check_proof_type(&mut sem, &ctx, &sol.proof_tm, &mk_eq_ty(comb.eq, Level::one(), nat.clone(), lhs.clone(), rhs.clone()));

        // Reversed: succ b -> succ a
        let rsol = plan_rewrite(&mut sem, &ctx, comb.eq, &rhs, &lhs, &h, true, comb)
            .expect("reverse rewrite should succeed");
        assert!(rsol.used_sym);
        assert!(!rsol.unfolded);
        check_proof_type(&mut sem, &ctx, &rsol.proof_tm, &mk_eq_ty(comb.eq, Level::one(), nat, rhs, lhs));
    }

    #[test]
    fn rewrite_simultaneous_occurrences() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let comb = eq_combs(&table);
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let add = mk(Tm::Const(item_gref(&table, "数加"), vec![].into()));

        // Context: [a : 数, b : 数, h : a = b]
        let ctx = vec![
            Entry { ty: nat.clone(), val: None },
            Entry { ty: nat.clone(), val: None },
            Entry {
                ty: mk_eq_ty(comb.eq, Level::one(), nat.clone(), mk(Tm::Var(1)), mk(Tm::Var(0))),
                val: None,
            },
        ];
        let a = mk(Tm::Var(2));
        let b = mk(Tm::Var(1));
        let h = mk(Tm::Var(0));

        // Simultaneous: add a a -> add b b in ONE step!
        let lhs = apps(add.clone(), &[a.clone(), a]);
        let rhs = apps(add, &[b.clone(), b]);
        let sol = plan_rewrite(&mut sem, &ctx, comb.eq, &lhs, &rhs, &h, false, comb)
            .expect("simultaneous rewrite should succeed");
        assert_eq!(sol.occurrence_count, 2);
        check_proof_type(&mut sem, &ctx, &sol.proof_tm, &mk_eq_ty(comb.eq, Level::one(), nat, lhs, rhs));
    }

    #[test]
    fn rewrite_fluent_unfold_and_forall_and_no_two_step_jump() {
        let (mut store, mut table) = load_bootstrap();
        let mut fuel = Fuel::new(STEP_BUDGET);
        let src = r#"
(子 RWTEST|"换算测试"|"RewriteTest"
  (出 用 透 复合|comp (理) ([A : (型 零)] [g : (箭 A A)] [f : (箭 A A)] [x : A]) : A :=
    (g (f x)))
  (出 用 透 平方|sq (理) ([A : (型 零)] [f : (箭 A A)] [x : A]) : A :=
    (f (f x)))
)
"#;
        admit_source(&mut store, &mut table, src, Skin::Zh, &mut fuel).expect("RWTEST admits");
        let mut sem = Sem::new(store.view());
        let comb = eq_combs(&table);
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let comp = mk(Tm::Const(item_gref(&table, "复合"), vec![].into()));
        let sq = mk(Tm::Const(item_gref(&table, "平方"), vec![].into()));
        let end_ty = mk(Tm::Pi(nat.clone(), nat.clone()));

        // Context: [g : 数→数, f : 数→数, x : 数, comm : ∀ y : 数, g (f y) = f (g y)]
        // Under ctx[0..3]: g=Var(2), f=Var(1), x=Var(0)
        // Inside comm's ∀ y: y=Var(0), x=Var(1), f=Var(2), g=Var(3)
        let comm_ty = mk(Tm::Pi(
            nat.clone(),
            mk_eq_ty(
                comb.eq,
                Level::one(),
                nat.clone(),
                app(mk(Tm::Var(3)), app(mk(Tm::Var(2)), mk(Tm::Var(0)))),
                app(mk(Tm::Var(2)), app(mk(Tm::Var(3)), mk(Tm::Var(0)))),
            ),
        ));
        let ctx = vec![
            Entry { ty: end_ty.clone(), val: None },
            Entry { ty: end_ty, val: None },
            Entry { ty: nat.clone(), val: None },
            Entry { ty: comm_ty, val: None },
        ];
        let g = mk(Tm::Var(3));
        let f = mk(Tm::Var(2));
        let x = mk(Tm::Var(1));
        let comm = mk(Tm::Var(0));

        // Fluent unfold: comp 数 g (sq 数 f) x  -->  f (g (f x))
        let lhs = apps(comp, &[nat.clone(), g.clone(), apps(sq, &[nat.clone(), f.clone()]), x.clone()]);
        let rhs = app(f.clone(), app(g.clone(), app(f.clone(), x.clone())));
        let sol = plan_rewrite(&mut sem, &ctx, comb.eq, &lhs, &rhs, &comm, false, comb)
            .expect("fluent rewrite with unfold + ∀ instantiation should succeed");
        assert!(sol.unfolded, "should have used Step B transparent unfold");
        assert_eq!(sol.proof_args.len(), 1);
        assert_eq!(sol.proof_args[0], app(f.clone(), x.clone()));
        check_proof_type(&mut sem, &ctx, &sol.proof_tm, &mk_eq_ty(comb.eq, Level::one(), nat.clone(), lhs, rhs));

        // Negative: 2-step jump g (f (f x)) -> f (f (g x)) MUST be rejected!
        let lhs2 = app(g.clone(), app(f.clone(), app(f.clone(), x.clone())));
        let rhs2 = app(f.clone(), app(f, app(g, x)));
        let err = plan_rewrite(&mut sem, &ctx, comb.eq, &lhs2, &rhs2, &comm, false, comb)
            .expect_err("2-step jump must be rejected in single-step rewrite");
        assert_eq!(err.code, "E-GEN-REWRITE");
    }

    #[test]
    fn rewrite_rule_a1_ambiguity_rejected() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let comb = eq_combs(&table);
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let zero = mk(Tm::Ctor(item_gref(&table, "数"), 0, vec![].into()));
        let add = mk(Tm::Const(item_gref(&table, "数加"), vec![].into()));
        let add_zero_right = mk(Tm::Const(item_gref(&table, "加零右"), vec![].into()));

        // Context: [a : 数]
        let ctx = vec![Entry { ty: nat, val: None }];
        let a = mk(Tm::Var(0));

        // `add (add a 0) 0 -> add a 0` with `加零右 : ∀ m, add m 0 = m`:
        //   Solution #1 (root): m = add a 0
        //   Solution #2 (arg0): m = a
        let lhs = apps(add.clone(), &[apps(add.clone(), &[a.clone(), zero.clone()]), zero.clone()]);
        let rhs = apps(add, &[a, zero]);
        let err = plan_rewrite(&mut sem, &ctx, comb.eq, &lhs, &rhs, &add_zero_right, false, comb)
            .expect_err("Rule A1 must reject ambiguous rewrite instantiations");
        assert_eq!(err.code, "E-GEN-REWRITE-AMBIGUOUS");
        assert!(err.msg.contains("Rule A1"));
    }

    #[test]
    fn transport_abstracts_subterm_for_eq_subst() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let comb = eq_combs(&table);
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let bool_ty = mk(Tm::Const(item_gref(&table, "然否"), vec![].into()));
        let b_false = mk(Tm::Ctor(item_gref(&table, "然否"), 1, vec![].into()));
        let prefix_ty = mk(Tm::Pi(nat.clone(), mk(Tm::Pi(nat.clone(), nat.clone()))));
        let alarm_ty = mk(Tm::Pi(nat.clone(), bool_ty.clone()));

        // Context:
        //   T        : 数           (idx 0 -> Var 5)
        //   g        : 数           (idx 1 -> Var 4)
        //   b        : 数           (idx 2 -> Var 3)
        //   prefixOf : 数 → 数 → 数 (idx 3 -> Var 2)
        //   alarm    : 数 → 然否    (idx 4 -> Var 1)
        //   h        : prefixOf T g = prefixOf T b   (idx 5 -> Var 0)
        //   pf       : alarm (prefixOf T g) = 假然   (idx 6 -> push after h)
        let mut ctx = vec![
            Entry { ty: nat.clone(), val: None },
            Entry { ty: nat.clone(), val: None },
            Entry { ty: nat.clone(), val: None },
            Entry { ty: prefix_ty, val: None },
            Entry { ty: alarm_ty, val: None },
        ];
        // At len=5: prefixOf=Var(1), b=Var(2), g=Var(3), T=Var(4)
        let h_ty = mk_eq_ty(
            comb.eq,
            Level::one(),
            nat.clone(),
            apps(mk(Tm::Var(1)), &[mk(Tm::Var(4)), mk(Tm::Var(3))]),
            apps(mk(Tm::Var(1)), &[mk(Tm::Var(4)), mk(Tm::Var(2))]),
        );
        ctx.push(Entry { ty: h_ty, val: None });
        // At len=6: h=Var(0), alarm=Var(1), prefixOf=Var(2), b=Var(3), g=Var(4), T=Var(5)
        let pf_ty = mk_eq_ty(
            comb.eq,
            Level::one(),
            bool_ty.clone(),
            app(mk(Tm::Var(1)), apps(mk(Tm::Var(2)), &[mk(Tm::Var(5)), mk(Tm::Var(4))])),
            b_false.clone(),
        );
        ctx.push(Entry { ty: pf_ty, val: None });

        // At len=7: pf=Var(0), h=Var(1), alarm=Var(2), prefixOf=Var(3), b=Var(4), g=Var(5), T=Var(6)
        let pf = mk(Tm::Var(0));
        let h = mk(Tm::Var(1));
        let expected = mk_eq_ty(
            comb.eq,
            Level::one(),
            bool_ty,
            app(mk(Tm::Var(2)), apps(mk(Tm::Var(3)), &[mk(Tm::Var(6)), mk(Tm::Var(4))])),
            b_false,
        );

        let sol = plan_transport(&mut sem, &ctx, comb, &expected, &pf, &h, false)
            .expect("transport should abstract `prefixOf T b` out of goal");
        assert!(!sol.used_sym);
        assert_eq!(sol.occurrence_count, 1);
        check_proof_type(&mut sem, &ctx, &sol.proof_tm, &expected);
    }
}
