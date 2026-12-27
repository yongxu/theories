//! Minimal zero-TCB proof automation (Wave 1 Tier 1):
//!
//! - [`solve_rfl`] (`反` / `rfl`): goal-directed definitional reflexivity.
//! - [`solve_simp`] (`简证 [h1, 逆 h2, ...] [展]` / `simp`): explicit,
//!   user-ordered, bounded rewrite normalizer reusing [`super::rewrite`]
//!   helpers with cycle detection (`E-GEN-TACTIC-LOOP`), step cap &
//!   `sem.exhausted()` guard (`E-GEN-TACTIC-LIMIT`), and auto-close.
//! - [`solve_omega_nat`] (`算证` / `omega`): Tier-1 Peano `数` linear solver
//!   using canonical sorted additive normal forms (`加换`/`加结`/`加零右`/
//!   `加继右`), equality substitution/elimination (single-var + sub-multiset),
//!   cancellation (`加右消`/`逾右消`), and small-constant / `零不逾` closers,
//!   hard-capped at `MAX_PEANO_CAP = 64` (`E-GEN-TACTIC-LIMIT`).
//!
//! Every tactic runs strictly BEFORE `admit_unit` / `.wenz` serialization and
//! emits genuine kernel `T` (`Xing`) proof terms checked by `WenLiLaw` (zero
//! new axioms, zero `Posited` bypass, zero `WEN_SURFACE_CONV_V1` churn).
//!
//! Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats.
//! - Deterministic `BTreeMap` / `BTreeSet` everywhere.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::Level;

use crate::engine::{Entry, Sem};
use crate::tm::{apps, mk, shift, spine, GRef, Tm, T};

use super::rewrite::{
    abstract_at_path, collect_subpositions, def_eq_ground, finalize_rewrite, open_eq_lemma,
    unfold_one_wave, EqCombinators, OpenedEq, RawCandidate, RewriteError,
};
use super::unify::{MetaCtx, UTm};

/// Maximum rewrite/unfold steps allowed inside a single `简证`/`simp` call.
pub const MAX_SIMP_STEPS: usize = 64;

/// Hard cap on Peano unary constants, multipliers, and total additive term
/// count inside `算证`/`omega` Tier 1 (mirrors `MAX_PARSE_DEPTH = 64`).
pub const MAX_PEANO_CAP: usize = 64;

/// Maximum saturation rounds for `算证`/`omega` Tier-1 equality/order closure.
const MAX_OMEGA_ROUNDS: usize = 24;

/// Maximum derived facts stored by `算证`/`omega` Tier 1.
const MAX_OMEGA_FACTS: usize = 48;

/// Diagnostic error from tactic elaboration / proof synthesis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TacticError {
    pub code: &'static str,
    pub msg: String,
}

impl TacticError {
    pub fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self { code, msg: msg.into() }
    }

    pub fn goal(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-TACTIC-GOAL", msg)
    }

    pub fn unsolved(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-TACTIC-UNSOLVED", msg)
    }

    pub fn loop_err(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-TACTIC-LOOP", msg)
    }

    pub fn limit(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-TACTIC-LIMIT", msg)
    }

    pub fn unsupported(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-TACTIC-UNSUPPORTED", msg)
    }
}

impl From<RewriteError> for TacticError {
    fn from(e: RewriteError) -> Self {
        Self::new(e.code, e.msg)
    }
}

/// Global references to the bootstrap Peano `数` family living in the same unit
/// as `同` (zero domain hardcoding).
#[derive(Clone, Copy, Debug)]
pub(crate) struct NatRefs {
    pub nat: GRef,
    pub add: GRef,
    pub mul: Option<GRef>,
    pub sub: Option<GRef>,
    pub le: GRef,
    pub lt: GRef,
    pub false_elim_prop: GRef,
    pub add_zero_right: GRef,
    pub add_succ_right: GRef,
    pub add_comm: GRef,
    pub add_assoc: GRef,
    pub add_right_cancel: GRef,
    pub succ_inj: GRef,
    pub succ_ne_zero: GRef,
    pub le_refl: GRef,
    pub le_trans: GRef,
    pub add_le_add: GRef,
    pub le_zero: GRef,
    pub not_succ_le_zero: GRef,
    pub le_of_succ_le_succ: GRef,
    pub le_of_add_le_add_right: GRef,
    pub le_of_eq: GRef,
}

// ---------------------------------------------------------------------------
// Kernel term helpers
// ---------------------------------------------------------------------------

fn check_budget(sem: &Sem) -> Result<(), TacticError> {
    if sem.exhausted() {
        return Err(TacticError::limit("内核步数预算耗尽，策略未完成判定"));
    }
    Ok(())
}

fn shift1(t: &T) -> T {
    let mut dummy = 0u64;
    shift(t, 1, 0, 0, &mut dummy).expect("shift1 depth/budget")
}

/// Build `λ (x : 数) => body` where `outer` is shifted under the new binder.
fn lam_nat(nr: &NatRefs, mk_body: impl FnOnce(T) -> T) -> T {
    mk(Tm::Lam(nat_ty(nr), mk_body(mk(Tm::Var(0)))))
}

fn lvl_one() -> Level {
    Level::Succ(alloc::boxed::Box::new(Level::Zero))
}

fn nat_ty(nr: &NatRefs) -> T {
    mk(Tm::Const(nr.nat, vec![].into()))
}

fn nat_zero(nr: &NatRefs) -> T {
    mk(Tm::Ctor(nr.nat, 0, vec![].into()))
}

fn nat_succ(nr: &NatRefs, n: T) -> T {
    apps(mk(Tm::Ctor(nr.nat, 1, vec![].into())), &[n])
}

fn nat_lit(nr: &NatRefs, k: usize) -> T {
    let mut t = nat_zero(nr);
    for _ in 0..k {
        t = nat_succ(nr, t);
    }
    t
}

fn nat_add(nr: &NatRefs, a: T, b: T) -> T {
    apps(mk(Tm::Const(nr.add, vec![].into())), &[a, b])
}

fn nat_le(nr: &NatRefs, a: T, b: T) -> T {
    apps(mk(Tm::Const(nr.le, vec![].into())), &[a, b])
}

fn eq_refl_tm(comb: EqCombinators, u: Level, ty: T, a: T) -> T {
    apps(mk(Tm::Ctor(comb.eq, 0, vec![u].into())), &[ty, a])
}

fn eq_symm_tm(comb: EqCombinators, u: Level, ty: T, a: T, b: T, h: T) -> T {
    apps(mk(Tm::Const(comb.eq_symm, vec![u].into())), &[ty, a, b, h])
}

fn eq_trans_tm(comb: EqCombinators, u: Level, ty: T, a: T, b: T, c: T, h1: T, h2: T) -> T {
    apps(mk(Tm::Const(comb.eq_trans, vec![u].into())), &[ty, a, b, c, h1, h2])
}

fn eq_cong_nat(comb: EqCombinators, nr: &NatRefs, f: T, a: T, b: T, h: T) -> T {
    let u = lvl_one();
    let nt = nat_ty(nr);
    apps(
        mk(Tm::Const(comb.eq_cong, vec![u.clone(), u].into())),
        &[nt.clone(), nt, f, a, b, h],
    )
}

fn eq_subst_nat(comb: EqCombinators, nr: &NatRefs, pred: T, a: T, b: T, h: T, pa: T) -> T {
    apps(
        mk(Tm::Const(comb.eq_subst, vec![lvl_one()].into())),
        &[nat_ty(nr), pred, a, b, h, pa],
    )
}

fn add_zero_right_tm(nr: &NatRefs, a: T) -> T {
    apps(mk(Tm::Const(nr.add_zero_right, vec![].into())), &[a])
}

fn add_succ_right_tm(nr: &NatRefs, a: T, b: T) -> T {
    apps(mk(Tm::Const(nr.add_succ_right, vec![].into())), &[a, b])
}

fn add_comm_tm(nr: &NatRefs, a: T, b: T) -> T {
    apps(mk(Tm::Const(nr.add_comm, vec![].into())), &[a, b])
}

fn add_assoc_tm(nr: &NatRefs, a: T, b: T, c: T) -> T {
    apps(mk(Tm::Const(nr.add_assoc, vec![].into())), &[a, b, c])
}

fn add_right_cancel_tm(nr: &NatRefs, a: T, b: T, c: T, h: T) -> T {
    apps(mk(Tm::Const(nr.add_right_cancel, vec![].into())), &[a, b, c, h])
}

fn succ_inj_tm(nr: &NatRefs, a: T, b: T, h: T) -> T {
    apps(mk(Tm::Const(nr.succ_inj, vec![].into())), &[a, b, h])
}

fn succ_ne_zero_tm(nr: &NatRefs, a: T, h: T) -> T {
    apps(mk(Tm::Const(nr.succ_ne_zero, vec![].into())), &[a, h])
}

fn le_refl_tm(nr: &NatRefs, a: T) -> T {
    apps(mk(Tm::Const(nr.le_refl, vec![].into())), &[a])
}

fn le_trans_tm(nr: &NatRefs, a: T, b: T, c: T, h1: T, h2: T) -> T {
    apps(mk(Tm::Const(nr.le_trans, vec![].into())), &[a, b, c, h1, h2])
}

fn add_le_add_tm(nr: &NatRefs, a: T, b: T, c: T, d: T, h1: T, h2: T) -> T {
    apps(mk(Tm::Const(nr.add_le_add, vec![].into())), &[a, b, c, d, h1, h2])
}

fn le_zero_tm(nr: &NatRefs, n: T) -> T {
    apps(mk(Tm::Const(nr.le_zero, vec![].into())), &[n])
}

fn not_succ_le_zero_tm(nr: &NatRefs, n: T, h: T) -> T {
    apps(mk(Tm::Const(nr.not_succ_le_zero, vec![].into())), &[n, h])
}

fn le_of_succ_le_succ_tm(nr: &NatRefs, a: T, b: T, h: T) -> T {
    apps(mk(Tm::Const(nr.le_of_succ_le_succ, vec![].into())), &[a, b, h])
}

fn le_of_add_le_add_right_tm(nr: &NatRefs, a: T, b: T, c: T, h: T) -> T {
    apps(mk(Tm::Const(nr.le_of_add_le_add_right, vec![].into())), &[a, b, c, h])
}

fn le_of_eq_tm(nr: &NatRefs, a: T, b: T, h: T) -> T {
    apps(mk(Tm::Const(nr.le_of_eq, vec![].into())), &[a, b, h])
}

fn false_elim_prop_tm(nr: &NatRefs, goal: T, h_false: T) -> T {
    apps(mk(Tm::Const(nr.false_elim_prop, vec![].into())), &[goal, h_false])
}

fn nat_eq_refl(comb: EqCombinators, nr: &NatRefs, a: T) -> T {
    eq_refl_tm(comb, lvl_one(), nat_ty(nr), a)
}

fn nat_eq_symm(comb: EqCombinators, nr: &NatRefs, a: T, b: T, h: T) -> T {
    eq_symm_tm(comb, lvl_one(), nat_ty(nr), a, b, h)
}

fn nat_eq_trans(comb: EqCombinators, nr: &NatRefs, a: T, b: T, c: T, h1: T, h2: T) -> T {
    eq_trans_tm(comb, lvl_one(), nat_ty(nr), a, b, c, h1, h2)
}

/// Deterministic structural key for canonical ordering of terms and cycle detection.
fn tm_key(t: &T) -> String {
    let mut out = String::new();
    tm_key_rec(t, &mut out);
    out
}

fn tm_key_rec(t: &T, out: &mut String) {
    use core::fmt::Write;
    match &**t {
        Tm::Sort(l) => {
            let _ = write!(out, "S({l:?})");
        }
        Tm::Var(i) => {
            let _ = write!(out, "V{i}");
        }
        Tm::Const(g, ls) => {
            let _ = write!(out, "C({g:?},{ls:?})");
        }
        Tm::Ctor(g, c, ls) => {
            let _ = write!(out, "K({g:?},{c},{ls:?})");
        }
        Tm::Rec(g, ls) => {
            let _ = write!(out, "R({g:?},{ls:?})");
        }
        Tm::App(f, a) => {
            out.push('(');
            tm_key_rec(f, out);
            out.push(' ');
            tm_key_rec(a, out);
            out.push(')');
        }
        Tm::Lam(a, b) => {
            out.push_str("L(");
            tm_key_rec(a, out);
            out.push(',');
            tm_key_rec(b, out);
            out.push(')');
        }
        Tm::Pi(a, b) => {
            out.push_str("P(");
            tm_key_rec(a, out);
            out.push(',');
            tm_key_rec(b, out);
            out.push(')');
        }
        Tm::Let(a, v, b) => {
            out.push_str("Z(");
            tm_key_rec(a, out);
            out.push('=');
            tm_key_rec(v, out);
            out.push(';');
            tm_key_rec(b, out);
            out.push(')');
        }
        Tm::Fix(a, b) => {
            out.push_str("F(");
            tm_key_rec(a, out);
            out.push(',');
            tm_key_rec(b, out);
            out.push(')');
        }
        Tm::SelfInd => out.push_str("SI"),
    }
}

/// Deterministic FNV-1a 64-bit hash over a structural key string.
fn fnv1a64(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.as_bytes() {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Match `(@ 同 u) A lhs rhs` after WHNF.
fn as_eq(sem: &mut Sem, ctx: &[Entry], eq_g: GRef, t: &T) -> Result<Option<(Level, T, T, T)>, TacticError> {
    let w = sem.whnf(ctx, t).map_err(TacticError::unsolved)?;
    check_budget(sem)?;
    let (h, sp) = spine(&w);
    match (&*h, sp.as_slice()) {
        (Tm::Const(g, ls), [a_ty, lhs, rhs]) if *g == eq_g && ls.len() == 1 => {
            Ok(Some((ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone())))
        }
        _ => Ok(None),
    }
}

/// Match `不逾 a b` or `严小 a b` (`不逾 (数继 a) b`) after WHNF.
fn as_nat_le_or_lt(sem: &mut Sem, ctx: &[Entry], nr: &NatRefs, t: &T) -> Result<Option<(T, T)>, TacticError> {
    let (h0, sp0) = spine(t);
    match (&*h0, sp0.as_slice()) {
        (Tm::Const(g, ls), [a, b]) if *g == nr.le && ls.is_empty() => {
            return Ok(Some((a.clone(), b.clone())));
        }
        (Tm::Const(g, ls), [a, b]) if *g == nr.lt && ls.is_empty() => {
            return Ok(Some((nat_succ(nr, a.clone()), b.clone())));
        }
        _ => {}
    }
    // Single WHNF step only if wrapped in a transparent alias; do NOT unfold `不逾` to `∃ k`.
    let _ = (sem, ctx);
    Ok(None)
}

/// Check if any local variable in `ctx` has a type definitionally equal to `goal`.
fn find_local_assumption(sem: &mut Sem, ctx: &[Entry], goal: &T) -> Result<Option<T>, TacticError> {
    for i in 0..ctx.len() {
        let at = ctx.len() - 1 - i;
        let shifted = shift(&ctx[at].ty, (i + 1) as u32, 0, 0, sem.steps())
            .map_err(|e| TacticError::limit(format!("变量移位超限: {e}")))?;
        let eq = def_eq_ground(sem, ctx, &shifted, goal)
            .map_err(|e| TacticError::limit(format!("比较假设类型超限: {}", e.msg)))?;
        check_budget(sem)?;
        if eq {
            return Ok(Some(mk(Tm::Var(i as u32))));
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// 1. `反` / `rfl`
// ---------------------------------------------------------------------------

pub(crate) fn solve_rfl(
    sem: &mut Sem,
    mctx: &mut MetaCtx,
    ctx: &[Entry],
    comb: EqCombinators,
    expected: &UTm,
) -> Result<UTm, TacticError> {
    check_budget(sem)?;
    let exp_tm = mctx
        .zonk_tm_at(expected, ctx.len())
        .map_err(|e| TacticError::new(e.code, e.msg))?;
    let Some((u_lv, a_ty, lhs, rhs)) = as_eq(sem, ctx, comb.eq, &exp_tm)? else {
        return Err(TacticError::unsolved(format!(
            "「反」仅适用于等式目标 `(@ 同 u) A a b`；当前目标：{}",
            tm_key(&exp_tm)
        )));
    };
    let lhs_u = UTm::from_tm(&lhs);
    let rhs_u = UTm::from_tm(&rhs);
    let res = mctx.unify_tm(sem, ctx, &lhs_u, &rhs_u);
    check_budget(sem)?;
    if let Err(e) = res {
        return Err(TacticError::unsolved(format!(
            "「反」两边不等（{}）：左侧 {} vs 右侧 {}",
            e.msg,
            tm_key(&lhs),
            tm_key(&rhs)
        )));
    }
    Ok(UTm::apps(
        UTm::Ctor(comb.eq, 0, vec![super::unify::ULevel::from_level(&u_lv)]),
        &[UTm::from_tm(&a_ty), lhs_u],
    ))
}

// ---------------------------------------------------------------------------
// 2. `简证 [l1, 逆 l2, ...] [展]` / `simp`
// ---------------------------------------------------------------------------

struct PreparedLemma {
    proof_tm: T,
    reverse: bool,
    opened: OpenedEq,
}

struct SimpStep {
    next_tm: T,
    proof_tm: T,
}

fn try_simp_one_step(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    target: &T,
    lemmas: &[PreparedLemma],
) -> Result<Option<SimpStep>, TacticError> {
    let positions = collect_subpositions(target, sem.steps())?;
    check_budget(sem)?;

    for lem in lemmas {
        for pos in &positions {
            let mut mctx = lem.opened.mctx.clone();
            let pat = if lem.reverse { &lem.opened.orig_b } else { &lem.opened.orig_a };
            let rep = if lem.reverse { &lem.opened.orig_a } else { &lem.opened.orig_b };
            let sub_u = UTm::from_tm(&pos.sub_outer);
            if mctx.unify_tm(sem, ctx, pat, &sub_u).is_err() {
                check_budget(sem)?;
                continue;
            }
            check_budget(sem)?;

            // All leading ∀ metas must be concretely solved — never guess.
            let mut proof_args = Vec::with_capacity(lem.opened.arg_metas.len());
            let mut all_solved = true;
            for am in &lem.opened.arg_metas {
                let z = match mctx.zonk_utm_at(am, ctx.len()) {
                    Ok(z) => z,
                    Err(_) => {
                        all_solved = false;
                        break;
                    }
                };
                if z.has_any_meta() {
                    all_solved = false;
                    break;
                }
                match z.to_tm() {
                    Ok(tm) => proof_args.push(tm),
                    Err(_) => {
                        all_solved = false;
                        break;
                    }
                }
            }
            if !all_solved {
                continue;
            }

            let Ok(carrier_ty) = mctx.zonk_tm_at(&lem.opened.carrier_ty, ctx.len()) else {
                continue;
            };
            let Ok(orig_a) = mctx.zonk_tm_at(&lem.opened.orig_a, ctx.len()) else {
                continue;
            };
            let Ok(orig_b) = mctx.zonk_tm_at(&lem.opened.orig_b, ctx.len()) else {
                continue;
            };
            let Ok(src_val) = mctx.zonk_tm_at(pat, ctx.len()) else {
                continue;
            };
            let Ok(dst_val) = mctx.zonk_tm_at(rep, ctx.len()) else {
                continue;
            };
            check_budget(sem)?;

            // Skip trivial syntactic self-rewrites (e.g. `x = x`).
            if *src_val == *dst_val {
                continue;
            }

            let pred_body = abstract_at_path(target, &pos.path, 0, 0, sem.steps())?;
            let next_tm = crate::tm::inst(&pred_body, &dst_val, sem.steps())
                .map_err(|e| TacticError::limit(format!("重写代换超限: {e}")))?;

            let cand = RawCandidate {
                proof_args,
                carrier_ty: carrier_ty.clone(),
                orig_a,
                orig_b,
                src_val: src_val.clone(),
                dst_val: dst_val.clone(),
                pred_body: pred_body.clone(),
                occurrence_count: 1,
            };
            let sol = finalize_rewrite(
                sem,
                ctx,
                comb,
                &lem.proof_tm,
                lem.opened.u_level.clone(),
                target,
                cand,
                lem.reverse,
                false,
            )?;
            check_budget(sem)?;
            return Ok(Some(SimpStep {
                next_tm,
                proof_tm: sol.proof_tm,
            }));
        }
    }
    Ok(None)
}

fn check_cycle(
    visited: &mut BTreeMap<u64, Vec<String>>,
    state_key: String,
) -> Result<(), TacticError> {
    let h = fnv1a64(&state_key);
    let bucket = visited.entry(h).or_default();
    if bucket.iter().any(|k| k == &state_key) {
        return Err(TacticError::loop_err(
            "简证检测到重写循环（可能传入了对称/交换引理，如 加换）；请改用「由 换」或删去循环引理",
        ));
    }
    bucket.push(state_key);
    Ok(())
}

/// Solve `goal` by explicit user-ordered bounded rewriting (`简证`).
pub(crate) fn solve_simp(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    goal: &T,
    raw_lemmas: &[(T, bool)],
    unfold: bool,
) -> Result<T, TacticError> {
    check_budget(sem)?;
    let mut lemmas = Vec::with_capacity(raw_lemmas.len());
    for (pf, rev) in raw_lemmas {
        let opened = open_eq_lemma(sem, ctx, comb.eq, pf)?;
        check_budget(sem)?;
        lemmas.push(PreparedLemma { proof_tm: pf.clone(), reverse: *rev, opened });
    }

    let mut visited: BTreeMap<u64, Vec<String>> = BTreeMap::new();

    // Case A: Equality goal `(@ 同 u) A lhs rhs`
    if let Some((u_lv, a_ty, orig_lhs, orig_rhs)) = as_eq(sem, ctx, comb.eq, goal)? {
        let mut cur_lhs = orig_lhs.clone();
        let mut cur_rhs = orig_rhs.clone();
        let mut lhs_pf: Option<T> = None; // orig_lhs = cur_lhs
        let mut rhs_pf: Option<T> = None; // orig_rhs = cur_rhs

        let init_key = format!("EQ:{}|{}", tm_key(&cur_lhs), tm_key(&cur_rhs));
        check_cycle(&mut visited, init_key)?;

        for step_idx in 0..=MAX_SIMP_STEPS {
            // Try close immediately: definitional equality or local assumption.
            let eq = def_eq_ground(sem, ctx, &cur_lhs, &cur_rhs)
                .map_err(|e| TacticError::limit(format!("简证比较两边超限: {}", e.msg)))?;
            check_budget(sem)?;
            if eq {
                return Ok(assemble_eq_goal(comb, u_lv, a_ty, orig_lhs, cur_lhs, cur_rhs, orig_rhs, lhs_pf, rhs_pf, None));
            }
            let cur_eq_ty = apps(
                mk(Tm::Const(comb.eq, vec![u_lv.clone()].into())),
                &[a_ty.clone(), cur_lhs.clone(), cur_rhs.clone()],
            );
            if let Some(h_mid) = find_local_assumption(sem, ctx, &cur_eq_ty)? {
                return Ok(assemble_eq_goal(comb, u_lv, a_ty, orig_lhs, cur_lhs, cur_rhs, orig_rhs, lhs_pf, rhs_pf, Some(h_mid)));
            }

            if step_idx == MAX_SIMP_STEPS {
                return Err(TacticError::limit(format!(
                    "简证超出最大步数上限 {MAX_SIMP_STEPS}；剩余目标：{} = {}",
                    tm_key(&cur_lhs),
                    tm_key(&cur_rhs)
                )));
            }

            // Deterministic rewrite: LHS first, then RHS.
            if let Some(st) = try_simp_one_step(sem, ctx, comb, &cur_lhs, &lemmas)? {
                let prev = cur_lhs;
                cur_lhs = st.next_tm;
                lhs_pf = Some(match lhs_pf {
                    None => st.proof_tm,
                    Some(p) => eq_trans_tm(comb, u_lv.clone(), a_ty.clone(), orig_lhs.clone(), prev, cur_lhs.clone(), p, st.proof_tm),
                });
                check_cycle(&mut visited, format!("EQ:{}|{}", tm_key(&cur_lhs), tm_key(&cur_rhs)))?;
                continue;
            }
            if let Some(st) = try_simp_one_step(sem, ctx, comb, &cur_rhs, &lemmas)? {
                let prev = cur_rhs;
                cur_rhs = st.next_tm;
                rhs_pf = Some(match rhs_pf {
                    None => st.proof_tm,
                    Some(p) => eq_trans_tm(comb, u_lv.clone(), a_ty.clone(), orig_rhs.clone(), prev, cur_rhs.clone(), p, st.proof_tm),
                });
                check_cycle(&mut visited, format!("EQ:{}|{}", tm_key(&cur_lhs), tm_key(&cur_rhs)))?;
                continue;
            }

            // Optional transparent unfolding wave when no lemma matched.
            if unfold {
                let (nl, cl) = unfold_one_wave(sem, ctx, &cur_lhs, 0)?;
                let (nr, cr) = unfold_one_wave(sem, ctx, &cur_rhs, 0)?;
                check_budget(sem)?;
                if cl || cr {
                    cur_lhs = nl;
                    cur_rhs = nr;
                    check_cycle(&mut visited, format!("EQ:{}|{}", tm_key(&cur_lhs), tm_key(&cur_rhs)))?;
                    continue;
                }
            }

            return Err(TacticError::unsolved(format!(
                "简证未能闭合等式目标；剩余目标：{} = {}",
                tm_key(&cur_lhs),
                tm_key(&cur_rhs)
            )));
        }
    }

    // Case B: General proposition goal `P`
    let mut cur_goal = goal.clone();
    let mut transports: Vec<(Level, T, T, T, T, T)> = Vec::new();
    check_cycle(&mut visited, format!("P:{}", tm_key(&cur_goal)))?;

    for step_idx in 0..=MAX_SIMP_STEPS {
        if let Some(h) = find_local_assumption(sem, ctx, &cur_goal)? {
            return Ok(wrap_transports(comb, &transports, h));
        }
        // If `cur_goal` reduced to a reflexive equality `a = a`, close via `同反`.
        if let Some((u_lv, a_ty, l, r)) = as_eq(sem, ctx, comb.eq, &cur_goal)? {
            let eq = def_eq_ground(sem, ctx, &l, &r)
                .map_err(|e| TacticError::limit(format!("简证比较两边超限: {}", e.msg)))?;
            check_budget(sem)?;
            if eq {
                let refl = eq_refl_tm(comb, u_lv, a_ty, l);
                return Ok(wrap_transports(comb, &transports, refl));
            }
        }

        if step_idx == MAX_SIMP_STEPS {
            return Err(TacticError::limit(format!(
                "简证超出最大步数上限 {MAX_SIMP_STEPS}；剩余目标：{}",
                tm_key(&cur_goal)
            )));
        }

        if let Some(st) = try_simp_one_step(sem, ctx, comb, &cur_goal, &lemmas)? {
            // Reconstruct `h_step : src = dst` by orienting the lemma with its args directly.
            // Wait: `st.proof_tm` is `同映` on `Prop` (`cur_goal = next_tm`), so we can transport
            // directly with `eq_subst` using `symm(st.proof_tm)` at level `Prop` (sort `Type 0` = level 1)!
            let prop_ty = mk(Tm::Sort(Level::Zero));
            let id_pred = mk(Tm::Lam(prop_ty.clone(), mk(Tm::Var(0))));
            transports.push((
                lvl_one(),
                prop_ty,
                cur_goal.clone(),
                st.next_tm.clone(),
                st.proof_tm,
                id_pred,
            ));
            cur_goal = st.next_tm;
            check_cycle(&mut visited, format!("P:{}", tm_key(&cur_goal)))?;
            continue;
        }

        if unfold {
            let (ng, cg) = unfold_one_wave(sem, ctx, &cur_goal, 0)?;
            check_budget(sem)?;
            if cg {
                cur_goal = ng;
                check_cycle(&mut visited, format!("P:{}", tm_key(&cur_goal)))?;
                continue;
            }
        }

        return Err(TacticError::unsolved(format!(
            "简证未能闭合目标；剩余目标：{}",
            tm_key(&cur_goal)
        )));
    }

    Err(TacticError::unsolved("简证未能闭合目标"))
}

#[allow(clippy::too_many_arguments)]
fn assemble_eq_goal(
    comb: EqCombinators,
    u_lv: Level,
    a_ty: T,
    orig_lhs: T,
    cur_lhs: T,
    cur_rhs: T,
    orig_rhs: T,
    lhs_pf: Option<T>,
    rhs_pf: Option<T>,
    mid_pf: Option<T>,
) -> T {
    let mut acc = match lhs_pf {
        Some(p) => (cur_lhs.clone(), p),
        None => (orig_lhs.clone(), eq_refl_tm(comb, u_lv.clone(), a_ty.clone(), orig_lhs.clone())),
    };
    if let Some(m) = mid_pf {
        acc = (
            cur_rhs.clone(),
            eq_trans_tm(comb, u_lv.clone(), a_ty.clone(), orig_lhs.clone(), acc.0, cur_rhs.clone(), acc.1, m),
        );
    }
    if let Some(rp) = rhs_pf {
        let rev_r = eq_symm_tm(comb, u_lv.clone(), a_ty.clone(), orig_rhs.clone(), cur_rhs.clone(), rp);
        acc = (
            orig_rhs.clone(),
            eq_trans_tm(comb, u_lv.clone(), a_ty.clone(), orig_lhs.clone(), acc.0, orig_rhs.clone(), acc.1, rev_r),
        );
    }
    acc.1
}

fn wrap_transports(comb: EqCombinators, transports: &[(Level, T, T, T, T, T)], mut pf: T) -> T {
    for (u_lv, carrier_ty, src, dst, eq_pf, pred) in transports.iter().rev() {
        let sym_eq = eq_symm_tm(comb, u_lv.clone(), carrier_ty.clone(), src.clone(), dst.clone(), eq_pf.clone());
        pf = apps(
            mk(Tm::Const(comb.eq_subst, vec![u_lv.clone()].into())),
            &[carrier_ty.clone(), pred.clone(), dst.clone(), src.clone(), sym_eq, pf],
        );
    }
    pf
}

// ---------------------------------------------------------------------------
// 3. `算证 [[hints]]` / `omega` (Tier 1 — NO LCM Fourier-Motzkin)
// ---------------------------------------------------------------------------

/// Canonical sorted additive normal form over Peano `数`:
/// `atoms` (sorted by `tm_key`, multiplicity >= 1) + `constant` (`<= 64`).
#[derive(Clone, Debug)]
struct AddNf {
    terms: BTreeMap<String, (T, usize)>,
    constant: usize,
}

impl AddNf {
    fn zero() -> Self {
        Self { terms: BTreeMap::new(), constant: 0 }
    }

    fn atom(t: T) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(tm_key(&t), (t, 1));
        Self { terms, constant: 0 }
    }

    fn total_weight(&self) -> usize {
        self.terms.values().map(|(_, c)| *c).sum::<usize>() + self.constant
    }

    fn check_cap(&self) -> Result<(), TacticError> {
        let w = self.total_weight();
        if w > MAX_PEANO_CAP {
            return Err(TacticError::limit(format!(
                "算证项规模 {w} 超过 Peano 一元上限 {MAX_PEANO_CAP}"
            )));
        }
        Ok(())
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty() && self.constant == 0
    }

    fn is_const(&self) -> Option<usize> {
        self.terms.is_empty().then_some(self.constant)
    }

    fn single_var(&self) -> Option<(String, T)> {
        if self.constant == 0 && self.terms.len() == 1 {
            let (k, (t, c)) = self.terms.iter().next()?;
            if *c == 1 {
                return Some((k.clone(), t.clone()));
            }
        }
        None
    }

    fn contains_key(&self, k: &str) -> bool {
        self.terms.contains_key(k)
    }

    fn flat_atoms(&self) -> Vec<(String, T)> {
        let mut out = Vec::new();
        for (k, (t, c)) in &self.terms {
            for _ in 0..*c {
                out.push((k.clone(), t.clone()));
            }
        }
        out
    }

    fn key(&self) -> String {
        let mut s = String::new();
        for (k, (_, c)) in &self.terms {
            s.push_str(k);
            s.push('*');
            s.push_str(&format!("{c}+"));
        }
        s.push_str(&format!("{}", self.constant));
        s
    }

    fn same_nf(&self, other: &Self) -> bool {
        self.constant == other.constant
            && self.terms.len() == other.terms.len()
            && self.terms.iter().zip(other.terms.iter()).all(|((k1, (_, c1)), (k2, (_, c2)))| {
                k1 == k2 && c1 == c2
            })
    }

    fn add(&self, other: &Self) -> Result<Self, TacticError> {
        let mut terms = self.terms.clone();
        for (k, (t, c)) in &other.terms {
            let entry = terms.entry(k.clone()).or_insert_with(|| (t.clone(), 0));
            entry.1 = entry.1.saturating_add(*c);
        }
        let res = Self { terms, constant: self.constant.saturating_add(other.constant) };
        res.check_cap()?;
        Ok(res)
    }

    fn sub_multiset(&self, sub: &Self) -> Option<Self> {
        if self.constant < sub.constant {
            return None;
        }
        let mut terms = self.terms.clone();
        for (k, (_, sc)) in &sub.terms {
            let entry = terms.get_mut(k)?;
            if entry.1 < *sc {
                return None;
            }
            entry.1 -= *sc;
            if entry.1 == 0 {
                terms.remove(k);
            }
        }
        Some(Self { terms, constant: self.constant - sub.constant })
    }

    fn cancel_pair(a: &Self, b: &Self) -> (Self, Self, Self) {
        let mut rem_a = BTreeMap::new();
        let mut rem_b = BTreeMap::new();
        let mut shared = BTreeMap::new();
        for (k, (t, ca)) in &a.terms {
            let cb = b.terms.get(k).map_or(0, |x| x.1);
            let m = (*ca).min(cb);
            if *ca > m {
                rem_a.insert(k.clone(), (t.clone(), *ca - m));
            }
            if m > 0 {
                shared.insert(k.clone(), (t.clone(), m));
            }
        }
        for (k, (t, cb)) in &b.terms {
            let ca = a.terms.get(k).map_or(0, |x| x.1);
            let m = ca.min(*cb);
            if *cb > m {
                rem_b.insert(k.clone(), (t.clone(), *cb - m));
            }
        }
        let mc = a.constant.min(b.constant);
        (
            Self { terms: rem_a, constant: a.constant - mc },
            Self { terms: rem_b, constant: b.constant - mc },
            Self { terms: shared, constant: mc },
        )
    }

    /// Build right-associated kernel `Tm` for `(atoms, constant)`.
    fn build_tm(&self, nr: &NatRefs) -> T {
        let atoms = self.flat_atoms();
        build_from_slice(nr, &atoms, self.constant)
    }
}

fn build_from_slice(nr: &NatRefs, atoms: &[(String, T)], constant: usize) -> T {
    if atoms.is_empty() {
        return nat_lit(nr, constant);
    }
    let mut acc = if constant > 0 {
        nat_add(nr, atoms[atoms.len() - 1].1.clone(), nat_lit(nr, constant))
    } else {
        atoms[atoms.len() - 1].1.clone()
    };
    for (_, t) in atoms[..atoms.len() - 1].iter().rev() {
        acc = nat_add(nr, t.clone(), acc);
    }
    acc
}

/// Extract a ground Peano constant `<= MAX_PEANO_CAP` if `t` is `数继^k 数零`.
fn as_peano_const(nr: &NatRefs, t: &T) -> Result<Option<usize>, TacticError> {
    let mut cur = t.clone();
    let mut k = 0usize;
    loop {
        let (h, sp) = spine(&cur);
        match (&*h, sp.as_slice()) {
            (Tm::Ctor(g, 0, _), []) if *g == nr.nat => return Ok(Some(k)),
            (Tm::Ctor(g, 1, _), [prev]) if *g == nr.nat => {
                k += 1;
                if k > MAX_PEANO_CAP {
                    return Err(TacticError::limit(format!(
                        "算证常数超过 Peano 一元上限 {MAX_PEANO_CAP}"
                    )));
                }
                cur = prev.clone();
            }
            _ => return Ok(None),
        }
    }
}

/// Prove `数继 (build(atoms, c)) = build(atoms, c + 1)`.
fn prove_succ_nf(
    comb: EqCombinators,
    nr: &NatRefs,
    atoms: &[(String, T)],
    c: usize,
) -> T {
    if atoms.is_empty() {
        return nat_eq_refl(comb, nr, nat_lit(nr, c + 1));
    }
    if atoms.len() == 1 && c == 0 {
        let a = atoms[0].1.clone();
        // a + 1 = S(a + 0) = S(a), then symm gives S(a) = a + 1
        let a_zero = nat_add(nr, a.clone(), nat_zero(nr));
        let p1 = add_succ_right_tm(nr, a.clone(), nat_zero(nr));
        let cong_s = lam_nat(nr, |v| nat_succ(nr, v));
        let p2 = eq_cong_nat(comb, nr, cong_s, a_zero.clone(), a.clone(), add_zero_right_tm(nr, a.clone()));
        let fwd = nat_eq_trans(
            comb,
            nr,
            nat_add(nr, a.clone(), nat_lit(nr, 1)),
            nat_succ(nr, a_zero),
            nat_succ(nr, a.clone()),
            p1,
            p2,
        );
        return nat_eq_symm(comb, nr, nat_add(nr, a.clone(), nat_lit(nr, 1)), nat_succ(nr, a), fwd);
    }
    let head = atoms[0].1.clone();
    let rest_atoms = &atoms[1..];
    let rest_tm = build_from_slice(nr, rest_atoms, c);
    let rest_succ_tm = build_from_slice(nr, rest_atoms, c + 1);
    let step1 = nat_eq_symm(
        comb,
        nr,
        nat_add(nr, head.clone(), nat_succ(nr, rest_tm.clone())),
        nat_succ(nr, nat_add(nr, head.clone(), rest_tm.clone())),
        add_succ_right_tm(nr, head.clone(), rest_tm.clone()),
    );
    let ih = prove_succ_nf(comb, nr, rest_atoms, c);
    let head_s = shift1(&head);
    let cong_fn = lam_nat(nr, |v| nat_add(nr, head_s, v));
    let step2 = eq_cong_nat(comb, nr, cong_fn, nat_succ(nr, rest_tm.clone()), rest_succ_tm.clone(), ih);
    nat_eq_trans(
        comb,
        nr,
        nat_succ(nr, nat_add(nr, head.clone(), rest_tm)),
        nat_add(nr, head.clone(), nat_succ(nr, build_from_slice(nr, rest_atoms, c))),
        nat_add(nr, head, rest_succ_tm),
        step1,
        step2,
    )
}

/// Prove `x + build(atoms, c) = build(insert(x, atoms), c)`.
fn prove_cons_nf(
    comb: EqCombinators,
    nr: &NatRefs,
    xk: &str,
    x: &T,
    atoms: &[(String, T)],
    c: usize,
) -> (Vec<(String, T)>, T) {
    if atoms.is_empty() {
        let out = vec![(String::from(xk), x.clone())];
        if c == 0 {
            return (out, add_zero_right_tm(nr, x.clone()));
        }
        return (out, nat_eq_refl(comb, nr, nat_add(nr, x.clone(), nat_lit(nr, c))));
    }
    let (yk, y) = &atoms[0];
    let rest = &atoms[1..];
    if xk <= yk.as_str() {
        let mut out = Vec::with_capacity(atoms.len() + 1);
        out.push((String::from(xk), x.clone()));
        out.extend_from_slice(atoms);
        return (out, nat_eq_refl(comb, nr, build_from_slice(nr, atoms, c).pipe_add_left(nr, x)));
    }
    // x > y:
    if rest.is_empty() && c == 0 {
        let out = vec![(yk.clone(), y.clone()), (String::from(xk), x.clone())];
        return (out, add_comm_tm(nr, x.clone(), y.clone()));
    }
    // x > y with non-empty tail: x + (y + rest) = (x + y) + rest = (y + x) + rest = y + (x + rest) = y + insert(x, rest)
    let rest_tm = build_from_slice(nr, rest, c);
    let y_rest = nat_add(nr, y.clone(), rest_tm.clone());
    let xy = nat_add(nr, x.clone(), y.clone());
    let yx = nat_add(nr, y.clone(), x.clone());
    let x_rest = nat_add(nr, x.clone(), rest_tm.clone());

    let p1 = nat_eq_symm(
        comb,
        nr,
        nat_add(nr, xy.clone(), rest_tm.clone()),
        nat_add(nr, x.clone(), y_rest.clone()),
        add_assoc_tm(nr, x.clone(), y.clone(), rest_tm.clone()),
    );
    let rest_s = shift1(&rest_tm);
    let f_plus_rest = lam_nat(nr, |v| nat_add(nr, v, rest_s));
    let p2 = eq_cong_nat(comb, nr, f_plus_rest, xy.clone(), yx.clone(), add_comm_tm(nr, x.clone(), y.clone()));
    let p3 = add_assoc_tm(nr, y.clone(), x.clone(), rest_tm.clone());
    let (sub_atoms, p_ih) = prove_cons_nf(comb, nr, xk, x, rest, c);
    let sub_tm = build_from_slice(nr, &sub_atoms, c);
    let y_s = shift1(y);
    let f_y_plus = lam_nat(nr, |v| nat_add(nr, y_s, v));
    let p4 = eq_cong_nat(comb, nr, f_y_plus, x_rest.clone(), sub_tm.clone(), p_ih);

    let step12 = nat_eq_trans(comb, nr, nat_add(nr, x.clone(), y_rest), nat_add(nr, xy, rest_tm.clone()), nat_add(nr, yx.clone(), rest_tm.clone()), p1, p2);
    let step123 = nat_eq_trans(comb, nr, nat_add(nr, x.clone(), build_from_slice(nr, atoms, c)), nat_add(nr, yx, rest_tm), nat_add(nr, y.clone(), x_rest), step12, p3);
    let total = nat_eq_trans(comb, nr, nat_add(nr, x.clone(), build_from_slice(nr, atoms, c)), nat_add(nr, y.clone(), nat_add(nr, x.clone(), build_from_slice(nr, rest, c))), nat_add(nr, y.clone(), sub_tm), step123, p4);

    let mut out = Vec::with_capacity(sub_atoms.len() + 1);
    out.push((yk.clone(), y.clone()));
    out.extend(sub_atoms);
    (out, total)
}

trait PipeAddLeft {
    fn pipe_add_left(&self, nr: &NatRefs, x: &T) -> T;
}

impl PipeAddLeft for T {
    fn pipe_add_left(&self, nr: &NatRefs, x: &T) -> T {
        nat_add(nr, x.clone(), self.clone())
    }
}

/// Prove `build(a_atoms, ca) + build(b_atoms, cb) = build(merge, ca + cb)`.
fn prove_add_slice(
    comb: EqCombinators,
    nr: &NatRefs,
    a_atoms: &[(String, T)],
    ca: usize,
    b_atoms: &[(String, T)],
    cb: usize,
) -> (Vec<(String, T)>, usize, T) {
    if a_atoms.is_empty() {
        if ca == 0 {
            return (b_atoms.to_vec(), cb, nat_eq_refl(comb, nr, build_from_slice(nr, b_atoms, cb)));
        }
        // S^ca(0) + b ≡ S^ca(b) definitionally
        let (mid_atoms, mid_c, p_rec) = prove_add_slice(comb, nr, &[], ca - 1, b_atoms, cb);
        let cong_s = mk(Tm::Lam(nat_ty(nr), nat_succ(nr, mk(Tm::Var(0)))));
        let mid_tm = build_from_slice(nr, &mid_atoms, mid_c);
        let p1 = eq_cong_nat(
            comb,
            nr,
            cong_s,
            nat_add(nr, nat_lit(nr, ca - 1), build_from_slice(nr, b_atoms, cb)),
            mid_tm.clone(),
            p_rec,
        );
        let p2 = prove_succ_nf(comb, nr, &mid_atoms, mid_c);
        let pf = nat_eq_trans(
            comb,
            nr,
            nat_add(nr, nat_lit(nr, ca), build_from_slice(nr, b_atoms, cb)),
            nat_succ(nr, mid_tm),
            build_from_slice(nr, &mid_atoms, mid_c + 1),
            p1,
            p2,
        );
        return (mid_atoms, mid_c + 1, pf);
    }

    if b_atoms.is_empty() && cb == 0 {
        let a_tm = build_from_slice(nr, a_atoms, ca);
        return (a_atoms.to_vec(), ca, add_zero_right_tm(nr, a_tm));
    }

    let (xk, x) = &a_atoms[0];
    let rest_a = &a_atoms[1..];
    if rest_a.is_empty() && ca == 0 {
        let (out_atoms, pf) = prove_cons_nf(comb, nr, xk, x, b_atoms, cb);
        return (out_atoms, cb, pf);
    }

    let rest_a_tm = build_from_slice(nr, rest_a, ca);
    let b_tm = build_from_slice(nr, b_atoms, cb);
    let p_assoc = add_assoc_tm(nr, x.clone(), rest_a_tm.clone(), b_tm.clone());
    let (mid_atoms, mid_c, p_mid) = prove_add_slice(comb, nr, rest_a, ca, b_atoms, cb);
    let mid_tm = build_from_slice(nr, &mid_atoms, mid_c);
    let x_s = shift1(x);
    let f_x_plus = lam_nat(nr, |v| nat_add(nr, x_s, v));
    let p_cong = eq_cong_nat(comb, nr, f_x_plus, nat_add(nr, rest_a_tm.clone(), b_tm.clone()), mid_tm.clone(), p_mid);
    let (out_atoms, p_cons) = prove_cons_nf(comb, nr, xk, x, &mid_atoms, mid_c);
    let out_tm = build_from_slice(nr, &out_atoms, mid_c);

    let p12 = nat_eq_trans(
        comb,
        nr,
        nat_add(nr, nat_add(nr, x.clone(), rest_a_tm), b_tm),
        nat_add(nr, x.clone(), nat_add(nr, build_from_slice(nr, rest_a, ca), build_from_slice(nr, b_atoms, cb))),
        nat_add(nr, x.clone(), mid_tm),
        p_assoc,
        p_cong,
    );
    let pf = nat_eq_trans(
        comb,
        nr,
        nat_add(nr, build_from_slice(nr, a_atoms, ca), build_from_slice(nr, b_atoms, cb)),
        nat_add(nr, x.clone(), build_from_slice(nr, &mid_atoms, mid_c)),
        out_tm,
        p12,
        p_cons,
    );
    (out_atoms, mid_c, pf)
}

fn prove_add_nf(comb: EqCombinators, nr: &NatRefs, a: &AddNf, b: &AddNf) -> Result<(AddNf, T), TacticError> {
    let out = a.add(b)?;
    let (_, _, pf) = prove_add_slice(comb, nr, &a.flat_atoms(), a.constant, &b.flat_atoms(), b.constant);
    Ok((out, pf))
}

/// Prove `build(a + b) = build(a) + build(b)`.
fn prove_split_nf(comb: EqCombinators, nr: &NatRefs, total: &AddNf, rem: &AddNf, sub: &AddNf) -> T {
    if rem.is_zero() {
        return nat_eq_refl(comb, nr, total.build_tm(nr));
    }
    if sub.is_zero() {
        return nat_eq_symm(
            comb,
            nr,
            nat_add(nr, rem.build_tm(nr), nat_zero(nr)),
            rem.build_tm(nr),
            add_zero_right_tm(nr, rem.build_tm(nr)),
        );
    }
    let (_, _, pf) = prove_add_slice(comb, nr, &rem.flat_atoms(), rem.constant, &sub.flat_atoms(), sub.constant);
    nat_eq_symm(comb, nr, nat_add(nr, rem.build_tm(nr), sub.build_tm(nr)), total.build_tm(nr), pf)
}

/// Reify a Peano `数` term into canonical `AddNf` with proof `t = nf.build_tm(nr)`.
fn prove_to_nf(comb: EqCombinators, nr: &NatRefs, t: &T) -> Result<(AddNf, T), TacticError> {
    let (h, sp) = spine(t);
    match (&*h, sp.as_slice()) {
        (Tm::Ctor(g, 0, _), []) if *g == nr.nat => {
            Ok((AddNf::zero(), nat_eq_refl(comb, nr, nat_zero(nr))))
        }
        (Tm::Ctor(g, 1, _), [prev]) if *g == nr.nat => {
            let (nf_p, pf_p) = prove_to_nf(comb, nr, prev)?;
            let next_c = nf_p.constant + 1;
            let nf_out = AddNf { terms: nf_p.terms.clone(), constant: next_c };
            nf_out.check_cap()?;
            let prev_tm = nf_p.build_tm(nr);
            let cong_s = mk(Tm::Lam(nat_ty(nr), nat_succ(nr, mk(Tm::Var(0)))));
            let p1 = eq_cong_nat(comb, nr, cong_s, prev.clone(), prev_tm.clone(), pf_p);
            let p2 = prove_succ_nf(comb, nr, &nf_p.flat_atoms(), nf_p.constant);
            let pf = nat_eq_trans(comb, nr, t.clone(), nat_succ(nr, prev_tm), nf_out.build_tm(nr), p1, p2);
            Ok((nf_out, pf))
        }
        (Tm::Const(g, ls), [a, b]) if *g == nr.add && ls.is_empty() => {
            let (nf_a, pf_a) = prove_to_nf(comb, nr, a)?;
            let (nf_b, pf_b) = prove_to_nf(comb, nr, b)?;
            let a_tm = nf_a.build_tm(nr);
            let b_tm = nf_b.build_tm(nr);
            let b_s = shift1(b);
            let f_plus_b = lam_nat(nr, |v| nat_add(nr, v, b_s));
            let p1 = eq_cong_nat(comb, nr, f_plus_b, a.clone(), a_tm.clone(), pf_a);
            let a_tm_s = shift1(&a_tm);
            let f_a_plus = lam_nat(nr, |v| nat_add(nr, a_tm_s, v));
            let p2 = eq_cong_nat(comb, nr, f_a_plus, b.clone(), b_tm.clone(), pf_b);
            let (nf_out, p3) = prove_add_nf(comb, nr, &nf_a, &nf_b)?;
            let p12 = nat_eq_trans(comb, nr, t.clone(), nat_add(nr, a_tm.clone(), b.clone()), nat_add(nr, a_tm, b_tm), p1, p2);
            let pf = nat_eq_trans(comb, nr, t.clone(), nat_add(nr, nf_a.build_tm(nr), nf_b.build_tm(nr)), nf_out.build_tm(nr), p12, p3);
            Ok((nf_out, pf))
        }
        (Tm::Const(g, ls), [a, b]) if nr.mul == Some(*g) && ls.is_empty() => {
            let Some(k) = as_peano_const(nr, a)? else {
                return Err(TacticError::unsupported("算证暂不支持非常数系数乘法（非线性项）"));
            };
            let (nf_b, _) = prove_to_nf(comb, nr, b)?;
            if k.saturating_mul(nf_b.total_weight()) > MAX_PEANO_CAP {
                return Err(TacticError::limit(format!(
                    "算证乘法展开规模超过 Peano 一元上限 {MAX_PEANO_CAP}"
                )));
            }
            if k == 0 {
                return Ok((AddNf::zero(), nat_eq_refl(comb, nr, nat_zero(nr))));
            }
            // `数乘 (S j) b ≡ 数加 b (数乘 j b)` definitionally.
            let expanded = nat_add(nr, b.clone(), apps(mk(Tm::Const(*g, vec![].into())), &[nat_lit(nr, k - 1), b.clone()]));
            prove_to_nf(comb, nr, &expanded)
        }
        (Tm::Const(g, ls), _) if nr.sub == Some(*g) && ls.is_empty() => {
            Err(TacticError::unsupported("算证（Tier 1）暂不支持「数减」，请先使用「逾减移」或「简证」"))
        }
        _ => Ok((AddNf::atom(t.clone()), nat_eq_refl(comb, nr, t.clone()))),
    }
}

/// Given `h : build(l) = build(r)`, cancel common atoms/constants to `rem_l = rem_r`.
fn cancel_eq_hyp(
    comb: EqCombinators,
    nr: &NatRefs,
    l: &AddNf,
    r: &AddNf,
    h: T,
) -> (AddNf, AddNf, T) {
    let (rem_l, rem_r, shared) = AddNf::cancel_pair(l, r);
    if shared.is_zero() {
        return (l.clone(), r.clone(), h);
    }
    let pl = prove_split_nf(comb, nr, l, &rem_l, &shared);
    let pr = prove_split_nf(comb, nr, r, &rem_r, &shared);
    let sh_tm = shared.build_tm(nr);
    let l_sum = nat_add(nr, rem_l.build_tm(nr), sh_tm.clone());
    let r_sum = nat_add(nr, rem_r.build_tm(nr), sh_tm.clone());
    let h1 = nat_eq_trans(comb, nr, l_sum.clone(), l.build_tm(nr), r.build_tm(nr), nat_eq_symm(comb, nr, l.build_tm(nr), l_sum.clone(), pl), h);
    let h2 = nat_eq_trans(comb, nr, l_sum, r.build_tm(nr), r_sum, h1, pr);
    let canceled = add_right_cancel_tm(nr, rem_l.build_tm(nr), rem_r.build_tm(nr), sh_tm, h2);
    (rem_l, rem_r, canceled)
}

/// Given `h : build(l) ≤ build(r)`, cancel common atoms/constants to `rem_l ≤ rem_r`.
fn cancel_le_hyp(
    comb: EqCombinators,
    nr: &NatRefs,
    l: &AddNf,
    r: &AddNf,
    h: T,
) -> (AddNf, AddNf, T) {
    let (rem_l, rem_r, shared) = AddNf::cancel_pair(l, r);
    if shared.is_zero() {
        return (l.clone(), r.clone(), h);
    }
    let pl = prove_split_nf(comb, nr, l, &rem_l, &shared);
    let pr = prove_split_nf(comb, nr, r, &rem_r, &shared);
    let sh_tm = shared.build_tm(nr);
    let r_tm = r.build_tm(nr);
    let rem_l_sum = nat_add(nr, rem_l.build_tm(nr), sh_tm.clone());
    let r_tm_s = shift1(&r_tm);
    let pred1 = lam_nat(nr, |v| nat_le(nr, v, r_tm_s));
    let h1 = eq_subst_nat(comb, nr, pred1, l.build_tm(nr), rem_l_sum.clone(), pl, h);
    let rem_l_sum_s = shift1(&rem_l_sum);
    let pred2 = lam_nat(nr, |v| nat_le(nr, rem_l_sum_s, v));
    let h2 = eq_subst_nat(comb, nr, pred2, r_tm, nat_add(nr, rem_r.build_tm(nr), sh_tm.clone()), pr, h1);
    let canceled = le_of_add_le_add_right_tm(nr, rem_l.build_tm(nr), rem_r.build_tm(nr), sh_tm, h2);
    (rem_l, rem_r, canceled)
}

/// Given `h_sub : build(sub) = build(rep)` and `sub ⊆ orig`, rewrite `orig` to `(orig - sub) + rep`.
fn rewrite_nf_with_eq(
    comb: EqCombinators,
    nr: &NatRefs,
    orig: &AddNf,
    sub: &AddNf,
    rep: &AddNf,
    h_sub: T,
) -> Result<(AddNf, T), TacticError> {
    let rem = orig.sub_multiset(sub).expect("caller checked sub_multiset");
    let new_nf = rem.add(rep)?;
    if rem.is_zero() {
        return Ok((new_nf, h_sub));
    }
    let rem_tm = rem.build_tm(nr);
    let p1 = prove_split_nf(comb, nr, orig, &rem, sub);
    let rem_tm_s = shift1(&rem_tm);
    let f_rem_plus = lam_nat(nr, |v| nat_add(nr, rem_tm_s, v));
    let p2 = eq_cong_nat(comb, nr, f_rem_plus, sub.build_tm(nr), rep.build_tm(nr), h_sub);
    let p3 = if rep.is_zero() {
        add_zero_right_tm(nr, rem_tm.clone())
    } else {
        let (_, p) = prove_add_nf(comb, nr, &rem, rep)?;
        p
    };
    let p12 = nat_eq_trans(
        comb,
        nr,
        orig.build_tm(nr),
        nat_add(nr, rem_tm.clone(), sub.build_tm(nr)),
        nat_add(nr, rem_tm.clone(), rep.build_tm(nr)),
        p1,
        p2,
    );
    let pf = nat_eq_trans(
        comb,
        nr,
        orig.build_tm(nr),
        nat_add(nr, rem_tm, rep.build_tm(nr)),
        new_nf.build_tm(nr),
        p12,
        p3,
    );
    Ok((new_nf, pf))
}

/// Derive `空` from `h : c1 ≤ c2` where `c1 > c2`.
fn prove_false_from_le_const(nr: &NatRefs, mut c1: usize, mut c2: usize, mut h: T) -> T {
    while c2 > 0 {
        c1 -= 1;
        c2 -= 1;
        h = le_of_succ_le_succ_tm(nr, nat_lit(nr, c1), nat_lit(nr, c2), h);
    }
    // c1 >= 1, c2 == 0
    not_succ_le_zero_tm(nr, nat_lit(nr, c1 - 1), h)
}

/// Derive `空` from `h : c1 = c2` where `c1 != c2`.
fn prove_false_from_eq_const(comb: EqCombinators, nr: &NatRefs, mut c1: usize, mut c2: usize, mut h: T) -> T {
    while c1 > 0 && c2 > 0 {
        c1 -= 1;
        c2 -= 1;
        h = succ_inj_tm(nr, nat_lit(nr, c1), nat_lit(nr, c2), h);
    }
    if c1 > 0 {
        succ_ne_zero_tm(nr, nat_lit(nr, c1 - 1), h)
    } else {
        let sym = nat_eq_symm(comb, nr, nat_zero(nr), nat_lit(nr, c2), h);
        succ_ne_zero_tm(nr, nat_lit(nr, c2 - 1), sym)
    }
}

/// Check if an equality or inequality immediately yields `空` (contradiction).
fn check_eq_contradiction(comb: EqCombinators, nr: &NatRefs, l: &AddNf, r: &AddNf, h: &T) -> Option<T> {
    let (Some(c1), Some(c2)) = (l.is_const(), r.is_const()) else { return None };
    if c1 != c2 {
        Some(prove_false_from_eq_const(comb, nr, c1, c2, h.clone()))
    } else {
        None
    }
}

fn check_le_contradiction(nr: &NatRefs, l: &AddNf, r: &AddNf, h: &T) -> Option<T> {
    let (Some(c1), Some(c2)) = (l.is_const(), r.is_const()) else { return None };
    if c1 > c2 {
        Some(prove_false_from_le_const(nr, c1, c2, h.clone()))
    } else {
        None
    }
}

fn add_eq_fact(
    comb: EqCombinators,
    nr: &NatRefs,
    eqs: &mut Vec<(AddNf, AddNf, T)>,
    seen: &mut BTreeSet<String>,
    goal: &T,
    l: AddNf,
    r: AddNf,
    h: T,
) -> Option<T> {
    let (cl, cr, ch) = cancel_eq_hyp(comb, nr, &l, &r, h);
    if let Some(hf) = check_eq_contradiction(comb, nr, &cl, &cr, &ch) {
        return Some(false_elim_prop_tm(nr, goal.clone(), hf));
    }
    if cl.same_nf(&cr) {
        return None;
    }
    let k1 = format!("{}={}", cl.key(), cr.key());
    let k2 = format!("{}={}", cr.key(), cl.key());
    if seen.contains(&k1) || seen.contains(&k2) || eqs.len() >= MAX_OMEGA_FACTS {
        return None;
    }
    seen.insert(k1);
    eqs.push((cl, cr, ch));
    None
}

fn add_le_fact(
    comb: EqCombinators,
    nr: &NatRefs,
    les: &mut Vec<(AddNf, AddNf, T)>,
    seen: &mut BTreeSet<String>,
    goal: &T,
    l: AddNf,
    r: AddNf,
    h: T,
) -> Option<T> {
    let (cl, cr, ch) = cancel_le_hyp(comb, nr, &l, &r, h);
    if let Some(hf) = check_le_contradiction(nr, &cl, &cr, &ch) {
        return Some(false_elim_prop_tm(nr, goal.clone(), hf));
    }
    if cl.is_zero() || cl.same_nf(&cr) {
        return None;
    }
    let k = format!("{}<={}", cl.key(), cr.key());
    if seen.contains(&k) || les.len() >= MAX_OMEGA_FACTS {
        return None;
    }
    seen.insert(k);
    les.push((cl, cr, ch));
    None
}

/// Try to close an equality goal `gl = gr` (already normalized to `AddNf`).
fn try_close_eq_goal(
    comb: EqCombinators,
    nr: &NatRefs,
    gl: &AddNf,
    gr: &AddNf,
    eqs: &[(AddNf, AddNf, T)],
) -> Option<T> {
    let (rem_l, rem_r, shared) = AddNf::cancel_pair(gl, gr);
    let inner = if rem_l.same_nf(&rem_r) {
        Some(nat_eq_refl(comb, nr, rem_l.build_tm(nr)))
    } else {
        eqs.iter().find_map(|(l, r, h)| {
            if l.same_nf(&rem_l) && r.same_nf(&rem_r) {
                Some(h.clone())
            } else if l.same_nf(&rem_r) && r.same_nf(&rem_l) {
                Some(nat_eq_symm(comb, nr, l.build_tm(nr), r.build_tm(nr), h.clone()))
            } else {
                None
            }
        })
    }?;
    if shared.is_zero() {
        return Some(inner);
    }
    let sh_tm = shared.build_tm(nr);
    let pl = prove_split_nf(comb, nr, gl, &rem_l, &shared);
    let pr = prove_split_nf(comb, nr, gr, &rem_r, &shared);
    let sh_tm_s = shift1(&sh_tm);
    let f_plus_sh = lam_nat(nr, |v| nat_add(nr, v, sh_tm_s));
    let h_sum = eq_cong_nat(comb, nr, f_plus_sh, rem_l.build_tm(nr), rem_r.build_tm(nr), inner);
    let step1 = nat_eq_trans(comb, nr, gl.build_tm(nr), nat_add(nr, rem_l.build_tm(nr), sh_tm.clone()), nat_add(nr, rem_r.build_tm(nr), sh_tm.clone()), pl, h_sum);
    Some(nat_eq_trans(comb, nr, gl.build_tm(nr), nat_add(nr, rem_r.build_tm(nr), sh_tm), gr.build_tm(nr), step1, nat_eq_symm(comb, nr, gr.build_tm(nr), nat_add(nr, rem_r.build_tm(nr), shared.build_tm(nr)), pr)))
}

/// Try to close an inequality goal `gl ≤ gr` (already normalized to `AddNf`).
fn try_close_le_goal(
    comb: EqCombinators,
    nr: &NatRefs,
    gl: &AddNf,
    gr: &AddNf,
    eqs: &[(AddNf, AddNf, T)],
    les: &[(AddNf, AddNf, T)],
) -> Option<T> {
    let (rem_l, rem_r, shared) = AddNf::cancel_pair(gl, gr);
    let inner = if rem_l.is_zero() {
        Some(le_zero_tm(nr, rem_r.build_tm(nr)))
    } else if rem_l.same_nf(&rem_r) {
        Some(le_refl_tm(nr, rem_l.build_tm(nr)))
    } else if let Some((_, _, h)) = les.iter().find(|(l, r, _)| l.same_nf(&rem_l) && r.same_nf(&rem_r)) {
        Some(h.clone())
    } else {
        eqs.iter().find_map(|(l, r, h)| {
            if l.same_nf(&rem_l) && r.same_nf(&rem_r) {
                Some(le_of_eq_tm(nr, rem_l.build_tm(nr), rem_r.build_tm(nr), h.clone()))
            } else if l.same_nf(&rem_r) && r.same_nf(&rem_l) {
                let s = nat_eq_symm(comb, nr, l.build_tm(nr), r.build_tm(nr), h.clone());
                Some(le_of_eq_tm(nr, rem_l.build_tm(nr), rem_r.build_tm(nr), s))
            } else {
                None
            }
        })
    }?;
    if shared.is_zero() {
        return Some(inner);
    }
    let sh_tm = shared.build_tm(nr);
    let pl = prove_split_nf(comb, nr, gl, &rem_l, &shared);
    let pr = prove_split_nf(comb, nr, gr, &rem_r, &shared);
    let h_sum = add_le_add_tm(nr, rem_l.build_tm(nr), rem_r.build_tm(nr), sh_tm.clone(), sh_tm.clone(), inner, le_refl_tm(nr, sh_tm.clone()));
    let rem_r_sum = nat_add(nr, rem_r.build_tm(nr), sh_tm.clone());
    let rem_r_sum_s = shift1(&rem_r_sum);
    let pred1 = lam_nat(nr, |v| nat_le(nr, v, rem_r_sum_s));
    let h1 = eq_subst_nat(comb, nr, pred1, nat_add(nr, rem_l.build_tm(nr), sh_tm.clone()), gl.build_tm(nr), nat_eq_symm(comb, nr, gl.build_tm(nr), nat_add(nr, rem_l.build_tm(nr), sh_tm.clone()), pl), h_sum);
    let gl_tm_s = shift1(&gl.build_tm(nr));
    let pred2 = lam_nat(nr, |v| nat_le(nr, gl_tm_s, v));
    Some(eq_subst_nat(comb, nr, pred2, rem_r_sum.clone(), gr.build_tm(nr), nat_eq_symm(comb, nr, gr.build_tm(nr), rem_r_sum, pr), h1))
}

/// Apply single-variable elimination `v = rep` across one `AddNf`.
fn elim_var_in_nf(
    comb: EqCombinators,
    nr: &NatRefs,
    orig: &AddNf,
    vk: &str,
    v_nf: &AddNf,
    rep: &AddNf,
    h_eq: &T,
) -> Result<Option<(AddNf, T)>, TacticError> {
    let count = match orig.terms.get(vk) {
        Some((_, c)) => *c,
        None => return Ok(None),
    };
    let mut cur = orig.clone();
    let mut pf: Option<T> = None;
    for _ in 0..count {
        let (next, step_pf) = rewrite_nf_with_eq(comb, nr, &cur, v_nf, rep, h_eq.clone())?;
        pf = Some(match pf {
            None => step_pf,
            Some(p) => nat_eq_trans(comb, nr, orig.build_tm(nr), cur.build_tm(nr), next.build_tm(nr), p, step_pf),
        });
        cur = next;
    }
    Ok(pf.map(|p| (cur, p)))
}

enum GoalShape {
    Eq { orig_l: T, orig_r: T, l: AddNf, r: AddNf, pl: T, pr: T },
    Le { orig_l: T, orig_r: T, l: AddNf, r: AddNf, pl: T, pr: T },
    Other,
}

fn wrap_eq_goal(comb: EqCombinators, nr: &NatRefs, orig_l: T, orig_r: T, l: &AddNf, r: &AddNf, pl: T, pr: T, inner: T) -> T {
    let s1 = nat_eq_trans(comb, nr, orig_l.clone(), l.build_tm(nr), r.build_tm(nr), pl, inner);
    nat_eq_trans(comb, nr, orig_l, r.build_tm(nr), orig_r.clone(), s1, nat_eq_symm(comb, nr, orig_r, r.build_tm(nr), pr))
}

fn wrap_le_goal(comb: EqCombinators, nr: &NatRefs, orig_l: T, orig_r: T, l: &AddNf, r: &AddNf, pl: T, pr: T, inner: T) -> T {
    let r_tm_s = shift1(&r.build_tm(nr));
    let pred1 = lam_nat(nr, |v| nat_le(nr, v, r_tm_s));
    let s1 = eq_subst_nat(comb, nr, pred1, l.build_tm(nr), orig_l.clone(), nat_eq_symm(comb, nr, orig_l.clone(), l.build_tm(nr), pl), inner);
    let orig_l_s = shift1(&orig_l);
    let pred2 = lam_nat(nr, |v| nat_le(nr, orig_l_s, v));
    eq_subst_nat(comb, nr, pred2, r.build_tm(nr), orig_r.clone(), nat_eq_symm(comb, nr, orig_r, r.build_tm(nr), pr), s1)
}

fn try_close_goal(
    comb: EqCombinators,
    nr: &NatRefs,
    shape: &GoalShape,
    eqs: &[(AddNf, AddNf, T)],
    les: &[(AddNf, AddNf, T)],
) -> Option<T> {
    match shape {
        GoalShape::Eq { orig_l, orig_r, l, r, pl, pr } => {
            let inner = try_close_eq_goal(comb, nr, l, r, eqs)?;
            Some(wrap_eq_goal(comb, nr, orig_l.clone(), orig_r.clone(), l, r, pl.clone(), pr.clone(), inner))
        }
        GoalShape::Le { orig_l, orig_r, l, r, pl, pr } => {
            let inner = try_close_le_goal(comb, nr, l, r, eqs, les)?;
            Some(wrap_le_goal(comb, nr, orig_l.clone(), orig_r.clone(), l, r, pl.clone(), pr.clone(), inner))
        }
        GoalShape::Other => None,
    }
}

/// Solve a Tier-1 Peano `数` goal from `hyps: Vec<(proof_tm, ty_tm)>`.
pub(crate) fn solve_omega_nat(
    sem: &mut Sem,
    ctx: &[Entry],
    comb: EqCombinators,
    nr: &NatRefs,
    goal: &T,
    hyps: &[(T, T)],
) -> Result<T, TacticError> {
    check_budget(sem)?;
    let nat_g = nr.nat;

    // Parse goal shape.
    let shape = if let Some((_, a_ty, l, r)) = as_eq(sem, ctx, comb.eq, goal)? {
        let (ah, asp) = spine(&a_ty);
        if matches!(&*ah, Tm::Const(g, _) if *g == nat_g) && asp.is_empty() {
            let (nl, pl) = prove_to_nf(comb, nr, &l)?;
            let (nr_nf, pr) = prove_to_nf(comb, nr, &r)?;
            GoalShape::Eq { orig_l: l, orig_r: r, l: nl, r: nr_nf, pl, pr }
        } else {
            GoalShape::Other
        }
    } else if let Some((l, r)) = as_nat_le_or_lt(sem, ctx, nr, goal)? {
        let (nl, pl) = prove_to_nf(comb, nr, &l)?;
        let (nr_nf, pr) = prove_to_nf(comb, nr, &r)?;
        GoalShape::Le { orig_l: l, orig_r: r, l: nl, r: nr_nf, pl, pr }
    } else {
        GoalShape::Other
    };

    // Collect normalized equality and inequality facts.
    let mut eqs: Vec<(AddNf, AddNf, T)> = Vec::new();
    let mut les: Vec<(AddNf, AddNf, T)> = Vec::new();
    let mut seen_eq: BTreeSet<String> = BTreeSet::new();
    let mut seen_le: BTreeSet<String> = BTreeSet::new();

    for (pf, ty) in hyps {
        if let Some((_, a_ty, l, r)) = as_eq(sem, ctx, comb.eq, ty)? {
            let (ah, asp) = spine(&a_ty);
            if matches!(&*ah, Tm::Const(g, _) if *g == nat_g) && asp.is_empty() {
                if let (Ok((nl, pl)), Ok((nr_nf, pr))) = (prove_to_nf(comb, nr, &l), prove_to_nf(comb, nr, &r)) {
                    let h_norm = nat_eq_trans(
                        comb, nr, nl.build_tm(nr), l.clone(), nr_nf.build_tm(nr),
                        nat_eq_symm(comb, nr, l.clone(), nl.build_tm(nr), pl),
                        nat_eq_trans(comb, nr, l.clone(), r.clone(), nr_nf.build_tm(nr), pf.clone(), pr),
                    );
                    if let Some(done) = add_eq_fact(comb, nr, &mut eqs, &mut seen_eq, goal, nl, nr_nf, h_norm) {
                        return Ok(done);
                    }
                }
            }
        } else if let Some((l, r)) = as_nat_le_or_lt(sem, ctx, nr, ty)? {
            if let (Ok((nl, pl)), Ok((nr_nf, pr))) = (prove_to_nf(comb, nr, &l), prove_to_nf(comb, nr, &r)) {
                let r_s = shift1(&r);
                let pred1 = lam_nat(nr, |v| nat_le(nr, v, r_s));
                let h1 = eq_subst_nat(comb, nr, pred1, l.clone(), nl.build_tm(nr), pl, pf.clone());
                let nl_s = shift1(&nl.build_tm(nr));
                let pred2 = lam_nat(nr, |v| nat_le(nr, nl_s, v));
                let h_norm = eq_subst_nat(comb, nr, pred2, r.clone(), nr_nf.build_tm(nr), pr, h1);
                if let Some(done) = add_le_fact(comb, nr, &mut les, &mut seen_le, goal, nl, nr_nf, h_norm) {
                    return Ok(done);
                }
            }
        }
    }

    // Immediate closure check (handles `w ≤ y + w`, `a + b = b + a`, `3 ≤ 5`, etc.).
    if let Some(done) = try_close_goal(comb, nr, &shape, &eqs, &les) {
        return Ok(done);
    }

    // Saturation rounds: single-var elimination, multi-var sub-multiset rewrite, `逾传` transitivity.
    for _round in 0..MAX_OMEGA_ROUNDS {
        check_budget(sem)?;
        let prev_eq_len = eqs.len();
        let prev_le_len = les.len();

        // 1. Single-variable equality elimination (`v = rep` with `v ∉ rep`).
        let eq_snapshot = eqs.clone();
        for (i, (el, er, eh)) in eq_snapshot.iter().enumerate() {
            let orient = if let Some((vk, vt)) = el.single_var() {
                if !er.contains_key(&vk) {
                    Some((vk, AddNf::atom(vt), er.clone(), eh.clone()))
                } else {
                    None
                }
            } else if let Some((vk, vt)) = er.single_var() {
                if !el.contains_key(&vk) {
                    let sym = nat_eq_symm(comb, nr, el.build_tm(nr), er.build_tm(nr), eh.clone());
                    Some((vk, AddNf::atom(vt), el.clone(), sym))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((vk, v_nf, rep, h_v_eq_rep)) = orient else { continue };

            for (j, (ol, or, oh)) in eq_snapshot.iter().enumerate() {
                if i == j {
                    continue;
                }
                let mut changed = false;
                let (nl, hl) = match elim_var_in_nf(comb, nr, ol, &vk, &v_nf, &rep, &h_v_eq_rep)? {
                    Some((n, p)) => {
                        changed = true;
                        (n, Some(p))
                    }
                    None => (ol.clone(), None),
                };
                let (nr_nf, hr) = match elim_var_in_nf(comb, nr, or, &vk, &v_nf, &rep, &h_v_eq_rep)? {
                    Some((n, p)) => {
                        changed = true;
                        (n, Some(p))
                    }
                    None => (or.clone(), None),
                };
                if !changed {
                    continue;
                }
                let mut cur_h = oh.clone();
                if let Some(pl) = hl {
                    cur_h = nat_eq_trans(comb, nr, nl.build_tm(nr), ol.build_tm(nr), or.build_tm(nr), nat_eq_symm(comb, nr, ol.build_tm(nr), nl.build_tm(nr), pl), cur_h);
                }
                if let Some(pr) = hr {
                    cur_h = nat_eq_trans(comb, nr, nl.build_tm(nr), or.build_tm(nr), nr_nf.build_tm(nr), cur_h, pr);
                }
                if let Some(done) = add_eq_fact(comb, nr, &mut eqs, &mut seen_eq, goal, nl, nr_nf, cur_h) {
                    return Ok(done);
                }
            }

            let le_snapshot = les.clone();
            for (ol, or, oh) in &le_snapshot {
                let mut changed = false;
                let (nl, hl) = match elim_var_in_nf(comb, nr, ol, &vk, &v_nf, &rep, &h_v_eq_rep)? {
                    Some((n, p)) => {
                        changed = true;
                        (n, Some(p))
                    }
                    None => (ol.clone(), None),
                };
                let (nr_nf, hr) = match elim_var_in_nf(comb, nr, or, &vk, &v_nf, &rep, &h_v_eq_rep)? {
                    Some((n, p)) => {
                        changed = true;
                        (n, Some(p))
                    }
                    None => (or.clone(), None),
                };
                if !changed {
                    continue;
                }
                let mut cur_h = oh.clone();
                let mut cur_l = ol.build_tm(nr);
                let cur_r = or.build_tm(nr);
                if let Some(pl) = hl {
                    let cur_r_s = shift1(&cur_r);
                    let pred = lam_nat(nr, |v| nat_le(nr, v, cur_r_s));
                    cur_h = eq_subst_nat(comb, nr, pred, cur_l, nl.build_tm(nr), pl, cur_h);
                    cur_l = nl.build_tm(nr);
                }
                if let Some(pr) = hr {
                    let cur_l_s = shift1(&cur_l);
                    let pred = lam_nat(nr, |v| nat_le(nr, cur_l_s, v));
                    cur_h = eq_subst_nat(comb, nr, pred, cur_r, nr_nf.build_tm(nr), pr, cur_h);
                }
                if let Some(done) = add_le_fact(comb, nr, &mut les, &mut seen_le, goal, nl, nr_nf, cur_h) {
                    return Ok(done);
                }
            }
        }

        if let Some(done) = try_close_goal(comb, nr, &shape, &eqs, &les) {
            return Ok(done);
        }

        // 2. Multi-variable sub-multiset rewrite (handles `ms'+uy = ms+ut` inside `my+uy = delta+ms+ut`).
        let eq_snapshot = eqs.clone();
        for (i, (src_l, src_r, src_h)) in eq_snapshot.iter().enumerate() {
            let dirs = [
                (src_l, src_r, src_h.clone()),
                (src_r, src_l, nat_eq_symm(comb, nr, src_l.build_tm(nr), src_r.build_tm(nr), src_h.clone())),
            ];
            for (pat, rep, h_pr) in &dirs {
                if pat.is_zero() {
                    continue;
                }
                for (j, (ol, or, oh)) in eq_snapshot.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    if ol.sub_multiset(pat).is_some() {
                        if let Ok((nl, pl)) = rewrite_nf_with_eq(comb, nr, ol, pat, rep, h_pr.clone()) {
                            let h_new = nat_eq_trans(comb, nr, nl.build_tm(nr), ol.build_tm(nr), or.build_tm(nr), nat_eq_symm(comb, nr, ol.build_tm(nr), nl.build_tm(nr), pl), oh.clone());
                            if let Some(done) = add_eq_fact(comb, nr, &mut eqs, &mut seen_eq, goal, nl, or.clone(), h_new) {
                                return Ok(done);
                            }
                        }
                    }
                    if or.sub_multiset(pat).is_some() {
                        if let Ok((nr_nf, pr)) = rewrite_nf_with_eq(comb, nr, or, pat, rep, h_pr.clone()) {
                            let h_new = nat_eq_trans(comb, nr, ol.build_tm(nr), or.build_tm(nr), nr_nf.build_tm(nr), oh.clone(), pr);
                            if let Some(done) = add_eq_fact(comb, nr, &mut eqs, &mut seen_eq, goal, ol.clone(), nr_nf, h_new) {
                                return Ok(done);
                            }
                        }
                    }
                }
                let le_snapshot = les.clone();
                for (ol, or, oh) in &le_snapshot {
                    if ol.sub_multiset(pat).is_some() {
                        if let Ok((nl, pl)) = rewrite_nf_with_eq(comb, nr, ol, pat, rep, h_pr.clone()) {
                            let or_s = shift1(&or.build_tm(nr));
                            let pred = lam_nat(nr, |v| nat_le(nr, v, or_s));
                            let h_new = eq_subst_nat(comb, nr, pred, ol.build_tm(nr), nl.build_tm(nr), pl, oh.clone());
                            if let Some(done) = add_le_fact(comb, nr, &mut les, &mut seen_le, goal, nl, or.clone(), h_new) {
                                return Ok(done);
                            }
                        }
                    }
                    if or.sub_multiset(pat).is_some() {
                        if let Ok((nr_nf, pr)) = rewrite_nf_with_eq(comb, nr, or, pat, rep, h_pr.clone()) {
                            let ol_s = shift1(&ol.build_tm(nr));
                            let pred = lam_nat(nr, |v| nat_le(nr, ol_s, v));
                            let h_new = eq_subst_nat(comb, nr, pred, or.build_tm(nr), nr_nf.build_tm(nr), pr, oh.clone());
                            if let Some(done) = add_le_fact(comb, nr, &mut les, &mut seen_le, goal, ol.clone(), nr_nf, h_new) {
                                return Ok(done);
                            }
                        }
                    }
                }
            }
        }

        // 3. Direct transitivity (`a ≤ b`, `b ≤ c` -> `a ≤ c`).
        let le_snapshot = les.clone();
        for (a, b, hab) in &le_snapshot {
            for (b2, c, hbc) in &le_snapshot {
                if b.same_nf(b2) && !a.same_nf(c) {
                    let hac = le_trans_tm(nr, a.build_tm(nr), b.build_tm(nr), c.build_tm(nr), hab.clone(), hbc.clone());
                    if let Some(done) = add_le_fact(comb, nr, &mut les, &mut seen_le, goal, a.clone(), c.clone(), hac) {
                        return Ok(done);
                    }
                }
            }
        }

        if let Some(done) = try_close_goal(comb, nr, &shape, &eqs, &les) {
            return Ok(done);
        }

        if eqs.len() == prev_eq_len && les.len() == prev_le_len {
            break;
        }
    }

    Err(TacticError::unsolved(format!(
        "算证未能闭合目标；剩余目标：{}",
        tm_key(goal)
    )))
}
