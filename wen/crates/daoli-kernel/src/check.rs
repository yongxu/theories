//! Iterative continuation-frame type checker, WHNF reducer, `is_def_eq`, and
//! pre-reduction taint/scope scanner (DESIGN.md §1.2, §1.5, K-ATK-5..10).
//!
//! Zero unbounded native/WASM recursion: every traversal runs on explicit heap
//! frame stacks bounded by `KernelBudget`.

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::env::{DeclKind, Env};
use crate::error::KernelError;
use crate::level::{level_eq, level_is_always_zero, Level};
use crate::taint::{Stratum, TaintEffect};
use crate::term::{push_pending, ConstId, RoleSlot, Term};

#[derive(Clone, Debug)]
pub struct LocalEntry {
    pub ty: Term,
    pub eff: TaintEffect,
    pub val: Option<Term>,
}

/// Pre-reduction full scan of `term`: checks all universe/effect scopes, rejects
/// any `[U]` (`E-READ-IMPORT`), rejects forward/unknown references, and joins all
/// referenced constant and embedded binder taint effects before any reduction occurs.
pub fn scan_term_taint_and_scope(
    env: &Env,
    term: &Term,
    caller_id: ConstId,
    level_params: u32,
    eff_params: u32,
    allow_self: Option<ConstId>,
    budget: &mut KernelBudget,
) -> Result<TaintEffect, KernelError> {
    let mut acc = TaintEffect::clean_s1();
    let mut stack: Vec<(&Term, u32)> = vec![(term, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Term::Sort(l) => {
                l.check_scope(level_params, budget)?;
            }
            Term::Var(_) => {}
            Term::Const(cid, lvls, effs) => {
                for l in lvls.iter() {
                    l.check_scope(level_params, budget)?;
                }
                for e in effs.iter() {
                    e.validate(eff_params)?;
                    e.forbid_reading_u()?;
                    acc = acc.join(e)?;
                }
                let decl = match env.get(*cid) {
                    Some(d) => d,
                    None => {
                        if Some(*cid) == allow_self {
                            return Err(KernelError::UnknownConst { id: *cid });
                        } else if *cid >= caller_id {
                            return Err(KernelError::ForwardConstRef {
                                caller: caller_id,
                                target: *cid,
                            });
                        } else {
                            return Err(KernelError::UnknownConst { id: *cid });
                        }
                    }
                };
                if lvls.len() != decl.level_params as usize {
                    return Err(KernelError::LevelArityMismatch {
                        expected: decl.level_params as usize,
                        got: lvls.len(),
                    });
                }
                if effs.len() != decl.eff_params as usize {
                    return Err(KernelError::EffArityMismatch {
                        expected: decl.eff_params as usize,
                        got: effs.len(),
                    });
                }
                let inst_eff = decl.declared_eff.subst_eff_vars(effs)?;
                inst_eff.forbid_reading_u()?;
                acc = acc.join(&inst_eff)?;
            }
            Term::Pi {
                dom_eff,
                latent_eff,
                dom,
                cod,
                ..
            } => {
                dom_eff.validate(eff_params)?;
                dom_eff.forbid_reading_u()?;
                latent_eff.validate(eff_params)?;
                latent_eff.forbid_reading_u()?;
                acc = acc.join(dom_eff)?;
                acc = acc.join(latent_eff)?;
                stack.push((cod, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Lam {
                dom_eff,
                capture_eff,
                dom,
                body,
                ..
            } => {
                dom_eff.validate(eff_params)?;
                dom_eff.forbid_reading_u()?;
                capture_eff.validate(eff_params)?;
                capture_eff.forbid_reading_u()?;
                acc = acc.join(dom_eff)?;
                acc = acc.join(capture_eff)?;
                stack.push((body, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::App(f, a) => {
                stack.push((a, depth + 1));
                stack.push((f, depth + 1));
            }
            Term::Let { dom, val, body } => {
                stack.push((body, depth + 1));
                stack.push((val, depth + 1));
                stack.push((dom, depth + 1));
            }
        }
    }
    Ok(acc)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum WhnfMode {
    Core,
    OneDelta,
    Full,
}

/// Iterative WHNF reduction (`beta`, `zeta`, `delta`, `iota`).
pub fn whnf_with_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, KernelError> {
    whnf_inner(env, ctx, term, 0, budget)
}

fn whnf_inner(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Term, KernelError> {
    budget.check_depth(depth)?;
    whnf_owned_mode(env, ctx, term.clone_budgeted(budget)?, depth, WhnfMode::Full, budget)
}

fn whnf_owned(
    env: &Env,
    ctx: &[LocalEntry],
    cur: Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Term, KernelError> {
    whnf_owned_mode(env, ctx, cur, depth, WhnfMode::Full, budget)
}

fn whnf_owned_mode(
    env: &Env,
    ctx: &[LocalEntry],
    mut cur: Term,
    depth: u32,
    mut mode: WhnfMode,
    budget: &mut KernelBudget,
) -> Result<Term, KernelError> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    let mut spine: Vec<Term> = Vec::new();

    loop {
        match cur {
            Term::App(f, a) => {
                budget.charge_traversal()?;
                push_pending(&mut spine, *a, budget)?;
                cur = *f;
            }
            Term::Let { val, body, .. } => {
                budget.charge_step()?;
                cur = body.subst_top_owned(&val, budget)?;
            }
            Term::Var(i) => {
                let idx = i as usize;
                if idx < ctx.len() {
                    let entry = &ctx[ctx.len() - 1 - idx];
                    if let Some(ref local_val) = entry.val {
                        budget.charge_step()?;
                        cur = local_val.shift(i + 1, 0, budget)?;
                        continue;
                    }
                }
                cur = Term::Var(i);
                break;
            }
            Term::Lam { body, .. } if !spine.is_empty() => {
                budget.charge_step()?;
                let arg = spine.pop().ok_or(KernelError::LimitDepth)?;
                cur = body.subst_top_owned(&arg, budget)?;
            }
            Term::Const(id, lvls, effs) => {
                if let Some(decl) = env.get(id) {
                    match &decl.kind {
                        DeclKind::Def {
                            val,
                            transparent: true,
                        } if mode != WhnfMode::Core => {
                            budget.charge_step()?;
                            cur = val.inst_levels_and_effs(&lvls, &effs, budget)?;
                            if mode == WhnfMode::OneDelta {
                                mode = WhnfMode::Core;
                            }
                            continue;
                        }
                        DeclKind::Recursor(rec_info) if spine.len() > rec_info.major_arg_pos => {
                            // `spine` stores arguments in reverse (top = first arg).
                            let major_rev_idx = spine.len() - 1 - rec_info.major_arg_pos;
                            let major_norm =
                                whnf_inner(env, ctx, &spine[major_rev_idx], depth + 1, budget)?;
                            let (mhead, margs) = major_norm.unfold_apps(budget)?;
                            if let Term::Const(ctor_id, _, _) = mhead {
                                if let Some(ctor_decl) = env.get(*ctor_id) {
                                    if let DeclKind::Ctor(cinfo) = &ctor_decl.kind {
                                        if cinfo.ind_id == rec_info.ind_id
                                            && margs.len()
                                                == (cinfo.num_params + cinfo.num_fields) as usize
                                        {
                                            budget.charge_step()?;
                                            // Extract recursor prefix args in forward order:
                                            // `params`, `motive`, `minors`
                                            let prefix_len = (rec_info.num_params as usize)
                                                + 1
                                                + (rec_info.num_minors as usize);
                                            let total_consumed = rec_info.major_arg_pos + 1;
                                            let mut consumed: Vec<Term> =
                                                Vec::with_capacity(total_consumed);
                                            for _ in 0..total_consumed {
                                                consumed.push(
                                                    spine.pop().ok_or(KernelError::LimitDepth)?,
                                                );
                                            }
                                            let minor_pos = (rec_info.num_params as usize)
                                                + 1
                                                + (cinfo.ctor_idx as usize);
                                            let minor = consumed[minor_pos].clone_budgeted(budget)?;

                                            let mut call_args: Vec<Term> = Vec::with_capacity(
                                                (cinfo.num_fields as usize)
                                                    + cinfo.rec_fields.len(),
                                            );
                                            let field_slice = &margs[(cinfo.num_params as usize)..];
                                            for fa in field_slice {
                                                call_args.push((*fa).clone_budgeted(budget)?);
                                            }

                                            // Build recursive IH callback for each recursive field (handles Acc.rec!).
                                            let rec_prefix = &consumed[..prefix_len];
                                            for rf in &cinfo.rec_fields {
                                                let ih_term = build_rec_ih_callback(
                                                    id,
                                                    &lvls,
                                                    &effs,
                                                    &decl.declared_eff,
                                                    rec_prefix,
                                                    &margs,
                                                    cinfo.num_params,
                                                    rf,
                                                    budget,
                                                )?;
                                                call_args.push(ih_term);
                                            }

                                            // Push `call_args` onto remaining trailing `spine` in reverse.
                                            for a in call_args.into_iter().rev() {
                                                spine.push(a);
                                            }
                                            cur = minor;
                                            continue;
                                        }
                                    }
                                }
                            }
                            cur = Term::Const(id, lvls, effs);
                            break;
                        }
                        _ => {
                            cur = Term::Const(id, lvls, effs);
                            break;
                        }
                    }
                } else {
                    cur = Term::Const(id, lvls, effs);
                    break;
                }
            }
            other => {
                cur = other;
                break;
            }
        }
    }

    spine.reverse();
    Term::mk_apps(cur, spine, budget)
}

/// Construct `fun (y_0 : B_0) ... (y_{bc-1} : B_{bc-1}) => I.rec params motive minors target_indices (field_r y_0 ... y_{bc-1})`.
#[allow(clippy::too_many_arguments)]
fn build_rec_ih_callback(
    rec_id: ConstId,
    rec_lvls: &[Level],
    rec_effs: &[TaintEffect],
    declared_eff: &TaintEffect,
    rec_prefix: &[Term],
    ctor_args: &[&Term],
    num_params: u32,
    rf: &crate::env::RecFieldInfo,
    budget: &mut KernelBudget,
) -> Result<Term, KernelError> {
    let bc = rf.binder_count;
    // Substitute `[params, fields[0..rf.field_idx]]` into a term written in
    // `[params, fields[0..rf.field_idx], inner_binders[0..k]]` (where `k` inner binders are kept free).
    let subst_prefix = |t: &Term, kept_inner: u32, budget: &mut KernelBudget| -> Result<Term, KernelError> {
        // Total bound prefix entries to substitute: `num_params + rf.field_idx`.
        // In `t`, `Var(kept_inner + 0)` is the LAST field before `rf.field_idx`, ...,
        // `Var(kept_inner + rf.field_idx + num_params - 1)` is `param_0`.
        let sub_count = (num_params + rf.field_idx) as usize;
        t.inst_levels_and_effs(rec_lvls, rec_effs, budget)?.rewrite_vars(kept_inner, budget, &|index, depth, budget| {
            if index < depth {
                return Ok(Term::Var(index));
            }
            let rel = (index - depth) as usize;
            if rel < sub_count {
                ctor_args[sub_count - 1 - rel].shift(depth, 0, budget)
            } else {
                Ok(Term::Var(index - sub_count as u32))
            }
        })
    };

    let mut rec_args = Vec::with_capacity(rec_prefix.len() + rf.target_indices.len() + 1);
    for pa in rec_prefix {
        rec_args.push(pa.shift(bc, 0, budget)?);
    }
    for tidx in &rf.target_indices {
        let inst_idx = subst_prefix(tidx, bc, budget)?;
        rec_args.push(inst_idx);
    }
    let field_val = ctor_args[(num_params + rf.field_idx) as usize].shift(bc, 0, budget)?;
    let mut f_args = Vec::with_capacity(bc as usize);
    for b in 0..bc {
        f_args.push(Term::Var(bc - 1 - b));
    }
    let major = Term::mk_apps(field_val, f_args, budget)?;
    rec_args.push(major);

    let mut body = Term::mk_apps(
        Term::const_with(rec_id, rec_lvls.to_vec(), rec_effs.to_vec()),
        rec_args,
        budget,
    )?;

    let mut captures = declared_eff.subst_eff_vars(rec_effs)?;
    for eff in rec_effs { captures = captures.join(eff)?; }
    for (b_idx, (role, dom_eff, latent_eff, dom)) in rf.binders.iter().enumerate().rev() {
        let inst_dom = subst_prefix(dom, b_idx as u32, budget)?;
        let domain = dom_eff.subst_eff_vars(rec_effs)?;
        captures = captures.join(&domain)?.join(&latent_eff.subst_eff_vars(rec_effs)?)?;
        body = Term::Lam {
            role: *role,
            dom_eff: domain,
            capture_eff: captures.clone(),
            dom: Box::new(inst_dom),
            body: Box::new(body),
        };
    }

    Ok(body)
}

/// Iterative definitional equality check (`beta, zeta, delta, iota, eta` + directional
/// proof irrelevance ONLY after common `Prop` type is established).
pub fn is_def_eq_with_ctx(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    a: &Term,
    b: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    is_def_eq_inner(env, ctx, a, b, 0, budget)
}

/// Reflexivity for structurally matching applications and binders with equal effects
/// (`RoleSlot` erased). This avoids unfolding common definitions on identical arguments.
fn same_application(
    mut a: &Term,
    mut b: &Term,
    mut depth: u32,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    let mut siblings = Vec::new();
    loop {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match (a, b) {
            (Term::Var(i), Term::Var(j)) if i == j => {}
            (Term::Sort(i), Term::Sort(j)) if level_eq(i, j, budget)? => {}
            (Term::Const(i, x, p), Term::Const(j, y, q))
                if i == j && p == q && x.len() == y.len() =>
            {
                for (l, r) in x.iter().zip(y.iter()) {
                    if !level_eq(l, r, budget)? {
                        return Ok(false);
                    }
                }
            }
            (Term::App(f, x), Term::App(g, y)) => {
                push_pending(&mut siblings, (x.as_ref(), y.as_ref(), depth + 1), budget)?;
                (a, b, depth) = (f, g, depth + 1);
                continue;
            }
            (
                Term::Pi {
                    dom_eff: de1,
                    latent_eff: le1,
                    dom: d1,
                    cod: c1,
                    ..
                },
                Term::Pi {
                    dom_eff: de2,
                    latent_eff: le2,
                    dom: d2,
                    cod: c2,
                    ..
                },
            )
            | (
                Term::Lam {
                    dom_eff: de1,
                    capture_eff: le1,
                    dom: d1,
                    body: c1,
                    ..
                },
                Term::Lam {
                    dom_eff: de2,
                    capture_eff: le2,
                    dom: d2,
                    body: c2,
                    ..
                },
            ) if de1 == de2 && le1 == le2 => {
                push_pending(&mut siblings, (c1.as_ref(), c2.as_ref(), depth + 1), budget)?;
                (a, b, depth) = (d1, d2, depth + 1);
                continue;
            }
            _ => return Ok(false),
        }
        match siblings.pop() {
            Some(next) => (a, b, depth) = next,
            None => return Ok(true),
        }
    }
}

fn levels_all_eq(
    l1: &[Level],
    l2: &[Level],
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    if l1.len() != l2.len() {
        return Ok(false);
    }
    for (la, lb) in l1.iter().zip(l2.iter()) {
        if !level_eq(la, lb, budget)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_limit_error(e: &KernelError) -> bool {
    matches!(
        e,
        KernelError::LimitSteps
            | KernelError::LimitLevelBranch
            | KernelError::LimitTraversal
            | KernelError::LimitMemoryBudget
            | KernelError::LimitDepth
            | KernelError::LevelOverflow
    )
}

fn try_proof_irrelevance(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    n1: &Term,
    n2: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    let ty1 = match infer_type_inner(env, ctx, n1, depth + 1, budget) {
        Ok((t, _)) => t,
        Err(e) if is_limit_error(&e) => return Err(e),
        Err(_) => return Ok(false),
    };
    let ty2 = match infer_type_inner(env, ctx, n2, depth + 1, budget) {
        Ok((t, _)) => t,
        Err(e) if is_limit_error(&e) => return Err(e),
        Err(_) => return Ok(false),
    };
    let sort_lvl = match check_term_is_sort_inner(env, ctx, &ty1, depth + 1, budget) {
        Ok(l) => l,
        Err(e) if is_limit_error(&e) => return Err(e),
        Err(_) => return Ok(false),
    };
    if level_is_always_zero(&sort_lvl, budget)?
        && is_def_eq_inner(env, ctx, &ty1, &ty2, depth + 1, budget)?
    {
        Ok(true)
    } else {
        Ok(false)
    }
}

fn head_ty_can_return_prop(env: &Env, ty: &Term, arg_count: usize) -> bool {
    let mut cur = ty;
    for _ in 0..arg_count {
        if let Term::Pi { cod, .. } = cur {
            cur = cod;
        } else {
            return true;
        }
    }
    while let Term::App(f, _) = cur {
        cur = f;
    }
    match cur {
        Term::Sort(_) => false,
        Term::Const(cid, _, _) => {
            if let Some(decl) = env.get(*cid) {
                if let DeclKind::Inductive(info) = &decl.kind {
                    return !matches!(info.result_level, Level::Succ(_));
                }
            }
            true
        }
        _ => true,
    }
}

struct AppHeadInfo<'a> {
    head: &'a Term,
    arg_count: usize,
    transparent_def: Option<ConstId>,
    is_prop_ctor_or_thm: bool,
    maybe_prop: bool,
}

fn app_head_info<'a>(
    env: &Env,
    mut term: &'a Term,
    budget: &mut KernelBudget,
) -> Result<AppHeadInfo<'a>, KernelError> {
    let mut arg_count = 0usize;
    let mut depth = 0u32;
    while let Term::App(f, _) = term {
        depth += 1;
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        arg_count += 1;
        term = f;
    }
    let (transparent_def, is_prop_ctor_or_thm, maybe_prop) = match term {
        Term::Const(id, _, _) => match env.get(*id) {
            Some(decl) => match &decl.kind {
                DeclKind::Def { transparent, .. } => (
                    if *transparent { Some(*id) } else { None },
                    false,
                    head_ty_can_return_prop(env, &decl.ty, arg_count),
                ),
                DeclKind::Thm { .. } => (None, true, true),
                DeclKind::Ctor(cinfo) => {
                    let can_be_prop = env
                        .get(cinfo.ind_id)
                        .is_none_or(|ind_decl| match &ind_decl.kind {
                            DeclKind::Inductive(info) => {
                                !matches!(info.result_level, Level::Succ(_))
                            }
                            _ => true,
                        });
                    (None, can_be_prop, can_be_prop)
                }
                DeclKind::Recursor(_) => (None, false, true),
                DeclKind::Inductive(_) => (None, false, false),
            },
            None => (None, false, false),
        },
        Term::Sort(_) | Term::Pi { .. } => (None, false, false),
        Term::Var(_) | Term::Lam { .. } | Term::App(..) | Term::Let { .. } => (None, false, true),
    };
    Ok(AppHeadInfo {
        head: term,
        arg_count,
        transparent_def,
        is_prop_ctor_or_thm,
        maybe_prop,
    })
}

fn heads_compatible(
    h1: &Term,
    h2: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    match (h1, h2) {
        (Term::Var(i), Term::Var(j)) => Ok(i == j),
        (Term::Sort(l1), Term::Sort(l2)) => level_eq(l1, l2, budget),
        (Term::Const(c1, l1, e1), Term::Const(c2, l2, e2)) => {
            Ok(c1 == c2 && e1 == e2 && levels_all_eq(l1, l2, budget)?)
        }
        _ => Ok(false),
    }
}

fn is_def_eq_inner(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    a: &Term,
    b: &Term,
    base_depth: u32,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    if same_application(a, b, base_depth, budget)? {
        return Ok(true);
    }
    enum EqFrame {
        Check(Term, Term, u32),
        PushCtx(LocalEntry),
        PopCtx,
        OrElseDelta {
            t1: Term,
            t2: Term,
            depth: u32,
            saved_ctx_len: usize,
            saved_ctx_epoch: u64,
        },
        MarkFailOnBacktrack {
            ctx_epoch: u64,
            t1: Term,
            t2: Term,
        },
    }
    let saved_len = ctx.len();
    let result = (|| {
        let mut stack: Vec<EqFrame> = vec![EqFrame::Check(
            a.clone_budgeted(budget)?,
            b.clone_budgeted(budget)?,
            base_depth,
        )];
        let mut ctx_epoch: u64 = 0;
        let mut next_epoch: u64 = 0;
        let mut epoch_stack: Vec<u64> = Vec::new();
        const MAX_FAILED_CACHE: usize = 128;
        let mut failed_cache: Vec<(u64, Term, Term)> = Vec::new();
        let mut failed_cursor: usize = 0;

        let backtrack = |ctx: &mut Vec<LocalEntry>,
                         stack: &mut Vec<EqFrame>,
                         epoch_stack: &mut Vec<u64>,
                         ctx_epoch: &mut u64,
                         failed_cache: &mut Vec<(u64, Term, Term)>,
                         failed_cursor: &mut usize,
                         budget: &mut KernelBudget|
         -> Result<bool, KernelError> {
            while let Some(f) = stack.pop() {
                match f {
                    EqFrame::MarkFailOnBacktrack {
                        ctx_epoch: ep,
                        t1,
                        t2,
                    } => {
                        if failed_cache.len() < MAX_FAILED_CACHE {
                            failed_cache.push((ep, t1, t2));
                        } else {
                            failed_cache[*failed_cursor] = (ep, t1, t2);
                            *failed_cursor = (*failed_cursor + 1) % MAX_FAILED_CACHE;
                        }
                    }
                    EqFrame::OrElseDelta {
                        t1,
                        t2,
                        depth,
                        saved_ctx_len,
                        saved_ctx_epoch,
                    } => {
                        ctx.truncate(saved_ctx_len);
                        epoch_stack.truncate(saved_ctx_len - saved_len);
                        *ctx_epoch = saved_ctx_epoch;
                        let mf1 = t1.clone_budgeted(budget)?;
                        let mf2 = t2.clone_budgeted(budget)?;
                        let u1 = whnf_owned_mode(env, ctx, t1, depth, WhnfMode::OneDelta, budget)?;
                        let u2 = whnf_owned_mode(env, ctx, t2, depth, WhnfMode::OneDelta, budget)?;
                        push_pending(
                            stack,
                            EqFrame::MarkFailOnBacktrack {
                                ctx_epoch: saved_ctx_epoch,
                                t1: mf1,
                                t2: mf2,
                            },
                            budget,
                        )?;
                        push_pending(stack, EqFrame::Check(u1, u2, depth), budget)?;
                        return Ok(true);
                    }
                    _ => {}
                }
            }
            Ok(false)
        };

        'frame_loop: while let Some(frame) = stack.pop() {
            match frame {
                EqFrame::PushCtx(entry) => {
                    ctx.push(entry);
                    epoch_stack.push(ctx_epoch);
                    next_epoch += 1;
                    ctx_epoch = next_epoch;
                }
                EqFrame::PopCtx => {
                    ctx.pop();
                    ctx_epoch = epoch_stack.pop().unwrap_or(0);
                }
                EqFrame::OrElseDelta { .. } | EqFrame::MarkFailOnBacktrack { .. } => {
                    // Speculative or fallback check succeeded; discard.
                }
                EqFrame::Check(t1, t2, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_step()?;

                    if same_application(&t1, &t2, depth, budget)? {
                        continue;
                    }
                    // Distinct sorts cannot become equal by reduction.
                    if matches!((&t1, &t2), (Term::Sort(_), Term::Sort(_))) {
                        if backtrack(
                            ctx,
                            &mut stack,
                            &mut epoch_stack,
                            &mut ctx_epoch,
                            &mut failed_cache,
                            &mut failed_cursor,
                            budget,
                        )? {
                            continue;
                        }
                        return Ok(false);
                    }

                    let mut n1 = whnf_owned_mode(env, ctx, t1, depth, WhnfMode::Core, budget)?;
                    let mut n2 = whnf_owned_mode(env, ctx, t2, depth, WhnfMode::Core, budget)?;

                    if !failed_cache.is_empty() {
                        let mut cache_hit = false;
                        for (ep, f1, f2) in failed_cache.iter() {
                            if *ep == ctx_epoch
                                && crate::term::term_head_matches(f1, &n1)
                                && crate::term::term_head_matches(f2, &n2)
                                && crate::term::term_structurally_eq(f1, &n1, budget)?
                                && crate::term::term_structurally_eq(f2, &n2, budget)?
                            {
                                cache_hit = true;
                                break;
                            }
                        }
                        if cache_hit {
                            if backtrack(
                                ctx,
                                &mut stack,
                                &mut epoch_stack,
                                &mut ctx_epoch,
                                &mut failed_cache,
                                &mut failed_cursor,
                                budget,
                            )? {
                                continue;
                            }
                            return Ok(false);
                        }
                    }

                    if same_application(&n1, &n2, depth, budget)? {
                        continue;
                    }

                    match (n1, n2) {
                        (Term::Sort(l1), Term::Sort(l2)) => {
                            if level_eq(&l1, &l2, budget)? {
                                continue;
                            }
                            if backtrack(
                                ctx,
                                &mut stack,
                                &mut epoch_stack,
                                &mut ctx_epoch,
                                &mut failed_cache,
                                &mut failed_cursor,
                                budget,
                            )? {
                                continue;
                            }
                            return Ok(false);
                        }
                        (Term::Var(i), Term::Var(j)) if i == j => {
                            continue;
                        }
                        (Term::Const(c1, l1, e1), Term::Const(c2, l2, e2))
                            if c1 == c2 && e1 == e2 && levels_all_eq(&l1, &l2, budget)? =>
                        {
                            continue;
                        }
                        (
                            Term::Pi {
                                dom_eff: de1,
                                latent_eff: le1,
                                dom: d1,
                                cod: c1,
                                ..
                            },
                            Term::Pi {
                                dom_eff: de2,
                                latent_eff: le2,
                                dom: d2,
                                cod: c2,
                                ..
                            },
                        )
                        | (
                            Term::Lam {
                                dom_eff: de1,
                                capture_eff: le1,
                                dom: d1,
                                body: c1,
                                ..
                            },
                            Term::Lam {
                                dom_eff: de2,
                                capture_eff: le2,
                                dom: d2,
                                body: c2,
                                ..
                            },
                        ) => {
                            if de1 != de2 || le1 != le2 {
                                if backtrack(
                                    ctx,
                                    &mut stack,
                                    &mut epoch_stack,
                                    &mut ctx_epoch,
                                    &mut failed_cache,
                                    &mut failed_cursor,
                                    budget,
                                )? {
                                    continue;
                                }
                                return Ok(false);
                            }
                            let d1_ctx = d1.clone_budgeted(budget)?;
                            push_pending(&mut stack, EqFrame::PopCtx, budget)?;
                            push_pending(&mut stack, EqFrame::Check(*c1, *c2, depth + 1), budget)?;
                            push_pending(
                                &mut stack,
                                EqFrame::PushCtx(LocalEntry {
                                    ty: d1_ctx,
                                    eff: de1,
                                    val: None,
                                }),
                                budget,
                            )?;
                            push_pending(&mut stack, EqFrame::Check(*d1, *d2, depth + 1), budget)?;
                            continue;
                        }
                        (
                            Term::Lam {
                                dom_eff,
                                capture_eff,
                                dom,
                                body,
                                ..
                            },
                            other,
                        ) => {
                            let (other_ty, _) = infer_type_inner(env, ctx, &other, depth + 1, budget)?;
                            let other_ty = whnf_owned(env, ctx, other_ty, depth + 1, budget)?;
                            let Term::Pi {
                                dom_eff: de,
                                latent_eff: le,
                                dom: other_dom,
                                ..
                            } = other_ty
                            else {
                                if backtrack(
                                    ctx,
                                    &mut stack,
                                    &mut epoch_stack,
                                    &mut ctx_epoch,
                                    &mut failed_cache,
                                    &mut failed_cursor,
                                    budget,
                                )? {
                                    continue;
                                }
                                return Ok(false);
                            };
                            if de != dom_eff
                                || le != capture_eff
                                || !is_def_eq_inner(env, ctx, &dom, &other_dom, depth + 1, budget)?
                            {
                                if backtrack(
                                    ctx,
                                    &mut stack,
                                    &mut epoch_stack,
                                    &mut ctx_epoch,
                                    &mut failed_cache,
                                    &mut failed_cursor,
                                    budget,
                                )? {
                                    continue;
                                }
                                return Ok(false);
                            }
                            let applied = Term::app(other.shift(1, 0, budget)?, Term::Var(0));
                            push_pending(&mut stack, EqFrame::PopCtx, budget)?;
                            push_pending(
                                &mut stack,
                                EqFrame::Check(*body, applied, depth + 1),
                                budget,
                            )?;
                            push_pending(
                                &mut stack,
                                EqFrame::PushCtx(LocalEntry {
                                    ty: *dom,
                                    eff: dom_eff,
                                    val: None,
                                }),
                                budget,
                            )?;
                            continue;
                        }
                        (
                            other,
                            Term::Lam {
                                dom_eff,
                                capture_eff,
                                dom,
                                body,
                                ..
                            },
                        ) => {
                            let (other_ty, _) = infer_type_inner(env, ctx, &other, depth + 1, budget)?;
                            let other_ty = whnf_owned(env, ctx, other_ty, depth + 1, budget)?;
                            let Term::Pi {
                                dom_eff: de,
                                latent_eff: le,
                                dom: other_dom,
                                ..
                            } = other_ty
                            else {
                                if backtrack(
                                    ctx,
                                    &mut stack,
                                    &mut epoch_stack,
                                    &mut ctx_epoch,
                                    &mut failed_cache,
                                    &mut failed_cursor,
                                    budget,
                                )? {
                                    continue;
                                }
                                return Ok(false);
                            };
                            if de != dom_eff
                                || le != capture_eff
                                || !is_def_eq_inner(env, ctx, &dom, &other_dom, depth + 1, budget)?
                            {
                                if backtrack(
                                    ctx,
                                    &mut stack,
                                    &mut epoch_stack,
                                    &mut ctx_epoch,
                                    &mut failed_cache,
                                    &mut failed_cursor,
                                    budget,
                                )? {
                                    continue;
                                }
                                return Ok(false);
                            }
                            let applied = Term::app(other.shift(1, 0, budget)?, Term::Var(0));
                            push_pending(&mut stack, EqFrame::PopCtx, budget)?;
                            push_pending(
                                &mut stack,
                                EqFrame::Check(applied, *body, depth + 1),
                                budget,
                            )?;
                            push_pending(
                                &mut stack,
                                EqFrame::PushCtx(LocalEntry {
                                    ty: *dom,
                                    eff: dom_eff,
                                    val: None,
                                }),
                                budget,
                            )?;
                            continue;
                        }
                        (left, right) => {
                            n1 = left;
                            n2 = right;
                        }
                    }

                    let info1 = app_head_info(env, &n1, budget)?;
                    let info2 = app_head_info(env, &n2, budget)?;

                    let ran_early_pi = info1.is_prop_ctor_or_thm || info2.is_prop_ctor_or_thm;
                    if ran_early_pi && try_proof_irrelevance(env, ctx, &n1, &n2, depth, budget)? {
                        continue 'frame_loop;
                    }

                    // Lazy same-head delta: try argument congruence first with OrElseDelta fallback.
                    if let (Some(id1), Some(id2)) = (info1.transparent_def, info2.transparent_def)
                    {
                        if id1 == id2
                            && info1.arg_count == info2.arg_count
                            && info1.arg_count > 0
                            && heads_compatible(info1.head, info2.head, budget)?
                        {
                            let fallback_t1 = n1.clone_budgeted(budget)?;
                            let fallback_t2 = n2.clone_budgeted(budget)?;
                            push_pending(
                                &mut stack,
                                EqFrame::OrElseDelta {
                                    t1: fallback_t1,
                                    t2: fallback_t2,
                                    depth,
                                    saved_ctx_len: ctx.len(),
                                    saved_ctx_epoch: ctx_epoch,
                                },
                                budget,
                            )?;
                            let (_h1, rev_a1) = n1.unfold_apps_owned(budget)?;
                            let (_h2, rev_a2) = n2.unfold_apps_owned(budget)?;
                            for (x, y) in rev_a1.into_iter().zip(rev_a2.into_iter()) {
                                push_pending(&mut stack, EqFrame::Check(x, y, depth + 1), budget)?;
                            }
                            continue 'frame_loop;
                        }
                    }

                    // Non-delta App congruence (check PI before committing irreversibly).
                    if matches!((&n1, &n2), (Term::App(..), Term::App(..)))
                        && info1.transparent_def.is_none()
                        && info2.transparent_def.is_none()
                    {
                        if !ran_early_pi
                            && info1.maybe_prop
                            && info2.maybe_prop
                            && try_proof_irrelevance(env, ctx, &n1, &n2, depth, budget)?
                        {
                            continue 'frame_loop;
                        }
                        if info1.arg_count == info2.arg_count
                            && heads_compatible(info1.head, info2.head, budget)?
                        {
                            let (_h1, rev_a1) = n1.unfold_apps_owned(budget)?;
                            let (_h2, rev_a2) = n2.unfold_apps_owned(budget)?;
                            for (x, y) in rev_a1.into_iter().zip(rev_a2.into_iter()) {
                                push_pending(&mut stack, EqFrame::Check(x, y, depth + 1), budget)?;
                            }
                            continue 'frame_loop;
                        }
                        if backtrack(
                            ctx,
                            &mut stack,
                            &mut epoch_stack,
                            &mut ctx_epoch,
                            &mut failed_cache,
                            &mut failed_cursor,
                            budget,
                        )? {
                            continue 'frame_loop;
                        }
                        return Ok(false);
                    }

                    // Delta step on higher/transparent Def head.
                    match (info1.transparent_def, info2.transparent_def) {
                        (Some(id1), Some(id2)) => {
                            if id1 > id2 {
                                n1 = whnf_owned_mode(env, ctx, n1, depth, WhnfMode::OneDelta, budget)?;
                            } else if id2 > id1 {
                                n2 = whnf_owned_mode(env, ctx, n2, depth, WhnfMode::OneDelta, budget)?;
                            } else {
                                n1 = whnf_owned_mode(env, ctx, n1, depth, WhnfMode::OneDelta, budget)?;
                                n2 = whnf_owned_mode(env, ctx, n2, depth, WhnfMode::OneDelta, budget)?;
                            }
                            push_pending(&mut stack, EqFrame::Check(n1, n2, depth), budget)?;
                            continue 'frame_loop;
                        }
                        (Some(_), None) => {
                            n1 = whnf_owned_mode(env, ctx, n1, depth, WhnfMode::OneDelta, budget)?;
                            push_pending(&mut stack, EqFrame::Check(n1, n2, depth), budget)?;
                            continue 'frame_loop;
                        }
                        (None, Some(_)) => {
                            n2 = whnf_owned_mode(env, ctx, n2, depth, WhnfMode::OneDelta, budget)?;
                            push_pending(&mut stack, EqFrame::Check(n1, n2, depth), budget)?;
                            continue 'frame_loop;
                        }
                        (None, None) => {}
                    }

                    if !ran_early_pi
                        && info1.maybe_prop
                        && info2.maybe_prop
                        && try_proof_irrelevance(env, ctx, &n1, &n2, depth, budget)?
                    {
                        continue 'frame_loop;
                    }
                    if backtrack(
                        ctx,
                        &mut stack,
                        &mut epoch_stack,
                        &mut ctx_epoch,
                        &mut failed_cache,
                        &mut failed_cursor,
                        budget,
                    )? {
                        continue 'frame_loop;
                    }
                    return Ok(false);
                }
            }
        }

        Ok(true)
    })();
    ctx.truncate(saved_len);
    result
}

/// Check that `term` has type `Sort(l)` and return `l`.
pub fn check_term_is_sort(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Level, KernelError> {
    check_term_is_sort_inner(env, ctx, term, 0, budget)
}

fn check_term_is_sort_inner(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    term: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Level, KernelError> {
    let (ty, _) = infer_type_inner(env, ctx, term, depth, budget)?;
    let norm = whnf_owned(env, ctx, ty, depth, budget)?;
    match norm {
        Term::Sort(l) => Ok(l),
        _ => Err(KernelError::NotASort),
    }
}

/// Iterative continuation-frame type & taint inference.
pub fn infer_type_with_ctx(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<(Term, TaintEffect), KernelError> {
    infer_type_inner(env, ctx, term, 0, budget)
}

fn infer_type_inner(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    root: &Term,
    base_depth: u32,
    budget: &mut KernelBudget,
) -> Result<(Term, TaintEffect), KernelError> {
    enum Frame<'a> {
        Visit(&'a Term, u32),
        AfterPiDom {
            dom: &'a Term,
            cod: &'a Term,
            dom_eff: &'a TaintEffect,
            latent_eff: &'a TaintEffect,
            depth: u32,
        },
        FinishPi {
            dom_eff: &'a TaintEffect,
            latent_eff: &'a TaintEffect,
            depth: u32,
        },
        AfterLamDom {
            role: RoleSlot,
            dom: &'a Term,
            body: &'a Term,
            dom_eff: &'a TaintEffect,
            capture_eff: &'a TaintEffect,
            depth: u32,
        },
        FinishLam {
            role: RoleSlot,
            dom_eff: &'a TaintEffect,
            capture_eff: &'a TaintEffect,
            outer_capture_eff: TaintEffect,
        },
        FinishApp {
            arg: &'a Term,
            depth: u32,
        },
        AfterLetDom {
            dom: &'a Term,
            val: &'a Term,
            body: &'a Term,
            depth: u32,
        },
        AfterLetVal {
            dom: &'a Term,
            val: &'a Term,
            body: &'a Term,
            depth: u32,
        },
        FinishLet {
            val: &'a Term,
        },
    }

    let saved_len = ctx.len();
    let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(root, base_depth)];
    let mut results: Vec<(Term, TaintEffect)> = Vec::new();

    let run = (|| -> Result<(Term, TaintEffect), KernelError> {
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_step()?;
                    match node {
                        Term::Sort(l) => {
                            results.push((Term::Sort(Level::succ(l.clone())), TaintEffect::clean_s1()));
                        }
                        Term::Var(i) => {
                            let idx = *i as usize;
                            if idx >= ctx.len() {
                                return Err(KernelError::UnboundVar {
                                    index: *i,
                                    ctx_len: ctx.len(),
                                });
                            }
                            let entry = &ctx[ctx.len() - 1 - idx];
                            let shifted_ty = entry.ty.shift(*i + 1, 0, budget)?;
                            results.push((shifted_ty, entry.eff.clone()));
                        }
                        Term::Const(cid, lvls, effs) => {
                            let decl = env
                                .get(*cid)
                                .ok_or(KernelError::UnknownConst { id: *cid })?;
                            if lvls.len() != decl.level_params as usize {
                                return Err(KernelError::LevelArityMismatch {
                                    expected: decl.level_params as usize,
                                    got: lvls.len(),
                                });
                            }
                            if effs.len() != decl.eff_params as usize {
                                return Err(KernelError::EffArityMismatch {
                                    expected: decl.eff_params as usize,
                                    got: effs.len(),
                                });
                            }
                            let mut eff = decl.declared_eff.subst_eff_vars(effs)?;
                            for e in effs.iter() {
                                e.forbid_reading_u()?;
                                eff = eff.join(e)?;
                            }
                            eff.forbid_reading_u()?;
                            let inst_ty = decl.ty.inst_levels_and_effs(lvls, effs, budget)?;
                            results.push((inst_ty, eff));
                        }
                        Term::Pi {
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                            ..
                        } => {
                            dom_eff.forbid_reading_u()?;
                            latent_eff.forbid_reading_u()?;
                            stack.push(Frame::AfterPiDom {
                                dom,
                                cod,
                                dom_eff,
                                latent_eff,
                                depth,
                            });
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::Lam {
                            role,
                            dom_eff,
                            capture_eff,
                            dom,
                            body,
                        } => {
                            dom_eff.forbid_reading_u()?;
                            capture_eff.forbid_reading_u()?;
                            stack.push(Frame::AfterLamDom {
                                role: *role,
                                dom,
                                body,
                                dom_eff,
                                capture_eff,
                                depth,
                            });
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::App(f, a) => {
                            stack.push(Frame::FinishApp { arg: a, depth });
                            stack.push(Frame::Visit(a, depth + 1));
                            stack.push(Frame::Visit(f, depth + 1));
                        }
                        Term::Let { dom, val, body } => {
                            stack.push(Frame::AfterLetDom {
                                dom,
                                val,
                                body,
                                depth,
                            });
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                    }
                }
                Frame::AfterPiDom {
                    dom,
                    cod,
                    dom_eff,
                    latent_eff,
                    depth,
                } => {
                    let (dom_sort_ty, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    let norm_dom = whnf_owned(env, ctx, dom_sort_ty, depth, budget)?;
                    let Term::Sort(u1) = norm_dom else {
                        return Err(KernelError::NotASort);
                    };
                    results.push((Term::Sort(u1), dom_infer_eff));
                    ctx.push(LocalEntry {
                        ty: dom.clone_budgeted(budget)?,
                        eff: dom_eff.clone(),
                        val: None,
                    });
                    stack.push(Frame::FinishPi {
                        dom_eff,
                        latent_eff,
                        depth,
                    });
                    stack.push(Frame::Visit(cod, depth + 1));
                }
                Frame::FinishPi {
                    dom_eff,
                    latent_eff,
                    depth,
                } => {
                    let (cod_sort_ty, cod_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    let norm_cod = whnf_owned(env, ctx, cod_sort_ty, depth, budget)?;
                    ctx.pop();
                    let Term::Sort(u2) = norm_cod else {
                        return Err(KernelError::NotASort);
                    };
                    let (dom_sort_wrapped, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    let Term::Sort(u1) = dom_sort_wrapped else {
                        return Err(KernelError::NotASort);
                    };
                    let mut eff = dom_infer_eff.join(&cod_infer_eff)?;
                    eff = eff.join(dom_eff)?;
                    eff = eff.join(latent_eff)?;
                    results.push((Term::Sort(Level::imax(u1, u2)), eff));
                }
                Frame::AfterLamDom {
                    role,
                    dom,
                    body,
                    dom_eff,
                    capture_eff,
                    depth,
                } => {
                    let (dom_sort_ty, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    let norm_dom = whnf_owned(env, ctx, dom_sort_ty, depth, budget)?;
                    if !matches!(norm_dom, Term::Sort(_)) {
                        return Err(KernelError::NotASort);
                    }
                    // Compute exact outer variable capture taint BEFORE entering body (K-ATK-5).
                    let body_fvs = body.collect_free_vars(budget)?;
                    let mut outer_capture_eff = TaintEffect::clean_s1();
                    for fv in body_fvs {
                        if fv >= 1 {
                            let outer_idx = (fv - 1) as usize;
                            if outer_idx < ctx.len() {
                                let outer_entry = &ctx[ctx.len() - 1 - outer_idx];
                                outer_capture_eff = outer_capture_eff.join(&outer_entry.eff)?;
                            }
                        }
                    }
                    results.push((Term::prop(), dom_infer_eff));
                    ctx.push(LocalEntry {
                        ty: dom.clone_budgeted(budget)?,
                        eff: dom_eff.clone(),
                        val: None,
                    });
                    stack.push(Frame::FinishLam {
                        role,
                        dom_eff,
                        capture_eff,
                        outer_capture_eff,
                    });
                    stack.push(Frame::Visit(body, depth + 1));
                }
                Frame::FinishLam {
                    role,
                    dom_eff,
                    capture_eff,
                    outer_capture_eff,
                } => {
                    let (body_ty, body_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    let local_entry = ctx.pop().ok_or(KernelError::LimitDepth)?;
                    let (_placeholder, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    // Sound closure capture enforcement (K-ATK-5):
                    // BOTH outer captured variable effects AND body inference effect MUST be <= capture_eff!
                    if !outer_capture_eff.le_taint(capture_eff) || !body_eff.le_taint(capture_eff) {
                        return Err(KernelError::CaptureEffMismatch);
                    }
                    let lam_eff = dom_infer_eff.join(dom_eff)?.join(capture_eff)?;
                    let pi_ty = Term::Pi {
                        role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: capture_eff.clone(),
                        dom: Box::new(local_entry.ty),
                        cod: Box::new(body_ty),
                    };
                    results.push((pi_ty, lam_eff));
                }
                Frame::FinishApp { arg, depth } => {
                    let (arg_ty, arg_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    let (fn_ty, fn_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    let norm_fn = whnf_owned(env, ctx, fn_ty, depth, budget)?;
                    let Term::Pi {
                        dom_eff,
                        latent_eff,
                        dom,
                        cod,
                        ..
                    } = norm_fn
                    else {
                        return Err(KernelError::NotAFunction);
                    };
                    if !is_def_eq_inner(env, ctx, &arg_ty, &dom, depth + 1, budget)? {
                        return Err(KernelError::TypeMismatch);
                    }
                    if !arg_eff.le_taint(&dom_eff) {
                        return Err(KernelError::DomEffMismatch);
                    }
                    let res_ty = cod.subst_top_owned(arg, budget)?;
                    let res_eff = fn_eff.join(&arg_eff)?.join(&latent_eff)?;
                    results.push((res_ty, res_eff));
                }
                Frame::AfterLetDom {
                    dom,
                    val,
                    body,
                    depth,
                } => {
                    let (dom_sort_ty, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    let norm_dom = whnf_owned(env, ctx, dom_sort_ty, depth, budget)?;
                    if !matches!(norm_dom, Term::Sort(_)) {
                        return Err(KernelError::InvalidLetType);
                    }
                    results.push((Term::prop(), dom_infer_eff));
                    stack.push(Frame::AfterLetVal {
                        dom,
                        val,
                        body,
                        depth,
                    });
                    stack.push(Frame::Visit(val, depth + 1));
                }
                Frame::AfterLetVal {
                    dom,
                    val,
                    body,
                    depth,
                } => {
                    let (val_ty, val_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    let (_placeholder, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    if !is_def_eq_inner(env, ctx, &val_ty, dom, depth + 1, budget)? {
                        return Err(KernelError::TypeMismatch);
                    }
                    let prefix_eff = dom_infer_eff.join(&val_eff)?;
                    results.push((Term::prop(), prefix_eff.clone()));
                    ctx.push(LocalEntry {
                        ty: dom.clone_budgeted(budget)?,
                        eff: prefix_eff,
                        val: Some(val.clone_budgeted(budget)?),
                    });
                    stack.push(Frame::FinishLet { val });
                    stack.push(Frame::Visit(body, depth + 1));
                }
                Frame::FinishLet { val } => {
                    let (body_ty, body_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    ctx.pop();
                    let (_placeholder, prefix_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    // Preserve dead-let taint unconditionally (K-ATK-5)!
                    let total_eff = prefix_eff.join(&body_eff)?;
                    let res_ty = body_ty.subst_top_owned(val, budget)?;
                    results.push((res_ty, total_eff));
                }
            }
        }
        results.pop().ok_or(KernelError::LimitDepth)
    })();

    ctx.truncate(saved_len);
    run
}

/// Convenience wrapper for checking a closed term against an expected type in `env`.
pub fn check_closed_term(
    env: &Env,
    term: &Term,
    expected_ty: &Term,
    expected_eff: &TaintEffect,
    budget: &mut KernelBudget,
) -> Result<TaintEffect, KernelError> {
    expected_eff.validate(0)?;
    expected_eff.forbid_reading_u()?;
    let scan_eff = scan_term_taint_and_scope(env, term, u32::MAX, 0, 0, None, budget)?;
    let expected_scan_eff =
        scan_term_taint_and_scope(env, expected_ty, u32::MAX, 0, 0, None, budget)?;
    if !scan_eff.le_taint(expected_eff) || !expected_scan_eff.le_taint(expected_eff) {
        return Err(KernelError::TaintDrop);
    }
    let mut ctx = Vec::new();
    check_term_is_sort(env, &mut ctx, expected_ty, budget)?;
    let (ty, eff) = infer_type_with_ctx(env, &mut ctx, term, budget)?;
    if !is_def_eq_with_ctx(env, &mut ctx, &ty, expected_ty, budget)? {
        return Err(KernelError::TypeMismatch);
    }
    if !eff.le_taint(expected_eff) {
        return Err(KernelError::TaintDrop);
    }
    if eff.stratum == Stratum::U {
        return Err(KernelError::ReadImport);
    }
    Ok(eff)
}

#[cfg(test)]
mod callback_tests {
    use super::*;
    use crate::{CtorInput, DeclInput, InductiveInput};

    #[test]
    fn indexed_recursive_callback_instantiates_the_family_parameters() {
        let mut budget = KernelBudget::default();
        let u = Level::Param(0);
        let effect = TaintEffect::eff_var(Stratum::S1,0);
        let index = Term::Sort(u.clone());
        let family = Term::const_with(1, vec![u.clone()], vec![effect.clone()]);
        let indexed = Term::app(family, index.clone());
        let recursive = Term::Pi {
            role: RoleSlot::Value, dom_eff: effect.clone(), latent_eff: effect.clone(),
            dom: Box::new(index), cod: Box::new(indexed.clone()),
        };
        let mut env = Env::new();
        let upper = Level::succ(u);
        env.add_decl(DeclInput::Inductive(InductiveInput {
            id:1, name:"Tree".into(), level_params:1, eff_params:1, declared_eff:effect.clone(),
            num_params:0, mutual_count:1, ty:Term::pi_clean(RoleSlot::Value,Term::Sort(upper.clone()),Term::Sort(upper)),
            ctors:vec![CtorInput{id:2,name:"node".into(),ty:Term::pi_clean(RoleSlot::Value,recursive,indexed)}],
            rec_id:3, rec_name:"Tree.rec".into(), level_constraints:vec![],
        }), &mut budget).unwrap();
        let DeclKind::Ctor(info) = &env.get(2).unwrap().kind else { unreachable!() };
        let concrete = TaintEffect::s2([17].into());
        let callback = build_rec_ih_callback(3, &[Level::one(),Level::Zero], &[concrete.clone()], &effect,
            &[], &[&Term::var(0)],0,&info.rec_fields[0], &mut budget).unwrap();
        let Term::Lam{dom,dom_eff,capture_eff,body,..}=callback else { panic!("callback") };
        assert_eq!(*dom,Term::type0());
        assert_eq!(dom_eff,concrete);
        assert_eq!(capture_eff,concrete);
        let (_, args) = body.unfold_apps(&mut budget).unwrap();
        assert_eq!(args[0], &Term::type0());
    }
}
