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
use crate::term::{ConstId, RoleSlot, Term};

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
    let mut cur = term.clone_budgeted(budget)?;
    let mut spine: Vec<Term> = Vec::new();

    loop {
        match cur {
            Term::App(f, a) => {
                budget.charge_traversal()?;
                spine.push(*a);
                cur = *f;
            }
            Term::Let { val, body, .. } => {
                budget.charge_step()?;
                cur = body.subst_top(&val, budget)?;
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
                cur = body.subst_top(&arg, budget)?;
            }
            Term::Const(id, lvls, effs) => {
                if let Some(decl) = env.get(id) {
                    match &decl.kind {
                        DeclKind::Def {
                            val,
                            transparent: true,
                        } => {
                            budget.charge_step()?;
                            cur = val.inst_levels_and_effs(&lvls, &effs, budget)?;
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
        // Replace iteratively using a single pass over `t`!
        enum Frame<'a> {
            Visit(&'a Term, u32, u32),
            BuildPi(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildLam(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildApp,
            BuildLet,
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(t, kept_inner, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(fr) = stack.pop() {
            match fr {
                Frame::Visit(node, bdepth, d) => {
                    budget.check_depth(d)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => vals.push(Term::Sort(l.clone())),
                        Term::Var(i) => {
                            if *i < bdepth {
                                vals.push(Term::Var(*i));
                            } else {
                                let rel = (*i - bdepth) as usize;
                                if rel < sub_count {
                                    // `rel == 0` -> `ctor_args[sub_count - 1]`, etc.
                                    let arg = ctor_args[sub_count - 1 - rel];
                                    vals.push(arg.shift(bdepth, 0, budget)?);
                                } else {
                                    vals.push(Term::Var(*i - (sub_count as u32)));
                                }
                            }
                        }
                        Term::Const(cid, lvls, effs) => {
                            vals.push(Term::Const(*cid, lvls.clone(), effs.clone()));
                        }
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            stack.push(Frame::BuildPi(*role, dom_eff, latent_eff));
                            stack.push(Frame::Visit(cod, bdepth + 1, d + 1));
                            stack.push(Frame::Visit(dom, bdepth, d + 1));
                        }
                        Term::Lam {
                            role,
                            dom_eff,
                            capture_eff,
                            dom,
                            body,
                        } => {
                            stack.push(Frame::BuildLam(*role, dom_eff, capture_eff));
                            stack.push(Frame::Visit(body, bdepth + 1, d + 1));
                            stack.push(Frame::Visit(dom, bdepth, d + 1));
                        }
                        Term::App(f, a) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Visit(a, bdepth, d + 1));
                            stack.push(Frame::Visit(f, bdepth, d + 1));
                        }
                        Term::Let { dom, val, body } => {
                            stack.push(Frame::BuildLet);
                            stack.push(Frame::Visit(body, bdepth + 1, d + 1));
                            stack.push(Frame::Visit(val, bdepth, d + 1));
                            stack.push(Frame::Visit(dom, bdepth, d + 1));
                        }
                    }
                }
                Frame::BuildPi(r, de, le) => {
                    let c = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    vals.push(Term::Pi {
                        role: r,
                        dom_eff: de.clone(),
                        latent_eff: le.clone(),
                        dom: Box::new(dom),
                        cod: Box::new(c),
                    });
                }
                Frame::BuildLam(r, de, ce) => {
                    let b = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    vals.push(Term::Lam {
                        role: r,
                        dom_eff: de.clone(),
                        capture_eff: ce.clone(),
                        dom: Box::new(dom),
                        body: Box::new(b),
                    });
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let f = vals.pop().ok_or(KernelError::LimitDepth)?;
                    vals.push(Term::App(Box::new(f), Box::new(a)));
                }
                Frame::BuildLet => {
                    let b = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let v = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    vals.push(Term::Let {
                        dom: Box::new(dom),
                        val: Box::new(v),
                        body: Box::new(b),
                    });
                }
            }
        }
        vals.pop().ok_or(KernelError::LimitDepth)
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

    for (b_idx, (role, dom_eff, _leff, dom)) in rf.binders.iter().enumerate().rev() {
        let inst_dom = subst_prefix(dom, b_idx as u32, budget)?;
        body = Term::Lam {
            role: *role,
            dom_eff: dom_eff.clone(),
            capture_eff: TaintEffect::clean_s1(),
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

fn is_def_eq_inner(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    a: &Term,
    b: &Term,
    base_depth: u32,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    enum EqFrame {
        Check(Term, Term, u32),
        PushCtx(LocalEntry),
        PopCtx,
    }
    let saved_len = ctx.len();
    let mut stack: Vec<EqFrame> = vec![EqFrame::Check(
        a.clone_budgeted(budget)?,
        b.clone_budgeted(budget)?,
        base_depth,
    )];

    while let Some(frame) = stack.pop() {
        match frame {
            EqFrame::PushCtx(entry) => ctx.push(entry),
            EqFrame::PopCtx => {
                ctx.pop();
            }
            EqFrame::Check(t1, t2, depth) => {
                budget.check_depth(depth)?;
                budget.charge_step()?;

                // Quick syntactic check for identical atoms
                match (&t1, &t2) {
                    (Term::Var(i), Term::Var(j)) if i == j => continue,
                    (Term::Sort(l1), Term::Sort(l2)) => {
                        if level_eq(l1, l2, budget)? {
                            continue;
                        } else {
                            ctx.truncate(saved_len);
                            return Ok(false);
                        }
                    }
                    _ => {}
                }

                let n1 = whnf_inner(env, ctx, &t1, depth, budget)?;
                let n2 = whnf_inner(env, ctx, &t2, depth, budget)?;

                let matched = match (&n1, &n2) {
                    (Term::Sort(l1), Term::Sort(l2)) => level_eq(l1, l2, budget)?,
                    (Term::Var(i), Term::Var(j)) => i == j,
                    (Term::Const(c1, l1, e1), Term::Const(c2, l2, e2)) => {
                        if c1 != c2 || l1.len() != l2.len() || e1 != e2 {
                            false
                        } else {
                            let mut all_eq = true;
                            for (la, lb) in l1.iter().zip(l2.iter()) {
                                if !level_eq(la, lb, budget)? {
                                    all_eq = false;
                                    break;
                                }
                            }
                            all_eq
                        }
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
                    ) => {
                        if de1 != de2 || le1 != le2 {
                            false
                        } else {
                            stack.push(EqFrame::PopCtx);
                            stack.push(EqFrame::Check((**c1).clone(), (**c2).clone(), depth + 1));
                            stack.push(EqFrame::PushCtx(LocalEntry {
                                ty: (**d1).clone(),
                                eff: de1.clone(),
                                val: None,
                            }));
                            stack.push(EqFrame::Check((**d1).clone(), (**d2).clone(), depth + 1));
                            true
                        }
                    }
                    (
                        Term::Lam {
                            dom_eff: de1,
                            capture_eff: ce1,
                            dom: d1,
                            body: b1,
                            ..
                        },
                        Term::Lam {
                            dom_eff: de2,
                            capture_eff: ce2,
                            dom: d2,
                            body: b2,
                            ..
                        },
                    ) => {
                        if de1 != de2 || ce1 != ce2 {
                            false
                        } else {
                            stack.push(EqFrame::PopCtx);
                            stack.push(EqFrame::Check((**b1).clone(), (**b2).clone(), depth + 1));
                            stack.push(EqFrame::PushCtx(LocalEntry {
                                ty: (**d1).clone(),
                                eff: de1.clone(),
                                val: None,
                            }));
                            stack.push(EqFrame::Check((**d1).clone(), (**d2).clone(), depth + 1));
                            true
                        }
                    }
                    // Eta expansion (Lam vs non-Lam)
                    (
                        Term::Lam {
                            dom_eff: de1,
                            dom: d1,
                            body: b1,
                            ..
                        },
                        other,
                    ) => {
                        let shifted = other.shift(1, 0, budget)?;
                        let applied = Term::app(shifted, Term::Var(0));
                        stack.push(EqFrame::PopCtx);
                        stack.push(EqFrame::Check((**b1).clone(), applied, depth + 1));
                        stack.push(EqFrame::PushCtx(LocalEntry {
                            ty: (**d1).clone(),
                            eff: de1.clone(),
                            val: None,
                        }));
                        true
                    }
                    (
                        other,
                        Term::Lam {
                            dom_eff: de2,
                            dom: d2,
                            body: b2,
                            ..
                        },
                    ) => {
                        let shifted = other.shift(1, 0, budget)?;
                        let applied = Term::app(shifted, Term::Var(0));
                        stack.push(EqFrame::PopCtx);
                        stack.push(EqFrame::Check(applied, (**b2).clone(), depth + 1));
                        stack.push(EqFrame::PushCtx(LocalEntry {
                            ty: (**d2).clone(),
                            eff: de2.clone(),
                            val: None,
                        }));
                        true
                    }
                    (Term::App(_, _), Term::App(_, _)) => {
                        let (h1, a1s) = n1.unfold_apps(budget)?;
                        let (h2, a2s) = n2.unfold_apps(budget)?;
                        if a1s.len() != a2s.len() {
                            false
                        } else {
                            for (x, y) in a1s.into_iter().zip(a2s.into_iter()).rev() {
                                stack.push(EqFrame::Check(
                                    x.clone_budgeted(budget)?,
                                    y.clone_budgeted(budget)?,
                                    depth + 1,
                                ));
                            }
                            stack.push(EqFrame::Check(
                                h1.clone_budgeted(budget)?,
                                h2.clone_budgeted(budget)?,
                                depth + 1,
                            ));
                            true
                        }
                    }
                    _ => false,
                };

                if !matched {
                    // Directional proof irrelevance: ONLY if `n1` and `n2` share a common `Prop` type!
                    if depth + 2 <= budget.max_depth {
                        if let (Ok((ty1, _)), Ok((ty2, _))) = (
                            infer_type_inner(env, ctx, &n1, depth + 1, budget),
                            infer_type_inner(env, ctx, &n2, depth + 1, budget),
                        ) {
                            if let Ok(sort_lvl) = check_term_is_sort_inner(env, ctx, &ty1, depth + 1, budget) {
                                if level_is_always_zero(&sort_lvl, budget)?
                                    && is_def_eq_inner(env, ctx, &ty1, &ty2, depth + 1, budget)?
                                {
                                    continue;
                                }
                            }
                        }
                    }
                    ctx.truncate(saved_len);
                    return Ok(false);
                }
            }
        }
    }

    ctx.truncate(saved_len);
    Ok(true)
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
    let norm = whnf_inner(env, ctx, &ty, depth, budget)?;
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
            dom: &'a Term,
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
                    let norm_dom = whnf_inner(env, ctx, &dom_sort_ty, depth, budget)?;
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
                    let norm_cod = whnf_inner(env, ctx, &cod_sort_ty, depth, budget)?;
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
                    let norm_dom = whnf_inner(env, ctx, &dom_sort_ty, depth, budget)?;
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
                        dom,
                        dom_eff,
                        capture_eff,
                        outer_capture_eff,
                    });
                    stack.push(Frame::Visit(body, depth + 1));
                }
                Frame::FinishLam {
                    role,
                    dom,
                    dom_eff,
                    capture_eff,
                    outer_capture_eff,
                } => {
                    let (body_ty, body_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    ctx.pop();
                    let (_placeholder, dom_infer_eff) =
                        results.pop().ok_or(KernelError::LimitDepth)?;
                    // Sound closure capture enforcement (K-ATK-5):
                    // BOTH outer captured variable effects AND body inference effect MUST be <= capture_eff!
                    if !outer_capture_eff.le_taint(capture_eff) || !body_eff.le_taint(capture_eff) {
                        return Err(KernelError::CaptureEffMismatch);
                    }
                    let lam_eff = dom_infer_eff.join(capture_eff)?;
                    let pi_ty = Term::Pi {
                        role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: capture_eff.clone(),
                        dom: Box::new(dom.clone_budgeted(budget)?),
                        cod: Box::new(body_ty),
                    };
                    results.push((pi_ty, lam_eff));
                }
                Frame::FinishApp { arg, depth } => {
                    let (arg_ty, arg_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    let (fn_ty, fn_eff) = results.pop().ok_or(KernelError::LimitDepth)?;
                    let norm_fn = whnf_inner(env, ctx, &fn_ty, depth, budget)?;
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
                    let res_ty = cod.subst_top(arg, budget)?;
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
                    let norm_dom = whnf_inner(env, ctx, &dom_sort_ty, depth, budget)?;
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
                    results.push((Term::prop(), prefix_eff));
                    ctx.push(LocalEntry {
                        ty: dom.clone_budgeted(budget)?,
                        eff: val_eff,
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
                    let res_ty = body_ty.subst_top(val, budget)?;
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
    let mut ctx = Vec::new();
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
