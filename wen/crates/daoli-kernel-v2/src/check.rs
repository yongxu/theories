//! Core μCIC type checker, WHNF reducer (`β / ζ / δ / ι`), `is_def_eq`, and
//! pre-reduction 4-wall + totality + Wall-4 stratification scanner.

use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::env::{DeclKindV2, Env};
use crate::error::KernelErrorV2;
use crate::level::{level_eq, level_is_always_zero, Level};
use crate::taint::{Totality, WallTaint};
use crate::term::{ConstId, RoleSlot, Term};

/// Local de Bruijn binding entry (most recent binder is at the end of `ctx`).
#[derive(Clone, Debug)]
pub struct LocalEntry {
    pub ty: Term,
    pub val: Option<Term>,
}

/// Pre-reduction full scan of `term` enforcing:
/// 1. Universe level parameter scope;
/// 2. Wall-4 strict stratification (`target_stratum < meta_stratum`, `E-WALL4-STRATA`);
/// 3. Four-wall & totality isolation:
///    - `Total` decl referencing unpromoted `ExecDecl` (`has_eff`) -> `E-TOTALITY-LEAK`
///    - Logical decl referencing `ChronicleNotice` (`闻[U]`) -> `E-READ-IMPORT`
///    - Decl without `has_s3` referencing `StanceDecl` / `has_s3` -> `E-FW2-SMUGGLE`
///    - Decl without `has_s2` referencing `has_s2` -> `E-FW2-TAINT-DROP`
/// Returns the joined `WallTaint` of all referenced declarations.
pub fn scan_term_walls_and_scope(
    env: &Env,
    term: &Term,
    caller_id: ConstId,
    caller_totality: Totality,
    caller_declared_taint: WallTaint,
    caller_stratum: Option<u32>,
    level_params: u32,
    allow_self: Option<ConstId>,
    budget: &mut KernelBudget,
) -> Result<WallTaint, KernelErrorV2> {
    let mut acc = WallTaint::pure_s1();
    let mut stack: Vec<(&Term, u32)> = vec![(term, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Term::Sort(l) => {
                l.check_scope(level_params, budget)?;
            }
            Term::Var(_) => {}
            Term::Const(cid, lvls) => {
                for l in lvls {
                    l.check_scope(level_params, budget)?;
                }
                if Some(*cid) == allow_self {
                    continue;
                }
                let decl = match env.get(*cid) {
                    Some(d) => d,
                    None => {
                        if *cid >= caller_id {
                            return Err(KernelErrorV2::ForwardConstRef {
                                caller: caller_id,
                                target: *cid,
                            });
                        }
                        return Err(KernelErrorV2::UnknownConst { id: *cid });
                    }
                };
                if lvls.len() != decl.level_params as usize {
                    return Err(KernelErrorV2::LevelArityMismatch {
                        expected: decl.level_params as usize,
                        got: lvls.len(),
                    });
                }

                // --- Iron Gate 1: Halting / Totality isolation (`E-TOTALITY-LEAK`) ---
                if caller_totality == Totality::Total && decl.taint.has_eff {
                    return Err(KernelErrorV2::TotalityLeak {
                        caller: caller_id,
                        target: *cid,
                    });
                }

                // --- Iron Gate 2: Unverified Chronicle / Rumor isolation (`E-READ-IMPORT`) ---
                if !caller_declared_taint.has_u && decl.taint.has_u {
                    return Err(KernelErrorV2::ReadImport {
                        caller: caller_id,
                        target: *cid,
                    });
                }

                // --- Iron Gate 3: Normative Stance smuggling (`E-FW2-SMUGGLE`, `独 ⊭ 义`) ---
                if !caller_declared_taint.has_s3 && decl.taint.has_s3 {
                    return Err(KernelErrorV2::Fw2Smuggle {
                        caller: caller_id,
                        target: *cid,
                    });
                }

                // --- Iron Gate 4: Empirical observation drop (`E-FW2-TAINT-DROP`, `验 ⊭ 常`) ---
                if !caller_declared_taint.has_s2 && decl.taint.has_s2 {
                    return Err(KernelErrorV2::Fw2TaintDrop {
                        declared: caller_declared_taint,
                        inferred: acc.join(decl.taint),
                    });
                }

                // --- Iron Gate 5: Declaration-level Wall-4 stratification (`E-WALL4-STRATA`) ---
                if let (Some(meta_s), Some(target_s)) = (caller_stratum, decl.stratum) {
                    if target_s > meta_s {
                        return Err(KernelErrorV2::Wall4Strata {
                            meta_stratum: meta_s,
                            target_stratum: target_s,
                        });
                    }
                }

                acc = acc.join(decl.taint);
            }
            Term::Pi { dom, cod, .. } => {
                stack.push((cod, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Lam { dom, body, .. } => {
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
            Term::Quote {
                meta_stratum,
                target_stratum,
                inner,
            } => {
                // Wall-4 strict stratification: `target_stratum < meta_stratum` (`v < n`).
                if *target_stratum >= *meta_stratum {
                    return Err(KernelErrorV2::Wall4Strata {
                        meta_stratum: *meta_stratum,
                        target_stratum: *target_stratum,
                    });
                }
                if let Some(cs) = caller_stratum {
                    if *meta_stratum > cs {
                        return Err(KernelErrorV2::Wall4Strata {
                            meta_stratum: cs,
                            target_stratum: *meta_stratum,
                        });
                    }
                }
                stack.push((inner, depth + 1));
            }
        }
    }
    Ok(acc)
}

/// Weak-head normal form (`β / ζ / δ / ι` reduction + `Quote` transparency).
pub fn whnf_with_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, KernelErrorV2> {
    let mut cur = term.clone();
    loop {
        budget.charge_step()?;
        match cur {
            Term::Quote {
                meta_stratum,
                target_stratum,
                inner,
            } => {
                if target_stratum >= meta_stratum {
                    return Err(KernelErrorV2::Wall4Strata {
                        meta_stratum,
                        target_stratum,
                    });
                }
                cur = *inner;
            }
            Term::Let { val, body, .. } => {
                cur = body.subst_var(0, &val, budget)?;
            }
            Term::Var(i) => {
                let idx = i as usize;
                if idx < ctx.len() {
                    let entry = &ctx[ctx.len() - 1 - idx];
                    if let Some(ref v) = entry.val {
                        cur = v.shift(i + 1, 0, budget)?;
                        continue;
                    }
                }
                return Ok(Term::Var(i));
            }
            Term::Const(cid, ref lvls) => {
                if let Some(decl) = env.get(cid) {
                    match &decl.kind {
                        DeclKindV2::Def {
                            val,
                            transparent: true,
                        } => {
                            cur = val.subst_levels(lvls, budget)?;
                            continue;
                        }
                        DeclKindV2::PromotedExec { val, .. } => {
                            cur = val.subst_levels(lvls, budget)?;
                            continue;
                        }
                        DeclKindV2::StageOpen { cert, .. } => {
                            cur = cert.embed_state.subst_levels(lvls, budget)?;
                            continue;
                        }
                        _ => {}
                    }
                }
                return Ok(cur);
            }
            Term::App(_, _) => {
                let (head, args) = cur.collect_app_spine();
                let args_owned: Vec<Term> = args.into_iter().cloned().collect();
                let head_whnf = whnf_with_ctx(env, ctx, head, budget)?;
                match head_whnf {
                    Term::Lam { body, .. } => {
                        let first = &args_owned[0];
                        let reduced = body.subst_var(0, first, budget)?;
                        cur = Term::app_many(reduced, args_owned.into_iter().skip(1));
                        continue;
                    }
                    Term::Const(rec_id, rec_lvls) => {
                        if let Some(reduced) =
                            try_iota_reduce(env, ctx, rec_id, &rec_lvls, &args_owned, budget)?
                        {
                            cur = reduced;
                            continue;
                        }
                        return Ok(Term::app_many(
                            Term::Const(rec_id, rec_lvls),
                            args_owned,
                        ));
                    }
                    // The head unfolded (δ or ζ) to an application, e.g. `r := Nat.rec M z`
                    // in `r s (succ n)`: rejoin the arguments and go on, so that ι is tried
                    // on the whole spine `Nat.rec M z s (succ n)`.
                    //
                    // Termination: `head_whnf` is in weak-head normal form, so its own head is
                    // neither a λ nor a `let`, nor a constant or let-bound variable that
                    // unfolds. On the next turn the rejoined spine's head reduces to itself;
                    // the loop then either fires β/ι (a genuine reduction, charged to the
                    // budget as every other one) or returns. It cannot come back to this arm
                    // with the same spine, since the head is now not an application. Every turn
                    // charges a step, so the budget bounds the loop in any case.
                    app @ Term::App(_, _) => {
                        cur = Term::app_many(app, args_owned);
                        continue;
                    }
                    other => {
                        return Ok(Term::app_many(other, args_owned));
                    }
                }
            }
            other => return Ok(other),
        }
    }
}

/// Attempt iota (`ι`) reduction of a recursor `I.rec` applied to a constructor `Ctor`.
fn try_iota_reduce(
    env: &Env,
    ctx: &[LocalEntry],
    rec_id: ConstId,
    rec_lvls: &[Level],
    args: &[Term],
    budget: &mut KernelBudget,
) -> Result<Option<Term>, KernelErrorV2> {
    let decl = match env.get(rec_id) {
        Some(d) => d,
        None => return Ok(None),
    };
    let rec_info = match &decl.kind {
        DeclKindV2::Recursor(info) => info,
        _ => return Ok(None),
    };
    if args.len() <= rec_info.major_arg_pos {
        return Ok(None);
    }
    // The family's own level arguments: the recursor's, without the motive level when the
    // eliminator is large (SPEC-0 rule 3.7). The stored IH index terms and inner binder
    // domains name the family's level parameters and are instantiated with these (rule 3.9).
    if rec_lvls.len() != decl.level_params as usize {
        return Ok(None);
    }
    let ind_lvls: &[Level] = if rec_info.allows_large_elim {
        &rec_lvls[1..]
    } else {
        rec_lvls
    };

    let major_whnf = whnf_with_ctx(env, ctx, &args[rec_info.major_arg_pos], budget)?;
    let (ctor_head, ctor_args) = major_whnf.collect_app_spine();
    let ctor_id = match ctor_head {
        Term::Const(cid, _) => *cid,
        _ => return Ok(None),
    };
    let ctor_decl = match env.get(ctor_id) {
        Some(d) => d,
        None => return Ok(None),
    };
    let ctor_info = match &ctor_decl.kind {
        DeclKindV2::Ctor(info) if info.ind_id == rec_info.ind_id => info,
        _ => return Ok(None),
    };

    let expected_ctor_args = (ctor_info.num_params + ctor_info.num_fields) as usize;
    if ctor_args.len() != expected_ctor_args {
        return Ok(None);
    }

    let num_params = rec_info.num_params as usize;
    let minor_idx = num_params + 1 + ctor_info.ctor_idx as usize;
    if minor_idx >= args.len() {
        return Ok(None);
    }

    // Start with the matching minor premise and apply all non-param constructor fields.
    let mut result = args[minor_idx].clone();
    let field_slice = &ctor_args[num_params..];
    for &field_val in field_slice {
        result = Term::app(result, field_val.clone());
    }

    // Apply inductive hypotheses for each recursive field.
    let params_and_minors = &args[..num_params + 1 + rec_info.num_minors as usize];
    for rf in &ctor_info.rec_fields {
        let field_val = field_slice[rf.field_idx as usize].clone();
        // Build `fun b_0 ... b_{k-1} => I.rec params motive minors target_indices (field_val b_0 ... b_{k-1})`.
        let k = rf.binder_count;
        let mut ih = Term::Const(rec_id, rec_lvls.to_vec());
        for a in params_and_minors {
            ih = Term::app(ih, a.shift(k, 0, budget)?);
        }
        // Values for `[params..., fields_before...]`, outermost first.
        let mut prefix: Vec<Term> = Vec::with_capacity(num_params + rf.field_idx as usize);
        prefix.extend(args[..num_params].iter().cloned());
        prefix.extend(field_slice[..rf.field_idx as usize].iter().map(|t| (*t).clone()));
        // Substitute the family's levels, params and earlier fields into target_indices
        // (under the `k` inner binders).
        for idx_term in &rf.target_indices {
            let lv = idx_term.subst_levels(ind_lvls, budget)?;
            let inst = instantiate_prefix(&lv, k, &prefix, budget)?;
            ih = Term::app(ih, inst);
        }
        let mut major_call = field_val.shift(k, 0, budget)?;
        for b in (0..k).rev() {
            major_call = Term::app(major_call, Term::Var(b));
        }
        ih = Term::app(ih, major_call);

        // Wrap in lambdas for higher-order recursive fields (k > 0).
        // The domain of inner binder `b_i` lives under the `i` binders before it.
        for (b_i, (role, dom_t)) in rf.binders.iter().enumerate().rev() {
            let dom_lv = dom_t.subst_levels(ind_lvls, budget)?;
            let dom_inst = instantiate_prefix(&dom_lv, b_i as u32, &prefix, budget)?;
            ih = Term::lam(*role, dom_inst, ih);
        }
        result = Term::app(result, ih);
    }

    // Apply any extra trailing arguments past the major premise.
    for extra in &args[rec_info.major_arg_pos + 1..] {
        result = Term::app(result, extra.clone());
    }

    Ok(Some(result))
}

/// Instantiate the outer prefix of a term's context.
///
/// `t` lives in `[outer..., x_0, ..., x_{n-1}, y_0, ..., y_{depth-1}]`, so `x_pos` is
/// `Var(depth + n - 1 - pos)`. The result lives in `[outer..., y_0, ..., y_{depth-1}]`
/// with every `x_pos` replaced by `reps[pos]`, which lives in `[outer...]`.
///
/// Innermost first: every round replaces `Var(depth)`, which after the previous rounds
/// is exactly `x_pos` (each round removes the innermost remaining `x` and lowers the ones
/// outside it by one). `reps[pos]` is shifted by `depth + pos`: past the `depth` binders `y`,
/// and past the `pos` binders `x_0 .. x_{pos-1}` still present; its free variables then
/// lie strictly above every later round's target, so the later rounds never substitute
/// into it and lower it by one each, `pos` times in all, leaving it shifted by `depth`.
fn instantiate_prefix(
    t: &Term,
    depth: u32,
    reps: &[Term],
    budget: &mut KernelBudget,
) -> Result<Term, KernelErrorV2> {
    let mut inst = t.clone();
    for pos in (0..reps.len()).rev() {
        let r = reps[pos].shift(depth + pos as u32, 0, budget)?;
        inst = inst.subst_var(depth, &r, budget)?;
    }
    Ok(inst)
}

/// Definitional equality modulo `β / ζ / δ / ι / η` and symbolic universe level equality.
pub fn is_def_eq_with_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelErrorV2> {
    is_def_eq_inner(env, ctx, lhs, rhs, 0, budget)
}

fn is_def_eq_inner(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<bool, KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_step()?;
    if lhs == rhs {
        return Ok(true);
    }

    let a = whnf_with_ctx(env, ctx, lhs, budget)?;
    let b = whnf_with_ctx(env, ctx, rhs, budget)?;
    if a == b {
        return Ok(true);
    }

    match (&a, &b) {
        (Term::Sort(l1), Term::Sort(l2)) => level_eq(l1, l2, budget),
        (Term::Var(i1), Term::Var(i2)) => Ok(i1 == i2),
        (Term::Const(c1, ls1), Term::Const(c2, ls2)) => {
            if c1 != c2 || ls1.len() != ls2.len() {
                return Ok(false);
            }
            for (l1, l2) in ls1.iter().zip(ls2.iter()) {
                if !level_eq(l1, l2, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Term::Pi {
                dom: d1, cod: c1, ..
            },
            Term::Pi {
                dom: d2, cod: c2, ..
            },
        ) => {
            if !is_def_eq_inner(env, ctx, d1, d2, depth + 1, budget)? {
                return Ok(false);
            }
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**d1).clone(),
                val: None,
            });
            is_def_eq_inner(env, &next_ctx, c1, c2, depth + 1, budget)
        }
        (
            Term::Lam {
                dom: d1, body: b1, ..
            },
            Term::Lam {
                dom: d2, body: b2, ..
            },
        ) => {
            if !is_def_eq_inner(env, ctx, d1, d2, depth + 1, budget)? {
                return Ok(false);
            }
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**d1).clone(),
                val: None,
            });
            is_def_eq_inner(env, &next_ctx, b1, b2, depth + 1, budget)
        }
        // Eta expansion for Lam vs non-Lam
        (Term::Lam { dom, body, .. }, other) => {
            let shifted = other.shift(1, 0, budget)?;
            let rhs_eta = Term::app(shifted, Term::Var(0));
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**dom).clone(),
                val: None,
            });
            is_def_eq_inner(env, &next_ctx, body, &rhs_eta, depth + 1, budget)
        }
        (other, Term::Lam { dom, body, .. }) => {
            let shifted = other.shift(1, 0, budget)?;
            let lhs_eta = Term::app(shifted, Term::Var(0));
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**dom).clone(),
                val: None,
            });
            is_def_eq_inner(env, &next_ctx, &lhs_eta, body, depth + 1, budget)
        }
        (Term::App(_, _), Term::App(_, _)) => {
            let (h1, args1) = a.collect_app_spine();
            let (h2, args2) = b.collect_app_spine();
            if args1.len() != args2.len() {
                return Ok(false);
            }
            if !is_def_eq_inner(env, ctx, h1, h2, depth + 1, budget)? {
                return Ok(false);
            }
            for (arg1, arg2) in args1.into_iter().zip(args2.into_iter()) {
                if !is_def_eq_inner(env, ctx, arg1, arg2, depth + 1, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Check that `term` is a valid type (its inferred type reduces to `Sort l`) and return `l`.
pub fn check_term_is_sort(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Level, KernelErrorV2> {
    let ty = infer_type_with_ctx(env, ctx, term, budget)?;
    match whnf_with_ctx(env, ctx, &ty, budget)? {
        Term::Sort(l) => Ok(l),
        _ => Err(KernelErrorV2::NotASort),
    }
}

/// Infer the type of `term` in `ctx` under `env`.
pub fn infer_type_with_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, KernelErrorV2> {
    infer_inner(env, ctx, term, 0, budget)
}

fn infer_inner(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Term, KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_step()?;
    match term {
        Term::Sort(l) => Ok(Term::Sort(Level::succ(l.clone()))),
        Term::Var(i) => {
            let idx = *i as usize;
            if idx >= ctx.len() {
                return Err(KernelErrorV2::UnboundVar {
                    index: *i,
                    ctx_len: ctx.len(),
                });
            }
            let entry = &ctx[ctx.len() - 1 - idx];
            entry.ty.shift(*i + 1, 0, budget)
        }
        Term::Const(cid, lvls) => {
            let decl = env.get(*cid).ok_or(KernelErrorV2::UnknownConst { id: *cid })?;
            if lvls.len() != decl.level_params as usize {
                return Err(KernelErrorV2::LevelArityMismatch {
                    expected: decl.level_params as usize,
                    got: lvls.len(),
                });
            }
            decl.ty.subst_levels(lvls, budget)
        }
        Term::Pi { dom, cod, .. } => {
            let l1 = check_term_is_sort(env, ctx, dom, budget)?;
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**dom).clone(),
                val: None,
            });
            let l2 = check_term_is_sort(env, &next_ctx, cod, budget)?;
            Ok(Term::Sort(Level::imax(l1, l2)))
        }
        Term::Lam { role, dom, body } => {
            let _ = check_term_is_sort(env, ctx, dom, budget)?;
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**dom).clone(),
                val: None,
            });
            let body_ty = infer_inner(env, &next_ctx, body, depth + 1, budget)?;
            Ok(Term::pi(*role, (**dom).clone(), body_ty))
        }
        Term::App(f, a) => {
            let f_ty = infer_inner(env, ctx, f, depth + 1, budget)?;
            let f_ty_whnf = whnf_with_ctx(env, ctx, &f_ty, budget)?;
            let (dom, cod) = match f_ty_whnf {
                Term::Pi { dom, cod, .. } => (dom, cod),
                _ => return Err(KernelErrorV2::NotAFunction),
            };
            let a_ty = infer_inner(env, ctx, a, depth + 1, budget)?;
            if !is_def_eq_with_ctx(env, ctx, &a_ty, &dom, budget)? {
                return Err(KernelErrorV2::TypeMismatch {
                    detail: format!("argument type mismatch in App"),
                });
            }
            cod.subst_var(0, a, budget)
        }
        Term::Let { dom, val, body } => {
            let _ = check_term_is_sort(env, ctx, dom, budget)?;
            let val_ty = infer_inner(env, ctx, val, depth + 1, budget)?;
            if !is_def_eq_with_ctx(env, ctx, &val_ty, dom, budget)? {
                return Err(KernelErrorV2::TypeMismatch {
                    detail: format!("let value type mismatch"),
                });
            }
            let mut next_ctx = ctx.to_vec();
            next_ctx.push(LocalEntry {
                ty: (**dom).clone(),
                val: Some((**val).clone()),
            });
            let body_ty = infer_inner(env, &next_ctx, body, depth + 1, budget)?;
            body_ty.subst_var(0, val, budget)
        }
        Term::Quote {
            meta_stratum,
            target_stratum,
            inner,
        } => {
            if *target_stratum >= *meta_stratum {
                return Err(KernelErrorV2::Wall4Strata {
                    meta_stratum: *meta_stratum,
                    target_stratum: *target_stratum,
                });
            }
            infer_inner(env, ctx, inner, depth + 1, budget)
        }
    }
}

/// Check that a closed term has type definitionally equal to `expected_ty`.
pub fn check_closed_term(
    env: &Env,
    term: &Term,
    expected_ty: &Term,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    let inferred = infer_type_with_ctx(env, &[], term, budget)?;
    if !is_def_eq_with_ctx(env, &[], &inferred, expected_ty, budget)? {
        return Err(KernelErrorV2::TypeMismatch {
            detail: format!("closed term type mismatch"),
        });
    }
    Ok(())
}

/// Helper: true iff `term` is definitionally a `Prop` (`Sort 0`) in `ctx`.
pub fn is_prop_type(
    env: &Env,
    ctx: &[LocalEntry],
    ty: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelErrorV2> {
    let sort_lvl = check_term_is_sort(env, ctx, ty, budget)?;
    level_is_always_zero(&sort_lvl, budget)
}

/// Helper for RoleSlot preservation check (no-op helper keeping RoleSlot cleanly usable).
pub fn default_role() -> RoleSlot {
    RoleSlot::Any
}
