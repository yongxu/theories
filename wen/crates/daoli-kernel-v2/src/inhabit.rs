//! Inhabitants of posits: the one construction that admission and export share.
//!
//! An `AnalogyBridge` is a constant declared with a type and no value. Under pure `理 [S1]`
//! such a constant is admitted only if an inhabitant of its type is constructed and
//! type-checked when it is declared (`Env::add_decl`, hence also `verify_dcert_v2`); otherwise
//! it would be a posit, and a pure theorem could rest on it (a bridge into an empty type
//! proves the empty proposition). The Lean exporter emits the same inhabitant, so admission
//! and export cannot disagree: both call [`construct_posit_inhabitant`].
//!
//! Two shapes count as inhabited:
//! - the type is a telescope ending in a `Sort` (a type former): the inhabitant is a fresh
//!   inductive family with no constructors, which is what the exporter writes;
//! - otherwise a closed term built from binders and non-recursive constructors already in the
//!   environment (`synthesize_pure_s1_witness`), checked against the type by the kernel.
//!
//! Failing to find a witness refuses the declaration even if the type is in fact inhabited:
//! the search is bounded and incomplete, so the refusal means "no value was given", not
//! "the type is empty".

use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::check::{check_closed_term, is_def_eq_with_ctx, whnf_with_ctx, LocalEntry};
use crate::env::{DeclKindV2, Env};
use crate::error::KernelErrorV2;
use crate::term::Term;

/// The inhabitant constructed for a posit's type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PositInhabitant {
    /// The type ends in a `Sort`: a fresh inductive family with no constructors inhabits it.
    TypeFormer,
    /// A closed term, type-checked against the posit's type.
    Witness(Term),
}

/// Construct and kernel-check an inhabitant of the closed type `ty` in `env`. `Ok(None)`
/// means no inhabitant was found; budget errors propagate.
pub fn construct_posit_inhabitant(
    env: &Env,
    ty: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<PositInhabitant>, KernelErrorV2> {
    if ty_ends_in_sort(env, ty, budget)? {
        return Ok(Some(PositInhabitant::TypeFormer));
    }
    let Some(witness) = synthesize_pure_s1_witness(env, &[], ty, 0, budget)? else {
        return Ok(None);
    };
    match check_closed_term(env, &witness, ty, budget) {
        Ok(()) => Ok(Some(PositInhabitant::Witness(witness))),
        Err(
            e @ (KernelErrorV2::BudgetStepsExceeded
            | KernelErrorV2::BudgetTraversalsExceeded
            | KernelErrorV2::BudgetDepthExceeded
            | KernelErrorV2::BudgetLevelBranchesExceeded),
        ) => Err(e),
        Err(_) => Ok(None),
    }
}

fn ty_ends_in_sort(
    env: &Env,
    ty: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelErrorV2> {
    let mut cur = ty.clone();
    let mut ctx: Vec<LocalEntry> = Vec::new();
    let mut depth = 0u32;
    loop {
        budget.check_depth(depth)?;
        let w = whnf_with_ctx(env, &ctx, &cur, budget)?;
        match w {
            Term::Sort(_) => return Ok(true),
            Term::Pi { dom, cod, .. } => {
                ctx.push(LocalEntry {
                    ty: (*dom).clone(),
                    val: None,
                });
                cur = *cod;
                depth += 1;
            }
            _ => return Ok(false),
        }
    }
}

/// Construct a pure 0-axiom Lean 4 witness term inhabiting `target_ty` in `ctx` using ONLY
/// constructors/binders already present in `env` (never emits `axiom` or `sorry`).
fn synthesize_pure_s1_witness(
    env: &Env,
    ctx: &[LocalEntry],
    target_ty: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, KernelErrorV2> {
    if depth > 8 {
        return Ok(None);
    }
    budget.check_depth(depth)?;
    let w = whnf_with_ctx(env, ctx, target_ty, budget)?;
    if let Term::Pi { role, dom, cod } = w {
        let mut next_ctx = ctx.to_vec();
        next_ctx.push(LocalEntry {
            ty: (*dom).clone(),
            val: None,
        });
        if let Some(body) = synthesize_pure_s1_witness(env, &next_ctx, &cod, depth + 1, budget)? {
            return Ok(Some(Term::lam(role, *dom, body)));
        }
        return Ok(None);
    }

    // 1. Check if any local variable in `ctx` already has type definitionally equal to `w`.
    for i in 0..ctx.len() {
        let entry = &ctx[ctx.len() - 1 - i];
        let shifted_ty = entry.ty.shift((i + 1) as u32, 0, budget)?;
        if is_def_eq_with_ctx(env, ctx, &shifted_ty, &w, budget)? {
            return Ok(Some(Term::Var(i as u32)));
        }
    }

    // 2. If `w` is an inductive application `I.{lvls} params...`, try a non-recursive constructor.
    let (head, args) = w.collect_app_spine();
    let Term::Const(ind_id, lvls) = head else {
        return Ok(None);
    };
    let Some(ind_decl) = env.get(*ind_id) else {
        return Ok(None);
    };
    let DeclKindV2::Inductive(ind_info) = &ind_decl.kind else {
        return Ok(None);
    };
    let num_params = ind_info.num_params as usize;
    if args.len() < num_params || ind_info.num_indices != 0 {
        return Ok(None);
    }
    let param_args = &args[..num_params];

    for &ctor_id in &ind_info.ctor_ids {
        let Some(ctor_decl) = env.get(ctor_id) else {
            continue;
        };
        let DeclKindV2::Ctor(ctor_info) = &ctor_decl.kind else {
            continue;
        };
        // Skip recursive constructors to guarantee termination.
        if !ctor_info.rec_fields.is_empty() {
            continue;
        }
        let mut ctor_ty_inst = ctor_decl.ty.subst_levels(lvls, budget)?;
        let mut ok = true;
        let mut call = Term::Const(ctor_id, lvls.clone());
        // Apply parameters
        for &p_arg in param_args {
            match whnf_with_ctx(env, ctx, &ctor_ty_inst, budget)? {
                Term::Pi { cod, .. } => {
                    ctor_ty_inst = cod.subst_var(0, p_arg, budget)?;
                    call = Term::app(call, p_arg.clone());
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        // Synthesize each non-param field
        for _ in 0..ctor_info.num_fields {
            match whnf_with_ctx(env, ctx, &ctor_ty_inst, budget)? {
                Term::Pi { dom, cod, .. } => {
                    if let Some(f_val) =
                        synthesize_pure_s1_witness(env, ctx, &dom, depth + 1, budget)?
                    {
                        ctor_ty_inst = cod.subst_var(0, &f_val, budget)?;
                        call = Term::app(call, f_val);
                    } else {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && is_def_eq_with_ctx(env, ctx, &ctor_ty_inst, &w, budget)? {
            return Ok(Some(call));
        }
    }
    Ok(None)
}
