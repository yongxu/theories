//! LCF-style tactic engine (`intro`, `apply`, `exact`, `cases`, `induction`, `rfl`, `decide`, `rw`, `unify`).
//!
//! ZERO TCB expansion: every tactic produces a raw `ETerm` solution for its goal
//! metavariable. The final proof lowers to `daoli_kernel`'s 7-constructor `Term`
//! and MUST pass `daoli_kernel::verify_dcert_against_goal_bundle`.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{level_is_always_zero, ConstId, DeclKind, Level, RoleSlot, TaintEffect};

use crate::ast::{BinderKind, ETerm, RcasesPat, STactic};
use crate::elab::ElabContext;
use crate::error::ElabError;
use crate::unify::{
    eterm_shift, eterm_subst_top, eterm_whnf, eterm_zonk, has_unsolved_meta, mk_eterm_apps,
    term_to_eterm, unfold_eterm_apps, LocalBinder,
};

#[derive(Clone, Debug)]
struct Goal {
    meta_id: u32,
    ctx: Vec<LocalBinder>,
    target: ETerm,
    eff: TaintEffect,
}

pub fn run_tactics(
    ectx: &mut ElabContext<'_>,
    outer_ctx: &mut Vec<LocalBinder>,
    goal_ty: &ETerm,
    allowed_eff: &TaintEffect,
    tactics: &[STactic],
) -> Result<(ETerm, TaintEffect), ElabError> {
    let root_meta_term = ectx
        .state
        .fresh_meta(outer_ctx, goal_ty.clone(), allowed_eff.clone());
    let ETerm::Meta(root_id, _) = root_meta_term else {
        unreachable!();
    };

    let mut goals = vec![Goal {
        meta_id: root_id,
        ctx: outer_ctx.clone(),
        target: goal_ty.clone(),
        eff: allowed_eff.clone(),
    }];

    for tac in tactics {
        if goals.is_empty() {
            return Err(ElabError::TacticFailed(String::from(
                "no goals remaining for tactic",
            )));
        }
        let goal = goals.remove(0);
        let new_goals = step_tactic(ectx, goal, tac)?;
        // Prepend new subgoals in forward order
        let mut combined = new_goals;
        combined.extend(goals);
        goals = combined;
    }

    let mut open_loci = ectx.collect_open_loci(&root_meta_term);
    for g in &goals {
        if open_loci.is_empty() {
            open_loci.extend(ectx.collect_open_loci(&ETerm::Meta(g.meta_id, Vec::new())));
        }
    }
    if open_loci.is_empty() && !ectx.hole_metas.is_empty() {
        let all_open = ectx.collect_all_unsolved_holes();
        if !all_open.is_empty() {
            open_loci = all_open;
        }
    }
    if !open_loci.is_empty() {
        let msg = format!(
            "E-OPEN-LOCUS: unresolved hole `{}` expects `{}`",
            open_loci[0].locus, open_loci[0].expected_type
        );
        ectx.open_loci.extend(open_loci);
        return Err(ElabError::TacticFailed(msg));
    }
    if !goals.is_empty() {
        return Err(ElabError::UnsolvedGoals(goals.len()));
    }
    ectx.resolve_pending_instances()?;

    let z = eterm_zonk(&ectx.state.metas, &root_meta_term);
    if crate::unify::has_unsolved_meta(&ectx.state.metas, &z) {
        let z_loci = ectx.collect_open_loci(&z);
        if !z_loci.is_empty() {
            let msg = format!(
                "E-OPEN-LOCUS: unresolved hole `{}` expects `{}`",
                z_loci[0].locus, z_loci[0].expected_type
            );
            ectx.open_loci.extend(z_loci);
            return Err(ElabError::TacticFailed(msg));
        }
        return Err(ElabError::UnsolvedGoals(1));
    }
    let (_, eff) = ectx.infer_eterm_type(outer_ctx, &z, 0)?;
    if !eff.le_taint(allowed_eff) {
        return Err(ElabError::TaintDrop(String::from(
            "tactic proof taint exceeds allowed effect",
        )));
    }
    Ok((z, eff))
}

fn step_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    tac: &STactic,
) -> Result<Vec<Goal>, ElabError> {
    match tac {
        STactic::Intro(names) => {
            let binders: Vec<(String, BinderKind)> = if names.is_empty() {
                vec![(format!("h{}", goal.ctx.len()), BinderKind::Explicit)]
            } else {
                names.clone()
            };

            let mut cur_meta_id = goal.meta_id;
            let mut cur_ctx = goal.ctx.clone();
            let mut cur_target = goal.target.clone();
            let mut cur_eff = goal.eff.clone();

            for (name, _) in binders {
                let norm = eterm_whnf(ectx.state, &cur_ctx, &cur_target, 0)?;
                let ETerm::Pi {
                    role,
                    dom_eff,
                    latent_eff,
                    dom,
                    cod,
                } = norm
                else {
                    return Err(ElabError::TacticFailed(format!(
                        "intro failed: goal {:?} is not a Pi/function type",
                        norm
                    )));
                };
                if !dom_eff.le_taint(&cur_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "intro domain effect exceeds goal effect",
                    )));
                }
                let mut next_ctx = cur_ctx.clone();
                next_ctx.push(LocalBinder {
                    name,
                    role,
                    ty: (*dom).clone(),
                    eff: dom_eff.clone(),
                    val: None,
                });
                let sub_meta = ectx
                    .state
                    .fresh_meta(&next_ctx, (*cod).clone(), latent_eff.clone());
                let ETerm::Meta(sub_id, _) = sub_meta else {
                    unreachable!();
                };
                ectx.state.metas[cur_meta_id as usize].solution = Some(ETerm::Lam {
                    role,
                    dom_eff,
                    capture_eff: latent_eff.clone(),
                    dom,
                    body: Box::new(sub_meta),
                });
                cur_meta_id = sub_id;
                cur_ctx = next_ctx;
                cur_target = *cod;
                cur_eff = latent_eff;
            }

            Ok(vec![Goal {
                meta_id: cur_meta_id,
                ctx: cur_ctx,
                target: cur_target,
                eff: cur_eff,
            }])
        }
        STactic::Exact(expr) => {
            let (term, eff) = ectx.check(&mut goal.ctx, expr, &goal.target, &goal.eff, 0)?;
            if !eff.le_taint(&goal.eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "exact term taint exceeds goal effect",
                )));
            }
            ectx.state.metas[goal.meta_id as usize].solution = Some(term);
            Ok(vec![])
        }
        STactic::Apply(expr) => {
            let (f_term, f_ty, f_eff) = ectx.infer(&mut goal.ctx, expr, 0)?;
            if !f_eff.le_taint(&goal.eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "apply head taint exceeds goal effect",
                )));
            }

            let mut cur_term = f_term;
            let mut cur_ty = f_ty;
            let mut created_ids: Vec<(u32, ETerm, TaintEffect)> = Vec::new();

            loop {
                let snap = ectx.state.snapshot();
                let target_z = eterm_zonk(&ectx.state.metas, &goal.target);
                let ty_z = eterm_zonk(&ectx.state.metas, &cur_ty);
                match ectx.unify_with_levels(&mut goal.ctx, &ty_z, &target_z, 0) {
                    Ok(()) => {
                        ectx.state.metas[goal.meta_id as usize].solution = Some(cur_term);
                        let mut subgoals = Vec::new();
                        for (mid, mty, meff) in created_ids {
                            if ectx.state.metas[mid as usize].solution.is_none() {
                                subgoals.push(Goal {
                                    meta_id: mid,
                                    ctx: goal.ctx.clone(),
                                    target: eterm_zonk(&ectx.state.metas, &mty),
                                    eff: meff,
                                });
                            }
                        }
                        return Ok(subgoals);
                    }
                    Err(ElabError::HigherOrderUnification(msg)) => {
                        return Err(ElabError::HigherOrderUnification(msg));
                    }
                    Err(_) => {
                        ectx.state.restore(snap);
                    }
                }

                let norm_ty = eterm_whnf(ectx.state, &goal.ctx, &cur_ty, 0)?;
                let ETerm::Pi {
                    dom_eff,
                    dom,
                    cod,
                    ..
                } = norm_ty
                else {
                    return Err(ElabError::TacticFailed(format!(
                        "apply failed: cannot unify conclusion {:?} with goal {:?}",
                        cur_ty, goal.target
                    )));
                };
                if !dom_eff.le_taint(&goal.eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "apply argument domain effect exceeds goal effect",
                    )));
                }
                let arg_m = ectx
                    .state
                    .fresh_meta(&goal.ctx, (*dom).clone(), dom_eff.clone());
                let ETerm::Meta(mid, _) = arg_m else {
                    unreachable!();
                };
                created_ids.push((mid, *dom, dom_eff));
                cur_term = ETerm::app(cur_term, arg_m.clone());
                cur_ty = eterm_subst_top(&cod, &arg_m);
            }
        }
        STactic::Rfl => {
            let norm = eterm_whnf(ectx.state, &goal.ctx, &goal.target, 0)?;
            let Some((eq_id, refl_id)) = ectx.find_eq_inductive() else {
                return Err(ElabError::TacticFailed(String::from(
                    "rfl failed: no equality inductive in scope",
                )));
            };
            let (head, args) = unfold_eterm_apps(&norm);
            let ETerm::Const(cid, lvls, effs) = head else {
                return Err(ElabError::TacticFailed(String::from(
                    "rfl failed: goal is not an equality",
                )));
            };
            if *cid != eq_id || args.len() != 3 {
                return Err(ElabError::TacticFailed(String::from(
                    "rfl failed: goal is not an equality",
                )));
            }
            ectx.unify_with_levels(&mut goal.ctx, args[1], args[2], 0)?;
            let lhs_z = eterm_zonk(&ectx.state.metas, args[1]);
            let ty_z = eterm_zonk(&ectx.state.metas, args[0]);
            let proof = mk_eterm_apps(
                ETerm::Const(refl_id, lvls.clone(), effs.clone()),
                vec![ty_z, lhs_z],
            );
            ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
            Ok(vec![])
        }
        STactic::Cases(scrut) => elim_tactic(ectx, goal, scrut, false),
        STactic::Induction(scrut) => elim_tactic(ectx, goal, scrut, true),
        STactic::Rewrite { rev, eq } => rewrite_tactic(ectx, goal, *rev, eq),
        STactic::Decide => {
            let proof = decide_term(ectx, &mut goal.ctx, &goal.target, &goal.eff, 0)?;
            ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
            Ok(vec![])
        }
        STactic::Unify(lhs, rhs) => {
            if let crate::ast::SExpr::Hole(Some(tag)) = lhs {
                if tag == "__wenli5_symm__" {
                    return symm_tactic(ectx, goal, None);
                }
                if tag == "__wenli5_symm_arg__" {
                    return symm_tactic(ectx, goal, Some(rhs));
                }
                if tag == "__wenli5_trans__" {
                    return trans_tactic(ectx, goal, rhs);
                }
            }
            let (l_t, l_ty, _) = ectx.infer(&mut goal.ctx, lhs, 0)?;
            let (r_t, _) = ectx.check(&mut goal.ctx, rhs, &l_ty, &goal.eff, 0)?;
            ectx.unify_with_levels(&mut goal.ctx, &l_t, &r_t, 0)?;
            Ok(vec![goal])
        }
        STactic::Have { name, ty, proof } => have_tactic(ectx, goal, name, ty, proof.as_ref()),
        STactic::Calc(steps) => calc_tactic(ectx, goal, steps),
        STactic::Simp(lemmas) => simp_tactic(ectx, goal, lemmas),
        STactic::Smt => {
            let target = eterm_zonk(&ectx.state.metas, &goal.target);
            let proof = crate::smt_bridge::smt_prove(ectx, &mut goal.ctx, &target)?;
            ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
            Ok(vec![])
        }
        STactic::Rcases { scrut, pat } => rcases_tactic(ectx, goal, scrut, pat.as_ref()),
        STactic::Constructor(args) => constructor_tactic(ectx, goal, args),
        STactic::Forward { steps, lemmas } => forward_tactic(ectx, goal, *steps, lemmas),
        STactic::Contradict(arg) => contradict_tactic(ectx, goal, arg.as_ref()),
    }
}

/// `得 h : T := p` / `have h : T`: proof of `G` is `(fun (h : T) => ?main) p`
/// (an opaque beta-redex, so `h` does not unfold inside `?main`).
fn have_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    name: &str,
    ty_expr: &crate::ast::SExpr,
    proof: Option<&crate::ast::SExpr>,
) -> Result<Vec<Goal>, ElabError> {
    let (ty_t, _, ty_eff) = ectx.infer_sort(&mut goal.ctx, ty_expr, 0)?;
    if !ty_eff.le_taint(&goal.eff) {
        return Err(ElabError::TaintDrop(String::from(
            "have type taint exceeds goal effect",
        )));
    }
    let (pf_term, pf_goal) = match proof {
        Some(p) => {
            let (t, e) = ectx.check(&mut goal.ctx, p, &ty_t, &goal.eff, 0)?;
            if !e.le_taint(&goal.eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "have proof taint exceeds goal effect",
                )));
            }
            (t, None)
        }
        None => {
            let m = ectx
                .state
                .fresh_meta(&goal.ctx, ty_t.clone(), goal.eff.clone());
            let ETerm::Meta(mid, _) = m else {
                unreachable!();
            };
            (
                m,
                Some(Goal {
                    meta_id: mid,
                    ctx: goal.ctx.clone(),
                    target: ty_t.clone(),
                    eff: goal.eff.clone(),
                }),
            )
        }
    };
    let mut main_ctx = goal.ctx.clone();
    main_ctx.push(LocalBinder {
        name: String::from(name),
        role: RoleSlot::Proof,
        ty: ty_t.clone(),
        eff: goal.eff.clone(),
        val: None,
    });
    let main_target = eterm_shift(&goal.target, 1, 0);
    let main_m = ectx
        .state
        .fresh_meta(&main_ctx, main_target.clone(), goal.eff.clone());
    let ETerm::Meta(main_id, _) = main_m else {
        unreachable!();
    };
    let lam = ETerm::Lam {
        role: RoleSlot::Proof,
        dom_eff: goal.eff.clone(),
        capture_eff: goal.eff.clone(),
        dom: Box::new(ty_t),
        body: Box::new(main_m),
    };
    ectx.state.metas[goal.meta_id as usize].solution = Some(ETerm::app(lam, pf_term));
    let mut out = Vec::new();
    if let Some(g) = pf_goal {
        out.push(g);
    }
    out.push(Goal {
        meta_id: main_id,
        ctx: main_ctx,
        target: main_target,
        eff: goal.eff,
    });
    Ok(out)
}

struct CalcAcc {
    carrier: ETerm,
    lhs: ETerm,
    rhs: ETerm,
    proof: ETerm,
    lvls: Box<[Level]>,
}

/// `链 [a = b := p₁; _ = c := p₂; …]`: compose steps by `DEq` transitivity, each link
/// `DEq.rec.{u,0} A b (fun y _ => DEq A a y) h₁ c h₂ : DEq A a c`.
fn calc_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    steps: &[(crate::ast::SExpr, crate::ast::SExpr)],
) -> Result<Vec<Goal>, ElabError> {
    let Some((eq_id, _)) = ectx.find_eq_inductive() else {
        return Err(ElabError::TacticFailed(String::from(
            "calc failed: no equality inductive in scope",
        )));
    };
    let DeclKind::Inductive(eq_info) = &ectx.state.env.get(eq_id).unwrap().kind else {
        unreachable!();
    };
    let eq_rec_id = eq_info.rec_id;
    let mut acc: Option<CalcAcc> = None;
    for (rel, pf) in steps {
        let (rel_t, step) = match (rel, acc.as_ref()) {
            (crate::ast::SExpr::Eq(l, r), Some(prev))
                if matches!(**l, crate::ast::SExpr::Hole(None)) =>
            {
                let (r_t, _) = ectx.check(&mut goal.ctx, r, &prev.carrier, &goal.eff, 0)?;
                let rel_t = mk_eterm_apps(
                    ETerm::Const(eq_id, prev.lvls.clone(), Box::new([])),
                    vec![prev.carrier.clone(), prev.rhs.clone(), r_t.clone()],
                );
                (
                    rel_t,
                    (prev.carrier.clone(), prev.rhs.clone(), r_t, prev.lvls.clone()),
                )
            }
            _ => {
                let (t, _, _) = ectx.infer(&mut goal.ctx, rel, 0)?;
                let norm = eterm_whnf(ectx.state, &goal.ctx, &t, 0)?;
                let (head, args) = unfold_eterm_apps(&norm);
                let ETerm::Const(cid, lvls, _) = head else {
                    return Err(ElabError::TacticFailed(String::from(
                        "calc step is not an equality",
                    )));
                };
                if *cid != eq_id || args.len() != 3 {
                    return Err(ElabError::TacticFailed(String::from(
                        "calc step is not an equality",
                    )));
                }
                let step = (
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                    lvls.clone(),
                );
                (norm.clone(), step)
            }
        };
        let (pf_t, pf_eff) = ectx.check(&mut goal.ctx, pf, &rel_t, &goal.eff, 0)?;
        if !pf_eff.le_taint(&goal.eff) {
            return Err(ElabError::TaintDrop(String::from(
                "calc step proof taint exceeds goal effect",
            )));
        }
        let (carrier, lhs, rhs, lvls) = step;
        acc = Some(match acc.take() {
            None => CalcAcc {
                carrier,
                lhs,
                rhs,
                proof: pf_t,
                lvls,
            },
            Some(prev) => {
                ectx.unify_with_levels(&mut goal.ctx, &prev.rhs, &lhs, 0)?;
                ectx.unify_with_levels(&mut goal.ctx, &prev.carrier, &carrier, 0)?;
                let a = prev.carrier.clone();
                let motive = ETerm::lam_clean(
                    RoleSlot::Value,
                    a.clone(),
                    ETerm::lam_clean(
                        RoleSlot::Proof,
                        mk_eterm_apps(
                            ETerm::Const(eq_id, prev.lvls.clone(), Box::new([])),
                            vec![eterm_shift(&a, 1, 0), eterm_shift(&prev.rhs, 1, 0), ETerm::Var(0)],
                        ),
                        mk_eterm_apps(
                            ETerm::Const(eq_id, prev.lvls.clone(), Box::new([])),
                            vec![eterm_shift(&a, 2, 0), eterm_shift(&prev.lhs, 2, 0), ETerm::Var(1)],
                        ),
                    ),
                );
                let mut rec_lvls = prev.lvls.to_vec();
                rec_lvls.push(Level::Zero);
                let proof = mk_eterm_apps(
                    ETerm::Const(eq_rec_id, rec_lvls.into_boxed_slice(), Box::new([])),
                    vec![
                        a.clone(),
                        prev.rhs.clone(),
                        motive,
                        prev.proof,
                        rhs.clone(),
                        pf_t,
                    ],
                );
                CalcAcc {
                    carrier: a,
                    lhs: prev.lhs,
                    rhs,
                    proof,
                    lvls: prev.lvls,
                }
            }
        });
    }
    let fin = acc.ok_or_else(|| ElabError::TacticFailed(String::from("calc has no steps")))?;
    let total = mk_eterm_apps(
        ETerm::Const(eq_id, fin.lvls.clone(), Box::new([])),
        vec![fin.carrier.clone(), fin.lhs.clone(), fin.rhs.clone()],
    );
    ectx.unify_with_levels(&mut goal.ctx, &total, &goal.target, 0)
        .map_err(|_| {
            ElabError::TacticFailed(format!(
                "calc chain proves {:?}, not the goal {:?}",
                total, goal.target
            ))
        })?;
    ectx.state.metas[goal.meta_id as usize].solution = Some(fin.proof);
    Ok(vec![])
}

const MAX_SIMP_REWRITES: usize = 32;
const SIMP_NF_FUEL: u32 = 64;

/// `化` / `simp [h…]`: bounded `rw` (`DEq.rec`) with the given equations, then
/// definitional normalization; closes `a = a` by `DEq.refl` and `DTrue` by its constructor,
/// otherwise leaves the (definitionally equal) normalized goal.
fn simp_tactic(
    ectx: &mut ElabContext<'_>,
    goal: Goal,
    lemmas: &[crate::ast::SExpr],
) -> Result<Vec<Goal>, ElabError> {
    let mut cur = goal;
    let mut rewrites = 0usize;
    let mut progress = !lemmas.is_empty();
    while progress && rewrites < MAX_SIMP_REWRITES {
        progress = false;
        for lem in lemmas {
            if rewrites >= MAX_SIMP_REWRITES {
                break;
            }
            let snap = ectx.state.snapshot();
            match rewrite_tactic(ectx, cur.clone(), false, lem) {
                Ok(mut gs) if gs.len() == 1 => {
                    cur = gs.remove(0);
                    rewrites += 1;
                    progress = true;
                }
                Ok(_) | Err(_) => ectx.state.restore(snap),
            }
        }
    }
    let mut ctx_facts: Vec<FwdFact> = Vec::new();
    if lemmas.is_empty() {
        collect_ctx_facts_and_unpack(ectx, &mut cur.ctx, &cur.eff, &mut ctx_facts);
        let mut seen_targets = vec![eterm_zonk(&ectx.state.metas, &cur.target)];
        let mut ctx_progress = true;
        while ctx_progress && rewrites < MAX_SIMP_REWRITES {
            ctx_progress = false;
            for f in &ctx_facts {
                if rewrites >= MAX_SIMP_REWRITES {
                    break;
                }
                if !is_deq_fact(ectx, &cur.ctx, &f.ty) {
                    continue;
                }
                let snap = ectx.state.snapshot();
                match rewrite_goal_with_eq_term(
                    ectx,
                    cur.clone(),
                    f.term.clone(),
                    f.ty.clone(),
                    f.eff.clone(),
                    false,
                ) {
                    Ok(mut gs) if gs.len() == 1 => {
                        let next_t = eterm_zonk(&ectx.state.metas, &gs[0].target);
                        if !seen_targets.contains(&next_t) {
                            seen_targets.push(next_t);
                            cur = gs.remove(0);
                            rewrites += 1;
                            ctx_progress = true;
                            break;
                        }
                        ectx.state.restore(snap);
                    }
                    Ok(_) | Err(_) => ectx.state.restore(snap),
                }
            }
        }
    }
    let target_z = eterm_zonk(&ectx.state.metas, &cur.target);
    let mut nctx = cur.ctx.clone();
    let nf = eterm_nf(ectx, &mut nctx, &target_z, SIMP_NF_FUEL)?;
    if let Some(proof) = try_close_trivial(ectx, &mut cur.ctx, &nf)? {
        ectx.state.metas[cur.meta_id as usize].solution = Some(proof);
        return Ok(vec![]);
    }
    if lemmas.is_empty() {
        if let Some(proof) = try_close_eq_by_chain_or_congr(
            ectx,
            &mut cur.ctx,
            &cur.eff,
            &ctx_facts,
            &nf,
        )? {
            ectx.state.metas[cur.meta_id as usize].solution = Some(proof);
            return Ok(vec![]);
        }
    }
    if lemmas.is_empty() && nf == target_z && rewrites == 0 {
        // Fallback: allow reverse orientation of context equalities when forward rewrites made no progress.
        let mut rctx_facts = ctx_facts.clone();
        if rctx_facts.is_empty() {
            collect_ctx_facts_and_unpack(ectx, &mut cur.ctx, &cur.eff, &mut rctx_facts);
        }
        for f in &rctx_facts {
            if !is_deq_fact(ectx, &cur.ctx, &f.ty) {
                continue;
            }
            let snap = ectx.state.snapshot();
            match rewrite_goal_with_eq_term(
                ectx,
                cur.clone(),
                f.term.clone(),
                f.ty.clone(),
                f.eff.clone(),
                true,
            ) {
                Ok(mut gs) if gs.len() == 1 => {
                    let rev_t = gs[0].target.clone();
                    let rev_nf = eterm_nf(ectx, &mut gs[0].ctx, &rev_t, SIMP_NF_FUEL)?;
                    if let Some(proof) = try_close_trivial(ectx, &mut gs[0].ctx, &rev_nf)? {
                        ectx.state.metas[gs[0].meta_id as usize].solution = Some(proof);
                        return Ok(vec![]);
                    }
                }
                _ => ectx.state.restore(snap),
            }
        }
    }
    if lemmas.is_empty() {
        for f in &ctx_facts {
            if has_unsolved_meta(&ectx.state.metas, &f.term) {
                continue;
            }
            let snap = ectx.state.snapshot();
            if ectx.unify_with_levels(&mut cur.ctx, &f.ty, &nf, 0).is_ok() {
                let sol = eterm_zonk(&ectx.state.metas, &f.term);
                if !has_unsolved_meta(&ectx.state.metas, &sol) {
                    ectx.state.metas[cur.meta_id as usize].solution = Some(sol);
                    return Ok(vec![]);
                }
            }
            ectx.state.restore(snap);
        }
    }
    if nf == target_z && rewrites == 0 {
        return Err(ElabError::TacticFailed(String::from(
            "simp / 化 made no progress",
        )));
    }
    let m = ectx
        .state
        .fresh_meta(&cur.ctx, nf.clone(), cur.eff.clone());
    let ETerm::Meta(mid, _) = m else {
        unreachable!();
    };
    ectx.state.metas[cur.meta_id as usize].solution = Some(m);
    Ok(vec![Goal {
        meta_id: mid,
        ctx: cur.ctx,
        target: nf,
        eff: cur.eff,
    }])
}

fn try_close_trivial(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    nf: &ETerm,
) -> Result<Option<ETerm>, ElabError> {
    let (head, args) = unfold_eterm_apps(nf);
    let ETerm::Const(cid, lvls, effs) = head else {
        return Ok(None);
    };
    if let Some((eq_id, refl_id)) = ectx.find_eq_inductive() {
        if *cid == eq_id && args.len() == 3 {
            if args[1] == args[2] || def_eq_no_mutate(ectx, ctx, args[1], args[2]) {
                return Ok(Some(mk_eterm_apps(
                    ETerm::Const(refl_id, lvls.clone(), effs.clone()),
                    vec![args[0].clone(), args[1].clone()],
                )));
            }
            return Ok(None);
        }
    }
    if args.is_empty() {
        if let Some((true_id, intro_id)) = find_true_const(&ectx.state.env) {
            if *cid == true_id {
                return Ok(Some(ETerm::Const(intro_id, Box::new([]), Box::new([]))));
            }
        }
    }
    Ok(None)
}

/// Bounded definitional normal form: WHNF at every node, except that a stuck recursor
/// keeps the original (folded) head so `dadd n 0` stays readable.
pub(crate) fn eterm_nf(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    t: &ETerm,
    fuel: u32,
) -> Result<ETerm, ElabError> {
    if fuel == 0 {
        return Ok(t.clone());
    }
    let w = eterm_whnf(ectx.state, ctx, t, 0)?;
    let stuck = {
        let (h, _) = unfold_eterm_apps(&w);
        matches!(h, ETerm::Const(id, ..)
            if matches!(ectx.state.env.get(*id).map(|d| &d.kind), Some(DeclKind::Recursor(_))))
    };
    let base = if stuck { t.clone() } else { w };
    match &base {
        ETerm::App(..) => {
            let (h, args) = unfold_eterm_apps(&base);
            let h = h.clone();
            let args: Vec<ETerm> = args.into_iter().cloned().collect();
            let mut out = Vec::with_capacity(args.len());
            for a in &args {
                out.push(eterm_nf(ectx, ctx, a, fuel - 1)?);
            }
            Ok(mk_eterm_apps(h, out))
        }
        ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => {
            let d = eterm_nf(ectx, ctx, dom, fuel - 1)?;
            ctx.push(LocalBinder {
                name: String::from("_nf"),
                role: *role,
                ty: (**dom).clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            let c = eterm_nf(ectx, ctx, cod, fuel - 1);
            ctx.pop();
            Ok(ETerm::Pi {
                role: *role,
                dom_eff: dom_eff.clone(),
                latent_eff: latent_eff.clone(),
                dom: Box::new(d),
                cod: Box::new(c?),
            })
        }
        ETerm::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => {
            let d = eterm_nf(ectx, ctx, dom, fuel - 1)?;
            ctx.push(LocalBinder {
                name: String::from("_nf"),
                role: *role,
                ty: (**dom).clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            let b = eterm_nf(ectx, ctx, body, fuel - 1);
            ctx.pop();
            Ok(ETerm::Lam {
                role: *role,
                dom_eff: dom_eff.clone(),
                capture_eff: capture_eff.clone(),
                dom: Box::new(d),
                body: Box::new(b?),
            })
        }
        _ => Ok(base),
    }
}

fn elim_tactic(
    ectx: &mut ElabContext<'_>,
    goal: Goal,
    scrut_expr: &crate::ast::SExpr,
    keep_ih: bool,
) -> Result<Vec<Goal>, ElabError> {
    let (scrut_t, scrut_ty, scrut_eff) = ectx.infer(&mut goal.ctx.clone(), scrut_expr, 0)?;
    let scrut_name = match scrut_expr {
        crate::ast::SExpr::Ident { name, .. } => name.clone(),
        _ => String::from("x"),
    };
    let (goals, _) = elim_eterm_inner(ectx, goal, scrut_t, scrut_ty, scrut_eff, &scrut_name, keep_ih, None)?;
    Ok(goals)
}

fn elim_eterm_inner(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    scrut_t: ETerm,
    scrut_ty: ETerm,
    scrut_eff: TaintEffect,
    scrut_name: &str,
    keep_ih: bool,
    custom_field_names: Option<&[Vec<String>]>,
) -> Result<(Vec<Goal>, Vec<(usize, usize)>), ElabError> {
    if !scrut_eff.le_taint(&goal.eff) {
        return Err(ElabError::TaintDrop(String::from(
            "scrutinee taint exceeds goal effect",
        )));
    }
    let norm_ty = eterm_whnf(ectx.state, &goal.ctx, &scrut_ty, 0)?;
    let (head, s_args_ref) = unfold_eterm_apps(&norm_ty);
    let ETerm::Const(ind_id, ind_lvls, ind_effs) = head.clone() else {
        return Err(ElabError::TacticFailed(String::from(
            "cases/induction scrutinee does not have inductive type",
        )));
    };
    let s_args: Vec<ETerm> = s_args_ref.into_iter().cloned().collect();
    let ind_decl = ectx
        .state
        .env
        .get(ind_id)
        .ok_or_else(|| ElabError::TacticFailed(String::from("unknown inductive")))?
        .clone();
    let DeclKind::Inductive(ind_info) = &ind_decl.kind else {
        return Err(ElabError::TacticFailed(String::from(
            "scrutinee head is not an inductive type",
        )));
    };
    if s_args.len() != (ind_info.num_params + ind_info.num_indices) as usize {
        return Err(ElabError::TacticFailed(String::from(
            "inductive type is under-applied",
        )));
    }

    let (target_sort, _) = ectx.infer_eterm_type(&mut goal.ctx, &goal.target, 0)?;
    let ETerm::Sort(motive_lvl) = eterm_whnf(ectx.state, &goal.ctx, &target_sort, 0)? else {
        return Err(ElabError::TacticFailed(String::from(
            "goal is not a well-sorted type",
        )));
    };
    let target_is_prop = level_is_always_zero(&motive_lvl, &mut ectx.state.budget)?;
    if !ind_info.allows_large_elim && !target_is_prop {
        return Err(ElabError::SubsingletonForbidden(String::from(
            "cannot eliminate non-subsingleton Prop inductive into Type",
        )));
    }

    let mut rec_lvls = ind_lvls.to_vec();
    if ind_info.allows_large_elim {
        rec_lvls.push(motive_lvl.clone());
    }
    let rec_decl = ectx.state.env.get(ind_info.rec_id).unwrap().clone();
    let mut rec_ty = term_to_eterm(&rec_decl.ty.inst_levels_and_effs(
        &rec_lvls,
        &ind_effs,
        &mut ectx.state.budget,
    )?);

    let np = ind_info.num_params as usize;
    let ni = ind_info.num_indices as usize;
    let s_params = &s_args[..np];
    let s_indices = &s_args[np..];

    // Peel `params` from `rec_ty`
    for p in s_params {
        let ETerm::Pi { cod, .. } = eterm_whnf(ectx.state, &goal.ctx, &rec_ty, 0)? else {
            return Err(ElabError::TacticFailed(String::from(
                "recursor parameter telescope mismatch",
            )));
        };
        rec_ty = eterm_subst_top(&cod, p);
    }

    // Peel `motive` binder from `rec_ty`
    let ETerm::Pi {
        dom: motive_ty,
        cod: after_motive_cod,
        ..
    } = eterm_whnf(ectx.state, &goal.ctx, &rec_ty, 0)?
    else {
        return Err(ElabError::TacticFailed(String::from(
            "recursor missing motive binder",
        )));
    };

    // Unpack motive binders (`ni` indices + `1` major)
    let mut m_cursor = *motive_ty;
    let mut m_binders = Vec::with_capacity(ni + 1);
    let mut m_ctx = goal.ctx.clone();
    for _ in 0..=ni {
        let ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } = eterm_whnf(ectx.state, &m_ctx, &m_cursor, 0)?
        else {
            return Err(ElabError::TacticFailed(String::from(
                "motive telescope mismatch",
            )));
        };
        m_binders.push((role, dom_eff.clone(), latent_eff, (*dom).clone()));
        m_ctx.push(LocalBinder {
            name: String::from("_m"),
            role,
            ty: *dom,
            eff: dom_eff,
            val: None,
        });
        m_cursor = *cod;
    }

    // Abstract `scrut_t` (if it's a local variable) and `s_indices` from `goal.target`.
    let mut motive_body = eterm_shift(&goal.target, (ni + 1) as u32, 0);
    if let ETerm::Var(v) = scrut_t {
        let shifted_v = v + (ni as u32) + 1;
        motive_body = replace_eterm(&motive_body, &ETerm::Var(shifted_v), &ETerm::Var(0));
    }
    for (j, sidx) in s_indices.iter().enumerate() {
        if let ETerm::Var(v) = sidx {
            let shifted_v = v + (ni as u32) + 1;
            let idx_var = ETerm::Var((ni - j) as u32);
            if ETerm::Var(shifted_v) != eterm_shift(&scrut_t, (ni + 1) as u32, 0) {
                motive_body = replace_eterm(&motive_body, &ETerm::Var(shifted_v), &idx_var);
            }
        }
    }

    let mut motive = motive_body;
    for (idx, (role, dom_eff, _lat, dom)) in m_binders.into_iter().enumerate().rev() {
        let cap = {
            let tmp_ctx = &m_ctx[..goal.ctx.len() + idx];
            let mut fvs_ctx = m_ctx[..goal.ctx.len() + idx + 1].to_vec();
            let (_, beff) = ectx.infer_eterm_type(&mut fvs_ctx, &motive, 0)?;
            ectx.compute_outer_capture(tmp_ctx, &motive)?.join(&beff)?
        };
        motive = ETerm::Lam {
            role,
            dom_eff,
            capture_eff: cap,
            dom: Box::new(dom),
            body: Box::new(motive),
        };
    }

    rec_ty = eterm_subst_top(&after_motive_cod, &motive);

    // Peel each minor premise and build subgoal
    let mut minor_terms = Vec::with_capacity(ind_info.ctor_ids.len());
    let mut subgoals = Vec::with_capacity(ind_info.ctor_ids.len());
    let mut branch_spans = Vec::with_capacity(ind_info.ctor_ids.len());
    let base_ctx_len = goal.ctx.len();

    for (ctor_pos, &cid) in ind_info.ctor_ids.iter().enumerate() {
        let ctor_decl = ectx.state.env.get(cid).unwrap().clone();
        let DeclKind::Ctor(cinfo) = &ctor_decl.kind else {
            unreachable!();
        };
        let ETerm::Pi {
            dom: minor_ty,
            cod: next_rec_cod,
            ..
        } = eterm_whnf(ectx.state, &goal.ctx, &rec_ty, 0)?
        else {
            return Err(ElabError::TacticFailed(String::from(
                "recursor missing minor premise",
            )));
        };

        let nf = cinfo.num_fields as usize;
        let nrec = cinfo.rec_fields.len();
        let total_binders = nf + nrec;
        let mut minor_cursor = *minor_ty;
        let mut minor_ctx = goal.ctx.clone();
        let mut minor_binders = Vec::with_capacity(total_binders);

        for b_idx in 0..total_binders {
            let ETerm::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } = eterm_whnf(ectx.state, &minor_ctx, &minor_cursor, 0)?
            else {
                return Err(ElabError::TacticFailed(String::from(
                    "minor premise binder mismatch",
                )));
            };
            let bname = if b_idx < nf {
                if let Some(custom) = custom_field_names.and_then(|branches| branches.get(ctor_pos)).and_then(|ns| ns.get(b_idx)) {
                    custom.clone()
                } else if b_idx == 0 && total_binders > 1 && cinfo.rec_fields.len() == 1 {
                    String::from(scrut_name)
                } else if nf == 1 {
                    String::from("h")
                } else {
                    format!("f{}", b_idx)
                }
            } else {
                let ih_idx = b_idx - nf;
                if ih_idx == 0 {
                    String::from("ih")
                } else {
                    format!("ih{}", ih_idx)
                }
            };
            let exposed_name = if !keep_ih && b_idx >= nf {
                format!("_unused_ih_{}", b_idx - nf)
            } else {
                bname
            };
            minor_binders.push((role, dom_eff.clone(), latent_eff, (*dom).clone()));
            minor_ctx.push(LocalBinder {
                name: exposed_name,
                role,
                ty: *dom,
                eff: dom_eff,
                val: None,
            });
            minor_cursor = *cod;
        }

        let sub_meta = ectx
            .state
            .fresh_meta(&minor_ctx, minor_cursor.clone(), goal.eff.clone());
        let ETerm::Meta(sub_id, _) = sub_meta else {
            unreachable!();
        };
        subgoals.push(Goal {
            meta_id: sub_id,
            ctx: minor_ctx,
            target: minor_cursor,
            eff: goal.eff.clone(),
        });

        let mut minor_term = sub_meta;
        for (role, dom_eff, _lat, dom) in minor_binders.into_iter().rev() {
            minor_term = ETerm::Lam {
                role,
                dom_eff,
                capture_eff: goal.eff.clone(),
                dom: Box::new(dom),
                body: Box::new(minor_term),
            };
        }
        rec_ty = eterm_subst_top(&next_rec_cod, &minor_term);
        minor_terms.push(minor_term);
        branch_spans.push((base_ctx_len, nf));
    }

    let mut rec_args = Vec::with_capacity(np + 1 + minor_terms.len() + ni + 1);
    rec_args.extend_from_slice(s_params);
    rec_args.push(motive);
    rec_args.extend(minor_terms);
    rec_args.extend_from_slice(s_indices);
    rec_args.push(scrut_t);

    let proof = mk_eterm_apps(
        ETerm::Const(
            ind_info.rec_id,
            rec_lvls.into_boxed_slice(),
            ind_effs,
        ),
        rec_args,
    );
    ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
    Ok((subgoals, branch_spans))
}

fn rewrite_tactic(
    ectx: &mut ElabContext<'_>,
    goal: Goal,
    rev: bool,
    eq_expr: &crate::ast::SExpr,
) -> Result<Vec<Goal>, ElabError> {
    let (eq_t, eq_ty, eq_eff) = ectx.infer(&mut goal.ctx.clone(), eq_expr, 0)?;
    rewrite_goal_with_eq_term(ectx, goal, eq_t, eq_ty, eq_eff, rev)
}

fn build_sym_eq_term(
    eq_id: ConstId,
    refl_id: ConstId,
    eq_rec_id: ConstId,
    eq_lvls: &[Level],
    eq_effs: &[TaintEffect],
    carrier_ty: &ETerm,
    lhs: &ETerm,
    rhs: &ETerm,
    eq_eff: &TaintEffect,
    eq_t: ETerm,
) -> ETerm {
    let sym_motive = ETerm::Lam {
        role: RoleSlot::Value,
        dom_eff: TaintEffect::clean_s1(),
        capture_eff: eq_eff.clone(),
        dom: Box::new(carrier_ty.clone()),
        body: Box::new(ETerm::Lam {
            role: RoleSlot::Proof,
            dom_eff: TaintEffect::clean_s1(),
            capture_eff: eq_eff.clone(),
            dom: Box::new(mk_eterm_apps(
                ETerm::Const(eq_id, eq_lvls.to_vec().into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
                vec![
                    eterm_shift(carrier_ty, 1, 0),
                    eterm_shift(lhs, 1, 0),
                    ETerm::Var(0),
                ],
            )),
            body: Box::new(mk_eterm_apps(
                ETerm::Const(eq_id, eq_lvls.to_vec().into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
                vec![
                    eterm_shift(carrier_ty, 2, 0),
                    ETerm::Var(1),
                    eterm_shift(lhs, 2, 0),
                ],
            )),
        }),
    };
    let mut rec_lvls_prop = eq_lvls.to_vec();
    rec_lvls_prop.push(Level::Zero);
    let refl_lhs = mk_eterm_apps(
        ETerm::Const(refl_id, eq_lvls.to_vec().into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
        vec![carrier_ty.clone(), lhs.clone()],
    );
    mk_eterm_apps(
        ETerm::Const(eq_rec_id, rec_lvls_prop.into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
        vec![
            carrier_ty.clone(),
            lhs.clone(),
            sym_motive,
            refl_lhs,
            rhs.clone(),
            eq_t,
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn build_eq_trans_term(
    eq_id: ConstId,
    eq_rec_id: ConstId,
    eq_lvls: &[Level],
    eq_effs: &[TaintEffect],
    carrier_ty: &ETerm,
    a: &ETerm,
    b: &ETerm,
    c: &ETerm,
    eff: &TaintEffect,
    p_ab: ETerm,
    p_bc: ETerm,
) -> ETerm {
    let trans_motive = ETerm::Lam {
        role: RoleSlot::Value,
        dom_eff: TaintEffect::clean_s1(),
        capture_eff: eff.clone(),
        dom: Box::new(carrier_ty.clone()),
        body: Box::new(ETerm::Lam {
            role: RoleSlot::Proof,
            dom_eff: TaintEffect::clean_s1(),
            capture_eff: eff.clone(),
            dom: Box::new(mk_eterm_apps(
                ETerm::Const(
                    eq_id,
                    eq_lvls.to_vec().into_boxed_slice(),
                    eq_effs.to_vec().into_boxed_slice(),
                ),
                vec![
                    eterm_shift(carrier_ty, 1, 0),
                    eterm_shift(b, 1, 0),
                    ETerm::Var(0),
                ],
            )),
            body: Box::new(mk_eterm_apps(
                ETerm::Const(
                    eq_id,
                    eq_lvls.to_vec().into_boxed_slice(),
                    eq_effs.to_vec().into_boxed_slice(),
                ),
                vec![
                    eterm_shift(carrier_ty, 2, 0),
                    eterm_shift(a, 2, 0),
                    ETerm::Var(1),
                ],
            )),
        }),
    };
    let mut rec_lvls_prop = eq_lvls.to_vec();
    rec_lvls_prop.push(Level::Zero);
    mk_eterm_apps(
        ETerm::Const(
            eq_rec_id,
            rec_lvls_prop.into_boxed_slice(),
            eq_effs.to_vec().into_boxed_slice(),
        ),
        vec![
            carrier_ty.clone(),
            b.clone(),
            trans_motive,
            p_ab,
            c.clone(),
            p_bc,
        ],
    )
}

#[derive(Clone)]
struct EqEdge {
    carrier: ETerm,
    lhs: ETerm,
    rhs: ETerm,
    proof: ETerm,
    eff: TaintEffect,
}

fn collect_eq_edges(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    goal_eff: &TaintEffect,
    facts: &[FwdFact],
    eq_id: ConstId,
    refl_id: ConstId,
    eq_rec_id: ConstId,
) -> Vec<EqEdge> {
    let mut edges = Vec::new();
    for f in facts {
        if !f.eff.le_taint(goal_eff) || has_unsolved_meta(&ectx.state.metas, &f.term) {
            continue;
        }
        let Ok(wn) = eterm_whnf(ectx.state, ctx, &f.ty, 0) else {
            continue;
        };
        let (h, args) = unfold_eterm_apps(&wn);
        let ETerm::Const(cid, lvls, effs) = h else {
            continue;
        };
        if *cid != eq_id || args.len() != 3 {
            continue;
        }
        if has_unsolved_meta(&ectx.state.metas, args[1])
            || has_unsolved_meta(&ectx.state.metas, args[2])
        {
            continue;
        }
        edges.push(EqEdge {
            carrier: args[0].clone(),
            lhs: args[1].clone(),
            rhs: args[2].clone(),
            proof: f.term.clone(),
            eff: f.eff.clone(),
        });
        let sym_pf = build_sym_eq_term(
            eq_id,
            refl_id,
            eq_rec_id,
            lvls,
            effs,
            args[0],
            args[1],
            args[2],
            &f.eff,
            f.term.clone(),
        );
        edges.push(EqEdge {
            carrier: args[0].clone(),
            lhs: args[2].clone(),
            rhs: args[1].clone(),
            proof: sym_pf,
            eff: f.eff.clone(),
        });
    }
    edges
}

#[allow(clippy::too_many_arguments)]
fn prove_eq_via_bfs(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    edges: &[EqEdge],
    eq_id: ConstId,
    eq_rec_id: ConstId,
    eq_lvls: &[Level],
    eq_effs: &[TaintEffect],
    carrier: &ETerm,
    start: &ETerm,
    target: &ETerm,
) -> Option<(ETerm, TaintEffect)> {
    let mut visited: Vec<ETerm> = alloc::vec![start.clone()];
    let mut parent: Vec<(usize, Option<usize>)> = alloc::vec![(0, None)];
    let mut head = 0usize;
    let mut found_idx: Option<usize> = None;

    while head < visited.len() && visited.len() < 48 {
        let cur = visited[head].clone();
        for (ei, e) in edges.iter().enumerate() {
            if !def_eq_no_mutate(ectx, ctx, &e.carrier, carrier) {
                continue;
            }
            if !def_eq_no_mutate(ectx, ctx, &cur, &e.lhs) {
                continue;
            }
            if def_eq_no_mutate(ectx, ctx, &e.rhs, target) {
                visited.push(e.rhs.clone());
                parent.push((head, Some(ei)));
                found_idx = Some(visited.len() - 1);
                break;
            }
            if !visited.iter().any(|v| def_eq_no_mutate(ectx, ctx, v, &e.rhs)) {
                visited.push(e.rhs.clone());
                parent.push((head, Some(ei)));
            }
        }
        if found_idx.is_some() {
            break;
        }
        head += 1;
    }

    let mut idx = found_idx?;
    let mut step_edges: Vec<&EqEdge> = Vec::new();
    while let (prev, Some(ei)) = parent[idx] {
        step_edges.push(&edges[ei]);
        idx = prev;
    }
    if step_edges.is_empty() {
        return None;
    }
    step_edges.reverse();
    let mut acc_rhs = step_edges[0].rhs.clone();
    let mut acc_pf = step_edges[0].proof.clone();
    let mut acc_eff = step_edges[0].eff.clone();
    for e in step_edges.iter().skip(1) {
        acc_eff = acc_eff.join(&e.eff).ok()?;
        acc_pf = build_eq_trans_term(
            eq_id,
            eq_rec_id,
            eq_lvls,
            eq_effs,
            carrier,
            start,
            &acc_rhs,
            &e.rhs,
            &acc_eff,
            acc_pf,
            e.proof.clone(),
        );
        acc_rhs = e.rhs.clone();
    }
    Some((acc_pf, acc_eff))
}

#[allow(clippy::too_many_arguments)]
fn prove_eq_rec(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    goal_eff: &TaintEffect,
    edges: &[EqEdge],
    eq_id: ConstId,
    refl_id: ConstId,
    eq_rec_id: ConstId,
    eq_lvls: &[Level],
    eq_effs: &[TaintEffect],
    carrier: &ETerm,
    lhs: &ETerm,
    rhs: &ETerm,
    fuel: u32,
) -> Option<(ETerm, TaintEffect)> {
    if lhs == rhs || def_eq_no_mutate(ectx, ctx, lhs, rhs) {
        return Some((
            mk_eterm_apps(
                ETerm::Const(
                    refl_id,
                    eq_lvls.to_vec().into_boxed_slice(),
                    eq_effs.to_vec().into_boxed_slice(),
                ),
                vec![carrier.clone(), lhs.clone()],
            ),
            TaintEffect::clean_s1(),
        ));
    }
    if let Some((pf, eff)) = prove_eq_via_bfs(
        ectx, ctx, edges, eq_id, eq_rec_id, eq_lvls, eq_effs, carrier, lhs, rhs,
    ) {
        return Some((pf, eff));
    }
    if fuel == 0 {
        return None;
    }

    // Structural congruence lifting (`congrArg`): try raw apps first (keeps struct projections intact),
    // then WHNF-reduced apps.
    let mut candidates = alloc::vec![(lhs.clone(), rhs.clone())];
    if let (Ok(wl), Ok(wr)) = (
        eterm_whnf(ectx.state, ctx, lhs, 0),
        eterm_whnf(ectx.state, ctx, rhs, 0),
    ) {
        if wl != *lhs || wr != *rhs {
            candidates.push((wl, wr));
        }
    }

    for (cl, cr) in candidates {
        let (hl, al_ref) = unfold_eterm_apps(&cl);
        let (hr, ar_ref) = unfold_eterm_apps(&cr);
        if al_ref.is_empty() || al_ref.len() != ar_ref.len() {
            continue;
        }
        if !def_eq_no_mutate(ectx, ctx, hl, hr) {
            continue;
        }
        let al: Vec<ETerm> = al_ref.into_iter().cloned().collect();
        let ar: Vec<ETerm> = ar_ref.into_iter().cloned().collect();
        let mut cur_args = al.clone();
        let mut cur_term = cl.clone();
        let mut acc_pf: Option<ETerm> = None;
        let mut acc_eff = TaintEffect::clean_s1();
        let mut step_failed = false;

        for i in 0..al.len() {
            if def_eq_no_mutate(ectx, ctx, &cur_args[i], &ar[i]) {
                cur_args[i] = ar[i].clone();
                cur_term = mk_eterm_apps(hl.clone(), cur_args.clone());
                continue;
            }
            // Infer domain type of argument i from `mk_eterm_apps(hl, cur_args[..i])`
            let prefix_term = mk_eterm_apps(hl.clone(), cur_args[..i].to_vec());
            let Ok((prefix_ty, _)) = ectx.infer_eterm_type(ctx, &prefix_term, 0) else {
                step_failed = true;
                break;
            };
            let Ok(ETerm::Pi { dom: dom_i, .. }) = eterm_whnf(ectx.state, ctx, &prefix_ty, 0) else {
                step_failed = true;
                break;
            };
            let Ok((dom_sort, _)) = ectx.infer_eterm_type(ctx, &dom_i, 0) else {
                step_failed = true;
                break;
            };
            let Ok(ETerm::Sort(dom_lvl)) = eterm_whnf(ectx.state, ctx, &dom_sort, 0) else {
                step_failed = true;
                break;
            };
            let dom_u = ectx.zonk_level(&dom_lvl, true);
            let mut slot_args_in_lam: Vec<ETerm> = cur_args
                .iter()
                .enumerate()
                .map(|(j, a)| {
                    if j == i {
                        ETerm::Var(1)
                    } else {
                        eterm_shift(a, 2, 0)
                    }
                })
                .collect();
            let app_in_motive = mk_eterm_apps(eterm_shift(hl, 2, 0), core::mem::take(&mut slot_args_in_lam));
            let next_term = {
                let mut next_args = cur_args.clone();
                next_args[i] = ar[i].clone();
                mk_eterm_apps(hl.clone(), next_args)
            };
            // Verify `fun z : dom_i => mk_eterm_apps(hl, ... z ...)` is well-typed with non-dependent codomain == carrier
            let mut chk_args: Vec<ETerm> = cur_args
                .iter()
                .enumerate()
                .map(|(j, a)| {
                    if j == i {
                        ETerm::Var(0)
                    } else {
                        eterm_shift(a, 1, 0)
                    }
                })
                .collect();
            let lam_check = ETerm::lam_clean(
                RoleSlot::Value,
                (*dom_i).clone(),
                mk_eterm_apps(eterm_shift(hl, 1, 0), core::mem::take(&mut chk_args)),
            );
            let Ok((lam_ty, lam_eff)) = ectx.infer_eterm_type(ctx, &lam_check, 0) else {
                step_failed = true;
                break;
            };
            if !lam_eff.le_taint(goal_eff) {
                step_failed = true;
                break;
            }
            let ETerm::Pi { cod, .. } = lam_ty else {
                step_failed = true;
                break;
            };
            let Some(out_ty) = unshift_if_closed_above(&cod, 1) else {
                step_failed = true;
                break;
            };
            if !def_eq_no_mutate(ectx, ctx, &out_ty, carrier) {
                step_failed = true;
                break;
            }
            let dom_lvls = [dom_u];
            let dom_effs: [TaintEffect; 0] = [];
            let Some((arg_pf, arg_eff)) = prove_eq_rec(
                ectx,
                ctx,
                goal_eff,
                edges,
                eq_id,
                refl_id,
                eq_rec_id,
                &dom_lvls,
                &dom_effs,
                &dom_i,
                &cur_args[i],
                &ar[i],
                fuel - 1,
            ) else {
                step_failed = true;
                break;
            };
            let Ok(step_eff) = lam_eff.join(&arg_eff) else {
                step_failed = true;
                break;
            };
            if !step_eff.le_taint(goal_eff) {
                step_failed = true;
                break;
            }
            let cong_motive = ETerm::Lam {
                role: RoleSlot::Value,
                dom_eff: TaintEffect::clean_s1(),
                capture_eff: step_eff.clone(),
                dom: Box::new((*dom_i).clone()),
                body: Box::new(ETerm::Lam {
                    role: RoleSlot::Proof,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: step_eff.clone(),
                    dom: Box::new(mk_eterm_apps(
                        ETerm::Const(eq_id, alloc::vec![dom_lvls[0].clone()].into_boxed_slice(), Box::new([])),
                        vec![
                            eterm_shift(&dom_i, 1, 0),
                            eterm_shift(&cur_args[i], 1, 0),
                            ETerm::Var(0),
                        ],
                    )),
                    body: Box::new(mk_eterm_apps(
                        ETerm::Const(
                            eq_id,
                            eq_lvls.to_vec().into_boxed_slice(),
                            eq_effs.to_vec().into_boxed_slice(),
                        ),
                        vec![
                            eterm_shift(carrier, 2, 0),
                            eterm_shift(&cur_term, 2, 0),
                            app_in_motive,
                        ],
                    )),
                }),
            };
            let step_pf = mk_eterm_apps(
                ETerm::Const(
                    eq_rec_id,
                    alloc::vec![dom_lvls[0].clone(), Level::Zero].into_boxed_slice(),
                    Box::new([]),
                ),
                vec![
                    (*dom_i).clone(),
                    cur_args[i].clone(),
                    cong_motive,
                    mk_eterm_apps(
                        ETerm::Const(
                            refl_id,
                            eq_lvls.to_vec().into_boxed_slice(),
                            eq_effs.to_vec().into_boxed_slice(),
                        ),
                        vec![carrier.clone(), cur_term.clone()],
                    ),
                    ar[i].clone(),
                    arg_pf,
                ],
            );
            acc_eff = match acc_eff.join(&step_eff) {
                Ok(e) => e,
                Err(_) => {
                    step_failed = true;
                    break;
                }
            };
            acc_pf = Some(match acc_pf {
                None => step_pf,
                Some(prev_pf) => build_eq_trans_term(
                    eq_id,
                    eq_rec_id,
                    eq_lvls,
                    eq_effs,
                    carrier,
                    &cl,
                    &cur_term,
                    &next_term,
                    &acc_eff,
                    prev_pf,
                    step_pf,
                ),
            });
            cur_args[i] = ar[i].clone();
            cur_term = next_term;
        }

        if !step_failed {
            if let Some(pf) = acc_pf {
                return Some((pf, acc_eff));
            }
        }
    }

    None
}

fn try_close_eq_by_chain_or_congr(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    goal_eff: &TaintEffect,
    facts: &[FwdFact],
    target: &ETerm,
) -> Result<Option<ETerm>, ElabError> {
    let Some((eq_id, refl_id)) = ectx.find_eq_inductive() else {
        return Ok(None);
    };
    let DeclKind::Inductive(eq_info) = &ectx.state.env.get(eq_id).unwrap().kind else {
        return Ok(None);
    };
    let eq_rec_id = eq_info.rec_id;
    let wn = eterm_whnf(ectx.state, ctx, target, 0)?;
    let (h, args) = unfold_eterm_apps(&wn);
    let ETerm::Const(cid, eq_lvls, eq_effs) = h else {
        return Ok(None);
    };
    if *cid != eq_id || args.len() != 3 {
        return Ok(None);
    }
    let edges = collect_eq_edges(ectx, ctx, goal_eff, facts, eq_id, refl_id, eq_rec_id);
    if let Some((pf, eff)) = prove_eq_rec(
        ectx, ctx, goal_eff, &edges, eq_id, refl_id, eq_rec_id, eq_lvls, eq_effs, args[0],
        args[1], args[2], 3,
    ) {
        if eff.le_taint(goal_eff) {
            return Ok(Some(pf));
        }
    }
    Ok(None)
}

fn rewrite_goal_with_eq_term(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    eq_t: ETerm,
    eq_ty: ETerm,
    eq_eff: TaintEffect,
    rev: bool,
) -> Result<Vec<Goal>, ElabError> {
    if !eq_eff.le_taint(&goal.eff) {
        return Err(ElabError::TaintDrop(String::from(
            "rewrite equality taint exceeds goal effect",
        )));
    }
    let Some((eq_id, refl_id)) = ectx.find_eq_inductive() else {
        return Err(ElabError::TacticFailed(String::from(
            "rw failed: no equality inductive in scope",
        )));
    };
    let DeclKind::Inductive(eq_info) = &ectx.state.env.get(eq_id).unwrap().kind else {
        unreachable!();
    };
    let eq_rec_id = eq_info.rec_id;

    let norm_eq_ty = eterm_whnf(ectx.state, &goal.ctx, &eq_ty, 0)?;
    let (head, args) = unfold_eterm_apps(&norm_eq_ty);
    let ETerm::Const(cid, eq_lvls, eq_effs) = head.clone() else {
        return Err(ElabError::TacticFailed(String::from(
            "rw argument is not an equality",
        )));
    };
    if cid != eq_id || args.len() != 3 {
        return Err(ElabError::TacticFailed(String::from(
            "rw argument is not an equality",
        )));
    }
    let carrier_ty = args[0].clone();
    let lhs = args[1].clone();
    let rhs = args[2].clone();

    let (needle, replacement, transport_eq, from_pt, to_pt) = if !rev {
        // Prove goal[lhs] from goal[rhs] by first building `sym_eq : DEq A rhs lhs`.
        let sym_eq = build_sym_eq_term(
            eq_id,
            refl_id,
            eq_rec_id,
            &eq_lvls,
            &eq_effs,
            &carrier_ty,
            &lhs,
            &rhs,
            &eq_eff,
            eq_t,
        );
        (lhs, rhs.clone(), sym_eq, rhs, args[1].clone())
    } else {
        (rhs, lhs.clone(), eq_t, lhs, args[2].clone())
    };

    // Search `goal.target` (with definitional equality & WHNF unfolding) for `needle`.
    let (body_with_y, new_target, found) =
        rewrite_replace_both(ectx, &mut goal.ctx, &goal.target, &needle, &replacement, 0)?;
    if !found {
        return Err(ElabError::TacticFailed(format!(
            "rw failed: pattern {:?} not found in goal",
            needle
        )));
    }
    let (target_sort, _) = ectx.infer_eterm_type(&mut goal.ctx, &new_target, 0)?;
    let ETerm::Sort(motive_lvl) = eterm_whnf(ectx.state, &goal.ctx, &target_sort, 0)? else {
        return Err(ElabError::TacticFailed(String::from("goal not a Sort")));
    };
    let sub_meta = ectx
        .state
        .fresh_meta(&goal.ctx, new_target.clone(), goal.eff.clone());
    let ETerm::Meta(sub_id, _) = sub_meta else {
        unreachable!();
    };

    let motive = ETerm::Lam {
        role: RoleSlot::Value,
        dom_eff: TaintEffect::clean_s1(),
        capture_eff: goal.eff.clone(),
        dom: Box::new(carrier_ty.clone()),
        body: Box::new(ETerm::Lam {
            role: RoleSlot::Proof,
            dom_eff: TaintEffect::clean_s1(),
            capture_eff: goal.eff.clone(),
            dom: Box::new(mk_eterm_apps(
                ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
                vec![
                    eterm_shift(&carrier_ty, 1, 0),
                    eterm_shift(&from_pt, 1, 0),
                    ETerm::Var(0),
                ],
            )),
            body: Box::new(body_with_y),
        }),
    };

    let mut rec_lvls = eq_lvls.to_vec();
    rec_lvls.push(motive_lvl);
    let proof = mk_eterm_apps(
        ETerm::Const(eq_rec_id, rec_lvls.into_boxed_slice(), eq_effs),
        vec![carrier_ty, from_pt, motive, sub_meta, to_pt, transport_eq],
    );
    ectx.state.metas[goal.meta_id as usize].solution = Some(proof);

    Ok(vec![Goal {
        meta_id: sub_id,
        ctx: goal.ctx,
        target: new_target,
        eff: goal.eff,
    }])
}

fn def_eq_no_mutate(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    a: &ETerm,
    b: &ETerm,
) -> bool {
    if a == b {
        return true;
    }
    if !matches!(a, ETerm::App(..) | ETerm::Const(..) | ETerm::Let { .. }) {
        return false;
    }
    if crate::unify::has_unsolved_meta(&ectx.state.metas, a)
        || crate::unify::has_unsolved_meta(&ectx.state.metas, b)
    {
        return false;
    }
    let snap = ectx.state.snapshot();
    let ok = ectx.unify_with_levels(ctx, a, b, 0).is_ok();
    ectx.state.restore(snap);
    ok
}

fn rewrite_replace_both(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    haystack: &ETerm,
    needle: &ETerm,
    repl: &ETerm,
    bdepth: u32,
) -> Result<(ETerm, ETerm, bool), ElabError> {
    if def_eq_no_mutate(ectx, ctx, haystack, needle) {
        return Ok((ETerm::Var(1 + bdepth), repl.clone(), true));
    }

    match haystack {
        ETerm::Sort(_) | ETerm::Var(_) => {
            Ok((eterm_shift(haystack, 2, bdepth), haystack.clone(), false))
        }
        ETerm::Const(..) => {
            let whnf = eterm_whnf(ectx.state, ctx, haystack, 0)?;
            if whnf != *haystack {
                return rewrite_replace_both(ectx, ctx, &whnf, needle, repl, bdepth);
            }
            Ok((eterm_shift(haystack, 2, bdepth), haystack.clone(), false))
        }
        ETerm::Meta(id, args) => {
            let mut m_y = Vec::with_capacity(args.len());
            let mut m_n = Vec::with_capacity(args.len());
            let mut any = false;
            for a in args {
                let (ay, an, f) = rewrite_replace_both(ectx, ctx, a, needle, repl, bdepth)?;
                any |= f;
                m_y.push(ay);
                m_n.push(an);
            }
            Ok((ETerm::Meta(*id, m_y), ETerm::Meta(*id, m_n), any))
        }
        ETerm::App(f, a) => {
            let (fy, fn_, f1) = rewrite_replace_both(ectx, ctx, f, needle, repl, bdepth)?;
            let (ay, an, f2) = rewrite_replace_both(ectx, ctx, a, needle, repl, bdepth)?;
            if f1 || f2 {
                return Ok((ETerm::app(fy, ay), ETerm::app(fn_, an), true));
            }
            let whnf = eterm_whnf(ectx.state, ctx, haystack, 0)?;
            if whnf != *haystack {
                return rewrite_replace_both(ectx, ctx, &whnf, needle, repl, bdepth);
            }
            Ok((ETerm::app(fy, ay), ETerm::app(fn_, an), false))
        }
        ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => {
            let (dy, dn, f1) = rewrite_replace_both(ectx, ctx, dom, needle, repl, bdepth)?;
            ctx.push(LocalBinder {
                name: String::from("_rw"),
                role: *role,
                ty: (**dom).clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            let res = rewrite_replace_both(
                ectx,
                ctx,
                cod,
                &eterm_shift(needle, 1, 0),
                &eterm_shift(repl, 1, 0),
                bdepth + 1,
            );
            ctx.pop();
            let (cy, cn, f2) = res?;
            Ok((
                ETerm::Pi {
                    role: *role,
                    dom_eff: dom_eff.clone(),
                    latent_eff: latent_eff.clone(),
                    dom: Box::new(dy),
                    cod: Box::new(cy),
                },
                ETerm::Pi {
                    role: *role,
                    dom_eff: dom_eff.clone(),
                    latent_eff: latent_eff.clone(),
                    dom: Box::new(dn),
                    cod: Box::new(cn),
                },
                f1 || f2,
            ))
        }
        ETerm::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => {
            let (dy, dn, f1) = rewrite_replace_both(ectx, ctx, dom, needle, repl, bdepth)?;
            ctx.push(LocalBinder {
                name: String::from("_rw"),
                role: *role,
                ty: (**dom).clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            let res = rewrite_replace_both(
                ectx,
                ctx,
                body,
                &eterm_shift(needle, 1, 0),
                &eterm_shift(repl, 1, 0),
                bdepth + 1,
            );
            ctx.pop();
            let (by, bn, f2) = res?;
            Ok((
                ETerm::Lam {
                    role: *role,
                    dom_eff: dom_eff.clone(),
                    capture_eff: capture_eff.clone(),
                    dom: Box::new(dy),
                    body: Box::new(by),
                },
                ETerm::Lam {
                    role: *role,
                    dom_eff: dom_eff.clone(),
                    capture_eff: capture_eff.clone(),
                    dom: Box::new(dn),
                    body: Box::new(bn),
                },
                f1 || f2,
            ))
        }
        ETerm::Let { dom, val, body } => {
            let (dy, dn, f1) = rewrite_replace_both(ectx, ctx, dom, needle, repl, bdepth)?;
            let (vy, vn, f2) = rewrite_replace_both(ectx, ctx, val, needle, repl, bdepth)?;
            ctx.push(LocalBinder {
                name: String::from("_rw"),
                role: RoleSlot::Value,
                ty: (**dom).clone(),
                eff: TaintEffect::clean_s1(),
                val: Some((**val).clone()),
            });
            let res = rewrite_replace_both(
                ectx,
                ctx,
                body,
                &eterm_shift(needle, 1, 0),
                &eterm_shift(repl, 1, 0),
                bdepth + 1,
            );
            ctx.pop();
            let (by, bn, f3) = res?;
            Ok((
                ETerm::Let {
                    dom: Box::new(dy),
                    val: Box::new(vy),
                    body: Box::new(by),
                },
                ETerm::Let {
                    dom: Box::new(dn),
                    val: Box::new(vn),
                    body: Box::new(bn),
                },
                f1 || f2 || f3,
            ))
        }
    }
}

fn replace_eterm(haystack: &ETerm, needle: &ETerm, repl: &ETerm) -> ETerm {
    if haystack == needle {
        return repl.clone();
    }
    match haystack {
        ETerm::Sort(l) => ETerm::Sort(l.clone()),
        ETerm::Var(i) => ETerm::Var(*i),
        ETerm::Const(id, l, e) => ETerm::Const(*id, l.clone(), e.clone()),
        ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => ETerm::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(replace_eterm(dom, needle, repl)),
            cod: Box::new(replace_eterm(
                cod,
                &eterm_shift(needle, 1, 0),
                &eterm_shift(repl, 1, 0),
            )),
        },
        ETerm::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => ETerm::Lam {
            role: *role,
            dom_eff: dom_eff.clone(),
            capture_eff: capture_eff.clone(),
            dom: Box::new(replace_eterm(dom, needle, repl)),
            body: Box::new(replace_eterm(
                body,
                &eterm_shift(needle, 1, 0),
                &eterm_shift(repl, 1, 0),
            )),
        },
        ETerm::App(f, a) => ETerm::App(
            Box::new(replace_eterm(f, needle, repl)),
            Box::new(replace_eterm(a, needle, repl)),
        ),
        ETerm::Let { dom, val, body } => ETerm::Let {
            dom: Box::new(replace_eterm(dom, needle, repl)),
            val: Box::new(replace_eterm(val, needle, repl)),
            body: Box::new(replace_eterm(
                body,
                &eterm_shift(needle, 1, 0),
                &eterm_shift(repl, 1, 0),
            )),
        },
        ETerm::Meta(id, args) => ETerm::Meta(
            *id,
            args.iter()
                .map(|a| replace_eterm(a, needle, repl))
                .collect(),
        ),
    }
}

/// Construct a kernel-checked proof term for finite/decidable goals (`decide`).
fn decide_term(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    target: &ETerm,
    allowed_eff: &TaintEffect,
    depth: u32,
) -> Result<ETerm, ElabError> {
    if depth > 64 {
        return Err(ElabError::DecideFailed(String::from("decide depth exceeded")));
    }
    let norm = eterm_whnf(ectx.state, ctx, target, 0)?;

    // 1. Check `DEq A lhs rhs`
    let (head, args) = unfold_eterm_apps(&norm);
    if let ETerm::Const(cid, lvls, effs) = head {
        if let Some((eq_id, refl_id)) = ectx.find_eq_inductive() {
            if *cid == eq_id && args.len() == 3 {
                let snap = ectx.state.snapshot();
                if ectx.unify_with_levels(ctx, args[1], args[2], 0).is_ok() {
                    let ty_z = eterm_zonk(&ectx.state.metas, args[0]);
                    let lhs_z = eterm_zonk(&ectx.state.metas, args[1]);
                    return Ok(mk_eterm_apps(
                        ETerm::Const(refl_id, lvls.clone(), effs.clone()),
                        vec![ty_z, lhs_z],
                    ));
                }
                ectx.state.restore(snap);
            }
        }
        // 2. Check 0-field 1-ctor Prop (`DTrue`)
        if args.is_empty() {
            if let Some(d) = ectx.state.env.get(*cid) {
                if let DeclKind::Inductive(info) = &d.kind {
                    if info.num_params == 0 && info.num_indices == 0 && info.ctor_ids.len() == 1 {
                        let ctor_id = info.ctor_ids[0];
                        if let Some(cd) = ectx.state.env.get(ctor_id) {
                            if let DeclKind::Ctor(ci) = &cd.kind {
                                if ci.num_fields == 0 {
                                    return Ok(ETerm::Const(ctor_id, lvls.clone(), effs.clone()));
                                }
                            }
                        }
                    }
                }
            }
        }
        // 3. Check `DAnd P Q` / `DOr P Q`
        if args.len() == 2 {
            if let Some(d) = ectx.state.env.get(*cid).cloned() {
                if let DeclKind::Inductive(info) = &d.kind {
                    if info.num_params == 2 && info.num_indices == 0 {
                        if info.ctor_ids.len() == 1 {
                            let c0 = info.ctor_ids[0];
                            if let DeclKind::Ctor(ci) = &ectx.state.env.get(c0).unwrap().kind {
                                if ci.num_fields == 2 {
                                    let p1 = decide_term(ectx, ctx, args[0], allowed_eff, depth + 1)?;
                                    let p2 = decide_term(ectx, ctx, args[1], allowed_eff, depth + 1)?;
                                    return Ok(mk_eterm_apps(
                                        ETerm::Const(c0, Box::new([]), Box::new([])),
                                        vec![args[0].clone(), args[1].clone(), p1, p2],
                                    ));
                                }
                            }
                        } else if info.ctor_ids.len() == 2 {
                            let c0 = info.ctor_ids[0];
                            let c1 = info.ctor_ids[1];
                            if let Ok(p1) = decide_term(ectx, ctx, args[0], allowed_eff, depth + 1) {
                                return Ok(mk_eterm_apps(
                                    ETerm::Const(c0, Box::new([]), Box::new([])),
                                    vec![args[0].clone(), args[1].clone(), p1],
                                ));
                            }
                            if let Ok(p2) = decide_term(ectx, ctx, args[1], allowed_eff, depth + 1) {
                                return Ok(mk_eterm_apps(
                                    ETerm::Const(c1, Box::new([]), Box::new([])),
                                    vec![args[0].clone(), args[1].clone(), p2],
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. `Pi (x : D), C` — handle finite Bool quantification and `lhs = rhs -> False` refutation!
    if let ETerm::Pi {
        role,
        dom_eff,
        latent_eff,
        dom,
        cod,
    } = &norm
    {
        if !dom_eff.le_taint(allowed_eff) {
            return Err(ElabError::TaintDrop(String::from(
                "decide domain effect exceeds allowed effect",
            )));
        }
        let dom_norm = eterm_whnf(ectx.state, ctx, dom, 0)?;
        let (dh, dargs) = unfold_eterm_apps(&dom_norm);

        // 4a. Refutation of `DEq I a b -> False` where `a, b` reduce to distinct constructors of `I`!
        if let ETerm::Const(cid, eq_lvls, eq_effs) = dh {
            if let Some((eq_id, _)) = ectx.find_eq_inductive() {
                if *cid == eq_id && dargs.len() == 3 {
                    let cod_norm = eterm_whnf(ectx.state, ctx, cod, 0)?;
                    if let Some(false_id) = find_false_const_id(&ectx.state.env, &cod_norm) {
                        if let Some(proof) = try_refute_ctor_neq(
                            ectx,
                            ctx,
                            eq_id,
                            eq_lvls,
                            eq_effs,
                            dargs[0],
                            dargs[1],
                            dargs[2],
                            false_id,
                        )? {
                            return Ok(proof);
                        }
                    }
                }
            }
        }

        // 4b. Finite enumeration over a 0-param, 0-index inductive whose constructors have 0 fields (e.g. `DBool`)
        if dargs.is_empty() {
            if let ETerm::Const(ind_id, ind_lvls, ind_effs) = dh {
                if let Some(d) = ectx.state.env.get(*ind_id).cloned() {
                    if let DeclKind::Inductive(info) = &d.kind {
                        if info.num_params == 0 && info.num_indices == 0 && !info.ctor_ids.is_empty()
                        {
                            let all_nullary = info.ctor_ids.iter().all(|c| {
                                matches!(
                                    ectx.state.env.get(*c).map(|cd| &cd.kind),
                                    Some(DeclKind::Ctor(ci)) if ci.num_fields == 0
                                )
                            });
                            if all_nullary {
                                let mut minors = Vec::with_capacity(info.ctor_ids.len());
                                for &c in &info.ctor_ids {
                                    let ctor_term = ETerm::Const(c, ind_lvls.clone(), ind_effs.clone());
                                    let branch_ty = eterm_subst_top(cod, &ctor_term);
                                    minors.push(decide_term(
                                        ectx,
                                        ctx,
                                        &branch_ty,
                                        latent_eff,
                                        depth + 1,
                                    )?);
                                }
                                let (cod_sort, _) = {
                                    ctx.push(LocalBinder {
                                        name: String::from("_d"),
                                        role: *role,
                                        ty: dom_norm.clone(),
                                        eff: dom_eff.clone(),
                                        val: None,
                                    });
                                    let r = ectx.infer_eterm_type(ctx, cod, 0);
                                    ctx.pop();
                                    r?
                                };
                                let ETerm::Sort(mlvl) = eterm_whnf(ectx.state, ctx, &cod_sort, 0)?
                                else {
                                    return Err(ElabError::DecideFailed(String::from(
                                        "codomain not a sort",
                                    )));
                                };
                                let mut rec_lvls = ind_lvls.to_vec();
                                if info.allows_large_elim {
                                    rec_lvls.push(mlvl);
                                }
                                let motive = ETerm::Lam {
                                    role: *role,
                                    dom_eff: dom_eff.clone(),
                                    capture_eff: latent_eff.clone(),
                                    dom: Box::new(dom_norm.clone()),
                                    body: cod.clone(),
                                };
                                let mut rec_args = vec![motive];
                                rec_args.extend(minors);
                                rec_args.push(ETerm::Var(0));
                                let body = mk_eterm_apps(
                                    ETerm::Const(
                                        info.rec_id,
                                        rec_lvls.into_boxed_slice(),
                                        ind_effs.clone(),
                                    ),
                                    rec_args,
                                );
                                return Ok(ETerm::Lam {
                                    role: *role,
                                    dom_eff: dom_eff.clone(),
                                    capture_eff: latent_eff.clone(),
                                    dom: Box::new(dom_norm),
                                    body: Box::new(body),
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    Err(ElabError::DecideFailed(format!(
        "decide cannot prove goal {:?}",
        norm
    )))
}

fn find_false_const_id(env: &daoli_kernel::Env, t: &ETerm) -> Option<ConstId> {
    let ETerm::Const(cid, _, _) = t else {
        return None;
    };
    let d = env.get(*cid)?;
    if let DeclKind::Inductive(info) = &d.kind {
        if info.num_params == 0 && info.num_indices == 0 && info.ctor_ids.is_empty() {
            return Some(*cid);
        }
    }
    None
}

fn find_true_const(env: &daoli_kernel::Env) -> Option<(ConstId, ConstId)> {
    for &id in env.decl_order() {
        if let Some(d) = env.get(id) {
            if let DeclKind::Inductive(info) = &d.kind {
                if info.num_params == 0
                    && info.num_indices == 0
                    && info.ctor_ids.len() == 1
                    && level_is_always_zero(&info.result_level, &mut daoli_kernel::KernelBudget::default())
                        .unwrap_or(false)
                {
                    let c0 = info.ctor_ids[0];
                    if let Some(cd) = env.get(c0) {
                        if let DeclKind::Ctor(ci) = &cd.kind {
                            if ci.num_fields == 0 {
                                return Some((id, c0));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_refute_ctor_neq(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    eq_id: ConstId,
    eq_lvls: &[Level],
    eq_effs: &[TaintEffect],
    carrier_ty: &ETerm,
    lhs: &ETerm,
    rhs: &ETerm,
    false_id: ConstId,
) -> Result<Option<ETerm>, ElabError> {
    let Some((true_id, true_intro_id)) = find_true_const(&ectx.state.env) else {
        return Ok(None);
    };
    let nl = eterm_whnf(ectx.state, ctx, lhs, 0)?;
    let nr = eterm_whnf(ectx.state, ctx, rhs, 0)?;
    let (hl, al) = unfold_eterm_apps(&nl);
    let (hr, ar) = unfold_eterm_apps(&nr);
    let (ETerm::Const(cl, _, _), ETerm::Const(cr, _, _)) = (hl, hr) else {
        return Ok(None);
    };
    let (Some(dl), Some(dr)) = (ectx.state.env.get(*cl), ectx.state.env.get(*cr)) else {
        return Ok(None);
    };
    let (DeclKind::Ctor(cil), DeclKind::Ctor(cir)) = (&dl.kind, &dr.kind) else {
        return Ok(None);
    };
    if cil.ind_id != cir.ind_id || cil.ctor_idx == cir.ctor_idx {
        return Ok(None);
    }
    let ind_id = cil.ind_id;
    let target_ctor_idx = cil.ctor_idx;
    let DeclKind::Inductive(ind_info) = ectx.state.env.get(ind_id).unwrap().kind.clone() else {
        return Ok(None);
    };
    if ind_info.num_params != 0 || ind_info.num_indices != 0 {
        return Ok(None);
    }
    let _ = (al, ar);

    // Build discriminator `disc : I -> Prop` returning `DTrue` for `cil.ctor_idx` and `DFalse` otherwise.
    let ind_ty = ETerm::Const(ind_id, Box::new([]), Box::new([]));
    let disc_motive = ETerm::lam_clean(RoleSlot::Value, ind_ty.clone(), ETerm::prop());
    // `I.rec.{1}` (since motive returns Prop : Sort 1 = Type 0!)
    let mut ind_rec_lvls = Vec::new();
    if ind_info.allows_large_elim {
        ind_rec_lvls.push(Level::one());
    }
    let rec_decl = ectx.state.env.get(ind_info.rec_id).unwrap().clone();
    let rec_inst = rec_decl
        .ty
        .inst_levels_and_effs(&ind_rec_lvls, &[], &mut ectx.state.budget)?;
    let mut cur_rec_ty = eterm_whnf(ectx.state, ctx, &term_to_eterm(&rec_inst), 0)?;
    let ETerm::Pi { cod: rec_after_motive, .. } = cur_rec_ty else {
        return Ok(None);
    };
    cur_rec_ty = eterm_subst_top(&rec_after_motive, &disc_motive);

    let mut disc_minors = Vec::with_capacity(ind_info.ctor_ids.len());
    for (idx, &_cid) in ind_info.ctor_ids.iter().enumerate() {
        cur_rec_ty = eterm_whnf(ectx.state, ctx, &cur_rec_ty, 0)?;
        let ETerm::Pi {
            dom: minor_ty,
            cod: next_rec,
            ..
        } = cur_rec_ty
        else {
            return Ok(None);
        };
        let mut minor_ctx = ctx.to_vec();
        let mut cur_minor = *minor_ty;
        let mut minor_binders = Vec::new();
        loop {
            let wm = eterm_whnf(ectx.state, &minor_ctx, &cur_minor, 0)?;
            let ETerm::Pi {
                role,
                dom_eff,
                dom,
                cod,
                ..
            } = wm
            else {
                break;
            };
            minor_ctx.push(LocalBinder {
                name: String::from("_d"),
                role,
                ty: (*dom).clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            minor_binders.push((role, dom_eff, *dom));
            cur_minor = *cod;
        }
        let mut branch = if idx as u32 == target_ctor_idx {
            ETerm::Const(true_id, Box::new([]), Box::new([]))
        } else {
            ETerm::Const(false_id, Box::new([]), Box::new([]))
        };
        for (role, dom_eff, dom) in minor_binders.into_iter().rev() {
            branch = ETerm::Lam {
                role,
                dom_eff,
                capture_eff: TaintEffect::clean_s1(),
                dom: Box::new(dom),
                body: Box::new(branch),
            };
        }
        cur_rec_ty = eterm_subst_top(&next_rec, &branch);
        disc_minors.push(branch);
    }
    let mut disc_args = vec![disc_motive];
    disc_args.extend(disc_minors);
    disc_args.push(ETerm::Var(0));
    let disc_fn = ETerm::lam_clean(
        RoleSlot::Value,
        ind_ty,
        mk_eterm_apps(
            ETerm::Const(ind_info.rec_id, ind_rec_lvls.into_boxed_slice(), Box::new([])),
            disc_args,
        ),
    );

    // `eq_rec : DEq.rec.{u, 0} A lhs (fun y _ => disc y) DTrue.intro rhs h`
    let eq_decl_kind = &ectx.state.env.get(eq_id).unwrap().kind;
    let DeclKind::Inductive(eq_info) = eq_decl_kind else {
        unreachable!();
    };
    let eq_rec_id = eq_info.rec_id;
    let eq_dom = mk_eterm_apps(
        ETerm::Const(eq_id, eq_lvls.to_vec().into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
        vec![carrier_ty.clone(), nl.clone(), nr.clone()],
    );
    let eq_motive = ETerm::lam_clean(
        RoleSlot::Value,
        eterm_shift(carrier_ty, 1, 0),
        ETerm::lam_clean(
            RoleSlot::Proof,
            mk_eterm_apps(
                ETerm::Const(eq_id, eq_lvls.to_vec().into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
                vec![
                    eterm_shift(carrier_ty, 2, 0),
                    eterm_shift(&nl, 2, 0),
                    ETerm::Var(0),
                ],
            ),
            ETerm::app(eterm_shift(&disc_fn, 3, 0), ETerm::Var(1)),
        ),
    );
    let mut eq_rec_lvls = eq_lvls.to_vec();
    eq_rec_lvls.push(Level::Zero);
    let proof_body = mk_eterm_apps(
        ETerm::Const(eq_rec_id, eq_rec_lvls.into_boxed_slice(), eq_effs.to_vec().into_boxed_slice()),
        vec![
            eterm_shift(carrier_ty, 1, 0),
            eterm_shift(&nl, 1, 0),
            eq_motive,
            ETerm::Const(true_intro_id, Box::new([]), Box::new([])),
            eterm_shift(&nr, 1, 0),
            ETerm::Var(0),
        ],
    );
    Ok(Some(ETerm::lam_clean(RoleSlot::Premise, eq_dom, proof_body)))
}

// ============================================================================
// M1 High-Leverage Zero-TCB LCF Tactics: 拆 / 立 / 推 / 反
// ============================================================================

const MAX_RCASES_DEPTH: u32 = 8;

fn is_single_ctor_destructible(ectx: &mut ElabContext<'_>, ctx: &[LocalBinder], ty: &ETerm) -> bool {
    let Ok(norm) = eterm_whnf(ectx.state, ctx, ty, 0) else {
        return false;
    };
    let (head, _) = unfold_eterm_apps(&norm);
    let ETerm::Const(ind_id, _, _) = head else {
        return false;
    };
    let Some(DeclKind::Inductive(info)) = ectx.state.env.get(*ind_id).map(|d| &d.kind) else {
        return false;
    };
    if info.ctor_ids.len() != 1 || info.num_indices != 0 {
        return false;
    }
    let Some(DeclKind::Ctor(ci)) = ectx.state.env.get(info.ctor_ids[0]).map(|d| &d.kind) else {
        return false;
    };
    ci.num_fields >= 1
}

fn fresh_unique_name(ctx: &[LocalBinder], prefix: &str) -> String {
    let mut candidate = String::from(prefix);
    while ctx.iter().any(|b| b.name == candidate) {
        candidate.push('\'');
    }
    candidate
}

fn rcases_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    scrut_expr: &crate::ast::SExpr,
    pat: Option<&RcasesPat>,
) -> Result<Vec<Goal>, ElabError> {
    let (scrut_t, scrut_ty, scrut_eff) = ectx.infer(&mut goal.ctx, scrut_expr, 0)?;
    let scrut_name = match scrut_expr {
        crate::ast::SExpr::Ident { name, .. } => name.clone(),
        _ => String::from("h"),
    };
    rcases_eterm(ectx, goal, scrut_t, scrut_ty, scrut_eff, &scrut_name, pat, 0)
}

fn eterm_subst_var(t: &ETerm, var_idx: u32, repl: &ETerm) -> ETerm {
    match t {
        ETerm::Sort(_) | ETerm::Const(..) => t.clone(),
        ETerm::Var(i) => {
            if *i == var_idx {
                eterm_shift(repl, var_idx, 0)
            } else if *i > var_idx {
                ETerm::Var(*i - 1)
            } else {
                ETerm::Var(*i)
            }
        }
        ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => ETerm::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(eterm_subst_var(dom, var_idx, repl)),
            cod: Box::new(eterm_subst_var(cod, var_idx + 1, repl)),
        },
        ETerm::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => ETerm::Lam {
            role: *role,
            dom_eff: dom_eff.clone(),
            capture_eff: capture_eff.clone(),
            dom: Box::new(eterm_subst_var(dom, var_idx, repl)),
            body: Box::new(eterm_subst_var(body, var_idx + 1, repl)),
        },
        ETerm::App(f, a) => ETerm::App(
            Box::new(eterm_subst_var(f, var_idx, repl)),
            Box::new(eterm_subst_var(a, var_idx, repl)),
        ),
        ETerm::Let { dom, val, body } => ETerm::Let {
            dom: Box::new(eterm_subst_var(dom, var_idx, repl)),
            val: Box::new(eterm_subst_var(val, var_idx, repl)),
            body: Box::new(eterm_subst_var(body, var_idx + 1, repl)),
        },
        ETerm::Meta(id, args) => ETerm::Meta(
            *id,
            args.iter()
                .map(|a| eterm_subst_var(a, var_idx, repl))
                .collect(),
        ),
    }
}

fn try_rcases_church_exists(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    scrut_t: &ETerm,
    norm_ty: &ETerm,
    scrut_eff: &TaintEffect,
    scrut_name: &str,
    pat: Option<&RcasesPat>,
    depth: u32,
) -> Result<Option<Vec<Goal>>, ElabError> {
    let ETerm::Pi {
        role: z_role,
        dom_eff: z_eff,
        dom: z_dom,
        cod: outer_cod,
        ..
    } = norm_ty
    else {
        return Ok(None);
    };
    if !matches!(**z_dom, ETerm::Sort(Level::Zero)) || !scrut_eff.le_taint(&goal.eff) {
        return Ok(None);
    }
    let Ok((t_sort, t_eff)) = ectx.infer_eterm_type(&mut goal.ctx, &goal.target, 0) else {
        return Ok(None);
    };
    let Ok(ETerm::Sort(t_lvl)) = eterm_whnf(ectx.state, &goal.ctx, &t_sort, 0) else {
        return Ok(None);
    };
    if !level_is_always_zero(&t_lvl, &mut ectx.state.budget).unwrap_or(false)
        || !t_eff.le_taint(&goal.eff)
    {
        return Ok(None);
    }

    let mut tmp_ctx = goal.ctx.clone();
    tmp_ctx.push(LocalBinder {
        name: String::from("_Z"),
        role: *z_role,
        ty: ETerm::prop(),
        eff: z_eff.clone(),
        val: None,
    });
    let Ok(ETerm::Pi {
        dom: branch_dom,
        cod: outer_res,
        ..
    }) = eterm_whnf(ectx.state, &tmp_ctx, outer_cod, 0)
    else {
        return Ok(None);
    };
    if *outer_res != ETerm::Var(1) {
        return Ok(None);
    }

    let mut cur = *branch_dom;
    let mut binders: Vec<(RoleSlot, TaintEffect, ETerm)> = Vec::new();
    loop {
        let w = eterm_whnf(ectx.state, &tmp_ctx, &cur, 0)?;
        if w == ETerm::Var(binders.len() as u32) {
            break;
        }
        let ETerm::Pi {
            role,
            dom_eff,
            dom,
            cod,
            ..
        } = w
        else {
            return Ok(None);
        };
        if !dom_eff.le_taint(&goal.eff) {
            return Err(ElabError::TaintDrop(String::from(
                "拆 / rcases Church existential binder taint exceeds goal effect",
            )));
        }
        let z_idx = binders.len() as u32;
        let dom_clean = eterm_subst_var(&dom, z_idx, &goal.target);
        tmp_ctx.push(LocalBinder {
            name: String::from("_b"),
            role,
            ty: (*dom).clone(),
            eff: dom_eff.clone(),
            val: None,
        });
        binders.push((role, dom_eff, dom_clean));
        cur = *cod;
    }
    if binders.is_empty() {
        return Ok(None);
    }
    let nf = binders.len();
    let unwrapped = match pat {
        Some(RcasesPat::Alts(alts)) if alts.len() == 1 => Some(&alts[0]),
        other => other,
    };
    let mut field_names = Vec::with_capacity(nf);
    let mut nested: Vec<(usize, RcasesPat)> = Vec::new();
    match unwrapped {
        None => {
            for i in 0..nf {
                let base = if nf == 1 {
                    format!("{}_", scrut_name)
                } else {
                    format!("{}_{}", scrut_name, i)
                };
                field_names.push(fresh_unique_name(&goal.ctx, &base));
            }
        }
        Some(RcasesPat::Name(n)) => {
            if nf == 1 {
                field_names.push(n.clone());
            } else if n == "_" {
                for _ in 0..nf {
                    field_names.push(String::from("_"));
                }
            } else {
                return Err(ElabError::TacticFailed(format!(
                    "拆 / rcases: expected tuple pattern for {}-binder existential, got '{}'",
                    nf, n
                )));
            }
        }
        Some(RcasesPat::Tuple(items)) => {
            if items.len() < nf {
                return Err(ElabError::TacticFailed(format!(
                    "拆 / rcases: pattern has {} items but existential has {} binders",
                    items.len(),
                    nf
                )));
            }
            if items.len() == nf {
                for (i, item) in items.iter().enumerate() {
                    match item {
                        RcasesPat::Name(n) => field_names.push(n.clone()),
                        other => {
                            let auto = fresh_unique_name(&goal.ctx, &format!("_rc_{}", i));
                            field_names.push(auto);
                            nested.push((i, other.clone()));
                        }
                    }
                }
            } else {
                for i in 0..(nf - 1) {
                    match &items[i] {
                        RcasesPat::Name(n) => field_names.push(n.clone()),
                        other => {
                            let auto = fresh_unique_name(&goal.ctx, &format!("_rc_{}", i));
                            field_names.push(auto);
                            nested.push((i, other.clone()));
                        }
                    }
                }
                let auto_last = fresh_unique_name(&goal.ctx, &format!("_rc_{}", nf - 1));
                field_names.push(auto_last);
                nested.push((nf - 1, RcasesPat::Tuple(items[(nf - 1)..].to_vec())));
            }
        }
        Some(RcasesPat::Alts(_)) => {
            return Err(ElabError::TacticFailed(String::from(
                "拆 / rcases: alternative pattern '|' invalid for single existential",
            )));
        }
    }

    let mut sub_ctx = goal.ctx.clone();
    for (i, (role, eff, ty)) in binders.iter().enumerate() {
        sub_ctx.push(LocalBinder {
            name: field_names[i].clone(),
            role: *role,
            ty: ty.clone(),
            eff: eff.clone(),
            val: None,
        });
    }
    let sub_target = eterm_shift(&goal.target, nf as u32, 0);
    let sub_meta = ectx.state.fresh_meta(&sub_ctx, sub_target.clone(), goal.eff.clone());
    let ETerm::Meta(sub_id, _) = sub_meta else {
        unreachable!();
    };
    let base_len = goal.ctx.len();
    let mut branch_lam = sub_meta;
    for (i, (role, eff, ty)) in binders.into_iter().enumerate().rev() {
        let cap = ectx.compute_outer_capture(&sub_ctx[..base_len + i], &branch_lam)?;
        let cap = cap.join(&eff)?;
        branch_lam = ETerm::Lam {
            role,
            dom_eff: eff,
            capture_eff: cap,
            dom: Box::new(ty),
            body: Box::new(branch_lam),
        };
    }
    let sol = ETerm::app(ETerm::app(scrut_t.clone(), goal.target.clone()), branch_lam);
    ectx.state.metas[goal.meta_id as usize].solution = Some(sol);

    let sub_goal = Goal {
        meta_id: sub_id,
        ctx: sub_ctx,
        target: sub_target,
        eff: goal.eff,
    };
    if nested.is_empty() {
        return Ok(Some(vec![sub_goal]));
    }
    let mut out_goals = vec![sub_goal];
    for (i, sub_pat) in nested {
        let mut next_goals = Vec::new();
        for g in out_goals {
            let pos = base_len + i;
            let idx = (g.ctx.len() - 1 - pos) as u32;
            let fty = eterm_shift(&g.ctx[pos].ty, idx + 1, 0);
            let feff = g.ctx[pos].eff.clone();
            let fname = g.ctx[pos].name.clone();
            let more = rcases_eterm(
                ectx,
                g,
                ETerm::Var(idx),
                fty,
                feff,
                &fname,
                Some(&sub_pat),
                depth + 1,
            )?;
            next_goals.extend(more);
        }
        out_goals = next_goals;
    }
    Ok(Some(out_goals))
}

#[allow(clippy::too_many_arguments)]
fn rcases_eterm(
    ectx: &mut ElabContext<'_>,
    goal: Goal,
    scrut_t: ETerm,
    scrut_ty: ETerm,
    scrut_eff: TaintEffect,
    scrut_name: &str,
    pat: Option<&RcasesPat>,
    depth: u32,
) -> Result<Vec<Goal>, ElabError> {
    if depth > MAX_RCASES_DEPTH {
        return Ok(vec![goal]);
    }
    let norm_ty = eterm_whnf(ectx.state, &goal.ctx, &scrut_ty, 0)?;
    if let Some(goals) = try_rcases_church_exists(
        ectx,
        goal.clone(),
        &scrut_t,
        &norm_ty,
        &scrut_eff,
        scrut_name,
        pat,
        depth,
    )? {
        return Ok(goals);
    }
    let (head, _) = unfold_eterm_apps(&norm_ty);
    let ETerm::Const(ind_id, _, _) = head else {
        return Err(ElabError::TacticFailed(String::from(
            "拆 / rcases scrutinee does not have inductive type",
        )));
    };
    let DeclKind::Inductive(ind_info) = ectx
        .state
        .env
        .get(*ind_id)
        .ok_or_else(|| ElabError::TacticFailed(String::from("unknown inductive")))?
        .kind
        .clone()
    else {
        return Err(ElabError::TacticFailed(String::from(
            "拆 / rcases scrutinee head is not an inductive",
        )));
    };

    if ind_info.ctor_ids.is_empty() {
        let (goals, _) = elim_eterm_inner(
            ectx,
            goal,
            scrut_t,
            scrut_ty,
            scrut_eff,
            scrut_name,
            false,
            None,
        )?;
        return Ok(goals);
    }

    if ind_info.ctor_ids.len() == 1 {
        let c0 = ind_info.ctor_ids[0];
        let DeclKind::Ctor(ci) = &ectx.state.env.get(c0).unwrap().kind else {
            unreachable!();
        };
        let nf = ci.num_fields as usize;
        let unwrapped = match pat {
            Some(RcasesPat::Alts(alts)) if alts.len() == 1 => Some(&alts[0]),
            other => other,
        };

        let mut field_names = Vec::with_capacity(nf);
        let mut nested: Vec<(usize, RcasesPat)> = Vec::new();
        match unwrapped {
            None => {
                for i in 0..nf {
                    let base = if nf == 1 {
                        format!("{}_", scrut_name)
                    } else {
                        format!("{}_{}", scrut_name, i)
                    };
                    field_names.push(fresh_unique_name(&goal.ctx, &base));
                }
            }
            Some(RcasesPat::Name(n)) => {
                if nf == 0 {
                    // Drop 0-field prop (e.g. DTrue)
                } else if nf == 1 {
                    field_names.push(n.clone());
                } else if n == "_" {
                    for _ in 0..nf {
                        field_names.push(String::from("_"));
                    }
                } else {
                    return Err(ElabError::TacticFailed(format!(
                        "拆 / rcases: expected tuple pattern for {}-field constructor, got '{}'",
                        nf, n
                    )));
                }
            }
            Some(RcasesPat::Tuple(items)) => {
                if items.len() < nf {
                    return Err(ElabError::TacticFailed(format!(
                        "拆 / rcases: pattern has {} items but constructor has {} fields",
                        items.len(),
                        nf
                    )));
                }
                if items.len() == nf {
                    for (i, item) in items.iter().enumerate() {
                        match item {
                            RcasesPat::Name(n) => field_names.push(n.clone()),
                            sub => {
                                let tmp = fresh_unique_name(
                                    &goal.ctx,
                                    &format!("_rc_{}_{}", depth, i),
                                );
                                field_names.push(tmp);
                                nested.push((i, sub.clone()));
                            }
                        }
                    }
                } else {
                    // Right-nested tuple flattening: e.g. ⟨a, b, c⟩ on `DAnd A (DAnd B C)`
                    if nf == 0 {
                        return Err(ElabError::TacticFailed(String::from(
                            "拆 / rcases: non-empty tuple for 0-field constructor",
                        )));
                    }
                    for (i, item) in items[..nf - 1].iter().enumerate() {
                        match item {
                            RcasesPat::Name(n) => field_names.push(n.clone()),
                            sub => {
                                let tmp = fresh_unique_name(
                                    &goal.ctx,
                                    &format!("_rc_{}_{}", depth, i),
                                );
                                field_names.push(tmp);
                                nested.push((i, sub.clone()));
                            }
                        }
                    }
                    let tail_tmp =
                        fresh_unique_name(&goal.ctx, &format!("_rc_{}_tail", depth));
                    field_names.push(tail_tmp);
                    nested.push((nf - 1, RcasesPat::Tuple(items[nf - 1..].to_vec())));
                }
            }
            Some(RcasesPat::Alts(alts)) => {
                if nf == 1 {
                    let tmp = fresh_unique_name(&goal.ctx, &format!("_rc_{}_alt", depth));
                    field_names.push(tmp);
                    nested.push((0, RcasesPat::Alts(alts.clone())));
                } else {
                    return Err(ElabError::TacticFailed(String::from(
                        "拆 / rcases: '|' alternatives pattern does not match multi-field single constructor",
                    )));
                }
            }
        }

        let custom = [field_names.clone()];
        let (mut goals, spans) = elim_eterm_inner(
            ectx,
            goal,
            scrut_t,
            scrut_ty,
            scrut_eff,
            scrut_name,
            false,
            Some(&custom),
        )?;
        let base_idx = spans[0].0;
        if unwrapped.is_none() {
            // Auto-destruct any newly introduced destructible fields
            let mut cur_goals = goals;
            for i in 0..nf {
                let mut next_goals = Vec::new();
                for g in cur_goals {
                    let pos = base_idx + i;
                    let should = g
                        .ctx
                        .get(pos)
                        .is_some_and(|b| is_single_ctor_destructible(ectx, &g.ctx, &b.ty));
                    if should {
                        let sub_idx = (g.ctx.len() - 1 - pos) as u32;
                        let b = g.ctx[pos].clone();
                        let sub_t = ETerm::Var(sub_idx);
                        let sub_ty = eterm_shift(&b.ty, sub_idx + 1, 0);
                        let sub_eff = b.eff.clone();
                        let sub_name = b.name.clone();
                        let res = rcases_eterm(
                            ectx,
                            g,
                            sub_t,
                            sub_ty,
                            sub_eff,
                            &sub_name,
                            None,
                            depth + 1,
                        )?;
                        next_goals.extend(res);
                    } else {
                        next_goals.push(g);
                    }
                }
                cur_goals = next_goals;
            }
            return Ok(cur_goals);
        } else if !nested.is_empty() {
            let mut cur_goals = goals;
            for (field_i, sub_pat) in nested {
                let mut next_goals = Vec::new();
                for g in cur_goals {
                    let pos = base_idx + field_i;
                    let sub_idx = (g.ctx.len() - 1 - pos) as u32;
                    let b = g.ctx[pos].clone();
                    let sub_t = ETerm::Var(sub_idx);
                    let sub_ty = eterm_shift(&b.ty, sub_idx + 1, 0);
                    let sub_eff = b.eff.clone();
                    let sub_name = b.name.clone();
                    let res = rcases_eterm(
                        ectx,
                        g,
                        sub_t,
                        sub_ty,
                        sub_eff,
                        &sub_name,
                        Some(&sub_pat),
                        depth + 1,
                    )?;
                    next_goals.extend(res);
                }
                cur_goals = next_goals;
            }
            return Ok(cur_goals);
        }
        return Ok(goals.drain(..).collect());
    }

    // Multi-constructor inductive (`DOr`, `Bool`, `Nat`, etc.)
    let n_ctors = ind_info.ctor_ids.len();
    let multi_pat = match pat {
        Some(RcasesPat::Tuple(items)) if items.len() == 1 => Some(&items[0]),
        other => other,
    };
    let branch_pats: Option<Vec<&RcasesPat>> = match multi_pat {
        None => None,
        Some(RcasesPat::Alts(alts)) => {
            if alts.len() != n_ctors {
                return Err(ElabError::TacticFailed(format!(
                    "拆 / rcases: expected {} '|' branches, got {}",
                    n_ctors,
                    alts.len()
                )));
            }
            Some(alts.iter().collect())
        }
        Some(other) => {
            return Err(ElabError::TacticFailed(format!(
                "拆 / rcases: expected '|' branches for {}-constructor inductive, got {:?}",
                n_ctors, other
            )));
        }
    };

    let mut per_branch_names: Vec<Vec<String>> = Vec::with_capacity(n_ctors);
    let mut branch_todo: Vec<(usize, Vec<(usize, RcasesPat)>)> = Vec::with_capacity(n_ctors);

    for (bi, &cid) in ind_info.ctor_ids.iter().enumerate() {
        let DeclKind::Ctor(ci) = &ectx.state.env.get(cid).unwrap().kind else {
            unreachable!();
        };
        let nf = ci.num_fields as usize;
        let mut names = Vec::with_capacity(nf);
        let mut todo = Vec::new();
        match branch_pats.as_ref().map(|v| v[bi]) {
            None => {
                for i in 0..nf {
                    let base = if nf == 1 {
                        format!("{}_{}", scrut_name, bi)
                    } else {
                        format!("{}_{}_{}", scrut_name, bi, i)
                    };
                    names.push(fresh_unique_name(&goal.ctx, &base));
                }
            }
            Some(RcasesPat::Name(n)) => {
                if nf == 0 {
                    // 0-field constructor (e.g. zero, bfalse)
                } else if nf == 1 {
                    names.push(n.clone());
                } else if n == "_" {
                    for _ in 0..nf {
                        names.push(String::from("_"));
                    }
                } else {
                    return Err(ElabError::TacticFailed(format!(
                        "拆 / rcases: branch {} has {} fields; use tuple pattern",
                        bi, nf
                    )));
                }
            }
            Some(RcasesPat::Tuple(items)) => {
                if items.len() < nf {
                    return Err(ElabError::TacticFailed(format!(
                        "拆 / rcases: branch {} pattern has {} items for {} fields",
                        bi,
                        items.len(),
                        nf
                    )));
                }
                if items.len() == nf {
                    for (i, item) in items.iter().enumerate() {
                        match item {
                            RcasesPat::Name(n) => names.push(n.clone()),
                            sub => {
                                let tmp = fresh_unique_name(
                                    &goal.ctx,
                                    &format!("_rcb_{}_{}_{}", depth, bi, i),
                                );
                                names.push(tmp);
                                todo.push((i, sub.clone()));
                            }
                        }
                    }
                } else if nf >= 1 {
                    for (i, item) in items[..nf - 1].iter().enumerate() {
                        match item {
                            RcasesPat::Name(n) => names.push(n.clone()),
                            sub => {
                                let tmp = fresh_unique_name(
                                    &goal.ctx,
                                    &format!("_rcb_{}_{}_{}", depth, bi, i),
                                );
                                names.push(tmp);
                                todo.push((i, sub.clone()));
                            }
                        }
                    }
                    let tail_tmp = fresh_unique_name(
                        &goal.ctx,
                        &format!("_rcb_{}_{}_tail", depth, bi),
                    );
                    names.push(tail_tmp);
                    todo.push((nf - 1, RcasesPat::Tuple(items[nf - 1..].to_vec())));
                }
            }
            Some(RcasesPat::Alts(alts)) => {
                if nf == 1 {
                    let tmp = fresh_unique_name(&goal.ctx, &format!("_rcb_{}_{}_alt", depth, bi));
                    names.push(tmp);
                    todo.push((0, RcasesPat::Alts(alts.clone())));
                } else {
                    return Err(ElabError::TacticFailed(String::from(
                        "拆 / rcases: nested '|' only supported on 1-field branch",
                    )));
                }
            }
        }
        per_branch_names.push(names);
        branch_todo.push((nf, todo));
    }

    let (goals, spans) = elim_eterm_inner(
        ectx,
        goal,
        scrut_t,
        scrut_ty,
        scrut_eff,
        scrut_name,
        false,
        Some(&per_branch_names),
    )?;

    let mut out = Vec::new();
    for (bi, g) in goals.into_iter().enumerate() {
        let base_idx = spans[bi].0;
        let (nf, ref todo) = branch_todo[bi];
        if pat.is_none() {
            let mut cur_goals = vec![g];
            for i in 0..nf {
                let mut next_goals = Vec::new();
                for cg in cur_goals {
                    let pos = base_idx + i;
                    let should = cg
                        .ctx
                        .get(pos)
                        .is_some_and(|b| is_single_ctor_destructible(ectx, &cg.ctx, &b.ty));
                    if should {
                        let sub_idx = (cg.ctx.len() - 1 - pos) as u32;
                        let b = cg.ctx[pos].clone();
                        let res = rcases_eterm(
                            ectx,
                            cg,
                            ETerm::Var(sub_idx),
                            eterm_shift(&b.ty, sub_idx + 1, 0),
                            b.eff.clone(),
                            &b.name,
                            None,
                            depth + 1,
                        )?;
                        next_goals.extend(res);
                    } else {
                        next_goals.push(cg);
                    }
                }
                cur_goals = next_goals;
            }
            out.extend(cur_goals);
        } else if !todo.is_empty() {
            let mut cur_goals = vec![g];
            for (field_i, sub_pat) in todo {
                let mut next_goals = Vec::new();
                for cg in cur_goals {
                    let pos = base_idx + *field_i;
                    let sub_idx = (cg.ctx.len() - 1 - pos) as u32;
                    let b = cg.ctx[pos].clone();
                    let res = rcases_eterm(
                        ectx,
                        cg,
                        ETerm::Var(sub_idx),
                        eterm_shift(&b.ty, sub_idx + 1, 0),
                        b.eff.clone(),
                        &b.name,
                        Some(sub_pat),
                        depth + 1,
                    )?;
                    next_goals.extend(res);
                }
                cur_goals = next_goals;
            }
            out.extend(cur_goals);
        } else {
            out.push(g);
        }
    }
    Ok(out)
}

fn constructor_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    args: &[crate::ast::SExpr],
) -> Result<Vec<Goal>, ElabError> {
    let norm_target = eterm_whnf(ectx.state, &goal.ctx, &goal.target, 0)?;

    // Support Church-encoded existential `∀ (Q : Prop), (∀ (x : T) ..., ... -> Q) -> Q` (e.g. `极核` / 2-arg `商裂`)
    if let ETerm::Pi {
        role: q_role,
        dom_eff: q_eff,
        latent_eff: _,
        dom: q_dom,
        cod: q_cod,
    } = &norm_target
    {
        if matches!(**q_dom, ETerm::Sort(Level::Zero)) {
            let mut tmp_ctx = goal.ctx.clone();
            tmp_ctx.push(LocalBinder {
                name: String::from("_Q"),
                role: *q_role,
                ty: (**q_dom).clone(),
                eff: q_eff.clone(),
                val: None,
            });
            if let Ok(ETerm::Pi {
                role: h_role,
                dom_eff: h_eff,
                latent_eff: _,
                dom: h_dom,
                cod: h_cod,
            }) = eterm_whnf(ectx.state, &tmp_ctx, q_cod, 0)
            {
                if *h_cod == ETerm::Var(1) && !args.is_empty() {
                    let meta_start = ectx.state.metas.len();
                    let mut h_ctx = tmp_ctx;
                    h_ctx.push(LocalBinder {
                        name: String::from("_hQ"),
                        role: h_role,
                        ty: (*h_dom).clone(),
                        eff: h_eff.clone(),
                        val: None,
                    });
                    let mut cur_ty = eterm_shift(&h_dom, 1, 0);
                    let mut cur_term = ETerm::Var(0);
                    let mut arg_idx = 0usize;
                    let mut sub_metas: Vec<(u32, ETerm, TaintEffect)> = Vec::new();
                    loop {
                        let wty = eterm_whnf(ectx.state, &h_ctx, &cur_ty, 0)?;
                        if wty == ETerm::Var(1) {
                            break;
                        }
                        let ETerm::Pi {
                            role: _br,
                            dom_eff,
                            dom,
                            cod,
                            ..
                        } = wty
                        else {
                            return Err(ElabError::TacticFailed(String::from(
                                "立 / constructor failed on Church existential",
                            )));
                        };
                        if !dom_eff.le_taint(&goal.eff) {
                            return Err(ElabError::TaintDrop(String::from(
                                "constructor witness taint exceeds goal effect",
                            )));
                        }
                        if arg_idx < args.len() {
                            // Unshift dom by 2 since user arg lives in `goal.ctx` (not under Q, hQ)
                            let base_dom = unshift_if_closed_above(&dom, 2).ok_or_else(|| {
                                ElabError::TacticFailed(String::from(
                                    "constructor witness type cannot depend on internal Q",
                                ))
                            })?;
                            let (at, aeff) =
                                ectx.check(&mut goal.ctx, &args[arg_idx], &base_dom, &goal.eff, 0)?;
                            if !aeff.le_taint(&goal.eff) {
                                return Err(ElabError::TaintDrop(String::from(
                                    "constructor argument taint exceeds goal effect",
                                )));
                            }
                            arg_idx += 1;
                            let at_shifted = eterm_shift(&at, 2, 0);
                            cur_term = ETerm::app(cur_term, at_shifted.clone());
                            cur_ty = eterm_subst_top(&cod, &at_shifted);
                        } else {
                            let base_dom = unshift_if_closed_above(&dom, 2).ok_or_else(|| {
                                ElabError::TacticFailed(String::from(
                                    "constructor subgoal type cannot depend on internal Q",
                                ))
                            })?;
                            let m = ectx
                                .state
                                .fresh_meta(&goal.ctx, base_dom.clone(), dom_eff.clone());
                            let ETerm::Meta(mid, _) = m else {
                                unreachable!();
                            };
                            sub_metas.push((mid, base_dom, dom_eff));
                            let m_shifted = eterm_shift(&m, 2, 0);
                            cur_term = ETerm::app(cur_term, m_shifted.clone());
                            cur_ty = eterm_subst_top(&cod, &m_shifted);
                        }
                    }
                    if arg_idx < args.len() {
                        return Err(ElabError::TacticFailed(String::from(
                            "立 / constructor received too many witness arguments",
                        )));
                    }
                    let inner_lam = ETerm::Lam {
                        role: h_role,
                        dom_eff: h_eff,
                        capture_eff: goal.eff.clone(),
                        dom: h_dom,
                        body: Box::new(cur_term),
                    };
                    let outer_lam = ETerm::Lam {
                        role: *q_role,
                        dom_eff: q_eff.clone(),
                        capture_eff: goal.eff.clone(),
                        dom: q_dom.clone(),
                        body: Box::new(inner_lam),
                    };
                    ectx.state.metas[goal.meta_id as usize].solution = Some(outer_lam);
                    ectx.resolve_pending_instances()?;
                    return Ok(collect_new_meta_goals(ectx, &goal, meta_start, &sub_metas));
                }
            }
        }
    }

    let (head, _) = unfold_eterm_apps(&norm_target);
    let ETerm::Const(ind_id, _, ind_effs) = head.clone() else {
        return Err(ElabError::TacticFailed(format!(
            "立 / constructor failed: goal {:?} is not an inductive type",
            norm_target
        )));
    };
    let DeclKind::Inductive(ind_info) = ectx
        .state
        .env
        .get(ind_id)
        .ok_or_else(|| ElabError::TacticFailed(String::from("unknown inductive")))?
        .kind
        .clone()
    else {
        return Err(ElabError::TacticFailed(String::from(
            "立 / constructor failed: goal head is not an inductive",
        )));
    };
    if ind_info.ctor_ids.is_empty() {
        return Err(ElabError::TacticFailed(String::from(
            "立 / constructor failed: inductive has 0 constructors",
        )));
    }

    let try_ctor = |ectx: &mut ElabContext<'_>,
                    goal: &mut Goal,
                    cid: ConstId|
     -> Result<Vec<Goal>, ElabError> {
        let meta_start = ectx.state.metas.len();
        let cdecl = ectx.state.env.get(cid).unwrap().clone();
        let DeclKind::Ctor(cinfo) = &cdecl.kind else {
            unreachable!();
        };
        let total_binders = (ind_info.num_params + cinfo.num_fields) as usize;
        let lvls: Vec<Level> = (0..cdecl.level_params)
            .map(|_| ectx.fresh_level_meta())
            .collect();
        let effs: Vec<TaintEffect> = if cdecl.eff_params as usize == ind_effs.len() {
            ind_effs.to_vec()
        } else {
            vec![TaintEffect::clean_s1(); cdecl.eff_params as usize]
        };
        let inst_ty = cdecl
            .ty
            .inst_levels_and_effs(&lvls, &effs, &mut ectx.state.budget)?;
        let mut cur_ty = term_to_eterm(&inst_ty);
        let mut cur_term = ETerm::Const(
            cid,
            lvls.into_boxed_slice(),
            effs.into_boxed_slice(),
        );
        let mut created: Vec<(u32, ETerm, TaintEffect)> = Vec::new();
        let np = ind_info.num_params as usize;
        let mut field_metas: Vec<(u32, ETerm, TaintEffect, RoleSlot)> = Vec::new();

        for b_idx in 0..total_binders {
            let ETerm::Pi {
                role,
                dom_eff,
                dom,
                cod,
                ..
            } = eterm_whnf(ectx.state, &goal.ctx, &cur_ty, 0)?
            else {
                return Err(ElabError::TacticFailed(String::from(
                    "constructor telescope mismatch",
                )));
            };
            if !dom_eff.le_taint(&goal.eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "constructor field effect exceeds goal effect",
                )));
            }
            let m = ectx
                .state
                .fresh_meta(&goal.ctx, (*dom).clone(), dom_eff.clone());
            let ETerm::Meta(mid, _) = m else {
                unreachable!();
            };
            created.push((mid, (*dom).clone(), dom_eff.clone()));
            if b_idx >= np {
                field_metas.push((mid, *dom, dom_eff, role));
            }
            cur_term = ETerm::app(cur_term, m.clone());
            cur_ty = eterm_subst_top(&cod, &m);
        }

        let target_z = eterm_zonk(&ectx.state.metas, &goal.target);
        let ty_z = eterm_zonk(&ectx.state.metas, &cur_ty);
        ectx.unify_with_levels(&mut goal.ctx, &ty_z, &target_z, 0)?;

        // Supply explicit user witness/refine arguments to remaining unsolved fields
        let mut arg_pos = 0usize;
        for (mid, mty, meff, _role) in &field_metas {
            if arg_pos >= args.len() {
                break;
            }
            if ectx.state.metas[*mid as usize].solution.is_some() {
                continue;
            }
            let fty_z = eterm_zonk(&ectx.state.metas, mty);
            let (at, aeff) = ectx.check(&mut goal.ctx, &args[arg_pos], &fty_z, meff, 0)?;
            if !aeff.le_taint(&goal.eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "constructor witness taint exceeds goal effect",
                )));
            }
            let m_term = ETerm::Meta(
                *mid,
                (0..goal.ctx.len())
                    .map(|i| ETerm::Var((goal.ctx.len() - 1 - i) as u32))
                    .collect(),
            );
            ectx.unify_with_levels(&mut goal.ctx, &m_term, &at, 0)?;
            arg_pos += 1;
        }
        if arg_pos < args.len() {
            return Err(ElabError::TacticFailed(String::from(
                "立 / constructor received too many arguments",
            )));
        }

        ectx.resolve_pending_instances()?;
        ectx.state.metas[goal.meta_id as usize].solution = Some(cur_term);
        Ok(collect_new_meta_goals(ectx, goal, meta_start, &created))
    };

    if ind_info.ctor_ids.len() == 1 {
        let cid = ind_info.ctor_ids[0];
        return try_ctor(ectx, &mut goal, cid);
    }

    let mut successes = Vec::new();
    for &cid in &ind_info.ctor_ids {
        let snap = ectx.state.snapshot();
        let meta_len = ectx.state.metas.len();
        let lvl_len = ectx.state.level_metas.len();
        let mut g_try = goal.clone();
        if try_ctor(ectx, &mut g_try, cid).is_ok() {
            successes.push(cid);
        }
        ectx.state.restore(snap);
        ectx.state.metas.truncate(meta_len);
        ectx.state.level_metas.truncate(lvl_len);
    }
    if successes.len() == 1 || (!successes.is_empty() && !args.is_empty()) {
        return try_ctor(ectx, &mut goal, successes[0]);
    }
    if successes.is_empty() {
        Err(ElabError::TacticFailed(String::from(
            "立 / constructor failed: no constructor unifies with goal",
        )))
    } else {
        Err(ElabError::TacticFailed(format!(
            "立 / constructor failed: {} constructors match goal; use 施 with constructor name",
            successes.len()
        )))
    }
}

fn unshift_if_closed_above(t: &ETerm, k: u32) -> Option<ETerm> {
    fn go(t: &ETerm, cutoff: u32, k: u32) -> Option<ETerm> {
        match t {
            ETerm::Sort(l) => Some(ETerm::Sort(l.clone())),
            ETerm::Const(id, ls, es) => Some(ETerm::Const(*id, ls.clone(), es.clone())),
            ETerm::Var(v) => {
                if *v < cutoff {
                    Some(ETerm::Var(*v))
                } else if *v >= cutoff + k {
                    Some(ETerm::Var(*v - k))
                } else {
                    None
                }
            }
            ETerm::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } => Some(ETerm::Pi {
                role: *role,
                dom_eff: dom_eff.clone(),
                latent_eff: latent_eff.clone(),
                dom: Box::new(go(dom, cutoff, k)?),
                cod: Box::new(go(cod, cutoff + 1, k)?),
            }),
            ETerm::Lam {
                role,
                dom_eff,
                capture_eff,
                dom,
                body,
            } => Some(ETerm::Lam {
                role: *role,
                dom_eff: dom_eff.clone(),
                capture_eff: capture_eff.clone(),
                dom: Box::new(go(dom, cutoff, k)?),
                body: Box::new(go(body, cutoff + 1, k)?),
            }),
            ETerm::App(f, a) => Some(ETerm::App(
                Box::new(go(f, cutoff, k)?),
                Box::new(go(a, cutoff, k)?),
            )),
            ETerm::Let { dom, val, body } => Some(ETerm::Let {
                dom: Box::new(go(dom, cutoff, k)?),
                val: Box::new(go(val, cutoff, k)?),
                body: Box::new(go(body, cutoff + 1, k)?),
            }),
            ETerm::Meta(id, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(go(a, cutoff, k)?);
                }
                Some(ETerm::Meta(*id, out))
            }
        }
    }
    go(t, 0, k)
}

fn collect_new_meta_goals(
    ectx: &ElabContext<'_>,
    goal: &Goal,
    meta_start: usize,
    preferred: &[(u32, ETerm, TaintEffect)],
) -> Vec<Goal> {
    let mut subgoals = Vec::new();
    let mut seen = alloc::collections::BTreeSet::new();
    for (mid, mty, meff) in preferred {
        if (*mid as usize) >= meta_start
            && ectx.state.metas[*mid as usize].solution.is_none()
            && seen.insert(*mid)
        {
            subgoals.push(Goal {
                meta_id: *mid,
                ctx: goal.ctx.clone(),
                target: eterm_zonk(&ectx.state.metas, mty),
                eff: meff.clone(),
            });
        }
    }
    for mid in meta_start..ectx.state.metas.len() {
        let mid_u = mid as u32;
        if mid_u != goal.meta_id
            && ectx.state.metas[mid].solution.is_none()
            && seen.insert(mid_u)
        {
            let entry = &ectx.state.metas[mid];
            subgoals.push(Goal {
                meta_id: mid_u,
                ctx: entry.ctx.clone(),
                target: eterm_zonk(&ectx.state.metas, &entry.ty),
                eff: entry.eff.clone(),
            });
        }
    }
    subgoals
}

#[derive(Clone)]
struct FwdFact {
    term: ETerm,
    ty: ETerm,
    eff: TaintEffect,
    is_prop: bool,
}

fn is_prop_ty(ectx: &mut ElabContext<'_>, ctx: &mut Vec<LocalBinder>, ty: &ETerm) -> bool {
    if let Ok((s, _)) = ectx.infer_eterm_type(ctx, ty, 0) {
        if let Ok(ETerm::Sort(l)) = eterm_whnf(ectx.state, ctx, &s, 0) {
            return level_is_always_zero(&l, &mut ectx.state.budget).unwrap_or(false);
        }
    }
    false
}

fn build_false_elim(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    target: &ETerm,
    goal_eff: &TaintEffect,
    false_id: ConstId,
    false_proof: ETerm,
) -> Result<ETerm, ElabError> {
    let DeclKind::Inductive(false_info) = ectx.state.env.get(false_id).unwrap().kind.clone() else {
        unreachable!();
    };
    let (target_sort, _) = ectx.infer_eterm_type(ctx, target, 0)?;
    let ETerm::Sort(motive_lvl) = eterm_whnf(ectx.state, ctx, &target_sort, 0)? else {
        return Err(ElabError::TacticFailed(String::from(
            "goal is not a well-sorted type",
        )));
    };
    let mut rec_lvls = Vec::new();
    if false_info.allows_large_elim {
        rec_lvls.push(motive_lvl);
    }
    let false_ty = ETerm::Const(false_id, Box::new([]), Box::new([]));
    let mut m_ctx = ctx.to_vec();
    m_ctx.push(LocalBinder {
        name: String::from("_f"),
        role: RoleSlot::Proof,
        ty: false_ty.clone(),
        eff: TaintEffect::clean_s1(),
        val: None,
    });
    let shifted_target = eterm_shift(target, 1, 0);
    let (_, teff) = ectx.infer_eterm_type(&mut m_ctx, &shifted_target, 0)?;
    let cap = ectx
        .compute_outer_capture(ctx, &shifted_target)?
        .join(&teff)?
        .join(goal_eff)?;
    let motive = ETerm::Lam {
        role: RoleSlot::Proof,
        dom_eff: TaintEffect::clean_s1(),
        capture_eff: cap,
        dom: Box::new(false_ty),
        body: Box::new(shifted_target),
    };
    Ok(mk_eterm_apps(
        ETerm::Const(false_info.rec_id, rec_lvls.into_boxed_slice(), Box::new([])),
        vec![motive, false_proof],
    ))
}

fn push_fwd_fact(
    facts: &mut Vec<FwdFact>,
    term: ETerm,
    ty: ETerm,
    eff: TaintEffect,
    is_prop: bool,
) {
    if facts.len() < 64 && !facts.iter().any(|f| f.ty == ty) {
        facts.push(FwdFact {
            term,
            ty,
            eff,
            is_prop,
        });
    }
}

fn is_deq_fact(ectx: &mut ElabContext<'_>, ctx: &[LocalBinder], ty: &ETerm) -> bool {
    let Some((eq_id, _)) = ectx.find_eq_inductive() else {
        return false;
    };
    let Ok(wn) = eterm_whnf(ectx.state, ctx, ty, 0) else {
        return false;
    };
    let (h, args) = unfold_eterm_apps(&wn);
    matches!(h, ETerm::Const(cid, _, _) if *cid == eq_id) && args.len() == 3
}

fn unpack_conj_and_structs(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    start: usize,
    facts: &mut Vec<FwdFact>,
) {
    let and_id = ectx.find_binary_prop_ind(1, &[2]);
    let and_parts = and_id.and_then(|aid| {
        if let Some(DeclKind::Inductive(and_info)) = ectx.state.env.get(aid).map(|d| d.kind.clone()) {
            let rec_lvls: Box<[Level]> = match ectx.state.env.get(and_info.rec_id).map(|d| d.level_params) {
                Some(lp) if lp > 0 => vec![Level::Zero; lp as usize].into_boxed_slice(),
                _ => Box::new([]),
            };
            Some((aid, and_info.rec_id, rec_lvls))
        } else {
            None
        }
    });
    let mut fi = start;
    while fi < facts.len() && facts.len() < 64 {
        let f = facts[fi].clone();
        fi += 1;
        let Ok(wn) = eterm_whnf(ectx.state, ctx, &f.ty, 0) else {
            continue;
        };
        let (h, args) = unfold_eterm_apps(&wn);
        if let Some((aid, rec_id, ref rec_lvls)) = and_parts {
            if matches!(h, ETerm::Const(cid, _, _) if *cid == aid) && args.len() == 2 {
                let p_ty = args[0].clone();
                let q_ty = args[1].clone();
                let and_ty = wn.clone();
                let fst_motive = ETerm::lam_clean(RoleSlot::Proof, and_ty.clone(), eterm_shift(&p_ty, 1, 0));
                let fst_minor = ETerm::lam_clean(
                    RoleSlot::Proof,
                    p_ty.clone(),
                    ETerm::lam_clean(RoleSlot::Proof, eterm_shift(&q_ty, 1, 0), ETerm::Var(1)),
                );
                let fst_pf = mk_eterm_apps(
                    ETerm::Const(rec_id, rec_lvls.clone(), Box::new([])),
                    vec![p_ty.clone(), q_ty.clone(), fst_motive, fst_minor, f.term.clone()],
                );
                push_fwd_fact(facts, fst_pf, p_ty.clone(), f.eff.clone(), true);

                let snd_motive = ETerm::lam_clean(RoleSlot::Proof, and_ty, eterm_shift(&q_ty, 1, 0));
                let snd_minor = ETerm::lam_clean(
                    RoleSlot::Proof,
                    p_ty.clone(),
                    ETerm::lam_clean(RoleSlot::Proof, eterm_shift(&q_ty, 1, 0), ETerm::Var(0)),
                );
                let snd_pf = mk_eterm_apps(
                    ETerm::Const(rec_id, rec_lvls.clone(), Box::new([])),
                    vec![p_ty, q_ty.clone(), snd_motive, snd_minor, f.term],
                );
                push_fwd_fact(facts, snd_pf, q_ty, f.eff, true);
                continue;
            }
        }
        if let ETerm::Const(sid, lvls, effs) = h {
            if let Some(sinfo) = ectx.tc.structs.get(sid).cloned() {
                if args.len() == sinfo.num_params as usize {
                    let mut cctx = ctx.to_vec();
                    for (_, proj_id) in &sinfo.fields {
                        if facts.len() >= 64 {
                            break;
                        }
                        let mut pargs: Vec<ETerm> = args.iter().map(|a| (*a).clone()).collect();
                        pargs.push(f.term.clone());
                        let pterm = mk_eterm_apps(
                            ETerm::Const(*proj_id, lvls.clone(), effs.clone()),
                            pargs,
                        );
                        if let Ok((pty, _)) = ectx.infer_eterm_type(&mut cctx, &pterm, 0) {
                            let ip = is_prop_ty(ectx, &mut cctx, &pty);
                            if ip {
                                push_fwd_fact(facts, pterm, pty, f.eff.clone(), true);
                            }
                        }
                    }
                }
            }
        }
    }
}

fn collect_ctx_facts_and_unpack(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    goal_eff: &TaintEffect,
    facts: &mut Vec<FwdFact>,
) {
    for pos in 0..ctx.len() {
        let eff = ctx[pos].eff.clone();
        if !eff.le_taint(goal_eff) {
            continue;
        }
        let idx = (ctx.len() - 1 - pos) as u32;
        let ty = eterm_shift(&ctx[pos].ty, idx + 1, 0);
        let ip = is_prop_ty(ectx, ctx, &ty);
        push_fwd_fact(facts, ETerm::Var(idx), ty, eff, ip);
    }
    unpack_conj_and_structs(ectx, ctx, 0, facts);
}

fn derive_eq_rewrites(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    goal_eff: &TaintEffect,
    facts: &mut Vec<FwdFact>,
    max_rewrites: usize,
) -> Result<(), ElabError> {
    let Some((eq_id, refl_id)) = ectx.find_eq_inductive() else {
        return Ok(());
    };
    let DeclKind::Inductive(eq_info) = &ectx.state.env.get(eq_id).unwrap().kind else {
        return Ok(());
    };
    let eq_rec_id = eq_info.rec_id;
    let mut derived = 0usize;
    let eq_snapshot_len = facts.len();
    for ei in 0..eq_snapshot_len {
        if derived >= max_rewrites || facts.len() >= 64 {
            break;
        }
        let eq_f = facts[ei].clone();
        if !eq_f.eff.le_taint(goal_eff) || has_unsolved_meta(&ectx.state.metas, &eq_f.term) {
            continue;
        }
        let Ok(norm_eq_ty) = eterm_whnf(ectx.state, ctx, &eq_f.ty, 0) else {
            continue;
        };
        let (head, args) = unfold_eterm_apps(&norm_eq_ty);
        let ETerm::Const(cid, eq_lvls, eq_effs) = head.clone() else {
            continue;
        };
        if cid != eq_id || args.len() != 3 {
            continue;
        }
        let carrier_ty = args[0].clone();
        let lhs = args[1].clone();
        let rhs = args[2].clone();
        if lhs == rhs
            || has_unsolved_meta(&ectx.state.metas, &lhs)
            || has_unsolved_meta(&ectx.state.metas, &rhs)
        {
            continue;
        }
        let mut sym_cache: Option<ETerm> = None;
        let fact_len = facts.len();
        for fi in 0..fact_len {
            if fi == ei || derived >= max_rewrites || facts.len() >= 64 {
                break;
            }
            let f = facts[fi].clone();
            if !f.is_prop || has_unsolved_meta(&ectx.state.metas, &f.term) {
                continue;
            }
            let Ok(comb_eff) = f.eff.join(&eq_f.eff) else {
                continue;
            };
            if !comb_eff.le_taint(goal_eff) {
                continue;
            }
            for rev in [false, true] {
                if derived >= max_rewrites || facts.len() >= 64 {
                    break;
                }
                let (needle, replacement) = if !rev { (&lhs, &rhs) } else { (&rhs, &lhs) };
                let Ok((body_with_y, new_ty, found)) =
                    rewrite_replace_both(ectx, ctx, &f.ty, needle, replacement, 0)
                else {
                    continue;
                };
                if !found || new_ty == f.ty || facts.iter().any(|x| x.ty == new_ty) {
                    continue;
                }
                let transport_eq = if !rev {
                    eq_f.term.clone()
                } else {
                    sym_cache
                        .get_or_insert_with(|| {
                            build_sym_eq_term(
                                eq_id,
                                refl_id,
                                eq_rec_id,
                                &eq_lvls,
                                &eq_effs,
                                &carrier_ty,
                                &lhs,
                                &rhs,
                                &eq_f.eff,
                                eq_f.term.clone(),
                            )
                        })
                        .clone()
                };
                let motive = ETerm::Lam {
                    role: RoleSlot::Value,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: comb_eff.clone(),
                    dom: Box::new(carrier_ty.clone()),
                    body: Box::new(ETerm::Lam {
                        role: RoleSlot::Proof,
                        dom_eff: TaintEffect::clean_s1(),
                        capture_eff: comb_eff.clone(),
                        dom: Box::new(mk_eterm_apps(
                            ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
                            vec![
                                eterm_shift(&carrier_ty, 1, 0),
                                eterm_shift(needle, 1, 0),
                                ETerm::Var(0),
                            ],
                        )),
                        body: Box::new(body_with_y),
                    }),
                };
                let mut rec_lvls = eq_lvls.to_vec();
                rec_lvls.push(Level::Zero);
                let new_pf = mk_eterm_apps(
                    ETerm::Const(eq_rec_id, rec_lvls.into_boxed_slice(), eq_effs.clone()),
                    vec![
                        carrier_ty.clone(),
                        needle.clone(),
                        motive,
                        f.term.clone(),
                        replacement.clone(),
                        transport_eq,
                    ],
                );
                push_fwd_fact(facts, new_pf, new_ty, comb_eff.clone(), true);
                derived += 1;
            }
        }
    }
    Ok(())
}

fn forward_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    steps_opt: Option<u32>,
    lemmas: &[crate::ast::SExpr],
) -> Result<Vec<Goal>, ElabError> {
    let max_steps = steps_opt.unwrap_or(4).clamp(1, 6);
    let mut facts: Vec<FwdFact> = Vec::new();
    collect_ctx_facts_and_unpack(ectx, &mut goal.ctx, &goal.eff, &mut facts);
    for lem in lemmas {
        let (t, ty, eff) = ectx.infer(&mut goal.ctx, lem, 0)?;
        if !eff.le_taint(&goal.eff) {
            return Err(ElabError::TaintDrop(String::from(
                "forward lemma taint exceeds goal effect",
            )));
        }
        let ip = is_prop_ty(ectx, &mut goal.ctx, &ty);
        push_fwd_fact(&mut facts, t, ty, eff, ip);
    }
    let initial_len = facts.len();
    unpack_conj_and_structs(ectx, &goal.ctx, 0, &mut facts);
    derive_eq_rewrites(ectx, &mut goal.ctx, &goal.eff, &mut facts, 16)?;

    let try_close = |ectx: &mut ElabContext<'_>,
                     goal: &mut Goal,
                     facts: &[FwdFact]|
     -> Result<bool, ElabError> {
        let tz = eterm_zonk(&ectx.state.metas, &goal.target);
        if let Some(proof) = try_close_trivial(ectx, &mut goal.ctx, &tz)? {
            ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
            return Ok(true);
        }
        if let Some(proof) = try_close_eq_by_chain_or_congr(
            ectx,
            &mut goal.ctx,
            &goal.eff,
            facts,
            &tz,
        )? {
            ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
            return Ok(true);
        }
        for f in facts {
            if has_unsolved_meta(&ectx.state.metas, &f.term) {
                continue;
            }
            let snap = ectx.state.snapshot();
            if ectx.unify_with_levels(&mut goal.ctx, &f.ty, &goal.target, 0).is_ok() {
                let sol = eterm_zonk(&ectx.state.metas, &f.term);
                if !has_unsolved_meta(&ectx.state.metas, &sol) {
                    ectx.state.metas[goal.meta_id as usize].solution = Some(sol);
                    return Ok(true);
                }
            }
            ectx.state.restore(snap);
        }
        if let Some(false_id) = ectx.find_false_ind() {
            for f in facts {
                if let Ok(wn) = eterm_whnf(ectx.state, &goal.ctx, &f.ty, 0) {
                    if matches!(wn, ETerm::Const(cid, _, _) if cid == false_id) {
                        let elim = build_false_elim(
                            ectx,
                            &mut goal.ctx,
                            &goal.target,
                            &goal.eff,
                            false_id,
                            f.term.clone(),
                        )?;
                        ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    };

    if try_close(ectx, &mut goal, &facts)? {
        return Ok(vec![]);
    }

    let mut work_budget = 256usize;
    for _step in 0..max_steps {
        let mut new_facts: Vec<FwdFact> = Vec::new();
        for fi in 0..facts.len() {
            if work_budget == 0 || facts.len() + new_facts.len() >= 64 {
                break;
            }
            let f = facts[fi].clone();
            let Ok(wn) = eterm_whnf(ectx.state, &goal.ctx, &f.ty, 0) else {
                continue;
            };
            if !matches!(wn, ETerm::Pi { .. }) {
                continue;
            }
            if let Some(closed_goal) = forward_expand_pi(
                ectx,
                &mut goal,
                &f,
                &facts,
                &mut new_facts,
                &mut work_budget,
            )? {
                let _ = closed_goal;
                return Ok(vec![]);
            }
        }
        let prev_len = facts.len();
        for nf in new_facts {
            push_fwd_fact(&mut facts, nf.term, nf.ty, nf.eff, nf.is_prop);
        }
        unpack_conj_and_structs(ectx, &goal.ctx, prev_len, &mut facts);
        derive_eq_rewrites(ectx, &mut goal.ctx, &goal.eff, &mut facts, 8)?;
        if try_close(ectx, &mut goal, &facts)? {
            return Ok(vec![]);
        }
        if facts.len() == prev_len {
            break;
        }
    }

    for f in &facts {
        if !is_deq_fact(ectx, &goal.ctx, &f.ty) {
            continue;
        }
        for rev in [false, true] {
            let snap = ectx.state.snapshot();
            if let Ok(mut gs) = rewrite_goal_with_eq_term(
                ectx,
                goal.clone(),
                f.term.clone(),
                f.ty.clone(),
                f.eff.clone(),
                rev,
            ) {
                if gs.len() == 1 && try_close(ectx, &mut gs[0], &facts)? {
                    return Ok(vec![]);
                }
            }
            ectx.state.restore(snap);
        }
    }

    if facts.len() > initial_len {
        let count = (facts.len() - initial_len).min(8);
        let derived = &facts[initial_len..initial_len + count];
        let mut cur_ctx = goal.ctx.clone();
        let mut cur_target = goal.target.clone();
        let mut wraps: Vec<(ETerm, TaintEffect, ETerm)> = Vec::with_capacity(count);
        for (i, df) in derived.iter().enumerate() {
            let shifted_pf = eterm_shift(&df.term, i as u32, 0);
            let shifted_ty = eterm_shift(&df.ty, i as u32, 0);
            wraps.push((shifted_ty.clone(), df.eff.clone(), shifted_pf));
            cur_ctx.push(LocalBinder {
                name: format!("_fwd{}", i),
                role: RoleSlot::Proof,
                ty: shifted_ty,
                eff: df.eff.clone(),
                val: None,
            });
            cur_target = eterm_shift(&cur_target, 1, 0);
        }
        let sub_m = ectx.state.fresh_meta(&cur_ctx, cur_target.clone(), goal.eff.clone());
        let ETerm::Meta(sub_id, _) = sub_m else {
            unreachable!();
        };
        let mut proof = sub_m;
        for (dty, deff, dpf) in wraps.into_iter().rev() {
            let lam = ETerm::Lam {
                role: RoleSlot::Proof,
                dom_eff: deff,
                capture_eff: goal.eff.clone(),
                dom: Box::new(dty),
                body: Box::new(proof),
            };
            proof = ETerm::app(lam, dpf);
        }
        ectx.state.metas[goal.meta_id as usize].solution = Some(proof);
        return Ok(vec![Goal {
            meta_id: sub_id,
            ctx: cur_ctx,
            target: cur_target,
            eff: goal.eff,
        }]);
    }

    Err(ElabError::TacticFailed(String::from(
        "推 / forward made no progress and could not close goal",
    )))
}

fn forward_expand_pi(
    ectx: &mut ElabContext<'_>,
    goal: &mut Goal,
    head_fact: &FwdFact,
    facts: &[FwdFact],
    new_facts: &mut Vec<FwdFact>,
    work_budget: &mut usize,
) -> Result<Option<()>, ElabError> {
    #[allow(clippy::too_many_arguments)]
    fn dfs(
        ectx: &mut ElabContext<'_>,
        goal: &mut Goal,
        cur_term: ETerm,
        cur_ty: ETerm,
        cur_eff: TaintEffect,
        open_non_prop: Vec<(u32, ETerm)>,
        depth: u32,
        facts: &[FwdFact],
        new_facts: &mut Vec<FwdFact>,
        work_budget: &mut usize,
    ) -> Result<Option<()>, ElabError> {
        if *work_budget == 0 || new_facts.len() >= 16 {
            return Ok(None);
        }
        let wn = eterm_whnf(ectx.state, &goal.ctx, &cur_ty, 0)?;

        // If we applied >= 1 premise or are at a non-Pi conclusion, try matching goal or emitting fact
        if depth > 0 {
            let unsolved: Vec<(u32, ETerm)> = open_non_prop
                .iter()
                .filter(|(mid, _)| ectx.state.metas[*mid as usize].solution.is_none())
                .cloned()
                .collect();
            if unsolved.is_empty() {
                let term_z = eterm_zonk(&ectx.state.metas, &cur_term);
                let ty_z = eterm_zonk(&ectx.state.metas, &wn);
                if !has_unsolved_meta(&ectx.state.metas, &term_z)
                    && !has_unsolved_meta(&ectx.state.metas, &ty_z)
                    && cur_eff.le_taint(&goal.eff)
                {
                    let snap = ectx.state.snapshot();
                    if ectx.unify_with_levels(&mut goal.ctx, &ty_z, &goal.target, 0).is_ok() {
                        let sol = eterm_zonk(&ectx.state.metas, &term_z);
                        if !has_unsolved_meta(&ectx.state.metas, &sol) {
                            ectx.state.metas[goal.meta_id as usize].solution = Some(sol);
                            return Ok(Some(()));
                        }
                    }
                    ectx.state.restore(snap);
                    if !matches!(wn, ETerm::Pi { .. }) && !facts.iter().any(|x| x.ty == ty_z) && !new_facts.iter().any(|x| x.ty == ty_z) {
                        let ip = is_prop_ty(ectx, &mut goal.ctx, &ty_z);
                        new_facts.push(FwdFact {
                            term: term_z,
                            ty: ty_z,
                            eff: cur_eff.clone(),
                            is_prop: ip,
                        });
                    }
                }
            } else if !matches!(wn, ETerm::Pi { .. }) && unsolved.len() <= 2 {
                // First try unifying directly against `goal.target` to solve trailing value metas
                let snap = ectx.state.snapshot();
                if ectx.unify_with_levels(&mut goal.ctx, &wn, &goal.target, 0).is_ok() {
                    let sol = eterm_zonk(&ectx.state.metas, &cur_term);
                    if !has_unsolved_meta(&ectx.state.metas, &sol) && cur_eff.le_taint(&goal.eff) {
                        ectx.state.metas[goal.meta_id as usize].solution = Some(sol);
                        return Ok(Some(()));
                    }
                }
                ectx.state.restore(snap);

                // Otherwise instantiate up to 2 trailing non-Prop metas from non-Prop local facts
                let (mid0, mty0) = &unsolved[0];
                let mty0_z = eterm_zonk(&ectx.state.metas, mty0);
                let mut tried0 = 0usize;
                for af in facts {
                    if af.is_prop || !af.eff.le_taint(&goal.eff) || tried0 >= 4 {
                        continue;
                    }
                    let snap0 = ectx.state.snapshot();
                    let meta_len0 = ectx.state.metas.len();
                    let lvl_len0 = ectx.state.level_metas.len();
                    if ectx.unify_with_levels(&mut goal.ctx, &af.ty, &mty0_z, 0).is_ok() {
                        tried0 += 1;
                        ectx.state.metas[*mid0 as usize].solution = Some(af.term.clone());
                        if unsolved.len() == 1 {
                            let tz = eterm_zonk(&ectx.state.metas, &cur_term);
                            let yz = eterm_zonk(&ectx.state.metas, &wn);
                            if !has_unsolved_meta(&ectx.state.metas, &tz)
                                && !has_unsolved_meta(&ectx.state.metas, &yz)
                                && !facts.iter().any(|x| x.ty == yz)
                                && !new_facts.iter().any(|x| x.ty == yz)
                            {
                                let ip = is_prop_ty(ectx, &mut goal.ctx, &yz);
                                new_facts.push(FwdFact {
                                    term: tz,
                                    ty: yz,
                                    eff: cur_eff.join(&af.eff)?,
                                    is_prop: ip,
                                });
                            }
                        } else {
                            let (mid1, mty1) = &unsolved[1];
                            let mty1_z = eterm_zonk(&ectx.state.metas, mty1);
                            let mut tried1 = 0usize;
                            for bf in facts {
                                if bf.is_prop || !bf.eff.le_taint(&goal.eff) || tried1 >= 4 {
                                    continue;
                                }
                                let snap1 = ectx.state.snapshot();
                                let meta_len1 = ectx.state.metas.len();
                                let lvl_len1 = ectx.state.level_metas.len();
                                if ectx.unify_with_levels(&mut goal.ctx, &bf.ty, &mty1_z, 0).is_ok() {
                                    tried1 += 1;
                                    ectx.state.metas[*mid1 as usize].solution = Some(bf.term.clone());
                                    let tz = eterm_zonk(&ectx.state.metas, &cur_term);
                                    let yz = eterm_zonk(&ectx.state.metas, &wn);
                                    if !has_unsolved_meta(&ectx.state.metas, &tz)
                                        && !has_unsolved_meta(&ectx.state.metas, &yz)
                                        && !facts.iter().any(|x| x.ty == yz)
                                        && !new_facts.iter().any(|x| x.ty == yz)
                                    {
                                        let ip = is_prop_ty(ectx, &mut goal.ctx, &yz);
                                        new_facts.push(FwdFact {
                                            term: tz,
                                            ty: yz,
                                            eff: cur_eff.join(&af.eff)?.join(&bf.eff)?,
                                            is_prop: ip,
                                        });
                                    }
                                }
                                ectx.state.restore(snap1);
                                ectx.state.metas.truncate(meta_len1);
                                ectx.state.level_metas.truncate(lvl_len1);
                            }
                        }
                    }
                    ectx.state.restore(snap0);
                    ectx.state.metas.truncate(meta_len0);
                    ectx.state.level_metas.truncate(lvl_len0);
                }
            }
        }

        if depth >= 6 {
            return Ok(None);
        }
        let ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } = wn
        else {
            return Ok(None);
        };
        if !dom_eff.le_taint(&goal.eff) {
            return Ok(None);
        }
        let dom_is_prop = matches!(role, RoleSlot::Premise | RoleSlot::Proof)
            || is_prop_ty(ectx, &mut goal.ctx, &dom);

        if dom_is_prop {
            let mut matches = 0usize;
            for arg_f in facts {
                if *work_budget == 0 || matches >= 8 {
                    break;
                }
                if !arg_f.eff.le_taint(goal.eff.clone().join(&dom_eff).as_ref().unwrap_or(&goal.eff)) {
                    continue;
                }
                *work_budget -= 1;
                let snap = ectx.state.snapshot();
                let meta_len = ectx.state.metas.len();
                let lvl_len = ectx.state.level_metas.len();
                let dom_z = eterm_zonk(&ectx.state.metas, &dom);
                if ectx.unify_with_levels(&mut goal.ctx, &arg_f.ty, &dom_z, 0).is_ok() {
                    matches += 1;
                    let next_term = ETerm::app(cur_term.clone(), arg_f.term.clone());
                    let next_ty = eterm_subst_top(&cod, &arg_f.term);
                    let next_eff = cur_eff.join(&arg_f.eff)?.join(&latent_eff)?;
                    if let Some(()) = dfs(
                        ectx,
                        goal,
                        next_term,
                        next_ty,
                        next_eff,
                        open_non_prop.clone(),
                        depth + 1,
                        facts,
                        new_facts,
                        work_budget,
                    )? {
                        return Ok(Some(()));
                    }
                }
                ectx.state.restore(snap);
                ectx.state.metas.truncate(meta_len);
                ectx.state.level_metas.truncate(lvl_len);
            }
            Ok(None)
        } else {
            let snap = ectx.state.snapshot();
            let meta_len = ectx.state.metas.len();
            let lvl_len = ectx.state.level_metas.len();
            let m = ectx.state.fresh_meta(&goal.ctx, (*dom).clone(), dom_eff.clone());
            let ETerm::Meta(mid, _) = m else {
                unreachable!();
            };
            let mut next_open = open_non_prop;
            next_open.push((mid, *dom));
            let next_term = ETerm::app(cur_term, m.clone());
            let next_ty = eterm_subst_top(&cod, &m);
            let next_eff = cur_eff.join(&latent_eff)?;
            let res = dfs(
                ectx,
                goal,
                next_term,
                next_ty,
                next_eff,
                next_open,
                depth + 1,
                facts,
                new_facts,
                work_budget,
            )?;
            if res.is_some() {
                return Ok(Some(()));
            }
            ectx.state.restore(snap);
            ectx.state.metas.truncate(meta_len);
            ectx.state.level_metas.truncate(lvl_len);
            Ok(None)
        }
    }

    let snap = ectx.state.snapshot();
    let meta_len = ectx.state.metas.len();
    let lvl_len = ectx.state.level_metas.len();
    let res = dfs(
        ectx,
        goal,
        head_fact.term.clone(),
        head_fact.ty.clone(),
        head_fact.eff.clone(),
        Vec::new(),
        0,
        facts,
        new_facts,
        work_budget,
    )?;
    if res.is_some() {
        return Ok(Some(()));
    }
    ectx.state.restore(snap);
    ectx.state.metas.truncate(meta_len);
    ectx.state.level_metas.truncate(lvl_len);
    Ok(None)
}

fn contradict_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    arg_expr: Option<&crate::ast::SExpr>,
) -> Result<Vec<Goal>, ElabError> {
    let Some(false_id) = ectx.find_false_ind() else {
        return Err(ElabError::TacticFailed(String::from(
            "反 / contradiction failed: DFalse / 悖 not in scope",
        )));
    };
    let eq_ind_opt = ectx.find_eq_inductive();

    let try_refute_eq = |ectx: &mut ElabContext<'_>,
                         ctx: &mut Vec<LocalBinder>,
                         eq_term: ETerm,
                         eq_ty: &ETerm|
     -> Result<Option<ETerm>, ElabError> {
        let Some((eq_id, _)) = eq_ind_opt else {
            return Ok(None);
        };
        let norm = eterm_whnf(ectx.state, ctx, eq_ty, 0)?;
        let (h, args) = unfold_eterm_apps(&norm);
        if let ETerm::Const(cid, eq_lvls, eq_effs) = h {
            if *cid == eq_id && args.len() == 3 {
                if let Some(refute_fn) = try_refute_ctor_neq(
                    ectx,
                    ctx,
                    eq_id,
                    eq_lvls,
                    eq_effs,
                    args[0],
                    args[1],
                    args[2],
                    false_id,
                )? {
                    return Ok(Some(ETerm::app(refute_fn, eq_term)));
                }
            }
        }
        Ok(None)
    };

    if let Some(expr) = arg_expr {
        let (et, ety, eeff) = ectx.infer(&mut goal.ctx, expr, 0)?;
        if !eeff.le_taint(&goal.eff) {
            return Err(ElabError::TaintDrop(String::from(
                "contradiction term taint exceeds goal effect",
            )));
        }
        let norm = eterm_whnf(ectx.state, &goal.ctx, &ety, 0)?;
        if matches!(norm, ETerm::Const(cid, _, _) if cid == false_id) {
            let elim = build_false_elim(ectx, &mut goal.ctx, &goal.target, &goal.eff, false_id, et)?;
            ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
            return Ok(vec![]);
        }
        if let Some(fp) = try_refute_eq(ectx, &mut goal.ctx, et.clone(), &norm)? {
            let elim = build_false_elim(ectx, &mut goal.ctx, &goal.target, &goal.eff, false_id, fp)?;
            ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
            return Ok(vec![]);
        }
        if let ETerm::Pi { dom, cod, dom_eff, .. } = &norm {
            if let Ok(ETerm::Const(cid, _, _)) = eterm_whnf(ectx.state, &goal.ctx, cod, 0) {
                if cid == false_id {
                    if !dom_eff.le_taint(&goal.eff) {
                        return Err(ElabError::TaintDrop(String::from(
                            "contradiction premise taint exceeds goal effect",
                        )));
                    }
                    // Look for a matching `hp : dom` in context
                    for pos in 0..goal.ctx.len() {
                        if !goal.ctx[pos].eff.le_taint(&goal.eff) {
                            continue;
                        }
                        let idx = (goal.ctx.len() - 1 - pos) as u32;
                        let bty = eterm_shift(&goal.ctx[pos].ty, idx + 1, 0);
                        let snap = ectx.state.snapshot();
                        if ectx.unify_with_levels(&mut goal.ctx, &bty, dom, 0).is_ok() {
                            let fp = ETerm::app(et, ETerm::Var(idx));
                            let elim = build_false_elim(
                                ectx,
                                &mut goal.ctx,
                                &goal.target,
                                &goal.eff,
                                false_id,
                                fp,
                            )?;
                            ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
                            return Ok(vec![]);
                        }
                        ectx.state.restore(snap);
                    }
                    // Otherwise emit 1 subgoal for `dom` (exfalso-like negation elimination)
                    let sub_m = ectx.state.fresh_meta(&goal.ctx, (**dom).clone(), goal.eff.clone());
                    let ETerm::Meta(sub_id, _) = sub_m else {
                        unreachable!();
                    };
                    let fp = ETerm::app(et, sub_m);
                    let elim =
                        build_false_elim(ectx, &mut goal.ctx, &goal.target, &goal.eff, false_id, fp)?;
                    ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
                    return Ok(vec![Goal {
                        meta_id: sub_id,
                        ctx: goal.ctx,
                        target: (**dom).clone(),
                        eff: goal.eff,
                    }]);
                }
            }
        }
        // Check if context has `hn : ety -> DFalse`
        for pos in 0..goal.ctx.len() {
            if !goal.ctx[pos].eff.le_taint(&goal.eff) {
                continue;
            }
            let idx = (goal.ctx.len() - 1 - pos) as u32;
            let bty = eterm_shift(&goal.ctx[pos].ty, idx + 1, 0);
            if let Ok(ETerm::Pi { dom, cod, .. }) = eterm_whnf(ectx.state, &goal.ctx, &bty, 0) {
                if let Ok(ETerm::Const(cid, _, _)) = eterm_whnf(ectx.state, &goal.ctx, &cod, 0) {
                    if cid == false_id {
                        let snap = ectx.state.snapshot();
                        if ectx.unify_with_levels(&mut goal.ctx, &ety, &dom, 0).is_ok() {
                            let fp = ETerm::app(ETerm::Var(idx), et);
                            let elim = build_false_elim(
                                ectx,
                                &mut goal.ctx,
                                &goal.target,
                                &goal.eff,
                                false_id,
                                fp,
                            )?;
                            ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
                            return Ok(vec![]);
                        }
                        ectx.state.restore(snap);
                    }
                }
            }
        }
        return Err(ElabError::TacticFailed(String::from(
            "反 / contradiction: argument is neither False nor ¬P nor conflicting equality",
        )));
    }

    // No explicit argument: search context for `h : False`, `(hp : P, hn : ¬P)`, or `h : ctor1 = ctor2`
    for pos in 0..goal.ctx.len() {
        if !goal.ctx[pos].eff.le_taint(&goal.eff) {
            continue;
        }
        let idx = (goal.ctx.len() - 1 - pos) as u32;
        let bty = eterm_shift(&goal.ctx[pos].ty, idx + 1, 0);
        if let Ok(ETerm::Const(cid, _, _)) = eterm_whnf(ectx.state, &goal.ctx, &bty, 0) {
            if cid == false_id {
                let elim = build_false_elim(
                    ectx,
                    &mut goal.ctx,
                    &goal.target,
                    &goal.eff,
                    false_id,
                    ETerm::Var(idx),
                )?;
                ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
                return Ok(vec![]);
            }
        }
    }

    for pos_n in 0..goal.ctx.len() {
        if !goal.ctx[pos_n].eff.le_taint(&goal.eff) {
            continue;
        }
        let idx_n = (goal.ctx.len() - 1 - pos_n) as u32;
        let nty = eterm_shift(&goal.ctx[pos_n].ty, idx_n + 1, 0);
        if let Ok(ETerm::Pi { dom, cod, .. }) = eterm_whnf(ectx.state, &goal.ctx, &nty, 0) {
            if let Ok(ETerm::Const(cid, _, _)) = eterm_whnf(ectx.state, &goal.ctx, &cod, 0) {
                if cid == false_id {
                    for pos_p in 0..goal.ctx.len() {
                        if !goal.ctx[pos_p].eff.le_taint(&goal.eff) {
                            continue;
                        }
                        let idx_p = (goal.ctx.len() - 1 - pos_p) as u32;
                        let pty = eterm_shift(&goal.ctx[pos_p].ty, idx_p + 1, 0);
                        let snap = ectx.state.snapshot();
                        if ectx.unify_with_levels(&mut goal.ctx, &pty, &dom, 0).is_ok() {
                            let fp = ETerm::app(ETerm::Var(idx_n), ETerm::Var(idx_p));
                            let elim = build_false_elim(
                                ectx,
                                &mut goal.ctx,
                                &goal.target,
                                &goal.eff,
                                false_id,
                                fp,
                            )?;
                            ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
                            return Ok(vec![]);
                        }
                        ectx.state.restore(snap);
                    }
                }
            }
        }
    }

    for pos in 0..goal.ctx.len() {
        if !goal.ctx[pos].eff.le_taint(&goal.eff) {
            continue;
        }
        let idx = (goal.ctx.len() - 1 - pos) as u32;
        let bty = eterm_shift(&goal.ctx[pos].ty, idx + 1, 0);
        if let Some(fp) = try_refute_eq(ectx, &mut goal.ctx, ETerm::Var(idx), &bty)? {
            let elim = build_false_elim(ectx, &mut goal.ctx, &goal.target, &goal.eff, false_id, fp)?;
            ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
            return Ok(vec![]);
        }
    }

    // Exfalso fallback: replace goal with `DFalse`
    let false_ty = ETerm::Const(false_id, Box::new([]), Box::new([]));
    let sub_m = ectx.state.fresh_meta(&goal.ctx, false_ty.clone(), goal.eff.clone());
    let ETerm::Meta(sub_id, _) = sub_m else {
        unreachable!();
    };
    let elim = build_false_elim(ectx, &mut goal.ctx, &goal.target, &goal.eff, false_id, sub_m)?;
    ectx.state.metas[goal.meta_id as usize].solution = Some(elim);
    Ok(vec![Goal {
        meta_id: sub_id,
        ctx: goal.ctx,
        target: false_ty,
        eff: goal.eff,
    }])
}

fn goal_as_deq(
    ectx: &mut ElabContext<'_>,
    goal: &Goal,
    tactic_name: &str,
) -> Result<(ConstId, ConstId, ConstId, Box<[Level]>, Box<[TaintEffect]>, ETerm, ETerm, ETerm), ElabError> {
    let Some((eq_id, refl_id)) = ectx.find_eq_inductive() else {
        return Err(ElabError::TacticFailed(format!(
            "{} failed: no equality inductive in scope",
            tactic_name
        )));
    };
    let DeclKind::Inductive(eq_info) = &ectx.state.env.get(eq_id).unwrap().kind else {
        unreachable!();
    };
    let eq_rec_id = eq_info.rec_id;
    let norm = eterm_whnf(ectx.state, &goal.ctx, &goal.target, 0)?;
    let (head, args) = unfold_eterm_apps(&norm);
    let ETerm::Const(cid, eq_lvls, eq_effs) = head else {
        return Err(ElabError::TacticFailed(format!(
            "{} failed: goal {:?} is not an equality",
            tactic_name, norm
        )));
    };
    if *cid != eq_id || args.len() != 3 {
        return Err(ElabError::TacticFailed(format!(
            "{} failed: goal {:?} is not an equality",
            tactic_name, norm
        )));
    }
    Ok((
        eq_id,
        refl_id,
        eq_rec_id,
        eq_lvls.clone(),
        eq_effs.clone(),
        args[0].clone(),
        args[1].clone(),
        args[2].clone(),
    ))
}

/// `对称` / `对称 h`: `DEq A a b` -> `DEq A b a` via `build_sym_eq_term`.
fn symm_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    arg: Option<&crate::ast::SExpr>,
) -> Result<Vec<Goal>, ElabError> {
    let (eq_id, refl_id, eq_rec_id, eq_lvls, eq_effs, carrier_ty, goal_lhs, goal_rhs) =
        goal_as_deq(ectx, &goal, "对称 / symm")?;
    let swapped_ty = mk_eterm_apps(
        ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
        vec![carrier_ty.clone(), goal_rhs.clone(), goal_lhs.clone()],
    );
    if let Some(pf_expr) = arg {
        let (pf_t, pf_eff) = ectx.check(&mut goal.ctx, pf_expr, &swapped_ty, &goal.eff, 0)?;
        if !pf_eff.le_taint(&goal.eff) {
            return Err(ElabError::TaintDrop(String::from(
                "对称 witness taint exceeds goal effect",
            )));
        }
        let sol = build_sym_eq_term(
            eq_id,
            refl_id,
            eq_rec_id,
            &eq_lvls,
            &eq_effs,
            &carrier_ty,
            &goal_rhs,
            &goal_lhs,
            &pf_eff,
            pf_t,
        );
        ectx.state.metas[goal.meta_id as usize].solution = Some(sol);
        return Ok(vec![]);
    }
    let sub_m = ectx
        .state
        .fresh_meta(&goal.ctx, swapped_ty.clone(), goal.eff.clone());
    let ETerm::Meta(sub_id, _) = sub_m else {
        unreachable!();
    };
    let sol = build_sym_eq_term(
        eq_id,
        refl_id,
        eq_rec_id,
        &eq_lvls,
        &eq_effs,
        &carrier_ty,
        &goal_rhs,
        &goal_lhs,
        &goal.eff,
        sub_m,
    );
    ectx.state.metas[goal.meta_id as usize].solution = Some(sol);
    Ok(vec![Goal {
        meta_id: sub_id,
        ctx: goal.ctx,
        target: swapped_ty,
        eff: goal.eff,
    }])
}

/// `传递 mid`: splits `DEq A a c` into `DEq A a mid` and `DEq A mid c` via `build_eq_trans_term`.
fn trans_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    mid_expr: &crate::ast::SExpr,
) -> Result<Vec<Goal>, ElabError> {
    let (eq_id, _refl_id, eq_rec_id, eq_lvls, eq_effs, carrier_ty, goal_lhs, goal_rhs) =
        goal_as_deq(ectx, &goal, "传递 / trans")?;
    let (mid_t, mid_eff) = ectx.check(&mut goal.ctx, mid_expr, &carrier_ty, &goal.eff, 0)?;
    if !mid_eff.le_taint(&goal.eff) {
        return Err(ElabError::TaintDrop(String::from(
            "传递 midpoint taint exceeds goal effect",
        )));
    }
    let left_ty = mk_eterm_apps(
        ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
        vec![carrier_ty.clone(), goal_lhs.clone(), mid_t.clone()],
    );
    let right_ty = mk_eterm_apps(
        ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
        vec![carrier_ty.clone(), mid_t.clone(), goal_rhs.clone()],
    );
    let m1 = ectx
        .state
        .fresh_meta(&goal.ctx, left_ty.clone(), goal.eff.clone());
    let ETerm::Meta(m1_id, _) = m1 else {
        unreachable!();
    };
    let m2 = ectx
        .state
        .fresh_meta(&goal.ctx, right_ty.clone(), goal.eff.clone());
    let ETerm::Meta(m2_id, _) = m2 else {
        unreachable!();
    };
    let sol = build_eq_trans_term(
        eq_id,
        eq_rec_id,
        &eq_lvls,
        &eq_effs,
        &carrier_ty,
        &goal_lhs,
        &mid_t,
        &goal_rhs,
        &goal.eff,
        m1,
        m2,
    );
    ectx.state.metas[goal.meta_id as usize].solution = Some(sol);
    Ok(vec![
        Goal {
            meta_id: m1_id,
            ctx: goal.ctx.clone(),
            target: left_ty,
            eff: goal.eff.clone(),
        },
        Goal {
            meta_id: m2_id,
            ctx: goal.ctx,
            target: right_ty,
            eff: goal.eff,
        },
    ])
}
