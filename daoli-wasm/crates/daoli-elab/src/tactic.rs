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

use crate::ast::{BinderKind, ETerm, STactic};
use crate::elab::ElabContext;
use crate::error::ElabError;
use crate::unify::{
    eterm_shift, eterm_subst_top, eterm_whnf, eterm_zonk, mk_eterm_apps, term_to_eterm,
    unfold_eterm_apps, LocalBinder,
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

    if !goals.is_empty() {
        return Err(ElabError::UnsolvedGoals(goals.len()));
    }
    ectx.resolve_pending_instances()?;

    let z = eterm_zonk(&ectx.state.metas, &root_meta_term);
    if crate::unify::has_unsolved_meta(&ectx.state.metas, &z) {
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
    let target_z = eterm_zonk(&ectx.state.metas, &cur.target);
    let mut nctx = cur.ctx.clone();
    let nf = eterm_nf(ectx, &mut nctx, &target_z, SIMP_NF_FUEL)?;
    if let Some(proof) = try_close_trivial(ectx, &mut cur.ctx, &nf)? {
        ectx.state.metas[cur.meta_id as usize].solution = Some(proof);
        return Ok(vec![]);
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
    mut goal: Goal,
    scrut_expr: &crate::ast::SExpr,
    keep_ih: bool,
) -> Result<Vec<Goal>, ElabError> {
    let (scrut_t, scrut_ty, scrut_eff) = ectx.infer(&mut goal.ctx, scrut_expr, 0)?;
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
    let scrut_name = match scrut_expr {
        crate::ast::SExpr::Ident { name, .. } => name.clone(),
        _ => String::from("x"),
    };

    for &cid in &ind_info.ctor_ids {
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
                if b_idx == 0 && total_binders > 1 && cinfo.rec_fields.len() == 1 {
                    scrut_name.clone()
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
    Ok(subgoals)
}

fn rewrite_tactic(
    ectx: &mut ElabContext<'_>,
    mut goal: Goal,
    rev: bool,
    eq_expr: &crate::ast::SExpr,
) -> Result<Vec<Goal>, ElabError> {
    let (eq_t, eq_ty, eq_eff) = ectx.infer(&mut goal.ctx, eq_expr, 0)?;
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
                    ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
                    vec![
                        eterm_shift(&carrier_ty, 1, 0),
                        eterm_shift(&lhs, 1, 0),
                        ETerm::Var(0),
                    ],
                )),
                body: Box::new(mk_eterm_apps(
                    ETerm::Const(eq_id, eq_lvls.clone(), eq_effs.clone()),
                    vec![
                        eterm_shift(&carrier_ty, 2, 0),
                        ETerm::Var(1),
                        eterm_shift(&lhs, 2, 0),
                    ],
                )),
            }),
        };
        let mut rec_lvls_prop = eq_lvls.to_vec();
        rec_lvls_prop.push(Level::Zero);
        let refl_lhs = mk_eterm_apps(
            ETerm::Const(refl_id, eq_lvls.clone(), eq_effs.clone()),
            vec![carrier_ty.clone(), lhs.clone()],
        );
        let sym_eq = mk_eterm_apps(
            ETerm::Const(eq_rec_id, rec_lvls_prop.into_boxed_slice(), eq_effs.clone()),
            vec![
                carrier_ty.clone(),
                lhs.clone(),
                sym_motive,
                refl_lhs,
                rhs.clone(),
                eq_t,
            ],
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
    let DeclKind::Inductive(ind_info) = &ectx.state.env.get(ind_id).unwrap().kind else {
        return Ok(None);
    };
    if ind_info.num_params != 0 || ind_info.num_indices != 0 {
        return Ok(None);
    }
    let _ = (al, ar);

    // Build discriminator `disc : I -> Prop` returning `DTrue` for `cil.ctor_idx` and `DFalse` otherwise.
    let ind_ty = ETerm::Const(ind_id, Box::new([]), Box::new([]));
    let disc_motive = ETerm::lam_clean(RoleSlot::Value, ind_ty.clone(), ETerm::prop());
    let mut disc_minors = Vec::with_capacity(ind_info.ctor_ids.len());
    for (idx, &cid) in ind_info.ctor_ids.iter().enumerate() {
        let DeclKind::Ctor(ci) = &ectx.state.env.get(cid).unwrap().kind else {
            unreachable!();
        };
        let mut branch = if idx as u32 == cil.ctor_idx {
            ETerm::Const(true_id, Box::new([]), Box::new([]))
        } else {
            ETerm::Const(false_id, Box::new([]), Box::new([]))
        };
        let total = (ci.num_fields as usize) + ci.rec_fields.len();
        for _ in 0..total {
            branch = ETerm::lam_clean(RoleSlot::Value, ind_ty.clone(), branch);
        }
        disc_minors.push(branch);
    }
    // `I.rec.{1}` (since motive returns Prop : Sort 1 = Type 0!)
    let mut ind_rec_lvls = Vec::new();
    if ind_info.allows_large_elim {
        ind_rec_lvls.push(Level::one());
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
