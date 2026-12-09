use alloc::{boxed::Box, format, string::String, vec};
use daoli_kernel::{infer_type_with_ctx, whnf_with_ctx, ConstId, Level, RoleSlot, TaintEffect, Term};

use crate::types::{Ctx, Dec, GoalError};

impl Dec {
    fn macro_arrow(&mut self, dom: Term, cod: Term) -> Result<Term, GoalError> {
        Ok(Term::pi_clean(
            RoleSlot::Value,
            dom,
            cod.shift(1, 0, &mut self.budget)?,
        ))
    }

    fn macro_not(false_id: ConstId, pred: Term) -> Term {
        Term::pi_clean(RoleSlot::Premise, pred, Term::const_simple(false_id))
    }

    fn macro_and(and_id: ConstId, lhs: Term, rhs: Term) -> Term {
        Term::app(Term::app(Term::const_simple(and_id), lhs), rhs)
    }

    fn classify_rel_or_proj(
        &mut self,
        ctx: &mut Ctx,
        rq_ty: &Term,
    ) -> Result<(Term, Option<Term>), GoalError> {
        let mut kc = Self::kctx(ctx);
        let Term::Pi { dom, cod, .. } = whnf_with_ctx(&self.env, &mut kc, rq_ty, &mut self.budget)?
        else {
            return Err(GoalError::new(
                "E-ELAB-TYPE-MISMATCH",
                "macro expects relation or projection",
            ));
        };
        let alpha = *dom;
        ctx.push((
            String::from("_m_x"),
            TaintEffect::clean_s1(),
            alpha.clone(),
            None,
        ));
        let mut kc1 = Self::kctx(ctx);
        let is_rel = match whnf_with_ctx(&self.env, &mut kc1, &cod, &mut self.budget) {
            Ok(Term::Pi {
                dom: dom2,
                cod: cod2,
                ..
            }) => {
                ctx.push((String::from("_m_y"), TaintEffect::clean_s1(), *dom2, None));
                let mut kc2 = Self::kctx(ctx);
                let ok = matches!(
                    whnf_with_ctx(&self.env, &mut kc2, &cod2, &mut self.budget),
                    Ok(Term::Sort(Level::Zero))
                );
                ctx.pop();
                ok
            }
            _ => false,
        };
        ctx.pop();
        Ok((alpha, if is_rel { None } else { Some(*cod) }))
    }

    fn macro_rel_app(
        &mut self,
        ctx: &Ctx,
        rq: &Term,
        proj_cod: Option<&Term>,
        u1: &Term,
        u2: &Term,
    ) -> Result<Term, GoalError> {
        let Some(cod1) = proj_cod else {
            return Ok(Term::app(Term::app(rq.clone(), u1.clone()), u2.clone()));
        };
        let eq_id = *self
            .names
            .get("DEq")
            .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DEq"))?;
        let beta = cod1.subst_top(u1, &mut self.budget)?;
        let mut kc = Self::kctx(ctx);
        let (st, _) = infer_type_with_ctx(&self.env, &mut kc, &beta, &mut self.budget)?;
        let Term::Sort(u) = whnf_with_ctx(&self.env, &mut kc, &st, &mut self.budget)? else {
            return Err(GoalError::new(
                "E-ELAB-TYPE-MISMATCH",
                "projection codomain not sort",
            ));
        };
        Ok(Term::mk_apps(
            Term::const_with(eq_id, vec![u], vec![]),
            vec![
                beta,
                Term::app(rq.clone(), u1.clone()),
                Term::app(rq.clone(), u2.clone()),
            ],
            &mut self.budget,
        )?)
    }

    fn build_macro_box(
        &mut self,
        r: &Term,
        p: &Term,
        alpha: &Term,
        x: &Term,
    ) -> Result<Term, GoalError> {
        let (r1, p1, x1) = (
            r.shift(1, 0, &mut self.budget)?,
            p.shift(1, 0, &mut self.budget)?,
            x.shift(1, 0, &mut self.budget)?,
        );
        let rel = Term::app(Term::app(r1, x1), Term::Var(0));
        let imp = self.macro_arrow(rel, Term::app(p1, Term::Var(0)))?;
        Ok(Term::pi_clean(RoleSlot::Value, alpha.clone(), imp))
    }

    fn build_macro_closed(
        &mut self,
        ctx: &mut Ctx,
        rq: &Term,
        proj_cod: Option<&Term>,
        c: &Term,
        alpha: &Term,
    ) -> Result<Term, GoalError> {
        let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
        ctx.push((
            String::from("_x"),
            TaintEffect::clean_s1(),
            alpha.clone(),
            None,
        ));
        ctx.push((
            String::from("_y"),
            TaintEffect::clean_s1(),
            alpha1.clone(),
            None,
        ));
        let rq2 = rq.shift(2, 0, &mut self.budget)?;
        let proj2 = match proj_cod {
            Some(pc) => Some(pc.shift(2, 1, &mut self.budget)?),
            None => None,
        };
        let rel = self.macro_rel_app(ctx, &rq2, proj2.as_ref(), &Term::Var(1), &Term::Var(0));
        ctx.pop();
        ctx.pop();
        let rel = rel?;
        let c2 = c.shift(2, 0, &mut self.budget)?;
        let (cx, cy) = (Term::app(c2.clone(), Term::Var(1)), Term::app(c2, Term::Var(0)));
        let imp2 = self.macro_arrow(rel, cy)?;
        let imp1 = self.macro_arrow(cx, imp2)?;
        Ok(Term::pi_clean(
            RoleSlot::Value,
            alpha.clone(),
            Term::pi_clean(RoleSlot::Value, alpha1, imp1),
        ))
    }

    fn build_macro_split4(
        &mut self,
        ctx: &Ctx,
        and_id: ConstId,
        false_id: ConstId,
        rq: &Term,
        proj_cod: Option<&Term>,
        p: &Term,
        u1: &Term,
        u2: &Term,
    ) -> Result<Term, GoalError> {
        let rel = self.macro_rel_app(ctx, rq, proj_cod, u1, u2)?;
        let pu1 = Term::app(p.clone(), u1.clone());
        let not_pu2 = Self::macro_not(false_id, Term::app(p.clone(), u2.clone()));
        Ok(Self::macro_and(
            and_id,
            rel,
            Self::macro_and(and_id, pu1, not_pu2),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_macro_obs5(
        &mut self,
        ctx: &mut Ctx,
        and_id: ConstId,
        false_id: ConstId,
        rq: &Term,
        proj_cod: Option<&Term>,
        alpha: &Term,
        p: &Term,
        c: &Term,
        u1: &Term,
        u2: &Term,
    ) -> Result<Term, GoalError> {
        let rel = self.macro_rel_app(ctx, rq, proj_cod, u1, u2)?;
        let pu1 = Term::app(p.clone(), u1.clone());
        let not_pu2 = Self::macro_not(false_id, Term::app(p.clone(), u2.clone()));
        let closed_c = self.build_macro_closed(ctx, rq, proj_cod, c, alpha)?;
        let (p1, c1) = (
            p.shift(1, 0, &mut self.budget)?,
            c.shift(1, 0, &mut self.budget)?,
        );
        let af_body = self.macro_arrow(
            Term::app(p1.clone(), Term::Var(0)),
            Term::app(c1.clone(), Term::Var(0)),
        )?;
        let ab_body = self.macro_arrow(
            Term::app(c1, Term::Var(0)),
            Term::app(p1, Term::Var(0)),
        )?;
        let agree_fwd = Term::pi_clean(RoleSlot::Value, alpha.clone(), af_body);
        let agree_bwd = Term::pi_clean(RoleSlot::Value, alpha.clone(), ab_body);
        let not_agree = Self::macro_not(false_id, Self::macro_and(and_id, agree_fwd, agree_bwd));
        let t = self.macro_arrow(closed_c, not_agree)?;
        let t = self.macro_arrow(not_pu2, t)?;
        let t = self.macro_arrow(pu1, t)?;
        self.macro_arrow(rel, t)
    }

    fn build_macro_gfp2(&mut self, f: &Term, alpha: &Term, x: &Term) -> Result<Term, GoalError> {
        let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
        let pred1 = Term::pi_clean(RoleSlot::Value, alpha1, Term::prop());
        let alpha2 = alpha.shift(2, 0, &mut self.budget)?;
        let f3 = f.shift(3, 0, &mut self.budget)?;
        let pf_imp = self.macro_arrow(
            Term::app(Term::Var(1), Term::Var(0)),
            Term::app(Term::app(f3, Term::Var(1)), Term::Var(0)),
        )?;
        let post_fixed = Term::pi_clean(RoleSlot::Value, alpha2, pf_imp);
        let kx = Term::app(Term::Var(0), x.shift(2, 0, &mut self.budget)?);
        let kx_z = self.macro_arrow(kx, Term::Var(1))?;
        let inner = self.macro_arrow(post_fixed, kx_z)?;
        let branch = Term::pi_clean(RoleSlot::Value, pred1, inner);
        let outer = self.macro_arrow(branch, Term::Var(0))?;
        Ok(Term::pi_clean(RoleSlot::Value, Term::prop(), outer))
    }

    pub(crate) fn try_macro(
        &mut self,
        name: &str,
        args: &[Term],
        ctx: &mut Ctx,
    ) -> Result<Option<Term>, GoalError> {
        let kind = match name {
            "必" | "Box" | "必然" => 0u8,
            "闭证" | "Closed" | "ModalClosed" => 1,
            "商裂" | "FiberSplit" => 2,
            "观盲" | "ObsBlind" => 3,
            "极核" | "Gfp" | "ViabilityKernel" => 4,
            "不蕴" | "NotEntails" => 5,
            _ => return Ok(None),
        };
        if args.is_empty() {
            return Err(GoalError::new(
                "E-ELAB-TYPE-MISMATCH",
                format!("macro '{}' requires args", name),
            ));
        }
        let mut kc = Self::kctx(ctx);
        match kind {
            0 => {
                if args.len() != 2 && args.len() != 3 {
                    return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Box arity"));
                }
                let (r_ty, r_eff) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (p_ty, p_eff) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[1], &mut self.budget)?;
                let _ = p_ty;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &r_ty)?;
                if proj.is_some() {
                    return Err(GoalError::new(
                        "E-ELAB-TYPE-MISMATCH",
                        "Box expects relation",
                    ));
                }
                if args.len() == 3 {
                    return Ok(Some(self.build_macro_box(
                        &args[0],
                        &args[1],
                        &alpha,
                        &args[2],
                    )?));
                }
                let (r1, p1, a1) = (
                    args[0].shift(1, 0, &mut self.budget)?,
                    args[1].shift(1, 0, &mut self.budget)?,
                    alpha.shift(1, 0, &mut self.budget)?,
                );
                let body = self.build_macro_box(&r1, &p1, &a1, &Term::Var(0))?;
                let cap = r_eff.join(&p_eff)?;
                Ok(Some(Term::Lam {
                    role: RoleSlot::Value,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: cap,
                    dom: Box::new(alpha),
                    body: Box::new(body),
                }))
            }
            1 => {
                if args.len() != 2 {
                    return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Closed arity"));
                }
                let (r_ty, _) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &r_ty)?;
                Ok(Some(self.build_macro_closed(
                    ctx,
                    &args[0],
                    proj.as_ref(),
                    &args[1],
                    &alpha,
                )?))
            }
            2 => {
                if args.len() != 2 && args.len() != 4 {
                    return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "FiberSplit arity"));
                }
                let false_id = *self
                    .names
                    .get("DFalse")
                    .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                let (rq_ty, _) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &rq_ty)?;
                if args.len() == 4 {
                    return Ok(Some(self.build_macro_split4(
                        ctx,
                        28,
                        false_id,
                        &args[0],
                        proj.as_ref(),
                        &args[1],
                        &args[2],
                        &args[3],
                    )?));
                }
                ctx.push((String::from("_Z"), TaintEffect::clean_s1(), Term::prop(), None));
                let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
                ctx.push((
                    String::from("_u1"),
                    TaintEffect::clean_s1(),
                    alpha1.clone(),
                    None,
                ));
                let alpha2 = alpha.shift(2, 0, &mut self.budget)?;
                ctx.push((
                    String::from("_u2"),
                    TaintEffect::clean_s1(),
                    alpha2.clone(),
                    None,
                ));
                let rq3 = args[0].shift(3, 0, &mut self.budget)?;
                let proj3 = match &proj {
                    Some(pc) => Some(pc.shift(3, 1, &mut self.budget)?),
                    None => None,
                };
                let p3 = args[1].shift(3, 0, &mut self.budget)?;
                let body4 = self.build_macro_split4(
                    ctx,
                    28,
                    false_id,
                    &rq3,
                    proj3.as_ref(),
                    &p3,
                    &Term::Var(1),
                    &Term::Var(0),
                );
                ctx.pop();
                ctx.pop();
                ctx.pop();
                let inner_imp = self.macro_arrow(body4?, Term::Var(2))?;
                let branch = Term::pi_clean(
                    RoleSlot::Value,
                    alpha1,
                    Term::pi_clean(RoleSlot::Value, alpha2, inner_imp),
                );
                let outer = self.macro_arrow(branch, Term::Var(0))?;
                Ok(Some(Term::pi_clean(RoleSlot::Value, Term::prop(), outer)))
            }
            3 => {
                if args.len() != 3 && args.len() != 5 {
                    return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "ObsBlind arity"));
                }
                let false_id = *self
                    .names
                    .get("DFalse")
                    .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                let (rq_ty, _) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &rq_ty)?;
                if args.len() == 5 {
                    return Ok(Some(self.build_macro_obs5(
                        ctx,
                        28,
                        false_id,
                        &args[0],
                        proj.as_ref(),
                        &alpha,
                        &args[1],
                        &args[2],
                        &args[3],
                        &args[4],
                    )?));
                }
                let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
                ctx.push((
                    String::from("_u1"),
                    TaintEffect::clean_s1(),
                    alpha.clone(),
                    None,
                ));
                ctx.push((
                    String::from("_u2"),
                    TaintEffect::clean_s1(),
                    alpha1.clone(),
                    None,
                ));
                let rq2 = args[0].shift(2, 0, &mut self.budget)?;
                let proj2 = match &proj {
                    Some(pc) => Some(pc.shift(2, 1, &mut self.budget)?),
                    None => None,
                };
                let (a2, p2, c2) = (
                    alpha.shift(2, 0, &mut self.budget)?,
                    args[1].shift(2, 0, &mut self.budget)?,
                    args[2].shift(2, 0, &mut self.budget)?,
                );
                let body5 = self.build_macro_obs5(
                    ctx,
                    28,
                    false_id,
                    &rq2,
                    proj2.as_ref(),
                    &a2,
                    &p2,
                    &c2,
                    &Term::Var(1),
                    &Term::Var(0),
                );
                ctx.pop();
                ctx.pop();
                Ok(Some(Term::pi_clean(
                    RoleSlot::Value,
                    alpha,
                    Term::pi_clean(RoleSlot::Value, alpha1, body5?),
                )))
            }
            4 => {
                if args.len() != 2 && args.len() != 3 {
                    return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Gfp arity"));
                }
                if args.len() == 2 {
                    let (f_ty, _) =
                        infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                    let Term::Pi { dom: pred_ty, .. } =
                        whnf_with_ctx(&self.env, &mut kc, &f_ty, &mut self.budget)?
                    else {
                        return Err(GoalError::new(
                            "E-ELAB-TYPE-MISMATCH",
                            "Gfp expects operator",
                        ));
                    };
                    let Term::Pi { dom: alpha, .. } =
                        whnf_with_ctx(&self.env, &mut kc, &pred_ty, &mut self.budget)?
                    else {
                        return Err(GoalError::new(
                            "E-ELAB-TYPE-MISMATCH",
                            "Gfp expects predicate",
                        ));
                    };
                    return Ok(Some(self.build_macro_gfp2(&args[0], &alpha, &args[1])?));
                }
                let (r_ty, r_eff) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (_, g_eff) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[1], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &r_ty)?;
                if proj.is_some() {
                    return Err(GoalError::new(
                        "E-ELAB-TYPE-MISMATCH",
                        "Gfp expects relation",
                    ));
                }
                let pred_ty = Term::pi_clean(RoleSlot::Value, alpha.clone(), Term::prop());
                let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
                let gu = Term::app(args[1].shift(2, 0, &mut self.budget)?, Term::Var(0));
                let r2 = args[0].shift(2, 0, &mut self.budget)?;
                let a2 = alpha.shift(2, 0, &mut self.budget)?;
                let box_rku = self.build_macro_box(&r2, &Term::Var(1), &a2, &Term::Var(0))?;
                let body = Self::macro_and(28, gu, box_rku);
                let inner_lam = Term::Lam {
                    role: RoleSlot::Value,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: TaintEffect::clean_s1(),
                    dom: Box::new(alpha1),
                    body: Box::new(body),
                };
                let f_guard = Term::Lam {
                    role: RoleSlot::Value,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: r_eff.join(&g_eff)?,
                    dom: Box::new(pred_ty),
                    body: Box::new(inner_lam),
                };
                Ok(Some(self.build_macro_gfp2(&f_guard, &alpha, &args[2])?))
            }
            _ => {
                if args.len() != 2 {
                    return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "NotEntails arity"));
                }
                let false_id = *self
                    .names
                    .get("DFalse")
                    .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                let (p_ty, _) =
                    infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let norm_pty = whnf_with_ctx(&self.env, &mut kc, &p_ty, &mut self.budget)?;
                let entails = match norm_pty {
                    Term::Sort(Level::Zero) => self.macro_arrow(args[0].clone(), args[1].clone())?,
                    Term::Pi {
                        dom: alpha,
                        cod: cod1,
                        ..
                    } => {
                        ctx.push((
                            String::from("_x"),
                            TaintEffect::clean_s1(),
                            (*alpha).clone(),
                            None,
                        ));
                        let mut kc1 = Self::kctx(ctx);
                        let norm1 = whnf_with_ctx(&self.env, &mut kc1, &cod1, &mut self.budget)?;
                        let ent = match norm1 {
                            Term::Sort(Level::Zero) => {
                                let (p1, q1) = (
                                    args[0].shift(1, 0, &mut self.budget)?,
                                    args[1].shift(1, 0, &mut self.budget)?,
                                );
                                let imp = self.macro_arrow(
                                    Term::app(p1, Term::Var(0)),
                                    Term::app(q1, Term::Var(0)),
                                )?;
                                Term::pi_clean(RoleSlot::Value, *alpha, imp)
                            }
                            Term::Pi { dom: beta, .. } => {
                                let pxy = Term::app(
                                    Term::app(
                                        args[0].shift(2, 0, &mut self.budget)?,
                                        Term::Var(1),
                                    ),
                                    Term::Var(0),
                                );
                                let qxy = Term::app(
                                    Term::app(
                                        args[1].shift(2, 0, &mut self.budget)?,
                                        Term::Var(1),
                                    ),
                                    Term::Var(0),
                                );
                                let imp = self.macro_arrow(pxy, qxy)?;
                                Term::pi_clean(
                                    RoleSlot::Value,
                                    *alpha,
                                    Term::pi_clean(RoleSlot::Value, *beta, imp),
                                )
                            }
                            _ => {
                                ctx.pop();
                                return Err(GoalError::new(
                                    "E-ELAB-TYPE-MISMATCH",
                                    "NotEntails cod",
                                ));
                            }
                        };
                        ctx.pop();
                        ent
                    }
                    _ => return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "NotEntails type")),
                };
                Ok(Some(Self::macro_not(false_id, entails)))
            }
        }
    }
}
