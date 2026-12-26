//! Bidirectional elaboration sugar on [`Lowerer`]: equality sugar,
//! anonymous constructor synthesis, pattern-match lowering, dependent-pair
//! unpacking, and equational proof chains.

use super::*;

impl<'v> Lowerer<'v> {
    pub(super) fn extract_eq_args_utm(
        &mut self,
        mctx: &mut MetaCtx,
        sc: &mut LowerScope,
        h_u: &UTm,
        combinator: &str,
        pos: usize,
    ) -> R<(ULevel, UTm, UTm, UTm)> {
        let eq_g = self.eq_combinators(pos)?.eq;
        let h_ty = self.infer_utm(mctx, sc, h_u, pos)?;
        let w = self.whnf_utm(mctx, sc, &h_ty, pos)?;
        let (h, sp) = w.spine();
        match (h, sp.as_slice()) {
            (UTm::Const(g, ls), [a_ty, lhs, rhs]) if g == eq_g && ls.len() == 1 => {
                Ok((ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone()))
            }
            _ => Err(GeneralError::new(
                "E-GEN-EQSUGAR",
                pos,
                format!("「{combinator}」期望等式证明项 `(@ 同 u) A a b`"),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_lower_eq_sugar_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        args: &[GenTerm],
        pos: usize,
    ) -> R<Option<UTm>> {
        match (name, args) {
            ("同反", [e]) => {
                let Some(tg) = self.eq_sugar_target("同反", 1) else {
                    return Ok(None);
                };
                let e_u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                let ty_u = self.infer_utm(mctx, sc, &e_u, pos)?;
                let u_lv = self.sort_of_utm(mctx, sc, &ty_u, pos)?;
                Ok(Some(UTm::apps(Self::build_head_utm(tg, vec![u_lv]), &[ty_u, e_u])))
            }
            ("同对", [h]) => {
                let Some(tg) = self.eq_sugar_target("同对", 1) else {
                    return Ok(None);
                };
                let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                let (u_lv, a_u, lhs_u, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h_u, "同对", pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u_lv]),
                    &[a_u, lhs_u, rhs_u, h_u],
                )))
            }
            ("同传", hs) if hs.len() >= 2 => {
                let Some(tg) = self.eq_sugar_target("同传", 1) else {
                    return Ok(None);
                };
                // 6-argument disambiguation: if the first argument is a Type/Sort, fall
                // through to explicit `同传 A a b c h1 h2`.
                if hs.len() == 6 {
                    let mut probe = mctx.clone();
                    if let Ok(a0) = self.lower_term_bidir(&mut probe, univs, self_ind, sc, &hs[0], None, pos) {
                        if let Ok(t0) = self.infer_utm(&mut probe, sc, &a0, pos) {
                            if matches!(self.whnf_utm(&probe, sc, &t0, pos), Ok(UTm::Sort(_))) {
                                return Ok(None);
                            }
                        }
                    }
                }
                let h0_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &hs[0], None, pos)?;
                let (u0, a0, start_lhs, mut cur_rhs) =
                    self.extract_eq_args_utm(mctx, sc, &h0_u, "同传", pos)?;
                let mut acc = h0_u;
                for (idx, h_ast) in hs[1..].iter().enumerate() {
                    let hi_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h_ast, None, pos)?;
                    let (ui, ai, lhs_i, rhs_i) =
                        self.extract_eq_args_utm(mctx, sc, &hi_u, "同传", pos)?;
                    mctx.unify_level(&u0, &ui).map_err(|e| {
                        GeneralError::new(
                            "E-GEN-EQSUGAR",
                            pos,
                            format!("「同传」第 {} 步等式宇宙阶不匹配: {}", idx + 2, e.msg),
                        )
                    })?;
                    mctx.unify_tm(&mut self.sem, &sc.ctx, &a0, &ai).map_err(|e| {
                        GeneralError::new(
                            "E-GEN-EQSUGAR",
                            pos,
                            format!("「同传」第 {} 步等式载体类型不匹配: {}", idx + 2, e.msg),
                        )
                    })?;
                    mctx.unify_tm(&mut self.sem, &sc.ctx, &cur_rhs, &lhs_i).map_err(|e| {
                        GeneralError::new(
                            "E-GEN-EQSUGAR",
                            pos,
                            format!("「同传」第 {} 步等式首尾未衔接: {}", idx + 2, e.msg),
                        )
                    })?;
                    acc = UTm::apps(
                        Self::build_head_utm(tg, vec![u0.clone()]),
                        &[a0.clone(), start_lhs.clone(), cur_rhs.clone(), rhs_i.clone(), acc, hi_u],
                    );
                    cur_rhs = rhs_i;
                }
                Ok(Some(acc))
            }
            ("同映", [f, h]) => {
                let Some(tg) = self.eq_sugar_target("同映", 2) else {
                    return Ok(None);
                };
                let f_u = self.lower_term_bidir(mctx, univs, self_ind, sc, f, None, pos)?;
                let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                let (u_lv, a_u, lhs_u, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h_u, "同映", pos)?;
                let f_ty = self.infer_utm(mctx, sc, &f_u, pos)?;
                let f_w = self.whnf_utm(mctx, sc, &f_ty, pos)?;
                let UTm::Pi(dom, cod) = f_w else {
                    return Err(GeneralError::new("E-GEN-EQSUGAR", pos, "「同映」首参须为函数 `A → B`"));
                };
                mctx.unify_tm(&mut self.sem, &sc.ctx, &dom, &a_u).map_err(|e| {
                    GeneralError::new("E-GEN-EQSUGAR", pos, format!("「同映」函数参数类型与等式载体不匹配: {}", e.msg))
                })?;
                let cod_tm = mctx
                    .zonk_tm_at(&cod, sc.ctx.len() + 1)
                    .map_err(|e| GeneralError::new("E-GEN-EQSUGAR", pos, e.msg))?;
                if has_var(&cod_tm, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?
                {
                    return Err(GeneralError::new(
                        "E-GEN-EQSUGAR",
                        pos,
                        "「同映」仅适用于非依赖函数 `A → B`；依赖映射请改用显式 `(@ 同延 ...)`",
                    ));
                }
                let b_tm = unshift(&cod_tm, 1, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?;
                let b_u = UTm::from_tm(&b_tm);
                let v_lv = self.sort_of_utm(mctx, sc, &b_u, pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u_lv, v_lv]),
                    &[a_u, b_u, f_u, lhs_u, rhs_u, h_u],
                )))
            }
            ("同映", all_args) if all_args.len() >= 3 => {
                let Some(tg) = self.eq_sugar_target("同映", 2) else {
                    return Ok(None);
                };
                // 6-argument disambiguation: if the first argument is a Type/Sort, fall
                // through to explicit `同映 A B f a b h`.
                if all_args.len() == 6 {
                    let mut probe = mctx.clone();
                    if let Ok(a0) = self.lower_term_bidir(&mut probe, univs, self_ind, sc, &all_args[0], None, pos) {
                        if let Ok(t0) = self.infer_utm(&mut probe, sc, &a0, pos) {
                            if matches!(self.whnf_utm(&probe, sc, &t0, pos), Ok(UTm::Sort(_))) {
                                return Ok(None);
                            }
                        }
                    }
                }
                let Some(trans_tg) = self.eq_sugar_target("同传", 1) else {
                    return Err(GeneralError::new(
                        "E-GEN-EQSUGAR",
                        pos,
                        "多元「同映(f, h1, h2, ...)」需要「同传」(eq_trans) 在作用域内",
                    ));
                };
                let f_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &all_args[0], None, pos)?;
                let k = all_args.len() - 1;
                let mut eqs = Vec::with_capacity(k);
                for h_ast in &all_args[1..] {
                    let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h_ast, None, pos)?;
                    let (u_j, dom_j, a_j, b_j) =
                        self.extract_eq_args_utm(mctx, sc, &h_u, "同映", pos)?;
                    eqs.push((u_j, dom_j, a_j, b_j, h_u));
                }
                let mut cur_ty = self.infer_utm(mctx, sc, &f_u, pos)?;
                for (j, (_, dom_j, _, _, _)) in eqs.iter().enumerate() {
                    let w = self.whnf_utm(mctx, sc, &cur_ty, pos)?;
                    let UTm::Pi(dom, cod) = w else {
                        return Err(GeneralError::new(
                            "E-GEN-EQSUGAR",
                            pos,
                            format!("「同映」首参函数参数不足：需要至少 {k} 个非依赖参数"),
                        ));
                    };
                    mctx.unify_tm(&mut self.sem, &sc.ctx, &dom, dom_j).map_err(|e| {
                        GeneralError::new(
                            "E-GEN-EQSUGAR",
                            pos,
                            format!("「同映」第 {} 个等式载体与函数参数类型不匹配: {}", j + 1, e.msg),
                        )
                    })?;
                    let cod_tm = mctx
                        .zonk_tm_at(&cod, sc.ctx.len() + 1)
                        .map_err(|e| GeneralError::new("E-GEN-EQSUGAR", pos, e.msg))?;
                    if has_var(&cod_tm, 0, 0, self.sem.steps())
                        .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?
                    {
                        return Err(GeneralError::new(
                            "E-GEN-EQSUGAR",
                            pos,
                            format!(
                                "「同映」第 {} 个参数位置为依赖函数类型；仅适用于非依赖函数 `A₁ → … → Aₖ → R`，依赖映射请改用显式 `(@ 同延 ...)`",
                                j + 1
                            ),
                        ));
                    }
                    let next_tm = unshift(&cod_tm, 1, 0, 0, self.sem.steps())
                        .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?;
                    cur_ty = UTm::from_tm(&next_tm);
                }
                let r_u = cur_ty;
                let v_lv = self.sort_of_utm(mctx, sc, &r_u, pos)?;
                let f_sh = f_u
                    .shift(1, 0, 0)
                    .map_err(|e| GeneralError::new("E-GEN-EQSUGAR", pos, e.msg))?;
                let mut a_sh = Vec::with_capacity(k);
                let mut b_sh = Vec::with_capacity(k);
                for (_, _, a_j, b_j, _) in &eqs {
                    a_sh.push(
                        a_j.shift(1, 0, 0)
                            .map_err(|e| GeneralError::new("E-GEN-EQSUGAR", pos, e.msg))?,
                    );
                    b_sh.push(
                        b_j.shift(1, 0, 0)
                            .map_err(|e| GeneralError::new("E-GEN-EQSUGAR", pos, e.msg))?,
                    );
                }
                let mut start_lhs = f_u.clone();
                for (_, _, a_j, _, _) in &eqs {
                    start_lhs = UTm::app(start_lhs, a_j.clone());
                }
                let mut acc: Option<UTm> = None;
                let mut prev_rhs = start_lhs.clone();
                for j in 0..k {
                    let (ref u_j, ref dom_j, ref a_j, ref b_j, ref h_j) = eqs[j];
                    let mut body = f_sh.clone();
                    for item_b in b_sh.iter().take(j) {
                        body = UTm::app(body, item_b.clone());
                    }
                    body = UTm::app(body, UTm::Var(0));
                    for item_a in a_sh.iter().skip(j + 1) {
                        body = UTm::app(body, item_a.clone());
                    }
                    let ctx_lam = UTm::Lam(Box::new(dom_j.clone()), Box::new(body));
                    let step_pf = UTm::apps(
                        Self::build_head_utm(tg, vec![u_j.clone(), v_lv.clone()]),
                        &[dom_j.clone(), r_u.clone(), ctx_lam, a_j.clone(), b_j.clone(), h_j.clone()],
                    );
                    let mut step_rhs = f_u.clone();
                    for (_, _, _, bm, _) in eqs.iter().take(j + 1) {
                        step_rhs = UTm::app(step_rhs, bm.clone());
                    }
                    for (_, _, am, _, _) in eqs.iter().skip(j + 1) {
                        step_rhs = UTm::app(step_rhs, am.clone());
                    }
                    acc = Some(match acc {
                        None => step_pf,
                        Some(prev_acc) => UTm::apps(
                            Self::build_head_utm(trans_tg, vec![v_lv.clone()]),
                            &[
                                r_u.clone(),
                                start_lhs.clone(),
                                prev_rhs.clone(),
                                step_rhs.clone(),
                                prev_acc,
                                step_pf,
                            ],
                        ),
                    });
                    prev_rhs = step_rhs;
                }
                Ok(acc)
            }
            ("同延", [pred, h, pa]) => {
                let Some(tg) = self.eq_sugar_target("同延", 1) else {
                    return Ok(None);
                };
                let pred_u = self.lower_term_bidir(mctx, univs, self_ind, sc, pred, None, pos)?;
                let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                let (u_lv, a_u, lhs_u, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h_u, "同延", pos)?;
                let pa_exp = UTm::app(pred_u.clone(), lhs_u.clone());
                let pa_u = self.lower_term_bidir(mctx, univs, self_ind, sc, pa, Some(&pa_exp), pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u_lv]),
                    &[a_u, pred_u, lhs_u, rhs_u, h_u, pa_u],
                )))
            }
            _ => Ok(None),
        }
    }


    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_construct_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        elems: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let exp_u = expected.ok_or_else(|| {
            GeneralError::new(
                "E-GEN-CONSTRUCT",
                pos,
                "「成(...)」/「⟨...⟩」需要期望的单构造子归纳类型",
            )
        })?;
        let exp_tm = mctx
            .zonk_tm_at(exp_u, sc.ctx.len())
            .map_err(|e| GeneralError::new("E-GEN-CONSTRUCT", pos, format!("构造目标类型未决: {}", e.msg)))?;
        let zctx = zonked_ctx(mctx, sc);
        let info = inspect_single_ctor(&mut self.sem, &zctx, &exp_tm)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let plan = plan_construct_arity(&info, elems.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;

        let ctor_head = UTm::Ctor(
            info.gref,
            info.ctor_idx,
            info.levels.iter().map(ULevel::from_level).collect(),
        );
        let mut out = ctor_head;
        for p in &info.params {
            out = UTm::app(out, UTm::from_tm(p));
        }

        match plan {
            ConstructPlan::Flat => {
                // Instantiate field types sequentially with previously lowered field values.
                let mut cur_field_tys: Vec<UTm> = info.field_tys.iter().map(UTm::from_tm).collect();
                for (k, el) in elems.iter().enumerate() {
                    let fty = cur_field_tys[k].clone();
                    let eu = self.lower_term_bidir(mctx, univs, self_ind, sc, el, Some(&fty), pos)?;
                    // Substitute `eu` into remaining field types (dependent records like `有`/`依积`).
                    for later in cur_field_tys.iter_mut().skip(k + 1) {
                        *later = later.inst(&eu).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    }
                    out = UTm::app(out, eu);
                }
                Ok(out)
            }
            ConstructPlan::RightNested => {
                let f0_ty = UTm::from_tm(&info.field_tys[0]);
                let e0 = self.lower_term_bidir(mctx, univs, self_ind, sc, &elems[0], Some(&f0_ty), pos)?;
                let f1_ty = UTm::from_tm(&info.field_tys[1])
                    .inst(&e0)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let rest = self.lower_construct_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    &elems[1..],
                    Some(&f1_ty),
                    pos,
                )?;
                Ok(UTm::apps(out, &[e0, rest]))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        scrutinee: &GenTerm,
        motive: &GenTerm,
        arms: &[super::notation::GenArm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let s_u = self.lower_term_bidir(mctx, univs, self_ind, sc, scrutinee, None, pos)?;
        let s_tm = mctx
            .zonk_tm_at(&s_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;

        let m_tm = if motive.is_omitted() {
            let mut zctx = zonked_ctx(mctx, sc);
            let sty = self
                .sem
                .infer(&mut zctx, &s_tm, 0)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let sw = self
                .sem
                .whnf(&zctx, &sty)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let (sh, sargs) = spine(&sw);
            let Tm::Const(sg, _) = &*sh else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
            };
            let sinfo = self
                .sem
                .ind(*sg)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            if expected.is_none() {
                if sinfo.indices > 0 || arms.is_empty() {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "省略「归 motive」时需要期望目标类型"));
                }
                // Synthesize a common non-dependent motive by inferring the first arm's type.
                let first_arm = &arms[0];
                let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&first_arm.ctor) else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是构造子", first_arm.ctor)));
                };
                if cg != *sg {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是被析归纳类型的构造子", first_arm.ctor)));
                }
                let ls: Vec<Level> = match &*sh {
                    Tm::Const(_, lv) => lv.iter().cloned().collect(),
                    _ => Vec::new(),
                };
                let params_tm = sargs[..sinfo.params].to_vec();
                let cs = &sinfo.ctors[ci as usize];
                let vars = sc.vars(&first_arm.binders);
                let dummy_m = mk(Tm::Lam(sty.clone(), mk(Tm::Sort(Level::Zero))));
                let doms = self.push_match_arm_binders(
                    sc, *sg, ci, &ls, &params_tm, &dummy_m, cs, sinfo.params, &vars, pos,
                )?;
                let mut inner_zctx = zonked_ctx(mctx, sc);
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, &first_arm.body, None, pos);
                let arm_ty_res = res.and_then(|u| {
                    let btm = mctx.zonk_tm_at(&u, sc.ctx.len()).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    inner_zctx = zonked_ctx(mctx, sc);
                    let inf = self.sem.infer(&mut inner_zctx, &btm, 0).map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    for vi in 0..doms.len() {
                        if has_var(&inf, vi as u32, 0, self.sem.steps()).unwrap_or(true) {
                            return Err(GeneralError::new("E-GEN-MATCH", pos, "省略「归 motive」时分支类型依赖内部绑定变量"));
                        }
                    }
                    unshift(&inf, doms.len() as u32, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))
                });
                sc.pop(doms.len());
                let res_ty = arm_ty_res?;
                let mbody = shift(&res_ty, 1, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                mk(Tm::Lam(sty, mbody))
            } else {
                let exp_u = expected.unwrap();
                let exp_tm = mctx
                    .zonk_tm_at(exp_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                if sinfo.indices == 0 {
                    // Abstract scrutinee out of `exp_tm` if it occurs; otherwise constant motive.
                    let (mbody, _) = abstract_all_tm(&exp_tm, &s_tm, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    mk(Tm::Lam(sty, mbody))
                } else {
                    // Indexed inductive: build non-dependent motive over indices + scrutinee.
                    let mut mbody = shift(&exp_tm, (sinfo.indices + 1) as u32, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    mbody = mk(Tm::Lam(sty, mbody));
                    for idx_tm in sargs[sinfo.params..].iter().rev() {
                        let ity = self
                            .sem
                            .infer(&mut zctx, idx_tm, 0)
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        mbody = mk(Tm::Lam(ity, mbody));
                    }
                    mbody
                }
            }
        } else {
            let mu = self.lower_term_bidir(mctx, univs, self_ind, sc, motive, None, pos)?;
            mctx.zonk_tm_at(&mu, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?
        };

        // The variables whose types were left out have them by now.
        let zctx = zonked_ctx(mctx, sc);
        let saved_ctx = core::mem::replace(&mut sc.ctx, zctx);
        let prepared = self.prepare_match(sc, &s_tm, &m_tm, pos);
        sc.ctx = saved_ctx;
        let (g, ls, info, params_tm, idx_tm, rec_ls) = prepared?;
        let (p, nc) = (info.params, info.ctors.len());
        let mut by_ctor: Vec<Option<usize>> = vec![None; nc];
        for (idx, arm) in arms.iter().enumerate() {
            let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是构造子", arm.ctor)));
            };
            if cg != g {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是被析归纳类型的构造子", arm.ctor)));
            }
            if by_ctor[ci as usize].replace(idx).is_some() {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「析」中构造子「{}」重复分支", arm.ctor)));
            }
        }
        let mut minors: Vec<Option<T>> = vec![None; nc];
        for (ci, maybe_idx) in by_ctor.iter().enumerate() {
            let Some(orig_idx) = maybe_idx else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「析」缺少第 {ci} 个构造子分支")));
            };
            let arm = &arms[*orig_idx];
            let cs = &info.ctors[ci];
            let vars = sc.vars(&arm.binders);
            let doms = self.push_match_arm_binders(
                sc, g, ci as u16, &ls, &params_tm, &m_tm, cs, p, &vars, pos,
            )?;
            let arm_exp = self.compute_arm_expected(&m_tm, g, ci as u16, &ls, &params_tm, cs, doms.len(), sc, pos);
            let res = self.lower_term_bidir(mctx, univs, self_ind, sc, &arm.body, arm_exp.as_ref(), pos);
            let arm_bt = res.and_then(|u| {
                mctx.zonk_tm_at(&u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            });
            sc.pop(doms.len());
            minors[ci] = Some(wrap_lam(&doms, arm_bt?));
        }
        let mut all = params_tm;
        all.push(m_tm);
        for m in minors {
            all.push(m.unwrap());
        }
        all.extend(idx_tm);
        all.push(s_tm);
        Ok(UTm::from_tm(&apps(mk(Tm::Rec(g, rec_ls)), &all)))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn compute_arm_expected(
        &mut self,
        m_tm: &T,
        g: GRef,
        ci: u16,
        ls: &[Level],
        params_tm: &[T],
        cs: &crate::engine::CtorSem,
        arm_binders: usize,
        sc: &LowerScope,
        _pos: usize,
    ) -> Option<UTm> {
        let shifted_m = shift(m_tm, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
        let mut c_app = mk(Tm::Ctor(g, ci, ls.to_vec().into()));
        for p in params_tm {
            let ps = shift(p, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
            c_app = app(c_app, ps);
        }
        for fi in 0..cs.fields {
            c_app = app(c_app, mk(Tm::Var((arm_binders - 1 - fi) as u32)));
        }
        let mut applied = shifted_m;
        if let Ok(info) = self.sem.ind(g) {
            if info.indices > 0 {
                if let Some(raw_cty) = info.ctor_tys.get(ci as usize) {
                    let instantiated = inst_univ(raw_cty, ls, Some(g), 0, self.sem.steps()).ok()?;
                    let mut cur = shift(&instantiated, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
                    for p in params_tm {
                        let ps = shift(p, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
                        if let Tm::Pi(_, cod) = &*cur {
                            cur = crate::tm::inst(cod, &ps, self.sem.steps()).ok()?;
                        }
                    }
                    for fi in 0..cs.fields {
                        let fv = mk(Tm::Var((arm_binders - 1 - fi) as u32));
                        if let Tm::Pi(_, cod) = &*cur {
                            cur = crate::tm::inst(cod, &fv, self.sem.steps()).ok()?;
                        }
                    }
                    let (_, ret_args) = spine(&cur);
                    for idx_tm in ret_args.iter().skip(info.params) {
                        applied = app(applied, idx_tm.clone());
                    }
                }
            }
        }
        applied = app(applied, c_app);
        let w = self.sem.whnf(&sc.ctx, &applied).ok()?;
        Some(UTm::from_tm(&w))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_unpack_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        scrutinee: &GenTerm,
        binders: &[String],
        body: &GenTerm,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let s_u = self.lower_term_bidir(mctx, univs, self_ind, sc, scrutinee, None, pos)?;
        let s_tm = mctx
            .zonk_tm_at(&s_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let mut zctx = zonked_ctx(mctx, sc);
        let sty = self
            .sem
            .infer(&mut zctx, &s_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解对象推断类型失败: {e}")))?;
        let info = inspect_single_ctor(&mut self.sem, &zctx, &sty).map_err(|e| {
            GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                format!("「拆 … 得 (…)」仅适用于单构造子归纳类型（多构造子或非归纳类型请改用显式「析 … 归」）：{}", e.msg),
            )
        })?;
        if info.is_recursive || !info.indices.is_empty() {
            let reason = if info.is_recursive { "递归" } else { "带索引" };
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                format!("「拆 … 得 (…)」不支持{reason}归纳类型，请改用显式「析 … 归」"),
            ));
        }
        let plan = plan_construct_arity(&info, binders.len()).map_err(|e| {
            GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                format!(
                    "「拆 … 得 (…)」字段数不匹配：该构造子有 {} 个字段，实际给出了 {} 个绑定名（{}）",
                    info.fields,
                    binders.len(),
                    e.msg
                ),
            )
        })?;

        // Check whether a concrete expected type depends on the scrutinee (needs dependent motive).
        let concrete_exp = expected.and_then(|eu| {
            let z = mctx.zonk_utm_at(eu, sc.ctx.len()).ok()?;
            if z.has_any_meta() { None } else { z.to_tm().ok() }
        });
        let exp_depends_on_scrut = concrete_exp.as_ref().is_some_and(|etm| {
            abstract_all_tm(etm, &s_tm, 0, 0, self.sem.steps())
                .map(|(_, cnt)| cnt > 0)
                .unwrap_or(false)
        });

        match plan {
            ConstructPlan::Flat => {
                let k = info.fields;
                let doms = info.field_tys.clone();
                let mut pushed_names = Vec::with_capacity(k);
                for (bname, d) in binders.iter().zip(&doms) {
                    pushed_names.push(sc.push(bname, d.clone()));
                }
                let inner_exp = expected.and_then(|e| e.shift(k as u32, 0, 0).ok());
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, inner_exp.as_ref(), pos);
                let bt_and_ty = res
                    .and_then(|bu| {
                        let btm = mctx
                            .zonk_tm_at(&bu, sc.ctx.len())
                            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                        let bty = match &concrete_exp {
                            Some(etm) => {
                                if exp_depends_on_scrut {
                                    let mut inner_zctx = zonked_ctx(mctx, sc);
                                    if let Ok(inf) = self.sem.infer(&mut inner_zctx, &btm, 0) {
                                        if let Ok(shifted_exp) = shift(etm, k as u32, 0, 0, self.sem.steps()) {
                                            if def_eq_ground(&mut self.sem, &inner_zctx, &inf, &shifted_exp) == Ok(false) {
                                                return Err(GeneralError::new(
                                                    "E-GEN-UNPACK",
                                                    pos,
                                                    "拆解目标类型依赖于被拆解项（需依赖动机），请改用显式「析 … 归」",
                                                ));
                                            }
                                        }
                                    }
                                }
                                etm.clone()
                            }
                            None => {
                                let mut inner_zctx = zonked_ctx(mctx, sc);
                                let inferred = self
                                    .sem
                                    .infer(&mut inner_zctx, &btm, 0)
                                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                                let iw = self.sem.whnf(&inner_zctx, &inferred).unwrap_or(inferred);
                                for vi in 0..k {
                                    if has_var(&iw, vi as u32, 0, self.sem.steps()).unwrap_or(true) {
                                        let dep_var = said(&pushed_names[k - 1 - vi]);
                                        return Err(GeneralError::new(
                                            "E-GEN-UNPACK",
                                            pos,
                                            format!("拆解结果的结论类型依赖于被拆出的内部变量「{dep_var}」，请改用显式「析 … 归」给出依赖动机"),
                                        ));
                                    }
                                }
                                unshift(&iw, k as u32, 0, 0, self.sem.steps())
                                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?
                            }
                        };
                        Ok((btm, bty))
                    })
                    .map_err(|e| {
                        if exp_depends_on_scrut && e.code != "E-GEN-UNPACK" {
                            GeneralError::new(
                                "E-GEN-UNPACK",
                                pos,
                                format!("拆解目标类型依赖于被拆解项（需依赖动机），请改用显式「析 … 归」（{}）", e.msg),
                            )
                        } else {
                            e
                        }
                    });
                sc.pop(k);
                let (body_tm, outer_ty) = bt_and_ty?;
                if concrete_exp.is_none() {
                    if let Some(eu) = expected {
                        let outer_u = UTm::from_tm(&outer_ty);
                        let zctx_now = zonked_ctx(mctx, sc);
                        let _ = mctx.unify_tm(&mut self.sem, &zctx_now, &outer_u, eu);
                    }
                }
                let m_tm = mk(Tm::Lam(
                    sty.clone(),
                    shift(&outer_ty, 1, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?,
                ));
                let zctx = zonked_ctx(mctx, sc);
                let saved_ctx = core::mem::replace(&mut sc.ctx, zctx);
                let pm = self.prepare_match(sc, &s_tm, &m_tm, pos);
                sc.ctx = saved_ctx;
                let (_, _, _, _, _, rec_ls) = pm?;
                let minor = wrap_lam(&doms, body_tm);
                let mut all = info.params;
                all.push(m_tm);
                all.push(minor);
                all.push(s_tm);
                Ok(UTm::from_tm(&apps(mk(Tm::Rec(info.gref, rec_ls)), &all)))
            }
            ConstructPlan::RightNested => {
                let dom0 = info.field_tys[0].clone();
                let dom1 = info.field_tys[1].clone();
                let b0_name = sc.push(&binders[0], dom0.clone());
                let tmp_name = own_var(&sc.names);
                sc.enter(&tmp_name, dom1.clone(), None);
                let next_scrut = GenTerm::Ident(tmp_name.clone());
                let inner_exp = expected.and_then(|e| e.shift(2, 0, 0).ok());
                let res = self.lower_unpack_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    &next_scrut,
                    &binders[1..],
                    body,
                    inner_exp.as_ref(),
                    pos,
                );
                let bt_and_ty = res
                    .and_then(|bu| {
                        let btm = mctx
                            .zonk_tm_at(&bu, sc.ctx.len())
                            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                        let bty = match &concrete_exp {
                            Some(etm) => {
                                if exp_depends_on_scrut {
                                    let mut inner_zctx = zonked_ctx(mctx, sc);
                                    if let Ok(inf) = self.sem.infer(&mut inner_zctx, &btm, 0) {
                                        if let Ok(shifted_exp) = shift(etm, 2, 0, 0, self.sem.steps()) {
                                            if def_eq_ground(&mut self.sem, &inner_zctx, &inf, &shifted_exp) == Ok(false) {
                                                return Err(GeneralError::new(
                                                    "E-GEN-UNPACK",
                                                    pos,
                                                    "拆解目标类型依赖于被拆解项（需依赖动机），请改用显式「析 … 归」",
                                                ));
                                            }
                                        }
                                    }
                                }
                                etm.clone()
                            }
                            None => {
                                let mut inner_zctx = zonked_ctx(mctx, sc);
                                let inferred = self
                                    .sem
                                    .infer(&mut inner_zctx, &btm, 0)
                                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                                let iw = self.sem.whnf(&inner_zctx, &inferred).unwrap_or(inferred);
                                if has_var(&iw, 0, 0, self.sem.steps()).unwrap_or(true)
                                    || has_var(&iw, 1, 0, self.sem.steps()).unwrap_or(true)
                                {
                                    return Err(GeneralError::new(
                                        "E-GEN-UNPACK",
                                        pos,
                                        format!("拆解结果的结论类型依赖于被拆出的内部变量（{}），请改用显式「析 … 归」给出依赖动机", said(&b0_name)),
                                    ));
                                }
                                unshift(&iw, 2, 0, 0, self.sem.steps())
                                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?
                            }
                        };
                        Ok((btm, bty))
                    })
                    .map_err(|e| {
                        if exp_depends_on_scrut && e.code != "E-GEN-UNPACK" {
                            GeneralError::new(
                                "E-GEN-UNPACK",
                                pos,
                                format!("拆解目标类型依赖于被拆解项（需依赖动机），请改用显式「析 … 归」（{}）", e.msg),
                            )
                        } else {
                            e
                        }
                    });
                sc.pop(2);
                let (body_tm, outer_ty) = bt_and_ty?;
                if concrete_exp.is_none() {
                    if let Some(eu) = expected {
                        let outer_u = UTm::from_tm(&outer_ty);
                        let zctx_now = zonked_ctx(mctx, sc);
                        let _ = mctx.unify_tm(&mut self.sem, &zctx_now, &outer_u, eu);
                    }
                }
                let m_tm = mk(Tm::Lam(
                    sty.clone(),
                    shift(&outer_ty, 1, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?,
                ));
                let zctx = zonked_ctx(mctx, sc);
                let saved_ctx = core::mem::replace(&mut sc.ctx, zctx);
                let pm = self.prepare_match(sc, &s_tm, &m_tm, pos);
                sc.ctx = saved_ctx;
                let (_, _, _, _, _, rec_ls) = pm?;
                let minor = wrap_lam(&[dom0, dom1], body_tm);
                let mut all = info.params;
                all.push(m_tm);
                all.push(minor);
                all.push(s_tm);
                Ok(UTm::from_tm(&apps(mk(Tm::Rec(info.gref, rec_ls)), &all)))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_eq_chain_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        start: &GenTerm,
        steps: &[super::notation::EqStep],
        pos: usize,
    ) -> R<UTm> {
        let comb = self.eq_combinators(pos)?;
        let e0_u = self.lower_term_bidir(mctx, univs, self_ind, sc, start, None, pos)?;
        let ty_u = self.infer_utm(mctx, sc, &e0_u, pos)?;
        let sort_ul = self.sort_of_utm(mctx, sc, &ty_u, pos)?;
        let sort_lvl = mctx
            .zonk_level(&sort_ul)
            .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;
        let e0_tm = mctx
            .zonk_tm_at(&e0_u, sc.ctx.len())
            .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;
        let ty_tm = mctx
            .zonk_tm_at(&ty_u, sc.ctx.len())
            .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;

        let mut prev_u = e0_u.clone();
        let mut prev_tm = e0_tm.clone();
        let mut acc_tm: Option<T> = None;

        for st in steps {
            let rhs_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &st.rhs, Some(&ty_u), pos)?;
            let rhs_tm = mctx
                .zonk_tm_at(&rhs_u, sc.ctx.len())
                .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;

            let step_pf_tm = match &st.justification {
                EqJustification::DefEq => {
                    mctx.unify_tm(&mut self.sem, &sc.ctx, &prev_u, &rhs_u).map_err(|e| {
                        GeneralError::new(
                            "E-GEN-EQCHAIN",
                            pos,
                            format!("步证定义相等/`由 展` 失败: {}", e.msg),
                        )
                    })?;
                    apps(
                        mk(Tm::Ctor(comb.eq, 0, vec![sort_lvl.clone()].into())),
                        &[ty_tm.clone(), prev_tm.clone()],
                    )
                }
                EqJustification::Proof(pf) => {
                    let step_eq_u = UTm::apps(
                        UTm::Const(comb.eq, vec![ULevel::from_level(&sort_lvl)]),
                        &[ty_u.clone(), prev_u.clone(), rhs_u.clone()],
                    );
                    let pf_u =
                        self.lower_term_bidir(mctx, univs, self_ind, sc, pf, Some(&step_eq_u), pos)?;
                    mctx.zonk_tm_at(&pf_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?
                }
                EqJustification::SymProof(pf) => {
                    let rev_eq_u = UTm::apps(
                        UTm::Const(comb.eq, vec![ULevel::from_level(&sort_lvl)]),
                        &[ty_u.clone(), rhs_u.clone(), prev_u.clone()],
                    );
                    let pf_u =
                        self.lower_term_bidir(mctx, univs, self_ind, sc, pf, Some(&rev_eq_u), pos)?;
                    let pf_tm = mctx
                        .zonk_tm_at(&pf_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;
                    apps(
                        mk(Tm::Const(comb.eq_symm, vec![sort_lvl.clone()].into())),
                        &[ty_tm.clone(), rhs_tm.clone(), prev_tm.clone(), pf_tm],
                    )
                }
                EqJustification::Rewrite { eq, reverse, ctx } => {
                    let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, eq, None, pos)?;
                    let eq_tm = mctx
                        .zonk_tm_at(&eq_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-REWRITE", pos, e.msg))?;
                    let ctx_tm = match ctx {
                        Some(c) => {
                            let zctx_hint = zonked_ctx(mctx, sc);
                            let ctx_exp = eq_carrier_hint(&mut self.sem, &zctx_hint, comb.eq, &eq_tm)
                                .and_then(|car| {
                                    let ty_sh = ty_u.shift(1, 0, 0).ok()?;
                                    Some(UTm::Pi(Box::new(UTm::from_tm(&car)), Box::new(ty_sh)))
                                });
                            let c_u = self.lower_term_bidir(
                                mctx,
                                univs,
                                self_ind,
                                sc,
                                c,
                                ctx_exp.as_ref(),
                                pos,
                            )?;
                            Some(
                                mctx.zonk_tm_at(&c_u, sc.ctx.len())
                                    .map_err(|e| GeneralError::new("E-GEN-REWRITE", pos, e.msg))?,
                            )
                        }
                        None => None,
                    };
                    let zctx = zonked_ctx(mctx, sc);
                    let sol = match ctx_tm {
                        Some(ref cf) => plan_contextual_rewrite(
                            &mut self.sem,
                            &zctx,
                            comb.eq,
                            &prev_tm,
                            &rhs_tm,
                            &eq_tm,
                            cf,
                            *reverse,
                            comb,
                        ),
                        None => plan_rewrite(
                            &mut self.sem,
                            &zctx,
                            comb.eq,
                            &prev_tm,
                            &rhs_tm,
                            &eq_tm,
                            *reverse,
                            comb,
                        ),
                    }
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    sol.proof_tm
                }
                EqJustification::RewriteChain(items) => {
                    let mut lowered_items = Vec::with_capacity(items.len());
                    for item in items {
                        let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &item.eq, None, pos)?;
                        let eq_tm = mctx
                            .zonk_tm_at(&eq_u, sc.ctx.len())
                            .map_err(|e| GeneralError::new("E-GEN-REWRITE", pos, e.msg))?;
                        let ctx_tm = match &item.ctx {
                            Some(c) => {
                                let zctx_hint = zonked_ctx(mctx, sc);
                                let ctx_exp = eq_carrier_hint(&mut self.sem, &zctx_hint, comb.eq, &eq_tm)
                                    .and_then(|car| {
                                        let ty_sh = ty_u.shift(1, 0, 0).ok()?;
                                        Some(UTm::Pi(Box::new(UTm::from_tm(&car)), Box::new(ty_sh)))
                                    });
                                let c_u = self.lower_term_bidir(
                                    mctx,
                                    univs,
                                    self_ind,
                                    sc,
                                    c,
                                    ctx_exp.as_ref(),
                                    pos,
                                )?;
                                Some(
                                    mctx.zonk_tm_at(&c_u, sc.ctx.len())
                                        .map_err(|e| GeneralError::new("E-GEN-REWRITE", pos, e.msg))?,
                                )
                            }
                            None => None,
                        };
                        lowered_items.push((eq_tm, item.reverse, ctx_tm));
                    }
                    let zctx = zonked_ctx(mctx, sc);
                    let sol = plan_rewrite_chain(
                        &mut self.sem,
                        &zctx,
                        comb.eq,
                        &prev_tm,
                        &rhs_tm,
                        &lowered_items,
                        comb,
                    )
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    sol.proof_tm
                }
            };

            match acc_tm {
                None => {
                    let eq_ty_tm = apps(
                        mk(Tm::Const(comb.eq, vec![sort_lvl.clone()].into())),
                        &[ty_tm.clone(), e0_tm.clone(), rhs_tm.clone()],
                    );
                    acc_tm = Some(mk(Tm::Let(eq_ty_tm, step_pf_tm, mk(Tm::Var(0)))));
                }
                Some(prev_acc) => {
                    let trans_head = self.resolve("同传").ok_or_else(|| {
                        GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同传」(eq_trans) 在作用域内")
                    })?;
                    let trans_tm = self.build_target(
                        "同传",
                        trans_head,
                        Some(vec![sort_lvl.clone()]),
                        pos,
                    )?;
                    acc_tm = Some(apps(
                        trans_tm,
                        &[
                            ty_tm.clone(),
                            e0_tm.clone(),
                            prev_tm.clone(),
                            rhs_tm.clone(),
                            prev_acc,
                            step_pf_tm,
                        ],
                    ));
                }
            }
            prev_u = rhs_u;
            prev_tm = rhs_tm;
        }
        Ok(UTm::from_tm(&acc_tm.unwrap()))
    }

}
