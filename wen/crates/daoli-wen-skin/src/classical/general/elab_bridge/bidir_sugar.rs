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
            ("同传", [h1, h2]) => {
                let Some(tg) = self.eq_sugar_target("同传", 1) else {
                    return Ok(None);
                };
                let h1_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h1, None, pos)?;
                let h2_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h2, None, pos)?;
                let (u1, a_u, lhs_u, mid_u) = self.extract_eq_args_utm(mctx, sc, &h1_u, "同传", pos)?;
                let (_u2, _a2, _mid2, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h2_u, "同传", pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u1]),
                    &[a_u, lhs_u, mid_u, rhs_u, h1_u, h2_u],
                )))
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
                let UTm::Pi(_, cod) = f_w else {
                    return Err(GeneralError::new("E-GEN-EQSUGAR", pos, "「同映」首参须为函数 `A → B`"));
                };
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
            let exp_u = expected.ok_or_else(|| {
                GeneralError::new("E-GEN-MATCH", pos, "省略「归 motive」时需要期望目标类型")
            })?;
            let exp_tm = mctx
                .zonk_tm_at(exp_u, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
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
        let applied = app(shifted_m, c_app);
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
                EqJustification::Rewrite { eq, reverse } => {
                    let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, eq, None, pos)?;
                    let eq_tm = mctx
                        .zonk_tm_at(&eq_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-REWRITE", pos, e.msg))?;
                    let zctx = zonked_ctx(mctx, sc);
                    let sol = plan_rewrite(
                        &mut self.sem,
                        &zctx,
                        comb.eq,
                        &prev_tm,
                        &rhs_tm,
                        &eq_tm,
                        *reverse,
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
