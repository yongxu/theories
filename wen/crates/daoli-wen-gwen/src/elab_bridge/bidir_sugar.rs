//! Bidirectional elaboration sugar on [`Lowerer`]: equality sugar,
//! anonymous constructor synthesis, pattern-match lowering, dependent-pair
//! unpacking, and equational proof chains.

use super::*;

#[derive(Clone, Debug)]
struct PatCol {
    tm: T,
    ty: T,
}

#[derive(Clone, Debug)]
enum RPat {
    Wild,
    Var(String),
    Ctor {
        g: GRef,
        ci: u16,
        args: Vec<RPat>,
        ih_names: Vec<String>,
    },
}

#[derive(Clone, Debug)]
struct PatRow {
    orig_idx: usize,
    pats: Vec<RPat>,
    binds: Vec<(String, T, T)>,
}

type SpecBucket = Vec<(usize, Vec<RPat>, Vec<String>, Option<(String, T, T)>)>;

fn rpat_overlap(a: &RPat, b: &RPat) -> bool {
    match (a, b) {
        (RPat::Wild | RPat::Var(_), _) | (_, RPat::Wild | RPat::Var(_)) => true,
        (
            RPat::Ctor { g: g1, ci: c1, args: a1, .. },
            RPat::Ctor { g: g2, ci: c2, args: a2, .. },
        ) => g1 == g2 && c1 == c2 && rpats_slice_overlap(a1, a2),
    }
}

fn rpats_slice_overlap(a: &[RPat], b: &[RPat]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| rpat_overlap(x, y))
}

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
        convoy: &[String],
        motive: &GenTerm,
        arms: &[super::notation::GenArm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let is_multi = arms.iter().any(|a| a.pats.len() > 1);
        let uses_pat_matrix = is_multi || arms.iter().any(|a| !a.pats.is_empty());
        if uses_pat_matrix {
            let s_tms = if is_multi {
                let GenTerm::Construct(scruts) = scrutinee else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "多对象「析」的被析项列表无效"));
                };
                let mut out = Vec::with_capacity(scruts.len());
                for s in scruts {
                    let su = self.lower_term_bidir(mctx, univs, self_ind, sc, s, None, pos)?;
                    let stm = mctx
                        .zonk_tm_at(&su, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    out.push(stm);
                }
                out
            } else {
                let su = self.lower_term_bidir(mctx, univs, self_ind, sc, scrutinee, None, pos)?;
                let stm = mctx
                    .zonk_tm_at(&su, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                vec![stm]
            };
            let explicit_motive = if motive.is_omitted() {
                None
            } else {
                let mu = self.lower_term_bidir(mctx, univs, self_ind, sc, motive, None, pos)?;
                Some(
                    mctx.zonk_tm_at(&mu, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?,
                )
            };
            let out_tm = self.compile_match_entry(
                mctx,
                univs,
                self_ind,
                sc,
                &s_tms,
                convoy,
                arms,
                explicit_motive,
                expected,
                pos,
            )?;
            return Ok(UTm::from_tm(&out_tm));
        }

        let s_u = self.lower_term_bidir(mctx, univs, self_ind, sc, scrutinee, None, pos)?;
        let s_tm_raw = mctx
            .zonk_tm_at(&s_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let s_tm = {
            let zctx = zonked_ctx(mctx, sc);
            follow_var_alias(&zctx, &s_tm_raw)
        };
        let convoy_pairs = if convoy.is_empty() {
            Vec::new()
        } else {
            let mut zctx = zonked_ctx(mctx, sc);
            let idx_tms = self.collect_scrutinee_indices(&mut zctx, core::slice::from_ref(&s_tm));
            validate_convoy(sc, convoy, core::slice::from_ref(&s_tm), &idx_tms, pos)?
        };

        let concrete_exp = expected.and_then(|eu| {
            let z = mctx.zonk_utm_at(eu, sc.ctx.len()).ok()?;
            if z.has_any_meta() { None } else { z.to_tm().ok() }
        });
        let mut inferred_seeds: Vec<(usize, usize, T)> = Vec::new();

        let m_inner = if motive.is_omitted() {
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
            if let Some(exp_tm) = concrete_exp.as_ref() {
                if sinfo.indices == 0 {
                    // Abstract scrutinee out of `exp_tm` if it occurs; otherwise constant motive.
                    let (mbody, _) = abstract_all_tm(exp_tm, &s_tm, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    mk(Tm::Lam(sty, mbody))
                } else {
                    // Indexed inductive: build non-dependent motive over indices + scrutinee.
                    let mut mbody = shift(exp_tm, (sinfo.indices + 1) as u32, 0, 0, self.sem.steps())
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
                if sinfo.indices > 0 || arms.is_empty() {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "省略「归 motive」时需要期望目标类型"));
                }
                // Synthesize a common non-dependent motive by inferring a seed arm's type
                // (preferring a non-recursive branch when available) and unifying across all arms.
                let ls: Vec<Level> = match &*sh {
                    Tm::Const(_, lv) => lv.iter().cloned().collect(),
                    _ => Vec::new(),
                };
                let params_tm = sargs[..sinfo.params].to_vec();
                let seed_pos = arms
                    .iter()
                    .position(|a| {
                        matches!(self.resolve(&a.ctor), Some(LocalTarget::Ctor(cg, ci))
                            if cg == *sg && sinfo.ctors.get(ci as usize).is_some_and(|c| c.rec.is_empty()))
                    })
                    .unwrap_or(0);
                let seed_arm = &arms[seed_pos];
                let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&seed_arm.ctor) else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是构造子", seed_arm.ctor)));
                };
                if cg != *sg {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是被析归纳类型的构造子", seed_arm.ctor)));
                }
                let cs = &sinfo.ctors[ci as usize];
                let vars = sc.vars(&seed_arm.binders);
                let dummy_m = mk(Tm::Lam(sty.clone(), mk(Tm::Sort(Level::Zero))));
                let dummy_lifted_m = if convoy_pairs.is_empty() {
                    dummy_m
                } else {
                    self.lift_convoy_into_motive(&mut zctx, &dummy_m, &s_tm, &[], &convoy_pairs, pos)?
                };
                let doms = self.push_match_arm_binders(
                    sc, *sg, ci, &ls, &params_tm, &dummy_lifted_m, cs, sinfo.params, &vars, pos,
                )?;
                let outer_ctx_len = sc.ctx.len() - doms.len();
                let convoy_doms = if convoy_pairs.is_empty() {
                    Vec::new()
                } else {
                    let Some(bexp) = self.compute_branch_exp(
                        &dummy_lifted_m, *sg, ci, &ls, &params_tm, cs, doms.len(), sc,
                    ) else {
                        sc.pop(doms.len());
                        return Err(GeneralError::new("E-GEN-MATCH", pos, "「携」动机展开失败"));
                    };
                    match self.peel_convoy_pis(sc, mctx, &bexp, &convoy_pairs, pos) {
                        Ok((cd, _)) => cd,
                        Err(e) => { sc.pop(doms.len()); return Err(e); }
                    }
                };
                let total_len = doms.len() + convoy_doms.len();
                let res_sort = mctx.fresh_level_meta();
                let res_meta = mctx.fresh_term_meta(outer_ctx_len, UTm::Sort(ULevel::Meta(res_sort)));
                let res_u = UTm::Meta(res_meta, Vec::new());
                let res_shifted = res_u
                    .shift(total_len as u32, 0, 0)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e.msg))?;
                let seed_res = self.lower_term_bidir(
                    mctx, univs, self_ind, sc, &seed_arm.body, Some(&res_shifted), pos,
                );
                let seed_u = match seed_res {
                    Ok(u) => {
                        let inf_u = match self.infer_utm(mctx, sc, &u, pos) {
                            Ok(t) => t,
                            Err(e) => { sc.pop(total_len); return Err(e); }
                        };
                        let inner_zctx = zonked_ctx(mctx, sc);
                        if let Err(e) = mctx.unify_tm(&mut self.sem, &inner_zctx, &inf_u, &res_shifted) {
                            sc.pop(total_len);
                            return Err(GeneralError::new("E-GEN-MATCH", pos, format!("省略「归 motive」时分支类型推断失败: {}", e.msg)));
                        }
                        u
                    }
                    Err(e) => {
                        sc.pop(total_len);
                        return Err(e);
                    }
                };
                sc.pop(total_len);
                // If `res_u` still contains unsolved metavariables (e.g. arm 0 is `无箱 _`),
                // check remaining non-recursive arms sharing `res_u` so they can solve them.
                let mut pre_checked: Vec<(usize, usize, Vec<T>, Vec<T>, UTm)> = Vec::new();
                if cs.rec.is_empty() {
                    pre_checked.push((ci as usize, seed_pos, doms, convoy_doms, seed_u));
                }
                if mctx.zonk_tm_at(&res_u, outer_ctx_len).is_err() {
                    for (oidx, arm) in arms.iter().enumerate() {
                        if oidx == seed_pos { continue; }
                        let Some(LocalTarget::Ctor(acg, aci)) = self.resolve(&arm.ctor) else { continue; };
                        if acg != *sg { continue; }
                        let acs = &sinfo.ctors[aci as usize];
                        if !acs.rec.is_empty() { continue; }
                        let avars = sc.vars(&arm.binders);
                        let adoms = self.push_match_arm_binders(
                            sc, *sg, aci, &ls, &params_tm, &dummy_lifted_m, acs, sinfo.params, &avars, pos,
                        )?;
                        let aconvoy_doms = if convoy_pairs.is_empty() {
                            Vec::new()
                        } else {
                            let Some(bexp) = self.compute_branch_exp(
                                &dummy_lifted_m, *sg, aci, &ls, &params_tm, acs, adoms.len(), sc,
                            ) else {
                                sc.pop(adoms.len());
                                return Err(GeneralError::new("E-GEN-MATCH", pos, "「携」动机展开失败"));
                            };
                            match self.peel_convoy_pis(sc, mctx, &bexp, &convoy_pairs, pos) {
                                Ok((cd, _)) => cd,
                                Err(e) => { sc.pop(adoms.len()); return Err(e); }
                            }
                        };
                        let atotal = adoms.len() + aconvoy_doms.len();
                        let a_res_shifted = res_u
                            .shift(atotal as u32, 0, 0)
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e.msg))?;
                        let a_res = self.lower_term_bidir(
                            mctx, univs, self_ind, sc, &arm.body, Some(&a_res_shifted), pos,
                        );
                        let au = match a_res {
                            Ok(u) => {
                                let inf_u = match self.infer_utm(mctx, sc, &u, pos) {
                                    Ok(t) => t,
                                    Err(e) => { sc.pop(atotal); return Err(e); }
                                };
                                let inner_zctx = zonked_ctx(mctx, sc);
                                if let Err(e) = mctx.unify_tm(&mut self.sem, &inner_zctx, &inf_u, &a_res_shifted) {
                                    sc.pop(atotal);
                                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("省略「归 motive」时分支类型不一致: {}", e.msg)));
                                }
                                u
                            }
                            Err(e) => {
                                sc.pop(atotal);
                                return Err(e);
                            }
                        };
                        sc.pop(atotal);
                        pre_checked.push((aci as usize, oidx, adoms, aconvoy_doms, au));
                    }
                }
                let res_ty = mctx
                    .zonk_tm_at(&res_u, outer_ctx_len)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                for (pci, poidx, pdoms, pcdoms, pu) in pre_checked {
                    if let Ok(bt) = mctx.zonk_tm_at(&pu, outer_ctx_len + pdoms.len() + pcdoms.len()) {
                        inferred_seeds.push((pci, poidx, wrap_lam(&pdoms, wrap_lam(&pcdoms, bt))));
                    }
                }
                if let Some(eu) = expected {
                    let outer_u = UTm::from_tm(&res_ty);
                    let zctx_now = zonked_ctx(mctx, sc);
                    mctx.unify_tm(&mut self.sem, &zctx_now, &outer_u, eu)
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, format!("「析」推断结果类型与期望不符: {}", e.msg)))?;
                }
                let mbody = shift(&res_ty, 1, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                mk(Tm::Lam(sty, mbody))
            }
        } else {
            let mu = self.lower_term_bidir(mctx, univs, self_ind, sc, motive, None, pos)?;
            mctx.zonk_tm_at(&mu, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?
        };

        // Lift convoy variables into the motive before preparing the recursor.
        let m_tm = if convoy_pairs.is_empty() {
            m_inner
        } else {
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
            if sargs.len() != sinfo.params + sinfo.indices {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象类型未完全应用"));
            }
            self.lift_convoy_into_motive(
                &mut zctx,
                &m_inner,
                &s_tm,
                &sargs[sinfo.params..],
                &convoy_pairs,
                pos,
            )?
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
                let cname = self
                    .resolve_gref_name(g, Some(ci as u16), false, pos)
                    .unwrap_or_else(|_| format!("第 {ci} 个构造子"));
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「析」缺少构造子「{cname}」分支")));
            };
            if let Some((_, _, seed_minor)) = inferred_seeds.iter().find(|(sci, sorig, _)| *sci == ci && *sorig == *orig_idx) {
                minors[ci] = Some(seed_minor.clone());
                continue;
            }
            let arm = &arms[*orig_idx];
            let cs = &info.ctors[ci];
            let vars = sc.vars(&arm.binders);
            let doms = self.push_match_arm_binders(
                sc, g, ci as u16, &ls, &params_tm, &m_tm, cs, p, &vars, pos,
            )?;
            let (convoy_doms, arm_exp) = if convoy_pairs.is_empty() {
                (
                    Vec::new(),
                    self.compute_arm_expected(&m_tm, g, ci as u16, &ls, &params_tm, cs, doms.len(), sc, pos),
                )
            } else {
                let Some(bexp) = self.compute_branch_exp(
                    &m_tm, g, ci as u16, &ls, &params_tm, cs, doms.len(), sc,
                ) else {
                    sc.pop(doms.len());
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "「携」动机展开失败"));
                };
                match self.peel_convoy_pis(sc, mctx, &bexp, &convoy_pairs, pos) {
                    Ok((cd, inner)) => (cd, Some(UTm::from_tm(&inner))),
                    Err(e) => { sc.pop(doms.len()); return Err(e); }
                }
            };
            let total_len = doms.len() + convoy_doms.len();
            let res = self.lower_term_bidir(mctx, univs, self_ind, sc, &arm.body, arm_exp.as_ref(), pos);
            let arm_bt = res.and_then(|u| {
                if motive.is_omitted() {
                    if let Some(exp_u) = arm_exp.as_ref() {
                        let inf_u = self.infer_utm(mctx, sc, &u, pos)?;
                        let inner_zctx = zonked_ctx(mctx, sc);
                        mctx.unify_tm(&mut self.sem, &inner_zctx, &inf_u, exp_u).map_err(|e| {
                            GeneralError::new(
                                "E-GEN-MATCH",
                                pos,
                                format!("「析」分支「{}」类型与动机不一致: {}", arm.ctor, e.msg),
                            )
                        })?;
                    }
                }
                mctx.zonk_tm_at(&u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            });
            sc.pop(total_len);
            minors[ci] = Some(wrap_lam(&doms, wrap_lam(&convoy_doms, arm_bt?)));
        }
        let mut all = params_tm;
        all.push(m_tm);
        for (ci, m) in minors.into_iter().enumerate() {
            all.push(m.ok_or_else(|| {
                GeneralError::new("E-GEN-MATCH", pos, format!("「析」缺少第 {ci} 个分支项"))
            })?);
        }
        all.extend(idx_tm);
        all.push(s_tm);
        let mut out_tm = apps(mk(Tm::Rec(g, rec_ls)), &all);
        if !convoy_pairs.is_empty() {
            let convoy_args: Vec<T> = convoy_pairs.iter().map(|(_, idx)| mk(Tm::Var(*idx))).collect();
            out_tm = apps(out_tm, &convoy_args);
        }
        Ok(UTm::from_tm(&out_tm))
    }

    // ------------------------------------------------------------ Pattern-matrix compiler (`析` Tier 1)

    #[allow(clippy::too_many_arguments)]
    pub(super) fn compile_match_entry(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        s_tms: &[T],
        convoy: &[String],
        arms: &[super::notation::GenArm],
        explicit_motive: Option<T>,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<T> {
        let s_tms: Vec<T> = {
            let zctx = zonked_ctx(mctx, sc);
            s_tms.iter().map(|s| follow_var_alias(&zctx, s)).collect()
        };
        let s_tms = s_tms.as_slice();
        let convoy_pairs = if convoy.is_empty() {
            Vec::new()
        } else {
            let mut zctx = zonked_ctx(mctx, sc);
            let idx_tms = self.collect_scrutinee_indices(&mut zctx, s_tms);
            validate_convoy(sc, convoy, s_tms, &idx_tms, pos)?
        };
        if arms.is_empty() {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "「析」至少需要一个分支"));
        }
        let is_multi = s_tms.len() > 1;
        if is_multi && explicit_motive.is_some() {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                "多对象「析」暂不支持显式「归 motive」，请省略「归」以自动推断或依赖抽象",
            ));
        }

        // Validate single trailing wildcard rule (Rule A1).
        let is_all_wild_arm = |a: &super::notation::GenArm| {
            !a.pats.is_empty() && a.pats.iter().all(|p| matches!(p, super::notation::GenPat::Wild))
        };
        let mut trailing_wild_idx: Option<usize> = None;
        for (idx, arm) in arms.iter().enumerate() {
            if is_all_wild_arm(arm) {
                if idx + 1 != arms.len() {
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        "通配分支「_」只能作为「析」的最后一个分支",
                    ));
                }
                trailing_wild_idx = Some(idx);
            }
        }

        // Build initial pattern columns.
        let mut zctx = zonked_ctx(mctx, sc);
        let mut cols = Vec::with_capacity(s_tms.len());
        for s_tm in s_tms {
            let sty = self
                .sem
                .infer(&mut zctx, s_tm, 0)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let sw = self
                .sem
                .whnf(&zctx, &sty)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            cols.push(PatCol { tm: s_tm.clone(), ty: sw });
        }

        // Resolve all arms into `RPat` rows and validate arities + linear bindings.
        let mut rows = Vec::with_capacity(arms.len());
        for (orig_idx, arm) in arms.iter().enumerate() {
            let mut seen_vars = alloc::collections::BTreeSet::new();
            let raw_pats: Vec<super::notation::GenPat> = if !arm.pats.is_empty() {
                arm.pats.clone()
            } else {
                vec![super::notation::GenPat::Ctor {
                    ctor: arm.ctor.clone(),
                    args: arm
                        .binders
                        .iter()
                        .map(|b| super::notation::GenPat::Var(b.clone()))
                        .collect(),
                }]
            };
            if raw_pats.len() != cols.len() {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!(
                        "「析」第 {} 个分支模式数 ({}) 与被析对象数 ({}) 不匹配",
                        orig_idx + 1,
                        raw_pats.len(),
                        cols.len()
                    ),
                ));
            }
            let mut rpats = Vec::with_capacity(cols.len());
            for (ci, gp) in raw_pats.iter().enumerate() {
                let rp = self.resolve_gen_pat(
                    &mut zctx,
                    &cols[ci].ty,
                    gp,
                    !is_multi,
                    &mut seen_vars,
                    pos,
                )?;
                rpats.push(rp);
            }
            rows.push(PatRow {
                orig_idx,
                pats: rpats,
                binds: Vec::new(),
            });
        }

        // Rule A1: Reject duplicate / overlapping pairs among non-trailing-wildcard rows.
        let non_wild_len = trailing_wild_idx.unwrap_or(rows.len());
        for i in 0..non_wild_len {
            for j in (i + 1)..non_wild_len {
                if rpats_slice_overlap(&rows[i].pats, &rows[j].pats) {
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        format!(
                            "「析」第 {} 个分支与第 {} 个分支模式重叠或重复（Rule A1）",
                            rows[i].orig_idx + 1,
                            rows[j].orig_idx + 1
                        ),
                    ));
                }
            }
        }

        // Resolve expected type / shared result metavariable.
        let concrete_exp = if let Some(ref em) = explicit_motive {
            // Single-scrutinee explicit motive: compute expected for top level only via `explicit_motive`.
            let _ = em;
            None
        } else {
            expected.and_then(|eu| {
                let z = mctx.zonk_utm_at(eu, sc.ctx.len()).ok()?;
                if z.has_any_meta() { None } else { z.to_tm().ok() }
            })
        };

        let mut inferred_res_meta: Option<UTm> = None;
        let cur_exp = if let Some(etm) = concrete_exp {
            Some(etm)
        } else if explicit_motive.is_none() {
            let sort_l = mctx.fresh_level_meta();
            let res_m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(sort_l)));
            inferred_res_meta = Some(UTm::Meta(res_m, Vec::new()));
            None
        } else {
            None
        };

        let mut used_rows = vec![false; arms.len()];
        let out_tm = self.compile_pat_matrix(
            mctx,
            univs,
            self_ind,
            sc,
            &cols,
            &rows,
            &convoy_pairs,
            arms,
            cur_exp.as_ref(),
            explicit_motive.as_ref(),
            inferred_res_meta.as_ref(),
            &mut used_rows,
            pos,
        )?;

        // Check every arm was reachable (catches trailing `_` when already exhaustive!).
        for (idx, used) in used_rows.iter().enumerate() {
            if !used {
                if trailing_wild_idx == Some(idx) {
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        "通配分支「_」不可达：所有构造子已被前面的分支覆盖",
                    ));
                }
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」第 {} 个分支不可达/冗余（Rule A1）", idx + 1),
                ));
            }
        }

        // Unify inferred result meta with caller's `expected` if caller passed a meta.
        if let (Some(rm), Some(eu)) = (inferred_res_meta.as_ref(), expected) {
            let zctx_now = zonked_ctx(mctx, sc);
            mctx.unify_tm(&mut self.sem, &zctx_now, rm, eu)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, format!("「析」推断结果类型与期望不符: {}", e.msg)))?;
        }
        Ok(out_tm)
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_gen_pat(
        &mut self,
        ctx: &mut Vec<Entry>,
        col_ty: &T,
        pat: &super::notation::GenPat,
        is_single_top: bool,
        seen_vars: &mut alloc::collections::BTreeSet<String>,
        pos: usize,
    ) -> R<RPat> {
        let sw = self
            .sem
            .whnf(ctx, col_ty)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (sh, sargs) = spine(&sw);
        let col_ind = match &*sh {
            Tm::Const(g, ls) => Some((*g, ls.clone())),
            _ => None,
        };
        match pat {
            super::notation::GenPat::Wild => Ok(RPat::Wild),
            super::notation::GenPat::Var(name) => {
                if let Some((col_g, _)) = &col_ind {
                    if let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(name) {
                        if cg == *col_g {
                            let info = self
                                .sem
                                .ind(cg)
                                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                            let nf = info.ctors[ci as usize].fields;
                            if nf == 0 {
                                return Ok(RPat::Ctor {
                                    g: cg,
                                    ci,
                                    args: Vec::new(),
                                    ih_names: Vec::new(),
                                });
                            }
                            return Err(GeneralError::new(
                                "E-GEN-MATCH",
                                pos,
                                format!("构造子「{name}」需要 {nf} 个参数"),
                            ));
                        }
                    }
                }
                if is_single_top {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{name}」不是构造子")));
                }
                if name != "_" && !seen_vars.insert(name.clone()) {
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        format!("「析」同一分支中模式变量「{name}」重复绑定"),
                    ));
                }
                Ok(RPat::Var(name.clone()))
            }
            super::notation::GenPat::Ctor { ctor, args } => {
                let Some((col_g, ls)) = col_ind else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
                };
                let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(ctor) else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{ctor}」不是构造子")));
                };
                if cg != col_g {
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        format!("「{ctor}」不是被析归纳类型的构造子"),
                    ));
                }
                let info = self
                    .sem
                    .ind(cg)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let cs = &info.ctors[ci as usize];
                let nf = cs.fields;
                let nr = cs.rec.len();
                if args.len() != nf && args.len() != nf + nr {
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        format!(
                            "构造子「{ctor}」模式参数数 ({}) 不匹配，实际需要 {} 个字段（可选再加 {} 个归纳假设，共 {} 个）",
                            args.len(),
                            nf,
                            nr,
                            nf + nr
                        ),
                    ));
                }
                let params_tm = &sargs[..info.params];
                let mut cur = self
                    .sem
                    .ctor_type(cg, ci, &ls)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                for pa in params_tm {
                    let cw = self
                        .sem
                        .whnf(ctx, &cur)
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    let Tm::Pi(_, b) = &*cw else {
                        return Err(GeneralError::new("E-GEN-MATCH", pos, "构造子参数缺失"));
                    };
                    cur = daoli_wen_skin::tm::inst(b, pa, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                }
                let base_len = ctx.len();
                let mut rargs = Vec::with_capacity(nf);
                for arg in &args[..nf] {
                    let cw = self
                        .sem
                        .whnf(ctx, &cur)
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    let Tm::Pi(dom, cod) = &*cw else {
                        ctx.truncate(base_len);
                        return Err(GeneralError::new("E-GEN-MATCH", pos, "构造子字段缺失"));
                    };
                    let rp = self.resolve_gen_pat(ctx, dom, arg, false, seen_vars, pos);
                    let rp = match rp {
                        Ok(r) => r,
                        Err(e) => {
                            ctx.truncate(base_len);
                            return Err(e);
                        }
                    };
                    ctx.push(Entry { ty: dom.clone(), val: None });
                    cur = cod.clone();
                    rargs.push(rp);
                }
                ctx.truncate(base_len);
                let mut ih_names = Vec::new();
                if args.len() == nf + nr {
                    for ih_pat in &args[nf..] {
                        match ih_pat {
                            super::notation::GenPat::Wild => ih_names.push(String::new()),
                            super::notation::GenPat::Var(v) => {
                                if v != "_" && !seen_vars.insert(v.clone()) {
                                    return Err(GeneralError::new(
                                        "E-GEN-MATCH",
                                        pos,
                                        format!("「析」同一分支中归纳假设「{v}」重复绑定"),
                                    ));
                                }
                                ih_names.push(v.clone());
                            }
                            super::notation::GenPat::Ctor { ctor: ic, .. } => {
                                return Err(GeneralError::new(
                                    "E-GEN-MATCH",
                                    pos,
                                    format!("归纳假设位置不能使用构造子模式「{ic}」"),
                                ));
                            }
                        }
                    }
                }
                Ok(RPat::Ctor { g: cg, ci, args: rargs, ih_names })
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_pat_matrix(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        cols: &[PatCol],
        rows: &[PatRow],
        convoy: &[(String, u32)],
        arms: &[super::notation::GenArm],
        cur_exp: Option<&T>,
        explicit_motive: Option<&T>,
        res_meta: Option<&UTm>,
        used_rows: &mut [bool],
        pos: usize,
    ) -> R<T> {
        let Some(first_row) = rows.first() else {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "「析」分支未覆盖所有情形"));
        };
        // Pick the first column where any row matches on a constructor.
        let split_col = (0..cols.len()).find(|&ci| {
            rows.iter().any(|r| matches!(r.pats[ci], RPat::Ctor { .. }))
        });
        let Some(col_idx) = split_col else {
            // Leaf: every pattern in `rows[0]` is `Wild` or `Var`.
            used_rows[first_row.orig_idx] = true;
            let mut all_binds: Vec<(String, T, T)> = first_row.binds.clone();
            for (ci, pat) in first_row.pats.iter().enumerate() {
                if let RPat::Var(v) = pat {
                    if v != "_" && !v.is_empty() {
                        all_binds.push((v.clone(), cols[ci].tm.clone(), cols[ci].ty.clone()));
                    }
                }
            }
            let num_binds = all_binds.len();
            let mut let_entries = Vec::with_capacity(num_binds);
            for (k, (vname, val_tm, val_ty)) in all_binds.iter().enumerate() {
                let val_s = shift(val_tm, k as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let ty_s = shift(val_ty, k as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let pushed_name = sc.var(vname);
                sc.enter(&pushed_name, ty_s.clone(), Some(val_s.clone()));
                let_entries.push((ty_s, val_s));
            }
            let leaf_exp = if let Some(etm) = cur_exp {
                let shifted = shift(etm, num_binds as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                Some(UTm::from_tm(&shifted))
            } else if let Some(rm) = res_meta {
                rm.shift(num_binds as u32, 0, 0).ok()
            } else {
                None
            };
            let arm_body = &arms[first_row.orig_idx].body;
            let res = self.lower_term_bidir(mctx, univs, self_ind, sc, arm_body, leaf_exp.as_ref(), pos);
            let outcome = res.and_then(|u| {
                if cur_exp.is_none() {
                    if let Some(rm_s) = leaf_exp.as_ref() {
                        let inf_u = self.infer_utm(mctx, sc, &u, pos)?;
                        let inner_zctx = zonked_ctx(mctx, sc);
                        mctx.unify_tm(&mut self.sem, &inner_zctx, &inf_u, rm_s)
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, format!("省略「归 motive」时分支类型不一致: {}", e.msg)))?;
                    }
                }
                mctx.zonk_tm_at(&u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            });
            sc.pop(num_binds);
            let mut out_tm = outcome?;
            for (ty_s, val_s) in let_entries.into_iter().rev() {
                if matches!(&*val_s, Tm::Var(_)) {
                    out_tm = daoli_wen_skin::tm::inst(&out_tm, &val_s, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                } else {
                    out_tm = mk(Tm::Let(ty_s, val_s, out_tm));
                }
            }
            return Ok(out_tm);
        };

        // Split on `cols[col_idx]`.
        let col = &cols[col_idx];
        let mut zctx = zonked_ctx(mctx, sc);
        let sw = self
            .sem
            .whnf(&zctx, &col.ty)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (sh, sargs) = spine(&sw);
        let Tm::Const(g, ls) = &*sh else {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
        };
        let (g, ls) = (*g, ls.clone());
        let info = self
            .sem
            .ind(g)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (p, nc) = (info.params, info.ctors.len());
        let params_tm = sargs[..p].to_vec();
        let idx_tm = sargs[p..].to_vec();
        if let Some((name, _)) = convoy.iter().find(|(_, ci)| {
            idx_tm.iter().any(|t| matches!(&**t, Tm::Var(ii) if ii == ci))
        }) {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!("「携」中变量「{name}」不能与被析对象的索引变量相同"),
            ));
        }

        // Check exhaustiveness upfront so missing-ctor diagnostics name the constructor directly.
        let mut spec_rows: Vec<SpecBucket> = vec![Vec::new(); nc];
        for (ri, row) in rows.iter().enumerate() {
            match &row.pats[col_idx] {
                RPat::Ctor { g: pg, ci: pci, args, ih_names } if *pg == g => {
                    spec_rows[*pci as usize].push((ri, args.clone(), ih_names.clone(), None));
                }
                RPat::Ctor { .. } => {}
                RPat::Wild => {
                    for ci in 0..nc {
                        let nf = info.ctors[ci].fields;
                        spec_rows[ci].push((ri, vec![RPat::Wild; nf], Vec::new(), None));
                    }
                }
                RPat::Var(v) => {
                    let bind = if v != "_" && !v.is_empty() {
                        Some((v.clone(), col.tm.clone(), col.ty.clone()))
                    } else {
                        None
                    };
                    for ci in 0..nc {
                        let nf = info.ctors[ci].fields;
                        spec_rows[ci].push((ri, vec![RPat::Wild; nf], Vec::new(), bind.clone()));
                    }
                }
            }
        }
        for (ci, bucket) in spec_rows.iter().enumerate() {
            if bucket.is_empty() {
                let cname = self
                    .resolve_gref_name(g, Some(ci as u16), false, pos)
                    .unwrap_or_else(|_| format!("第 {ci} 个构造子"));
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」缺少构造子「{cname}」分支"),
                ));
            }
        }

        // Build motive and compile constructor minors.
        let (m_tm, minors) = if let Some(em) = explicit_motive {
            let m = if convoy.is_empty() {
                em.clone()
            } else {
                self.lift_convoy_into_motive(&mut zctx, em, &col.tm, &idx_tm, convoy, pos)?
            };
            let minors = self.compile_all_buckets(
                mctx, univs, self_ind, sc, g, &ls, &info, &params_tm, cols, col_idx,
                rows, convoy, &spec_rows, arms, &m, true, None, used_rows, pos,
            )?;
            (m, minors)
        } else if let Some(exp_tm) = cur_exp {
            let m_inner = if info.indices == 0 {
                let (mbody, _) = abstract_all_tm(exp_tm, &col.tm, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                mk(Tm::Lam(col.ty.clone(), mbody))
            } else {
                let mut mbody = shift(exp_tm, (info.indices + 1) as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                mbody = mk(Tm::Lam(col.ty.clone(), mbody));
                for idx_t in idx_tm.iter().rev() {
                    let ity = self
                        .sem
                        .infer(&mut zctx, idx_t, 0)
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    mbody = mk(Tm::Lam(ity, mbody));
                }
                mbody
            };
            let m = if convoy.is_empty() {
                m_inner
            } else {
                self.lift_convoy_into_motive(&mut zctx, &m_inner, &col.tm, &idx_tm, convoy, pos)?
            };
            let minors = self.compile_all_buckets(
                mctx, univs, self_ind, sc, g, &ls, &info, &params_tm, cols, col_idx,
                rows, convoy, &spec_rows, arms, &m, true, None, used_rows, pos,
            )?;
            (m, minors)
        } else {
            if info.indices > 0 {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    "省略「归 motive」时暂不支持带索引归纳类型",
                ));
            }
            // Compile non-recursive constructors first so `res_meta` solves before
            // recursive constructors need a real motive for their `ih` types.
            let mut order: Vec<usize> = (0..nc).collect();
            order.sort_by_key(|&ci| !info.ctors[ci].rec.is_empty());
            let mut slots: Vec<Option<T>> = vec![None; nc];
            let mut solved_m: Option<T> = None;
            let dummy_m = mk(Tm::Lam(col.ty.clone(), mk(Tm::Sort(Level::Zero))));
            let dummy_lifted = if convoy.is_empty() {
                dummy_m
            } else {
                self.lift_convoy_into_motive(&mut zctx, &dummy_m, &col.tm, &idx_tm, convoy, pos)?
            };
            for ci in order {
                let cs = &info.ctors[ci];
                if !cs.rec.is_empty() && solved_m.is_none() {
                    if let Some(rm) = res_meta {
                        if let Ok(rt) = mctx.zonk_tm_at(rm, sc.ctx.len()) {
                            let mbody = shift(&rt, 1, 0, 0, self.sem.steps())
                                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                            let m_in = mk(Tm::Lam(col.ty.clone(), mbody));
                            let m_lifted = if convoy.is_empty() {
                                m_in
                            } else {
                                self.lift_convoy_into_motive(&mut zctx, &m_in, &col.tm, &idx_tm, convoy, pos)?
                            };
                            solved_m = Some(m_lifted);
                        }
                    }
                }
                let use_exp = solved_m.is_some();
                let m_cur = solved_m.as_ref().unwrap_or(&dummy_lifted);
                let rm_opt = if use_exp { None } else { res_meta };
                let minor = self.compile_one_bucket(
                    mctx, univs, self_ind, sc, g, &ls, &info, &params_tm, cols, col_idx,
                    rows, convoy, ci, &spec_rows[ci], arms, m_cur, use_exp, rm_opt, used_rows, pos,
                )?;
                slots[ci] = Some(minor);
            }
            let m = if let Some(sm) = solved_m {
                sm
            } else {
                let res_ty = if let Some(rm) = res_meta {
                    mctx.zonk_tm_at(rm, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?
                } else {
                    return Err(GeneralError::new("E-GEN-MATCH", pos, "省略「归 motive」时未能推断目标类型"));
                };
                let mbody = shift(&res_ty, 1, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let m_in = mk(Tm::Lam(col.ty.clone(), mbody));
                if convoy.is_empty() {
                    m_in
                } else {
                    self.lift_convoy_into_motive(&mut zctx, &m_in, &col.tm, &idx_tm, convoy, pos)?
                }
            };
            (m, slots.into_iter().map(Option::unwrap).collect())
        };

        // Compute `rec_ls` using `prepare_match`.
        let zctx_now = zonked_ctx(mctx, sc);
        let saved_ctx = core::mem::replace(&mut sc.ctx, zctx_now);
        let prepared = self.prepare_match(sc, &col.tm, &m_tm, pos);
        sc.ctx = saved_ctx;
        let (_, _, _, _, _, rec_ls) = prepared?;

        let mut all = params_tm;
        all.push(m_tm);
        all.extend(minors);
        all.extend(idx_tm);
        all.push(col.tm.clone());
        let mut out_tm = apps(mk(Tm::Rec(g, rec_ls)), &all);
        if !convoy.is_empty() {
            let convoy_args: Vec<T> = convoy.iter().map(|(_, idx)| mk(Tm::Var(*idx))).collect();
            out_tm = apps(out_tm, &convoy_args);
        }
        Ok(out_tm)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_all_buckets(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        g: GRef,
        ls: &[Level],
        info: &daoli_wen_skin::engine::IndSem,
        params_tm: &[T],
        cols: &[PatCol],
        col_idx: usize,
        rows: &[PatRow],
        convoy: &[(String, u32)],
        spec_rows: &[SpecBucket],
        arms: &[super::notation::GenArm],
        m_tm: &T,
        use_branch_exp: bool,
        res_meta: Option<&UTm>,
        used_rows: &mut [bool],
        pos: usize,
    ) -> R<Vec<T>> {
        let mut minors = Vec::with_capacity(spec_rows.len());
        for (ci, bucket) in spec_rows.iter().enumerate() {
            minors.push(self.compile_one_bucket(
                mctx, univs, self_ind, sc, g, ls, info, params_tm, cols, col_idx,
                rows, convoy, ci, bucket, arms, m_tm, use_branch_exp, res_meta, used_rows, pos,
            )?);
        }
        Ok(minors)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_one_bucket(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        g: GRef,
        ls: &[Level],
        info: &daoli_wen_skin::engine::IndSem,
        params_tm: &[T],
        cols: &[PatCol],
        col_idx: usize,
        rows: &[PatRow],
        convoy: &[(String, u32)],
        ci: usize,
        bucket: &SpecBucket,
        arms: &[super::notation::GenArm],
        m_tm: &T,
        use_branch_exp: bool,
        res_meta: Option<&UTm>,
        used_rows: &mut [bool],
        pos: usize,
    ) -> R<T> {
        let p = info.params;
        let cs = &info.ctors[ci];
        let nf = cs.fields;
        let nr = cs.rec.len();
        let arm_len = nf + nr;
        let mut binder_names = vec![String::new(); arm_len];
        if nr > 0 && bucket.len() == 1 && bucket[0].2.len() == nr {
            for r in 0..nr {
                binder_names[nf + r] = bucket[0].2[r].clone();
            }
        }
        let doms = self.push_match_arm_binders(
            sc, g, ci as u16, ls, params_tm, m_tm, cs, p, &binder_names, pos,
        )?;
        let (convoy_doms, branch_exp) = if convoy.is_empty() {
            let be = if use_branch_exp {
                self.compute_branch_exp(m_tm, g, ci as u16, ls, params_tm, cs, arm_len, sc)
            } else {
                None
            };
            (Vec::new(), be)
        } else {
            let Some(bexp) = self.compute_branch_exp(m_tm, g, ci as u16, ls, params_tm, cs, arm_len, sc) else {
                sc.pop(arm_len);
                return Err(GeneralError::new("E-GEN-MATCH", pos, "「携」动机展开失败"));
            };
            match self.peel_convoy_pis(sc, mctx, &bexp, convoy, pos) {
                Ok((cd, inner)) => (cd, if use_branch_exp { Some(inner) } else { None }),
                Err(e) => { sc.pop(arm_len); return Err(e); }
            }
        };
        let n_convoy = convoy_doms.len();
        let total_len = arm_len + n_convoy;
        let mut child_cols = Vec::with_capacity(cols.len() - 1 + nf);
        for (oi, c) in cols.iter().enumerate() {
            if oi == col_idx {
                for f in 0..nf {
                    let fty = shift(&doms[f], (total_len - f) as u32, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    child_cols.push(PatCol {
                        tm: mk(Tm::Var((total_len - 1 - f) as u32)),
                        ty: fty,
                    });
                }
            } else {
                let ctm = shift(&c.tm, total_len as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let cty = shift(&c.ty, total_len as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                child_cols.push(PatCol { tm: ctm, ty: cty });
            }
        }
        let mut child_rows = Vec::with_capacity(bucket.len());
        for (ri, sub_pats, ih_names, maybe_bind) in bucket {
            let row = &rows[*ri];
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + nf);
            for (oi, rp) in row.pats.iter().enumerate() {
                if oi == col_idx {
                    new_pats.extend(sub_pats.iter().cloned());
                } else {
                    new_pats.push(rp.clone());
                }
            }
            let mut new_binds = Vec::with_capacity(row.binds.len() + 1 + nr);
            for (bn, btm, bty) in &row.binds {
                let btm_s = shift(btm, total_len as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let bty_s = shift(bty, total_len as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                new_binds.push((bn.clone(), btm_s, bty_s));
            }
            if let Some((bn, btm, bty)) = maybe_bind {
                let btm_s = shift(btm, total_len as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let bty_s = shift(bty, total_len as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                new_binds.push((bn.clone(), btm_s, bty_s));
            }
            if nr > 0 && ih_names.len() == nr && !(bucket.len() == 1 && !ih_names.is_empty()) {
                for r in 0..nr {
                    if !ih_names[r].is_empty() && ih_names[r] != "_" {
                        let ity = shift(&doms[nf + r], (total_len - (nf + r)) as u32, 0, 0, self.sem.steps())
                            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                        new_binds.push((
                            ih_names[r].clone(),
                            mk(Tm::Var((nr - 1 - r + n_convoy) as u32)),
                            ity,
                        ));
                    }
                }
            }
            child_rows.push(PatRow {
                orig_idx: row.orig_idx,
                pats: new_pats,
                binds: new_binds,
            });
        }
        let child_convoy: Vec<(String, u32)> = convoy
            .iter()
            .enumerate()
            .map(|(k, (nm, _))| (nm.clone(), (n_convoy - 1 - k) as u32))
            .collect();
        let child_rm = if use_branch_exp {
            None
        } else {
            res_meta.and_then(|rm| rm.shift(total_len as u32, 0, 0).ok())
        };
        let res = self.compile_pat_matrix(
            mctx,
            univs,
            self_ind,
            sc,
            &child_cols,
            &child_rows,
            &child_convoy,
            arms,
            branch_exp.as_ref(),
            None,
            child_rm.as_ref(),
            used_rows,
            pos,
        );
        sc.pop(total_len);
        Ok(wrap_lam(&doms, wrap_lam(&convoy_doms, res?)))
    }

    /// Lift convoy variables `[(name, db_idx)]` (in telescope order, descending `db_idx`)
    /// into motive `m_inner`, abstracting the scrutinee (and variable indices) out of each
    /// convoy variable's type and abstracting outer convoy vars out of later types and `m_body`.
    #[allow(clippy::too_many_arguments)]
    fn lift_convoy_into_motive(
        &mut self,
        zctx: &mut Vec<Entry>,
        m_inner: &T,
        s_tm: &T,
        idx_tm: &[T],
        convoy: &[(String, u32)],
        pos: usize,
    ) -> R<T> {
        if convoy.is_empty() {
            return Ok(m_inner.clone());
        }
        let d = idx_tm.len();
        let r = convoy.len();
        let base_len = zctx.len();
        let mut m_doms = Vec::with_capacity(d + 1);
        let mut cur_lam = m_inner.clone();
        let mut remaining = d + 1;
        while remaining > 0 {
            if let Tm::Lam(dom, body) = &*cur_lam {
                m_doms.push(dom.clone());
                zctx.push(Entry { ty: dom.clone(), val: None });
                cur_lam = body.clone();
                remaining -= 1;
            } else {
                break;
            }
        }
        let m_body = if remaining == 0 {
            cur_lam
        } else {
            let mut cur_ty = self
                .sem
                .infer(zctx, &cur_lam, 0)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let rem = remaining;
            for _ in 0..rem {
                let mw = self
                    .sem
                    .whnf(zctx, &cur_ty)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                let Tm::Pi(dom, cod) = &*mw else {
                    zctx.truncate(base_len);
                    return Err(GeneralError::new(
                        "E-GEN-MATCH",
                        pos,
                        "析之「归」(motive) 须为从索引及被析项映向某个界/理境的函数",
                    ));
                };
                m_doms.push(dom.clone());
                zctx.push(Entry { ty: dom.clone(), val: None });
                cur_ty = cod.clone();
            }
            let f = shift(&cur_lam, rem as u32, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let args: Vec<T> = (0..rem).map(|k| mk(Tm::Var((rem - 1 - k) as u32))).collect();
            apps(f, &args)
        };
        zctx.truncate(base_len);

        let mut convoy_tys = Vec::with_capacity(r);
        for (k, (_, idx_k)) in convoy.iter().enumerate() {
            let at_k = base_len
                .checked_sub(*idx_k as usize + 1)
                .ok_or_else(|| GeneralError::new("E-GEN-MATCH", pos, "「携」变量索引越界"))?;
            let ty_in_outer = shift(&zctx[at_k].ty, (*idx_k + 1) as u32, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let lift = (d + 1 + k) as u32;
            let ty_shifted = shift(&ty_in_outer, lift, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let mut rules: Vec<(T, u32)> = Vec::with_capacity(k + 1 + d);
            let s_shifted = shift(s_tm, lift, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            rules.push((s_shifted, k as u32));
            for (q, idx_t) in idx_tm.iter().enumerate() {
                if matches!(&**idx_t, Tm::Var(_)) {
                    let it_shifted = shift(idx_t, lift, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    rules.push((it_shifted, (d - q + k) as u32));
                }
            }
            for (j, (_, idx_j)) in convoy[..k].iter().enumerate() {
                rules.push((mk(Tm::Var(*idx_j + lift)), (k - 1 - j) as u32));
            }
            let ty_gen = replace_many_tm(&ty_shifted, &rules, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            convoy_tys.push(ty_gen);
        }

        let m_body_shifted = shift(&m_body, r as u32, 0, 0, self.sem.steps())
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let body_lift = (d + 1 + r) as u32;
        let body_rules: Vec<(T, u32)> = convoy
            .iter()
            .enumerate()
            .map(|(j, (_, idx_j))| (mk(Tm::Var(*idx_j + body_lift)), (r - 1 - j) as u32))
            .collect();
        let m_body_gen = replace_many_tm(&m_body_shifted, &body_rules, 0, 0, self.sem.steps())
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        Ok(wrap_lam(&m_doms, wrap_pi(&convoy_tys, m_body_gen)))
    }

    /// Peel `convoy.len()` leading `Pi` binders from `ty`, pushing each into `sc` with its
    /// surface name so arm bodies shadow the outer convoy variables cleanly.
    fn peel_convoy_pis(
        &mut self,
        sc: &mut LowerScope,
        mctx: &MetaCtx,
        ty: &T,
        convoy: &[(String, u32)],
        pos: usize,
    ) -> R<(Vec<T>, T)> {
        let mut cur = ty.clone();
        let mut convoy_doms = Vec::with_capacity(convoy.len());
        for (c_name, _) in convoy {
            let pi_tm = if matches!(&*cur, Tm::Pi(..)) {
                cur.clone()
            } else {
                let zctx = zonked_ctx(mctx, sc);
                self.sem
                    .whnf(&zctx, &cur)
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?
            };
            let Tm::Pi(dom, cod) = &*pi_tm else {
                sc.pop(convoy_doms.len());
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「携」变量「{c_name}」在分支动机中缺少对应全称前缀"),
                ));
            };
            let pushed = sc.var(c_name);
            sc.enter(&pushed, dom.clone(), None);
            convoy_doms.push(dom.clone());
            cur = cod.clone();
        }
        Ok((convoy_doms, cur))
    }

    /// Compute the branch expected type by β-reducing `m_tm` (when it is a `Tm::Lam`)
    /// directly without unfolding definitions inside the goal type.
    #[allow(clippy::too_many_arguments)]
    fn compute_branch_exp(
        &mut self,
        m_tm: &T,
        g: GRef,
        ci: u16,
        ls: &[Level],
        params_tm: &[T],
        cs: &daoli_wen_skin::engine::CtorSem,
        arm_binders: usize,
        sc: &LowerScope,
    ) -> Option<T> {
        if let Ok(info) = self.sem.ind(g) {
            if info.indices == 0 {
                if let Tm::Lam(_, mbody) = &**m_tm {
                    let mut c_app = mk(Tm::Ctor(g, ci, ls.to_vec().into()));
                    for p in params_tm {
                        let ps = shift(p, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
                        c_app = app(c_app, ps);
                    }
                    for fi in 0..cs.fields {
                        c_app = app(c_app, mk(Tm::Var((arm_binders - 1 - fi) as u32)));
                    }
                    let mbody_s = shift(mbody, arm_binders as u32, 1, 0, self.sem.steps()).ok()?;
                    return daoli_wen_skin::tm::inst(&mbody_s, &c_app, self.sem.steps()).ok();
                }
            }
        }
        self.compute_arm_expected(m_tm, g, ci, ls, params_tm, cs, arm_binders, sc, 0)
            .and_then(|u| u.to_tm().ok())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn compute_arm_expected(
        &mut self,
        m_tm: &T,
        g: GRef,
        ci: u16,
        ls: &[Level],
        params_tm: &[T],
        cs: &daoli_wen_skin::engine::CtorSem,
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
                            cur = daoli_wen_skin::tm::inst(cod, &ps, self.sem.steps()).ok()?;
                        }
                    }
                    for fi in 0..cs.fields {
                        let fv = mk(Tm::Var((arm_binders - 1 - fi) as u32));
                        if let Tm::Pi(_, cod) = &*cur {
                            cur = daoli_wen_skin::tm::inst(cod, &fv, self.sem.steps()).ok()?;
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
        let acc = acc_tm
            .ok_or_else(|| GeneralError::new("E-GEN-EQCHAIN", pos, "步证至少需要一个等式步骤"))?;
        Ok(UTm::from_tm(&acc))
    }

    /// Collect index arguments (`sargs[params..]`) from scrutinees whose WHNF
    /// type is a known inductive constant. Non-inductive scrutinees are skipped
    /// here so downstream matching reports the normal non-inductive diagnostic.
    fn collect_scrutinee_indices(&mut self, zctx: &mut Vec<Entry>, s_tms: &[T]) -> Vec<T> {
        let mut idx_tms = Vec::new();
        for s_tm in s_tms {
            let Ok(sty) = self.sem.infer(zctx, s_tm, 0) else {
                continue;
            };
            let Ok(sw) = self.sem.whnf(zctx, &sty) else {
                continue;
            };
            let (sh, sargs) = spine(&sw);
            let Tm::Const(sg, _) = &*sh else {
                continue;
            };
            let Ok(sinfo) = self.sem.ind(*sg) else {
                continue;
            };
            if sargs.len() > sinfo.params {
                idx_tms.extend(sargs[sinfo.params..].iter().cloned());
            }
        }
        idx_tms
    }
}

/// Chase `let`-variable aliases (`Tm::Var(i)` whose context entry is
/// `val: Some(Tm::Var(target))`) so pattern-match motive abstraction and convoy
/// lifting operate on the canonical binder variable instead of an erased alias
/// introduced by an enclosing pattern-matrix leaf.
fn follow_var_alias(ctx: &[Entry], t: &T) -> T {
    let mut cur = t.clone();
    for _ in 0..ctx.len() {
        let Tm::Var(i) = &*cur else {
            break;
        };
        let Some(at) = ctx.len().checked_sub(*i as usize + 1) else {
            break;
        };
        let Some(val) = &ctx[at].val else {
            break;
        };
        let Tm::Var(target) = &**val else {
            break;
        };
        let Some(next) = target.checked_add(*i).and_then(|v| v.checked_add(1)) else {
            break;
        };
        cur = mk(Tm::Var(next));
    }
    cur
}

/// Validate convoy variable names against local scope, scrutinees, and indexed
/// scrutinee index arguments, returning `[(name, db_idx)]` sorted in telescope
/// order (descending de Bruijn index = earliest bound first, latest bound last).
fn validate_convoy(
    sc: &LowerScope,
    convoy: &[String],
    s_tms: &[T],
    idx_tms: &[T],
    pos: usize,
) -> R<Vec<(String, u32)>> {
    if convoy.is_empty() {
        return Ok(Vec::new());
    }
    let mut seen = BTreeSet::new();
    let mut pairs = Vec::with_capacity(convoy.len());
    for name in convoy {
        if name.is_empty() || name == "_" {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                "「携」中不能使用匿名占位符「_」",
            ));
        }
        if !seen.insert(name.as_str()) {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!("「携」中变量「{name}」重复"),
            ));
        }
        let Some(idx) = sc.lookup(name) else {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!("「携」中的变量「{name}」不在当前局部上下文中"),
            ));
        };
        if s_tms.iter().any(|s| matches!(&**s, Tm::Var(si) if *si == idx)) {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!("「携」中变量「{name}」不能与被析对象相同"),
            ));
        }
        if idx_tms.iter().any(|t| matches!(&**t, Tm::Var(ii) if *ii == idx)) {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!("「携」中变量「{name}」不能与被析对象的索引变量相同"),
            ));
        }
        pairs.push((name.clone(), idx));
    }
    pairs.sort_by(|a, b| b.1.cmp(&a.1));
    Ok(pairs)
}

/// Simultaneously substitute exact subterms `[(from_tm, to_var_idx)]` in `t`
/// without shifting unrelated free variables (matches `from_tm` shifted by `depth`
/// and replaces it with `Tm::Var(to_var_idx + depth)`).
fn replace_many_tm(
    t: &T,
    rules: &[(T, u32)],
    depth: u32,
    rec_d: u32,
    steps: &mut u64,
) -> Result<T, String> {
    if rules.is_empty() {
        return Ok(t.clone());
    }
    let rec_d = deeper(rec_d)?;
    tick(steps)?;
    for (from, to_idx) in rules {
        let lifted = shift(from, depth, 0, rec_d, steps)?;
        if **t == *lifted {
            return Ok(mk(Tm::Var(*to_idx + depth)));
        }
    }
    Ok(match &**t {
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
            t.clone()
        }
        Tm::App(f, a) => {
            let f2 = replace_many_tm(f, rules, depth, rec_d, steps)?;
            let a2 = replace_many_tm(a, rules, depth, rec_d, steps)?;
            mk(Tm::App(f2, a2))
        }
        Tm::Lam(a, b) => {
            let a2 = replace_many_tm(a, rules, depth, rec_d, steps)?;
            let b2 = replace_many_tm(b, rules, depth + 1, rec_d, steps)?;
            mk(Tm::Lam(a2, b2))
        }
        Tm::Pi(a, b) => {
            let a2 = replace_many_tm(a, rules, depth, rec_d, steps)?;
            let b2 = replace_many_tm(b, rules, depth + 1, rec_d, steps)?;
            mk(Tm::Pi(a2, b2))
        }
        Tm::Fix(a, b) => {
            let a2 = replace_many_tm(a, rules, depth, rec_d, steps)?;
            let b2 = replace_many_tm(b, rules, depth + 1, rec_d, steps)?;
            mk(Tm::Fix(a2, b2))
        }
        Tm::Let(a, v, b) => {
            let a2 = replace_many_tm(a, rules, depth, rec_d, steps)?;
            let v2 = replace_many_tm(v, rules, depth, rec_d, steps)?;
            let b2 = replace_many_tm(b, rules, depth + 1, rec_d, steps)?;
            mk(Tm::Let(a2, v2, b2))
        }
    })
}
