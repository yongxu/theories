//! Non-bidirectional elaboration sugar on [`Lowerer`]: equality sugar
//! (`try_lower_eq_sugar`), dependent-pair unpacking (`lower_unpack`), and
//! pattern-match lowering (`lower_match_gen` / `lower_match_ast`).

use super::*;

impl<'v> Lowerer<'v> {
    /// Match a bootstrap equality combinator living in the same unit as `同`.
    pub(super) fn eq_sugar_target(&mut self, name: &str, expected_univs: usize) -> Option<LocalTarget> {
        if self.local_names.contains_key(name) {
            return None;
        }
        let eq_face = match self.resolve("同")? {
            LocalTarget::Item(GRef::Ext(f, _)) => f,
            _ => return None,
        };
        let tg = self.resolve(name)?;
        let (face, item, is_ctor) = match tg {
            LocalTarget::Item(GRef::Ext(f, i)) => (f, i, false),
            LocalTarget::Ctor(GRef::Ext(f, i), _) => (f, i, true),
            _ => return None,
        };
        if face != eq_face {
            return None;
        }
        let univ_count = if is_ctor {
            self.sem.ind(GRef::Ext(face, item)).ok()?.univ
        } else {
            self.sem.item(GRef::Ext(face, item)).ok()?.univ
        };
        if univ_count == expected_univs {
            Some(tg)
        } else {
            None
        }
    }

    /// Infer `(u, A, a, b)` from the type of an equality proof term `h : (@ 同 u) A a b`.
    pub(super) fn extract_eq_args(
        &mut self,
        sc: &mut LowerScope,
        h_tm: &T,
        combinator: &str,
        pos: usize,
    ) -> R<(Level, T, T, T)> {
        let eq_g = match self.resolve("同") {
            Some(LocalTarget::Item(g)) => g,
            _ => {
                return Err(GeneralError::new(
                    "E-GEN-EQSUGAR",
                    pos,
                    format!("「{}」需要「同」(Eq) 在作用域内", combinator),
                ));
            }
        };
        let h_ty = self
            .sem
            .infer(&mut sc.ctx, h_tm, 0)
            .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("{}推断等式类型失败: {m}", combinator)))?;
        let w = self
            .sem
            .whnf(&sc.ctx, &h_ty)
            .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("{}归约等式类型失败: {m}", combinator)))?;
        let (head, sp) = spine(&w);
        match (&*head, sp.as_slice()) {
            (Tm::Const(g, ls), [a_ty, lhs, rhs]) if *g == eq_g && ls.len() == 1 => {
                Ok((ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone()))
            }
            _ => Err(GeneralError::new(
                "E-GEN-EQSUGAR",
                pos,
                format!("「{}」期望等式证明项 `(@ 同 u) A a b`", combinator),
            )),
        }
    }

    /// `Sem`-backed sugar for standard equality combinators:
    /// - `同反(e)`       -> `(@ 同反 u) T e`
    /// - `同对(h)`       -> `(@ 同对 u) T a b h`
    /// - `同传(h1, h2)`  -> `(@ 同传 u) T a b c h1 h2`
    /// - `同映(f, h)`    -> `(@ 同映 u v) A B f a b h`
    /// - `同延(P, h, pa)` -> `(@ 同延 u) A P a b h pa`
    ///
    /// Explicit `(@ 同映 ...)` uses `GenTerm::Inst`, never `GenTerm::Ident`, so it
    /// is never intercepted here.
    pub(super) fn try_lower_eq_sugar(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        args: &[GenTerm],
        pos: usize,
    ) -> R<Option<(Term, T)>> {
        match (name, args) {
            ("同反", [e]) => {
                let Some(tg) = self.eq_sugar_target("同反", 1) else {
                    return Ok(None);
                };
                let (e_ast, e_tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty_tm = self
                    .sem
                    .infer(&mut sc.ctx, &e_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同反推断类型失败: {m}")))?;
                let u_lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同反推断宇宙阶失败: {m}")))?;
                let ty_ast = self.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err))?;
                let head_tm = self.build_target("同反", tg, Some(vec![u_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同反"),
                            levels: vec![u_ast],
                        }),
                        args: vec![ty_ast, e_ast],
                    },
                    apps(head_tm, &[ty_tm, e_tm]),
                )))
            }
            ("同对", [h]) => {
                let Some(tg) = self.eq_sugar_target("同对", 1) else {
                    return Ok(None);
                };
                let (h_ast, h_tm) = self.lower_term(univs, self_ind, sc, h, pos)?;
                let (u_lv, a_tm, lhs_tm, rhs_tm) = self.extract_eq_args(sc, &h_tm, "同对", pos)?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同对", tg, Some(vec![u_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同对"),
                            levels: vec![u_ast],
                        }),
                        args: vec![a_ast, lhs_ast, rhs_ast, h_ast],
                    },
                    apps(head_tm, &[a_tm, lhs_tm, rhs_tm, h_tm]),
                )))
            }
            ("同传", [h1, h2]) => {
                let Some(tg) = self.eq_sugar_target("同传", 1) else {
                    return Ok(None);
                };
                let (h1_ast, h1_tm) = self.lower_term(univs, self_ind, sc, h1, pos)?;
                let (h2_ast, h2_tm) = self.lower_term(univs, self_ind, sc, h2, pos)?;
                let (u1, a_tm, lhs_tm, mid_tm) = self.extract_eq_args(sc, &h1_tm, "同传", pos)?;
                let (_u2, _a2_tm, _mid2_tm, rhs_tm) = self.extract_eq_args(sc, &h2_tm, "同传", pos)?;
                let u_ast = level_to_ast(&u1, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let mid_ast = self.tm_to_ast(&mid_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同传", tg, Some(vec![u1]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同传"),
                            levels: vec![u_ast],
                        }),
                        args: vec![a_ast, lhs_ast, mid_ast, rhs_ast, h1_ast, h2_ast],
                    },
                    apps(head_tm, &[a_tm, lhs_tm, mid_tm, rhs_tm, h1_tm, h2_tm]),
                )))
            }
            ("同映", [f, h]) => {
                let Some(tg) = self.eq_sugar_target("同映", 2) else {
                    return Ok(None);
                };
                let (f_ast, f_tm) = self.lower_term(univs, self_ind, sc, f, pos)?;
                let (h_ast, h_tm) = self.lower_term(univs, self_ind, sc, h, pos)?;
                let (u_lv, a_tm, lhs_tm, rhs_tm) = self.extract_eq_args(sc, &h_tm, "同映", pos)?;
                let f_ty = self
                    .sem
                    .infer(&mut sc.ctx, &f_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同映推断函数类型失败: {m}")))?;
                let f_whnf = self
                    .sem
                    .whnf(&sc.ctx, &f_ty)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同映归约函数类型失败: {m}")))?;
                let Tm::Pi(_dom, cod) = &*f_whnf else {
                    return Err(GeneralError::new("E-GEN-EQSUGAR", pos, "「同映」首参须为函数 `A → B`"));
                };
                if has_var(cod, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?
                {
                    return Err(GeneralError::new(
                        "E-GEN-EQSUGAR",
                        pos,
                        "「同映」仅适用于非依赖函数 `A → B`；依赖映射请改用显式 `(@ 同延 ...)`",
                    ));
                }
                let b_tm = unshift(cod, 1, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?;
                let v_lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &b_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同映推断值域宇宙阶失败: {m}")))?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err))?;
                let v_ast = level_to_ast(&v_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let b_ast = self.tm_to_ast(&b_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同映", tg, Some(vec![u_lv, v_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同映"),
                            levels: vec![u_ast, v_ast],
                        }),
                        args: vec![a_ast, b_ast, f_ast, lhs_ast, rhs_ast, h_ast],
                    },
                    apps(head_tm, &[a_tm, b_tm, f_tm, lhs_tm, rhs_tm, h_tm]),
                )))
            }
            ("同延", [pred, h, pa]) => {
                let Some(tg) = self.eq_sugar_target("同延", 1) else {
                    return Ok(None);
                };
                let (pred_ast, pred_tm) = self.lower_term(univs, self_ind, sc, pred, pos)?;
                let (h_ast, h_tm) = self.lower_term(univs, self_ind, sc, h, pos)?;
                let (pa_ast, pa_tm) = self.lower_term(univs, self_ind, sc, pa, pos)?;
                let (u_lv, a_tm, lhs_tm, rhs_tm) = self.extract_eq_args(sc, &h_tm, "同延", pos)?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同延", tg, Some(vec![u_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同延"),
                            levels: vec![u_ast],
                        }),
                        args: vec![a_ast, pred_ast, lhs_ast, rhs_ast, h_ast, pa_ast],
                    },
                    apps(head_tm, &[a_tm, pred_tm, lhs_tm, rhs_tm, h_tm, pa_tm]),
                )))
            }
            _ => Ok(None),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_unpack(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        scrutinee: &GenTerm,
        binders: &[String],
        body: &GenTerm,
        pos: usize,
    ) -> R<(Term, T)> {
        if binders.is_empty() {
            return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解至少需要一个绑定名"));
        }
        if binders.len() != 2 {
            let mut mctx = MetaCtx::new();
            let out_u = self.lower_unpack_bidir(
                &mut mctx, univs, self_ind, sc, scrutinee, binders, body, None, pos,
            )?;
            let out_tm = mctx
                .zonk_tm_at(&out_u, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let out_ast = self.tm_to_ast(&out_tm, &sc.names, univs, pos)?;
            return Ok((out_ast, out_tm));
        }
        let (sa, s_tm) = self.lower_term(univs, self_ind, sc, scrutinee, pos)?;
        let sty = self
            .sem
            .infer(&mut sc.ctx, &s_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解对象推断类型失败: {e}")))?;
        let sw = self
            .sem
            .whnf(&sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        let (h, sargs) = spine(&sw);
        let Tm::Const(g, ls) = &*h else {
            return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解对象不是归纳类型"));
        };
        let (g, ls) = (*g, ls.clone());
        let info = self
            .sem
            .ind(g)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        if info.ctors.len() != 1 || info.ctors[0].fields != 2 || !info.ctors[0].rec.is_empty() {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                "「拆 … 得 (a, b)」仅适用于单构造子、双字段、非递归的归纳类型（如 合/有/积）",
            ));
        }
        let p = info.params;
        if sargs.len() != p + info.indices || info.indices != 0 {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                "「拆 … 得」暂不支持带索引的归纳类型，请改用显式「析 … 归」",
            ));
        }
        let params_tm = sargs[..p].to_vec();
        let ctor_name = self.resolve_gref_name(g, Some(0), false, pos)?;

        let mut cur = self
            .sem
            .ctor_type(g, 0, &ls)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        for pa in &params_tm {
            let cw = self
                .sem
                .whnf(&sc.ctx, &cur)
                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
            let Tm::Pi(_, b) = &*cw else {
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子参数缺失"));
            };
            cur = crate::tm::inst(b, pa, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        }
        let b0_name = sc.var(&binders[0]);
        let (b1_name, inner_res) = if binders.len() == 2 {
            let cw0 = self.sem.whnf(&sc.ctx, &cur).map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
            let Tm::Pi(dom0, b0) = &*cw0 else {
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少首字段"));
            };
            let dom0 = dom0.clone();
            sc.enter(&b0_name, dom0.clone(), None);
            let cw1 = self.sem.whnf(&sc.ctx, b0).map_err(|e| {
                sc.pop(1);
                GeneralError::new("E-GEN-UNPACK", pos, e)
            })?;
            let Tm::Pi(dom1, _) = &*cw1 else {
                sc.pop(1);
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少次字段"));
            };
            let dom1 = dom1.clone();
            let b1_n = sc.push(&binders[1], dom1.clone());
            let r = self.lower_term(univs, self_ind, sc, body, pos);
            let b_ty_res = r.and_then(|(ba, bt)| {
                let bty = self
                    .sem
                    .infer(&mut sc.ctx, &bt, 0)
                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                let bty = self.sem.whnf(&sc.ctx, &bty).unwrap_or(bty);
                Ok((ba, bt, bty, dom0, dom1))
            });
            sc.pop(2);
            (b1_n, b_ty_res)
        } else {
            let cw0 = self.sem.whnf(&sc.ctx, &cur).map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
            let Tm::Pi(dom0, b0) = &*cw0 else {
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少首字段"));
            };
            let dom0 = dom0.clone();
            sc.enter(&b0_name, dom0.clone(), None);
            let cw1 = self.sem.whnf(&sc.ctx, b0).map_err(|e| {
                sc.pop(1);
                GeneralError::new("E-GEN-UNPACK", pos, e)
            })?;
            let Tm::Pi(dom1, _) = &*cw1 else {
                sc.pop(1);
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少次字段"));
            };
            let dom1 = dom1.clone();
            let tmp_name = own_var(&sc.names);
            sc.enter(&tmp_name, dom1.clone(), None);
            let next_scrut = GenTerm::Ident(tmp_name.clone());
            let r = self.lower_unpack(univs, self_ind, sc, &next_scrut, &binders[1..], body, pos);
            let b_ty_res = r.and_then(|(ba, bt)| {
                let bty = self
                    .sem
                    .infer(&mut sc.ctx, &bt, 0)
                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                let bty = self.sem.whnf(&sc.ctx, &bty).unwrap_or(bty);
                Ok((ba, bt, bty, dom0, dom1))
            });
            sc.pop(2);
            (tmp_name, b_ty_res)
        };
        let (body_ast, body_tm, inner_ty, dom0, dom1) = inner_res?;

        // Check non-dependency of the motive return type on the two unpacked binders!
        if has_var(&inner_ty, 0, 0, self.sem.steps()).unwrap_or(true)
            || has_var(&inner_ty, 1, 0, self.sem.steps()).unwrap_or(true)
        {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                format!(
                    "拆解结果的结论类型依赖于被拆出的内部变量 ({} / {})，请改用显式「析 … 归」给出依赖动机",
                    said(&b0_name), said(&b1_name)
                ),
            ));
        }
        let outer_ty = unshift(&inner_ty, 2, 0, 0, self.sem.steps())
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        let sty_ast = self.tm_to_ast(&sty, &sc.names, univs, pos)?;
        let outer_ty_ast = self.tm_to_ast(&outer_ty, &sc.names, univs, pos)?;

        let motive_ast = Term::Fun {
            binders: vec![Binder { name: String::new(), ty: sty_ast }],
            body: Box::new(outer_ty_ast),
        };
        let m_tm = mk(Tm::Lam(sty.clone(), shift(&outer_ty, 1, 0, 0, self.sem.steps())
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?));

        // Build `rec params m_tm (λ b0 b1 => body_tm) s_tm` using `prepare_match`.
        let (_, _, _, _, _, rec_ls) = self.prepare_match(sc, &s_tm, &m_tm, pos)?;
        let minor = wrap_lam(&[dom0, dom1], body_tm);
        let mut all = params_tm;
        all.push(m_tm);
        all.push(minor);
        all.push(s_tm);
        let rec_tm = apps(mk(Tm::Rec(g, rec_ls)), &all);

        let match_ast = Term::Match {
            scrutinee: Box::new(sa),
            motive: Box::new(motive_ast),
            arms: vec![Arm {
                ctor: ctor_name,
                binders: vec![b0_name, b1_name],
                body: body_ast,
            }],
        };
        Ok((match_ast, rec_tm))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_gen(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        s_tm: &T,
        m_tm: &T,
        arms: &[super::notation::GenArm],
        pos: usize,
    ) -> R<(Vec<Arm>, T)> {
        let (g, ls, info, params_tm, idx_tm, rec_ls) = self.prepare_match(sc, s_tm, m_tm, pos)?;
        let (p, nc) = (info.params, info.ctors.len());
        let mut by_ctor: Vec<Option<usize>> = vec![None; nc];
        for (idx, arm) in arms.iter().enumerate() {
            let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是构造子", arm.ctor),
                ));
            };
            if cg != g {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是被析归纳类型的构造子", arm.ctor),
                ));
            }
            if by_ctor[ci as usize].replace(idx).is_some() {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」中构造子「{}」重复分支", arm.ctor),
                ));
            }
        }
        let mut minors: Vec<Option<T>> = vec![None; nc];
        let mut ast_arms = Vec::with_capacity(arms.len());
        for (ci, maybe_idx) in by_ctor.iter().enumerate() {
            let Some(orig_idx) = maybe_idx else {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」缺少第 {} 个构造子分支", ci),
                ));
            };
            let arm = &arms[*orig_idx];
            let cs = &info.ctors[ci];
            let vars = sc.vars(&arm.binders);
            let doms = self.push_match_arm_binders(sc, g, ci as u16, &ls, &params_tm, m_tm, cs, p, &vars, pos)?;
            let res = self.lower_term(univs, self_ind, sc, &arm.body, pos);
            sc.pop(doms.len());
            let (ba, bt) = res?;
            minors[ci] = Some(wrap_lam(&doms, bt));
            ast_arms.push(Arm {
                ctor: arm.ctor.clone(),
                binders: vars,
                body: ba,
            });
        }
        let mut all = params_tm;
        all.push(m_tm.clone());
        for m in minors {
            all.push(m.unwrap());
        }
        all.extend(idx_tm);
        all.push(s_tm.clone());
        Ok((ast_arms, apps(mk(Tm::Rec(g, rec_ls)), &all)))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_ast(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        s_tm: &T,
        m_tm: &T,
        arms: &[Arm],
        pos: usize,
    ) -> R<T> {
        let (g, ls, info, params_tm, idx_tm, rec_ls) = self.prepare_match(sc, s_tm, m_tm, pos)?;
        let (p, nc) = (info.params, info.ctors.len());
        let mut by_ctor: Vec<Option<&Arm>> = vec![None; nc];
        for arm in arms {
            let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是构造子", arm.ctor),
                ));
            };
            if cg != g {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是被析归纳类型的构造子", arm.ctor),
                ));
            }
            if by_ctor[ci as usize].replace(arm).is_some() {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」中构造子「{}」重复分支", arm.ctor),
                ));
            }
        }
        let mut minors = Vec::with_capacity(nc);
        for (ci, arm_opt) in by_ctor.iter().enumerate() {
            let arm = arm_opt.ok_or_else(|| {
                GeneralError::new("E-GEN-MATCH", pos, format!("「析」缺少第 {} 个构造子分支", ci))
            })?;
            let cs = &info.ctors[ci];
            let doms = self.push_match_arm_binders(sc, g, ci as u16, &ls, &params_tm, m_tm, cs, p, &arm.binders, pos)?;
            let res = self.ast_to_tm(univs, self_ind, sc, &arm.body);
            sc.pop(doms.len());
            let bt = res?;
            minors.push(wrap_lam(&doms, bt));
        }
        let mut all = params_tm;
        all.push(m_tm.clone());
        all.extend(minors);
        all.extend(idx_tm);
        all.push(s_tm.clone());
        Ok(apps(mk(Tm::Rec(g, rec_ls)), &all))
    }

    pub(super) fn prepare_match(
        &mut self,
        sc: &mut LowerScope,
        s_tm: &T,
        m_tm: &T,
        pos: usize,
    ) -> R<(GRef, Rc<[Level]>, Rc<crate::engine::IndSem>, Vec<T>, Vec<T>, Rc<[Level]>)> {
        let sty = self
            .sem
            .infer(&mut sc.ctx, s_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let w = self
            .sem
            .whnf(&sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (h, sargs) = spine(&w);
        let Tm::Const(g, ls) = &*h else {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
        };
        let (g, ls) = (*g, ls.clone());
        let info = self
            .sem
            .ind(g)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (p, m) = (info.params, info.indices);
        if sargs.len() != p + m {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象类型未完全应用"));
        }
        let params_tm = sargs[..p].to_vec();
        let idx_tm = sargs[p..].to_vec();

        // Infer motive sort level: `Π indices, Π major, Sort lvl`.
        let mty = self
            .sem
            .infer(&mut sc.ctx, m_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let base = sc.ctx.len();
        let mut t = mty;
        let mut ok = true;
        for _ in 0..=m {
            let mw = self
                .sem
                .whnf(&sc.ctx, &t)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            match &*mw {
                Tm::Pi(a, b) => {
                    sc.ctx.push(Entry { ty: a.clone(), val: None });
                    t = b.clone();
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        let lvl_res = if ok { self.sem.whnf(&sc.ctx, &t) } else { Ok(t) };
        sc.ctx.truncate(base);
        let lvl_tm = lvl_res.map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let lvl = match (ok, &*lvl_tm) {
            (true, Tm::Sort(l)) => l.clone(),
            _ => {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    "析之「归」(motive) 须为从索引及被析项映向某个界/理境的函数",
                ));
            }
        };
        let rec_ls: Rc<[Level]> = if info.large {
            let mut v = vec![lvl];
            v.extend(ls.iter().cloned());
            v.into()
        } else {
            ls.clone()
        };
        Ok((g, ls, info, params_tm, idx_tm, rec_ls))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_match_arm_binders(
        &mut self,
        sc: &mut LowerScope,
        g: GRef,
        ci: u16,
        ls: &[Level],
        params_tm: &[T],
        m_tm: &T,
        cs: &crate::engine::CtorSem,
        p: usize,
        binders: &[String],
        pos: usize,
    ) -> R<Vec<T>> {
        let nf = cs.fields;
        let nr = cs.rec.len();
        if binders.len() != nf + nr {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!(
                    "「析」分支绑定了 {} 个名字，实际需要 {} 个字段与 {} 个归纳假设",
                    binders.len(),
                    nf,
                    nr
                ),
            ));
        }
        let mut cur = self
            .sem
            .ctor_type(g, ci, ls)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        for pa in params_tm {
            let cw = self
                .sem
                .whnf(&sc.ctx, &cur)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let Tm::Pi(_, b) = &*cw else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "构造子参数缺失"));
            };
            cur = crate::tm::inst(b, pa, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        }
        let mut doms = Vec::with_capacity(nf + nr);
        for f in 0..nf {
            let cw = self
                .sem
                .whnf(&sc.ctx, &cur)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let Tm::Pi(a, b) = &*cw else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "构造子字段缺失"));
            };
            doms.push(a.clone());
            sc.enter(&binders[f], a.clone(), None);
            cur = b.clone();
        }
        for (r, &(j, k)) in cs.rec.iter().enumerate() {
            let lift = (nf - j + r) as u32;
            let fty = shift(&doms[j], lift, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let (bdoms, idx) = self
                .sem
                .field_telescope(&mut sc.ctx, &fty, k, p)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let k32 = k as u32;
            let mut target = shift(m_tm, (nf + r) as u32 + k32, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            target = apps(target, &idx);
            let mut fb = mk(Tm::Var((nf - 1 - j + r) as u32 + k32));
            for b in 0..k32 {
                fb = app(fb, mk(Tm::Var(k32 - 1 - b)));
            }
            let ih = wrap_pi(&bdoms, app(target, fb));
            doms.push(ih.clone());
            sc.enter(&binders[nf + r], ih, None);
        }
        Ok(doms)
    }
}
