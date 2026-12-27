//! Bidirectional / meta-assisted elaboration core on [`Lowerer`]:
//! metavariable inference, WHNF reduction, sort propagation, and implicit
//! argument application (`省型` / `省阶` / `省境`).

use super::*;

impl<'v> Lowerer<'v> {
    // ------------------------------------------------------------ Bidirectional / meta-assisted elaboration

    /// Lowering tries some comparisons only to learn more and goes on when they fail. If the
    /// budget is spent, one of them may have failed for that reason alone, so nothing is accepted.
    pub(super) fn finished(&self, pos: usize) -> R<()> {
        if self.sem.exhausted() {
            return Err(GeneralError::new("E-GEN-ELAB", pos, STEPS_SPENT));
        }
        Ok(())
    }

    /// Returns `true` when `t` (or any subterm) requires the `MetaCtx`-backed
    /// bidirectional elaborator. Keeping explicit legacy `.gwen` terms on
    /// `lower_term` guarantees 100% bit-identical output for all 19 existing files.
    pub(super) fn term_uses_bidir(&mut self, sc: &LowerScope, t: &GenTerm) -> bool {
        match t {
            GenTerm::Hole
            | GenTerm::Omitted
            | GenTerm::Construct(_)
            | GenTerm::Refl
            | GenTerm::Rewrite { .. }
            | GenTerm::RewriteChain { .. } => true,
            GenTerm::Ident(_) | GenTerm::Word(_) => {
                let Some((name, None)) = sc.word(t) else {
                    return false;
                };
                if let Some(tg) = self.resolve(name) {
                    return self.resolve_implicit_mask(name, tg).is_some();
                }
                false
            }
            GenTerm::Inst { name, levels } => {
                if levels.is_empty() {
                    if let Some(tg) = self.resolve(name) {
                        return self.target_univ_count(tg).unwrap_or(0) > 0;
                    }
                }
                false
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                binders
                    .iter()
                    .any(|b| b.implicit || b.ty.is_omitted() || self.term_uses_bidir(sc, &b.ty))
                    || self.term_uses_bidir(sc, body)
            }
            GenTerm::Arrow { doms, cod } => {
                doms.iter().any(|d| self.term_uses_bidir(sc, d)) || self.term_uses_bidir(sc, cod)
            }
            GenTerm::App { head, args } => {
                if let Some((name, None)) = sc.word(head) {
                    if let Some(tg) = self.resolve(name) {
                        if self.resolve_implicit_mask(name, tg).is_some() {
                            return true;
                        }
                        // Only treat bare universe-polymorphic heads as bidir when
                        // NOT intercepted by the legacy `eq_sugar_target` fast path.
                        let is_eq_sugar = matches!(
                            (name, args.len()),
                            ("同反", 1) | ("同对", 1) | ("同传", 2) | ("同映", 2) | ("同延", 3)
                        ) && self
                            .eq_sugar_target(name, if name == "同映" { 2 } else { 1 })
                            .is_some();
                        let is_variadic_eq_sugar = matches!(name, "同传" | "同映")
                            && args.len() >= 3
                            && self
                                .eq_sugar_target(name, if name == "同映" { 2 } else { 1 })
                                .is_some();
                        if is_variadic_eq_sugar || (!is_eq_sugar && self.target_univ_count(tg).unwrap_or(0) > 0) {
                            return true;
                        }
                    }
                }
                self.term_uses_bidir(sc, head) || args.iter().any(|a| self.term_uses_bidir(sc, a))
            }
            GenTerm::Let { ty, val, body, .. } => {
                self.term_uses_bidir(sc, ty)
                    || self.term_uses_bidir(sc, val)
                    || self.term_uses_bidir(sc, body)
            }
            GenTerm::Fix { ty, body, .. } => {
                self.term_uses_bidir(sc, ty) || self.term_uses_bidir(sc, body)
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                motive.is_omitted()
                    || arms.iter().any(|a| !a.pats.is_empty())
                    || self.term_uses_bidir(sc, scrutinee)
                    || self.term_uses_bidir(sc, motive)
                    || arms.iter().any(|a| self.term_uses_bidir(sc, &a.body))
            }
            GenTerm::EqChain { start, steps } => {
                self.term_uses_bidir(sc, start)
                    || steps.iter().any(|st| {
                        self.term_uses_bidir(sc, &st.rhs)
                            || match &st.justification {
                                EqJustification::DefEq
                                | EqJustification::SymProof(_)
                                | EqJustification::Rewrite { .. }
                                | EqJustification::RewriteChain(_) => true,
                                EqJustification::Proof(pf) => self.term_uses_bidir(sc, pf),
                            }
                    })
            }
            GenTerm::RuleCall { rule, args } => {
                self.rules
                    .get(rule)
                    .and_then(|d| d.body.as_ref())
                    .is_some_and(|b| self.term_uses_bidir(sc, b))
                    || args.iter().any(|a| self.term_uses_bidir(sc, a))
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                binders.len() != 2
                    || self.term_uses_bidir(sc, scrutinee)
                    || self.term_uses_bidir(sc, body)
            }
            GenTerm::InferType(e) | GenTerm::InferCtx(e) | GenTerm::InBlank { said: e, .. }
            | GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } | GenTerm::Change { body: e, .. } => {
                self.term_uses_bidir(sc, e)
            }
            GenTerm::Prop | GenTerm::Slot(_) => false,
            GenTerm::Type(l) | GenTerm::Sort(l) => l.contains_omitted(),
        }
    }

    pub(super) fn resolve_implicit_mask(&self, name: &str, tg: LocalTarget) -> Option<Vec<bool>> {
        if let Some(m) = self.implicits.get(name) {
            return Some(m.clone());
        }
        if let LocalTarget::Ctor(g, _) = tg {
            let parent_name = match g {
                GRef::Local(i) => self.local_items.get(i as usize).map(|n| n.name.zh.as_str()),
                GRef::Ext(f, i) => self.table.item_names(f, ItemIdx(i)).map(|n| n.name.zh.as_str()),
            }?;
            if let Some(m) = self.implicits.get(parent_name) {
                return Some(m.clone());
            }
        }
        None
    }

    pub(super) fn target_univ_count(&mut self, tg: LocalTarget) -> R<usize> {
        match tg {
            LocalTarget::Item(g) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", 0, e))?
                .univ),
            LocalTarget::Ctor(g, _) => Ok(self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", 0, e))?
                .univ),
            LocalTarget::Rec(g) => Ok(self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", 0, e))?
                .rec_levels()),
        }
    }

    pub(super) fn target_sig_utm(&mut self, tg: LocalTarget, ls: &[ULevel], pos: usize) -> R<UTm> {
        let (raw_sig, self_ref) = match tg {
            LocalTarget::Item(g) => (
                self.sem
                    .item(g)
                    .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                    .sig
                    .clone(),
                None,
            ),
            LocalTarget::Ctor(g, ci) => {
                let ind = self
                    .sem
                    .ind(g)
                    .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?;
                let ct = ind
                    .ctor_tys
                    .get(ci as usize)
                    .ok_or_else(|| GeneralError::new("E-GEN-ELAB", pos, "构造子索引越界"))?
                    .clone();
                (ct, Some(g))
            }
            LocalTarget::Rec(_) => {
                return Err(GeneralError::new("E-GEN-ELAB", pos, "不可推断未应用归算子签名"));
            }
        };
        subst_univ_self_utm(&UTm::from_tm(&raw_sig), ls, self_ref, 0, self.sem.steps())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))
    }

    pub(super) fn eq_combinators(&self, pos: usize) -> R<EqCombinators> {
        let req = |name: &str| -> R<GRef> {
            match self.resolve(name) {
                Some(LocalTarget::Item(g)) => Ok(g),
                _ => Err(GeneralError::new(
                    "E-GEN-EQSUGAR",
                    pos,
                    format!("需要基础等式项「{name}」在作用域内"),
                )),
            }
        };
        let eq = req("同")?;
        Ok(EqCombinators {
            eq,
            eq_symm: req("同对")?,
            eq_trans: req("同传")?,
            eq_cong: req("同映")?,
            eq_subst: req("同延")?,
        })
    }

    pub(super) fn whnf_utm(&mut self, mctx: &MetaCtx, sc: &LowerScope, t: &UTm, pos: usize) -> R<UTm> {
        let mut cur = mctx
            .zonk_utm_at(t, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        for _ in 0..super::unify::MAX_UNIFY_UNFOLD_STEPS {
            match super::unify::whnf_step_utm(&mut self.sem, &sc.ctx, &cur)
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?
            {
                Some(next) => {
                    cur = mctx
                        .zonk_utm_at(&next, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                }
                None => return Ok(cur),
            }
        }
        Ok(cur)
    }

    pub(super) fn sort_of_utm(&mut self, mctx: &mut MetaCtx, sc: &mut LowerScope, t: &UTm, pos: usize) -> R<ULevel> {
        let ty = self.infer_utm(mctx, sc, t, pos)?;
        let w = self.whnf_utm(mctx, sc, &ty, pos)?;
        match w {
            UTm::Sort(l) => Ok(l),
            UTm::Meta(m, args) if args.is_empty() => {
                let u = mctx.fresh_level_meta();
                mctx.unify_tm(&mut self.sem, &sc.ctx, &UTm::Meta(m, vec![]), &UTm::Sort(ULevel::Meta(u)))
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(ULevel::Meta(u))
            }
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, "期望类型（Sort）")),
        }
    }

    /// Trusting `UTm` type inferencer that preserves unsolved term/level metas.
    pub(super) fn infer_utm(&mut self, mctx: &mut MetaCtx, sc: &mut LowerScope, t: &UTm, pos: usize) -> R<UTm> {
        let z = mctx
            .zonk_utm_at(t, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        match &z {
            UTm::Sort(l) => Ok(UTm::Sort(ULevel::succ(l.clone()))),
            UTm::Var(i) => {
                let idx = sc
                    .utys
                    .len()
                    .checked_sub(*i as usize + 1)
                    .ok_or_else(|| GeneralError::new("E-GEN-UNBOUND", pos, "变量索引越界"))?;
                let shifted = sc.utys[idx]
                    .shift(*i + 1, 0, 0)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                mctx.zonk_utm_at(&shifted, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            UTm::Const(g, ls) => self.target_sig_utm(LocalTarget::Item(*g), ls, pos),
            UTm::Ctor(g, c, ls) => self.target_sig_utm(LocalTarget::Ctor(*g, *c), ls, pos),
            UTm::Rec(..) => Err(GeneralError::new("E-GEN-ELAB", pos, "不可推断未应用归算子类型")),
            UTm::SelfInd => Err(GeneralError::new("E-GEN-ELAB", pos, "正在声明的归纳类型尚无独立类型")),
            UTm::Meta(m, _) => {
                let Some(mty) = mctx.term_meta_ty(*m).cloned() else {
                    return Err(GeneralError::new("E-GEN-ELAB", pos, format!("未知元变量 ?{}", m.0)));
                };
                let mlen = mctx.term_meta_ctx_len(*m).unwrap_or(0);
                let delta = sc.ctx.len().saturating_sub(mlen) as u32;
                let lifted = mty.shift(delta, 0, 0).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                mctx.zonk_utm_at(&lifted, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            UTm::Pi(a, b) => {
                let la = self.sort_of_utm(mctx, sc, a, pos)?;
                sc.push_u("", (**a).clone());
                let lb = self.sort_of_utm(mctx, sc, b, pos);
                sc.pop(1);
                Ok(UTm::Sort(ULevel::imax(la, lb?).normalize()))
            }
            UTm::Lam(a, b) => {
                sc.push_u("", (**a).clone());
                let tb = self.infer_utm(mctx, sc, b, pos);
                sc.pop(1);
                Ok(UTm::Pi(a.clone(), Box::new(tb?)))
            }
            UTm::Let(a, v, b) => {
                sc.push_let_u("", (**a).clone(), (**v).clone());
                let tb = self.infer_utm(mctx, sc, b, pos);
                sc.pop(1);
                tb?.inst(v).map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            UTm::Fix(a, _) => Ok((**a).clone()),
            UTm::App(..) => {
                let (h, args) = z.spine();
                let (mut ty, rest) = match &h {
                    UTm::Rec(g, _) => {
                        let info = self
                            .sem
                            .ind(*g)
                            .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?;
                        let (p, c, m) = (info.params, info.ctors.len(), info.indices);
                        let major = p + 1 + c + m;
                        if args.len() <= major {
                            return Err(GeneralError::new("E-GEN-ELAB", pos, "不可推断未完全应用的归算子"));
                        }
                        let mut r = args[p].clone();
                        for a in &args[p + 1 + c..=major] {
                            r = UTm::app(r, a.clone());
                        }
                        (r, &args[major + 1..])
                    }
                    _ => (self.infer_utm(mctx, sc, &h, pos)?, &args[..]),
                };
                for a in rest {
                    let w = self.whnf_utm(mctx, sc, &ty, pos)?;
                    let UTm::Pi(_, cod) = w else {
                        return Err(GeneralError::new("E-GEN-ELAB", pos, "应用了非函数项"));
                    };
                    ty = cod.inst(a).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                }
                Ok(ty)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_term_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &GenTerm,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        match t {
            GenTerm::Prop => Ok(UTm::Sort(ULevel::Zero)),
            GenTerm::Type(l) => {
                let (_, lv) = self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?;
                Ok(UTm::Sort(ULevel::succ(lv)))
            }
            GenTerm::Sort(l) => {
                let (_, lv) = self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?;
                Ok(UTm::Sort(lv))
            }
            GenTerm::Slot(s) => Err(GeneralError::new(
                "E-GEN-SYNTAX",
                pos,
                format!("未展开的占位符〔{s}〕"),
            )),
            GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => self.lower_term_bidir(mctx, univs, self_ind, sc, e, expected, pos),
            GenTerm::Change { what, .. } => Err(not_stated(what, pos)),
            GenTerm::Hole | GenTerm::Omitted => {
                let exp_ty = match expected {
                    Some(e) => e.clone(),
                    None => {
                        let u = mctx.fresh_level_meta();
                        let tm = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                        UTm::Meta(tm, vec![])
                    }
                };
                let m = mctx.fresh_term_meta(sc.ctx.len(), exp_ty);
                if matches!(t, GenTerm::Hole) {
                    mctx.hide_from(m, &sc.unseen);
                }
                Ok(UTm::Meta(m, vec![]))
            }
            GenTerm::Ident(name) | GenTerm::Word(name) => {
                if let Some((_, Some(i))) = sc.word(t) {
                    if let Some(mask) = sc.local_implicit_mask(i) {
                        if let Some(exp_u) = expected {
                            // Never mis-insert `?m` if caller already expects the polymorphic `Pi` itself!
                            if let Ok(raw_ty) = self.infer_utm(mctx, sc, &UTm::Var(i), pos) {
                                let mut probe = mctx.clone();
                                if probe.unify_tm(&mut self.sem, &sc.ctx, &raw_ty, exp_u).is_ok() {
                                    *mctx = probe;
                                    self.propagate_meta_sorts(mctx, sc);
                                    return Ok(UTm::Var(i));
                                }
                            }
                            return self.apply_local_implicit_bidir(
                                mctx, univs, self_ind, sc, name, UTm::Var(i), &mask, &[], Some(exp_u), pos,
                            );
                        }
                    }
                    return Ok(UTm::Var(i));
                }
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(UTm::SelfInd);
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{name}」")));
                };
                self.apply_head_bidir(mctx, univs, self_ind, sc, name, tg, None, &[], expected, pos)
            }
            GenTerm::Inst { name, levels } => {
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(UTm::SelfInd);
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{name}」")));
                };
                let explicit_ls = if levels.is_empty() {
                    let want = self.target_univ_count(tg)?;
                    let ls: Vec<ULevel> = (0..want).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect();
                    Some(ls)
                } else {
                    let mut out = Vec::with_capacity(levels.len());
                    for l in levels {
                        out.push(self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?.1);
                    }
                    Some(out)
                };
                // `@name` explicitly disables implicit insertion!
                self.apply_head_explicit_bidir(mctx, univs, self_ind, sc, name, tg, explicit_ls, &[], expected, pos)
            }
            GenTerm::Arrow { doms, cod } => {
                let mut u_doms = Vec::with_capacity(doms.len());
                for dm in doms {
                    let dt = self.lower_term_bidir(mctx, univs, self_ind, sc, dm, None, pos)?;
                    sc.push_u("", dt.clone());
                    u_doms.push(dt);
                }
                let cod_exp = expected.and_then(|e| {
                    let w = self.whnf_utm(mctx, sc, e, pos).ok()?;
                    matches!(w, UTm::Sort(ULevel::Zero)).then_some(UTm::Sort(ULevel::Zero))
                });
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, cod, cod_exp.as_ref(), pos);
                sc.pop(u_doms.len());
                Ok(wrap_pi_u(&u_doms, res?))
            }
            GenTerm::Forall { binders, body } => {
                let mut u_doms = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = if b.ty.is_omitted() {
                        let u = mctx.fresh_level_meta();
                        let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                        UTm::Meta(m, vec![])
                    } else {
                        self.lower_term_bidir(mctx, univs, self_ind, sc, &b.ty, None, pos)?
                    };
                    sc.push_u_with_implicits(&b.name, dt.clone(), LowerScope::leading_implicit_mask(&b.ty));
                    u_doms.push(dt);
                }
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos);
                sc.pop(u_doms.len());
                Ok(wrap_pi_u(&u_doms, res?))
            }
            GenTerm::Fun { binders, body } => {
                let mut u_doms = Vec::with_capacity(binders.len());
                let mut cur_exp = expected.cloned();
                for b in binders {
                    let exp_pi = match &cur_exp {
                        Some(e) => match self.whnf_utm(mctx, sc, e, pos) {
                            Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                            _ => None,
                        },
                        None => None,
                    };
                    let dt = if b.ty.is_omitted() {
                        if let Some((ref dom, _)) = exp_pi {
                            dom.clone()
                        } else {
                            let u = mctx.fresh_level_meta();
                            let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                            UTm::Meta(m, vec![])
                        }
                    } else {
                        let explicit_d = self.lower_term_bidir(mctx, univs, self_ind, sc, &b.ty, None, pos)?;
                        if let Some((ref dom, _)) = exp_pi {
                            let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &explicit_d, dom);
                        }
                        explicit_d
                    };
                    cur_exp = exp_pi.map(|(_, cod)| cod);
                    sc.push_u_with_implicits(&b.name, dt.clone(), LowerScope::leading_implicit_mask(&b.ty));
                    u_doms.push(dt);
                }
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, cur_exp.as_ref(), pos);
                sc.pop(u_doms.len());
                Ok(wrap_lam_u(&u_doms, res?))
            }
            GenTerm::App { head, args } => {
                if let Some((name, Some(i))) = sc.word(head) {
                    if let Some(mask) = sc.local_implicit_mask(i) {
                        return self.apply_local_implicit_bidir(
                            mctx, univs, self_ind, sc, name, UTm::Var(i), &mask, args, expected, pos,
                        );
                    }
                }
                if let Some((name, None)) = sc.word(head) {
                    if let Some(eq_u) =
                        self.try_lower_eq_sugar_bidir(mctx, univs, self_ind, sc, name, args, pos)?
                    {
                        return Ok(eq_u);
                    }
                    if let Some(tg) = self.resolve(name) {
                        return self.apply_head_bidir(
                            mctx, univs, self_ind, sc, name, tg, None, args, expected, pos,
                        );
                    }
                } else if let GenTerm::Inst { name, levels } = head.as_ref() {
                    if !self_ind.is_some_and(|s| s.is(name)) {
                        let Some(tg) = self.resolve(name) else {
                            return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{name}」")));
                        };
                        let explicit_ls = if levels.is_empty() {
                            let want = self.target_univ_count(tg)?;
                            Some((0..want).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect())
                        } else {
                            let mut out = Vec::with_capacity(levels.len());
                            for l in levels {
                                out.push(self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?.1);
                            }
                            Some(out)
                        };
                        return self.apply_head_explicit_bidir(
                            mctx, univs, self_ind, sc, name, tg, explicit_ls, args, expected, pos,
                        );
                    }
                }
                let mut f_u = self.lower_term_bidir(mctx, univs, self_ind, sc, head, None, pos)?;
                let mut f_ty = self.infer_utm(mctx, sc, &f_u, pos).ok();
                for a in args {
                    let dom_cod = match &f_ty {
                        Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                            Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                            Ok(UTm::Meta(m, margs)) if margs.is_empty() => {
                                let m_ctx_len = mctx.term_meta_ctx_len(m).unwrap_or(sc.ctx.len());
                                let delta = sc.ctx.len().saturating_sub(m_ctx_len) as u32;
                                let ud = mctx.fresh_level_meta();
                                let dm = mctx.fresh_term_meta(m_ctx_len, UTm::Sort(ULevel::Meta(ud)));
                                let dom_at_m = UTm::Meta(dm, vec![]);
                                let uc = mctx.fresh_level_meta();
                                let cm = mctx.fresh_term_meta(m_ctx_len + 1, UTm::Sort(ULevel::Meta(uc)));
                                let cod_at_m = UTm::Meta(cm, vec![]);
                                let pi_at_m = UTm::Pi(Box::new(dom_at_m.clone()), Box::new(cod_at_m.clone()));
                                if mctx.assign_term_meta(m, pi_at_m).is_ok() {
                                    let dom_here = dom_at_m.shift(delta, 0, 0).ok();
                                    let cod_here = cod_at_m.shift(delta, 1, 0).ok();
                                    dom_here.zip(cod_here)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        },
                        None => None,
                    };
                    let a_u = self.lower_term_bidir(
                        mctx,
                        univs,
                        self_ind,
                        sc,
                        a,
                        dom_cod.as_ref().map(|(d, _)| d),
                        pos,
                    )?;
                    if let Some((ref dom, _)) = dom_cod {
                        if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                            let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom);
                            self.propagate_meta_sorts(mctx, sc);
                        }
                    }
                    f_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
                    f_u = UTm::app(f_u, a_u);
                }
                if let (Some(exp_u), Some(ref ret_ty)) = (expected, &f_ty) {
                    let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u);
                    self.propagate_meta_sorts(mctx, sc);
                }
                Ok(f_u)
            }
            GenTerm::Let { name, ty, val, body, .. } if name.starts_with(ASK) => {
                let number = name[ASK.len()..].parse().expect("written by `carry.rs`");
                let like = self.lower_term_bidir(mctx, univs, self_ind, sc, ty, None, pos)?;
                let var = self.lower_term_bidir(mctx, univs, self_ind, sc, val, None, pos)?;
                let is = self.infer_utm(mctx, sc, &var, pos)?;
                let short_for = sc.names.iter().zip(&sc.ctx).filter(|(_, e)| e.val.is_some()).map(|(n, _)| n.clone()).collect();
                self.asked.push(Asked { number, names: sc.names.clone(), around: sc.utys.clone(), short_for, is, like });
                self.lower_term_bidir(mctx, univs, self_ind, sc, body, expected, pos)
            }
            GenTerm::Let { name, ty, val, body, .. } => {
                let ty_u = if ty.is_omitted() {
                    let u = mctx.fresh_level_meta();
                    let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                    UTm::Meta(m, vec![])
                } else {
                    self.lower_term_bidir(mctx, univs, self_ind, sc, ty, None, pos)?
                };
                let val_u = self.lower_term_bidir(mctx, univs, self_ind, sc, val, Some(&ty_u), pos)?;
                if ty_u.has_any_meta() {
                    if let Ok(vt) = self.infer_utm(mctx, sc, &val_u, pos) {
                        let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &vt, &ty_u);
                    }
                }
                let let_mask = LowerScope::leading_implicit_mask(ty).or_else(|| {
                    if let Some((_, Some(i))) = sc.word(val) {
                        sc.local_implicit_mask(i)
                    } else {
                        None
                    }
                });
                sc.push_let_u_with_implicits(name, ty_u.clone(), val_u.clone(), let_mask);
                let exp_shifted = expected.and_then(|e| e.shift(1, 0, 0).ok());
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, exp_shifted.as_ref(), pos);
                sc.pop(1);
                Ok(UTm::Let(Box::new(ty_u), Box::new(val_u), Box::new(res?)))
            }
            GenTerm::Fix { name, ty, body, .. } => {
                let ty_u = self.lower_term_bidir(mctx, univs, self_ind, sc, ty, None, pos)?;
                sc.push_u(name, ty_u.clone());
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos);
                sc.pop(1);
                Ok(UTm::Fix(Box::new(ty_u), Box::new(res?)))
            }
            GenTerm::Construct(elems) => {
                self.lower_construct_bidir(mctx, univs, self_ind, sc, elems, expected, pos)
            }
            GenTerm::Refl => {
                let exp_u = expected.ok_or_else(|| {
                    GeneralError::new("E-GEN-REFL", pos, "自反简写「展」需要期望的等式类型 `a = b`")
                })?;
                let eq_g = self.eq_combinators(pos)?.eq;
                let w = self.whnf_utm(mctx, sc, exp_u, pos)?;
                let (h, sp) = w.spine();
                let (u_lv, a_ty, lhs, rhs) = match (h, sp.as_slice()) {
                    (UTm::Const(g, ls), [a_ty, lhs, rhs]) if g == eq_g && ls.len() == 1 => {
                        (ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone())
                    }
                    _ => {
                        return Err(GeneralError::new(
                            "E-GEN-REFL",
                            pos,
                            "自反简写「展」仅适用于等式目标 `(@ 同 u) A a b`",
                        ));
                    }
                };
                mctx.unify_tm(&mut self.sem, &sc.ctx, &lhs, &rhs)
                    .map_err(|e| GeneralError::new("E-GEN-REFL", pos, format!("「展」两边不等: {}", e.msg)))?;
                Ok(UTm::apps(UTm::Ctor(eq_g, 0, vec![u_lv]), &[a_ty, lhs]))
            }
            GenTerm::Rewrite { eq, reverse, ctx, body } => {
                let exp_u = expected.ok_or_else(|| {
                    GeneralError::new(
                        "E-GEN-REWRITE",
                        pos,
                        "「换`/`逆换 ... 得 ...」需要期望目标类型",
                    )
                })?;
                let exp_tm = mctx
                    .zonk_tm_at(exp_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, eq, None, pos)?;
                let eq_tm = mctx
                    .zonk_tm_at(&eq_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let comb = self.eq_combinators(pos)?;
                let pred_tm = match ctx {
                    Some(c) => {
                        let zctx_hint = zonked_ctx(mctx, sc);
                        let pred_exp = eq_carrier_hint(&mut self.sem, &zctx_hint, comb.eq, &eq_tm).map(|car| {
                            UTm::Pi(Box::new(UTm::from_tm(&car)), Box::new(UTm::Sort(ULevel::Zero)))
                        });
                        let c_u = self.lower_term_bidir(
                            mctx,
                            univs,
                            self_ind,
                            sc,
                            c,
                            pred_exp.as_ref(),
                            pos,
                        )?;
                        Some(
                            mctx.zonk_tm_at(&c_u, sc.ctx.len())
                                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?,
                        )
                    }
                    None => None,
                };
                let body_u = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos)?;
                let body_tm = mctx
                    .zonk_tm_at(&body_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                self.propagate_meta_sorts(mctx, sc);
                let zctx = zonked_ctx(mctx, sc);
                let sol = match pred_tm {
                    Some(ref pred) => plan_contextual_transport(
                        &mut self.sem,
                        &zctx,
                        comb,
                        &exp_tm,
                        &body_tm,
                        &eq_tm,
                        pred,
                        *reverse,
                    ),
                    None => plan_transport(
                        &mut self.sem,
                        &zctx,
                        comb,
                        &exp_tm,
                        &body_tm,
                        &eq_tm,
                        *reverse,
                    ),
                }
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(UTm::from_tm(&sol.proof_tm))
            }
            GenTerm::RewriteChain { steps, body } => {
                let exp_u = expected.ok_or_else(|| {
                    GeneralError::new(
                        "E-GEN-REWRITE",
                        pos,
                        "「换 [...] 得 ...」需要期望目标类型",
                    )
                })?;
                let exp_tm = mctx
                    .zonk_tm_at(exp_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let comb = self.eq_combinators(pos)?;
                let mut lowered_items = Vec::with_capacity(steps.len());
                for item in steps {
                    let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &item.eq, None, pos)?;
                    let eq_tm = mctx
                        .zonk_tm_at(&eq_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let pred_tm = match &item.ctx {
                        Some(c) => {
                            let zctx_hint = zonked_ctx(mctx, sc);
                            let pred_exp = eq_carrier_hint(&mut self.sem, &zctx_hint, comb.eq, &eq_tm).map(|car| {
                                UTm::Pi(Box::new(UTm::from_tm(&car)), Box::new(UTm::Sort(ULevel::Zero)))
                            });
                            let c_u = self.lower_term_bidir(
                                mctx,
                                univs,
                                self_ind,
                                sc,
                                c,
                                pred_exp.as_ref(),
                                pos,
                            )?;
                            Some(
                                mctx.zonk_tm_at(&c_u, sc.ctx.len())
                                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?,
                            )
                        }
                        None => None,
                    };
                    lowered_items.push((eq_tm, item.reverse, pred_tm));
                }
                let body_u = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos)?;
                let body_tm = mctx
                    .zonk_tm_at(&body_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                self.propagate_meta_sorts(mctx, sc);
                let zctx = zonked_ctx(mctx, sc);
                let sol = plan_transport_chain(
                    &mut self.sem,
                    &zctx,
                    comb,
                    &exp_tm,
                    &body_tm,
                    &lowered_items,
                )
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(UTm::from_tm(&sol.proof_tm))
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                self.lower_match_bidir(mctx, univs, self_ind, sc, scrutinee, motive, arms, expected, pos)
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                self.lower_unpack_bidir(mctx, univs, self_ind, sc, scrutinee, binders, body, expected, pos)
            }
            GenTerm::EqChain { start, steps } => {
                self.lower_eq_chain_bidir(mctx, univs, self_ind, sc, start, steps, pos)
            }
            GenTerm::InBlank { hidden, said } => {
                let before = sc.step_out_offsets(hidden);
                let r = self.lower_term_bidir(mctx, univs, self_ind, sc, said, expected, pos);
                sc.unseen = before;
                r
            }
            GenTerm::InferType(e) => {
                let u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                self.infer_utm(mctx, sc, &u, pos)
            }
            GenTerm::InferCtx(ty_expr) => {
                let want_u = self.lower_term_bidir(mctx, univs, self_ind, sc, ty_expr, None, pos)?;
                let mut matches = Vec::new();
                for i in sc.in_sight() {
                    let at = sc.names.len() - 1 - i as usize;
                    let lifted = sc.utys[at]
                        .shift(i + 1, 0, 0)
                        .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?;
                    // A variable whose type is not worked out yet may turn out to fit.
                    if fits(mctx.clone().unify_tm(&mut self.sem, &sc.ctx, &lifted, &want_u))
                        .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?
                    {
                        matches.push((said(&sc.names[at]), i));
                    }
                }
                match matches.len() {
                    1 => Ok(UTm::Var(matches[0].1)),
                    0 => Err(GeneralError::new("E-GEN-OMIT", pos, "省境：上下文中无此类型的绑定变量")),
                    _ => Err(GeneralError::new(
                        "E-GEN-AMBIGUOUS",
                        pos,
                        format!(
                            "规则 A1 拒收省境歧义：上下文中有多个匹配该类型的变量（{} 与 {}）",
                            matches[0].0, matches[1].0
                        ),
                    )),
                }
            }
            GenTerm::RuleCall { rule, args } => {
                let Some(def) = self.rules.get(rule) else {
                    return Err(GeneralError::new("E-GEN-RULE", pos, format!("未知推法「{rule}」")));
                };
                if let Some(body) = &def.body {
                    if args.len() != def.params.len() {
                        return Err(GeneralError::new(
                            "E-GEN-RULE",
                            pos,
                            format!("推法「{rule}」需要 {} 个实参，实给 {} 个", def.params.len(), args.len()),
                        ));
                    }
                    let mut env = BTreeMap::new();
                    for (p, a) in def.params.iter().zip(args) {
                        env.insert(p.clone(), a.clone());
                    }
                    let expanded = instantiate_template(body, &env);
                    self.lower_term_bidir(mctx, univs, self_ind, sc, &expanded, expected, pos)
                } else {
                    let head = GenTerm::Word(def.theorem.clone());
                    let call = if args.is_empty() {
                        head
                    } else {
                        GenTerm::App { head: Box::new(head), args: args.clone() }
                    };
                    self.lower_term_bidir(mctx, univs, self_ind, sc, &call, expected, pos)
                }
            }
        }
    }


    pub(super) fn lower_level_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        l: &GenLevel,
        pos: usize,
    ) -> R<(LevelAst, ULevel)> {
        match l {
            GenLevel::Concrete(ast) => {
                let lv = self.eval_level_ast(univs, ast, pos)?;
                Ok((ast.clone(), ULevel::from_level(&lv)))
            }
            GenLevel::Succ(a) => {
                let (aa, al) = self.lower_level_bidir(mctx, univs, self_ind, sc, a, pos)?;
                Ok((LevelAst::Succ(Box::new(aa)), ULevel::succ(al)))
            }
            GenLevel::Max(a, b) => {
                let (aa, al) = self.lower_level_bidir(mctx, univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level_bidir(mctx, univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::Max(Box::new(aa), Box::new(ba)), ULevel::max(al, bl)))
            }
            GenLevel::IMax(a, b) => {
                let (aa, al) = self.lower_level_bidir(mctx, univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level_bidir(mctx, univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::IMax(Box::new(aa), Box::new(ba)), ULevel::imax(al, bl)))
            }
            GenLevel::InferOf(e) => {
                let u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                let ty = self.infer_utm(mctx, sc, &u, pos)?;
                let lv = self.sort_of_utm(mctx, sc, &ty, pos)?;
                let ast = lv
                    .to_level()
                    .ok()
                    .and_then(|cl| level_to_ast(&cl, univs).ok())
                    .unwrap_or(LevelAst::Zero);
                Ok((ast, lv))
            }
            GenLevel::InferSortOf(e) => {
                let u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                let lv = self.sort_of_utm(mctx, sc, &u, pos)?;
                let ast = lv
                    .to_level()
                    .ok()
                    .and_then(|cl| level_to_ast(&cl, univs).ok())
                    .unwrap_or(LevelAst::Zero);
                Ok((ast, lv))
            }
            GenLevel::Omitted => {
                let m = mctx.fresh_level_meta();
                Ok((LevelAst::Zero, ULevel::Meta(m)))
            }
        }
    }

    /// After term metas are assigned, propagate their inferred sorts back into
    /// any `LevelMeta`s inside each solved term meta's expected type (so e.g.
    /// solving `?X := X` inside `?X → ?X` automatically solves `?u` in `?X : Type ?u`).
    pub(super) fn propagate_meta_sorts(&mut self, mctx: &mut MetaCtx, sc: &LowerScope) {
        for _ in 0..8 {
            let mut progressed = false;
            let count = mctx.term_meta_count();
            for id in 0..count {
                let m = super::unify::TermMeta(id as u32);
                let Some(mty) = mctx.term_meta_ty(m).cloned() else {
                    continue;
                };
                let mlen = mctx.term_meta_ctx_len(m).unwrap_or(0);
                if mlen > sc.ctx.len() {
                    continue;
                }
                let Ok(z_mty) = mctx.zonk_utm_at(&mty, mlen) else {
                    continue;
                };
                let mut tms = BTreeSet::new();
                let mut lms = BTreeSet::new();
                z_mty.collect_metas(&mut tms, &mut lms);
                if lms.is_empty() {
                    continue;
                }
                let Ok(sol) = mctx.zonk_utm_at(&UTm::Meta(m, vec![]), mlen) else {
                    continue;
                };
                if matches!(sol, UTm::Meta(..)) {
                    continue;
                }
                let mut sub_sc = LowerScope {
                    names: sc.names[..mlen].to_vec(),
                    ctx: sc.ctx[..mlen].to_vec(),
                    utys: sc.utys[..mlen].to_vec(),
                    local_implicits: sc.local_implicits[..mlen].to_vec(),
                    unseen: BTreeSet::new(),
                };
                if let Ok(sol_ty) = self.infer_utm(mctx, &mut sub_sc, &sol, 0) {
                    if mctx.unify_tm(&mut self.sem, &sub_sc.ctx, &z_mty, &sol_ty).is_ok() {
                        if let Ok(after) = mctx.zonk_utm_at(&mty, mlen) {
                            let mut t2 = BTreeSet::new();
                            let mut l2 = BTreeSet::new();
                            after.collect_metas(&mut t2, &mut l2);
                            if l2.len() < lms.len() {
                                progressed = true;
                            }
                        }
                    }
                }
            }
            if !progressed {
                break;
            }
        }
    }

    pub(super) fn build_head_utm(tg: LocalTarget, ls: Vec<ULevel>) -> UTm {
        match tg {
            LocalTarget::Item(g) => UTm::Const(g, ls),
            LocalTarget::Ctor(g, c) => UTm::Ctor(g, c, ls),
            LocalTarget::Rec(g) => UTm::Rec(g, ls),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_head_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        tg: LocalTarget,
        explicit_ls: Option<Vec<ULevel>>,
        args: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let mask = self.resolve_implicit_mask(name, tg).unwrap_or_default();
        let want_u = self.target_univ_count(tg)?;
        let ls = match explicit_ls {
            Some(v) if v.len() == want_u => v,
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{name}」需要 {want_u} 个宇宙阶参数，实给 {} 个", v.len()),
                ));
            }
            None => (0..want_u).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect(),
        };
        let mut head_u = Self::build_head_utm(tg, ls.clone());
        let mut head_ty = if matches!(tg, LocalTarget::Rec(_)) {
            None
        } else {
            Some(self.target_sig_utm(tg, &ls, pos)?)
        };

        let mut arg_idx = 0usize;
        let mut param_idx = 0usize;
        let mut deferred: Vec<(UTm, UTm, super::unify::UnifyError)> = Vec::new();

        while arg_idx < args.len() || (param_idx < mask.len() && mask[param_idx]) {
            let is_imp = mask.get(param_idx).copied().unwrap_or(false);
            let dom_cod = match &head_ty {
                Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                    Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                    _ => None,
                },
                None => None,
            };
            if is_imp {
                let dom_ty = dom_cod.as_ref().map(|(d, _)| d.clone()).unwrap_or_else(|| {
                    let u = mctx.fresh_level_meta();
                    let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                    UTm::Meta(m, vec![])
                });
                let m = mctx.fresh_term_meta(sc.ctx.len(), dom_ty);
                mctx.set_term_meta_label(m, format!("「{name}」的第 {} 个隐式参数", param_idx + 1));
                let mu = UTm::Meta(m, vec![]);
                head_u = UTm::app(head_u, mu.clone());
                head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&mu).ok());
                param_idx += 1;
            } else {
                let a = &args[arg_idx];
                arg_idx += 1;
                param_idx += 1;
                let a_u = self.lower_term_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    a,
                    dom_cod.as_ref().map(|(d, _)| d),
                    pos,
                )?;
                if let Some((ref dom, _)) = dom_cod {
                    if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                        match mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom) {
                            Ok(()) => self.propagate_meta_sorts(mctx, sc),
                            Err(e) => deferred.push((aty, dom.clone(), e)),
                        }
                    }
                }
                head_u = UTm::app(head_u, a_u.clone());
                head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
            }
        }

        if let (Some(exp_u), Some(ref ret_ty)) = (expected, &head_ty) {
            match mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u) {
                Ok(()) => self.propagate_meta_sorts(mctx, sc),
                Err(e) => deferred.push((ret_ty.clone(), exp_u.clone(), e)),
            }
        }

        // Fixed-point replay of constraints that were initially non-pattern
        // (e.g. `?D ?g = D g`) once later arguments or the expected type pin
        // the head/index metavariables. `unify_tm` is transactional and Rule-A1 strict.
        while !deferred.is_empty() {
            let mut next = Vec::new();
            let mut progressed = false;
            for (lhs, rhs, _) in deferred {
                match mctx.unify_tm(&mut self.sem, &sc.ctx, &lhs, &rhs) {
                    Ok(()) => {
                        self.propagate_meta_sorts(mctx, sc);
                        progressed = true;
                    }
                    Err(e) => next.push((lhs, rhs, e)),
                }
            }
            if !progressed {
                deferred = next;
                break;
            }
            deferred = next;
        }
        Self::surface_hard_unify_errors(&deferred, pos)?;
        Ok(head_u)
    }

    /// Apply a local higher-order variable `head_u` carrying an implicit parameter mask `mask`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_local_implicit_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        mut head_u: UTm,
        mask: &[bool],
        args: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let mut head_ty = self.infer_utm(mctx, sc, &head_u, pos).ok();
        let mut arg_idx = 0usize;
        let mut param_idx = 0usize;
        let mut deferred: Vec<(UTm, UTm, super::unify::UnifyError)> = Vec::new();

        while arg_idx < args.len() || (param_idx < mask.len() && mask[param_idx]) {
            let is_imp = mask.get(param_idx).copied().unwrap_or(false);
            let dom_cod = match &head_ty {
                Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                    Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                    _ => None,
                },
                None => None,
            };
            if is_imp {
                let dom_ty = dom_cod.as_ref().map(|(d, _)| d.clone()).unwrap_or_else(|| {
                    let u = mctx.fresh_level_meta();
                    let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                    UTm::Meta(m, vec![])
                });
                let m = mctx.fresh_term_meta(sc.ctx.len(), dom_ty);
                mctx.set_term_meta_label(m, format!("局部高阶变量「{name}」的第 {} 个隐式参数", param_idx + 1));
                let mu = UTm::Meta(m, vec![]);
                head_u = UTm::app(head_u, mu.clone());
                head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&mu).ok());
                param_idx += 1;
            } else {
                let a = &args[arg_idx];
                arg_idx += 1;
                param_idx += 1;
                let a_u = self.lower_term_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    a,
                    dom_cod.as_ref().map(|(d, _)| d),
                    pos,
                )?;
                if let Some((ref dom, _)) = dom_cod {
                    if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                        match mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom) {
                            Ok(()) => self.propagate_meta_sorts(mctx, sc),
                            Err(e) => deferred.push((aty, dom.clone(), e)),
                        }
                    }
                }
                head_u = UTm::app(head_u, a_u.clone());
                head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
            }
        }

        if let (Some(exp_u), Some(ref ret_ty)) = (expected, &head_ty) {
            match mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u) {
                Ok(()) => self.propagate_meta_sorts(mctx, sc),
                Err(e) => deferred.push((ret_ty.clone(), exp_u.clone(), e)),
            }
        }

        while !deferred.is_empty() {
            let mut next = Vec::new();
            let mut progressed = false;
            for (lhs, rhs, _) in deferred {
                match mctx.unify_tm(&mut self.sem, &sc.ctx, &lhs, &rhs) {
                    Ok(()) => {
                        self.propagate_meta_sorts(mctx, sc);
                        progressed = true;
                    }
                    Err(e) => next.push((lhs, rhs, e)),
                }
            }
            if !progressed {
                deferred = next;
                break;
            }
            deferred = next;
        }
        Self::surface_hard_unify_errors(&deferred, pos)?;
        Ok(head_u)
    }

    /// Surface persistent hard unification errors (`E-GEN-AMBIGUOUS`, `E-GEN-OCCURS`,
    /// `E-GEN-SCOPE`) rather than silently swallowing them; ordinary `E-GEN-UNIFY`
    /// mismatches remain for `WenLiLaw` to report with full type diagnostics.
    fn surface_hard_unify_errors(
        deferred: &[(UTm, UTm, super::unify::UnifyError)],
        pos: usize,
    ) -> R<()> {
        if let Some((_, _, e)) = deferred.iter().find(|(_, _, e)| e.code == "E-GEN-AMBIGUOUS") {
            return Err(GeneralError::new(
                "E-GEN-AMBIGUOUS",
                pos,
                format!("规则 A1 拒收隐式参数歧义：{}", e.msg),
            ));
        }
        if let Some((_, _, e)) = deferred
            .iter()
            .find(|(_, _, e)| matches!(e.code, "E-GEN-OCCURS" | "E-GEN-SCOPE"))
        {
            return Err(GeneralError::new(e.code, pos, e.msg.clone()));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_head_explicit_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        tg: LocalTarget,
        explicit_ls: Option<Vec<ULevel>>,
        args: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let want_u = self.target_univ_count(tg)?;
        let ls = match explicit_ls {
            Some(v) if v.len() == want_u => v,
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{name}」需要 {want_u} 个宇宙阶参数，实给 {} 个", v.len()),
                ));
            }
            None => (0..want_u).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect(),
        };
        let mut head_u = Self::build_head_utm(tg, ls.clone());
        let mut head_ty = if matches!(tg, LocalTarget::Rec(_)) {
            None
        } else {
            Some(self.target_sig_utm(tg, &ls, pos)?)
        };
        for a in args {
            let dom_cod = match &head_ty {
                Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                    Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                    _ => None,
                },
                None => None,
            };
            let a_u = self.lower_term_bidir(
                mctx,
                univs,
                self_ind,
                sc,
                a,
                dom_cod.as_ref().map(|(d, _)| d),
                pos,
            )?;
            if let Some((ref dom, _)) = dom_cod {
                if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                    let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom);
                    self.propagate_meta_sorts(mctx, sc);
                }
            }
            head_u = UTm::app(head_u, a_u.clone());
            head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
        }
        if let (Some(exp_u), Some(ref ret_ty)) = (expected, &head_ty) {
            let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u);
            self.propagate_meta_sorts(mctx, sc);
        }
        Ok(head_u)
    }
}
