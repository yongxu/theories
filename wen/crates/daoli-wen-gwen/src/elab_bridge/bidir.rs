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
            | GenTerm::Rfl
            | GenTerm::Simp { .. }
            | GenTerm::Omega { .. }
            | GenTerm::By(_)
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
            GenTerm::Match { scrutinee, convoy, motive, arms } => {
                !convoy.is_empty()
                    || motive.is_omitted()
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

    pub(super) fn resolve_instance_mask(&self, name: &str, tg: LocalTarget) -> Option<Vec<bool>> {
        if let Some(m) = self.instance_masks.get(name) {
            return Some(m.clone());
        }
        if let LocalTarget::Ctor(g, _) = tg {
            let parent_name = match g {
                GRef::Local(i) => self.local_items.get(i as usize).map(|n| n.name.zh.as_str()),
                GRef::Ext(f, i) => self.table.item_names(f, ItemIdx(i)).map(|n| n.name.zh.as_str()),
            }?;
            if let Some(m) = self.instance_masks.get(parent_name) {
                return Some(m.clone());
            }
        }
        None
    }

    /// Return `Some(name)` ONLY when the head of `t` is rigid (cannot unfold via a `Shown` def).
    pub(super) fn rigid_head_name(&mut self, t: &UTm) -> Option<String> {
        Self::rigid_head_of_utm(&mut self.sem, &self.local_items, self.table, t)
    }

    fn rigid_head_of_utm(
        sem: &mut Sem,
        local_items: &[ItemNames],
        table: &SkinSideTable,
        t: &UTm,
    ) -> Option<String> {
        let (h, _) = t.spine();
        match h {
            UTm::Const(g, _) => {
                let item = sem.item(g).ok()?;
                if matches!(item.body, SemBody::Def(_)) {
                    return None;
                }
                match g {
                    GRef::Local(i) => local_items.get(i as usize).map(|n| n.name.zh.clone()),
                    GRef::Ext(f, i) => table.item_names(f, ItemIdx(i)).map(|n| n.name.zh.clone()),
                }
            }
            UTm::Ctor(g, c, _) => match g {
                GRef::Local(i) => local_items
                    .get(i as usize)
                    .and_then(|n| n.ctors.get(c as usize))
                    .map(|cn| cn.name.zh.clone()),
                GRef::Ext(f, i) => table
                    .item_names(f, ItemIdx(i))
                    .and_then(|n| n.ctors.get(c as usize))
                    .map(|cn| cn.name.zh.clone()),
            },
            _ => None,
        }
    }

    fn fmt_goal_utm(&mut self, mctx: &MetaCtx, sc: &LowerScope, univs: &[String], t: &UTm) -> String {
        if let Ok(tm) = mctx.zonk_tm_at(t, sc.ctx.len()) {
            if let Ok(ast) = self.tm_to_ast(&tm, &sc.names, univs, 0) {
                return fmt_ast_term(&ast);
            }
        }
        format!("{t:?}")
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_pending_instance(
        &mut self,
        mctx: &MetaCtx,
        univs: &[String],
        sc: &LowerScope,
        goal_z: &UTm,
        site_label: &str,
        callee_name: &str,
        allow_defer: bool,
        pos: usize,
    ) -> R<ResolveOutcome> {
        let local_cands_raw = sc.visible_instances(mctx, pos)?;
        let local_cands: Vec<(String, u32, UTm, Option<String>)> = local_cands_raw
            .into_iter()
            .map(|(label, var_idx, ty_z)| {
                let rh = self.rigid_head_name(&ty_z);
                (label, var_idx, ty_z, rh)
            })
            .collect();
        let goal_rigid = self.rigid_head_name(goal_z);
        let goal_desc = self.fmt_goal_utm(mctx, sc, univs, goal_z);
        let zctx = zonked_ctx(mctx, sc);

        // Snapshot lookup info needed for global `典例` instantiation without borrowing `self` twice.
        let mut resolved_targets: BTreeMap<String, LocalTarget> = BTreeMap::new();
        for e in self.instances.entries() {
            if let Some(tg) = self.resolve(&e.name) {
                resolved_targets.insert(e.name.clone(), tg);
            }
        }

        let tables = self.instances;
        let local_items = &self.local_items;
        let table = self.table;
        let sem = &mut self.sem;
        let res = resolve_instance(
            tables,
            &local_cands,
            goal_rigid.as_deref(),
            sem,
            &zctx,
            mctx,
            goal_z,
            &goal_desc,
            site_label,
            callee_name,
            allow_defer,
            |sem, t| Self::rigid_head_of_utm(sem, local_items, table, t),
            |entry, probe, sem| {
                let Some(&tg) = resolved_targets.get(&entry.name) else {
                    return Ok(None);
                };
                let want_u = match tg {
                    LocalTarget::Item(g) => sem
                        .item(g)
                        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e))?
                        .univ,
                    LocalTarget::Ctor(g, _) => sem
                        .ind(g)
                        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e))?
                        .univ,
                    LocalTarget::Rec(g) => sem
                        .ind(g)
                        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e))?
                        .rec_levels(),
                };
                let mut fresh_level_metas = Vec::with_capacity(want_u);
                let ls: Vec<ULevel> = (0..want_u)
                    .map(|_| {
                        let lm = probe.fresh_level_meta();
                        fresh_level_metas.push(lm);
                        ULevel::Meta(lm)
                    })
                    .collect();
                let (raw_sig, self_ref) = match tg {
                    LocalTarget::Item(g) => (
                        sem.item(g)
                            .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e))?
                            .sig
                            .clone(),
                        None,
                    ),
                    LocalTarget::Ctor(g, ci) => {
                        let ind = sem
                            .ind(g)
                            .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e))?;
                        let ct = ind
                            .ctor_tys
                            .get(ci as usize)
                            .ok_or_else(|| InstanceError::new("E-GEN-INST-LIMIT", "构造子索引越界"))?
                            .clone();
                        (ct, Some(g))
                    }
                    LocalTarget::Rec(_) => return Ok(None),
                };
                let mut sig = subst_univ_self_utm(&UTm::from_tm(&raw_sig), &ls, self_ref, 0, sem.steps())
                    .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                let mut head_u = Self::build_head_utm(tg, ls);
                let mut implicit_term_metas = Vec::new();
                let mut subgoal_metas = Vec::new();
                for (idx, &is_imp) in entry.implicit_mask.iter().enumerate() {
                    if !is_imp {
                        break;
                    }
                    let is_inst = entry.instance_mask.get(idx).copied().unwrap_or(false);
                    let mut cur = probe
                        .zonk_utm_at(&sig, zctx.len())
                        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                    for _ in 0..super::unify::MAX_UNIFY_UNFOLD_STEPS {
                        match super::unify::whnf_step_utm(sem, &zctx, &cur)
                            .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?
                        {
                            Some(next) => {
                                cur = probe
                                    .zonk_utm_at(&next, zctx.len())
                                    .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                            }
                            None => break,
                        }
                    }
                    if sem.exhausted() {
                        return Err(InstanceError::new(
                            "E-GEN-INST-LIMIT",
                            format!("{site_label}：展开典例「{}」签名时步数预算耗尽", entry.name),
                        ));
                    }
                    let UTm::Pi(dom, cod) = cur else {
                        return Err(InstanceError::new(
                            "E-GEN-INST-LIMIT",
                            format!("典例「{}」隐式/实例参数与签名不符", entry.name),
                        ));
                    };
                    let dom_ty = *dom;
                    let pm = probe.fresh_term_meta(zctx.len(), dom_ty.clone());
                    if is_inst {
                        let label = format!("典例「{}」的第 {} 个实例前提", entry.name, idx + 1);
                        subgoal_metas.push((pm, dom_ty, label));
                    } else {
                        implicit_term_metas.push(pm);
                    }
                    let mu = UTm::Meta(pm, vec![]);
                    head_u = UTm::app(head_u, mu.clone());
                    sig = cod
                        .inst(&mu)
                        .map_err(|e| InstanceError::new("E-GEN-INST-LIMIT", e.msg))?;
                }
                Ok(Some(InstantiatedGlobal {
                    witness_head: head_u,
                    conclusion_ty: sig,
                    implicit_term_metas,
                    subgoal_metas,
                    fresh_level_metas,
                }))
            },
        );
        res.map_err(|e| GeneralError::new(e.code, pos, e.msg))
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
                    sc.push_u_with_masks(
                        &b.name,
                        dt.clone(),
                        LowerScope::leading_implicit_mask(&b.ty),
                        LowerScope::leading_instance_mask(&b.ty),
                        b.instance,
                    );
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
                    sc.push_u_with_masks(
                        &b.name,
                        dt.clone(),
                        LowerScope::leading_implicit_mask(&b.ty),
                        LowerScope::leading_instance_mask(&b.ty),
                        b.instance,
                    );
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
                let let_inst_mask = LowerScope::leading_instance_mask(ty).or_else(|| {
                    if let Some((_, Some(i))) = sc.word(val) {
                        sc.local_instance_mask(i)
                    } else {
                        None
                    }
                });
                sc.push_let_u_with_masks(name, ty_u.clone(), val_u.clone(), let_mask, let_inst_mask, false);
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
            GenTerm::Rfl => self.lower_rfl_tactic(mctx, sc, expected, pos),
            GenTerm::Simp { lemmas, unfold } => {
                self.lower_simp_tactic(mctx, univs, self_ind, sc, lemmas, *unfold, expected, pos)
            }
            GenTerm::Omega { hints } => {
                self.lower_omega_tactic(mctx, univs, self_ind, sc, hints.as_deref(), expected, pos)
            }
            GenTerm::By(steps) => {
                self.lower_by_tactic(mctx, univs, self_ind, sc, steps, expected, pos)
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
            GenTerm::Match { scrutinee, convoy, motive, arms } => {
                self.lower_match_bidir(mctx, univs, self_ind, sc, scrutinee, convoy, motive, arms, expected, pos)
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
                    local_instance_masks: sc.local_instance_masks[..mlen].to_vec(),
                    local_instances: sc.local_instances[..mlen].to_vec(),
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
        let inst_mask = self.resolve_instance_mask(name, tg).unwrap_or_default();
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
        let mut pending_insts: Vec<(super::unify::TermMeta, UTm, String)> = Vec::new();

        while arg_idx < args.len() || (param_idx < mask.len() && mask[param_idx]) {
            let is_imp = mask.get(param_idx).copied().unwrap_or(false);
            let is_inst = inst_mask.get(param_idx).copied().unwrap_or(false);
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
                let m = mctx.fresh_term_meta(sc.ctx.len(), dom_ty.clone());
                let label = if is_inst {
                    format!("「{name}」的第 {} 个实例参数", param_idx + 1)
                } else {
                    format!("「{name}」的第 {} 个隐式参数", param_idx + 1)
                };
                mctx.set_term_meta_label(m, label.clone());
                if is_inst {
                    pending_insts.push((m, dom_ty, label));
                }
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
        // (e.g. `?D ?g = D g`) and depth-0 instance metas once later arguments
        // or the expected type pin their class goals. `unify_tm` is transactional
        // and Rule-A1 strict; instance resolution never guesses unsolved metas.
        while !deferred.is_empty() || !pending_insts.is_empty() {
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
            deferred = next;

            if !pending_insts.is_empty() {
                self.propagate_meta_sorts(mctx, sc);
                let mut next_insts = Vec::new();
                for (m, goal_ty, label) in pending_insts {
                    let goal_z = mctx
                        .zonk_utm_at(&goal_ty, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let mut tms = BTreeSet::new();
                    let mut lms = BTreeSet::new();
                    goal_z.collect_metas(&mut tms, &mut lms);
                    if tms.is_empty() && lms.is_empty() {
                        match self.resolve_pending_instance(mctx, univs, sc, &goal_z, &label, name, true, pos)? {
                            ResolveOutcome::Resolved(w) => {
                                mctx.assign_term_meta(m, w)
                                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                                self.propagate_meta_sorts(mctx, sc);
                                progressed = true;
                            }
                            ResolveOutcome::Deferred => next_insts.push((m, goal_ty, label)),
                        }
                    } else {
                        next_insts.push((m, goal_ty, label));
                    }
                }
                pending_insts = next_insts;
            }

            if !progressed {
                break;
            }
        }
        // Final pass for any ground instance goal that was only deferred because a local
        // candidate had unsolved metas in its type.
        for (m, goal_ty, label) in pending_insts {
            let goal_z = mctx
                .zonk_utm_at(&goal_ty, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let mut tms = BTreeSet::new();
            let mut lms = BTreeSet::new();
            goal_z.collect_metas(&mut tms, &mut lms);
            if tms.is_empty() && lms.is_empty() {
                if let ResolveOutcome::Resolved(w) =
                    self.resolve_pending_instance(mctx, univs, sc, &goal_z, &label, name, false, pos)?
                {
                    mctx.assign_term_meta(m, w)
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    self.propagate_meta_sorts(mctx, sc);
                }
            }
            // Otherwise leave `m` unsolved so declaration-boundary zonking emits E-GEN-UNSOLVED-META.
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
        let inst_mask = match &head_u {
            UTm::Var(i) => sc.local_instance_mask(*i).unwrap_or_default(),
            _ => Vec::new(),
        };
        let mut head_ty = self.infer_utm(mctx, sc, &head_u, pos).ok();
        let mut arg_idx = 0usize;
        let mut param_idx = 0usize;
        let mut deferred: Vec<(UTm, UTm, super::unify::UnifyError)> = Vec::new();
        let mut pending_insts: Vec<(super::unify::TermMeta, UTm, String)> = Vec::new();

        while arg_idx < args.len() || (param_idx < mask.len() && mask[param_idx]) {
            let is_imp = mask.get(param_idx).copied().unwrap_or(false);
            let is_inst = inst_mask.get(param_idx).copied().unwrap_or(false);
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
                let m = mctx.fresh_term_meta(sc.ctx.len(), dom_ty.clone());
                let label = if is_inst {
                    format!("局部高阶变量「{name}」的第 {} 个实例参数", param_idx + 1)
                } else {
                    format!("局部高阶变量「{name}」的第 {} 个隐式参数", param_idx + 1)
                };
                mctx.set_term_meta_label(m, label.clone());
                if is_inst {
                    pending_insts.push((m, dom_ty, label));
                }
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

        while !deferred.is_empty() || !pending_insts.is_empty() {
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
            deferred = next;

            if !pending_insts.is_empty() {
                self.propagate_meta_sorts(mctx, sc);
                let mut next_insts = Vec::new();
                for (m, goal_ty, label) in pending_insts {
                    let goal_z = mctx
                        .zonk_utm_at(&goal_ty, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let mut tms = BTreeSet::new();
                    let mut lms = BTreeSet::new();
                    goal_z.collect_metas(&mut tms, &mut lms);
                    if tms.is_empty() && lms.is_empty() {
                        match self.resolve_pending_instance(mctx, univs, sc, &goal_z, &label, name, true, pos)? {
                            ResolveOutcome::Resolved(w) => {
                                mctx.assign_term_meta(m, w)
                                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                                self.propagate_meta_sorts(mctx, sc);
                                progressed = true;
                            }
                            ResolveOutcome::Deferred => next_insts.push((m, goal_ty, label)),
                        }
                    } else {
                        next_insts.push((m, goal_ty, label));
                    }
                }
                pending_insts = next_insts;
            }

            if !progressed {
                break;
            }
        }
        for (m, goal_ty, label) in pending_insts {
            let goal_z = mctx
                .zonk_utm_at(&goal_ty, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let mut tms = BTreeSet::new();
            let mut lms = BTreeSet::new();
            goal_z.collect_metas(&mut tms, &mut lms);
            if tms.is_empty() && lms.is_empty() {
                if let ResolveOutcome::Resolved(w) =
                    self.resolve_pending_instance(mctx, univs, sc, &goal_z, &label, name, false, pos)?
                {
                    mctx.assign_term_meta(m, w)
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    self.propagate_meta_sorts(mctx, sc);
                }
            }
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

    // ------------------------------------------------------------ Tactic dispatch (Wave 1 Tier 1)

    fn resolve_nat_refs(&self, pos: usize) -> R<super::super::tactics::NatRefs> {
        let eq_face = match self.resolve("同") {
            Some(LocalTarget::Item(GRef::Ext(f, _))) if !self.local_names.contains_key("同") => f,
            _ => {
                return Err(GeneralError::new(
                    "E-GEN-TACTIC-UNSUPPORTED",
                    pos,
                    "算证需要基础等式项「同」来自引导单元且未被遮蔽",
                ));
            }
        };
        let nat_face = match self.resolve("数") {
            Some(LocalTarget::Item(GRef::Ext(f, _))) if !self.local_names.contains_key("数") => f,
            _ => {
                return Err(GeneralError::new(
                    "E-GEN-TACTIC-UNSUPPORTED",
                    pos,
                    "算证需要 Peano「数」来自引导单元且未被遮蔽",
                ));
            }
        };
        let req_in = |face, name: &str| -> R<GRef> {
            if self.local_names.contains_key(name) {
                return Err(GeneralError::new(
                    "E-GEN-TACTIC-UNSUPPORTED",
                    pos,
                    format!("算证所需基础项「{name}」被当前单元遮蔽"),
                ));
            }
            match self.resolve(name) {
                Some(LocalTarget::Item(g @ GRef::Ext(f, _))) if f == face => Ok(g),
                _ => Err(GeneralError::new(
                    "E-GEN-TACTIC-UNSUPPORTED",
                    pos,
                    format!("算证所需基础项「{name}」不在引导单元中"),
                )),
            }
        };
        let opt_in = |face, name: &str| -> Option<GRef> {
            if self.local_names.contains_key(name) {
                return None;
            }
            match self.resolve(name) {
                Some(LocalTarget::Item(g @ GRef::Ext(f, _))) if f == face => Some(g),
                _ => None,
            }
        };
        Ok(super::super::tactics::NatRefs {
            nat: req_in(nat_face, "数")?,
            add: req_in(nat_face, "数加")?,
            mul: opt_in(nat_face, "数乘"),
            sub: opt_in(nat_face, "数减"),
            le: req_in(nat_face, "不逾")?,
            lt: req_in(nat_face, "严小")?,
            false_elim_prop: req_in(eq_face, "空消命")?,
            add_zero_right: req_in(nat_face, "加零右")?,
            add_succ_right: req_in(nat_face, "加继右")?,
            add_comm: req_in(nat_face, "加换")?,
            add_assoc: req_in(nat_face, "加结")?,
            add_right_cancel: req_in(nat_face, "加右消")?,
            succ_inj: req_in(nat_face, "继单")?,
            succ_ne_zero: req_in(nat_face, "继非零")?,
            le_refl: req_in(nat_face, "逾反")?,
            le_trans: req_in(nat_face, "逾传")?,
            add_le_add: req_in(nat_face, "加保逾")?,
            le_zero: req_in(nat_face, "零不逾")?,
            not_succ_le_zero: req_in(nat_face, "继不逾零")?,
            le_of_succ_le_succ: req_in(nat_face, "去继保逾")?,
            le_of_add_le_add_right: req_in(nat_face, "逾右消")?,
            le_of_eq: req_in(nat_face, "等得逾")?,
            empty: opt_in(eq_face, "空"),
            or: opt_in(eq_face, "分命"),
            not_g: opt_in(eq_face, "非"),
            le_or_lt: opt_in(nat_face, "逾或小"),
        })
    }

    fn lower_rfl_tactic(
        &mut self,
        mctx: &mut MetaCtx,
        sc: &LowerScope,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let exp_u = expected.ok_or_else(|| {
            GeneralError::new("E-GEN-TACTIC-GOAL", pos, "「反」/「rfl」需要已知的目标类型")
        })?;
        let comb = self
            .eq_combinators(pos)
            .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e.msg))?;
        super::super::tactics::solve_rfl(&mut self.sem, mctx, &sc.ctx, comb, exp_u)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_simp_tactic(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        lemmas: &[super::super::notation::RewriteItem],
        unfold: bool,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let exp_u = expected.ok_or_else(|| {
            GeneralError::new("E-GEN-TACTIC-GOAL", pos, "「简证」/「simp」需要已知的目标类型")
        })?;
        let comb = self
            .eq_combinators(pos)
            .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e.msg))?;
        let mut raw = Vec::with_capacity(lemmas.len());
        for item in lemmas {
            let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &item.eq, None, pos)?;
            let eq_tm = mctx
                .zonk_tm_at(&eq_u, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            raw.push((eq_tm, item.reverse));
        }
        self.propagate_meta_sorts(mctx, sc);
        let zctx = zonked_ctx(mctx, sc);
        let goal_tm = mctx
            .zonk_tm_at(exp_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let pf = super::super::tactics::solve_simp(&mut self.sem, &zctx, comb, &goal_tm, &raw, unfold)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        Ok(UTm::from_tm(&pf))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_omega_tactic(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        hints: Option<&[GenTerm]>,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let exp_u = expected.ok_or_else(|| {
            GeneralError::new("E-GEN-TACTIC-GOAL", pos, "「算证」/「omega」需要已知的目标类型")
        })?;
        let comb = self
            .eq_combinators(pos)
            .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e.msg))?;
        let nr = self.resolve_nat_refs(pos)?;
        let zctx = zonked_ctx(mctx, sc);
        let mut hyps = Vec::new();
        match hints {
            Some(hs) => {
                for h in hs {
                    let hu = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                    let h_tm = mctx
                        .zonk_tm_at(&hu, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let h_ty = self
                        .sem
                        .infer(&mut zctx.clone(), &h_tm, 0)
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e))?;
                    hyps.push((h_tm, h_ty));
                }
            }
            None => {
                for i in 0..zctx.len() {
                    let at = zctx.len() - 1 - i;
                    let shifted = shift(&zctx[at].ty, (i + 1) as u32, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?;
                    hyps.push((mk(Tm::Var(i as u32)), shifted));
                }
            }
        }
        self.propagate_meta_sorts(mctx, sc);
        let zctx = zonked_ctx(mctx, sc);
        let goal_tm = mctx
            .zonk_tm_at(exp_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let pf = super::super::tactics::solve_omega_nat(&mut self.sem, &zctx, comb, &nr, &goal_tm, &hyps)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        Ok(UTm::from_tm(&pf))
    }

    // ------------------------------------------------------------ Sequential `由证 { ... }` (Wave 2 Tier 2a)

    /// Beta-reduce only top-level `(λ x => body) arg` redexes without unfolding
    /// transparent abbreviations like `不逾`, `↔`, `严小`, or `非`.
    fn beta_head(&mut self, t: &T, pos: usize) -> R<T> {
        let mut cur = t.clone();
        while let Tm::App(f, a) = &*cur {
            if let Tm::Lam(_, body) = &**f {
                cur = daoli_wen_skin::tm::inst(body, a, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?;
            } else {
                break;
            }
        }
        Ok(cur)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_by_tactic(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        steps: &[super::super::notation::GenTacticStep],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let exp_u = expected.ok_or_else(|| {
            GeneralError::new("E-GEN-TACTIC-GOAL", pos, "「由证 { ... }」/「by { ... }」需要已知的目标类型")
        })?;
        self.propagate_meta_sorts(mctx, sc);
        let goal_tm = mctx
            .zonk_tm_at(exp_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let pf = self.run_tactic_steps(mctx, univs, self_ind, sc, steps, &goal_tm, pos)?;
        Ok(UTm::from_tm(&pf))
    }

    #[allow(clippy::too_many_arguments)]
    fn run_tactic_steps(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        steps: &[super::super::notation::GenTacticStep],
        goal: &T,
        pos: usize,
    ) -> R<T> {
        use super::super::notation::GenTacticStep;
        let Some((first, rest)) = steps.split_first() else {
            return Err(GeneralError::new(
                "E-GEN-TACTIC-UNSOLVED",
                pos,
                "「由证」步骤已执行完毕，但目标尚未闭合",
            ));
        };
        match first {
            GenTacticStep::Intros(names) => {
                let Some((head_name, tail_names)) = names.split_first() else {
                    return self.run_tactic_steps(mctx, univs, self_ind, sc, rest, goal, pos);
                };
                let zctx = zonked_ctx(mctx, sc);
                let w = self
                    .sem
                    .whnf(&zctx, goal)
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, e))?;
                let Tm::Pi(dom, cod) = &*w else {
                    return Err(GeneralError::new(
                        "E-GEN-TACTIC-UNSOLVED",
                        pos,
                        format!("「入 {head_name}」需要函数/全称目标（∀ / →）"),
                    ));
                };
                sc.push(head_name, dom.clone());
                let next_steps: Vec<GenTacticStep> = if tail_names.is_empty() {
                    rest.to_vec()
                } else {
                    let mut v = vec![GenTacticStep::Intros(tail_names.to_vec())];
                    v.extend(rest.iter().cloned());
                    v
                };
                let body_res = self.run_tactic_steps(mctx, univs, self_ind, sc, &next_steps, cod, pos);
                sc.pop(1);
                let body = body_res?;
                Ok(mk(Tm::Lam(dom.clone(), body)))
            }
            GenTacticStep::Assumption => {
                if !rest.is_empty() {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, "「假」闭合目标后不应再有后续步骤"));
                }
                let zctx = zonked_ctx(mctx, sc);
                super::super::tactics::solve_assumption(&mut self.sem, &zctx, goal)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            GenTacticStep::Rfl => {
                if !rest.is_empty() {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, "「反」闭合目标后不应再有后续步骤"));
                }
                let comb = self
                    .eq_combinators(pos)
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e.msg))?;
                let mut local_mctx = mctx.clone();
                let u = super::super::tactics::solve_rfl(
                    &mut self.sem,
                    &mut local_mctx,
                    &zonked_ctx(mctx, sc),
                    comb,
                    &UTm::from_tm(goal),
                )
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                local_mctx
                    .zonk_tm_at(&u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            GenTacticStep::Exact(expr) => {
                if !rest.is_empty() {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, "「即」闭合目标后不应再有后续步骤"));
                }
                let exp_u = UTm::from_tm(goal);
                let out_u = self.lower_term_bidir(mctx, univs, self_ind, sc, expr, Some(&exp_u), pos)?;
                let out_tm = mctx
                    .zonk_tm_at(&out_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(out_tm)
            }
            GenTacticStep::Simp { lemmas, unfold } => {
                let comb = self
                    .eq_combinators(pos)
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e.msg))?;
                let mut raw = Vec::with_capacity(lemmas.len());
                for item in lemmas {
                    let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &item.eq, None, pos)?;
                    let eq_tm = mctx
                        .zonk_tm_at(&eq_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    raw.push((eq_tm, item.reverse));
                }
                self.propagate_meta_sorts(mctx, sc);
                let zctx = zonked_ctx(mctx, sc);
                let allow_partial = !rest.is_empty();
                let outcome = super::super::tactics::solve_simp_outcome(
                    &mut self.sem,
                    &zctx,
                    comb,
                    goal,
                    &raw,
                    *unfold,
                    allow_partial,
                )
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                match outcome {
                    super::super::tactics::SimpOutcome::Closed(pf) => {
                        if !rest.is_empty() {
                            return Err(GeneralError::new(
                                "E-GEN-TACTIC-UNSOLVED",
                                pos,
                                "「简证」已闭合目标，但后面仍有未执行步骤",
                            ));
                        }
                        Ok(pf)
                    }
                    super::super::tactics::SimpOutcome::Reduced { next_goal, wrap } => {
                        let cont_pf = self.run_tactic_steps(mctx, univs, self_ind, sc, rest, &next_goal, pos)?;
                        Ok(wrap.apply(comb, cont_pf))
                    }
                }
            }
            GenTacticStep::Omega { hints } => {
                if !rest.is_empty() {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, "「算证」闭合目标后不应再有后续步骤"));
                }
                let out_u = self.lower_omega_tactic(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    hints.as_deref(),
                    Some(&UTm::from_tm(goal)),
                    pos,
                )?;
                mctx.zonk_tm_at(&out_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            GenTacticStep::SplitCtor { subgoals } => {
                if !rest.is_empty() {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, "「成 { ... }」闭合目标后不应再有后续步骤"));
                }
                let zctx = zonked_ctx(mctx, sc);
                let w = self
                    .sem
                    .whnf(&zctx, goal)
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e))?;
                let (head, args) = spine(&w);
                let Tm::Const(g, ls) = &*head else {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, "「成」仅适用于单构造子归纳目标（如 ∧ / ↔ / ∃）"));
                };
                let (g, ls) = (*g, ls.clone());
                let info = self
                    .sem
                    .ind(g)
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e))?;
                if info.ctors.len() != 1 || info.indices != 0 || args.len() != info.params {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, "「成」仅适用于无索引单构造子目标"));
                }
                let nfields = info.ctors[0].fields;
                if subgoals.len() != nfields {
                    return Err(GeneralError::new(
                        "E-GEN-TACTIC-UNSOLVED",
                        pos,
                        format!("「成」给了 {} 个子目标块，但构造子需要 {} 个字段", subgoals.len(), nfields),
                    ));
                }
                let mut cur = self
                    .sem
                    .ctor_type(g, 0, &ls)
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e))?;
                for pa in &args {
                    let cw = self
                        .sem
                        .whnf(&zctx, &cur)
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e))?;
                    let Tm::Pi(_, b) = &*cw else {
                        return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, "构造子参数缺失"));
                    };
                    cur = daoli_wen_skin::tm::inst(b, pa, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?;
                }
                let mut ctor_args = args;
                for sub in subgoals {
                    let cw = self
                        .sem
                        .whnf(&zctx, &cur)
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, e))?;
                    let Tm::Pi(fty, cod) = &*cw else {
                        return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, "构造子字段缺失"));
                    };
                    let fty_w = self.beta_head(fty, pos)?;
                    let field_pf = self.run_tactic_steps(mctx, univs, self_ind, sc, sub, &fty_w, pos)?;
                    cur = daoli_wen_skin::tm::inst(cod, &field_pf, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?;
                    ctor_args.push(field_pf);
                }
                Ok(apps(mk(Tm::Ctor(g, 0, ls)), &ctor_args))
            }
            GenTacticStep::Induction { target, arms } => {
                if !rest.is_empty() {
                    return Err(GeneralError::new("E-GEN-TACTIC-UNSOLVED", pos, "「归」闭合目标后不应再有后续步骤"));
                }
                let Some(pos_in_names) = sc
                    .names
                    .iter()
                    .rposition(|n| !n.is_empty() && said(n) == *target)
                else {
                    return Err(GeneralError::new(
                        "E-GEN-TACTIC-UNSOLVED",
                        pos,
                        format!("「归 {target}」找不到局部归纳变量 `{target}`"),
                    ));
                };
                let db_idx = (sc.names.len() - 1 - pos_in_names) as u32;
                let s_tm = mk(Tm::Var(db_idx));
                let zctx = zonked_ctx(mctx, sc);
                let s_ty = shift(&zctx[pos_in_names].ty, db_idx + 1, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?;
                let abs_goal = super::super::tactics::abstract_var_for_motive(goal, db_idx, self.sem.steps())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let m_tm = mk(Tm::Lam(s_ty, abs_goal));
                let (g, ls, info, params_tm, idx_tm, rec_ls) = self.prepare_match(sc, &s_tm, &m_tm, pos)?;
                if info.indices != 0 {
                    return Err(GeneralError::new(
                        "E-GEN-TACTIC-UNSUPPORTED",
                        pos,
                        "「归」策略暂不支持带索引的归纳类型，请改用显式「析 ... 归」",
                    ));
                }
                let (p, nc) = (info.params, info.ctors.len());
                let mut by_ctor: Vec<Option<usize>> = vec![None; nc];
                for (idx, arm) in arms.iter().enumerate() {
                    let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                        return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, format!("「{}」不是构造子", arm.ctor)));
                    };
                    if cg != g {
                        return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, format!("「{}」不是被归纳类型的构造子", arm.ctor)));
                    }
                    if by_ctor[ci as usize].replace(idx).is_some() {
                        return Err(GeneralError::new("E-GEN-TACTIC-UNSUPPORTED", pos, format!("「归」中构造子「{}」重复分支", arm.ctor)));
                    }
                }
                let mut minors: Vec<T> = Vec::with_capacity(nc);
                for (ci, maybe_idx) in by_ctor.iter().enumerate() {
                    let Some(orig_idx) = maybe_idx else {
                        let cname = self
                            .resolve_gref_name(g, Some(ci as u16), false, pos)
                            .unwrap_or_else(|_| format!("第 {ci} 个构造子"));
                        return Err(GeneralError::new(
                            "E-GEN-TACTIC-UNSOLVED",
                            pos,
                            format!("「归 {target}」缺少构造子「{cname}」分支"),
                        ));
                    };
                    let arm = &arms[*orig_idx];
                    let cs = &info.ctors[ci];
                    let vars = sc.vars(&arm.binders);
                    let doms = self.push_match_arm_binders(sc, g, ci as u16, &ls, &params_tm, &m_tm, cs, p, &vars, pos)?;
                    let nd = doms.len();
                    let nf = cs.fields;
                    let mut ctor_app_args = Vec::with_capacity(p + nf);
                    for pa in &params_tm {
                        ctor_app_args.push(
                            shift(pa, nd as u32, 0, 0, self.sem.steps())
                                .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?,
                        );
                    }
                    for f in 0..nf {
                        ctor_app_args.push(mk(Tm::Var((nd - 1 - f) as u32)));
                    }
                    let m_shifted = shift(&m_tm, nd as u32, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-TACTIC-LIMIT", pos, e))?;
                    let ctor_val = apps(mk(Tm::Ctor(g, ci as u16, ls.clone())), &ctor_app_args);
                    let arm_goal_raw = app(m_shifted, ctor_val);
                    let arm_goal = self.beta_head(&arm_goal_raw, pos)?;
                    let res = self.run_tactic_steps(mctx, univs, self_ind, sc, &arm.body, &arm_goal, pos);
                    sc.pop(nd);
                    let body = res?;
                    minors.push(wrap_lam(&doms, body));
                }
                let mut all = params_tm;
                all.push(m_tm);
                all.extend(minors);
                all.extend(idx_tm);
                all.push(s_tm);
                Ok(apps(mk(Tm::Rec(g, rec_ls)), &all))
            }
        }
    }
}
