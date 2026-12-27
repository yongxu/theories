//! Core non-bidirectional `GenTerm` -> `daoli_wen_skin::ast::Term` / `Tm` lowerer,
//! lexical scope tracking ([`LowerScope`]), level evaluation, and
//! `Tm` -> `Term` readback.

use super::*;

#[derive(Clone, Default)]
pub(super) struct LowerScope {
    /// Each variable as it is written into the unit (see [`written`]).
    pub(super) names: Vec<String>,
    pub(super) ctx: Vec<Entry>,
    pub(super) utys: Vec<UTm>,
    /// Optional implicit parameter mask for local higher-order variables (`f : ∀ {A}, ...`).
    pub(super) local_implicits: Vec<Option<Vec<bool>>>,
    /// Optional instance parameter mask for local higher-order variables (`f : ∀ {{h : C}}, ...`).
    pub(super) local_instance_masks: Vec<Option<Vec<bool>>>,
    /// Whether each local binder was written as an instance binder (`{{x : T}}` or `{{T}}`).
    pub(super) local_instances: Vec<bool>,
    /// Where the variables stand that belong to a form, while what was said in one
    /// of its blanks is read.
    pub(super) unseen: BTreeSet<usize>,
}

impl LowerScope {
    /// Bind a variable under the very name it is written with.
    pub(super) fn enter(&mut self, var: &str, ty: T, val: Option<T>) {
        self.names.push(String::from(var));
        self.utys.push(UTm::from_tm(&ty));
        self.ctx.push(Entry { ty, val });
        self.local_implicits.push(None);
        self.local_instance_masks.push(None);
        self.local_instances.push(false);
    }

    /// Bind what the reader calls `name`; returns how it is written.
    pub(super) fn push(&mut self, name: &str, ty: T) -> String {
        let var = self.var(name);
        self.enter(&var, ty, None);
        var
    }

    /// The reader's `name`, bound here, as it is written; `""` stays nameless.
    pub(super) fn var(&self, name: &str) -> String {
        if name.is_empty() { String::new() } else { written(name, self.names.len()) }
    }

    pub(super) fn push_u(&mut self, name: &str, ty_u: UTm) {
        self.push_u_with_masks(name, ty_u, None, None, false);
    }

    pub(super) fn push_u_with_masks(
        &mut self,
        name: &str,
        ty_u: UTm,
        mask: Option<Vec<bool>>,
        inst_mask: Option<Vec<bool>>,
        is_instance: bool,
    ) {
        let fallback_ty = ty_u.to_tm().unwrap_or_else(|_| mk(Tm::Sort(Level::Zero)));
        self.names.push(self.var(name));
        self.utys.push(ty_u);
        self.ctx.push(Entry { ty: fallback_ty, val: None });
        self.local_implicits.push(mask);
        self.local_instance_masks.push(inst_mask);
        self.local_instances.push(is_instance);
    }

    pub(super) fn push_let(&mut self, name: &str, ty: T, val: T) -> String {
        let var = self.var(name);
        self.enter(&var, ty, Some(val));
        var
    }

    pub(super) fn push_let_u(&mut self, name: &str, ty_u: UTm, val_u: UTm) {
        self.push_let_u_with_masks(name, ty_u, val_u, None, None, false);
    }

    pub(super) fn push_let_u_with_masks(
        &mut self,
        name: &str,
        ty_u: UTm,
        val_u: UTm,
        mask: Option<Vec<bool>>,
        inst_mask: Option<Vec<bool>>,
        is_instance: bool,
    ) {
        let fallback_ty = ty_u.to_tm().unwrap_or_else(|_| mk(Tm::Sort(Level::Zero)));
        let fallback_val = val_u.to_tm().ok();
        self.names.push(self.var(name));
        self.utys.push(ty_u);
        self.ctx.push(Entry { ty: fallback_ty, val: fallback_val });
        self.local_implicits.push(mask);
        self.local_instance_masks.push(inst_mask);
        self.local_instances.push(is_instance);
    }

    pub(super) fn pop(&mut self, n: usize) {
        let k = self.names.len().saturating_sub(n);
        self.names.truncate(k);
        self.utys.truncate(k);
        self.ctx.truncate(k);
        self.local_implicits.truncate(k);
        self.local_instance_masks.truncate(k);
        self.local_instances.truncate(k);
    }

    /// Retrieve the implicit parameter mask of local variable de Bruijn index `i`, if any.
    pub(super) fn local_implicit_mask(&self, i: u32) -> Option<Vec<bool>> {
        let idx = self.local_implicits.len().checked_sub(i as usize + 1)?;
        self.local_implicits[idx].clone()
    }

    /// Retrieve the instance parameter mask of local variable de Bruijn index `i`, if any.
    pub(super) fn local_instance_mask(&self, i: u32) -> Option<Vec<bool>> {
        let idx = self.local_instance_masks.len().checked_sub(i as usize + 1)?;
        self.local_instance_masks[idx].clone()
    }

    /// Visible (`sc.in_sight()`) local `{{...}}` instance binders, shifted and zonked at `sc.ctx.len()`.
    /// Fails closed with `E-GEN-INST-LIMIT` if shifting or zonking any visible candidate fails.
    pub(super) fn visible_instances(&self, mctx: &MetaCtx, pos: usize) -> R<Vec<(String, u32, UTm)>> {
        let mut out = Vec::new();
        for i in self.in_sight() {
            let at = self.names.len() - 1 - i as usize;
            if !self.local_instances.get(at).copied().unwrap_or(false) {
                continue;
            }
            let label = said(&self.names[at]);
            let shifted = self.utys[at].shift(i + 1, 0, 0).map_err(|e| {
                GeneralError::new(
                    "E-GEN-INST-LIMIT",
                    pos,
                    format!("移位可见局部实例「{label}」类型失败：{}", e.msg),
                )
            })?;
            let z = mctx.zonk_utm_at(&shifted, self.ctx.len()).map_err(|e| {
                GeneralError::new(
                    "E-GEN-INST-LIMIT",
                    pos,
                    format!("化简可见局部实例「{label}」类型失败：{}", e.msg),
                )
            })?;
            out.push((label, i, z));
        }
        Ok(out)
    }

    /// Extract leading instance mask from a `GenTerm` Pi/Arrow type (e.g. `∀ {{h : C}}, ...`).
    pub(super) fn leading_instance_mask(t: &GenTerm) -> Option<Vec<bool>> {
        let mut mask = Vec::new();
        let mut cur = t;
        loop {
            match cur {
                GenTerm::Bracketed(inner)
                | GenTerm::Phrase { body: inner, .. }
                | GenTerm::Blank { said: inner, .. }
                | GenTerm::InBlank { said: inner, .. } => cur = inner,
                GenTerm::Forall { binders, body } => {
                    for b in binders {
                        mask.push(b.instance);
                    }
                    cur = body;
                }
                GenTerm::Arrow { doms, cod } => {
                    for _ in doms {
                        mask.push(false);
                    }
                    cur = cod;
                }
                _ => break,
            }
        }
        if let Some(last_true) = mask.iter().rposition(|&b| b) {
            mask.truncate(last_true + 1);
            Some(mask)
        } else {
            None
        }
    }

    /// Extract leading implicit mask from a `GenTerm` Pi/Arrow type (e.g. `∀ {A : Type 0}, A → A`).
    pub(super) fn leading_implicit_mask(t: &GenTerm) -> Option<Vec<bool>> {
        let mut mask = Vec::new();
        let mut cur = t;
        loop {
            match cur {
                GenTerm::Bracketed(inner)
                | GenTerm::Phrase { body: inner, .. }
                | GenTerm::Blank { said: inner, .. }
                | GenTerm::InBlank { said: inner, .. } => cur = inner,
                GenTerm::Forall { binders, body } => {
                    for b in binders {
                        mask.push(b.implicit);
                    }
                    cur = body;
                }
                GenTerm::Arrow { doms, cod } => {
                    for _ in doms {
                        mask.push(false);
                    }
                    cur = cod;
                }
                _ => break,
            }
        }
        if let Some(last_true) = mask.iter().rposition(|&b| b) {
            mask.truncate(last_true + 1);
            Some(mask)
        } else {
            None
        }
    }

    /// True if `t` contains any implicit binder `{x : T}` or `{x}` anywhere inside it.
    pub(super) fn has_implicit_binder(t: &GenTerm) -> bool {
        let mut found = false;
        notation::each_part(t, &mut |p| {
            if let GenTerm::Forall { binders, .. } | GenTerm::Fun { binders, .. } = p {
                found |= binders.iter().any(|b| b.implicit);
            }
        });
        found
    }

    /// The innermost variable the reader calls `name`.
    pub(super) fn lookup(&self, name: &str) -> Option<u32> {
        let is = |v: &String| v == name || v.split_once('@').is_some_and(|(said, _)| said == name);
        self.names.iter().rev().position(is).map(|i| i as u32)
    }

    /// Where all surface variables stand that have not been stepped out of, innermost first
    /// (excluding compiler-generated names that have no name before `@`). Used to align
    /// 1-to-1 with `notation.rs::in_blank` offsets.
    pub(super) fn visible(&self) -> impl Iterator<Item = usize> + '_ {
        let named = |at: &usize| !self.names[*at].starts_with('@') && !self.names[*at].is_empty();
        (0..self.names.len()).rev().filter(named).filter(|at| !self.unseen.contains(at))
    }

    /// The variables in sight that `省境` may refer to, counted from the innermost
    /// (excluding unnamed wildcard `_` binders).
    pub(super) fn in_sight(&self) -> Vec<u32> {
        self.visible()
            .filter(|at| self.names[*at].split('@').next().unwrap_or("") != "_")
            .map(|at| (self.names.len() - 1 - at) as u32)
            .collect()
    }

    /// Hide the variables in sight at 0-based innermost offsets `hidden`; returns what was hidden before.
    pub(super) fn step_out_offsets(&mut self, hidden: &[usize]) -> BTreeSet<usize> {
        let before = self.unseen.clone();
        let vis: Vec<usize> = self.visible().collect();
        for &off in hidden {
            if let Some(&at) = vis.get(off) {
                self.unseen.insert(at);
            }
        }
        before
    }

    /// The binders of one arm, as they are written.
    pub(super) fn vars(&self, binders: &[String]) -> Vec<String> {
        binders.iter().zip(self.names.len()..).map(|(b, k)| written(b, k)).collect()
    }

    /// How variable `i` is written.
    pub(super) fn at(&self, i: u32) -> Term {
        Term::Ident(self.names[self.names.len() - 1 - i as usize].clone())
    }

    /// The word `t` says, and the binder it stands for, if it stands for one.
    pub(super) fn word<'t>(&self, t: &'t GenTerm) -> Option<(&'t str, Option<u32>)> {
        match t {
            GenTerm::Ident(name) => Some((name, self.lookup(name))),
            GenTerm::Word(name) => Some((name, None)),
            _ => None,
        }
    }
}

pub(super) struct Lowerer<'v> {
    /// The questions met so far (`carry::ASK`).
    pub(super) asked: Vec<Asked>,
    pub(super) sem: Sem<'v>,
    pub(super) table: &'v SkinSideTable,
    pub(super) rules: &'v BTreeMap<String, DerivedRule>,
    pub(super) implicits: BTreeMap<String, Vec<bool>>,
    pub(super) instance_masks: BTreeMap<String, Vec<bool>>,
    pub(super) instances: &'v InstanceTable,
    pub(super) local_names: BTreeMap<String, LocalTarget>,
    pub(super) local_items: Vec<ItemNames>,
    pub(super) local_inductives: u32,
}

/// `置 问#n : T 为 x; …`: is `x` of the type `T`? `carry.rs` asks, and nothing of it stays.
pub(super) struct Asked {
    pub(super) number: usize,
    pub(super) names: Vec<String>,
    pub(super) around: Vec<UTm>,
    /// Those of `names` that a 置 gave a value.
    pub(super) short_for: BTreeSet<String>,
    pub(super) is: UTm,
    pub(super) like: UTm,
}

/// The two types to compare, under the variables `around`.
pub(super) struct Answer {
    pub(super) number: usize,
    pub(super) around: Vec<Binder>,
    pub(super) is: Term,
    pub(super) like: Term,
    /// One of the two speaks of a variable whose value is not in `around`.
    pub(super) unclear: bool,
}

pub(super) fn wrap_pi(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Pi(d.clone(), acc)))
}

pub(super) fn wrap_lam(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Lam(d.clone(), acc)))
}

pub(super) fn wrap_pi_u(doms: &[UTm], body: UTm) -> UTm {
    doms.iter().rev().fold(body, |acc, d| UTm::Pi(Box::new(d.clone()), Box::new(acc)))
}

pub(super) fn wrap_lam_u(doms: &[UTm], body: UTm) -> UTm {
    doms.iter().rev().fold(body, |acc, d| UTm::Lam(Box::new(d.clone()), Box::new(acc)))
}

impl<'v> Lowerer<'v> {
    pub(super) fn new(
        view: StoreView<'v, Xing>,
        table: &'v SkinSideTable,
        rules: &'v BTreeMap<String, DerivedRule>,
        implicits: &BTreeMap<String, Vec<bool>>,
    ) -> Self {
        static EMPTY_INSTANCES: InstanceTable = InstanceTable::new();
        Self::with_instances(view, table, rules, implicits, &BTreeMap::new(), &EMPTY_INSTANCES)
    }

    pub(super) fn with_instances(
        view: StoreView<'v, Xing>,
        table: &'v SkinSideTable,
        rules: &'v BTreeMap<String, DerivedRule>,
        implicits: &BTreeMap<String, Vec<bool>>,
        instance_masks: &BTreeMap<String, Vec<bool>>,
        instances: &'v InstanceTable,
    ) -> Self {
        Self {
            asked: Vec::new(),
            sem: Sem::new(view),
            table,
            rules,
            implicits: implicits.clone(),
            instance_masks: instance_masks.clone(),
            instances,
            local_names: BTreeMap::new(),
            local_items: Vec::new(),
            local_inductives: 0,
        }
    }

    pub(super) fn load_local_decl(&mut self, decl: &DeclAst) -> R<()> {
        let idx = self.local_items.len() as u16;
        let g = GRef::Local(idx);
        let mut sc = LowerScope::default();
        let mut ptys = Vec::with_capacity(decl.params.len());
        for b in &decl.params {
            let x = self.ast_to_tm(&decl.univs, None, &mut sc, &b.ty)?;
            sc.enter(&b.name, x.clone(), None);
            ptys.push(x);
        }
        let mut names = ItemNames {
            name: decl.name.clone(),
            rec: decl.rec_name.clone(),
            ctors: Vec::new(),
            univs: decl.univs.clone(),
            params: decl.params.iter().map(|b| said(&b.name)).collect(),
        };
        if let Some(rec) = &decl.rec_name {
            let rest = self.ast_to_tm(&decl.univs, None, &mut sc, &decl.ty)?;
            let arity = wrap_pi(&ptys, rest);
            self.sem.locals.push(Rc::new(ItemSem {
                univ: decl.univs.len(),
                sig: arity.clone(),
                body: SemBody::Opaque,
            }));
            let mut ctor_tys = Vec::with_capacity(decl.ctors.len());
            for c in &decl.ctors {
                let mut sc2 = sc.clone();
                let mut ftys = Vec::with_capacity(c.fields.len());
                for f in &c.fields {
                    let x = self.ast_to_tm(&decl.univs, Some(&decl.name), &mut sc2, &f.ty)?;
                    sc2.enter(&f.name, x.clone(), None);
                    ftys.push(x);
                }
                let ret = self.ast_to_tm(&decl.univs, Some(&decl.name), &mut sc2, &c.ret)?;
                ctor_tys.push(wrap_pi(&ptys, wrap_pi(&ftys, ret)));
                names.ctors.push(CtorNames {
                    name: c.name.clone(),
                    fields: c.fields.iter().map(|f| said(&f.name)).collect(),
                });
            }
            let tag = daoli_wen_skin::elab::inductive_tag("", &decl.name.zh, &decl.name.en, self.local_inductives);
            self.local_inductives += 1;
            let node = IndNode { tag, num_params: ptys.len() as u16, arity: arity.clone(), ctor_tys };
            if decl.body == BodyKind::Shown {
                if let Ok(is) = self.sem.ind_sem(g, decl.univs.len(), &node) {
                    self.sem.locals[idx as usize] = Rc::new(ItemSem {
                        univ: decl.univs.len(),
                        sig: arity,
                        body: SemBody::Ind(Rc::new(is)),
                    });
                }
            }
            self.register_dual(&decl.name, LocalTarget::Item(g));
            self.register_dual(rec, LocalTarget::Rec(g));
            for (c, cn) in decl.ctors.iter().enumerate() {
                self.register_dual(&cn.name, LocalTarget::Ctor(g, c as u16));
            }
        } else {
            let ty = self.ast_to_tm(&decl.univs, None, &mut sc, &decl.ty)?;
            let sig_t = wrap_pi(&ptys, ty);
            let sem_body = match (&decl.value, decl.body) {
                (Some(v), BodyKind::Shown) => match self.ast_to_tm(&decl.univs, None, &mut sc, v) {
                    Ok(vtm) => SemBody::Def(wrap_lam(&ptys, vtm)),
                    Err(_) => SemBody::Opaque,
                },
                _ => SemBody::Opaque,
            };
            self.sem.locals.push(Rc::new(ItemSem {
                univ: decl.univs.len(),
                sig: sig_t,
                body: sem_body,
            }));
            self.register_dual(&decl.name, LocalTarget::Item(g));
        }
        self.local_items.push(names);
        Ok(())
    }

    pub(super) fn register_dual(&mut self, n: &DualName, t: LocalTarget) {
        self.local_names.insert(n.zh.clone(), t);
        if n.en != n.zh {
            self.local_names.insert(n.en.clone(), t);
        }
    }

    pub(super) fn resolve(&self, name: &str) -> Option<LocalTarget> {
        if let Some(&t) = self.local_names.get(name) {
            return Some(t);
        }
        match self.table.lookup(name)? {
            NameRef::Item { face, item } => Some(LocalTarget::Item(GRef::Ext(face, item.0))),
            NameRef::Ctor { face, item, ctor } => Some(LocalTarget::Ctor(GRef::Ext(face, item.0), ctor)),
            NameRef::Rec { face, item } => Some(LocalTarget::Rec(GRef::Ext(face, item.0))),
        }
    }

    pub(super) fn resolve_item_sig(&mut self, name: &str, pos: usize) -> R<T> {
        match self.resolve(name) {
            Some(LocalTarget::Item(g)) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .sig
                .clone()),
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, format!("未找到声明「{}」", name))),
        }
    }

    pub(super) fn resolve_item_univ_count(&mut self, name: &str, pos: usize) -> R<usize> {
        match self.resolve(name) {
            Some(LocalTarget::Item(g)) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .univ),
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, format!("未找到声明「{}」", name))),
        }
    }

    pub(super) fn resolve_fillback_univs(&mut self, orig_name: &str, gen_name: &str, pos: usize) -> R<(usize, usize)> {
        let ou = self.resolve_item_univ_count(orig_name, pos)?;
        let gu = self.resolve_item_univ_count(gen_name, pos)?;
        if gu != 0 && gu != ou {
            return Err(GeneralError::new(
                "E-GEN-FILLBACK",
                pos,
                format!(
                    "回填核对宇宙阶参数个数不匹配：「{}」需 {} 个，「{}」需 {} 个",
                    orig_name, ou, gen_name, gu
                ),
            ));
        }
        Ok((ou, gu))
    }

    pub(super) fn eval_level_ast(&self, univs: &[String], l: &LevelAst, pos: usize) -> R<Level> {
        Ok(match l {
            LevelAst::Zero => Level::Zero,
            LevelAst::Lit(n) => level_literal(*n).map_err(|m| GeneralError::new("E-GEN-LEVEL", pos, m))?,
            LevelAst::Succ(a) => Level::succ(self.eval_level_ast(univs, a, pos)?),
            LevelAst::Max(a, b) => Level::max(
                self.eval_level_ast(univs, a, pos)?,
                self.eval_level_ast(univs, b, pos)?,
            ),
            LevelAst::IMax(a, b) => Level::imax(
                self.eval_level_ast(univs, a, pos)?,
                self.eval_level_ast(univs, b, pos)?,
            ),
            LevelAst::Param(p) => match univs.iter().position(|u| u == p) {
                Some(i) => Level::Param(i as u16),
                None => return Err(GeneralError::new("E-GEN-LEVEL", pos, format!("未知宇宙阶参数「{}」", p))),
            },
        })
    }

    pub(super) fn lower_level(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        l: &GenLevel,
        pos: usize,
    ) -> R<(LevelAst, Level)> {
        match l {
            GenLevel::Concrete(ast) => {
                let lv = self.eval_level_ast(univs, ast, pos)?;
                Ok((ast.clone(), lv))
            }
            GenLevel::Succ(a) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                Ok((LevelAst::Succ(Box::new(aa)), Level::succ(al)))
            }
            GenLevel::Max(a, b) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level(univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::Max(Box::new(aa), Box::new(ba)), Level::max(al, bl)))
            }
            GenLevel::IMax(a, b) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level(univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::IMax(Box::new(aa), Box::new(ba)), Level::imax(al, bl)))
            }
            GenLevel::InferOf(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty = self
                    .sem
                    .infer(&mut sc.ctx, &tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省阶推断类型失败: {m}")))?;
                let lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省阶推断宇宙阶失败: {m}")))?;
                let ast = level_to_ast(&lv, univs)
                    .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e))?;
                Ok((ast, lv))
            }
            GenLevel::InferSortOf(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &tm)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省型阶推断宇宙阶失败: {m}")))?;
                let ast = level_to_ast(&lv, univs)
                    .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e))?;
                Ok((ast, lv))
            }
            GenLevel::Omitted => Err(GeneralError::new(
                "E-GEN-OMIT",
                pos,
                "省略宇宙阶仅可在双向推演路径中推断",
            )),
        }
    }

    pub(super) fn build_target(&mut self, name: &str, t: LocalTarget, levels: Option<Vec<Level>>, pos: usize) -> R<T> {
        let want = match t {
            LocalTarget::Item(g) => self.sem.item(g).map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?.univ,
            LocalTarget::Ctor(g, _) => self.sem.ind(g).map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?.univ,
            LocalTarget::Rec(g) => self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .rec_levels(),
        };
        let ls: Rc<[Level]> = match levels {
            None if want == 0 => Rc::from(Vec::new()),
            None => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{}」需要 {} 个宇宙阶参数，请用 `(@ {} ...)` 显式给出", name, want, name),
                ));
            }
            Some(v) if v.len() == want => v.into(),
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{}」需要 {} 个宇宙阶参数，实给 {} 个", name, want, v.len()),
                ));
            }
        };
        Ok(mk(match t {
            LocalTarget::Item(g) => Tm::Const(g, ls),
            LocalTarget::Ctor(g, c) => Tm::Ctor(g, c, ls),
            LocalTarget::Rec(g) => Tm::Rec(g, ls),
        }))
    }

    pub(super) fn lower_word(&mut self, self_ind: Option<&DualName>, name: &str, pos: usize) -> R<T> {
        if self_ind.is_some_and(|s| s.is(name)) {
            return Ok(mk(Tm::SelfInd));
        }
        let Some(tg) = self.resolve(name) else {
            return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{}」", name)));
        };
        self.build_target(name, tg, None, pos)
    }

    pub(super) fn lower_term(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &GenTerm,
        pos: usize,
    ) -> R<(Term, T)> {
        match t {
            GenTerm::Prop => Ok((Term::Prop, mk(Tm::Sort(Level::Zero)))),
            GenTerm::Type(l) => {
                let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                Ok((Term::Type(la), mk(Tm::Sort(Level::succ(lv)))))
            }
            GenTerm::Sort(l) => {
                let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                Ok((Term::Sort(la), mk(Tm::Sort(lv))))
            }
            GenTerm::Ident(name) | GenTerm::Word(name) => match sc.word(t) {
                Some((_, Some(i))) => Ok((sc.at(i), mk(Tm::Var(i)))),
                _ => Ok((Term::Ident(name.clone()), self.lower_word(self_ind, name, pos)?)),
            },
            GenTerm::Slot(s) => Err(GeneralError::new(
                "E-GEN-SYNTAX",
                pos,
                format!("未展开的占位符〔{}〕", s),
            )),
            GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => self.lower_term(univs, self_ind, sc, e, pos),
            GenTerm::Change { what, .. } => Err(not_stated(what, pos)),
            GenTerm::Inst { name, levels } => {
                let mut ast_ls = Vec::with_capacity(levels.len());
                let mut lvs = Vec::with_capacity(levels.len());
                for l in levels {
                    let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                    ast_ls.push(la);
                    lvs.push(lv);
                }
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok((Term::Inst { name: name.clone(), levels: ast_ls }, mk(Tm::SelfInd)));
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{}」", name)));
                };
                let tm = self.build_target(name, tg, Some(lvs), pos)?;
                Ok((Term::Inst { name: name.clone(), levels: ast_ls }, tm))
            }
            GenTerm::Arrow { doms, cod } => {
                let mut ast_doms = Vec::with_capacity(doms.len());
                let mut tm_doms = Vec::with_capacity(doms.len());
                for dm in doms {
                    let (da, dt) = self.lower_term(univs, self_ind, sc, dm, pos)?;
                    sc.push("", dt.clone());
                    ast_doms.push(da);
                    tm_doms.push(dt);
                }
                let res = self.lower_term(univs, self_ind, sc, cod, pos);
                sc.pop(tm_doms.len());
                let (ca, ct) = res?;
                Ok((Term::Arrow { doms: ast_doms, cod: Box::new(ca) }, wrap_pi(&tm_doms, ct)))
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                let is_pi = matches!(t, GenTerm::Forall { .. });
                let mut ast_bs = Vec::with_capacity(binders.len());
                let mut tm_ds = Vec::with_capacity(binders.len());
                for b in binders {
                    let (ta, tt) = self.lower_term(univs, self_ind, sc, &b.ty, pos)?;
                    let name = sc.push(&b.name, tt.clone());
                    ast_bs.push(Binder { name, ty: ta });
                    tm_ds.push(tt);
                }
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(tm_ds.len());
                let (ba, bt) = res?;
                if is_pi {
                    Ok((Term::Forall { binders: ast_bs, body: Box::new(ba) }, wrap_pi(&tm_ds, bt)))
                } else {
                    Ok((Term::Fun { binders: ast_bs, body: Box::new(ba) }, wrap_lam(&tm_ds, bt)))
                }
            }
            GenTerm::App { head, args } => {
                if let Some((name, None)) = sc.word(head) {
                    if let Some(res) = self.try_lower_eq_sugar(univs, self_ind, sc, name, args, pos)? {
                        return Ok(res);
                    }
                }
                let (ha, mut ht) = self.lower_term(univs, self_ind, sc, head, pos)?;
                let mut ast_args = Vec::with_capacity(args.len());
                for a in args {
                    let (aa, at) = self.lower_term(univs, self_ind, sc, a, pos)?;
                    ht = app(ht, at);
                    ast_args.push(aa);
                }
                Ok((Term::App { head: Box::new(ha), args: ast_args }, ht))
            }
            GenTerm::Let { name, ty, val, body, .. } => {
                let (ta, tt) = self.lower_term(univs, self_ind, sc, ty, pos)?;
                let (va, vt) = self.lower_term(univs, self_ind, sc, val, pos)?;
                let name = sc.push_let(name, tt.clone(), vt.clone());
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(1);
                let (ba, bt) = res?;
                Ok((
                    Term::Let {
                        name,
                        ty: Box::new(ta),
                        val: Box::new(va),
                        body: Box::new(ba),
                    },
                    mk(Tm::Let(tt, vt, bt)),
                ))
            }
            GenTerm::Fix { name, ty, body, .. } => {
                let (ta, tt) = self.lower_term(univs, self_ind, sc, ty, pos)?;
                let name = sc.push(name, tt.clone());
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(1);
                let (ba, bt) = res?;
                Ok((
                    Term::Fix { name, ty: Box::new(ta), body: Box::new(ba) },
                    mk(Tm::Fix(tt, bt)),
                ))
            }
            GenTerm::Match { scrutinee, convoy, motive, arms } => {
                let (sa, s_tm) = self.lower_term(univs, self_ind, sc, scrutinee, pos)?;
                let (ma, m_tm) = self.lower_term(univs, self_ind, sc, motive, pos)?;
                self.lower_match_gen(univs, self_ind, sc, sa, ma, &s_tm, &m_tm, convoy, arms, pos)
            }
            GenTerm::InferType(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty = self
                    .sem
                    .infer(&mut sc.ctx, &tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省型推断失败: {m}")))?;
                let ast = self.tm_to_ast(&ty, &sc.names, univs, pos)?;
                Ok((ast, ty))
            }
            GenTerm::InferCtx(ty_expr) => {
                let (_, want_ty) = self.lower_term(univs, self_ind, sc, ty_expr, pos)?;
                let mut matches = Vec::new();
                for i in sc.in_sight() {
                    let at = sc.names.len() - 1 - i as usize;
                    let lifted = shift(&sc.ctx[at].ty, i + 1, 0, 0, self.sem.steps())
                        .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                    if def_eq_ground(&mut self.sem, &sc.ctx, &lifted, &want_ty)
                        .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?
                    {
                        matches.push((said(&sc.names[at]), i));
                    }
                }
                match matches.len() {
                    1 => Ok((sc.at(matches[0].1), mk(Tm::Var(matches[0].1)))),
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
            GenTerm::InBlank { hidden, said } => {
                let before = sc.step_out_offsets(hidden);
                let r = self.lower_term(univs, self_ind, sc, said, pos);
                sc.unseen = before;
                r
            }
            GenTerm::EqChain { start, steps } => {
                // Lower `起 e0 = e1 由 pf1 = e2 由 pf2 ... 止` to nested `(@ 同传 u) T e0 e_{k-1} e_k acc pf_k`.
                let (e0_ast, e0_tm) = self.lower_term(univs, self_ind, sc, start, pos)?;
                let ty_tm = self
                    .sem
                    .infer(&mut sc.ctx, &e0_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQCHAIN", pos, format!("步证起点类型推断失败: {m}")))?;
                let sort_lvl = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQCHAIN", pos, format!("步证宇宙阶推断失败: {m}")))?;
                let ty_ast = self.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
                let lvl_ast = level_to_ast(&sort_lvl, univs)
                    .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e))?;

                let mut prev_ast = e0_ast.clone();
                let mut acc_ast: Option<Term> = None;
                let mut acc_tm: Option<T> = None;

                let eq_target = self.resolve("同").ok_or_else(|| {
                    GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同」(Eq) 在作用域内")
                })?;

                for st in steps {
                    let (rhs_ast, rhs_tm) = self.lower_term(univs, self_ind, sc, &st.rhs, pos)?;
                    let (pf_ast, pf_tm) = match &st.justification {
                        EqJustification::Proof(pf) => self.lower_term(univs, self_ind, sc, pf, pos)?,
                        EqJustification::DefEq
                        | EqJustification::SymProof(_)
                        | EqJustification::Rewrite { .. }
                        | EqJustification::RewriteChain(_) => {
                            let mut mctx = MetaCtx::new();
                            let out_u = self.lower_eq_chain_bidir(
                                &mut mctx, univs, self_ind, sc, start, steps, pos,
                            )?;
                            let out_tm = mctx
                                .zonk_tm_at(&out_u, sc.ctx.len())
                                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                            let out_ast = self.tm_to_ast(&out_tm, &sc.names, univs, pos)?;
                            return Ok((out_ast, out_tm));
                        }
                    };
                    match acc_ast {
                        None => {
                            // Explicitly annotate step 0 with `e0 = rhs_0` so a single-step
                            // `步证` NEVER silently ignores `start` or `rhs`!
                            let step0_eq_ty_ast = Term::App {
                                head: Box::new(Term::Inst {
                                    name: String::from("同"),
                                    levels: vec![lvl_ast.clone()],
                                }),
                                args: vec![ty_ast.clone(), e0_ast.clone(), rhs_ast.clone()],
                            };
                            let step0 = own_var(&sc.names);
                            let checked_pf_ast = Term::Let {
                                name: step0.clone(),
                                ty: Box::new(step0_eq_ty_ast),
                                val: Box::new(pf_ast),
                                body: Box::new(Term::Ident(step0)),
                            };
                            let eq_head_tm = self.build_target(
                                "同",
                                eq_target,
                                Some(vec![sort_lvl.clone()]),
                                pos,
                            )?;
                            let step0_eq_ty_tm = apps(eq_head_tm, &[ty_tm.clone(), e0_tm.clone(), rhs_tm]);
                            let checked_pf_tm = mk(Tm::Let(step0_eq_ty_tm, pf_tm, mk(Tm::Var(0))));
                            acc_ast = Some(checked_pf_ast);
                            acc_tm = Some(checked_pf_tm);
                        }
                        Some(prev_pf_ast) => {
                            let trans_head = Term::Inst {
                                name: String::from("同传"),
                                levels: vec![lvl_ast.clone()],
                            };
                            let combined = Term::App {
                                head: Box::new(trans_head),
                                args: vec![
                                    ty_ast.clone(),
                                    e0_ast.clone(),
                                    prev_ast.clone(),
                                    rhs_ast.clone(),
                                    prev_pf_ast,
                                    pf_ast,
                                ],
                            };
                            let trans_tm = self.resolve("同传").ok_or_else(|| {
                                GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同传」(eq_trans) 在作用域内")
                            })?;
                            let trans_head_tm = self.build_target("同传", trans_tm, Some(vec![sort_lvl.clone()]), pos)?;
                            let prev_e_tm = self.ast_to_tm(univs, self_ind, sc, &prev_ast)?;
                            let prev_pf_tm = acc_tm.ok_or_else(|| {
                                GeneralError::new("E-GEN-EQCHAIN", pos, "步证缺少前序证明项")
                            })?;
                            let combined_tm = apps(
                                trans_head_tm,
                                &[
                                    ty_tm.clone(),
                                    e0_tm.clone(),
                                    prev_e_tm,
                                    rhs_tm,
                                    prev_pf_tm,
                                    pf_tm,
                                ],
                            );
                            acc_ast = Some(combined);
                            acc_tm = Some(combined_tm);
                        }
                    }
                    prev_ast = rhs_ast;
                }
                let (Some(final_ast), Some(final_tm)) = (acc_ast, acc_tm) else {
                    return Err(GeneralError::new("E-GEN-EQCHAIN", pos, "步证至少需要一个等式步骤"));
                };
                Ok((final_ast, final_tm))
            }
            GenTerm::RuleCall { rule, args } => {
                let Some(def) = self.rules.get(rule) else {
                    return Err(GeneralError::new("E-GEN-RULE", pos, format!("未知推法「{}」", rule)));
                };
                if let Some(body) = &def.body {
                    if args.len() != def.params.len() {
                        return Err(GeneralError::new(
                            "E-GEN-RULE",
                            pos,
                            format!("推法「{}」需要 {} 个实参，实给 {} 个", rule, def.params.len(), args.len()),
                        ));
                    }
                    let mut env = BTreeMap::new();
                    for (p, a) in def.params.iter().zip(args) {
                        env.insert(p.clone(), a.clone());
                    }
                    let expanded = instantiate_template(body, &env);
                    self.lower_term(univs, self_ind, sc, &expanded, pos)
                } else {
                    // Direct application of the backing kernel theorem.
                    let head = GenTerm::Word(def.theorem.clone());
                    let call = if args.is_empty() {
                        head
                    } else {
                        GenTerm::App { head: Box::new(head), args: args.clone() }
                    };
                    self.lower_term(univs, self_ind, sc, &call, pos)
                }
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                self.lower_unpack(univs, self_ind, sc, scrutinee, binders, body, pos)
            }
            GenTerm::Hole
            | GenTerm::Omitted
            | GenTerm::Construct(_)
            | GenTerm::Refl
            | GenTerm::Rfl
            | GenTerm::Simp { .. }
            | GenTerm::Omega { .. }
            | GenTerm::By(_)
            | GenTerm::Rewrite { .. }
            | GenTerm::RewriteChain { .. } => {
                let mut mctx = MetaCtx::new();
                let out_u = self.lower_term_bidir(&mut mctx, univs, self_ind, sc, t, None, pos)?;
                let out_tm = mctx
                    .zonk_tm_at(&out_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let out_ast = self.tm_to_ast(&out_tm, &sc.names, univs, pos)?;
                Ok((out_ast, out_tm))
            }
        }
    }

}

impl<'v> Lowerer<'v> {

    pub(super) fn ast_to_tm(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &Term,
    ) -> R<T> {
        match t {
            Term::Prop => Ok(mk(Tm::Sort(Level::Zero))),
            Term::Type(l) => Ok(mk(Tm::Sort(Level::succ(self.eval_level_ast(univs, l, 0)?)))),
            Term::Sort(l) => Ok(mk(Tm::Sort(self.eval_level_ast(univs, l, 0)?))),
            Term::Ident(n) => match sc.names.iter().rev().position(|v| v == n) {
                Some(i) => Ok(mk(Tm::Var(i as u32))),
                None => self.lower_word(self_ind, n, 0),
            },
            Term::Inst { name, levels } => {
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(mk(Tm::SelfInd));
                }
                let lvs = levels
                    .iter()
                    .map(|l| self.eval_level_ast(univs, l, 0))
                    .collect::<R<Vec<_>>>()?;
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", 0, format!("未绑定名称「{}」", name)));
                };
                self.build_target(name, tg, Some(lvs), 0)
            }
            Term::Arrow { doms, cod } => {
                let mut ds = Vec::with_capacity(doms.len());
                for d in doms {
                    let dt = self.ast_to_tm(univs, self_ind, sc, d)?;
                    sc.push("", dt.clone());
                    ds.push(dt);
                }
                let c = self.ast_to_tm(univs, self_ind, sc, cod);
                sc.pop(ds.len());
                Ok(wrap_pi(&ds, c?))
            }
            Term::Forall { binders, body } | Term::Fun { binders, body } => {
                let is_pi = matches!(t, Term::Forall { .. });
                let mut ds = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = self.ast_to_tm(univs, self_ind, sc, &b.ty)?;
                    sc.enter(&b.name, dt.clone(), None);
                    ds.push(dt);
                }
                let b = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(ds.len());
                Ok(if is_pi { wrap_pi(&ds, b?) } else { wrap_lam(&ds, b?) })
            }
            Term::App { head, args } => {
                let mut f = self.ast_to_tm(univs, self_ind, sc, head)?;
                for a in args {
                    let x = self.ast_to_tm(univs, self_ind, sc, a)?;
                    f = app(f, x);
                }
                Ok(f)
            }
            Term::Let { name, ty, val, body } => {
                let tt = self.ast_to_tm(univs, self_ind, sc, ty)?;
                let vt = self.ast_to_tm(univs, self_ind, sc, val)?;
                sc.enter(name, tt.clone(), Some(vt.clone()));
                let bt = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(1);
                Ok(mk(Tm::Let(tt, vt, bt?)))
            }
            Term::Fix { name, ty, body } => {
                let tt = self.ast_to_tm(univs, self_ind, sc, ty)?;
                sc.enter(name, tt.clone(), None);
                let bt = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(1);
                Ok(mk(Tm::Fix(tt, bt?)))
            }
            Term::Match { scrutinee, motive, arms } => {
                let s_tm = self.ast_to_tm(univs, self_ind, sc, scrutinee)?;
                let m_tm = self.ast_to_tm(univs, self_ind, sc, motive)?;
                self.lower_match_ast(univs, self_ind, sc, &s_tm, &m_tm, arms, 0)
            }
        }
    }

    /// Convert a kernel `T` back into a surface `Term` (supporting both external
    /// committed items and current-chapter local items).
    pub(super) fn tm_to_ast(&mut self, t: &T, names: &[String], univs: &[String], pos: usize) -> R<Term> {
        self.tm_to_ast_with_self(t, names, univs, None, pos)
    }

    pub(super) fn tm_to_ast_with_self(
        &mut self,
        t: &T,
        names: &[String],
        univs: &[String],
        self_name: Option<&str>,
        pos: usize,
    ) -> R<Term> {
        let mut scope = names.to_vec();
        let mut steps = 0u64;
        self.tm_to_ast_d(t, &mut scope, univs, self_name, 0, &mut steps, pos)
    }

    pub(super) fn resolve_gref_name(&self, g: GRef, ctor: Option<u16>, is_rec: bool, pos: usize) -> R<String> {
        let inames = match g {
            GRef::Local(i) => self
                .local_items
                .get(i as usize)
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("本篇项 {} 缺失", i)))?,
            GRef::Ext(face, i) => self
                .table
                .item_names(face, ItemIdx(i))
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("外部项 {} 缺失", i)))?,
        };
        if is_rec {
            inames
                .rec
                .as_ref()
                .map(|r| r.zh.clone())
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, "缺少归名"))
        } else if let Some(c) = ctor {
            inames
                .ctors
                .get(c as usize)
                .map(|cn| cn.name.zh.clone())
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, "构造子名缺失"))
        } else {
            Ok(inames.name.zh.clone())
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn tm_to_ast_d(
        &mut self,
        t: &T,
        names: &mut Vec<String>,
        univs: &[String],
        self_name: Option<&str>,
        d: u32,
        steps: &mut u64,
        pos: usize,
    ) -> R<Term> {
        let d = deeper(d).map_err(|m| GeneralError::new("E-GEN-DEPTH", pos, m))?;
        tick(steps).map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
        let ref_ast = |name: String, ls: &[Level]| -> R<Term> {
            if ls.is_empty() {
                Ok(Term::Ident(name))
            } else {
                let levels = ls
                    .iter()
                    .map(|l| level_to_ast(l, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e)))
                    .collect::<R<Vec<_>>>()?;
                Ok(Term::Inst { name, levels })
            }
        };
        Ok(match &**t {
            Tm::Sort(Level::Zero) => Term::Prop,
            Tm::Sort(Level::Succ(inner)) => Term::Type(
                level_to_ast(inner, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e))?,
            ),
            Tm::Sort(l) => Term::Sort(
                level_to_ast(l, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e))?,
            ),
            Tm::Var(i) => {
                let idx = names
                    .len()
                    .checked_sub(*i as usize + 1)
                    .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("变量索引 {} 越界", i)))?;
                Term::Ident(names[idx].clone())
            }
            Tm::Const(g, ls) => ref_ast(self.resolve_gref_name(*g, None, false, pos)?, ls)?,
            Tm::Ctor(g, c, ls) => ref_ast(self.resolve_gref_name(*g, Some(*c), false, pos)?, ls)?,
            Tm::Rec(g, ls) => ref_ast(self.resolve_gref_name(*g, None, true, pos)?, ls)?,
            Tm::SelfInd => {
                let Some(sn) = self_name else {
                    return Err(GeneralError::new("E-GEN-OMIT", pos, "SelfInd 不可导出"));
                };
                Term::Ident(String::from(sn))
            }
            Tm::App(..) => {
                let (h, args) = spine(t);
                let head = Box::new(self.tm_to_ast_d(&h, names, univs, self_name, d, steps, pos)?);
                let args = args
                    .iter()
                    .map(|a| self.tm_to_ast_d(a, names, univs, self_name, d, steps, pos))
                    .collect::<R<Vec<_>>>()?;
                Term::App { head, args }
            }
            Tm::Pi(a, b) => {
                let dom = self.tm_to_ast_d(a, names, univs, self_name, d, steps, pos)?;
                let dep = has_var(b, 0, 0, steps).map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                if dep {
                    let bn = own_var(names);
                    names.push(bn.clone());
                    let body = self.tm_to_ast_d(b, names, univs, self_name, d, steps, pos);
                    names.pop();
                    Term::Forall { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
                } else {
                    names.push(String::new());
                    let cod = self.tm_to_ast_d(b, names, univs, self_name, d, steps, pos);
                    names.pop();
                    Term::Arrow { doms: vec![dom], cod: Box::new(cod?) }
                }
            }
            Tm::Lam(a, b) => {
                let dom = self.tm_to_ast_d(a, names, univs, self_name, d, steps, pos)?;
                let bn = own_var(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, self_name, d, steps, pos);
                names.pop();
                Term::Fun { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
            }
            Tm::Let(a, v, b) => {
                let ty = self.tm_to_ast_d(a, names, univs, self_name, d, steps, pos)?;
                let val = self.tm_to_ast_d(v, names, univs, self_name, d, steps, pos)?;
                let bn = own_var(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, self_name, d, steps, pos);
                names.pop();
                Term::Let { name: bn, ty: Box::new(ty), val: Box::new(val), body: Box::new(body?) }
            }
            Tm::Fix(a, b) => {
                let ty = self.tm_to_ast_d(a, names, univs, self_name, d, steps, pos)?;
                let bn = own_var(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, self_name, d, steps, pos);
                names.pop();
                Term::Fix { name: bn, ty: Box::new(ty), body: Box::new(body?) }
            }
        })
    }
}
