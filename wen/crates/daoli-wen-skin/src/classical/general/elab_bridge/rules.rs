//! Derived inference rules (`推曰`), transitive `Posited` dependency audits,
//! theorem auditing, and G6 unused-hypothesis rejection.

use super::*;

impl GeneralSession {
    // ------------------------------------------------------------ 推曰 (derived rules + G6 unused hyp check)

    pub(super) fn register_derived_rule(
        &mut self,
        prior_decls: &[DeclAst],
        name: String,
        theorem: String,
        params: Vec<String>,
        body: Option<GenTerm>,
        pos: usize,
    ) -> R<()> {
        if self.derived_rules.contains_key(&name) {
            return Err(GeneralError::new(
                "E-GEN-RULE-CONFLICT",
                pos,
                format!("推法「{}」已定义，不得重复声明", name),
            ));
        }

        // Locate backing theorem in current chapter OR committed store, verify it is
        // proved (NOT Body::Posited!), and check G6: no declared Prop hypothesis may be unused!
        let (theorem_univs, hypothesis_count, theorem_dual) =
            self.audit_rule_theorem(prior_decls, &theorem, pos)?;

        // Audit custom rule template body (BUG-2): reject duplicate params, undeclared
        // slots, bodies that ignore `theorem`, or bodies smuggling a `Posited` item.
        if let Some(b) = &body {
            let mut seen_params = BTreeSet::new();
            for p in &params {
                if !seen_params.insert(p.as_str()) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE",
                        pos,
                        format!("推法「{}」的参数「{}」重复声明", name, p),
                    ));
                }
            }
            let mut used_slots = BTreeSet::new();
            collect_slots(b, &mut used_slots);
            for s in &used_slots {
                if !seen_params.contains(s.as_str()) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE",
                        pos,
                        format!("推法「{}」展开式引用了未声明的占位符「{}」", name, s),
                    ));
                }
            }
            // Audit the unreduced source for posited dependencies, even in dead code.
            let mut refs = Around::default();
            free_idents(b, &BTreeSet::new(), &mut refs);
            // What comes later could rest on anything, also on this very rule.
            let to_come = refs.names.iter()
                .find(|r| find_prior_decl_idx(prior_decls, r).is_none() && self.table.lookup(r).is_none())
                .or_else(|| refs.rules.iter().find(|r| !self.derived_rules.contains_key(*r)));
            if let Some(r) = to_come {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNKNOWN",
                    pos,
                    format!("推法「{name}」展开式里的「{r}」此时尚未定义，无从核对其根据"),
                ));
            }
            for r in &refs.names {
                if let Some(ax) = self.find_posited_dep(prior_decls, r) {
                    let msg = if &ax == r {
                        format!(
                            "推法「{}」展开式夹带了无证公设（立）「{}」，不得充作推法根据",
                            name, r
                        )
                    } else {
                        format!(
                            "推法「{}」展开式引用「{}」，其传递依赖于无证公设（立）「{}」，不得充作推法根据",
                            name, r, ax
                        )
                    };
                    return Err(GeneralError::new("E-GEN-RULE-UNPROVED", pos, msg));
                }
            }
            let mut lowerer = self.build_lowerer(prior_decls)?;
            let mut audit = TemplateUsage { lowerer: &mut lowerer, theorem: &theorem_dual, params: &params, bound: Vec::new() };
            let used = audit.check(b).map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
            if !used[0] {
                return Err(GeneralError::new(
                    "E-GEN-RULE", pos,
                    format!("推法「{name}」的展开式化简后未引用所依律「{theorem}」"),
                ));
            }
            for (p, live) in params.iter().zip(&used[1..]) {
                if !live {
                    return Err(GeneralError::new(
                        "E-GEN-RULE", pos,
                        format!("推法「{name}」的展开式化简后未使用参数「{p}」"),
                    ));
                }
            }
        } else if !params.is_empty() {
            return Err(GeneralError::new(
                "E-GEN-RULE",
                pos,
                format!("推法「{}」声明了参数列表却未给出 `:=` 展开式（禁止静默忽略参数）", name),
            ));
        }

        self.derived_rules.insert(
            name.clone(),
            DerivedRule { name, theorem, params, body: body.as_ref().map(close_template), theorem_univs, hypothesis_count },
        );
        Ok(())
    }

    /// Resolve `name` (in `prior_decls` or committed `store`) and walk its full
    /// transitive dependency cone (both signatures and bodies, same-chapter and
    /// cross-chapter), returning the name of the first `Body::Posited` item found.
    pub(super) fn find_posited_dep(&self, prior_decls: &[DeclAst], name: &str) -> Option<String> {
        self.posited_deps(prior_decls, [name].into_iter()).into_iter().next()
    }

    /// The names of all `Body::Posited` items that one of `names` rests on, in that way.
    pub(super) fn posited_deps<'n>(&self, prior_decls: &[DeclAst], names: impl Iterator<Item = &'n str>) -> Vec<String> {
        let mut visited_local: BTreeSet<usize> = BTreeSet::new();
        let mut visited_store: BTreeSet<(FaceId, u16)> = BTreeSet::new();
        let mut found = Vec::new();
        for name in names {
            self.posited_deps_of(prior_decls, name, &mut visited_local, &mut visited_store, &mut found);
        }
        found
    }

    pub(super) fn posited_deps_of(
        &self,
        prior_decls: &[DeclAst],
        name: &str,
        visited_local: &mut BTreeSet<usize>,
        visited_store: &mut BTreeSet<(FaceId, u16)>,
        found: &mut Vec<String>,
    ) {
        if let Some(idx) = find_prior_decl_idx(prior_decls, name) {
            if !visited_local.insert(idx) {
                return;
            }
            let d = &prior_decls[idx];
            if d.body == BodyKind::Posited || (d.rec_name.is_none() && d.value.is_none()) {
                found.push(d.name.zh.clone());
            }
            let mut refs = BTreeSet::new();
            collect_decl_free_refs(d, &mut refs);
            for r in refs {
                self.posited_deps_of(prior_decls, &r, visited_local, visited_store, found);
            }
            return;
        }
        let (face, item) = match self.table.lookup(name) {
            Some(NameRef::Item { face, item } | NameRef::Ctor { face, item, .. } | NameRef::Rec { face, item }) => (face, item),
            None => return,
        };
        if let Some(zi) = self.store.get(face) {
            self.posited_in_unit(zi.items(), zi.nodes(), zi.imports(), Some(face), None, item, visited_store, found);
        }
    }

    /// Walk the full transitive dependency cone of a committed store item
    /// `(root_face, root_item)`, returning the first `Body::Posited` item name found.
    pub(crate) fn find_posited_in_store_cone(
        &self,
        root_face: FaceId,
        root_item: ItemIdx,
    ) -> Option<String> {
        let zi = self.store.get(root_face)?;
        let mut visited_store: BTreeSet<(FaceId, u16)> = BTreeSet::new();
        let mut found = Vec::new();
        self.posited_in_unit(
            zi.items(),
            zi.nodes(),
            zi.imports(),
            Some(root_face),
            None,
            root_item,
            &mut visited_store,
            &mut found,
        );
        found.into_iter().next()
    }

    /// Iterative O(V+E) transitive `Body::Posited` audit over a sealed unit's
    /// `Xing` DAG (follows `visit_locals`, `visit_items`, and `visit_imports`
    /// into committed `Store` units, inspecting BOTH `sig` and `body`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn posited_in_unit(
        &self,
        items: &[daoli_wen_ti::ItemMeta],
        nodes: &[Xing],
        imports: &[daoli_wen_ti::Import],
        self_face: Option<FaceId>,
        local_decls: Option<&[DeclAst]>,
        root_item: ItemIdx,
        visited_store: &mut BTreeSet<(FaceId, u16)>,
        found: &mut Vec<String>,
    ) {
        use daoli_wen_ti::Node;
        let mut local_queue: Vec<ItemIdx> = vec![root_item];
        let mut visited_local: BTreeSet<u16> = BTreeSet::new();
        let mut visited_nodes: Vec<bool> = vec![false; nodes.len()];
        let mut node_stack: Vec<u32> = Vec::new();
        let mut ext_deps: Vec<(FaceId, ItemIdx)> = Vec::new();

        let item_display = |idx: ItemIdx| -> String {
            if let Some(f) = self_face {
                if let Some(n) = self.table.item_names(f, idx) {
                    return n.name.zh.clone();
                }
            }
            if let Some(ds) = local_decls {
                if let Some(d) = ds.get(idx.0 as usize) {
                    return d.name.zh.clone();
                }
            }
            format!("#{}", idx.0)
        };

        while let Some(it) = local_queue.pop() {
            if !visited_local.insert(it.0) {
                continue;
            }
            if let Some(f) = self_face {
                if !visited_store.insert((f, it.0)) {
                    continue;
                }
            }
            let Some(meta) = items.get(it.0 as usize) else {
                continue;
            };
            if matches!(meta.body, Body::Posited) {
                found.push(item_display(it));
            }
            node_stack.push(meta.sig.0);
            if let Body::Shown(l) | Body::Hidden(l) = meta.body {
                node_stack.push(l.0);
            }
            while let Some(nid) = node_stack.pop() {
                let ni = nid as usize;
                if ni >= nodes.len() || visited_nodes[ni] {
                    continue;
                }
                visited_nodes[ni] = true;
                let node = &nodes[ni];
                node.visit_locals(&mut |l| node_stack.push(l.0));
                node.visit_items(&mut |dep_it| local_queue.push(dep_it));
                node.visit_imports(&mut |imp_idx| {
                    if let Some(imp) = imports.get(imp_idx.0 as usize) {
                        ext_deps.push((imp.face, imp.item));
                    }
                });
            }
        }

        for (dep_face, dep_item) in ext_deps {
            if visited_store.contains(&(dep_face, dep_item.0)) {
                continue;
            }
            if let Some(zi) = self.store.get(dep_face) {
                self.posited_in_unit(
                    zi.items(),
                    zi.nodes(),
                    zi.imports(),
                    Some(dep_face),
                    None,
                    dep_item,
                    visited_store,
                    found,
                );
            }
        }
    }

    /// Audit that `theorem` is an existing, proved (transitively non-posited) theorem
    /// whose proof body genuinely uses EVERY declared proposition hypothesis (G6).
    pub(super) fn audit_rule_theorem(&self, prior_decls: &[DeclAst], theorem: &str, pos: usize) -> R<(usize, usize, DualName)> {
        // Case 1: declared earlier in the current chapter.
        if let Some(idx) = prior_decls.iter().position(|d| d.name.is(theorem)) {
            let decl = &prior_decls[idx];
            if decl.body == BodyKind::Posited || decl.value.is_none() {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!("推法所依「{}」系无证公设（立），不得充作推法根据", theorem),
                ));
            }
            // Elaborate the partial unit up through `idx` so we inspect the real kernel nodes!
            let partial = UnitAst {
                id: String::from("__AUDIT_RULE__"),
                zh_label: String::from("审推"),
                en_label: String::from("AuditRule"),
                stratum: None,
                decls: prior_decls[..=idx].to_vec(),
            };
            let elab = elaborate_unit(self.store.view(), &self.table, &partial)
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, format!("审核推法「{}」失败: {e}", theorem)))?;
            let mut fuel = Fuel::new(STEP_BUDGET);
            <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &self.store.view(), &elab.candidate, &mut fuel)
                .map_err(|e| {
                    GeneralError::new(
                        "E-GEN-RULE-ILLTYPED",
                        pos,
                        format!("推法所依「{}」未通过内核核验: {:?}", theorem, e),
                    )
                })?;
            let zi = &elab.candidate;
            let mut found = Vec::new();
            self.posited_in_unit(
                zi.items(),
                zi.nodes(),
                zi.imports(),
                None,
                Some(&prior_decls[..=idx]),
                ItemIdx(idx as u16),
                &mut BTreeSet::new(),
                &mut found,
            );
            if let Some(ax) = found.into_iter().next() {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!(
                        "推法所依「{}」传递依赖于无证公设（立）「{}」，不得充作推法根据",
                        theorem, ax
                    ),
                ));
            }
            let meta = &zi.items()[idx];
            let nodes = decode(zi.nodes(), zi.imports(), None)
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
            let sig = nodes.0[meta.sig.0 as usize]
                .term()
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
                .clone();
            let body_loc = match meta.body {
                Body::Shown(l) | Body::Hidden(l) => l,
                Body::Posited => {
                    return Err(GeneralError::new(
                        "E-GEN-RULE-UNPROVED",
                        pos,
                        format!("推法所依「{}」无证明体", theorem),
                    ));
                }
            };
            let body = nodes.0[body_loc.0 as usize]
                .term()
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
                .clone();
            let mut l = self.build_lowerer(&prior_decls[..idx])?;
            let hyps = check_hypotheses_used(&mut l.sem, &sig, &body, theorem, pos)?;
            return Ok((decl.univs.len(), hyps, decl.name.clone()));
        }

        // Case 2: already admitted in the store.
        let Some((face, item_idx)) = self.table.item_by_name(theorem) else {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNKNOWN",
                pos,
                format!("推法所依已证律「{}」尚未定义或未入库", theorem),
            ));
        };
        let zi = self
            .store
            .get(face)
            .ok_or_else(|| GeneralError::new("E-GEN-RULE", pos, "引用单元不在核库中"))?;
        let meta = zi
            .items()
            .get(item_idx.0 as usize)
            .ok_or_else(|| GeneralError::new("E-GEN-RULE", pos, "引用项索引越界"))?;
        let body_loc = match meta.body {
            Body::Shown(l) | Body::Hidden(l) => l,
            Body::Posited => {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!("推法所依「{}」系无证公设（立），不得充作推法根据", theorem),
                ));
            }
        };
        if let Some(ax) = self.find_posited_in_store_cone(face, item_idx) {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNPROVED",
                pos,
                format!(
                    "推法所依「{}」传递依赖于无证公设（立）「{}」，不得充作推法根据",
                    theorem, ax
                ),
            ));
        }
        let nodes = decode(zi.nodes(), zi.imports(), Some(face))
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
        let sig = nodes.0[meta.sig.0 as usize]
            .term()
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
            .clone();
        let body = nodes.0[body_loc.0 as usize]
            .term()
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
            .clone();
        let mut sem = Sem::new(self.store.view());
        let hyps = check_hypotheses_used(&mut sem, &sig, &body, theorem, pos)?;
        let dual = self
            .table
            .item_names(face, item_idx)
            .map(|n| n.name.clone())
            .unwrap_or_else(|| DualName::new(theorem, theorem));
        Ok((meta.univ_params as usize, hyps, dual))
    }

}

/// Mark telescope variables that survive reduction of this proof. Visit arguments
/// and nested bodies too: reducing only the outermost redex misses dead lets inside
/// an application. Lambda annotations alone are not uses of a premise.
pub(super) fn mark_rule_uses(
    sem: &mut Sem<'_>,
    ctx: &mut Vec<Entry>,
    term: &T,
    used: &mut [bool],
    depth: u32,
) -> Result<(), String> {
    let depth = deeper(depth)?;
    let reduced = sem.whnf(ctx, term)?;
    match &*reduced {
        Tm::Var(i) => {
            let idx = ctx.len().checked_sub(*i as usize + 1)
                .ok_or_else(|| String::from("unbound variable in rule proof"))?;
            if let Some(slot) = used.get_mut(idx) {
                *slot = true;
            }
        }
        Tm::App(f, arg) => {
            mark_rule_uses(sem, ctx, f, used, depth)?;
            mark_rule_uses(sem, ctx, arg, used, depth)?;
        }
        Tm::Lam(ty, body) | Tm::Pi(ty, body) | Tm::Fix(ty, body) => {
            if matches!(&*reduced, Tm::Pi(..)) {
                mark_rule_uses(sem, ctx, ty, used, depth)?;
            }
            ctx.push(Entry { ty: ty.clone(), val: None });
            let result = mark_rule_uses(sem, ctx, body, used, depth);
            ctx.pop();
            result?;
        }
        Tm::Let(..) => return Err(String::from("unreduced let in rule proof")),
        Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {}
    }
    Ok(())
}

/// G6 checks this proof modulo β/ζ, transparent δ and computable ι. An
/// occurrence under an opaque constant is still a citation. This check cannot
/// establish that every proof of the conclusion needs the premise.
fn check_hypotheses_used(
    sem: &mut Sem<'_>,
    sig: &T,
    body: &T,
    theorem: &str,
    pos: usize,
) -> R<usize> {
    let mut ctx: Vec<Entry> = Vec::new();
    let mut cur_sig = sig.clone();
    let mut cur_body = body.clone();
    let mut hypotheses = Vec::new();
    let audit_error = |e| GeneralError::new("E-GEN-RULE", pos, e);
    let mut fuel = Fuel::new(1 << 20);
    // A transparent type alias can hide a premise in the remaining telescope.
    while let Tm::Pi(dom, next_sig) = &*sem.whnf(&ctx, &cur_sig).map_err(audit_error)? {
        let level = sem.sort_of(&mut ctx, dom).map_err(audit_error)?;
        if level_is_always_zero(&level, &mut fuel).map_err(|e| audit_error(format!("{e:?}")))? {
            hypotheses.push(ctx.len());
        }
        // A function-valued proof may not have a syntactic lambda prefix.
        let proof = sem.whnf(&ctx, &cur_body).map_err(audit_error)?;
        cur_body = match &*proof {
            Tm::Lam(_, body) => body.clone(),
            _ => app(shift(&proof, 1, 0, 0, sem.steps()).map_err(audit_error)?, mk(Tm::Var(0))),
        };
        ctx.push(Entry { ty: dom.clone(), val: None });
        cur_sig = next_sig.clone();
    }
    if hypotheses.is_empty() {
        return Ok(0);
    }
    let mut used = vec![false; ctx.len()];
    mark_rule_uses(sem, &mut ctx, &cur_body, &mut used, 0).map_err(audit_error)?;
    for &idx in &hypotheses {
        if !used[idx] {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNUSED-HYP",
                pos,
                format!("推法所依律「{theorem}」的证明体化简后未引用第 {} 个参数（G6）", idx + 1),
            ));
        }
    }
    Ok(hypotheses.len())
}

