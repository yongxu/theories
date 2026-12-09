use alloc::{boxed::Box, format, string::String, vec, vec::Vec};
use daoli_kernel::{
    encode_dcert, infer_type_with_ctx, whnf_with_ctx, CertBundle, ConstId, CtorInput, DeclInput,
    InductiveInput, Level, RoleSlot, Stratum, TaintEffect, Term, Totality,
};

use crate::lex::{syn, Sym, Tok};
use crate::prelude;
use crate::types::{
    is_guitu_sym, stub_eff, Binder, Ctx, Dec, DomEntry, GoalError, GuituEntry, GuituKind,
};

impl Dec {
    fn build_cand(
        &self,
        decl_name: &str,
        allow_self: bool,
        is_struct: bool,
        exp_names: &[String],
    ) -> Vec<(DomEntry, bool)> {
        let mut cand = Vec::new();
        let can_qi = is_struct
            && !exp_names.iter().any(|n| n == "其")
            && !self.domains.iter().any(|d| d.name == "其")
            && !self.names.contains_key("其")
            && decl_name != "其";
        if can_qi {
            cand.push((
                DomEntry {
                    name: String::from("其"),
                    imp: false,
                    role: RoleSlot::Value,
                    eff: TaintEffect::clean_s1(),
                    ty: Term::type0(),
                    span: None,
                },
                true,
            ));
        }
        for d in &self.domains {
            if !exp_names.contains(&d.name) && (!allow_self || d.name != decl_name) {
                cand.push((d.clone(), false));
            }
        }
        cand
    }

    fn rebuild_kept_cand(
        &mut self,
        kept: Vec<(DomEntry, bool)>,
        lps: &[String],
    ) -> Result<Vec<(DomEntry, bool)>, GoalError> {
        let save_pos = self.pos;
        let mut out: Vec<(DomEntry, bool)> = Vec::with_capacity(kept.len());
        let mut tmp_ctx: Ctx = Vec::new();
        for (mut entry, is_qi) in kept {
            if !is_qi {
                if let Some((ts, _te)) = entry.span {
                    self.pos = ts;
                    entry.ty = self.expr(lps, &[], &mut tmp_ctx, None)?;
                }
            }
            tmp_ctx.push((entry.name.clone(), entry.eff.clone(), entry.ty.clone(), None));
            out.push((entry, is_qi));
        }
        self.pos = save_pos;
        Ok(out)
    }

    fn mark_cand_fvs(
        &mut self,
        t: &Term,
        cand_len: usize,
        extra_len: usize,
        used: &mut [bool],
    ) -> Result<(), GoalError> {
        for fv in t.collect_free_vars(&mut self.budget)? {
            if let Some(pos) = (cand_len + extra_len).checked_sub(1 + fv as usize) {
                if pos < cand_len {
                    used[pos] = true;
                }
            }
        }
        Ok(())
    }

    fn close_cand_deps(
        &mut self,
        cand: &[(DomEntry, bool)],
        used: &mut [bool],
    ) -> Result<(), GoalError> {
        for i in (0..cand.len()).rev() {
            if !used[i] || cand[i].1 {
                continue;
            }
            let Some(dom_idx) = self.domains.iter().position(|d| d.name == cand[i].0.name) else {
                continue;
            };
            for fv in cand[i].0.ty.collect_free_vars(&mut self.budget)? {
                if let Some(src_idx) = dom_idx.checked_sub(1 + fv as usize) {
                    if let Some(src_dom) = self.domains.get(src_idx) {
                        if let Some(ci) = cand
                            .iter()
                            .position(|(c, is_q)| !*is_q && c.name == src_dom.name)
                        {
                            used[ci] = true;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn make_cand_lps(&self, own_lps: &[String]) -> Vec<String> {
        let mut out = self.domain_lps.clone();
        for lp in own_lps {
            if !out.contains(lp) {
                out.push(lp.clone());
            }
        }
        out
    }

    fn finish_lps(&self, cand_lps: &[String], own_lps: &[String], lp_used: &[bool]) -> Vec<String> {
        let mut out = Vec::new();
        for (i, lp) in cand_lps.iter().enumerate() {
            if i < self.domain_lps.len() && (lp_used[i] || own_lps.contains(lp)) {
                out.push(lp.clone());
            }
        }
        for lp in own_lps {
            if !out.contains(lp) {
                out.push(lp.clone());
            }
        }
        out
    }

    pub(crate) fn compile(&mut self, guitu: &[GuituEntry]) -> Result<Vec<u8>, GoalError> {
        let root_id = self
            .compile_module(guitu, false, true)?
            .ok_or_else(|| GoalError::new("E-CERT-ROOT-MISMATCH", "missing root declaration"))?;
        Ok(encode_dcert(
            &CertBundle {
                root_id,
                decls: core::mem::take(&mut self.decls),
            },
            &mut self.budget,
        )?)
    }

    pub(crate) fn check_balanced_brackets(&self) -> Result<(), GoalError> {
        let mut st = Vec::new();
        for (i, t) in self.toks.iter().enumerate() {
            match t {
                Tok::S(Sym::LP) => st.push(Sym::RP),
                Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => st.push(Sym::RB),
                Tok::S(Sym::LS) => st.push(Sym::RS),
                Tok::S(s @ (Sym::RP | Sym::RB | Sym::RS)) => {
                    if st.pop() != Some(*s) {
                        return Err(syn(i, "unmatched bracket"));
                    }
                }
                _ => {}
            }
        }
        if !st.is_empty() {
            return Err(syn(self.toks.len(), "unclosed bracket"));
        }
        Ok(())
    }

    pub(crate) fn compile_module(
        &mut self,
        guitu: &[GuituEntry],
        is_graph: bool,
        is_entry: bool,
    ) -> Result<Option<ConstId>, GoalError> {
        self.check_balanced_brackets()?;
        let mut root_id = None;
        while *self.peek() != Tok::Eof {
            while self.eat_s(Sym::Semi) || self.eat_s(Sym::Period) {}
            if *self.peek() == Tok::Eof {
                break;
            }
            if self.domain_scopes.last().is_some_and(|(_, _, br)| *br) && self.eat_s(Sym::RB) {
                let (mut restored, restored_lps, _) = self.domain_scopes.pop().unwrap();
                restored.retain(|d| !self.names.contains_key(&d.name));
                self.domains = restored;
                self.domain_lps = restored_lps;
                continue;
            }
            if self.domain_scopes.last().is_some_and(|(_, _, br)| !*br)
                && self.eat_id(&["止", "出域", "end_domain"])
            {
                let (mut restored, restored_lps, _) = self.domain_scopes.pop().unwrap();
                restored.retain(|d| !self.names.contains_key(&d.name));
                self.domains = restored;
                self.domain_lps = restored_lps;
                continue;
            }
            if self.eat_id(&["出域", "end_domain"]) {
                self.domains.clear();
                self.domain_lps.clear();
                continue;
            }
            if self.eat_id(&["prelude", "序", "引入序"]) {
                prelude::install_prelude(
                    &mut self.env,
                    &mut self.names,
                    &mut self.imps,
                    &mut self.decls,
                    &mut self.next_id,
                    &mut self.budget,
                )?;
                let pnames: Vec<String> = self.names.keys().cloned().collect();
                for pn in pnames {
                    self.shadow_domain(&pn);
                }
                for g in guitu {
                    if g.kind == GuituKind::DomainStub
                        && !self.names.contains_key(&g.symbol)
                        && !self.toks.windows(2).any(|w| {
                            matches!(&w[0], Tok::Id(k) if k == "归图")
                                && matches!(&w[1], Tok::Id(s) if s == &g.symbol)
                        })
                    {
                        let id = self.alloc_id();
                        let d = DeclInput::Def {
                            id,
                            name: g.symbol.clone(),
                            level_params: 0,
                            eff_params: 0,
                            declared_eff: stub_eff(g)?,
                            totality: Totality::Total,
                            ty: Term::type0(),
                            val: Term::prop(),
                            transparent: false,
                            level_constraints: vec![],
                        };
                        self.env.add_decl(d.clone(), &mut self.budget)?;
                        self.decls.push(d);
                        self.names.insert(g.symbol.clone(), id);
                        self.shadow_domain(&g.symbol);
                    }
                }
            } else if self.eat_id(&["引", "import", "导入"]) {
                let dep = self.exp_id()?;
                if !is_graph {
                    return Err(GoalError::new(
                        "E-MODULE-UNKNOWN",
                        format!("module '{}' imported outside encode_goal_graph", dep),
                    ));
                }
                if self.eat_s(Sym::LS) {
                    let _ = self.parse_eff(&[])?;
                    self.exp_s(Sym::RS)?;
                }
            } else if self.eat_id(&["域", "境"]) {
                let mut dlps = self.list(Sym::DotLB, |s| s.exp_id())?.unwrap_or_default();
                if dlps.is_empty() {
                    let dom_end = self.domain_header_end(self.pos);
                    let auto_dlps = self.scan_free_lps_in_span(self.pos, dom_end, &self.domain_lps, &dlps);
                    dlps.extend(auto_dlps);
                }
                let cand_dom_lps = self.make_cand_lps(&dlps);
                let entries = self.parse_dom_entries(&cand_dom_lps)?;
                let scoped = if self.eat_id(&["where", "曰"]) {
                    Some(self.eat_s(Sym::LB))
                } else if self.eat_s(Sym::LB) {
                    Some(true)
                } else {
                    None
                };
                if let Some(braced) = scoped {
                    self.domain_scopes
                        .push((self.domains.clone(), self.domain_lps.clone(), braced));
                }
                self.domain_lps = cand_dom_lps;
                for entry in entries {
                    if self.names.contains_key(&entry.name) {
                        continue;
                    }
                    if let Some(e) = self.domains.iter_mut().find(|d| d.name == entry.name) {
                        *e = entry;
                    } else {
                        self.domains.push(entry);
                    }
                }
            } else if self.eat_id(&["offer", "愿", "reading", "读"]) {
                let is_o = matches!(&self.toks[self.pos - 1], Tok::Id(w) if matches!(w.as_str(), "offer" | "愿"));
                let n = if *self.peek() == Tok::S(Sym::Col)
                    || matches!(self.peek(), Tok::Id(w) if w == "曰")
                {
                    format!("_auto_{}", self.pos)
                } else {
                    self.exp_id()?
                };
                if self.eat_s(Sym::LP) {
                    let mut pd = 1usize;
                    while pd > 0 {
                        match self.bump() {
                            Tok::S(Sym::LP) => pd += 1,
                            Tok::S(Sym::RP) => pd -= 1,
                            Tok::Eof => return Err(syn(self.pos, "unclosed (")),
                            _ => {}
                        }
                    }
                }
                if is_o
                    && if self.eat_s(Sym::LS) {
                        let a = self.eat_id(&["lean_anchor", "锚"]);
                        self.exp_s(Sym::RS)?;
                        a
                    } else {
                        self.eat_id(&["lean_anchor", "锚"])
                    }
                {
                    return Err(GoalError::new("E-FW2-OFFER-LEAN-ANCHOR", n));
                }
                if self.eat_type_sep() || self.eat_id(&["where", "曰"]) {
                    self.bump();
                }
                self.shadow_domain(&n);
                if is_o {
                    self.offers.insert(n);
                } else {
                    self.readings.insert(n);
                }
            } else if self.eat_id(&["归图"]) {
                let (name, lps, eps, decl_eff) = self.sig_head()?;
                if !is_guitu_sym(&name) {
                    return Err(GoalError::new("E-GUITU-MISSING", name));
                }
                if self.names.contains_key(&name) {
                    return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name));
                }
                if let Some(g) = guitu.iter().find(|g| g.symbol == name) {
                    if !stub_eff(g)?.le_taint(&decl_eff) {
                        return Err(GoalError::new("E-FW2-TAINT-DROP", name));
                    }
                }
                let mut p_ctx = Vec::new();
                let p_terms = self.parse_binders(&lps, &eps, &mut p_ctx, None)?;
                let fty0 = if self.eat_type_sep() {
                    self.expr(&lps, &eps, &mut p_ctx, None)?
                } else {
                    Term::type0()
                };
                if !self.eat_s(Sym::ColEq) && !self.eat_id(&["where", "曰"]) {
                    return Err(syn(self.pos, "expected ':=' or '曰'"));
                }
                let (is_stub, fval0) = if self.eat_id(&["域桩"]) {
                    self.exp_s(Sym::LP)?;
                    let Tok::Str(s) = self.bump() else {
                        return Err(GoalError::new("E-GUITU-UNANCHORED", "stub"));
                    };
                    self.exp_s(Sym::RP)?;
                    if s.is_empty() {
                        return Err(GoalError::new("E-GUITU-UNANCHORED", name));
                    }
                    (
                        true,
                        if let Term::Sort(Level::Succ(u)) = &fty0 {
                            Term::Sort((**u).clone())
                        } else {
                            Term::prop()
                        },
                    )
                } else {
                    (false, self.expr(&lps, &eps, &mut p_ctx, None)?)
                };
                let (fty, fval) = wrap_clean(&p_terms, fty0, fval0);
                if !decl_eff.is_reading_u() && decl_eff.eff_vars.is_empty() {
                    self.own_taint = self.own_taint.join(&decl_eff)?;
                }
                let id = self.alloc_id();
                let d = DeclInput::Def {
                    id,
                    name: name.clone(),
                    level_params: lps.len() as u32,
                    eff_params: eps.len() as u32,
                    declared_eff: decl_eff,
                    totality: Totality::Total,
                    ty: fty,
                    val: fval,
                    transparent: !is_stub,
                    level_constraints: vec![],
                };
                self.env.add_decl(d.clone(), &mut self.budget)?;
                self.decls.push(d);
                self.names.insert(name.clone(), id);
                self.shadow_domain(&name);
                if is_entry && !self.has_more_vals() {
                    root_id = Some(id);
                }
            } else {
                let (mut tot, mut trans) = (Totality::Total, true);
                loop {
                    if self.eat_id(&["partial", "偏"]) {
                        tot = Totality::Partial;
                    } else if self.eat_id(&["transparent", "透明"]) {
                        trans = true;
                    } else if self.eat_id(&["opaque", "不透明"]) {
                        trans = false;
                    } else {
                        break;
                    }
                }
                let is_struct = self.eat_id(&["构", "类"]);
                if is_struct || self.eat_id(&["inductive", "归纳", "型"]) {
                    if tot == Totality::Partial {
                        return Err(GoalError::new("E-KERNEL-PARTIAL-LOGICAL", "partial ind"));
                    }
                    self.compile_ind(is_struct)?;
                } else {
                    let is_thm = if self.eat_id(&["theorem", "定理", "律"]) {
                        true
                    } else if self.eat_id(&["def", "fn", "定义", "定", "名", "术", "函"]) {
                        false
                    } else {
                        return Err(syn(
                            self.pos,
                            format!("expected decl, got {:?}", self.peek()),
                        ));
                    };
                    if tot == Totality::Partial {
                        return Err(GoalError::new("E-KERNEL-PARTIAL-LOGICAL", "partial decl"));
                    }
                    if let Some(id) = self.compile_val(is_thm, trans, is_entry)? {
                        root_id = Some(id);
                    }
                }
            }
            while self.eat_s(Sym::Semi) || self.eat_s(Sym::Period) {}
        }
        Ok(root_id)
    }

    fn compile_ind(&mut self, is_struct: bool) -> Result<(), GoalError> {
        let (name, mut own_lps, eps, decl_eff) = self.sig_head()?;
        if self.names.contains_key(&name) {
            return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name));
        }
        if own_lps.is_empty() {
            let ind_end = self.ind_decl_end(self.pos);
            let auto_lps = self.scan_free_lps_in_span(self.pos, ind_end, &self.domain_lps, &own_lps);
            own_lps.extend(auto_lps);
        }
        let exp_names = self.peek_binder_names();
        let cand = self.build_cand(&name, true, is_struct, &exp_names);
        let cand_lps = self.make_cand_lps(&own_lps);
        let (save_pos, save_id) = (self.pos, self.next_id);
        let (mut ind_id, mut p_ctx, mut p_terms, mut ind_ty, mut raw) =
            self.parse_ind_body(&name, &cand_lps, &eps, is_struct, &cand)?;
        let mut lps = cand_lps.clone();
        if !cand.is_empty() || !self.domain_lps.is_empty() {
            let mut used = vec![false; cand.len()];
            for (j, pb) in p_terms.iter().enumerate().skip(cand.len()) {
                self.mark_cand_fvs(&pb.4, cand.len(), j - cand.len(), &mut used)?;
            }
            let exp_len = p_terms.len() - cand.len();
            let mut inner_ty = &ind_ty;
            for _ in 0..p_terms.len() {
                if let Term::Pi { cod, .. } = inner_ty {
                    inner_ty = cod;
                }
            }
            self.mark_cand_fvs(inner_ty, cand.len(), exp_len, &mut used)?;
            for (_, fs, ret_opt) in &raw {
                for (fi, fb) in fs.iter().enumerate() {
                    let extra = if is_struct { exp_len } else { exp_len + fi };
                    self.mark_cand_fvs(&fb.4, cand.len(), extra, &mut used)?;
                }
                if let Some(rt) = ret_opt {
                    self.mark_cand_fvs(rt, cand.len(), exp_len + fs.len(), &mut used)?;
                }
            }
            self.close_cand_deps(&cand, &mut used)?;
            let mut lp_used = vec![false; cand_lps.len()];
            for (i, u) in used.iter().enumerate() {
                if *u {
                    mark_term_lps(&cand[i].0.ty, &mut lp_used);
                }
            }
            for pb in p_terms.iter().skip(cand.len()) {
                mark_term_lps(&pb.4, &mut lp_used);
            }
            mark_term_lps(inner_ty, &mut lp_used);
            for (_, fs, ret_opt) in &raw {
                for fb in fs {
                    mark_term_lps(&fb.4, &mut lp_used);
                }
                if let Some(rt) = ret_opt {
                    mark_term_lps(rt, &mut lp_used);
                }
            }
            lps = self.finish_lps(&cand_lps, &own_lps, &lp_used);
            if used.iter().any(|u| !*u) || lps != cand_lps {
                let kept_raw: Vec<_> = cand
                    .into_iter()
                    .zip(used)
                    .filter(|(_, u)| *u)
                    .map(|(c, _)| c)
                    .collect();
                let kept = self.rebuild_kept_cand(kept_raw, &lps)?;
                self.pos = save_pos;
                self.next_id = save_id;
                (ind_id, p_ctx, p_terms, ind_ty, raw) =
                    self.parse_ind_body(&name, &lps, &eps, is_struct, &kept)?;
            }
        }
        let cids: Vec<ConstId> = (0..raw.len()).map(|_| self.alloc_id()).collect();
        let rec_id = self.alloc_id();
        let (mut ctor_inputs, mut ctor_imps) = (Vec::new(), Vec::new());
        for (ci, (cn, fs, ret_opt)) in raw.iter().enumerate() {
            let mut cty = if let Some(rt) = ret_opt {
                rt.clone()
            } else {
                Term::mk_apps(
                    Term::const_with(
                        ind_id,
                        (0..lps.len() as u32).map(Level::Param).collect(),
                        (0..eps.len() as u32)
                            .map(|i| TaintEffect::eff_var(Stratum::S1, i))
                            .collect(),
                    ),
                    (0..p_terms.len())
                        .map(|p| Term::Var((fs.len() + p_terms.len() - 1 - p) as u32))
                        .collect(),
                    &mut self.budget,
                )?
            };
            for (fi, b) in fs.iter().enumerate().rev() {
                let dom = if is_struct && fi > 0 {
                    b.4.shift(fi as u32, 0, &mut self.budget)?
                } else {
                    b.4.clone()
                };
                cty = Term::Pi {
                    role: b.2,
                    dom_eff: b.3.clone(),
                    latent_eff: TaintEffect::clean_s1(),
                    dom: Box::new(dom),
                    cod: Box::new(cty),
                };
            }
            for b in p_terms.iter().rev() {
                cty = Term::Pi {
                    role: b.2,
                    dom_eff: b.3.clone(),
                    latent_eff: TaintEffect::clean_s1(),
                    dom: Box::new(b.4.clone()),
                    cod: Box::new(cty),
                };
            }
            let full = if cn.contains('.') {
                cn.clone()
            } else {
                format!("{}.{}", name, cn)
            };
            let imp_cnt = if is_struct {
                p_terms.len() + fs.iter().take_while(|b| b.1).count()
            } else {
                p_terms.iter().chain(fs.iter()).take_while(|b| b.1).count()
            };
            ctor_imps.push((cids[ci], full.clone(), cn.clone(), imp_cnt));
            ctor_inputs.push(CtorInput {
                id: cids[ci],
                name: full,
                ty: cty,
            });
        }
        if !decl_eff.is_reading_u() && decl_eff.eff_vars.is_empty() {
            self.own_taint = self.own_taint.join(&decl_eff)?;
        }
        let ind_in = DeclInput::Inductive(InductiveInput {
            id: ind_id,
            name: name.clone(),
            level_params: lps.len() as u32,
            eff_params: eps.len() as u32,
            declared_eff: decl_eff.clone(),
            num_params: p_terms.len() as u32,
            mutual_count: 1,
            ty: ind_ty,
            ctors: ctor_inputs,
            rec_id,
            rec_name: format!("{}.rec", name),
            level_constraints: vec![],
        });
        self.env.add_decl(ind_in.clone(), &mut self.budget)?;
        self.decls.push(ind_in);
        self.names.insert(name.clone(), ind_id);
        self.shadow_domain(&name);
        self.imps
            .insert(ind_id, p_terms.iter().take_while(|b| b.1).count());
        for (cid, full, short, imp) in ctor_imps {
            self.shadow_domain(&full);
            self.shadow_domain(&short);
            self.names.insert(full, cid);
            self.names.entry(short).or_insert(cid);
            self.imps.insert(cid, imp);
        }
        self.names.insert(format!("{}.rec", name), rec_id);
        if is_struct && raw.len() == 1 {
            let fs = &raw[0].1;
            let extra = self
                .env
                .get(rec_id)
                .map(|d| d.level_params > lps.len() as u32)
                .unwrap_or(false);
            let mut fctx = Self::kctx(&p_ctx);
            for (fi, (fnm, _, _, _, fty)) in fs.iter().enumerate() {
                if fnm == "_" {
                    continue;
                }
                let (pid, pname) = (self.alloc_id(), format!("{}.{}", name, fnm));
                let ind_app = Term::mk_apps(
                    Term::const_with(
                        ind_id,
                        (0..lps.len() as u32).map(Level::Param).collect(),
                        (0..eps.len() as u32)
                            .map(|i| TaintEffect::eff_var(Stratum::S1, i))
                            .collect(),
                    ),
                    (0..p_terms.len())
                        .map(|p| Term::Var((p_terms.len() - 1 - p) as u32))
                        .collect(),
                    &mut self.budget,
                )?;
                let mut rls: Vec<Level> = (0..lps.len() as u32).map(Level::Param).collect();
                if extra {
                    let um = match infer_type_with_ctx(&self.env, &mut fctx, fty, &mut self.budget)
                        .and_then(|(st, _)| {
                            whnf_with_ctx(&self.env, &mut fctx, &st, &mut self.budget)
                        }) {
                        Ok(Term::Sort(u)) => u,
                        _ => Level::one(),
                    };
                    rls.push(um);
                }
                let mut minor = Term::Var((fs.len() - 1 - fi) as u32);
                for (j, b) in fs.iter().enumerate().rev() {
                    minor = Term::Lam {
                        role: RoleSlot::Value,
                        dom_eff: b.3.clone(),
                        capture_eff: TaintEffect::clean_s1(),
                        dom: Box::new(b.4.shift((1 + j) as u32, 0, &mut self.budget)?),
                        body: Box::new(minor),
                    };
                }
                let mut rec_args: Vec<Term> = (0..p_terms.len())
                    .map(|j| Term::Var((p_terms.len() - j) as u32))
                    .collect();
                rec_args.push(Term::lam_clean(
                    RoleSlot::Value,
                    ind_app.shift(1, 0, &mut self.budget)?,
                    fty.shift(2, 0, &mut self.budget)?,
                ));
                rec_args.push(minor);
                rec_args.push(Term::Var(0));
                let pval0 = Term::lam_clean(
                    RoleSlot::Value,
                    ind_app.clone(),
                    Term::mk_apps(
                        Term::const_with(rec_id, rls, vec![]),
                        rec_args,
                        &mut self.budget,
                    )?,
                );
                let (mut pty, mut pval) = (
                    Term::pi_clean(
                        RoleSlot::Value,
                        ind_app,
                        fty.shift(1, 0, &mut self.budget)?,
                    ),
                    pval0,
                );
                for (_, _, _, de, dt) in p_terms.iter().rev() {
                    pty = Term::Pi {
                        role: RoleSlot::Domain,
                        dom_eff: de.clone(),
                        latent_eff: TaintEffect::clean_s1(),
                        dom: Box::new(dt.clone()),
                        cod: Box::new(pty),
                    };
                    pval = Term::Lam {
                        role: RoleSlot::Domain,
                        dom_eff: de.clone(),
                        capture_eff: TaintEffect::clean_s1(),
                        dom: Box::new(dt.clone()),
                        body: Box::new(pval),
                    };
                }
                let pd = DeclInput::Def {
                    id: pid,
                    name: pname.clone(),
                    level_params: lps.len() as u32,
                    eff_params: eps.len() as u32,
                    declared_eff: decl_eff.clone(),
                    totality: Totality::Total,
                    ty: pty,
                    val: pval,
                    transparent: true,
                    level_constraints: vec![],
                };
                self.env.add_decl(pd.clone(), &mut self.budget)?;
                self.decls.push(pd);
                self.names.insert(pname.clone(), pid);
                self.shadow_domain(&pname);
                self.imps.insert(pid, p_terms.len());
            }
        }
        Ok(())
    }

    fn compile_val(
        &mut self,
        is_thm: bool,
        transparent: bool,
        is_entry: bool,
    ) -> Result<Option<ConstId>, GoalError> {
        let (name, mut own_lps, eps, decl_eff) = self.sig_head()?;
        if self.names.contains_key(&name) {
            return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name));
        }
        if own_lps.is_empty() {
            let sig_end = self.val_sig_end(self.pos, is_thm);
            let auto_lps = self.scan_free_lps_in_span(self.pos, sig_end, &self.domain_lps, &own_lps);
            own_lps.extend(auto_lps);
        }
        let exp_names = self.peek_binder_names();
        let cand = self.build_cand(&name, false, false, &exp_names);
        let cand_lps = self.make_cand_lps(&own_lps);
        let id = self.alloc_id();
        let save_pos = self.pos;
        let (mut p_ctx, mut p_terms, mut fty, mut is_root, mut fval, skip_span) =
            self.parse_val_body(&name, &cand_lps, &eps, is_thm, is_entry, &cand)?;
        let mut lps = cand_lps.clone();
        if !cand.is_empty() || !self.domain_lps.is_empty() {
            let mut used = vec![false; cand.len()];
            let exp_len = p_terms.len() - cand.len();
            for (j, pb) in p_terms.iter().enumerate().skip(cand.len()) {
                self.mark_cand_fvs(&pb.4, cand.len(), j - cand.len(), &mut used)?;
            }
            self.mark_cand_fvs(&fty, cand.len(), exp_len, &mut used)?;
            if let Some(fv) = &fval {
                self.mark_cand_fvs(fv, cand.len(), exp_len, &mut used)?;
            }
            if let Some((bs, be)) = skip_span {
                for (i, (cd, _)) in cand.iter().enumerate() {
                    if !used[i]
                        && self.toks[bs..be].iter().any(|t| {
                            matches!(t, Tok::Id(w) if w == &cd.name || w.split('.').next() == Some(cd.name.as_str()))
                        })
                    {
                        used[i] = true;
                    }
                }
            }
            self.close_cand_deps(&cand, &mut used)?;
            let mut lp_used = vec![false; cand_lps.len()];
            for (i, u) in used.iter().enumerate() {
                if *u {
                    mark_term_lps(&cand[i].0.ty, &mut lp_used);
                }
            }
            for pb in p_terms.iter().skip(cand.len()) {
                mark_term_lps(&pb.4, &mut lp_used);
            }
            mark_term_lps(&fty, &mut lp_used);
            if let Some(fv) = &fval {
                mark_term_lps(fv, &mut lp_used);
            }
            if let Some((bs, be)) = skip_span {
                mark_toks_lps(&self.toks[bs..be], &cand_lps, &mut lp_used);
            }
            lps = self.finish_lps(&cand_lps, &own_lps, &lp_used);
            if used.iter().any(|u| !*u) || lps != cand_lps {
                let kept_raw: Vec<_> = cand
                    .into_iter()
                    .zip(used)
                    .filter(|(_, u)| *u)
                    .map(|(c, _)| c)
                    .collect();
                let kept = self.rebuild_kept_cand(kept_raw, &lps)?;
                self.pos = save_pos;
                (p_ctx, p_terms, fty, is_root, fval, _) =
                    self.parse_val_body(&name, &lps, &eps, is_thm, is_entry, &kept)?;
            }
        }
        let mut fval_w = fval.clone().unwrap_or_else(Term::prop);
        for idx in (0..p_terms.len()).rev() {
            let (_, _, r, de, dt) = &p_terms[idx];
            let mut cap = if fval.is_some() {
                self.cap(&p_ctx[..=idx].to_vec(), &fval_w)?
            } else {
                TaintEffect::clean_s1()
            };
            cap = cap.join(&decl_eff)?;
            fty = Term::Pi {
                role: *r,
                dom_eff: de.clone(),
                latent_eff: cap.clone(),
                dom: Box::new(dt.clone()),
                cod: Box::new(fty),
            };
            fval_w = Term::Lam {
                role: *r,
                dom_eff: de.clone(),
                capture_eff: cap,
                dom: Box::new(dt.clone()),
                body: Box::new(fval_w),
            };
        }
        if !decl_eff.is_reading_u() && decl_eff.eff_vars.is_empty() {
            self.own_taint = self.own_taint.join(&decl_eff)?;
        }
        let d = if is_thm {
            DeclInput::Thm {
                id,
                name: name.clone(),
                level_params: lps.len() as u32,
                eff_params: eps.len() as u32,
                declared_eff: decl_eff,
                totality: Totality::Total,
                ty: fty,
                proof: Term::prop(),
                level_constraints: vec![],
            }
        } else {
            DeclInput::Def {
                id,
                name: name.clone(),
                level_params: lps.len() as u32,
                eff_params: eps.len() as u32,
                declared_eff: decl_eff,
                totality: Totality::Total,
                ty: fty,
                val: if is_root { Term::prop() } else { fval_w },
                transparent,
                level_constraints: vec![],
            }
        };
        self.shadow_domain(&name);
        if is_root {
            self.decls.push(d);
            return Ok(Some(id));
        }
        if !is_thm {
            self.env.add_decl(d.clone(), &mut self.budget)?;
            self.decls.push(d);
            self.names.insert(name, id);
            self.imps
                .insert(id, p_terms.iter().take_while(|b| b.1).count());
        }
        Ok(None)
    }

    fn domain_header_end(&self, start: usize) -> usize {
        let (mut d, mut i) = (0usize, start);
        while i < self.toks.len() {
            match &self.toks[i] {
                Tok::Eof => break,
                Tok::S(Sym::LP | Sym::LS | Sym::DotLB | Sym::AtLB | Sym::LAngle) => d += 1,
                Tok::S(Sym::LB) => {
                    if d == 0 && !self.looks_binder_at(i, true) {
                        break;
                    }
                    d += 1;
                }
                Tok::S(Sym::RP | Sym::RS | Sym::RB | Sym::RAngle) => {
                    if d == 0 {
                        break;
                    }
                    d -= 1;
                }
                Tok::S(Sym::Semi | Sym::Period) if d == 0 => break,
                Tok::Id(w) if d == 0 && matches!(w.as_str(), "where" | "曰") => break,
                _ if d == 0 && self.is_decl_head_ideal(i) => break,
                _ => {}
            }
            i += 1;
        }
        i
    }

    fn ind_decl_end(&self, start: usize) -> usize {
        let (mut d, mut i) = (0usize, start);
        let mut saw_body_brace = false;
        while i < self.toks.len() {
            match &self.toks[i] {
                Tok::Eof => break,
                Tok::S(Sym::LP | Sym::LS | Sym::DotLB | Sym::AtLB | Sym::LAngle) => d += 1,
                Tok::S(Sym::LB) => {
                    if d == 0 && !self.looks_binder_at(i, true) {
                        saw_body_brace = true;
                    }
                    d += 1;
                }
                Tok::S(Sym::RP | Sym::RS | Sym::RAngle) => {
                    if d == 0 {
                        break;
                    }
                    d -= 1;
                }
                Tok::S(Sym::RB) => {
                    if d == 0 {
                        break;
                    }
                    d -= 1;
                    if d == 0 && saw_body_brace {
                        return i + 1;
                    }
                }
                Tok::S(Sym::Period) if d == 0 => break,
                Tok::Id(w) if d == 0 && w == "止" => break,
                _ if d == 0 && self.is_decl_head_ideal(i) => break,
                _ => {}
            }
            i += 1;
        }
        i
    }

    fn val_sig_end(&self, start: usize, is_thm: bool) -> usize {
        let (mut d, mut i) = (0usize, start);
        let mut seen_type_sep = false;
        while i < self.toks.len() {
            match &self.toks[i] {
                Tok::Eof => break,
                Tok::S(Sym::LP | Sym::LB | Sym::LS | Sym::DotLB | Sym::AtLB | Sym::LAngle) => {
                    d += 1
                }
                Tok::S(Sym::RP | Sym::RB | Sym::RS | Sym::RAngle) => {
                    if d == 0 {
                        break;
                    }
                    d -= 1;
                }
                Tok::S(Sym::Col) if d == 0 => seen_type_sep = true,
                Tok::Id(w) if d == 0 && w == "为" => seen_type_sep = true,
                Tok::Id(w) if d == 0 && matches!(w.as_str(), "where" | "曰") => {
                    if is_thm && !seen_type_sep {
                        seen_type_sep = true;
                    } else {
                        break;
                    }
                }
                Tok::S(Sym::ColEq | Sym::Semi | Sym::Period) if d == 0 => break,
                Tok::Id(w) if d == 0 && matches!(w.as_str(), "by" | "证" | "以证") => break,
                _ => {}
            }
            i += 1;
        }
        i
    }

    fn scan_free_lps_in_span(
        &self,
        start: usize,
        end: usize,
        dom_lps: &[String],
        own_lps: &[String],
    ) -> Vec<String> {
        let mut out = Vec::new();
        let mut push_lp = |w: &str| {
            if !matches!(w, "succ" | "max" | "imax")
                && !dom_lps.iter().any(|x| x == w)
                && !own_lps.iter().any(|x| x == w)
                && !out.iter().any(|x| x == w)
            {
                out.push(String::from(w));
            }
        };
        let mut i = start;
        while i < end {
            match &self.toks[i] {
                Tok::S(Sym::DotLB) => {
                    let mut d = 1usize;
                    i += 1;
                    while i < end && d > 0 {
                        match &self.toks[i] {
                            Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => d += 1,
                            Tok::S(Sym::RB) => d -= 1,
                            Tok::Id(w) => push_lp(w),
                            _ => {}
                        }
                        i += 1;
                    }
                }
                Tok::Id(w) if w == "Type" || w == "Sort" => {
                    i += 1;
                    if i >= end {
                        break;
                    }
                    match &self.toks[i] {
                        Tok::Id(p)
                            if !matches!(
                                p.as_str(),
                                "in" | "则"
                                    | "而"
                                    | "不"
                                    | "with"
                                    | "与"
                                    | "where"
                                    | "曰"
                                    | "by"
                                    | "证"
                                    | "以证"
                                    | "为"
                                    | "至"
                            ) && !self.is_decl_head_ideal(i) =>
                        {
                            push_lp(p);
                            i += 1;
                        }
                        Tok::S(Sym::LP) => {
                            let mut d = 1usize;
                            i += 1;
                            while i < end && d > 0 {
                                match &self.toks[i] {
                                    Tok::S(Sym::LP) => d += 1,
                                    Tok::S(Sym::RP) => d -= 1,
                                    Tok::Id(p) => push_lp(p),
                                    _ => {}
                                }
                                i += 1;
                            }
                        }
                        _ => {}
                    }
                }
                _ => i += 1,
            }
        }
        out
    }
}

fn mark_lvl_lps(l: &Level, used: &mut [bool]) {
    match l {
        Level::Zero => {}
        Level::Succ(inner) => mark_lvl_lps(inner, used),
        Level::Max(a, b) | Level::IMax(a, b) => {
            mark_lvl_lps(a, used);
            mark_lvl_lps(b, used);
        }
        Level::Param(p) => {
            if let Some(u) = used.get_mut(*p as usize) {
                *u = true;
            }
        }
    }
}

fn mark_term_lps(t: &Term, used: &mut [bool]) {
    match t {
        Term::Sort(l) => mark_lvl_lps(l, used),
        Term::Var(_) => {}
        Term::Const(_, lvls, _) => {
            for l in lvls {
                mark_lvl_lps(l, used);
            }
        }
        Term::Pi { dom, cod, .. } => {
            mark_term_lps(dom, used);
            mark_term_lps(cod, used);
        }
        Term::Lam { dom, body, .. } => {
            mark_term_lps(dom, used);
            mark_term_lps(body, used);
        }
        Term::App(f, a) => {
            mark_term_lps(f, used);
            mark_term_lps(a, used);
        }
        Term::Let { dom, val, body } => {
            mark_term_lps(dom, used);
            mark_term_lps(val, used);
            mark_term_lps(body, used);
        }
    }
}

fn mark_toks_lps(toks: &[Tok], cand_lps: &[String], used: &mut [bool]) {
    let mut mark_id = |w: &str| {
        if let Some(i) = cand_lps.iter().position(|lp| lp == w) {
            used[i] = true;
        }
    };
    let mut i = 0usize;
    while i < toks.len() {
        match &toks[i] {
            Tok::S(Sym::DotLB) => {
                let mut d = 1usize;
                i += 1;
                while i < toks.len() && d > 0 {
                    match &toks[i] {
                        Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => d += 1,
                        Tok::S(Sym::RB) => d -= 1,
                        Tok::Id(w) if !matches!(w.as_str(), "succ" | "max" | "imax") => mark_id(w),
                        _ => {}
                    }
                    i += 1;
                }
            }
            Tok::Id(w) if w == "Type" || w == "Sort" => {
                i += 1;
                match toks.get(i) {
                    Some(Tok::Id(p)) => {
                        mark_id(p);
                        i += 1;
                    }
                    Some(Tok::S(Sym::LP)) => {
                        let mut d = 1usize;
                        i += 1;
                        while i < toks.len() && d > 0 {
                            match &toks[i] {
                                Tok::S(Sym::LP) => d += 1,
                                Tok::S(Sym::RP) => d -= 1,
                                Tok::Id(p) if !matches!(p.as_str(), "succ" | "max" | "imax") => {
                                    mark_id(p)
                                }
                                _ => {}
                            }
                            i += 1;
                        }
                    }
                    _ => {}
                }
            }
            _ => {
                i += 1;
            }
        }
    }
}

fn wrap_clean(ps: &[Binder], mut ty: Term, mut val: Term) -> (Term, Term) {
    for (_, _, r, de, dt) in ps.iter().rev() {
        ty = Term::Pi {
            role: *r,
            dom_eff: de.clone(),
            latent_eff: TaintEffect::clean_s1(),
            dom: Box::new(dt.clone()),
            cod: Box::new(ty),
        };
        val = Term::Lam {
            role: *r,
            dom_eff: de.clone(),
            capture_eff: TaintEffect::clean_s1(),
            dom: Box::new(dt.clone()),
            body: Box::new(val),
        };
    }
    (ty, val)
}

pub(crate) fn align_lam(t: &mut Term, exp: &Term) {
    if let (
        Term::Lam {
            role, dom, body, ..
        },
        Term::Pi {
            role: er,
            dom: ed,
            cod,
            ..
        },
    ) = (t, exp)
    {
        *role = *er;
        *dom = ed.clone();
        align_lam(body, cod);
    }
}

fn match_lvl(pat: &Level, tgt: &Level, slots: &mut [Option<Level>]) {
    match (pat, tgt) {
        (Level::Param(p), t) => {
            if let Some(s) = slots.get_mut(*p as usize) {
                if s.is_none() {
                    *s = Some(t.clone());
                }
            }
        }
        (Level::Succ(a), Level::Succ(b)) => match_lvl(a, b, slots),
        (Level::Max(a1, a2), Level::Max(b1, b2))
        | (Level::IMax(a1, a2), Level::IMax(b1, b2)) => {
            match_lvl(a1, b1, slots);
            match_lvl(a2, b2, slots);
        }
        _ => {}
    }
}

fn unshift_term(t: &Term, depth: u32, delta: u32) -> Option<Term> {
    if delta == 0 {
        return Some(t.clone());
    }
    match t {
        Term::Sort(_) | Term::Const(..) => Some(t.clone()),
        Term::Var(v) => {
            if *v < depth {
                Some(Term::Var(*v))
            } else if *v >= depth + delta {
                Some(Term::Var(*v - delta))
            } else {
                None
            }
        }
        Term::App(f, a) => Some(Term::App(
            Box::new(unshift_term(f, depth, delta)?),
            Box::new(unshift_term(a, depth, delta)?),
        )),
        Term::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => Some(Term::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(unshift_term(dom, depth, delta)?),
            cod: Box::new(unshift_term(cod, depth + 1, delta)?),
        }),
        Term::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => Some(Term::Lam {
            role: *role,
            dom_eff: dom_eff.clone(),
            capture_eff: capture_eff.clone(),
            dom: Box::new(unshift_term(dom, depth, delta)?),
            body: Box::new(unshift_term(body, depth + 1, delta)?),
        }),
        Term::Let { dom, val, body } => Some(Term::Let {
            dom: Box::new(unshift_term(dom, depth, delta)?),
            val: Box::new(unshift_term(val, depth, delta)?),
            body: Box::new(unshift_term(body, depth + 1, delta)?),
        }),
    }
}

fn match_pat_inner(
    pat: &Term,
    tgt: &Term,
    depth: usize,
    pi_depth: usize,
    imps: &mut [Option<Term>],
    lvls: &mut [Option<Level>],
) {
    match (pat, tgt) {
        (Term::Var(v), t) if (*v as usize) >= pi_depth && (*v as usize) < depth => {
            let i = depth - 1 - (*v as usize);
            if i < imps.len() && imps[i].is_none() {
                if let Some(clean) = unshift_term(t, 0, pi_depth as u32) {
                    imps[i] = Some(clean);
                }
            }
        }
        (Term::Sort(pl), Term::Sort(tl)) => match_lvl(pl, tl, lvls),
        (Term::App(pf, pa), Term::App(tf, ta)) => {
            match_pat_inner(pf, tf, depth, pi_depth, imps, lvls);
            match_pat_inner(pa, ta, depth, pi_depth, imps, lvls);
        }
        (Term::Const(_, pls, _), Term::Const(_, tls, _)) => {
            for (a, b) in pls.iter().zip(tls.iter()) {
                match_lvl(a, b, lvls);
            }
        }
        (Term::Pi { dom: pd, cod: pc, .. }, Term::Pi { dom: td, cod: tc, .. }) => {
            match_pat_inner(pd, td, depth, pi_depth, imps, lvls);
            match_pat_inner(pc, tc, depth + 1, pi_depth + 1, imps, lvls);
        }
        _ => {}
    }
}

pub(crate) fn match_pat(
    pat: &Term,
    tgt: &Term,
    depth: usize,
    imps: &mut [Option<Term>],
    lvls: &mut [Option<Level>],
) {
    match_pat_inner(pat, tgt, depth, 0, imps, lvls);
}
