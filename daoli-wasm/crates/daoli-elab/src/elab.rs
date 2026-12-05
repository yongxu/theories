//! Bidirectional type inference, implicit insertion, Firewall-2 taint tracking,
//! and lowering from surface AST into `daoli_kernel`'s 7-constructor `Term`.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    ConstId, CtorInput, DeclInput, DeclKind, Env, InductiveInput, KernelBudget, Level,
    RoleSlot, Stratum, TaintEffect, Term, Totality,
};

use crate::ast::{
    BinderKind, DeclElabMeta, ETerm, SBinder, SDecl, SEff, SExpr, SLevel, SModule,
};
use crate::error::ElabError;
use crate::tactic;
use crate::unify::{
    eterm_shift, eterm_subst_top, eterm_to_term, eterm_whnf, eterm_zonk, mk_eterm_apps,
    term_to_eterm, ElabState, LocalBinder, MAX_UNIFY_DEPTH,
};

pub struct ElabContext<'a> {
    pub state: &'a mut ElabState,
    pub level_param_names: Vec<String>,
    pub eff_param_names: Vec<String>,
}

impl<'a> ElabContext<'a> {
    pub fn new(
        state: &'a mut ElabState,
        level_param_names: Vec<String>,
        eff_param_names: Vec<String>,
    ) -> Self {
        Self {
            state,
            level_param_names,
            eff_param_names,
        }
    }

    pub fn fresh_level_meta(&mut self) -> Level {
        self.state.fresh_level_meta()
    }

    pub fn zonk_level(&self, l: &Level, default_zero: bool) -> Level {
        self.state.zonk_level(l, default_zero)
    }

    pub fn zonk_levels_in_eterm(&self, t: &ETerm, default_zero: bool) -> ETerm {
        match t {
            ETerm::Sort(l) => ETerm::Sort(self.zonk_level(l, default_zero)),
            ETerm::Var(i) => ETerm::Var(*i),
            ETerm::Const(id, lvls, effs) => ETerm::Const(
                *id,
                lvls.iter()
                    .map(|l| self.zonk_level(l, default_zero))
                    .collect(),
                effs.clone(),
            ),
            ETerm::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } => ETerm::Pi {
                role: *role,
                dom_eff: dom_eff.clone(),
                latent_eff: latent_eff.clone(),
                dom: Box::new(self.zonk_levels_in_eterm(dom, default_zero)),
                cod: Box::new(self.zonk_levels_in_eterm(cod, default_zero)),
            },
            ETerm::Lam {
                role,
                dom_eff,
                capture_eff,
                dom,
                body,
            } => ETerm::Lam {
                role: *role,
                dom_eff: dom_eff.clone(),
                capture_eff: capture_eff.clone(),
                dom: Box::new(self.zonk_levels_in_eterm(dom, default_zero)),
                body: Box::new(self.zonk_levels_in_eterm(body, default_zero)),
            },
            ETerm::App(f, a) => ETerm::App(
                Box::new(self.zonk_levels_in_eterm(f, default_zero)),
                Box::new(self.zonk_levels_in_eterm(a, default_zero)),
            ),
            ETerm::Let { dom, val, body } => ETerm::Let {
                dom: Box::new(self.zonk_levels_in_eterm(dom, default_zero)),
                val: Box::new(self.zonk_levels_in_eterm(val, default_zero)),
                body: Box::new(self.zonk_levels_in_eterm(body, default_zero)),
            },
            ETerm::Meta(id, args) => ETerm::Meta(
                *id,
                args.iter()
                    .map(|a| self.zonk_levels_in_eterm(a, default_zero))
                    .collect(),
            ),
        }
    }

    pub fn unify_levels(&mut self, l1: &Level, l2: &Level) -> Result<(), ElabError> {
        self.state.unify_levels(l1, l2)
    }

    /// Unify two `ETerm`s while also resolving any `LEVEL_META_BASE` universe metavariables.
    pub fn unify_with_levels(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        lhs: &ETerm,
        rhs: &ETerm,
        depth: u32,
    ) -> Result<(), ElabError> {
        let l = self.zonk_levels_in_eterm(&eterm_zonk(&self.state.metas, lhs), false);
        let r = self.zonk_levels_in_eterm(&eterm_zonk(&self.state.metas, rhs), false);
        let nl = eterm_whnf(self.state, ctx, &l, depth + 1)?;
        let nr = eterm_whnf(self.state, ctx, &r, depth + 1)?;
        if let (ETerm::Sort(la), ETerm::Sort(lb)) = (&nl, &nr) {
            return self.unify_levels(la, lb);
        }
        if let (ETerm::Const(c1, ls1, e1), ETerm::Const(c2, ls2, e2)) = (&nl, &nr) {
            if c1 == c2 && ls1.len() == ls2.len() && e1 == e2 {
                for (a, b) in ls1.iter().zip(ls2.iter()) {
                    self.unify_levels(a, b)?;
                }
                return Ok(());
            }
        }
        crate::unify::unify(self.state, ctx, &nl, &nr, depth)
    }

    pub fn elab_level(&self, sl: &SLevel) -> Result<Level, ElabError> {
        match sl {
            SLevel::Zero => Ok(Level::Zero),
            SLevel::Num(n) => {
                let mut l = Level::Zero;
                for _ in 0..(*n).min(256) {
                    l = Level::Succ(Box::new(l));
                }
                Ok(l)
            }
            SLevel::Succ(inner) => Ok(Level::Succ(Box::new(self.elab_level(inner)?))),
            SLevel::Max(a, b) => Ok(Level::Max(
                Box::new(self.elab_level(a)?),
                Box::new(self.elab_level(b)?),
            )),
            SLevel::IMax(a, b) => Ok(Level::IMax(
                Box::new(self.elab_level(a)?),
                Box::new(self.elab_level(b)?),
            )),
            SLevel::Param(name) => {
                let Some(pos) = self.level_param_names.iter().position(|n| n == name) else {
                    return Err(ElabError::UnknownIdent(format!("universe parameter '{}'", name)));
                };
                Ok(Level::Param(pos as u32))
            }
        }
    }

    pub fn elab_eff(&self, se: &SEff) -> Result<TaintEffect, ElabError> {
        if se.stratum == Stratum::U {
            if !se.offers.is_empty() || !se.eff_vars.is_empty() {
                return Err(ElabError::ReadImport(String::from(
                    "[U] cannot carry offers or eff_vars",
                )));
            }
            return Ok(TaintEffect::reading_u());
        }
        if se.stratum == Stratum::S1 && !se.offers.is_empty() {
            return Err(ElabError::TaintDrop(String::from(
                "[S1] declaration cannot carry [S3] offer IDs directly",
            )));
        }
        let mut eff_vars = BTreeSet::new();
        for vname in &se.eff_vars {
            let Some(pos) = self.eff_param_names.iter().position(|n| n == vname) else {
                return Err(ElabError::UnknownIdent(format!(
                    "effect parameter '{}'",
                    vname
                )));
            };
            eff_vars.insert(pos as u32);
        }
        Ok(TaintEffect {
            stratum: se.stratum,
            offers: se.offers.clone(),
            eff_vars,
        })
    }

    fn resolve_nat_lit(&self, n: u32) -> Result<ETerm, ElabError> {
        // Find a 0-param, 0-index inductive with 2 ctors (zero=0 fields, succ=1 rec field).
        for &id in self.state.env.decl_order() {
            if let Some(d) = self.state.env.get(id) {
                if let DeclKind::Inductive(info) = &d.kind {
                    if info.num_params == 0 && info.num_indices == 0 && info.ctor_ids.len() == 2 {
                        let c0 = self.state.env.get(info.ctor_ids[0]).unwrap();
                        let c1 = self.state.env.get(info.ctor_ids[1]).unwrap();
                        if let (DeclKind::Ctor(ci0), DeclKind::Ctor(ci1)) = (&c0.kind, &c1.kind) {
                            if ci0.num_fields == 0
                                && ci1.num_fields == 1
                                && ci1.rec_fields.len() == 1
                                && ci1.rec_fields[0].binder_count == 0
                            {
                                let mut t = ETerm::Const(
                                    info.ctor_ids[0],
                                    Box::new([]),
                                    Box::new([]),
                                );
                                for _ in 0..n {
                                    t = ETerm::app(
                                        ETerm::Const(
                                            info.ctor_ids[1],
                                            Box::new([]),
                                            Box::new([]),
                                        ),
                                        t,
                                    );
                                }
                                return Ok(t);
                            }
                        }
                    }
                }
            }
        }
        Err(ElabError::UnknownIdent(format!(
            "Nat inductive not in scope for literal {}",
            n
        )))
    }

    pub fn find_eq_inductive(&self) -> Option<(ConstId, ConstId)> {
        for &id in self.state.env.decl_order() {
            if let Some(d) = self.state.env.get(id) {
                if let DeclKind::Inductive(info) = &d.kind {
                    if info.num_params == 2 && info.num_indices == 1 && info.ctor_ids.len() == 1 {
                        let c0 = self.state.env.get(info.ctor_ids[0])?;
                        if let DeclKind::Ctor(ci) = &c0.kind {
                            if ci.num_fields == 0 && ci.ret_indices.len() == 1 {
                                return Some((id, info.ctor_ids[0]));
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn find_binary_prop_ind(&self, ctors_expected: usize, field_counts: &[u32]) -> Option<ConstId> {
        for &id in self.state.env.decl_order() {
            if let Some(d) = self.state.env.get(id) {
                if let DeclKind::Inductive(info) = &d.kind {
                    if info.num_params == 2
                        && info.num_indices == 0
                        && info.ctor_ids.len() == ctors_expected
                        && daoli_kernel::level_is_always_zero(
                            &info.result_level,
                            &mut KernelBudget::default(),
                        )
                        .unwrap_or(false)
                    {
                        let mut ok = true;
                        for (cid, &fc) in info.ctor_ids.iter().zip(field_counts) {
                            let c = self.state.env.get(*cid)?;
                            let DeclKind::Ctor(ci) = &c.kind else {
                                ok = false;
                                break;
                            };
                            if ci.num_fields != fc {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            return Some(id);
                        }
                    }
                }
            }
        }
        None
    }

    fn find_false_ind(&self) -> Option<ConstId> {
        for &id in self.state.env.decl_order() {
            if let Some(d) = self.state.env.get(id) {
                if let DeclKind::Inductive(info) = &d.kind {
                    if info.num_params == 0
                        && info.num_indices == 0
                        && info.ctor_ids.is_empty()
                        && daoli_kernel::level_is_always_zero(
                            &info.result_level,
                            &mut KernelBudget::default(),
                        )
                        .unwrap_or(false)
                    {
                        return Some(id);
                    }
                }
            }
        }
        None
    }

    /// Infer `(elaborated_term, type, taint_effect)` in `ctx`.
    pub fn infer(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        depth: u32,
    ) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
        self.infer_with_expected_implicits(ctx, expr, 0, depth)
    }

    fn infer_with_expected_implicits(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        keep_implicits: usize,
        depth: u32,
    ) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
        if depth > MAX_UNIFY_DEPTH {
            return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
        }
        self.state.budget.charge_step()?;

        match expr {
            SExpr::Sort(sl) => {
                let l = self.elab_level(sl)?;
                Ok((
                    ETerm::Sort(l.clone()),
                    ETerm::Sort(Level::Succ(Box::new(l))),
                    TaintEffect::clean_s1(),
                ))
            }
            SExpr::NatLit(n) => {
                let t = self.resolve_nat_lit(*n)?;
                let (ty, eff) = self.infer_eterm_type(ctx, &t, depth + 1)?;
                Ok((t, ty, eff))
            }
            SExpr::Hole(_) => {
                let u = self.fresh_level_meta();
                let ty = self.state.fresh_meta(ctx, ETerm::Sort(u), TaintEffect::clean_s1());
                let m = self.state.fresh_meta(ctx, ty.clone(), TaintEffect::clean_s1());
                Ok((m, ty, TaintEffect::clean_s1()))
            }
            SExpr::Ident {
                name,
                explicit,
                levels,
                effs,
            } => {
                // Check readings/offers first so smuggling fails cleanly!
                if self.state.readings.contains_key(name) {
                    return Err(ElabError::ReadImport(format!(
                        "reading '{}' ([U]) cannot enter logical term",
                        name
                    )));
                }
                if self.state.offers.contains_key(name) {
                    return Err(ElabError::OfferInLogical(format!(
                        "bodyless [S3] offer '{}' has no logical ConstId",
                        name
                    )));
                }
                // Local context lookup (innermost first)
                if let Some(pos) = ctx.iter().rposition(|b| b.name == *name) {
                    let idx = (ctx.len() - 1 - pos) as u32;
                    let entry = &ctx[pos];
                    if entry.eff.is_reading_u() {
                        return Err(ElabError::ReadImport(format!(
                            "local '{}' has [U] reading taint",
                            name
                        )));
                    }
                    let ty = eterm_shift(&entry.ty, idx + 1, 0);
                    let eff = entry.eff.clone();
                    return Ok((ETerm::Var(idx), ty, eff));
                }
                // Global constant lookup
                let Some(&cid) = self.state.name_to_id.get(name) else {
                    return Err(ElabError::UnknownIdent(name.clone()));
                };
                let decl = self
                    .state
                    .env
                    .get(cid)
                    .ok_or_else(|| ElabError::UnknownIdent(name.clone()))?
                    .clone();
                let lvls = match levels {
                    Some(ls) => {
                        if ls.len() != decl.level_params as usize {
                            return Err(ElabError::Kernel(
                                daoli_kernel::KernelError::LevelArityMismatch {
                                    expected: decl.level_params as usize,
                                    got: ls.len(),
                                },
                            ));
                        }
                        let mut out = Vec::with_capacity(ls.len());
                        for l in ls {
                            out.push(self.elab_level(l)?);
                        }
                        out
                    }
                    None => (0..decl.level_params)
                        .map(|_| self.fresh_level_meta())
                        .collect(),
                };
                let effs_vec = match effs {
                    Some(es) => {
                        if es.len() != decl.eff_params as usize {
                            return Err(ElabError::Kernel(
                                daoli_kernel::KernelError::EffArityMismatch {
                                    expected: decl.eff_params as usize,
                                    got: es.len(),
                                },
                            ));
                        }
                        let mut out = Vec::with_capacity(es.len());
                        for e in es {
                            let te = self.elab_eff(e)?;
                            te.forbid_reading_u()?;
                            out.push(te);
                        }
                        out
                    }
                    None => (0..decl.eff_params)
                        .map(|_| TaintEffect::clean_s1())
                        .collect(),
                };
                let inst_ty = decl
                    .ty
                    .inst_levels_and_effs(&lvls, &effs_vec, &mut self.state.budget)?;
                let mut cur_term = ETerm::Const(
                    cid,
                    lvls.into_boxed_slice(),
                    effs_vec.iter().cloned().collect(),
                );
                let mut cur_ty = term_to_eterm(&inst_ty);
                let mut cur_eff = decl.declared_eff.subst_eff_vars(&effs_vec)?;
                for e in &effs_vec {
                    cur_eff = cur_eff.join(e)?;
                }
                cur_eff.forbid_reading_u()?;

                // Insert implicit metavariable arguments if not `@explicit`.
                if !explicit {
                    if let Some(meta) = self.state.decl_metas.get(&cid).cloned() {
                        let total_leading_imp = meta
                            .binder_kinds
                            .iter()
                            .take_while(|k| **k == BinderKind::Implicit)
                            .count();
                        let to_insert = total_leading_imp.saturating_sub(keep_implicits);
                        for _ in 0..to_insert {
                            let norm_ty = eterm_whnf(self.state, ctx, &cur_ty, depth + 1)?;
                            let ETerm::Pi {
                                dom_eff,
                                latent_eff,
                                dom,
                                cod,
                                ..
                            } = norm_ty
                            else {
                                break;
                            };
                            let arg_m = self.state.fresh_meta(ctx, *dom, dom_eff.clone());
                            cur_term = ETerm::app(cur_term, arg_m.clone());
                            cur_ty = eterm_subst_top(&cod, &arg_m);
                            cur_eff = cur_eff.join(&dom_eff)?.join(&latent_eff)?;
                        }
                    }
                }
                Ok((cur_term, cur_ty, cur_eff))
            }
            SExpr::Pi {
                binder,
                latent_eff,
                cod,
            } => {
                let dom_expr = binder.ty.as_ref().ok_or_else(|| {
                    ElabError::TypeMismatch(format!(
                        "Pi binder '{}' requires a domain type",
                        binder.name
                    ))
                })?;
                let (dom_t, dom_lvl, dom_infer_eff) = self.infer_sort(ctx, dom_expr, depth + 1)?;
                let dom_eff = match &binder.dom_eff {
                    Some(se) => self.elab_eff(se)?,
                    None => TaintEffect::clean_s1(),
                };
                dom_eff.forbid_reading_u()?;
                let lat_eff = match latent_eff {
                    Some(se) => self.elab_eff(se)?,
                    None => TaintEffect::clean_s1(),
                };
                lat_eff.forbid_reading_u()?;

                ctx.push(LocalBinder {
                    name: binder.name.clone(),
                    role: binder.role,
                    ty: dom_t.clone(),
                    eff: dom_eff.clone(),
                    val: None,
                });
                let cod_res = self.infer_sort(ctx, cod, depth + 1);
                ctx.pop();
                let (cod_t, cod_lvl, cod_infer_eff) = cod_res?;
                let total_eff = dom_infer_eff
                    .join(&cod_infer_eff)?
                    .join(&dom_eff)?
                    .join(&lat_eff)?;
                Ok((
                    ETerm::Pi {
                        role: binder.role,
                        dom_eff,
                        latent_eff: lat_eff,
                        dom: Box::new(dom_t),
                        cod: Box::new(cod_t),
                    },
                    ETerm::Sort(Level::IMax(Box::new(dom_lvl), Box::new(cod_lvl))),
                    total_eff,
                ))
            }
            SExpr::Lam {
                binder,
                capture_eff,
                body,
            } => {
                let dom_eff = match &binder.dom_eff {
                    Some(se) => self.elab_eff(se)?,
                    None => TaintEffect::clean_s1(),
                };
                dom_eff.forbid_reading_u()?;
                let dom_t = match &binder.ty {
                    Some(ty_expr) => {
                        let (t, _, _) = self.infer_sort(ctx, ty_expr, depth + 1)?;
                        t
                    }
                    None => {
                        let u = self.fresh_level_meta();
                        self.state.fresh_meta(ctx, ETerm::Sort(u), TaintEffect::clean_s1())
                    }
                };
                let (_, dom_sort_eff) = self.infer_eterm_type(ctx, &dom_t, depth + 1)?;
                ctx.push(LocalBinder {
                    name: binder.name.clone(),
                    role: binder.role,
                    ty: dom_t.clone(),
                    eff: dom_eff.clone(),
                    val: None,
                });
                let body_res = self.infer(ctx, body, depth + 1);
                ctx.pop();
                let (body_t, body_ty, body_eff) = body_res?;

                let outer_cap = self.compute_outer_capture(ctx, &body_t)?;
                let min_cap = outer_cap.join(&body_eff)?;
                let cap_eff = match capture_eff {
                    Some(se) => {
                        let ann = self.elab_eff(se)?;
                        ann.forbid_reading_u()?;
                        if !min_cap.le_taint(&ann) {
                            return Err(ElabError::TaintDrop(String::from(
                                "lambda capture annotation under-approximates body/captured taint",
                            )));
                        }
                        ann
                    }
                    None => min_cap,
                };
                let lam_eff = dom_sort_eff.join(&dom_eff)?.join(&cap_eff)?;
                Ok((
                    ETerm::Lam {
                        role: binder.role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: cap_eff.clone(),
                        dom: Box::new(dom_t.clone()),
                        body: Box::new(body_t),
                    },
                    ETerm::Pi {
                        role: binder.role,
                        dom_eff,
                        latent_eff: cap_eff,
                        dom: Box::new(dom_t),
                        cod: Box::new(body_ty),
                    },
                    lam_eff,
                ))
            }
            SExpr::App(f, a) => {
                let (f_t, mut f_ty, f_eff) = self.infer(ctx, f, depth + 1)?;
                f_ty = eterm_whnf(self.state, ctx, &f_ty, depth + 1)?;
                let ETerm::Pi {
                    dom_eff,
                    latent_eff,
                    dom,
                    cod,
                    ..
                } = f_ty
                else {
                    return Err(ElabError::TypeMismatch(format!(
                        "expected function in application, got {:?}",
                        f_ty
                    )));
                };
                let (a_t, a_eff) = self.check(ctx, a, &dom, &dom_eff, depth + 1)?;
                if !a_eff.le_taint(&dom_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "argument taint exceeds parameter domain effect",
                    )));
                }
                let res_ty = eterm_subst_top(&cod, &a_t);
                let res_eff = f_eff.join(&a_eff)?.join(&latent_eff)?;
                Ok((ETerm::app(f_t, a_t), res_ty, res_eff))
            }
            SExpr::Let {
                name,
                ty,
                val,
                body,
            } => {
                let (dom_t, val_t, val_eff) = match ty {
                    Some(ty_expr) => {
                        let (dt, _, dt_eff) = self.infer_sort(ctx, ty_expr, depth + 1)?;
                        let (vt, ve) = self.check(
                            ctx,
                            val,
                            &dt,
                            &TaintEffect::s3(BTreeSet::new()),
                            depth + 1,
                        )?;
                        let _ = dt_eff;
                        (dt, vt, ve)
                    }
                    None => {
                        let (vt, dt, ve) = self.infer(ctx, val, depth + 1)?;
                        (dt, vt, ve)
                    }
                };
                let (_, dom_sort_eff) = self.infer_eterm_type(ctx, &dom_t, depth + 1)?;
                let prefix_eff = dom_sort_eff.join(&val_eff)?;
                ctx.push(LocalBinder {
                    name: name.clone(),
                    role: RoleSlot::Value,
                    ty: dom_t.clone(),
                    eff: prefix_eff.clone(),
                    val: Some(val_t.clone()),
                });
                let body_res = self.infer(ctx, body, depth + 1);
                ctx.pop();
                let (body_t, body_ty, body_eff) = body_res?;
                let res_ty = eterm_subst_top(&body_ty, &val_t);
                // Preserve dead-let taint unconditionally!
                let total_eff = prefix_eff.join(&body_eff)?;
                Ok((
                    ETerm::Let {
                        dom: Box::new(dom_t),
                        val: Box::new(val_t),
                        body: Box::new(body_t),
                    },
                    res_ty,
                    total_eff,
                ))
            }
            SExpr::Eq(lhs, rhs) => {
                let (eq_id, _) = self.find_eq_inductive().ok_or_else(|| {
                    ElabError::UnknownIdent(String::from("DEq inductive not in scope for '='"))
                })?;
                let (l_t, l_ty, l_eff) = self.infer(ctx, lhs, depth + 1)?;
                let (r_t, r_eff) = self.check(
                    ctx,
                    rhs,
                    &l_ty,
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                let (ty_sort, _) = self.infer_eterm_type(ctx, &l_ty, depth + 1)?;
                let norm_sort = eterm_whnf(self.state, ctx, &ty_sort, depth + 1)?;
                let ETerm::Sort(u) = norm_sort else {
                    return Err(ElabError::TypeMismatch(String::from(
                        "equality carrier is not a Sort",
                    )));
                };
                let eq_app = mk_eterm_apps(
                    ETerm::Const(eq_id, vec![u].into_boxed_slice(), Box::new([])),
                    vec![l_ty, l_t, r_t],
                );
                Ok((eq_app, ETerm::prop(), l_eff.join(&r_eff)?))
            }
            SExpr::And(lhs, rhs) => {
                let and_id = self
                    .find_binary_prop_ind(1, &[2])
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DAnd not in scope")))?;
                let (l_t, l_eff) = self.check(
                    ctx,
                    lhs,
                    &ETerm::prop(),
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                let (r_t, r_eff) = self.check(
                    ctx,
                    rhs,
                    &ETerm::prop(),
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                Ok((
                    mk_eterm_apps(
                        ETerm::Const(and_id, Box::new([]), Box::new([])),
                        vec![l_t, r_t],
                    ),
                    ETerm::prop(),
                    l_eff.join(&r_eff)?,
                ))
            }
            SExpr::Or(lhs, rhs) => {
                let or_id = self
                    .find_binary_prop_ind(2, &[1, 1])
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DOr not in scope")))?;
                let (l_t, l_eff) = self.check(
                    ctx,
                    lhs,
                    &ETerm::prop(),
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                let (r_t, r_eff) = self.check(
                    ctx,
                    rhs,
                    &ETerm::prop(),
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                Ok((
                    mk_eterm_apps(
                        ETerm::Const(or_id, Box::new([]), Box::new([])),
                        vec![l_t, r_t],
                    ),
                    ETerm::prop(),
                    l_eff.join(&r_eff)?,
                ))
            }
            SExpr::Iff(lhs, rhs) => {
                let desugared = SExpr::And(
                    Box::new(SExpr::Pi {
                        binder: Box::new(SBinder {
                            name: String::from("_"),
                            kind: BinderKind::Explicit,
                            role: RoleSlot::Premise,
                            dom_eff: None,
                            ty: Some((**lhs).clone()),
                        }),
                        latent_eff: None,
                        cod: rhs.clone(),
                    }),
                    Box::new(SExpr::Pi {
                        binder: Box::new(SBinder {
                            name: String::from("_"),
                            kind: BinderKind::Explicit,
                            role: RoleSlot::Premise,
                            dom_eff: None,
                            ty: Some((**rhs).clone()),
                        }),
                        latent_eff: None,
                        cod: lhs.clone(),
                    }),
                );
                self.infer(ctx, &desugared, depth + 1)
            }
            SExpr::Not(inner) => {
                let (p_t, p_eff) = self.check(
                    ctx,
                    inner,
                    &ETerm::prop(),
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                let false_id = self
                    .find_false_ind()
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DFalse not in scope")))?;
                Ok((
                    ETerm::pi_clean(
                        RoleSlot::Premise,
                        p_t,
                        ETerm::Const(false_id, Box::new([]), Box::new([])),
                    ),
                    ETerm::prop(),
                    p_eff,
                ))
            }
            SExpr::By(_) => Err(ElabError::TacticFailed(String::from(
                "'by { ... }' tactic block requires a known goal type",
            ))),
            SExpr::Asc(inner, ty_expr) => {
                let (ty_t, _, ty_eff) = self.infer_sort(ctx, ty_expr, depth + 1)?;
                let (inner_t, inner_eff) = self.check(
                    ctx,
                    inner,
                    &ty_t,
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                Ok((inner_t, ty_t, ty_eff.join(&inner_eff)?))
            }
            SExpr::UnifyCheck { lhs, rhs, body } => {
                let (l_t, l_ty, _) = self.infer(ctx, lhs, depth + 1)?;
                let (r_t, _) = self.check(
                    ctx,
                    rhs,
                    &l_ty,
                    &TaintEffect::s3(BTreeSet::new()),
                    depth + 1,
                )?;
                self.unify_with_levels(ctx, &l_t, &r_t, depth + 1)?;
                self.infer(ctx, body, depth + 1)
            }
        }
    }

    pub fn infer_sort(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        depth: u32,
    ) -> Result<(ETerm, Level, TaintEffect), ElabError> {
        let (t, ty, eff) = self.infer(ctx, expr, depth + 1)?;
        let norm = eterm_whnf(self.state, ctx, &ty, depth + 1)?;
        match norm {
            ETerm::Sort(l) => Ok((t, l, eff)),
            ETerm::Meta(..) => {
                let u = self.fresh_level_meta();
                self.unify_with_levels(ctx, &norm, &ETerm::Sort(u.clone()), depth + 1)?;
                Ok((t, u, eff))
            }
            other => Err(ElabError::TypeMismatch(format!(
                "expected Sort, got {:?}",
                other
            ))),
        }
    }

    /// Check `expr` against `expected_ty` and taint bound `allowed_eff`.
    pub fn check(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        expected_ty: &ETerm,
        allowed_eff: &TaintEffect,
        depth: u32,
    ) -> Result<(ETerm, TaintEffect), ElabError> {
        if depth > MAX_UNIFY_DEPTH {
            return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
        }
        self.state.budget.charge_step()?;

        let norm_exp = eterm_whnf(self.state, ctx, expected_ty, depth + 1)?;

        match (expr, &norm_exp) {
            (SExpr::By(tacs), _) => {
                let (term, eff) = tactic::run_tactics(
                    self,
                    ctx,
                    &norm_exp,
                    allowed_eff,
                    tacs,
                )?;
                return Ok((term, eff));
            }
            (SExpr::Hole(_), _) => {
                let m = self
                    .state
                    .fresh_meta(ctx, norm_exp.clone(), allowed_eff.clone());
                return Ok((m, TaintEffect::clean_s1()));
            }
            (
                SExpr::Lam {
                    binder,
                    capture_eff,
                    body,
                },
                ETerm::Pi {
                    role,
                    dom_eff,
                    latent_eff,
                    dom,
                    cod,
                },
            ) => {
                if let Some(ann_dom) = &binder.ty {
                    let (ann_t, _, _) = self.infer_sort(ctx, ann_dom, depth + 1)?;
                    self.unify_with_levels(ctx, &ann_t, dom, depth + 1)?;
                }
                if let Some(se) = &binder.dom_eff {
                    let de = self.elab_eff(se)?;
                    if de != *dom_eff {
                        return Err(ElabError::TaintDrop(String::from(
                            "lambda binder dom_eff does not match expected Pi dom_eff",
                        )));
                    }
                }
                let (_, dom_sort_eff) = self.infer_eterm_type(ctx, dom, depth + 1)?;
                ctx.push(LocalBinder {
                    name: binder.name.clone(),
                    role: *role,
                    ty: (**dom).clone(),
                    eff: dom_eff.clone(),
                    val: None,
                });
                let body_res = self.check(ctx, body, cod, latent_eff, depth + 1);
                ctx.pop();
                let (body_t, body_eff) = body_res?;
                let outer_cap = self.compute_outer_capture(ctx, &body_t)?;
                let min_cap = outer_cap.join(&body_eff)?;
                if !min_cap.le_taint(latent_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "lambda body/capture taint exceeds expected Pi latent_eff",
                    )));
                }
                let cap_eff = if let Some(se) = capture_eff {
                    let ann = self.elab_eff(se)?;
                    if !min_cap.le_taint(&ann) || ann != *latent_eff {
                        return Err(ElabError::TaintDrop(String::from(
                            "lambda capture_eff annotation mismatch",
                        )));
                    }
                    ann
                } else {
                    latent_eff.clone()
                };
                let lam_eff = dom_sort_eff.join(dom_eff)?.join(&cap_eff)?;
                if !lam_eff.le_taint(allowed_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "lambda effect exceeds allowed effect",
                    )));
                }
                return Ok((
                    ETerm::Lam {
                        role: *role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: cap_eff,
                        dom: dom.clone(),
                        body: Box::new(body_t),
                    },
                    lam_eff,
                ));
            }
            (
                SExpr::Let {
                    name,
                    ty,
                    val,
                    body,
                },
                _,
            ) => {
                let (dom_t, val_t, val_eff) = match ty {
                    Some(ty_expr) => {
                        let (dt, _, _) = self.infer_sort(ctx, ty_expr, depth + 1)?;
                        let (vt, ve) = self.check(ctx, val, &dt, allowed_eff, depth + 1)?;
                        (dt, vt, ve)
                    }
                    None => {
                        let (vt, dt, ve) = self.infer(ctx, val, depth + 1)?;
                        (dt, vt, ve)
                    }
                };
                let (_, dom_sort_eff) = self.infer_eterm_type(ctx, &dom_t, depth + 1)?;
                let prefix_eff = dom_sort_eff.join(&val_eff)?;
                if !prefix_eff.le_taint(allowed_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "let-bound value taint exceeds allowed effect (dead-let guard)",
                    )));
                }
                let shifted_exp = eterm_shift(&norm_exp, 1, 0);
                ctx.push(LocalBinder {
                    name: name.clone(),
                    role: RoleSlot::Value,
                    ty: dom_t.clone(),
                    eff: prefix_eff.clone(),
                    val: Some(val_t.clone()),
                });
                let body_res = self.check(ctx, body, &shifted_exp, allowed_eff, depth + 1);
                ctx.pop();
                let (body_t, body_eff) = body_res?;
                let total_eff = prefix_eff.join(&body_eff)?;
                if !total_eff.le_taint(allowed_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "let expression taint exceeds allowed effect",
                    )));
                }
                return Ok((
                    ETerm::Let {
                        dom: Box::new(dom_t),
                        val: Box::new(val_t),
                        body: Box::new(body_t),
                    },
                    total_eff,
                ));
            }
            (SExpr::UnifyCheck { lhs, rhs, body }, _) => {
                let (l_t, l_ty, _) = self.infer(ctx, lhs, depth + 1)?;
                let (r_t, _) = self.check(ctx, rhs, &l_ty, allowed_eff, depth + 1)?;
                self.unify_with_levels(ctx, &l_t, &r_t, depth + 1)?;
                return self.check(ctx, body, &norm_exp, allowed_eff, depth + 1);
            }
            _ => {}
        }

        // Count leading implicit Pis on expected type if expr is an Ident.
        let keep_imp = if matches!(expr, SExpr::Ident { .. }) {
            let mut count = 0;
            let mut cur = &norm_exp;
            while let ETerm::Pi { role, cod, .. } = cur {
                if *role == RoleSlot::Domain {
                    count += 1;
                    cur = cod;
                } else {
                    break;
                }
            }
            count
        } else {
            0
        };

        let (inf_t, inf_ty, inf_eff) =
            self.infer_with_expected_implicits(ctx, expr, keep_imp, depth + 1)?;
        if !inf_eff.le_taint(allowed_eff) {
            return Err(ElabError::TaintDrop(String::from(
                "inferred taint exceeds declared stratum/offers",
            )));
        }
        self.unify_with_levels(ctx, &inf_ty, &norm_exp, depth + 1)?;
        Ok((inf_t, inf_eff))
    }

    pub fn compute_outer_capture(
        &self,
        ctx: &[LocalBinder],
        body: &ETerm,
    ) -> Result<TaintEffect, ElabError> {
        fn collect(t: &ETerm, bdepth: u32, out: &mut BTreeSet<u32>) {
            match t {
                ETerm::Sort(_) | ETerm::Const(..) => {}
                ETerm::Var(i) => {
                    if *i >= bdepth {
                        out.insert(*i - bdepth);
                    }
                }
                ETerm::Pi { dom, cod, .. } | ETerm::Lam { dom, body: cod, .. } => {
                    collect(dom, bdepth, out);
                    collect(cod, bdepth + 1, out);
                }
                ETerm::App(f, a) => {
                    collect(f, bdepth, out);
                    collect(a, bdepth, out);
                }
                ETerm::Let { dom, val, body } => {
                    collect(dom, bdepth, out);
                    collect(val, bdepth, out);
                    collect(body, bdepth + 1, out);
                }
                ETerm::Meta(_, args) => {
                    for a in args {
                        collect(a, bdepth, out);
                    }
                }
            }
        }
        let mut fvs = BTreeSet::new();
        collect(body, 1, &mut fvs);
        let mut acc = TaintEffect::clean_s1();
        for fv in fvs {
            if fv >= 1 {
                let outer_idx = (fv - 1) as usize;
                if outer_idx < ctx.len() {
                    acc = acc.join(&ctx[ctx.len() - 1 - outer_idx].eff)?;
                }
            }
        }
        Ok(acc)
    }

    /// Infer the type & taint of an already-elaborated `ETerm`.
    pub fn infer_eterm_type(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        t: &ETerm,
        depth: u32,
    ) -> Result<(ETerm, TaintEffect), ElabError> {
        if depth > MAX_UNIFY_DEPTH {
            return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
        }
        match t {
            ETerm::Sort(l) => Ok((ETerm::Sort(Level::Succ(Box::new(l.clone()))), TaintEffect::clean_s1())),
            ETerm::Var(i) => {
                let idx = *i as usize;
                if idx >= ctx.len() {
                    return Err(ElabError::Kernel(daoli_kernel::KernelError::UnboundVar {
                        index: *i,
                        ctx_len: ctx.len(),
                    }));
                }
                let e = &ctx[ctx.len() - 1 - idx];
                Ok((eterm_shift(&e.ty, *i + 1, 0), e.eff.clone()))
            }
            ETerm::Const(cid, lvls, effs) => {
                let decl = self
                    .state
                    .env
                    .get(*cid)
                    .ok_or(ElabError::Kernel(daoli_kernel::KernelError::UnknownConst {
                        id: *cid,
                    }))?
                    .clone();
                let mut eff = decl.declared_eff.subst_eff_vars(effs)?;
                for e in effs.iter() {
                    eff = eff.join(e)?;
                }
                let ty = decl
                    .ty
                    .inst_levels_and_effs(lvls, effs, &mut self.state.budget)?;
                Ok((term_to_eterm(&ty), eff))
            }
            ETerm::Pi {
                dom_eff,
                latent_eff,
                dom,
                cod,
                role,
            } => {
                let (ds, de) = self.infer_eterm_type(ctx, dom, depth + 1)?;
                let ETerm::Sort(u1) = eterm_whnf(self.state, ctx, &ds, depth + 1)? else {
                    return Err(ElabError::TypeMismatch(String::from("Pi domain not a Sort")));
                };
                ctx.push(LocalBinder {
                    name: String::from("_p"),
                    role: *role,
                    ty: (**dom).clone(),
                    eff: dom_eff.clone(),
                    val: None,
                });
                let cres = self.infer_eterm_type(ctx, cod, depth + 1);
                ctx.pop();
                let (cs, ce) = cres?;
                let ETerm::Sort(u2) = eterm_whnf(self.state, ctx, &cs, depth + 1)? else {
                    return Err(ElabError::TypeMismatch(String::from("Pi codomain not a Sort")));
                };
                Ok((
                    ETerm::Sort(Level::IMax(Box::new(u1), Box::new(u2))),
                    de.join(&ce)?.join(dom_eff)?.join(latent_eff)?,
                ))
            }
            ETerm::Lam {
                role,
                dom_eff,
                capture_eff,
                dom,
                body,
            } => {
                let (_, de) = self.infer_eterm_type(ctx, dom, depth + 1)?;
                ctx.push(LocalBinder {
                    name: String::from("_l"),
                    role: *role,
                    ty: (**dom).clone(),
                    eff: dom_eff.clone(),
                    val: None,
                });
                let bres = self.infer_eterm_type(ctx, body, depth + 1);
                ctx.pop();
                let (bty, _) = bres?;
                Ok((
                    ETerm::Pi {
                        role: *role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: capture_eff.clone(),
                        dom: dom.clone(),
                        cod: Box::new(bty),
                    },
                    de.join(dom_eff)?.join(capture_eff)?,
                ))
            }
            ETerm::App(f, a) => {
                let (fty, fe) = self.infer_eterm_type(ctx, f, depth + 1)?;
                let norm = eterm_whnf(self.state, ctx, &fty, depth + 1)?;
                let ETerm::Pi {
                    latent_eff, cod, ..
                } = norm
                else {
                    return Err(ElabError::TypeMismatch(String::from(
                        "application head is not a Pi",
                    )));
                };
                let (_, ae) = self.infer_eterm_type(ctx, a, depth + 1)?;
                Ok((eterm_subst_top(&cod, a), fe.join(&ae)?.join(&latent_eff)?))
            }
            ETerm::Let { dom, val, body } => {
                let (_, de) = self.infer_eterm_type(ctx, dom, depth + 1)?;
                let (_, ve) = self.infer_eterm_type(ctx, val, depth + 1)?;
                let pe = de.join(&ve)?;
                ctx.push(LocalBinder {
                    name: String::from("_let"),
                    role: RoleSlot::Value,
                    ty: (**dom).clone(),
                    eff: pe.clone(),
                    val: Some((**val).clone()),
                });
                let bres = self.infer_eterm_type(ctx, body, depth + 1);
                ctx.pop();
                let (bty, be) = bres?;
                Ok((eterm_subst_top(&bty, val), pe.join(&be)?))
            }
            ETerm::Meta(id, args) => {
                if let Some(Some(sol)) = self.state.metas.get(*id as usize).map(|m| m.solution.clone()) {
                    let inst = crate::unify::subst_meta_args(&sol, args);
                    return self.infer_eterm_type(ctx, &inst, depth + 1);
                }
                let entry = self
                    .state
                    .metas
                    .get(*id as usize)
                    .ok_or(ElabError::UnsolvedMeta(*id))?
                    .clone();
                let inst_ty = crate::unify::subst_meta_args(&entry.ty, args);
                Ok((inst_ty, entry.eff))
            }
        }
    }

    pub fn finalize_eterm(&self, root: &ETerm) -> Result<Term, ElabError> {
        let z = eterm_zonk(&self.state.metas, root);
        let z_lvl = self.zonk_levels_in_eterm(&z, true);
        eterm_to_term(&z_lvl)
    }
}

/// Elaborate a full `SModule` into an `ElabState` + `(root_id, decl_inputs)` ready for `CertBundle`!
pub fn elaborate_module(
    module: &SModule,
    seed_env: Option<&Env>,
    seed_root_id: Option<ConstId>,
) -> Result<(ElabState, ConstId, Vec<DeclInput>), ElabError> {
    let mut state = ElabState::new();
    let mut decl_inputs: Vec<DeclInput> = Vec::new();
    let mut last_value_id: Option<ConstId> = None;

    if let Some(env) = seed_env {
        // Seed vocabulary from caller-supplied goal bundle!
        seed_from_env(&mut state, env, &mut decl_inputs)?;
    }

    for decl in &module.decls {
        match decl {
            SDecl::Prelude => {
                install_prelude(&mut state, &mut decl_inputs)?;
            }
            SDecl::Offer {
                id,
                name,
                summary,
                has_lean_anchors,
            } => {
                if *has_lean_anchors {
                    return Err(ElabError::OfferLeanAnchor(format!(
                        "offer '{}' attempted to declare lean_anchor",
                        name
                    )));
                }
                state
                    .env
                    .metadata
                    .register_offer(*id, name.clone(), summary.clone(), *has_lean_anchors)?;
                state.offers.insert(name.clone(), (*id, summary.clone()));
            }
            SDecl::Reading { id, name, summary } => {
                state
                    .env
                    .metadata
                    .register_reading(*id, name.clone(), summary.clone());
                state.readings.insert(name.clone(), (*id, summary.clone()));
            }
            SDecl::Inductive {
                name,
                level_params,
                eff_params,
                declared_eff,
                params,
                ty,
                ctors,
            } => {
                if state.name_to_id.contains_key(name) {
                    return Err(ElabError::DuplicateDecl(name.clone()));
                }
                let ind_id = state.alloc_id();
                let mut ctor_ids = Vec::with_capacity(ctors.len());
                for _ in ctors {
                    ctor_ids.push(state.alloc_id());
                }
                let rec_id = state.alloc_id();

                let mut ectx =
                    ElabContext::new(&mut state, level_params.clone(), eff_params.clone());
                let decl_eff = match declared_eff {
                    Some(se) => ectx.elab_eff(se)?,
                    None => TaintEffect::clean_s1(),
                };
                decl_eff.forbid_reading_u()?;

                // Elaborate parameter binders + inductive type signature
                let mut p_ctx: Vec<LocalBinder> = Vec::new();
                let mut p_terms: Vec<(SBinder, ETerm, TaintEffect)> = Vec::new();
                for pb in params {
                    let dom_expr = pb.ty.as_ref().ok_or_else(|| {
                        ElabError::TypeMismatch(format!(
                            "inductive parameter '{}' requires a type",
                            pb.name
                        ))
                    })?;
                    let (dom_t, _, _) = ectx.infer_sort(&mut p_ctx, dom_expr, 0)?;
                    let dom_eff = match &pb.dom_eff {
                        Some(se) => ectx.elab_eff(se)?,
                        None => TaintEffect::clean_s1(),
                    };
                    p_ctx.push(LocalBinder {
                        name: pb.name.clone(),
                        role: pb.role,
                        ty: dom_t.clone(),
                        eff: dom_eff.clone(),
                        val: None,
                    });
                    p_terms.push((pb.clone(), dom_t, dom_eff));
                }
                let (mut ind_ty_et, _, _) = ectx.infer_sort(&mut p_ctx, ty, 0)?;
                for (pb, dom_t, dom_eff) in p_terms.iter().rev() {
                    ind_ty_et = ETerm::Pi {
                        role: pb.role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: TaintEffect::clean_s1(),
                        dom: Box::new(dom_t.clone()),
                        cod: Box::new(ind_ty_et),
                    };
                }
                let ind_ty = ectx.finalize_eterm(&ind_ty_et)?;

                // Register temporary inductive placeholder so constructors can mention `name`!
                // Wait: we can't call Env::add_decl yet, so we temporarily evaluate constructor types
                // using a pseudo-const mapping or direct check? Wait: `ectx.infer_sort` looks up `name` in `state.env`!
                // So let's compute constructor types by knowing `ind_id` and `ind_ty`!
                // Actually, let's check how `ectx.infer` looks up `name`: it reads `state.env.get(cid)`.
                // If we insert a provisional `DeclInput`? No, `Env` doesn't expose `insert`, `Env::add_decl` validates ctors atomically!
                // Instead, let's add a small `provisional_ind` map on `ElabContext` or check in `elab_ctor_expr`!
                // Wait: even simpler! In `ectx`, we can handle `inductive_self: Option<(String, ConstId, Term, u32, u32)>` or handle constructor elaboration directly!
                // Let's check: constructors only refer to `ind_name` in their fields and return type!
                // Let's pass `self_ind: Option<(&str, ConstId, &Term, u32, u32)>` or put a helper on `ElabContext`:
                // Even cleaner: `ElabState` can have `provisional: Option<(String, ConstId, Term, u32, u32)>`!
                // Wait: `unify.rs` already has `ElabState` — let's check if we need `provisional` on `ElabState` or just handle `SExpr::Ident`?
                // Wait: let's add `provisional: Option<(ConstId, Term, u32, u32)>`? We can't edit `unify.rs` in the same sentence, or we can! Actually `unify.rs` is ours and tiny to add one field, OR we can elaborate inductive via `provisional` right in `elab.rs`? No, `infer` is in `elab.rs`, and `infer_eterm_type` is in `elab.rs`!
                // Let's check: if we just resolve `name` -> `Const(ind_id, ...)` in a pre-pass or in `elab.rs`? `elab.rs` owns `infer` AND `infer_eterm_type`!
                // So in `elab.rs` we only need `ElabContext` to have `provisional: Option<(String, ConstId, ETerm, u32, u32)>`!
                // Wait: `eterm_whnf` in `unify.rs` looks up `state.env.get(id)` which returns `None` for provisional `ind_id` — which is ALREADY right because an inductive type former is neutral (doesn't reduce)!
                // That means `ElabContext` having `provisional` requires ZERO changes to `unify.rs`! Awesome!
                let mut ctor_inputs = Vec::with_capacity(ctors.len());
                let mut ctor_binder_metas = Vec::with_capacity(ctors.len());
                let ind_ty_eterm = term_to_eterm(&ind_ty);

                for (c_idx, sc) in ctors.iter().enumerate() {
                    let mut c_ctx = p_ctx.clone();
                    let mut field_terms = Vec::new();
                    for fb in &sc.fields {
                        let dom_expr = fb.ty.as_ref().ok_or_else(|| {
                            ElabError::TypeMismatch(format!(
                                "constructor field '{}' requires a type",
                                fb.name
                            ))
                        })?;
                        let (dom_t, _, _) = infer_sort_with_self(
                            &mut ectx,
                            &mut c_ctx,
                            dom_expr,
                            Some((name, ind_id, &ind_ty_eterm, level_params.len() as u32, eff_params.len() as u32)),
                            0,
                        )?;
                        let dom_eff = match &fb.dom_eff {
                            Some(se) => ectx.elab_eff(se)?,
                            None => TaintEffect::clean_s1(),
                        };
                        c_ctx.push(LocalBinder {
                            name: fb.name.clone(),
                            role: fb.role,
                            ty: dom_t.clone(),
                            eff: dom_eff.clone(),
                            val: None,
                        });
                        field_terms.push((fb.clone(), dom_t, dom_eff));
                    }

                    let ret_et = if let Some(ret_expr) = &sc.ret {
                        let (rt, _, _) = infer_sort_with_self(
                            &mut ectx,
                            &mut c_ctx,
                            ret_expr,
                            Some((name, ind_id, &ind_ty_eterm, level_params.len() as u32, eff_params.len() as u32)),
                            0,
                        )?;
                        rt
                    } else {
                        // Default: `Ind.{u...}@{e...} param_0 ... param_{np-1}`
                        let np = p_terms.len();
                        let nf = field_terms.len();
                        let lvls: Vec<Level> = (0..level_params.len())
                            .map(|i| Level::Param(i as u32))
                            .collect();
                        let effs: Vec<TaintEffect> = (0..eff_params.len())
                            .map(|i| TaintEffect::eff_var(Stratum::S1, i as u32))
                            .collect();
                        let head = ETerm::Const(
                            ind_id,
                            lvls.into_boxed_slice(),
                            effs.into_boxed_slice(),
                        );
                        let pargs: Vec<ETerm> = (0..np)
                            .map(|p| ETerm::Var((nf + (np - 1 - p)) as u32))
                            .collect();
                        mk_eterm_apps(head, pargs)
                    };

                    let mut cty_et = ret_et;
                    for (fb, dom_t, dom_eff) in field_terms.iter().rev() {
                        cty_et = ETerm::Pi {
                            role: fb.role,
                            dom_eff: dom_eff.clone(),
                            latent_eff: TaintEffect::clean_s1(),
                            dom: Box::new(dom_t.clone()),
                            cod: Box::new(cty_et),
                        };
                    }
                    for (pb, dom_t, dom_eff) in p_terms.iter().rev() {
                        cty_et = ETerm::Pi {
                            role: pb.role,
                            dom_eff: dom_eff.clone(),
                            latent_eff: TaintEffect::clean_s1(),
                            dom: Box::new(dom_t.clone()),
                            cod: Box::new(cty_et),
                        };
                    }

                    let cty = ectx.finalize_eterm(&cty_et)?;
                    let full_cname = if sc.name.contains('.') {
                        sc.name.clone()
                    } else {
                        format!("{}.{}", name, sc.name)
                    };
                    let mut bk: Vec<BinderKind> = p_terms.iter().map(|(b, _, _)| b.kind).collect();
                    bk.extend(field_terms.iter().map(|(b, _, _)| b.kind));
                    ctor_binder_metas.push((ctor_ids[c_idx], full_cname.clone(), sc.name.clone(), bk));
                    ctor_inputs.push(CtorInput {
                        id: ctor_ids[c_idx],
                        name: full_cname,
                        ty: cty,
                    });
                }

                let ind_input = DeclInput::Inductive(InductiveInput {
                    id: ind_id,
                    name: name.clone(),
                    level_params: level_params.len() as u32,
                    eff_params: eff_params.len() as u32,
                    declared_eff: decl_eff,
                    num_params: params.len() as u32,
                    mutual_count: 1,
                    ty: ind_ty,
                    ctors: ctor_inputs,
                    rec_id,
                    rec_name: format!("{}.rec", name),
                    level_constraints: vec![],
                });

                let mut kbudget = state.budget.clone();
                state.env.add_decl(ind_input.clone(), &mut kbudget)?;
                state.budget = kbudget;
                decl_inputs.push(ind_input);

                let ind_bk: Vec<BinderKind> = params.iter().map(|b| b.kind).collect();
                state.name_to_id.insert(name.clone(), ind_id);
                state.decl_metas.insert(
                    ind_id,
                    DeclElabMeta {
                        id: ind_id,
                        name: name.clone(),
                        binder_kinds: ind_bk,
                    },
                );
                for (cid, full_cname, short_cname, bk) in ctor_binder_metas {
                    state.name_to_id.insert(full_cname.clone(), cid);
                    state.name_to_id.entry(short_cname).or_insert(cid);
                    state.decl_metas.insert(
                        cid,
                        DeclElabMeta {
                            id: cid,
                            name: full_cname,
                            binder_kinds: bk,
                        },
                    );
                }
                let rec_name = format!("{}.rec", name);
                state.name_to_id.insert(rec_name.clone(), rec_id);
                state.decl_metas.insert(
                    rec_id,
                    DeclElabMeta {
                        id: rec_id,
                        name: rec_name,
                        binder_kinds: Vec::new(),
                    },
                );
            }
            SDecl::Def {
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                transparent,
                params,
                ty,
                val,
                is_thm,
            } => {
                if *totality == Totality::Partial {
                    return Err(ElabError::PartialInLogical(format!(
                        "partial declaration '{}' cannot enter logical environment",
                        name
                    )));
                }
                // Allow overriding/defining the goal root if seed_root_id is supplied and name matches!
                let decl_id = if state.name_to_id.contains_key(name) {
                    return Err(ElabError::DuplicateDecl(name.clone()));
                } else if let Some(srid) = seed_root_id {
                    if seed_env.is_some() && module.decls.last() == Some(decl) {
                        srid
                    } else {
                        state.alloc_id()
                    }
                } else {
                    state.alloc_id()
                };

                let mut ectx =
                    ElabContext::new(&mut state, level_params.clone(), eff_params.clone());
                let decl_eff = match declared_eff {
                    Some(se) => ectx.elab_eff(se)?,
                    None => TaintEffect::clean_s1(),
                };
                decl_eff.forbid_reading_u()?;

                // Build parameter telescope
                let mut p_ctx: Vec<LocalBinder> = Vec::new();
                let mut p_terms: Vec<(SBinder, ETerm, TaintEffect)> = Vec::new();
                for pb in params {
                    let dom_expr = pb.ty.as_ref().ok_or_else(|| {
                        ElabError::TypeMismatch(format!(
                            "parameter '{}' requires a type",
                            pb.name
                        ))
                    })?;
                    let (dom_t, _, dom_eff_inf) = ectx.infer_sort(&mut p_ctx, dom_expr, 0)?;
                    if !dom_eff_inf.le_taint(&decl_eff) {
                        return Err(ElabError::TaintDrop(String::from(
                            "parameter domain taint exceeds declaration effect",
                        )));
                    }
                    let dom_eff = match &pb.dom_eff {
                        Some(se) => ectx.elab_eff(se)?,
                        None => TaintEffect::clean_s1(),
                    };
                    dom_eff.forbid_reading_u()?;
                    p_ctx.push(LocalBinder {
                        name: pb.name.clone(),
                        role: pb.role,
                        ty: dom_t.clone(),
                        eff: dom_eff.clone(),
                        val: None,
                    });
                    p_terms.push((pb.clone(), dom_t, dom_eff));
                }

                let (ret_ty_et, _, ret_eff) = ectx.infer_sort(&mut p_ctx, ty, 0)?;
                if !ret_eff.le_taint(&decl_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "return type taint exceeds declaration effect",
                    )));
                }

                let (mut body_et, body_eff) =
                    ectx.check(&mut p_ctx, val, &ret_ty_et, &decl_eff, 0)?;
                if !body_eff.le_taint(&decl_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "body taint exceeds declaration effect",
                    )));
                }

                // Wrap parameter binders around both type and body
                let mut full_ty_et = ret_ty_et;
                let mut cap_acc = body_eff;
                for (pb, dom_t, dom_eff) in p_terms.iter().rev() {
                    let outer_cap = ectx.compute_outer_capture(&[], &body_et).unwrap_or_else(|_| TaintEffect::clean_s1());
                    let _ = outer_cap;
                    let lat = cap_acc.join(dom_eff)?;
                    full_ty_et = ETerm::Pi {
                        role: pb.role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: lat.clone(),
                        dom: Box::new(dom_t.clone()),
                        cod: Box::new(full_ty_et),
                    };
                    body_et = ETerm::Lam {
                        role: pb.role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: lat.clone(),
                        dom: Box::new(dom_t.clone()),
                        body: Box::new(body_et),
                    };
                    cap_acc = lat;
                }
                //Wait: recompute exact nested captures for wrapped parameter lambdas!
                let mut full_ty_et_fixed = full_ty_et;
                let mut body_et_fixed = body_et;
                if !p_terms.is_empty() {
                    // Re-extract innermost body & ret_ty and compute exact capture per binder.
                    let (inner_ty, inner_body) = peel_pis_and_lams(
                        &full_ty_et_fixed,
                        &body_et_fixed,
                        p_terms.len(),
                    );
                    let mut rebuilt_ty = inner_ty;
                    let mut rebuilt_body = inner_body;
                    for idx in (0..p_terms.len()).rev() {
                        let (pb, dom_t, dom_eff) = &p_terms[idx];
                        let outer_ctx = &p_ctx[..idx];
                        let outer_cap = ectx.compute_outer_capture(outer_ctx, &rebuilt_body)?;
                        let (_, b_eff) = {
                            let mut tmp_ctx = p_ctx[..=idx].to_vec();
                            ectx.infer_eterm_type(&mut tmp_ctx, &rebuilt_body, 0)?
                        };
                        let cap = outer_cap.join(&b_eff)?.join(&decl_eff)?;
                        rebuilt_ty = ETerm::Pi {
                            role: pb.role,
                            dom_eff: dom_eff.clone(),
                            latent_eff: cap.clone(),
                            dom: Box::new(dom_t.clone()),
                            cod: Box::new(rebuilt_ty),
                        };
                        rebuilt_body = ETerm::Lam {
                            role: pb.role,
                            dom_eff: dom_eff.clone(),
                            capture_eff: cap,
                            dom: Box::new(dom_t.clone()),
                            body: Box::new(rebuilt_body),
                        };
                    }
                    full_ty_et_fixed = rebuilt_ty;
                    body_et_fixed = rebuilt_body;
                }

                let final_ty = ectx.finalize_eterm(&full_ty_et_fixed)?;
                let final_val = ectx.finalize_eterm(&body_et_fixed)?;

                let decl_input = if *is_thm {
                    DeclInput::Thm {
                        id: decl_id,
                        name: name.clone(),
                        level_params: level_params.len() as u32,
                        eff_params: eff_params.len() as u32,
                        declared_eff: decl_eff,
                        totality: *totality,
                        ty: final_ty,
                        proof: final_val,
                        level_constraints: vec![],
                    }
                } else {
                    DeclInput::Def {
                        id: decl_id,
                        name: name.clone(),
                        level_params: level_params.len() as u32,
                        eff_params: eff_params.len() as u32,
                        declared_eff: decl_eff,
                        totality: *totality,
                        ty: final_ty,
                        val: final_val,
                        transparent: *transparent,
                        level_constraints: vec![],
                    }
                };

                let mut kbudget = state.budget.clone();
                state.env.add_decl(decl_input.clone(), &mut kbudget)?;
                state.budget = kbudget;
                decl_inputs.push(decl_input);

                let bk: Vec<BinderKind> = p_terms.iter().map(|(b, _, _)| b.kind).collect();
                state.name_to_id.insert(name.clone(), decl_id);
                state.decl_metas.insert(
                    decl_id,
                    DeclElabMeta {
                        id: decl_id,
                        name: name.clone(),
                        binder_kinds: bk,
                    },
                );
                last_value_id = Some(decl_id);
            }
        }
    }

    let root_id = last_value_id.ok_or_else(|| {
        ElabError::MissingGoalRoot(String::from("module contains no theorem or definition root"))
    })?;
    Ok((state, root_id, decl_inputs))
}

fn peel_pis_and_lams(ty: &ETerm, body: &ETerm, n: usize) -> (ETerm, ETerm) {
    let mut cur_t = ty;
    let mut cur_b = body;
    for _ in 0..n {
        if let ETerm::Pi { cod, .. } = cur_t {
            cur_t = cod;
        }
        if let ETerm::Lam { body: b, .. } = cur_b {
            cur_b = b;
        }
    }
    (cur_t.clone(), cur_b.clone())
}

fn infer_sort_with_self(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    expr: &SExpr,
    self_ind: Option<(&str, ConstId, &ETerm, u32, u32)>,
    depth: u32,
) -> Result<(ETerm, Level, TaintEffect), ElabError> {
    // Rewrite occurrences of `self_ind` inside SExpr or evaluate directly:
    // Actually if `self_ind` is referenced in `expr`, we can temporarily rewrite `Ident(self_name)`?
    // Even cleaner: handle `App` / `Pi` / `Ident` recursively here for constructor types!
    if let Some((sname, sid, _sty, lp, ep)) = self_ind {
        fn subst_self_sexpr(
            e: &SExpr,
            sname: &str,
            sid: ConstId,
            lp: u32,
            ep: u32,
        ) -> Option<ETerm> {
            let _ = (e, sname, sid, lp, ep);
            None
        }
        let _ = subst_self_sexpr;
        let (et, ty, eff) = infer_with_self(ectx, ctx, expr, sname, sid, _sty, lp, ep, depth)?;
        let norm = eterm_whnf(ectx.state, ctx, &ty, depth + 1)?;
        match norm {
            ETerm::Sort(l) => Ok((et, l, eff)),
            _ => Err(ElabError::TypeMismatch(String::from(
                "expected Sort in inductive constructor",
            ))),
        }
    } else {
        ectx.infer_sort(ctx, expr, depth)
    }
}

#[allow(clippy::too_many_arguments)]
fn infer_with_self(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    expr: &SExpr,
    sname: &str,
    sid: ConstId,
    sty: &ETerm,
    lp: u32,
    ep: u32,
    depth: u32,
) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
    if depth > MAX_UNIFY_DEPTH {
        return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
    }
    match expr {
        SExpr::Ident {
            name,
            levels,
            effs,
            ..
        } if name == sname && !ctx.iter().any(|b| b.name == *name) => {
            let lvls = match levels {
                Some(ls) => ls
                    .iter()
                    .map(|l| ectx.elab_level(l))
                    .collect::<Result<Vec<_>, _>>()?,
                None => (0..lp).map(|i| Level::Param(i)).collect(),
            };
            let effs_vec = match effs {
                Some(es) => es
                    .iter()
                    .map(|e| ectx.elab_eff(e))
                    .collect::<Result<Vec<_>, _>>()?,
                None => (0..ep)
                    .map(|i| TaintEffect::eff_var(Stratum::S1, i))
                    .collect(),
            };
            Ok((
                ETerm::Const(sid, lvls.into_boxed_slice(), effs_vec.into_boxed_slice()),
                sty.clone(),
                TaintEffect::clean_s1(),
            ))
        }
        SExpr::App(f, a) => {
            let (ft, fty, fe) = infer_with_self(ectx, ctx, f, sname, sid, sty, lp, ep, depth + 1)?;
            let norm = eterm_whnf(ectx.state, ctx, &fty, depth + 1)?;
            let ETerm::Pi {
                dom_eff: _,
                latent_eff,
                dom,
                cod,
                ..
            } = norm
            else {
                return Err(ElabError::TypeMismatch(String::from(
                    "expected Pi in inductive constructor app",
                )));
            };
            let (at, _, ae) = infer_with_self(ectx, ctx, a, sname, sid, sty, lp, ep, depth + 1)?;
            let res_ty = eterm_subst_top(&cod, &at);
            let _ = &dom;
            Ok((ETerm::app(ft, at), res_ty, fe.join(&ae)?.join(&latent_eff)?))
        }
        SExpr::Pi {
            binder,
            latent_eff,
            cod,
        } => {
            let dom_expr = binder.ty.as_ref().ok_or_else(|| {
                ElabError::TypeMismatch(String::from("binder requires domain type"))
            })?;
            let (dt, dty, de) =
                infer_with_self(ectx, ctx, dom_expr, sname, sid, sty, lp, ep, depth + 1)?;
            let ETerm::Sort(u1) = eterm_whnf(ectx.state, ctx, &dty, depth + 1)? else {
                return Err(ElabError::TypeMismatch(String::from("domain not a Sort")));
            };
            let dom_eff = match &binder.dom_eff {
                Some(se) => ectx.elab_eff(se)?,
                None => TaintEffect::clean_s1(),
            };
            let lat_eff = match latent_eff {
                Some(se) => ectx.elab_eff(se)?,
                None => TaintEffect::clean_s1(),
            };
            ctx.push(LocalBinder {
                name: binder.name.clone(),
                role: binder.role,
                ty: dt.clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            let (ct, cty, ce) =
                infer_with_self(ectx, ctx, cod, sname, sid, sty, lp, ep, depth + 1)?;
            ctx.pop();
            let ETerm::Sort(u2) = eterm_whnf(ectx.state, ctx, &cty, depth + 1)? else {
                return Err(ElabError::TypeMismatch(String::from("codomain not a Sort")));
            };
            Ok((
                ETerm::Pi {
                    role: binder.role,
                    dom_eff: dom_eff.clone(),
                    latent_eff: lat_eff.clone(),
                    dom: Box::new(dt),
                    cod: Box::new(ct),
                },
                ETerm::Sort(Level::IMax(Box::new(u1), Box::new(u2))),
                de.join(&ce)?.join(&dom_eff)?.join(&lat_eff)?,
            ))
        }
        other => ectx.infer(ctx, other, depth + 1),
    }
}

fn seed_from_env(
    state: &mut ElabState,
    env: &Env,
    decl_inputs: &mut Vec<DeclInput>,
) -> Result<(), ElabError> {
    for &id in env.decl_order() {
        let d = env.get(id).unwrap().clone();
        let di = match &d.kind {
            DeclKind::Def { val, transparent } => DeclInput::Def {
                id: d.id,
                name: d.name.clone(),
                level_params: d.level_params,
                eff_params: d.eff_params,
                declared_eff: d.declared_eff.clone(),
                totality: Totality::Total,
                ty: d.ty.clone(),
                val: val.clone(),
                transparent: *transparent,
                level_constraints: d.level_constraints.clone(),
            },
            DeclKind::Thm { proof } => DeclInput::Thm {
                id: d.id,
                name: d.name.clone(),
                level_params: d.level_params,
                eff_params: d.eff_params,
                declared_eff: d.declared_eff.clone(),
                totality: Totality::Total,
                ty: d.ty.clone(),
                proof: proof.clone(),
                level_constraints: d.level_constraints.clone(),
            },
            DeclKind::Inductive(info) => {
                let mut ctors = Vec::new();
                for &cid in &info.ctor_ids {
                    let cd = env.get(cid).unwrap();
                    ctors.push(CtorInput {
                        id: cd.id,
                        name: cd.name.clone(),
                        ty: cd.ty.clone(),
                    });
                }
                let rec = env.get(info.rec_id).unwrap();
                DeclInput::Inductive(InductiveInput {
                    id: d.id,
                    name: d.name.clone(),
                    level_params: d.level_params,
                    eff_params: d.eff_params,
                    declared_eff: d.declared_eff.clone(),
                    num_params: info.num_params,
                    mutual_count: 1,
                    ty: d.ty.clone(),
                    ctors,
                    rec_id: info.rec_id,
                    rec_name: rec.name.clone(),
                    level_constraints: d.level_constraints.clone(),
                })
            }
            DeclKind::Ctor(_) | DeclKind::Recursor(_) => {
                state.name_to_id.insert(d.name.clone(), d.id);
                if let Some(leaf) = d.name.rsplit('.').next() {
                    state.name_to_id.entry(String::from(leaf)).or_insert(d.id);
                }
                state.decl_metas.insert(
                    d.id,
                    DeclElabMeta {
                        id: d.id,
                        name: d.name.clone(),
                        binder_kinds: Vec::new(),
                    },
                );
                continue;
            }
        };
        let mut kbudget = state.budget.clone();
        state.env.add_decl(di.clone(), &mut kbudget)?;
        state.budget = kbudget;
        decl_inputs.push(di);
        state.name_to_id.insert(d.name.clone(), d.id);
        state.decl_metas.insert(
            d.id,
            DeclElabMeta {
                id: d.id,
                name: d.name.clone(),
                binder_kinds: Vec::new(),
            },
        );
    }
    Ok(())
}

/// Install the standard verified prelude (`DBool`, `DNat`, `DEq`, `DFalse`, `DTrue`, `DAnd`, `DOr`,
/// `dnot`, `bnot`, `band`, `dadd`), every declaration checked by `Env::add_decl`.
pub fn install_prelude(
    state: &mut ElabState,
    decl_inputs: &mut Vec<DeclInput>,
) -> Result<(), ElabError> {
    if state.name_to_id.contains_key("DBool") {
        return Ok(());
    }
    let add = |state: &mut ElabState,
               decl_inputs: &mut Vec<DeclInput>,
               di: DeclInput,
               metas: Vec<(ConstId, String, Option<String>, Vec<BinderKind>)>|
     -> Result<(), ElabError> {
        let mut kb = state.budget.clone();
        state.env.add_decl(di.clone(), &mut kb)?;
        state.budget = kb;
        decl_inputs.push(di);
        for (id, full, short, bk) in metas {
            state.name_to_id.insert(full.clone(), id);
            if let Some(s) = short {
                state.name_to_id.entry(s).or_insert(id);
            }
            state.decl_metas.insert(
                id,
                DeclElabMeta {
                    id,
                    name: full,
                    binder_kinds: bk,
                },
            );
        }
        Ok(())
    };

    // 1..4: DBool
    let bool_id = 1;
    let bfalse_id = 2;
    let btrue_id = 3;
    let bool_rec_id = 4;
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: bool_id,
            name: String::from("DBool"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::type0(),
            ctors: vec![
                CtorInput {
                    id: bfalse_id,
                    name: String::from("DBool.bfalse"),
                    ty: Term::const_simple(bool_id),
                },
                CtorInput {
                    id: btrue_id,
                    name: String::from("DBool.btrue"),
                    ty: Term::const_simple(bool_id),
                },
            ],
            rec_id: bool_rec_id,
            rec_name: String::from("DBool.rec"),
            level_constraints: vec![],
        }),
        vec![
            (bool_id, String::from("DBool"), Some(String::from("Bool")), vec![]),
            (bfalse_id, String::from("DBool.bfalse"), Some(String::from("bfalse")), vec![]),
            (btrue_id, String::from("DBool.btrue"), Some(String::from("btrue")), vec![]),
            (bool_rec_id, String::from("DBool.rec"), None, vec![]),
        ],
    )?;

    // 10..13: DNat
    let nat_id = 10;
    let zero_id = 11;
    let succ_id = 12;
    let nat_rec_id = 13;
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: nat_id,
            name: String::from("DNat"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::type0(),
            ctors: vec![
                CtorInput {
                    id: zero_id,
                    name: String::from("DNat.zero"),
                    ty: Term::const_simple(nat_id),
                },
                CtorInput {
                    id: succ_id,
                    name: String::from("DNat.succ"),
                    ty: Term::pi_clean(
                        RoleSlot::Domain,
                        Term::const_simple(nat_id),
                        Term::const_simple(nat_id),
                    ),
                },
            ],
            rec_id: nat_rec_id,
            rec_name: String::from("DNat.rec"),
            level_constraints: vec![],
        }),
        vec![
            (nat_id, String::from("DNat"), Some(String::from("Nat")), vec![]),
            (zero_id, String::from("DNat.zero"), Some(String::from("zero")), vec![]),
            (succ_id, String::from("DNat.succ"), Some(String::from("succ")), vec![]),
            (nat_rec_id, String::from("DNat.rec"), None, vec![]),
        ],
    )?;

    // 14: dadd : DNat -> DNat -> DNat
    let nat_ty = Term::const_simple(nat_id);
    let add_ty = Term::pi_clean(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::pi_clean(RoleSlot::Value, nat_ty.clone(), nat_ty.clone()),
    );
    let motive = Term::lam_clean(RoleSlot::Value, nat_ty.clone(), nat_ty.clone());
    let succ_minor = Term::lam_clean(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::lam_clean(
            RoleSlot::Premise,
            nat_ty.clone(),
            Term::app(Term::const_simple(succ_id), Term::var(0)),
        ),
    );
    let add_body = Term::lam_clean(
        RoleSlot::Value,
        nat_ty.clone(),
        Term::lam_clean(
            RoleSlot::Value,
            nat_ty.clone(),
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::const_with(nat_rec_id, vec![Level::one()], vec![]),
                            motive,
                        ),
                        Term::var(0),
                    ),
                    succ_minor,
                ),
                Term::var(1),
            ),
        ),
    );
    add(
        state,
        decl_inputs,
        DeclInput::Def {
            id: 14,
            name: String::from("dadd"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: add_ty,
            val: add_body,
            transparent: true,
            level_constraints: vec![],
        },
        vec![(14, String::from("dadd"), None, vec![BinderKind::Explicit, BinderKind::Explicit])],
    )?;

    // 15: bnot : DBool -> DBool
    let bool_ty = Term::const_simple(bool_id);
    let bnot_ty = Term::pi_clean(RoleSlot::Value, bool_ty.clone(), bool_ty.clone());
    let bnot_motive = Term::lam_clean(RoleSlot::Value, bool_ty.clone(), bool_ty.clone());
    let bnot_body = Term::lam_clean(
        RoleSlot::Value,
        bool_ty.clone(),
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::const_with(bool_rec_id, vec![Level::one()], vec![]),
                        bnot_motive,
                    ),
                    Term::const_simple(btrue_id),
                ),
                Term::const_simple(bfalse_id),
            ),
            Term::var(0),
        ),
    );
    add(
        state,
        decl_inputs,
        DeclInput::Def {
            id: 15,
            name: String::from("bnot"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: bnot_ty,
            val: bnot_body,
            transparent: true,
            level_constraints: vec![],
        },
        vec![(15, String::from("bnot"), None, vec![BinderKind::Explicit])],
    )?;

    // 16: band : DBool -> DBool -> DBool
    let band_ty = Term::pi_clean(
        RoleSlot::Value,
        bool_ty.clone(),
        Term::pi_clean(RoleSlot::Value, bool_ty.clone(), bool_ty.clone()),
    );
    let band_motive = Term::lam_clean(RoleSlot::Value, bool_ty.clone(), bool_ty.clone());
    let band_body = Term::lam_clean(
        RoleSlot::Value,
        bool_ty.clone(),
        Term::lam_clean(
            RoleSlot::Value,
            bool_ty.clone(),
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::const_with(bool_rec_id, vec![Level::one()], vec![]),
                            band_motive,
                        ),
                        Term::const_simple(bfalse_id),
                    ),
                    Term::var(0),
                ),
                Term::var(1),
            ),
        ),
    );
    add(
        state,
        decl_inputs,
        DeclInput::Def {
            id: 16,
            name: String::from("band"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: band_ty,
            val: band_body,
            transparent: true,
            level_constraints: vec![],
        },
        vec![(16, String::from("band"), None, vec![BinderKind::Explicit, BinderKind::Explicit])],
    )?;

    // 20..22: DEq.{u}
    let eq_id = 20;
    let refl_id = 21;
    let eq_rec_id = 22;
    let eq_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::sort(Level::param(0)),
        Term::pi_clean(
            RoleSlot::Value,
            Term::var(0),
            Term::pi_clean(RoleSlot::Value, Term::var(1), Term::prop()),
        ),
    );
    let refl_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::sort(Level::param(0)),
        Term::pi_clean(
            RoleSlot::Value,
            Term::var(0),
            Term::app(
                Term::app(
                    Term::app(
                        Term::const_with(eq_id, vec![Level::param(0)], vec![]),
                        Term::var(1),
                    ),
                    Term::var(0),
                ),
                Term::var(0),
            ),
        ),
    );
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: eq_id,
            name: String::from("DEq"),
            level_params: 1,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: eq_ty,
            ctors: vec![CtorInput {
                id: refl_id,
                name: String::from("DEq.refl"),
                ty: refl_ty,
            }],
            rec_id: eq_rec_id,
            rec_name: String::from("DEq.rec"),
            level_constraints: vec![],
        }),
        vec![
            (eq_id, String::from("DEq"), Some(String::from("Eq")), vec![]),
            (refl_id, String::from("DEq.refl"), Some(String::from("refl")), vec![BinderKind::Implicit]),
            (eq_rec_id, String::from("DEq.rec"), None, vec![]),
        ],
    )?;

    // 23..24: DFalse
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: 23,
            name: String::from("DFalse"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::prop(),
            ctors: vec![],
            rec_id: 24,
            rec_name: String::from("DFalse.rec"),
            level_constraints: vec![],
        }),
        vec![
            (23, String::from("DFalse"), Some(String::from("False")), vec![]),
            (24, String::from("DFalse.rec"), None, vec![]),
        ],
    )?;

    // 25..27: DTrue
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: 25,
            name: String::from("DTrue"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 0,
            mutual_count: 1,
            ty: Term::prop(),
            ctors: vec![CtorInput {
                id: 26,
                name: String::from("DTrue.intro"),
                ty: Term::const_simple(25),
            }],
            rec_id: 27,
            rec_name: String::from("DTrue.rec"),
            level_constraints: vec![],
        }),
        vec![
            (25, String::from("DTrue"), Some(String::from("True")), vec![]),
            (26, String::from("DTrue.intro"), Some(String::from("trivial")), vec![]),
            (27, String::from("DTrue.rec"), None, vec![]),
        ],
    )?;

    // 28..30: DAnd
    let and_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop()),
    );
    let conj_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Proof,
                Term::var(1),
                Term::pi_clean(
                    RoleSlot::Proof,
                    Term::var(1),
                    Term::app(
                        Term::app(Term::const_simple(28), Term::var(3)),
                        Term::var(2),
                    ),
                ),
            ),
        ),
    );
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: 28,
            name: String::from("DAnd"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: and_ty,
            ctors: vec![CtorInput {
                id: 29,
                name: String::from("DAnd.conj"),
                ty: conj_ty,
            }],
            rec_id: 30,
            rec_name: String::from("DAnd.rec"),
            level_constraints: vec![],
        }),
        vec![
            (28, String::from("DAnd"), Some(String::from("And")), vec![]),
            (
                29,
                String::from("DAnd.conj"),
                Some(String::from("conj")),
                vec![BinderKind::Implicit, BinderKind::Implicit],
            ),
            (30, String::from("DAnd.rec"), None, vec![]),
        ],
    )?;

    // 31..34: DOr
    let or_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop()),
    );
    let inl_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Proof,
                Term::var(1),
                Term::app(
                    Term::app(Term::const_simple(31), Term::var(2)),
                    Term::var(1),
                ),
            ),
        ),
    );
    let inr_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(
            RoleSlot::Domain,
            Term::prop(),
            Term::pi_clean(
                RoleSlot::Proof,
                Term::var(0),
                Term::app(
                    Term::app(Term::const_simple(31), Term::var(2)),
                    Term::var(1),
                ),
            ),
        ),
    );
    add(
        state,
        decl_inputs,
        DeclInput::Inductive(InductiveInput {
            id: 31,
            name: String::from("DOr"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            num_params: 2,
            mutual_count: 1,
            ty: or_ty,
            ctors: vec![
                CtorInput {
                    id: 32,
                    name: String::from("DOr.inl"),
                    ty: inl_ty,
                },
                CtorInput {
                    id: 33,
                    name: String::from("DOr.inr"),
                    ty: inr_ty,
                },
            ],
            rec_id: 34,
            rec_name: String::from("DOr.rec"),
            level_constraints: vec![],
        }),
        vec![
            (31, String::from("DOr"), Some(String::from("Or")), vec![]),
            (
                32,
                String::from("DOr.inl"),
                Some(String::from("inl")),
                vec![BinderKind::Implicit, BinderKind::Implicit],
            ),
            (
                33,
                String::from("DOr.inr"),
                Some(String::from("inr")),
                vec![BinderKind::Implicit, BinderKind::Implicit],
            ),
            (34, String::from("DOr.rec"), None, vec![]),
        ],
    )?;

    // 35: dnot (P : Prop) : Prop := P -> DFalse
    add(
        state,
        decl_inputs,
        DeclInput::Def {
            id: 35,
            name: String::from("dnot"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop()),
            val: Term::lam_clean(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi_clean(RoleSlot::Premise, Term::var(0), Term::const_simple(23)),
            ),
            transparent: true,
            level_constraints: vec![],
        },
        vec![(35, String::from("dnot"), Some(String::from("Not")), vec![BinderKind::Explicit])],
    )?;

    state.next_const_id = state.next_const_id.max(40);
    Ok(())
}
