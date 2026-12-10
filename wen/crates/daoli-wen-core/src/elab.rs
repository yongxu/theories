//! Elaborator from `Wen-Core` surface AST (`Module`) into `daoli-kernel-v2`
//! declarations (`DeclInputV2`) checked directly in an initially empty `Env::new()`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel_v2::{
    infer_type_with_ctx, is_def_eq_with_ctx, level_is_always_zero, whnf_with_ctx, CertBundleV2,
    ConstId, CtorInputV2, DeclInputV2, Env, GoalFrameV2, InductiveInputV2, KernelBudget, Level,
    LocalEntry, PrecondHeader, RoleSlot, Term,
};

use crate::ast::{
    wall_tags_to_taint, Binder, CoalesceDecl, Decl, DualName, LevelExpr, Module, PrecondAst,
    TermExpr,
};
use crate::error::WenCoreError;
use crate::skin::{SkinMap, SkinRegistry};

#[derive(Clone, Debug)]
struct SymEntry {
    id: ConstId,
    level_params: u32,
}

#[derive(Clone, Debug)]
struct LocalScope {
    names: Vec<String>,
    ctx: Vec<LocalEntry>,
}

impl LocalScope {
    fn new() -> Self {
        Self {
            names: Vec::new(),
            ctx: Vec::new(),
        }
    }

    fn push(&mut self, name: String, ty: Term) {
        self.names.push(name);
        self.ctx.push(LocalEntry { ty, val: None });
    }

    fn push_let(&mut self, name: String, ty: Term, val: Term) {
        self.names.push(name);
        self.ctx.push(LocalEntry { ty, val: Some(val) });
    }

    fn pop(&mut self) {
        self.names.pop();
        self.ctx.pop();
    }

    fn lookup_var(&self, name: &str) -> Option<u32> {
        for (rev_idx, n) in self.names.iter().rev().enumerate() {
            if n == name {
                return Some(rev_idx as u32);
            }
        }
        None
    }
}

/// Elaborated bundle plus metadata needed for coalescence verification and goal generation.
#[derive(Clone, Debug)]
pub struct ElaboratedWorkspace {
    pub env: Env,
    pub decls: Vec<DeclInputV2>,
    pub coalesces: Vec<CoalesceDecl>,
    pub symbol_ids: BTreeMap<String, ConstId>,
    pub skin_registry: SkinRegistry,
}

impl ElaboratedWorkspace {
    pub fn resolve_id(&self, name: &str) -> Option<ConstId> {
        self.symbol_ids.get(name).copied()
    }

    /// Build a `(CertBundleV2, GoalFrameV2)` pair for a verified declaration `root_id`,
    /// ready to be encoded into `"DCERT\x02"` and verified via `verify_dcert_v2_against_goal`.
    pub fn bundle_and_goal_for(&self, root_id: ConstId) -> Result<(CertBundleV2, GoalFrameV2), WenCoreError> {
        let root_decl = self.env.get(root_id).ok_or_else(|| WenCoreError::Elab {
            decl: format!("const#{}", root_id),
            msg: String::from("root constant not found in elaborated environment"),
        })?;
        let bundle = CertBundleV2 {
            root_id,
            decls: self.decls.clone(),
        };
        let goal = GoalFrameV2 {
            root_id,
            expected_level_params: root_decl.level_params,
            expected_taint: root_decl.taint,
            expected_precond: root_decl.precond.clone(),
            expected_ty: root_decl.ty.clone(),
        };
        Ok((bundle, goal))
    }
}

pub struct Elaborator {
    env: Env,
    decls: Vec<DeclInputV2>,
    coalesces: Vec<CoalesceDecl>,
    next_id: ConstId,
    syms: BTreeMap<String, SymEntry>,
    symbol_ids: BTreeMap<String, ConstId>,
    skin_registry: SkinRegistry,
}

impl Default for Elaborator {
    fn default() -> Self {
        Self::new()
    }
}

impl Elaborator {
    pub fn new() -> Self {
        Self {
            env: Env::new(),
            decls: Vec::new(),
            coalesces: Vec::new(),
            next_id: 1,
            syms: BTreeMap::new(),
            symbol_ids: BTreeMap::new(),
            skin_registry: SkinRegistry::new(),
        }
    }

    fn alloc_id(&mut self) -> ConstId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn register_sym(&mut self, name: &DualName, id: ConstId, level_params: u32) -> Result<(), WenCoreError> {
        self.skin_registry.register_symbol(name)?;
        let entry = SymEntry { id, level_params };
        if self.syms.contains_key(&name.zh) || self.syms.contains_key(&name.en) {
            // Allow identical re-registration? No, declarations must be unique.
            return Err(WenCoreError::Elab {
                decl: name.en.clone(),
                msg: format!("duplicate symbol name `{}` / `{}`", name.zh, name.en),
            });
        }
        self.syms.insert(name.zh.clone(), entry.clone());
        self.syms.insert(name.en.clone(), entry);
        self.symbol_ids.insert(name.zh.clone(), id);
        self.symbol_ids.insert(name.en.clone(), id);
        Ok(())
    }

    /// Elaborate and kernel-verify a slice of `Wen-Core` modules in order from an empty `Env::new()`.
    pub fn elaborate_modules(
        modules: &[&Module],
        budget: &mut KernelBudget,
    ) -> Result<ElaboratedWorkspace, WenCoreError> {
        crate::skin::verify_keyword_bijection()?;
        let mut elab = Self::new();
        for m in modules {
            elab.add_module(m, budget)?;
        }
        Ok(elab.finish())
    }

    /// Elaborate pure-skin (or inline-dual) modules from an empty `Env::new()` and check that every
    /// registered symbol and coalescence handle agrees with the external bijective `SkinMap`.
    pub fn elaborate_modules_with_skin_map(
        modules: &[&Module],
        skin_map: &SkinMap,
        budget: &mut KernelBudget,
    ) -> Result<ElaboratedWorkspace, WenCoreError> {
        let ws = Self::elaborate_modules(modules, budget)?;
        skin_map.verify_registry(&ws.skin_registry)?;
        Ok(ws)
    }

    pub fn add_module(&mut self, module: &Module, budget: &mut KernelBudget) -> Result<(), WenCoreError> {
        for decl in &module.decls {
            self.add_decl(decl, budget)?;
        }
        Ok(())
    }

    pub fn finish(self) -> ElaboratedWorkspace {
        ElaboratedWorkspace {
            env: self.env,
            decls: self.decls,
            coalesces: self.coalesces,
            symbol_ids: self.symbol_ids,
            skin_registry: self.skin_registry,
        }
    }

    fn resolve_precond(&self, decl_name: &str, pre: &PrecondAst) -> Result<PrecondHeader, WenCoreError> {
        match &pre.refines {
            None => Ok(PrecondHeader::with_expr(pre.expr.clone())),
            Some(parent_name) => {
                let parent_id = self.symbol_ids.get(parent_name).copied().ok_or_else(|| {
                    WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: format!("unknown parent declaration `{}` in precondition refines", parent_name),
                    }
                })?;
                Ok(PrecondHeader::refining(parent_id, pre.expr.clone()))
            }
        }
    }

    fn elab_level(
        &self,
        decl_name: &str,
        lvl: &LevelExpr,
        level_map: &BTreeMap<String, u32>,
    ) -> Result<Level, WenCoreError> {
        match lvl {
            LevelExpr::Zero => Ok(Level::Zero),
            LevelExpr::Lit(n) => {
                let mut acc = Level::Zero;
                for _ in 0..*n {
                    acc = Level::succ(acc);
                }
                Ok(acc)
            }
            LevelExpr::Param(name) => level_map
                .get(name)
                .copied()
                .map(Level::Param)
                .ok_or_else(|| WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!("unknown universe parameter `{}`", name),
                }),
            LevelExpr::Succ(inner) => Ok(Level::succ(self.elab_level(decl_name, inner, level_map)?)),
            LevelExpr::Max(a, b) => Ok(Level::max(
                self.elab_level(decl_name, a, level_map)?,
                self.elab_level(decl_name, b, level_map)?,
            )),
            LevelExpr::IMax(a, b) => Ok(Level::imax(
                self.elab_level(decl_name, a, level_map)?,
                self.elab_level(decl_name, b, level_map)?,
            )),
        }
    }

    fn elab_term(
        &self,
        decl_name: &str,
        term: &TermExpr,
        scope: &mut LocalScope,
        level_map: &BTreeMap<String, u32>,
        self_ind: Option<(ConstId, u32)>,
        budget: &mut KernelBudget,
    ) -> Result<Term, WenCoreError> {
        match term {
            TermExpr::Prop => Ok(Term::prop()),
            TermExpr::Type(l) => Ok(Term::Sort(Level::succ(
                self.elab_level(decl_name, l, level_map)?,
            ))),
            TermExpr::Sort(l) => Ok(Term::Sort(self.elab_level(decl_name, l, level_map)?)),
            TermExpr::Ident(name) => {
                if let Some(db) = scope.lookup_var(name) {
                    return Ok(Term::Var(db));
                }
                let sym = self.syms.get(name).ok_or_else(|| WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!("unbound identifier `{}`", name),
                })?;
                if sym.level_params == 0 {
                    Ok(Term::const_simple(sym.id))
                } else if let Some((sid, slp)) = self_ind {
                    if sid == sym.id {
                        let lvls = (0..slp).map(Level::Param).collect();
                        return Ok(Term::const_with(sid, lvls));
                    }
                    Err(WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: format!(
                            "polymorphic constant `{}` expects {} universe level argument(s) via `(@ ...)`",
                            name, sym.level_params
                        ),
                    })
                } else {
                    Err(WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: format!(
                            "polymorphic constant `{}` expects {} universe level argument(s) via `(@ ...)`",
                            name, sym.level_params
                        ),
                    })
                }
            }
            TermExpr::ConstInst { name, levels } => {
                let sym = self.syms.get(name).ok_or_else(|| WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!("unknown constant `{}`", name),
                })?;
                if levels.len() != sym.level_params as usize {
                    return Err(WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: format!(
                            "universe arity mismatch for `{}`: expected {}, got {}",
                            name,
                            sym.level_params,
                            levels.len()
                        ),
                    });
                }
                let mut elab_lvls = Vec::with_capacity(levels.len());
                for l in levels {
                    elab_lvls.push(self.elab_level(decl_name, l, level_map)?);
                }
                Ok(Term::const_with(sym.id, elab_lvls))
            }
            TermExpr::Arrow { doms, cod } => {
                let mut dom_terms = Vec::with_capacity(doms.len());
                for (i, d) in doms.iter().enumerate() {
                    let dt = self.elab_term(decl_name, d, scope, level_map, self_ind, budget)?;
                    dom_terms.push(dt.clone());
                    scope.push(format!("_arrow_{}", i), dt);
                }
                let mut acc = self.elab_term(decl_name, cod, scope, level_map, self_ind, budget)?;
                for dt in dom_terms.into_iter().rev() {
                    scope.pop();
                    acc = Term::pi(RoleSlot::Any, dt, acc);
                }
                Ok(acc)
            }
            TermExpr::Forall { binders, body } => {
                let mut dom_terms = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = self.elab_term(decl_name, &b.ty, scope, level_map, self_ind, budget)?;
                    dom_terms.push(dt.clone());
                    scope.push(b.name.clone(), dt);
                }
                let mut acc = self.elab_term(decl_name, body, scope, level_map, self_ind, budget)?;
                for dt in dom_terms.into_iter().rev() {
                    scope.pop();
                    acc = Term::pi(RoleSlot::Any, dt, acc);
                }
                Ok(acc)
            }
            TermExpr::Fun { binders, body } => {
                let mut dom_terms = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = self.elab_term(decl_name, &b.ty, scope, level_map, self_ind, budget)?;
                    dom_terms.push(dt.clone());
                    scope.push(b.name.clone(), dt);
                }
                let mut acc = self.elab_term(decl_name, body, scope, level_map, self_ind, budget)?;
                for dt in dom_terms.into_iter().rev() {
                    scope.pop();
                    acc = Term::lam(RoleSlot::Any, dt, acc);
                }
                Ok(acc)
            }
            TermExpr::App { head, args } => {
                let mut acc = self.elab_term(decl_name, head, scope, level_map, self_ind, budget)?;
                for a in args {
                    let at = self.elab_term(decl_name, a, scope, level_map, self_ind, budget)?;
                    acc = Term::app(acc, at);
                }
                Ok(acc)
            }
            TermExpr::Let {
                name,
                ty,
                val,
                body,
            } => {
                let dt = self.elab_term(decl_name, ty, scope, level_map, self_ind, budget)?;
                let vt = self.elab_term(decl_name, val, scope, level_map, self_ind, budget)?;
                scope.push_let(name.clone(), dt.clone(), vt.clone());
                let bt = self.elab_term(decl_name, body, scope, level_map, self_ind, budget)?;
                scope.pop();
                Ok(Term::let_in(dt, vt, bt))
            }
            TermExpr::Match {
                scrutinee,
                motive,
                arms,
            } => self.elab_match(
                decl_name, scrutinee, motive, arms, scope, level_map, self_ind, budget,
            ),
            TermExpr::Quote {
                meta_stratum,
                target_stratum,
                inner,
            } => {
                let it = self.elab_term(decl_name, inner, scope, level_map, self_ind, budget)?;
                Ok(Term::quote(*meta_stratum, *target_stratum, it))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_match(
        &self,
        decl_name: &str,
        scrutinee: &TermExpr,
        motive: &TermExpr,
        arms: &[crate::ast::MatchArm],
        scope: &mut LocalScope,
        level_map: &BTreeMap<String, u32>,
        self_ind: Option<(ConstId, u32)>,
        budget: &mut KernelBudget,
    ) -> Result<Term, WenCoreError> {
        let scrut_term = self.elab_term(decl_name, scrutinee, scope, level_map, self_ind, budget)?;
        let scrut_ty = infer_type_with_ctx(&self.env, &scope.ctx, &scrut_term, budget)?;
        let scrut_whnf = whnf_with_ctx(&self.env, &scope.ctx, &scrut_ty, budget)?;
        let (ind_head, ind_args) = scrut_whnf.collect_app_spine();
        let (ind_id, ind_lvls) = match ind_head {
            Term::Const(cid, lvls) => (*cid, lvls.clone()),
            _ => {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: String::from("match scrutinee type is not an inductive application"),
                })
            }
        };
        let ind_decl = self.env.get(ind_id).ok_or_else(|| WenCoreError::Elab {
            decl: String::from(decl_name),
            msg: format!("unknown inductive id {}", ind_id),
        })?;
        let ind_info = match &ind_decl.kind {
            daoli_kernel_v2::DeclKindV2::Inductive(info) => info.clone(),
            _ => {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: String::from("match scrutinee head is not an inductive"),
                })
            }
        };
        let num_params = ind_info.num_params as usize;
        let num_indices = ind_info.num_indices as usize;
        if ind_args.len() != num_params + num_indices {
            return Err(WenCoreError::Elab {
                decl: String::from(decl_name),
                msg: String::from("match scrutinee type has unexpected inductive argument count"),
            });
        }
        let param_args: Vec<Term> = ind_args[..num_params].iter().map(|&t| t.clone()).collect();
        let index_args: Vec<Term> = ind_args[num_params..].iter().map(|&t| t.clone()).collect();

        let motive_term = self.elab_term(decl_name, motive, scope, level_map, self_ind, budget)?;
        let motive_ty = infer_type_with_ctx(&self.env, &scope.ctx, &motive_term, budget)?;

        // Peel `num_indices + 1` Pis from `motive_ty` to obtain `Sort motive_lvl`.
        let mut cur_m_ty = motive_ty;
        let mut m_ctx = scope.ctx.clone();
        for _ in 0..(num_indices + 1) {
            match whnf_with_ctx(&self.env, &m_ctx, &cur_m_ty, budget)? {
                Term::Pi { dom, cod, .. } => {
                    m_ctx.push(LocalEntry {
                        ty: (*dom).clone(),
                        val: None,
                    });
                    cur_m_ty = *cod;
                }
                _ => {
                    return Err(WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: String::from("match motive does not accept index + major arguments"),
                    })
                }
            }
        }
        let motive_lvl = match whnf_with_ctx(&self.env, &m_ctx, &cur_m_ty, budget)? {
            Term::Sort(l) => l,
            _ => {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: String::from("match motive codomain is not a Sort"),
                })
            }
        };

        let rec_lvls = if ind_info.allows_large_elim {
            let mut v = vec![motive_lvl];
            v.extend(ind_lvls);
            v
        } else {
            if !level_is_always_zero(&motive_lvl, budget)? {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!("large elimination forbidden for inductive `{}`", ind_decl.name),
                });
            }
            ind_lvls
        };

        let rec_decl = self.env.get(ind_info.rec_id).ok_or_else(|| WenCoreError::Elab {
            decl: String::from(decl_name),
            msg: String::from("missing recursor for inductive"),
        })?;
        let mut cur_rec_ty = rec_decl.ty.subst_levels(&rec_lvls, budget)?;
        for p in &param_args {
            match whnf_with_ctx(&self.env, &scope.ctx, &cur_rec_ty, budget)? {
                Term::Pi { cod, .. } => {
                    cur_rec_ty = cod.subst_var(0, p, budget)?;
                }
                _ => {
                    return Err(WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: String::from("recursor type arity mismatch on params"),
                    })
                }
            }
        }
        match whnf_with_ctx(&self.env, &scope.ctx, &cur_rec_ty, budget)? {
            Term::Pi { cod, .. } => {
                cur_rec_ty = cod.subst_var(0, &motive_term, budget)?;
            }
            _ => {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: String::from("recursor type arity mismatch on motive"),
                })
            }
        }

        // Index user arms by resolved constructor ConstId.
        let mut arm_map: BTreeMap<ConstId, &crate::ast::MatchArm> = BTreeMap::new();
        for arm in arms {
            let sym = self.syms.get(&arm.ctor).ok_or_else(|| WenCoreError::Elab {
                decl: String::from(decl_name),
                msg: format!("unknown constructor `{}` in match arm", arm.ctor),
            })?;
            if !ind_info.ctor_ids.contains(&sym.id) {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!("`{}` is not a constructor of `{}`", arm.ctor, ind_decl.name),
                });
            }
            if arm_map.insert(sym.id, arm).is_some() {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!("duplicate match arm for constructor `{}`", arm.ctor),
                });
            }
        }

        let mut minors = Vec::with_capacity(ind_info.ctor_ids.len());
        for &cid in &ind_info.ctor_ids {
            let arm = arm_map.get(&cid).ok_or_else(|| WenCoreError::Elab {
                decl: String::from(decl_name),
                msg: format!("missing match arm for constructor id {}", cid),
            })?;
            let ctor_decl = self.env.get(cid).ok_or_else(|| WenCoreError::Elab {
                decl: String::from(decl_name),
                msg: format!("unknown ctor id {}", cid),
            })?;
            let ctor_info = match &ctor_decl.kind {
                daoli_kernel_v2::DeclKindV2::Ctor(ci) => ci,
                _ => unreachable!(),
            };
            let expected_binders = ctor_info.num_fields as usize + ctor_info.rec_fields.len();
            if arm.binders.len() != expected_binders {
                return Err(WenCoreError::Elab {
                    decl: String::from(decl_name),
                    msg: format!(
                        "match arm `{}` expected {} binder(s), got {}",
                        arm.ctor,
                        expected_binders,
                        arm.binders.len()
                    ),
                });
            }

            let (minor_ty, rest_rec_ty) = match whnf_with_ctx(&self.env, &scope.ctx, &cur_rec_ty, budget)? {
                Term::Pi { dom, cod, .. } => (*dom, *cod),
                _ => {
                    return Err(WenCoreError::Elab {
                        decl: String::from(decl_name),
                        msg: String::from("recursor type arity mismatch on minor premise"),
                    })
                }
            };

            let mut cur_minor = minor_ty;
            let mut doms = Vec::with_capacity(expected_binders);
            for b_name in &arm.binders {
                let (dom, cod) = match whnf_with_ctx(&self.env, &scope.ctx, &cur_minor, budget)? {
                    Term::Pi { dom, cod, .. } => (*dom, *cod),
                    _ => {
                        return Err(WenCoreError::Elab {
                            decl: String::from(decl_name),
                            msg: format!("minor premise `{}` has fewer binders than expected", arm.ctor),
                        })
                    }
                };
                doms.push(dom.clone());
                scope.push(b_name.clone(), dom);
                cur_minor = cod;
            }
            let body_term =
                self.elab_term(decl_name, &arm.body, scope, level_map, self_ind, budget)?;
            let mut minor_lam = body_term;
            for dom in doms.into_iter().rev() {
                scope.pop();
                minor_lam = Term::lam(RoleSlot::Any, dom, minor_lam);
            }
            cur_rec_ty = rest_rec_ty.subst_var(0, &minor_lam, budget)?;
            minors.push(minor_lam);
        }

        let mut call = Term::const_with(ind_info.rec_id, rec_lvls);
        for p in param_args {
            call = Term::app(call, p);
        }
        call = Term::app(call, motive_term);
        for m in minors {
            call = Term::app(call, m);
        }
        for idx in index_args {
            call = Term::app(call, idx);
        }
        call = Term::app(call, scrut_term);
        Ok(call)
    }

    fn build_level_map(level_params: &[String]) -> BTreeMap<String, u32> {
        let mut map = BTreeMap::new();
        for (i, p) in level_params.iter().enumerate() {
            map.insert(p.clone(), i as u32);
        }
        map
    }

    fn elab_binders_and_body(
        &self,
        decl_name: &str,
        binders: &[Binder],
        ty: &TermExpr,
        val: &TermExpr,
        level_map: &BTreeMap<String, u32>,
        budget: &mut KernelBudget,
    ) -> Result<(Term, Term), WenCoreError> {
        let mut scope = LocalScope::new();
        let mut doms = Vec::with_capacity(binders.len());
        for b in binders {
            let dt = self.elab_term(decl_name, &b.ty, &mut scope, level_map, None, budget)?;
            doms.push(dt.clone());
            scope.push(b.name.clone(), dt);
        }
        let mut full_ty = self.elab_term(decl_name, ty, &mut scope, level_map, None, budget)?;
        let mut full_val = self.elab_term(decl_name, val, &mut scope, level_map, None, budget)?;
        for dt in doms.into_iter().rev() {
            scope.pop();
            full_ty = Term::pi(RoleSlot::Any, dt.clone(), full_ty);
            full_val = Term::lam(RoleSlot::Any, dt, full_val);
        }
        Ok((full_ty, full_val))
    }

    pub fn add_decl(&mut self, decl: &Decl, budget: &mut KernelBudget) -> Result<(), WenCoreError> {
        match decl {
            Decl::Inductive {
                name,
                rec_name,
                level_params,
                walls,
                stratum,
                precond,
                params,
                ty,
                ctors,
            } => {
                let ind_id = self.alloc_id();
                let lp_count = level_params.len() as u32;
                let level_map = Self::build_level_map(level_params);
                let taint = wall_tags_to_taint(walls);
                let pre_hdr = self.resolve_precond(&name.en, precond)?;

                let mut scope = LocalScope::new();
                let mut param_doms = Vec::with_capacity(params.len());
                for p in params {
                    let pt = self.elab_term(&name.en, &p.ty, &mut scope, &level_map, None, budget)?;
                    param_doms.push(pt.clone());
                    scope.push(p.name.clone(), pt);
                }
                let mut ind_ty =
                    self.elab_term(&name.en, ty, &mut scope, &level_map, None, budget)?;
                for pt in param_doms.iter().rev() {
                    ind_ty = Term::pi(RoleSlot::Any, pt.clone(), ind_ty);
                }

                // Register `ind` in symbol map temporarily so constructor fields/returns can refer to it.
                self.register_sym(name, ind_id, lp_count)?;

                let mut ctor_inputs = Vec::with_capacity(ctors.len());
                let mut ctor_reg = Vec::with_capacity(ctors.len());
                for c in ctors {
                    let cid = self.alloc_id();
                    // Constructor scope already has `params` bound!
                    let mut c_scope = scope.clone();
                    let mut field_doms = Vec::with_capacity(c.fields.len());
                    for f in &c.fields {
                        let ft = self.elab_term(
                            &c.name.en,
                            &f.ty,
                            &mut c_scope,
                            &level_map,
                            Some((ind_id, lp_count)),
                            budget,
                        )?;
                        field_doms.push(ft.clone());
                        c_scope.push(f.name.clone(), ft);
                    }
                    let mut ctor_ty = self.elab_term(
                        &c.name.en,
                        &c.ret_ty,
                        &mut c_scope,
                        &level_map,
                        Some((ind_id, lp_count)),
                        budget,
                    )?;
                    for ft in field_doms.into_iter().rev() {
                        ctor_ty = Term::pi(RoleSlot::Any, ft, ctor_ty);
                    }
                    for pt in param_doms.iter().rev() {
                        ctor_ty = Term::pi(RoleSlot::Any, pt.clone(), ctor_ty);
                    }
                    ctor_inputs.push(CtorInputV2 {
                        id: cid,
                        name: c.name.en.clone(),
                        ty: ctor_ty,
                    });
                    ctor_reg.push((c.name.clone(), cid));
                }

                let rec_id = self.alloc_id();
                let input = DeclInputV2::Inductive(InductiveInputV2 {
                    id: ind_id,
                    name: name.en.clone(),
                    level_params: lp_count,
                    level_constraints: Vec::new(),
                    taint,
                    precond: pre_hdr,
                    stratum: *stratum,
                    num_params: params.len() as u32,
                    ty: ind_ty,
                    ctors: ctor_inputs,
                    rec_id,
                    rec_name: rec_name.en.clone(),
                });

                self.env.add_decl(input.clone(), budget).map_err(|err| {
                    WenCoreError::KernelInDecl {
                        decl: name.en.clone(),
                        err,
                    }
                })?;
                let rec_lp = self
                    .env
                    .get(rec_id)
                    .map(|d| d.level_params)
                    .unwrap_or(lp_count);

                for (cname, cid) in ctor_reg {
                    self.register_sym(&cname, cid, lp_count)?;
                }
                self.register_sym(rec_name, rec_id, rec_lp)?;
                self.decls.push(input);
                Ok(())
            }
            Decl::Def {
                name,
                level_params,
                walls,
                stratum,
                precond,
                transparent,
                binders,
                ty,
                val,
            } => {
                let id = self.alloc_id();
                let lp_count = level_params.len() as u32;
                let level_map = Self::build_level_map(level_params);
                let taint = wall_tags_to_taint(walls);
                let pre_hdr = self.resolve_precond(&name.en, precond)?;
                let (full_ty, full_val) =
                    self.elab_binders_and_body(&name.en, binders, ty, val, &level_map, budget)?;
                let input = DeclInputV2::Def {
                    id,
                    name: name.en.clone(),
                    level_params: lp_count,
                    level_constraints: Vec::new(),
                    taint,
                    precond: pre_hdr,
                    stratum: *stratum,
                    ty: full_ty,
                    val: full_val,
                    transparent: *transparent,
                };
                self.env.add_decl(input.clone(), budget).map_err(|err| {
                    WenCoreError::KernelInDecl {
                        decl: name.en.clone(),
                        err,
                    }
                })?;
                self.register_sym(name, id, lp_count)?;
                self.decls.push(input);
                Ok(())
            }
            Decl::Thm {
                name,
                level_params,
                walls,
                stratum,
                precond,
                binders,
                ty,
                proof,
            } => {
                let id = self.alloc_id();
                let lp_count = level_params.len() as u32;
                let level_map = Self::build_level_map(level_params);
                let taint = wall_tags_to_taint(walls);
                let pre_hdr = self.resolve_precond(&name.en, precond)?;
                let (full_ty, full_proof) =
                    self.elab_binders_and_body(&name.en, binders, ty, proof, &level_map, budget)?;
                let input = DeclInputV2::Theorem {
                    id,
                    name: name.en.clone(),
                    level_params: lp_count,
                    level_constraints: Vec::new(),
                    taint,
                    precond: pre_hdr,
                    stratum: *stratum,
                    ty: full_ty,
                    proof: full_proof,
                };
                self.env.add_decl(input.clone(), budget).map_err(|err| {
                    WenCoreError::KernelInDecl {
                        decl: name.en.clone(),
                        err,
                    }
                })?;
                self.register_sym(name, id, lp_count)?;
                self.decls.push(input);
                Ok(())
            }
            Decl::Coalesce(c) => {
                self.skin_registry.register_coalesce(c)?;
                self.coalesces.push(c.clone());
                Ok(())
            }
        }
    }
}

/// Helper to check definitional equality of two `Term`s in an elaborated workspace.
pub fn check_terms_def_eq(
    ws: &ElaboratedWorkspace,
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, WenCoreError> {
    Ok(is_def_eq_with_ctx(&ws.env, &[], lhs, rhs, budget)?)
}
