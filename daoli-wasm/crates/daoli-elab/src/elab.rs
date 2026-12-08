//! Bidirectional type inference, implicit insertion, Firewall-2 taint tracking,
//! and lowering from surface AST into `daoli_kernel`'s 7-constructor `Term`.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    ConstId, CtorInput, DeclInput, DeclKind, Env, InductiveInput, KernelBudget, Level,
    RoleSlot, Stratum, TaintEffect, Term, Totality,
};

use daoli_spec::{compression_macro_of, CompressionMacroKind};

use crate::ast::{
    BinderKind, DeclElabMeta, ETerm, SBinder, SCtor, SDecl, SEff, SExpr, SLevel, SModule, STactic,
};
use crate::error::ElabError;
use crate::tactic;
use crate::unify::{
    eterm_shift, eterm_subst_top, eterm_to_term, eterm_whnf, eterm_zonk, has_unsolved_meta,
    mk_eterm_apps, term_to_eterm, unfold_eterm_apps, ElabState, LocalBinder, MAX_UNIFY_DEPTH,
};

/// Bounded `类`/`例` instance-search depth (`WALL_INSTANCE_DEPTH` beyond it).
pub const MAX_INSTANCE_DEPTH: u32 = 16;

/// `构` / `类` metadata: single constructor + projection constants (elaborator-side only).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructInfo {
    pub name: String,
    pub ind_id: ConstId,
    pub ctor_id: ConstId,
    pub num_params: u32,
    pub fields: Vec<(String, ConstId)>,
    pub is_class: bool,
}

/// A registered `例` instance: `premises[i]` marks parameter `i` as an instance premise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceInfo {
    pub id: ConstId,
    pub name: String,
    pub class_id: ConstId,
    pub premises: Vec<bool>,
}

/// Structures, classes, methods, and instances visible to elaboration (outside the TCB:
/// every resolved instance is an ordinary term re-checked by `daoli-kernel`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TcRegistry {
    pub structs: BTreeMap<ConstId, StructInfo>,
    /// Class method projection id -> class inductive id.
    pub methods: BTreeMap<ConstId, ConstId>,
    pub instances: Vec<InstanceInfo>,
}

impl TcRegistry {
    pub fn merge(&mut self, other: &TcRegistry) {
        for (k, v) in &other.structs {
            self.structs.entry(*k).or_insert_with(|| v.clone());
        }
        for (k, v) in &other.methods {
            self.methods.entry(*k).or_insert(*v);
        }
        for inst in &other.instances {
            if !self.instances.iter().any(|i| i.id == inst.id) {
                self.instances.push(inst.clone());
            }
        }
    }
}

/// A deferred instance-argument metavariable created at a `类` method occurrence.
#[derive(Clone, Debug)]
pub struct PendingInst {
    pub meta_id: u32,
    pub ctx: Vec<LocalBinder>,
}

/// Exports of already-elaborated `引` imports, seeded into an importer's elaboration.
#[derive(Clone, Debug, Default)]
pub struct ImportSeed {
    pub decls: Vec<DeclInput>,
    pub name_to_id: BTreeMap<String, ConstId>,
    pub decl_metas: BTreeMap<ConstId, DeclElabMeta>,
    pub offers: BTreeMap<String, (u32, String)>,
    pub readings: BTreeMap<String, (u32, String)>,
    pub tc: TcRegistry,
    /// Global `ConstId` high-water mark so sibling modules never collide.
    pub next_id_floor: ConstId,
}

/// Structured guidance slot emitted for unresolved `_` / `缺` / `如` holes (`E-OPEN-LOCUS`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct GuidanceLocus {
    pub tag: &'static str,
    pub code: &'static str,
    pub locus: String,
    pub expected_type: String,
    pub probe_hint: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GuituStubReport {
    pub symbol: String,
    pub summary: String,
    pub stratum: &'static str,
}

/// Structured `(定 | 略 | 缺)` omission & guidance summary (outside `.dcert` TCB).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct OmissionReport {
    pub preserved_count: usize,
    pub safely_omitted_count: usize,
    pub omitted_universe_params: usize,
    pub omitted_implicit_binders: usize,
    pub scope_binders: usize,
    pub needs_guidance: Vec<GuidanceLocus>,
    pub guitu_stubs: Vec<GuituStubReport>,
}

impl OmissionReport {
    pub fn recompute_total(&mut self) {
        self.safely_omitted_count =
            self.omitted_universe_params + self.omitted_implicit_binders + self.scope_binders;
    }

    pub fn merge(&mut self, other: &OmissionReport) {
        self.preserved_count += other.preserved_count;
        self.omitted_universe_params += other.omitted_universe_params;
        self.omitted_implicit_binders += other.omitted_implicit_binders;
        self.scope_binders += other.scope_binders;
        self.needs_guidance.extend(other.needs_guidance.iter().cloned());
        self.guitu_stubs.extend(other.guitu_stubs.iter().cloned());
        self.recompute_total();
    }
}

/// Result of elaborating one module (root optional for library modules).
pub struct ModuleElab {
    pub state: ElabState,
    pub root_id: Option<ConstId>,
    pub decls: Vec<DeclInput>,
    pub tc: TcRegistry,
    pub omission_report: OmissionReport,
}

pub struct ElabContext<'a> {
    pub state: &'a mut ElabState,
    pub level_param_names: Vec<String>,
    pub eff_param_names: Vec<String>,
    pub tc: TcRegistry,
    pub tc_pending: Vec<PendingInst>,
    pub hole_metas: Vec<(u32, Option<String>)>,
    pub open_loci: Vec<GuidanceLocus>,
    pub omitted_universe_uses: usize,
    pub omitted_implicit_uses: usize,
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
            tc: TcRegistry::default(),
            tc_pending: Vec::new(),
            hole_metas: Vec::new(),
            open_loci: Vec::new(),
            omitted_universe_uses: 0,
            omitted_implicit_uses: 0,
        }
    }

    pub fn collect_open_loci(&self, root: &ETerm) -> Vec<GuidanceLocus> {
        let z = eterm_zonk(&self.state.metas, root);
        let mut live_metas = BTreeSet::new();
        fn collect_metas(t: &ETerm, out: &mut BTreeSet<u32>) {
            match t {
                ETerm::Meta(id, _) => {
                    out.insert(*id);
                }
                ETerm::Pi { dom, cod, .. } | ETerm::Lam { dom, body: cod, .. } => {
                    collect_metas(dom, out);
                    collect_metas(cod, out);
                }
                ETerm::App(f, a) => {
                    collect_metas(f, out);
                    collect_metas(a, out);
                }
                ETerm::Let { dom, val, body } => {
                    collect_metas(dom, out);
                    collect_metas(val, out);
                    collect_metas(body, out);
                }
                ETerm::Sort(_) | ETerm::Var(_) | ETerm::Const(..) => {}
            }
        }
        collect_metas(&z, &mut live_metas);

        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for (mid, label) in &self.hole_metas {
            if !seen.insert(*mid) {
                continue;
            }
            let Some(entry) = self.state.metas.get(*mid as usize) else {
                continue;
            };
            if entry.solution.is_some() {
                continue;
            }
            if !live_metas.contains(mid) && !live_metas.is_empty() {
                continue;
            }
            let ty_z = eterm_zonk(&self.state.metas, &entry.ty);
            let expected_type = format_eterm_brief(&self.state.env, &entry.ctx, &ty_z, 0);
            let locus = label.clone().unwrap_or_else(|| String::from("_"));
            out.push(GuidanceLocus {
                tag: "缺",
                code: "E-OPEN-LOCUS",
                locus,
                expected_type,
                probe_hint: String::from("探: 补充定态假设或提供显式证项"),
            });
        }
        out
    }

    pub fn collect_all_unsolved_holes(&self) -> Vec<GuidanceLocus> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for (mid, label) in &self.hole_metas {
            if !seen.insert(*mid) {
                continue;
            }
            let Some(entry) = self.state.metas.get(*mid as usize) else {
                continue;
            };
            if entry.solution.is_some() {
                continue;
            }
            let ty_z = eterm_zonk(&self.state.metas, &entry.ty);
            let expected_type = format_eterm_brief(&self.state.env, &entry.ctx, &ty_z, 0);
            out.push(GuidanceLocus {
                tag: "缺",
                code: "E-OPEN-LOCUS",
                locus: label.clone().unwrap_or_else(|| String::from("_")),
                expected_type,
                probe_hint: String::from("探: 补充定态假设或提供显式证项"),
            });
        }
        out
    }

    /// Resolve every deferred `类` instance argument whose goal type is fully known.
    pub fn resolve_pending_instances(&mut self) -> Result<(), ElabError> {
        if self.tc_pending.is_empty() {
            return Ok(());
        }
        let pending = core::mem::take(&mut self.tc_pending);
        let mut remaining = Vec::new();
        for p in pending {
            let entry = self
                .state
                .metas
                .get(p.meta_id as usize)
                .ok_or(ElabError::UnsolvedMeta(p.meta_id))?
                .clone();
            if entry.solution.is_some() {
                continue;
            }
            let goal = self.zonk_levels_in_eterm(&eterm_zonk(&self.state.metas, &entry.ty), false);
            if has_unsolved_meta(&self.state.metas, &goal) {
                remaining.push(p);
                continue;
            }
            let sol = self.resolve_instance(&p.ctx, &goal, 0)?;
            self.state.metas[p.meta_id as usize].solution = Some(sol);
        }
        self.tc_pending = remaining;
        Ok(())
    }

    /// Bounded, ambiguity-checked instance search for `goal` (a saturated class type).
    pub fn resolve_instance(
        &mut self,
        ctx: &[LocalBinder],
        goal: &ETerm,
        depth: u32,
    ) -> Result<ETerm, ElabError> {
        if depth >= MAX_INSTANCE_DEPTH {
            return Err(ElabError::InstanceDepth(format!(
                "instance search exceeded MAX_INSTANCE_DEPTH = {} for {:?}",
                MAX_INSTANCE_DEPTH, goal
            )));
        }
        self.state.budget.charge_step()?;
        let goal_n = eterm_whnf(self.state, ctx, goal, 0)?;
        let class_id = match unfold_eterm_apps(&goal_n).0 {
            ETerm::Const(cid, _, _) => *cid,
            _ => {
                return Err(ElabError::InstanceNotFound(format!(
                    "instance goal {:?} is not a class application",
                    goal_n
                )))
            }
        };
        let class_name = match self.tc.structs.get(&class_id) {
            Some(s) if s.is_class => s.name.clone(),
            _ => {
                return Err(ElabError::InstanceNotFound(format!(
                    "constant #{} is not a registered 类 class",
                    class_id
                )))
            }
        };
        // Local instance premises (`[C A]` binders) take precedence, innermost first.
        for (pos, b) in ctx.iter().enumerate().rev() {
            let idx = (ctx.len() - 1 - pos) as u32;
            let bty = eterm_shift(&b.ty, idx + 1, 0);
            let bty_n = eterm_whnf(self.state, ctx, &bty, 0)?;
            if !matches!(unfold_eterm_apps(&bty_n).0, ETerm::Const(c, _, _) if *c == class_id) {
                continue;
            }
            let snap = self.state.snapshot();
            let mut c2 = ctx.to_vec();
            if self.unify_with_levels(&mut c2, &bty_n, &goal_n, 0).is_ok() {
                return Ok(ETerm::Var(idx));
            }
            self.state.restore(snap);
        }
        let candidates: Vec<InstanceInfo> = self
            .tc
            .instances
            .iter()
            .filter(|i| i.class_id == class_id)
            .cloned()
            .collect();
        let mut ok: Vec<InstanceInfo> = Vec::new();
        for inst in &candidates {
            let snap = self.state.snapshot();
            let res = self.try_instance(ctx, inst, &goal_n, depth);
            self.state.restore(snap);
            match res {
                Ok(_) => ok.push(inst.clone()),
                Err(e @ ElabError::InstanceDepth(_)) => return Err(e),
                Err(e @ ElabError::InstanceAmbiguous(_)) => return Err(e),
                Err(_) => {}
            }
        }
        match ok.len() {
            0 => Err(ElabError::InstanceNotFound(format!(
                "no 例 instance of class '{}' matches {:?}",
                class_name, goal_n
            ))),
            1 => self.try_instance(ctx, &ok[0], &goal_n, depth),
            _ => {
                let names: Vec<String> = ok.iter().map(|i| i.name.clone()).collect();
                Err(ElabError::InstanceAmbiguous(format!(
                    "overlapping 例 instances of class '{}' for {:?}: {}",
                    class_name,
                    goal_n,
                    names.join(", ")
                )))
            }
        }
    }

    fn try_instance(
        &mut self,
        ctx: &[LocalBinder],
        inst: &InstanceInfo,
        goal: &ETerm,
        depth: u32,
    ) -> Result<ETerm, ElabError> {
        let decl = self
            .state
            .env
            .get(inst.id)
            .ok_or_else(|| ElabError::UnknownIdent(inst.name.clone()))?
            .clone();
        let lvls: Vec<Level> = (0..decl.level_params)
            .map(|_| self.fresh_level_meta())
            .collect();
        let effs: Vec<TaintEffect> = (0..decl.eff_params)
            .map(|_| TaintEffect::clean_s1())
            .collect();
        let inst_ty = decl
            .ty
            .inst_levels_and_effs(&lvls, &effs, &mut self.state.budget)?;
        let mut ty = term_to_eterm(&inst_ty);
        let mut term = ETerm::Const(inst.id, lvls.into_boxed_slice(), effs.into_boxed_slice());
        let mut premise_metas = Vec::new();
        for is_prem in &inst.premises {
            let ETerm::Pi {
                dom_eff, dom, cod, ..
            } = eterm_whnf(self.state, ctx, &ty, 0)?
            else {
                return Err(ElabError::TypeMismatch(String::from(
                    "instance parameter telescope mismatch",
                )));
            };
            let m = self.state.fresh_meta(ctx, *dom, dom_eff);
            if *is_prem {
                if let ETerm::Meta(mid, _) = &m {
                    premise_metas.push(*mid);
                }
            }
            term = ETerm::app(term, m.clone());
            ty = eterm_subst_top(&cod, &m);
        }
        let mut c2 = ctx.to_vec();
        self.unify_with_levels(&mut c2, &ty, goal, 0)?;
        for mid in premise_metas {
            let pty = eterm_zonk(&self.state.metas, &self.state.metas[mid as usize].ty.clone());
            let sub = self.resolve_instance(ctx, &pty, depth + 1)?;
            self.state.metas[mid as usize].solution = Some(sub);
        }
        Ok(term)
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
        let was_solved: Vec<bool> = self
            .state
            .metas
            .iter()
            .map(|m| m.solution.is_some())
            .collect();
        crate::unify::unify(self.state, ctx, &nl, &nr, depth)?;
        let newly_solved: Vec<usize> = self
            .state
            .metas
            .iter()
            .enumerate()
            .filter_map(|(i, m)| {
                if m.solution.is_some() && !was_solved.get(i).copied().unwrap_or(false) {
                    Some(i)
                } else {
                    None
                }
            })
            .collect();
        for mid in newly_solved {
            let (mut mctx, mty, sol) = {
                let e = &self.state.metas[mid];
                (e.ctx.clone(), e.ty.clone(), e.solution.clone().unwrap())
            };
            let sol_z = self.zonk_levels_in_eterm(&eterm_zonk(&self.state.metas, &sol), false);
            let mty_z = self.zonk_levels_in_eterm(&eterm_zonk(&self.state.metas, &mty), false);
            match self.infer_eterm_type(&mut mctx, &sol_z, depth + 1) {
                Ok((sol_ty, _)) => {
                    if !has_unsolved_meta(&self.state.metas, &sol_z) {
                        self.unify_with_levels(&mut mctx, &sol_ty, &mty_z, depth + 1)?;
                    } else {
                        let _ = self.unify_with_levels(&mut mctx, &sol_ty, &mty_z, depth + 1);
                    }
                }
                Err(_) if has_unsolved_meta(&self.state.metas, &sol_z) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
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

    fn resolve_nat_lit(&self, n: u32) -> Result<(ETerm, ETerm), ElabError> {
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
                                let zero = ETerm::Const(
                                    info.ctor_ids[0],
                                    Box::new([]),
                                    Box::new([]),
                                );
                                let succ = || {
                                    ETerm::Const(
                                        info.ctor_ids[1],
                                        Box::new([]),
                                        Box::new([]),
                                    )
                                };
                                let mut t = zero.clone();
                                for _ in 0..n {
                                    t = ETerm::app(succ(), t);
                                }
                                let probe = if n == 0 {
                                    zero
                                } else {
                                    ETerm::app(succ(), zero)
                                };
                                return Ok((t, probe));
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

    pub(crate) fn find_binary_prop_ind(&self, ctors_expected: usize, field_counts: &[u32]) -> Option<ConstId> {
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

    pub(crate) fn find_false_ind(&self) -> Option<ConstId> {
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

    pub(crate) fn find_prod_ctor(&self) -> Option<(ConstId, ConstId)> {
        for cand_name in ["Prod", "积"] {
            if let Some(id) = self.resolve_global_id(cand_name) {
                if let Some(d) = self.state.env.get(id) {
                    if let DeclKind::Inductive(info) = &d.kind {
                        if info.num_params == 2
                            && info.num_indices == 0
                            && info.ctor_ids.len() == 1
                        {
                            let ctor_id = info.ctor_ids[0];
                            if let Some(cd) = self.state.env.get(ctor_id) {
                                if let DeclKind::Ctor(ci) = &cd.kind {
                                    if ci.num_fields == 2 {
                                        return Some((id, ctor_id));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn elaborate_field_proj(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        base_t: ETerm,
        base_ty: ETerm,
        base_eff: TaintEffect,
        field: &str,
        depth: u32,
    ) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
        let wn_ty = eterm_whnf(self.state, ctx, &base_ty, depth + 1)?;
        let (head, ty_args) = unfold_eterm_apps(&wn_ty);
        let ETerm::Const(struct_id, lvls, effs) = head else {
            return Err(ElabError::TypeMismatch(format!(
                "cannot project field '.{}' from non-structure type {:?}",
                field, wn_ty
            )));
        };
        let sinfo = self.tc.structs.get(struct_id).cloned().ok_or_else(|| {
            ElabError::TypeMismatch(format!(
                "cannot project field '.{}': type is not a registered structure",
                field
            ))
        })?;
        let (_, proj_id) = sinfo
            .fields
            .iter()
            .find(|(fname, _)| fname == field)
            .ok_or_else(|| {
                ElabError::UnknownIdent(format!("{}.{}", sinfo.name, field))
            })?;
        if ty_args.len() != sinfo.num_params as usize {
            return Err(ElabError::TypeMismatch(format!(
                "structure '{}' expected {} parameters for projection '.{}', got {}",
                sinfo.name,
                sinfo.num_params,
                field,
                ty_args.len()
            )));
        }
        self.omitted_implicit_uses += ty_args.len();
        let mut app_args: Vec<ETerm> = ty_args.iter().map(|a| (*a).clone()).collect();
        app_args.push(base_t);
        let term = mk_eterm_apps(
            ETerm::Const(*proj_id, lvls.clone(), effs.clone()),
            app_args,
        );
        let (proj_ty, proj_eff) = self.infer_eterm_type(ctx, &term, depth + 1)?;
        let total_eff = base_eff.join(&proj_eff)?;
        Ok((term, proj_ty, total_eff))
    }

    fn resolve_global_id(&self, name: &str) -> Option<ConstId> {
        if let Some(&cid) = self.state.name_to_id.get(name) {
            return Some(cid);
        }
        if let Some((lhs, rhs)) = name.split_once('之') {
            if !lhs.is_empty() && !rhs.is_empty() {
                let dotted = format!("{}.{}", lhs, rhs);
                if let Some(&cid) = self.state.name_to_id.get(&dotted) {
                    return Some(cid);
                }
            }
        }
        None
    }

    fn unfold_sexpr_apps<'s>(mut expr: &'s SExpr) -> (&'s SExpr, Vec<&'s SExpr>) {
        let mut rev_args = Vec::new();
        while let SExpr::App(f, a) = expr {
            rev_args.push(a.as_ref());
            expr = f.as_ref();
        }
        rev_args.reverse();
        (expr, rev_args)
    }

    fn is_macro_shadowed(&self, ctx: &[LocalBinder], name: &str) -> bool {
        self.state.readings.contains_key(name)
            || self.state.offers.contains_key(name)
            || ctx.iter().any(|b| b.name == name)
            || self.resolve_global_id(name).is_some()
    }

    fn macro_arrow(dom: ETerm, cod: ETerm) -> ETerm {
        ETerm::pi_clean(RoleSlot::Value, dom, eterm_shift(&cod, 1, 0))
    }

    fn macro_not(false_id: ConstId, pred: ETerm) -> ETerm {
        ETerm::pi_clean(
            RoleSlot::Premise,
            pred,
            ETerm::Const(false_id, Box::new([]), Box::new([])),
        )
    }

    fn macro_and(and_id: ConstId, lhs: ETerm, rhs: ETerm) -> ETerm {
        mk_eterm_apps(
            ETerm::Const(and_id, Box::new([]), Box::new([])),
            vec![lhs, rhs],
        )
    }

    fn classify_rel_or_proj(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        rq_ty: &ETerm,
        depth: u32,
    ) -> Result<(ETerm, bool, Option<ETerm>), ElabError> {
        let norm = eterm_whnf(self.state, ctx, rq_ty, depth + 1)?;
        let ETerm::Pi { dom, cod, .. } = norm else {
            return Err(ElabError::TypeMismatch(String::from(
                "macro expects relation or projection `α → ...` as first argument",
            )));
        };
        let alpha = *dom;
        ctx.push(LocalBinder {
            name: String::from("_m_x"),
            role: RoleSlot::Value,
            ty: alpha.clone(),
            eff: TaintEffect::clean_s1(),
            val: None,
        });
        let cod1_whnf = eterm_whnf(self.state, ctx, &cod, depth + 1);
        let is_rel = match cod1_whnf {
            Ok(ETerm::Pi {
                dom: dom2,
                cod: cod2,
                ..
            }) => {
                ctx.push(LocalBinder {
                    name: String::from("_m_y"),
                    role: RoleSlot::Value,
                    ty: *dom2,
                    eff: TaintEffect::clean_s1(),
                    val: None,
                });
                let cod2_whnf = eterm_whnf(self.state, ctx, &cod2, depth + 1);
                ctx.pop();
                matches!(cod2_whnf, Ok(ETerm::Sort(Level::Zero)))
            }
            _ => false,
        };
        ctx.pop();
        let proj_cod = if is_rel { None } else { Some(*cod) };
        Ok((alpha, is_rel, proj_cod))
    }

    fn macro_rel_app(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        rq_t: &ETerm,
        proj_cod: Option<&ETerm>,
        u1: &ETerm,
        u2: &ETerm,
        depth: u32,
    ) -> Result<ETerm, ElabError> {
        let Some(cod1) = proj_cod else {
            return Ok(ETerm::app(ETerm::app(rq_t.clone(), u1.clone()), u2.clone()));
        };
        let eq_id = self
            .find_eq_inductive()
            .ok_or_else(|| ElabError::UnknownIdent(String::from("DEq not in scope for macro")))?
            .0;
        let beta = eterm_subst_top(cod1, u1);
        let (beta_sort, _) = self.infer_eterm_type(ctx, &beta, depth + 1)?;
        let ETerm::Sort(u) = eterm_whnf(self.state, ctx, &beta_sort, depth + 1)? else {
            return Err(ElabError::TypeMismatch(String::from(
                "projection codomain carrier is not a Sort",
            )));
        };
        Ok(mk_eterm_apps(
            ETerm::Const(eq_id, vec![u].into_boxed_slice(), Box::new([])),
            vec![
                beta,
                ETerm::app(rq_t.clone(), u1.clone()),
                ETerm::app(rq_t.clone(), u2.clone()),
            ],
        ))
    }

    fn build_macro_box_body(r: &ETerm, p: &ETerm, alpha: &ETerm, x: &ETerm) -> ETerm {
        let r1 = eterm_shift(r, 1, 0);
        let p1 = eterm_shift(p, 1, 0);
        let x1 = eterm_shift(x, 1, 0);
        let rel = ETerm::app(ETerm::app(r1, x1), ETerm::Var(0));
        let imp = Self::macro_arrow(rel, ETerm::app(p1, ETerm::Var(0)));
        ETerm::pi_clean(RoleSlot::Value, alpha.clone(), imp)
    }

    fn build_macro_closed(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        rq: &ETerm,
        proj_cod: Option<&ETerm>,
        c: &ETerm,
        alpha: &ETerm,
        depth: u32,
    ) -> Result<ETerm, ElabError> {
        let alpha1 = eterm_shift(alpha, 1, 0);
        ctx.push(LocalBinder {
            name: String::from("_x"),
            role: RoleSlot::Value,
            ty: alpha.clone(),
            eff: TaintEffect::clean_s1(),
            val: None,
        });
        ctx.push(LocalBinder {
            name: String::from("_y"),
            role: RoleSlot::Value,
            ty: alpha1.clone(),
            eff: TaintEffect::clean_s1(),
            val: None,
        });
        let rq2 = eterm_shift(rq, 2, 0);
        let proj2 = proj_cod.map(|pc| eterm_shift(pc, 2, 1));
        let rel = self.macro_rel_app(
            ctx,
            &rq2,
            proj2.as_ref(),
            &ETerm::Var(1),
            &ETerm::Var(0),
            depth + 1,
        );
        ctx.pop();
        ctx.pop();
        let rel = rel?;
        let c2 = eterm_shift(c, 2, 0);
        let cx = ETerm::app(c2.clone(), ETerm::Var(1));
        let cy = ETerm::app(c2, ETerm::Var(0));
        let body = Self::macro_arrow(cx, Self::macro_arrow(rel, cy));
        Ok(ETerm::pi_clean(
            RoleSlot::Value,
            alpha.clone(),
            ETerm::pi_clean(RoleSlot::Value, alpha1, body),
        ))
    }

    fn build_macro_split4(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        and_id: ConstId,
        false_id: ConstId,
        rq: &ETerm,
        proj_cod: Option<&ETerm>,
        p: &ETerm,
        u1: &ETerm,
        u2: &ETerm,
        depth: u32,
    ) -> Result<ETerm, ElabError> {
        let rel = self.macro_rel_app(ctx, rq, proj_cod, u1, u2, depth + 1)?;
        let pu1 = ETerm::app(p.clone(), u1.clone());
        let not_pu2 = Self::macro_not(false_id, ETerm::app(p.clone(), u2.clone()));
        Ok(Self::macro_and(
            and_id,
            rel,
            Self::macro_and(and_id, pu1, not_pu2),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_macro_obs5(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        and_id: ConstId,
        false_id: ConstId,
        rq: &ETerm,
        proj_cod: Option<&ETerm>,
        alpha: &ETerm,
        p: &ETerm,
        c: &ETerm,
        u1: &ETerm,
        u2: &ETerm,
        depth: u32,
    ) -> Result<ETerm, ElabError> {
        let rel = self.macro_rel_app(ctx, rq, proj_cod, u1, u2, depth + 1)?;
        let pu1 = ETerm::app(p.clone(), u1.clone());
        let not_pu2 = Self::macro_not(false_id, ETerm::app(p.clone(), u2.clone()));
        let closed_c = self.build_macro_closed(ctx, rq, proj_cod, c, alpha, depth + 1)?;
        let agree_fwd = ETerm::pi_clean(
            RoleSlot::Value,
            alpha.clone(),
            Self::macro_arrow(
                ETerm::app(eterm_shift(p, 1, 0), ETerm::Var(0)),
                ETerm::app(eterm_shift(c, 1, 0), ETerm::Var(0)),
            ),
        );
        let agree_bwd = ETerm::pi_clean(
            RoleSlot::Value,
            alpha.clone(),
            Self::macro_arrow(
                ETerm::app(eterm_shift(c, 1, 0), ETerm::Var(0)),
                ETerm::app(eterm_shift(p, 1, 0), ETerm::Var(0)),
            ),
        );
        let not_agree = Self::macro_not(false_id, Self::macro_and(and_id, agree_fwd, agree_bwd));
        let mut res = Self::macro_arrow(closed_c, not_agree);
        res = Self::macro_arrow(not_pu2, res);
        res = Self::macro_arrow(pu1, res);
        res = Self::macro_arrow(rel, res);
        Ok(res)
    }

    fn build_macro_gfp2(f: &ETerm, alpha: &ETerm, x: &ETerm) -> ETerm {
        let alpha1 = eterm_shift(alpha, 1, 0);
        let pred1 = ETerm::pi_clean(RoleSlot::Value, alpha1, ETerm::prop());
        let alpha2 = eterm_shift(alpha, 2, 0);
        let post_fixed = ETerm::pi_clean(
            RoleSlot::Value,
            alpha2,
            Self::macro_arrow(
                ETerm::app(ETerm::Var(1), ETerm::Var(0)),
                ETerm::app(ETerm::app(eterm_shift(f, 3, 0), ETerm::Var(1)), ETerm::Var(0)),
            ),
        );
        let kx = ETerm::app(ETerm::Var(0), eterm_shift(x, 2, 0));
        let inner = Self::macro_arrow(post_fixed, Self::macro_arrow(kx, ETerm::Var(1)));
        let branch = ETerm::pi_clean(RoleSlot::Value, pred1, inner);
        ETerm::pi_clean(RoleSlot::Value, ETerm::prop(), Self::macro_arrow(branch, ETerm::Var(0)))
    }

    fn try_infer_compression_macro(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        depth: u32,
    ) -> Result<Option<(ETerm, ETerm, TaintEffect)>, ElabError> {
        let (head, args) = Self::unfold_sexpr_apps(expr);
        let SExpr::Ident {
            name,
            explicit: false,
            levels: None,
            effs: None,
        } = head
        else {
            return Ok(None);
        };
        if self.is_macro_shadowed(ctx, name) {
            return Ok(None);
        }
        let Some(kind) = compression_macro_of(name) else {
            return Ok(None);
        };
        let eff_limit = TaintEffect::s3(BTreeSet::new());

        match kind {
            CompressionMacroKind::Box => {
                if args.len() != 2 && args.len() != 3 {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects 2 or 3 arguments (`r p` or `r p x`), got {}",
                        name,
                        args.len()
                    )));
                }
                let (r_t, r_ty, r_eff) = self.infer(ctx, args[0], depth + 1)?;
                let (alpha, is_rel, _) = self.classify_rel_or_proj(ctx, &r_ty, depth + 1)?;
                if !is_rel {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects binary relation `α → α → Prop`",
                        name
                    )));
                }
                let pred_ty = ETerm::pi_clean(RoleSlot::Value, alpha.clone(), ETerm::prop());
                let (p_t, p_eff) = self.check(ctx, args[1], &pred_ty, &eff_limit, depth + 1)?;
                let mut total_eff = r_eff.join(&p_eff)?;
                if args.len() == 3 {
                    let (x_t, x_eff) = self.check(ctx, args[2], &alpha, &eff_limit, depth + 1)?;
                    total_eff = total_eff.join(&x_eff)?;
                    Ok(Some((
                        Self::build_macro_box_body(&r_t, &p_t, &alpha, &x_t),
                        ETerm::prop(),
                        total_eff,
                    )))
                } else {
                    let body = Self::build_macro_box_body(
                        &eterm_shift(&r_t, 1, 0),
                        &eterm_shift(&p_t, 1, 0),
                        &eterm_shift(&alpha, 1, 0),
                        &ETerm::Var(0),
                    );
                    let lam = ETerm::Lam {
                        role: RoleSlot::Value,
                        dom_eff: TaintEffect::clean_s1(),
                        capture_eff: total_eff.clone(),
                        dom: Box::new(alpha.clone()),
                        body: Box::new(body),
                    };
                    Ok(Some((lam, pred_ty, total_eff)))
                }
            }
            CompressionMacroKind::Closed => {
                if args.len() != 2 {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects 2 arguments (`r p`), got {}",
                        name,
                        args.len()
                    )));
                }
                let (r_t, r_ty, r_eff) = self.infer(ctx, args[0], depth + 1)?;
                let (alpha, is_rel, proj_cod) = self.classify_rel_or_proj(ctx, &r_ty, depth + 1)?;
                let _ = is_rel;
                let pred_ty = ETerm::pi_clean(RoleSlot::Value, alpha.clone(), ETerm::prop());
                let (p_t, p_eff) = self.check(ctx, args[1], &pred_ty, &eff_limit, depth + 1)?;
                let total_eff = r_eff.join(&p_eff)?;
                let res = self.build_macro_closed(
                    ctx,
                    &r_t,
                    proj_cod.as_ref(),
                    &p_t,
                    &alpha,
                    depth + 1,
                )?;
                Ok(Some((res, ETerm::prop(), total_eff)))
            }
            CompressionMacroKind::FiberSplit => {
                if args.len() != 2 && args.len() != 4 {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects 2 or 4 arguments (`q p` or `q p u1 u2`), got {}",
                        name,
                        args.len()
                    )));
                }
                let and_id = self
                    .find_binary_prop_ind(1, &[2])
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DAnd not in scope")))?;
                let false_id = self
                    .find_false_ind()
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DFalse not in scope")))?;
                let (rq_t, rq_ty, rq_eff) = self.infer(ctx, args[0], depth + 1)?;
                let (alpha, _, proj_cod) = self.classify_rel_or_proj(ctx, &rq_ty, depth + 1)?;
                let pred_ty = ETerm::pi_clean(RoleSlot::Value, alpha.clone(), ETerm::prop());
                let (p_t, p_eff) = self.check(ctx, args[1], &pred_ty, &eff_limit, depth + 1)?;
                let mut total_eff = rq_eff.join(&p_eff)?;
                if args.len() == 4 {
                    let (u1_t, u1_eff) = self.check(ctx, args[2], &alpha, &eff_limit, depth + 1)?;
                    let (u2_t, u2_eff) = self.check(ctx, args[3], &alpha, &eff_limit, depth + 1)?;
                    total_eff = total_eff.join(&u1_eff)?.join(&u2_eff)?;
                    let res = self.build_macro_split4(
                        ctx,
                        and_id,
                        false_id,
                        &rq_t,
                        proj_cod.as_ref(),
                        &p_t,
                        &u1_t,
                        &u2_t,
                        depth + 1,
                    )?;
                    Ok(Some((res, ETerm::prop(), total_eff)))
                } else {
                    ctx.push(LocalBinder {
                        name: String::from("_Z"),
                        role: RoleSlot::Value,
                        ty: ETerm::prop(),
                        eff: TaintEffect::clean_s1(),
                        val: None,
                    });
                    let alpha1 = eterm_shift(&alpha, 1, 0);
                    ctx.push(LocalBinder {
                        name: String::from("_u1"),
                        role: RoleSlot::Value,
                        ty: alpha1.clone(),
                        eff: TaintEffect::clean_s1(),
                        val: None,
                    });
                    let alpha2 = eterm_shift(&alpha, 2, 0);
                    ctx.push(LocalBinder {
                        name: String::from("_u2"),
                        role: RoleSlot::Value,
                        ty: alpha2.clone(),
                        eff: TaintEffect::clean_s1(),
                        val: None,
                    });
                    let rq3 = eterm_shift(&rq_t, 3, 0);
                    let proj3 = proj_cod.as_ref().map(|pc| eterm_shift(pc, 3, 1));
                    let p3 = eterm_shift(&p_t, 3, 0);
                    let body4 = self.build_macro_split4(
                        ctx,
                        and_id,
                        false_id,
                        &rq3,
                        proj3.as_ref(),
                        &p3,
                        &ETerm::Var(1),
                        &ETerm::Var(0),
                        depth + 1,
                    );
                    ctx.pop();
                    ctx.pop();
                    ctx.pop();
                    let body4 = body4?;
                    let inner_imp = Self::macro_arrow(body4, ETerm::Var(2));
                    let branch = ETerm::pi_clean(
                        RoleSlot::Value,
                        alpha1,
                        ETerm::pi_clean(RoleSlot::Value, alpha2, inner_imp),
                    );
                    let res = ETerm::pi_clean(
                        RoleSlot::Value,
                        ETerm::prop(),
                        Self::macro_arrow(branch, ETerm::Var(0)),
                    );
                    Ok(Some((res, ETerm::prop(), total_eff)))
                }
            }
            CompressionMacroKind::ObsBlind => {
                if args.len() != 3 && args.len() != 5 {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects 3 or 5 arguments (`r p c` or `r p c u1 u2`), got {}",
                        name,
                        args.len()
                    )));
                }
                let and_id = self
                    .find_binary_prop_ind(1, &[2])
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DAnd not in scope")))?;
                let false_id = self
                    .find_false_ind()
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DFalse not in scope")))?;
                let (rq_t, rq_ty, rq_eff) = self.infer(ctx, args[0], depth + 1)?;
                let (alpha, _, proj_cod) = self.classify_rel_or_proj(ctx, &rq_ty, depth + 1)?;
                let pred_ty = ETerm::pi_clean(RoleSlot::Value, alpha.clone(), ETerm::prop());
                let (p_t, p_eff) = self.check(ctx, args[1], &pred_ty, &eff_limit, depth + 1)?;
                let (c_t, c_eff) = self.check(ctx, args[2], &pred_ty, &eff_limit, depth + 1)?;
                let mut total_eff = rq_eff.join(&p_eff)?.join(&c_eff)?;
                if args.len() == 5 {
                    let (u1_t, u1_eff) = self.check(ctx, args[3], &alpha, &eff_limit, depth + 1)?;
                    let (u2_t, u2_eff) = self.check(ctx, args[4], &alpha, &eff_limit, depth + 1)?;
                    total_eff = total_eff.join(&u1_eff)?.join(&u2_eff)?;
                    let res = self.build_macro_obs5(
                        ctx,
                        and_id,
                        false_id,
                        &rq_t,
                        proj_cod.as_ref(),
                        &alpha,
                        &p_t,
                        &c_t,
                        &u1_t,
                        &u2_t,
                        depth + 1,
                    )?;
                    Ok(Some((res, ETerm::prop(), total_eff)))
                } else {
                    let alpha1 = eterm_shift(&alpha, 1, 0);
                    ctx.push(LocalBinder {
                        name: String::from("_u1"),
                        role: RoleSlot::Value,
                        ty: alpha.clone(),
                        eff: TaintEffect::clean_s1(),
                        val: None,
                    });
                    ctx.push(LocalBinder {
                        name: String::from("_u2"),
                        role: RoleSlot::Value,
                        ty: alpha1.clone(),
                        eff: TaintEffect::clean_s1(),
                        val: None,
                    });
                    let rq2 = eterm_shift(&rq_t, 2, 0);
                    let proj2 = proj_cod.as_ref().map(|pc| eterm_shift(pc, 2, 1));
                    let alpha2 = eterm_shift(&alpha, 2, 0);
                    let p2 = eterm_shift(&p_t, 2, 0);
                    let c2 = eterm_shift(&c_t, 2, 0);
                    let body5 = self.build_macro_obs5(
                        ctx,
                        and_id,
                        false_id,
                        &rq2,
                        proj2.as_ref(),
                        &alpha2,
                        &p2,
                        &c2,
                        &ETerm::Var(1),
                        &ETerm::Var(0),
                        depth + 1,
                    );
                    ctx.pop();
                    ctx.pop();
                    let body5 = body5?;
                    Ok(Some((
                        ETerm::pi_clean(
                            RoleSlot::Value,
                            alpha,
                            ETerm::pi_clean(RoleSlot::Value, alpha1, body5),
                        ),
                        ETerm::prop(),
                        total_eff,
                    )))
                }
            }
            CompressionMacroKind::Gfp => {
                if args.len() != 2 && args.len() != 3 {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects 2 or 3 arguments (`F x` or `R G x`), got {}",
                        name,
                        args.len()
                    )));
                }
                if args.len() == 2 {
                    let (f_t, f_ty, f_eff) = self.infer(ctx, args[0], depth + 1)?;
                    let norm_f = eterm_whnf(self.state, ctx, &f_ty, depth + 1)?;
                    let ETerm::Pi { dom: pred_ty, .. } = norm_f else {
                        return Err(ElabError::TypeMismatch(format!(
                            "macro '{}' expects operator `(α → Prop) → α → Prop`",
                            name
                        )));
                    };
                    let norm_pred = eterm_whnf(self.state, ctx, &pred_ty, depth + 1)?;
                    let ETerm::Pi { dom: alpha, .. } = norm_pred else {
                        return Err(ElabError::TypeMismatch(format!(
                            "macro '{}' expects predicate domain `α → Prop`",
                            name
                        )));
                    };
                    let (x_t, x_eff) = self.check(ctx, args[1], &alpha, &eff_limit, depth + 1)?;
                    let total_eff = f_eff.join(&x_eff)?;
                    Ok(Some((
                        Self::build_macro_gfp2(&f_t, &alpha, &x_t),
                        ETerm::prop(),
                        total_eff,
                    )))
                } else {
                    let and_id = self.find_binary_prop_ind(1, &[2]).ok_or_else(|| {
                        ElabError::UnknownIdent(String::from("DAnd not in scope"))
                    })?;
                    let (r_t, r_ty, r_eff) = self.infer(ctx, args[0], depth + 1)?;
                    let (alpha, is_rel, _) = self.classify_rel_or_proj(ctx, &r_ty, depth + 1)?;
                    if !is_rel {
                        return Err(ElabError::TypeMismatch(format!(
                            "3-arg macro '{}' expects relation `α → α → Prop` as first argument",
                            name
                        )));
                    }
                    let pred_ty = ETerm::pi_clean(RoleSlot::Value, alpha.clone(), ETerm::prop());
                    let (g_t, g_eff) =
                        self.check(ctx, args[1], &pred_ty, &eff_limit, depth + 1)?;
                    let (x_t, x_eff) = self.check(ctx, args[2], &alpha, &eff_limit, depth + 1)?;
                    let rg_eff = r_eff.join(&g_eff)?;
                    let total_eff = rg_eff.join(&x_eff)?;
                    let alpha1 = eterm_shift(&alpha, 1, 0);
                    let gu = ETerm::app(eterm_shift(&g_t, 2, 0), ETerm::Var(0));
                    let box_r_k_u = Self::build_macro_box_body(
                        &eterm_shift(&r_t, 2, 0),
                        &ETerm::Var(1),
                        &eterm_shift(&alpha, 2, 0),
                        &ETerm::Var(0),
                    );
                    let body = Self::macro_and(and_id, gu, box_r_k_u);
                    let inner_lam = ETerm::Lam {
                        role: RoleSlot::Value,
                        dom_eff: TaintEffect::clean_s1(),
                        capture_eff: TaintEffect::clean_s1(),
                        dom: Box::new(alpha1),
                        body: Box::new(body),
                    };
                    let f_guard = ETerm::Lam {
                        role: RoleSlot::Value,
                        dom_eff: TaintEffect::clean_s1(),
                        capture_eff: rg_eff,
                        dom: Box::new(pred_ty),
                        body: Box::new(inner_lam),
                    };
                    Ok(Some((
                        Self::build_macro_gfp2(&f_guard, &alpha, &x_t),
                        ETerm::prop(),
                        total_eff,
                    )))
                }
            }
            CompressionMacroKind::NotEntails => {
                if args.len() != 2 {
                    return Err(ElabError::TypeMismatch(format!(
                        "macro '{}' expects 2 arguments (`P Q`), got {}",
                        name,
                        args.len()
                    )));
                }
                let false_id = self
                    .find_false_ind()
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DFalse not in scope")))?;
                let (p_t, p_ty, p_eff) = self.infer(ctx, args[0], depth + 1)?;
                let (q_t, q_eff) = self.check(ctx, args[1], &p_ty, &eff_limit, depth + 1)?;
                let total_eff = p_eff.join(&q_eff)?;
                let norm_pty = eterm_whnf(self.state, ctx, &p_ty, depth + 1)?;
                let entails = match norm_pty {
                    ETerm::Sort(Level::Zero) => Self::macro_arrow(p_t, q_t),
                    ETerm::Pi {
                        dom: alpha,
                        cod: cod1,
                        ..
                    } => {
                        ctx.push(LocalBinder {
                            name: String::from("_x"),
                            role: RoleSlot::Value,
                            ty: (*alpha).clone(),
                            eff: TaintEffect::clean_s1(),
                            val: None,
                        });
                        let norm_cod1 = eterm_whnf(self.state, ctx, &cod1, depth + 1);
                        let ent = match norm_cod1? {
                            ETerm::Sort(Level::Zero) => ETerm::pi_clean(
                                RoleSlot::Value,
                                *alpha,
                                Self::macro_arrow(
                                    ETerm::app(eterm_shift(&p_t, 1, 0), ETerm::Var(0)),
                                    ETerm::app(eterm_shift(&q_t, 1, 0), ETerm::Var(0)),
                                ),
                            ),
                            ETerm::Pi {
                                dom: beta,
                                cod: cod2,
                                ..
                            } => {
                                ctx.push(LocalBinder {
                                    name: String::from("_y"),
                                    role: RoleSlot::Value,
                                    ty: (*beta).clone(),
                                    eff: TaintEffect::clean_s1(),
                                    val: None,
                                });
                                let norm_cod2 = eterm_whnf(self.state, ctx, &cod2, depth + 1);
                                ctx.pop();
                                if !matches!(norm_cod2?, ETerm::Sort(Level::Zero)) {
                                    ctx.pop();
                                    return Err(ElabError::TypeMismatch(format!(
                                        "macro '{}' supports 0/1/2-ary predicates",
                                        name
                                    )));
                                }
                                let pxy = ETerm::app(
                                    ETerm::app(eterm_shift(&p_t, 2, 0), ETerm::Var(1)),
                                    ETerm::Var(0),
                                );
                                let qxy = ETerm::app(
                                    ETerm::app(eterm_shift(&q_t, 2, 0), ETerm::Var(1)),
                                    ETerm::Var(0),
                                );
                                ETerm::pi_clean(
                                    RoleSlot::Value,
                                    *alpha,
                                    ETerm::pi_clean(
                                        RoleSlot::Value,
                                        *beta,
                                        Self::macro_arrow(pxy, qxy),
                                    ),
                                )
                            }
                            _ => {
                                ctx.pop();
                                return Err(ElabError::TypeMismatch(format!(
                                    "macro '{}' expects Prop-valued codomain",
                                    name
                                )));
                            }
                        };
                        ctx.pop();
                        ent
                    }
                    _ => {
                        return Err(ElabError::TypeMismatch(format!(
                            "macro '{}' expects Prop or predicate arguments",
                            name
                        )));
                    }
                };
                Ok(Some((
                    Self::macro_not(false_id, entails),
                    ETerm::prop(),
                    total_eff,
                )))
            }
        }
    }

    /// Infer `(elaborated_term, type, taint_effect)` in `ctx`.
    pub fn infer(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        depth: u32,
    ) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
        self.infer_with_expected_implicits_opt(ctx, expr, 0, None, depth)
    }

    fn infer_with_expected_implicits_opt(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        keep_implicits: usize,
        expected_ty: Option<&ETerm>,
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
                let (t, probe) = self.resolve_nat_lit(*n)?;
                let (ty, eff) = self.infer_eterm_type(ctx, &probe, depth + 1)?;
                Ok((t, ty, eff))
            }
            SExpr::Hole(label) => {
                let u = self.fresh_level_meta();
                let ty = self.state.fresh_meta(ctx, ETerm::Sort(u), TaintEffect::clean_s1());
                let m = self.state.fresh_meta(ctx, ty.clone(), TaintEffect::clean_s1());
                if let ETerm::Meta(mid, _) = &m {
                    self.hole_metas.push((*mid, label.clone()));
                }
                Ok((m, ty, TaintEffect::clean_s1()))
            }
            SExpr::AnonCtor(items) => self.infer_anon_ctor(ctx, items, depth + 1),
            SExpr::Proj(base, field) => {
                let (mut bt, mut bty, mut beff) = self.infer(ctx, base, depth + 1)?;
                for seg in field.split('.') {
                    (bt, bty, beff) =
                        self.elaborate_field_proj(ctx, bt, bty, beff, seg, depth + 1)?;
                }
                Ok((bt, bty, beff))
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
                // Global constant lookup (exact first, then classical `X之Y` -> `X.Y` fallback),
                // then dotted field projection fallback (`s.sub` / `s.sub.val`).
                let cid = if let Some(c) = self.resolve_global_id(name) {
                    c
                } else {
                    if !*explicit && levels.is_none() && effs.is_none() && name.contains('.') {
                        let parts: Vec<&str> = name.split('.').collect();
                        for split_at in (1..parts.len()).rev() {
                            let prefix = parts[..split_at].join(".");
                            let has_prefix = ctx.iter().any(|b| b.name == prefix)
                                || self.resolve_global_id(&prefix).is_some();
                            if has_prefix {
                                let head_expr = SExpr::Ident {
                                    name: prefix,
                                    explicit: false,
                                    levels: None,
                                    effs: None,
                                };
                                let (mut ct, mut cty, mut ceff) =
                                    self.infer(ctx, &head_expr, depth + 1)?;
                                for field in &parts[split_at..] {
                                    (ct, cty, ceff) = self.elaborate_field_proj(
                                        ctx,
                                        ct,
                                        cty,
                                        ceff,
                                        field,
                                        depth + 1,
                                    )?;
                                }
                                return Ok((ct, cty, ceff));
                            }
                        }
                    }
                    if compression_macro_of(name).is_some() {
                        return Err(ElabError::TypeMismatch(format!(
                            "compression macro '{}' requires arguments",
                            name
                        )));
                    }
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
                    None => {
                        if decl.level_params > 0 {
                            self.omitted_universe_uses += decl.level_params as usize;
                        }
                        (0..decl.level_params)
                            .map(|_| self.fresh_level_meta())
                            .collect()
                    }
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
                        self.omitted_implicit_uses += to_insert;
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
                    // `类` method: insert a deferred instance-argument metavariable that
                    // `resolve_pending_instances` fills by bounded `例` search.
                    if self.tc.methods.contains_key(&cid) {
                        let norm_ty = eterm_whnf(self.state, ctx, &cur_ty, depth + 1)?;
                        if let ETerm::Pi {
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                            ..
                        } = norm_ty
                        {
                            let inst_m = self.state.fresh_meta(ctx, *dom, dom_eff.clone());
                            self.omitted_implicit_uses += 1;
                            if let ETerm::Meta(mid, _) = &inst_m {
                                self.tc_pending.push(PendingInst {
                                    meta_id: *mid,
                                    ctx: ctx.clone(),
                                });
                            }
                            cur_term = ETerm::app(cur_term, inst_m.clone());
                            cur_ty = eterm_subst_top(&cod, &inst_m);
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
                if let Some(res) = self.try_infer_compression_macro(ctx, expr, depth)? {
                    return Ok(res);
                }
                if let Some(res) = self.try_infer_app_with_implicits(
                    ctx,
                    expr,
                    keep_implicits,
                    expected_ty,
                    depth,
                )? {
                    return Ok(res);
                }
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
                let (l_t, l_ty, l_eff) = self.infer(ctx, lhs, depth + 1)?;
                let l_ty_n = eterm_whnf(self.state, ctx, &l_ty, depth + 1)?;
                if let ETerm::Sort(Level::Succ(ref u)) = l_ty_n {
                    if let Some((prod_id, _)) = self.find_prod_ctor() {
                        let (r_t, r_ty, r_eff) = self.infer(ctx, rhs, depth + 1)?;
                        let r_ty_n = eterm_whnf(self.state, ctx, &r_ty, depth + 1)?;
                        if let ETerm::Sort(Level::Succ(ref v)) = r_ty_n {
                            let prod_decl = self.state.env.get(prod_id).unwrap();
                            let lvls: Box<[Level]> = if prod_decl.level_params == 2 {
                                vec![(**u).clone(), (**v).clone()].into_boxed_slice()
                            } else {
                                Box::new([])
                            };
                            let res_sort =
                                ETerm::Sort(Level::Succ(Box::new(Level::Max((*u).clone(), (*v).clone()))));
                            return Ok((
                                mk_eterm_apps(
                                    ETerm::Const(prod_id, lvls, Box::new([])),
                                    vec![l_t, r_t],
                                ),
                                res_sort,
                                l_eff.join(&r_eff)?,
                            ));
                        }
                        return Err(ElabError::TypeMismatch(format!(
                            "right side of `而`/`∧` after Type must also be Type, got {:?}",
                            r_ty_n
                        )));
                    }
                }
                self.unify_with_levels(ctx, &l_ty_n, &ETerm::prop(), depth + 1)?;
                let and_id = self
                    .find_binary_prop_ind(1, &[2])
                    .ok_or_else(|| ElabError::UnknownIdent(String::from("DAnd not in scope")))?;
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
            (SExpr::Hole(label), _) => {
                let m = self
                    .state
                    .fresh_meta(ctx, norm_exp.clone(), allowed_eff.clone());
                if let ETerm::Meta(mid, _) = &m {
                    self.hole_metas.push((*mid, label.clone()));
                }
                return Ok((m, TaintEffect::clean_s1()));
            }
            (SExpr::AnonCtor(items), _) => {
                return self.check_anon_ctor(ctx, items, &norm_exp, allowed_eff, depth + 1);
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

        let (inf_t, inf_ty, inf_eff) = self.infer_with_expected_implicits_opt(
            ctx,
            expr,
            keep_imp,
            Some(&norm_exp),
            depth + 1,
        )?;
        if !inf_eff.le_taint(allowed_eff) {
            return Err(ElabError::TaintDrop(String::from(
                "inferred taint exceeds declared stratum/offers",
            )));
        }
        self.unify_with_levels(ctx, &inf_ty, &norm_exp, depth + 1)?;
        if !self.tc_pending.is_empty() {
            self.resolve_pending_instances()?;
        }
        Ok((inf_t, inf_eff))
    }

    fn instantiate_const_raw(
        &mut self,
        cid: ConstId,
        levels: &Option<Vec<SLevel>>,
        effs: &Option<Vec<SEff>>,
    ) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
        let decl = self
            .state
            .env
            .get(cid)
            .ok_or(ElabError::Kernel(daoli_kernel::KernelError::UnknownConst {
                id: cid,
            }))?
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
            None => {
                if decl.level_params > 0 {
                    self.omitted_universe_uses += decl.level_params as usize;
                }
                (0..decl.level_params)
                    .map(|_| self.fresh_level_meta())
                    .collect()
            }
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
        let cur_term = ETerm::Const(
            cid,
            lvls.into_boxed_slice(),
            effs_vec.iter().cloned().collect(),
        );
        let cur_ty = term_to_eterm(&inst_ty);
        let mut cur_eff = decl.declared_eff.subst_eff_vars(&effs_vec)?;
        for e in &effs_vec {
            cur_eff = cur_eff.join(e)?;
        }
        cur_eff.forbid_reading_u()?;
        Ok((cur_term, cur_ty, cur_eff))
    }

    fn unshift_if_closed(t: &ETerm, amount: u32, cutoff: u32) -> Option<ETerm> {
        match t {
            ETerm::Sort(l) => Some(ETerm::Sort(l.clone())),
            ETerm::Var(i) => {
                if *i < cutoff {
                    Some(ETerm::Var(*i))
                } else if *i >= cutoff + amount {
                    Some(ETerm::Var(*i - amount))
                } else {
                    None
                }
            }
            ETerm::Const(id, lvls, effs) => {
                Some(ETerm::Const(*id, lvls.clone(), effs.clone()))
            }
            ETerm::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } => Some(ETerm::Pi {
                role: *role,
                dom_eff: dom_eff.clone(),
                latent_eff: latent_eff.clone(),
                dom: Box::new(Self::unshift_if_closed(dom, amount, cutoff)?),
                cod: Box::new(Self::unshift_if_closed(cod, amount, cutoff + 1)?),
            }),
            ETerm::Lam {
                role,
                dom_eff,
                capture_eff,
                dom,
                body,
            } => Some(ETerm::Lam {
                role: *role,
                dom_eff: dom_eff.clone(),
                capture_eff: capture_eff.clone(),
                dom: Box::new(Self::unshift_if_closed(dom, amount, cutoff)?),
                body: Box::new(Self::unshift_if_closed(body, amount, cutoff + 1)?),
            }),
            ETerm::App(f, a) => Some(ETerm::App(
                Box::new(Self::unshift_if_closed(f, amount, cutoff)?),
                Box::new(Self::unshift_if_closed(a, amount, cutoff)?),
            )),
            ETerm::Let { dom, val, body } => Some(ETerm::Let {
                dom: Box::new(Self::unshift_if_closed(dom, amount, cutoff)?),
                val: Box::new(Self::unshift_if_closed(val, amount, cutoff)?),
                body: Box::new(Self::unshift_if_closed(body, amount, cutoff + 1)?),
            }),
            ETerm::Meta(id, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(Self::unshift_if_closed(a, amount, cutoff)?);
                }
                Some(ETerm::Meta(*id, out))
            }
        }
    }

    fn try_infer_app_with_implicits(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        expr: &SExpr,
        keep_implicits: usize,
        expected_ty: Option<&ETerm>,
        depth: u32,
    ) -> Result<Option<(ETerm, ETerm, TaintEffect)>, ElabError> {
        let (head, explicit_args) = Self::unfold_sexpr_apps(expr);
        let SExpr::Ident {
            name,
            explicit: false,
            levels,
            effs,
        } = head
        else {
            return Ok(None);
        };
        if self.state.readings.contains_key(name)
            || self.state.offers.contains_key(name)
            || ctx.iter().any(|b| b.name == *name)
        {
            return Ok(None);
        }
        let Some(cid) = self.resolve_global_id(name) else {
            return Ok(None);
        };
        if self.tc.methods.contains_key(&cid) {
            return Ok(None);
        }
        let Some(meta) = self.state.decl_metas.get(&cid).cloned() else {
            return Ok(None);
        };
        if !meta.binder_kinds.iter().any(|k| *k == BinderKind::Implicit) {
            return Ok(None);
        }
        let (mut cur_term, mut cur_ty, mut cur_eff) =
            self.instantiate_const_raw(cid, levels, effs)?;
        let mut bi = 0usize;
        for (ai, arg) in explicit_args.iter().enumerate() {
            while bi < meta.binder_kinds.len()
                && meta.binder_kinds[bi] == BinderKind::Implicit
            {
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
                self.omitted_implicit_uses += 1;
                cur_term = ETerm::app(cur_term, arg_m.clone());
                cur_ty = eterm_subst_top(&cod, &arg_m);
                cur_eff = cur_eff.join(&dom_eff)?.join(&latent_eff)?;
                bi += 1;
            }
            cur_ty = eterm_whnf(self.state, ctx, &cur_ty, depth + 1)?;
            let ETerm::Pi {
                dom_eff,
                latent_eff,
                dom,
                cod,
                ..
            } = cur_ty
            else {
                return Err(ElabError::TypeMismatch(format!(
                    "expected function in application of '{}', got {:?}",
                    name, cur_ty
                )));
            };
            if ai + 1 == explicit_args.len() && keep_implicits == 0 {
                if let Some(exp_ty) = expected_ty {
                    let no_more_imp = meta
                        .binder_kinds
                        .get(bi + 1..)
                        .is_none_or(|rem| rem.iter().all(|k| *k == BinderKind::Explicit));
                    if no_more_imp {
                        if let ETerm::Meta(..) = cod.as_ref() {
                            if let Some(ret_meta) = Self::unshift_if_closed(&cod, 1, 0) {
                                let snap = self.state.snapshot();
                                if self
                                    .unify_with_levels(ctx, &ret_meta, exp_ty, depth + 1)
                                    .is_err()
                                {
                                    self.state.restore(snap);
                                }
                            }
                        }
                    }
                }
            }
            let (a_t, a_eff) = self.check(ctx, arg, &dom, &dom_eff, depth + 1)?;
            if !a_eff.le_taint(&dom_eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "argument taint exceeds parameter domain effect",
                )));
            }
            cur_term = ETerm::app(cur_term, a_t);
            cur_ty = eterm_subst_top(&cod, &match &cur_term {
                ETerm::App(_, a) => (**a).clone(),
                _ => unreachable!(),
            });
            cur_eff = cur_eff.join(&a_eff)?.join(&latent_eff)?;
            bi += 1;
        }
        let rem_imp = meta
            .binder_kinds
            .get(bi..)
            .map(|s| {
                s.iter()
                    .take_while(|k| **k == BinderKind::Implicit)
                    .count()
            })
            .unwrap_or(0);
        let to_insert = rem_imp.saturating_sub(keep_implicits);
        self.omitted_implicit_uses += to_insert;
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
        Ok(Some((cur_term, cur_ty, cur_eff)))
    }

    fn check_anon_ctor(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        items: &[SExpr],
        norm_exp: &ETerm,
        allowed_eff: &TaintEffect,
        depth: u32,
    ) -> Result<(ETerm, TaintEffect), ElabError> {
        if matches!(norm_exp, ETerm::Meta(..)) {
            let (t, ty, eff) = self.infer_anon_ctor(ctx, items, depth + 1)?;
            if !eff.le_taint(allowed_eff) {
                return Err(ElabError::TaintDrop(String::from(
                    "⟨...⟩ taint exceeds allowed effect",
                )));
            }
            self.unify_with_levels(ctx, &ty, norm_exp, depth + 1)?;
            return Ok((t, eff));
        }
        let (head, ty_args) = unfold_eterm_apps(norm_exp);
        let ETerm::Const(ind_id, lvls, effs) = head else {
            return Err(ElabError::TypeMismatch(format!(
                "⟨...⟩ requires single-constructor inductive/struct expected type, got {:?}",
                norm_exp
            )));
        };
        let Some(DeclKind::Inductive(ind_info)) =
            self.state.env.get(*ind_id).map(|d| d.kind.clone())
        else {
            return Err(ElabError::TypeMismatch(format!(
                "⟨...⟩ expected type head is not inductive: {:?}",
                norm_exp
            )));
        };
        if ind_info.ctor_ids.len() != 1 {
            return Err(ElabError::TypeMismatch(format!(
                "⟨...⟩ requires single-constructor inductive, got {} constructors",
                ind_info.ctor_ids.len()
            )));
        }
        let ctor_id = ind_info.ctor_ids[0];
        let ctor_decl = self
            .state
            .env
            .get(ctor_id)
            .ok_or(ElabError::UnknownIdent(String::from("ctor")))?
            .clone();
        let DeclKind::Ctor(cinfo) = &ctor_decl.kind else {
            return Err(ElabError::TypeMismatch(String::from("not a constructor")));
        };
        let np = ind_info.num_params as usize;
        let nf = cinfo.num_fields as usize;
        if ty_args.len() < np {
            return Err(ElabError::TypeMismatch(String::from(
                "⟨...⟩ expected inductive missing type parameters",
            )));
        }
        let inst_ty = ctor_decl
            .ty
            .inst_levels_and_effs(lvls, effs, &mut self.state.budget)?;
        let mut cur_ty = term_to_eterm(&inst_ty);
        let mut cur_term = ETerm::Const(ctor_id, lvls.clone(), effs.clone());
        let mut cur_eff = ctor_decl.declared_eff.subst_eff_vars(effs)?;
        for e in effs.iter() {
            cur_eff = cur_eff.join(e)?;
        }
        for pa in &ty_args[..np] {
            cur_ty = eterm_whnf(self.state, ctx, &cur_ty, depth + 1)?;
            let ETerm::Pi {
                dom_eff,
                latent_eff,
                cod,
                ..
            } = cur_ty
            else {
                return Err(ElabError::TypeMismatch(String::from(
                    "⟨...⟩ constructor param telescope mismatch",
                )));
            };
            cur_term = ETerm::app(cur_term, (*pa).clone());
            cur_ty = eterm_subst_top(&cod, pa);
            cur_eff = cur_eff.join(&dom_eff)?.join(&latent_eff)?;
        }

        if items.len() == nf {
            for it in items {
                cur_ty = eterm_whnf(self.state, ctx, &cur_ty, depth + 1)?;
                let ETerm::Pi {
                    dom_eff,
                    latent_eff,
                    dom,
                    cod,
                    ..
                } = cur_ty
                else {
                    return Err(ElabError::TypeMismatch(String::from(
                        "⟨...⟩ constructor field telescope mismatch",
                    )));
                };
                let (it_t, it_eff) = self.check(ctx, it, &dom, allowed_eff, depth + 1)?;
                if !it_eff.le_taint(&dom_eff) {
                    return Err(ElabError::TaintDrop(String::from(
                        "⟨...⟩ field taint exceeds constructor domain effect",
                    )));
                }
                cur_term = ETerm::app(cur_term, it_t.clone());
                cur_ty = eterm_subst_top(&cod, &it_t);
                cur_eff = cur_eff.join(&it_eff)?.join(&latent_eff)?;
            }
        } else if items.len() > nf && nf == 2 {
            cur_ty = eterm_whnf(self.state, ctx, &cur_ty, depth + 1)?;
            let ETerm::Pi {
                dom_eff: de0,
                latent_eff: le0,
                dom: dom0,
                cod: cod0,
                ..
            } = cur_ty
            else {
                return Err(ElabError::TypeMismatch(String::from(
                    "⟨...⟩ constructor field 0 mismatch",
                )));
            };
            let (first_t, first_eff) = self.check(ctx, &items[0], &dom0, allowed_eff, depth + 1)?;
            if !first_eff.le_taint(&de0) {
                return Err(ElabError::TaintDrop(String::from(
                    "⟨...⟩ field taint exceeds constructor domain effect",
                )));
            }
            cur_term = ETerm::app(cur_term, first_t.clone());
            let rest_pi = eterm_subst_top(&cod0, &first_t);
            let rest_pi = eterm_whnf(self.state, ctx, &rest_pi, depth + 1)?;
            let ETerm::Pi {
                dom_eff: de1,
                latent_eff: le1,
                dom: dom1,
                cod: cod1,
                ..
            } = rest_pi
            else {
                return Err(ElabError::TypeMismatch(String::from(
                    "⟨...⟩ constructor field 1 mismatch",
                )));
            };
            let dom1_whnf = eterm_whnf(self.state, ctx, &dom1, depth + 1)?;
            let (rest_t, rest_eff) =
                self.check_anon_ctor(ctx, &items[1..], &dom1_whnf, allowed_eff, depth + 1)?;
            if !rest_eff.le_taint(&de1) {
                return Err(ElabError::TaintDrop(String::from(
                    "⟨...⟩ field taint exceeds constructor domain effect",
                )));
            }
            cur_term = ETerm::app(cur_term, rest_t.clone());
            cur_ty = eterm_subst_top(&cod1, &rest_t);
            cur_eff = cur_eff
                .join(&first_eff)?
                .join(&rest_eff)?
                .join(&le0)?
                .join(&le1)?;
        } else {
            return Err(ElabError::TypeMismatch(format!(
                "⟨...⟩ arity mismatch: constructor expects {} field(s), got {}",
                nf,
                items.len()
            )));
        }

        if !cur_eff.le_taint(allowed_eff) {
            return Err(ElabError::TaintDrop(String::from(
                "⟨...⟩ taint exceeds allowed effect",
            )));
        }
        self.unify_with_levels(ctx, &cur_ty, norm_exp, depth + 1)?;
        Ok((cur_term, cur_eff))
    }

    fn infer_anon_ctor(
        &mut self,
        ctx: &mut Vec<LocalBinder>,
        items: &[SExpr],
        depth: u32,
    ) -> Result<(ETerm, ETerm, TaintEffect), ElabError> {
        if items.len() < 2 {
            return Err(ElabError::TypeMismatch(String::from(
                "⟨...⟩ with fewer than 2 elements requires an expected type",
            )));
        }
        let (a_t, a_ty, a_eff) = self.infer(ctx, &items[0], depth + 1)?;
        let (b_t, b_ty, b_eff) = if items.len() == 2 {
            self.infer(ctx, &items[1], depth + 1)?
        } else {
            self.infer_anon_ctor(ctx, &items[1..], depth + 1)?
        };
        let (a_sort_raw, _) = self.infer_eterm_type(ctx, &a_ty, depth + 1)?;
        let (b_sort_raw, _) = self.infer_eterm_type(ctx, &b_ty, depth + 1)?;
        let a_sort = eterm_whnf(self.state, ctx, &a_sort_raw, depth + 1)?;
        let b_sort = eterm_whnf(self.state, ctx, &b_sort_raw, depth + 1)?;
        let total_eff = a_eff.join(&b_eff)?;
        if matches!(a_sort, ETerm::Sort(Level::Zero))
            && matches!(b_sort, ETerm::Sort(Level::Zero))
        {
            if let Some(and_id) = self.find_binary_prop_ind(1, &[2]) {
                let ctor_id = match &self.state.env.get(and_id).unwrap().kind {
                    DeclKind::Inductive(info) => info.ctor_ids[0],
                    _ => unreachable!(),
                };
                let term = mk_eterm_apps(
                    ETerm::Const(ctor_id, Box::new([]), Box::new([])),
                    vec![a_ty.clone(), b_ty.clone(), a_t, b_t],
                );
                let ty = mk_eterm_apps(
                    ETerm::Const(and_id, Box::new([]), Box::new([])),
                    vec![a_ty, b_ty],
                );
                return Ok((term, ty, total_eff));
            }
        }
        if let (ETerm::Sort(Level::Succ(u)), ETerm::Sort(Level::Succ(v))) = (a_sort, b_sort) {
            if let Some((prod_id, prod_mk_id)) = self.find_prod_ctor() {
                let prod_decl = self.state.env.get(prod_id).unwrap();
                let lvls: Box<[Level]> = if prod_decl.level_params == 2 {
                    vec![(*u).clone(), (*v).clone()].into_boxed_slice()
                } else {
                    Box::new([])
                };
                let term = mk_eterm_apps(
                    ETerm::Const(prod_mk_id, lvls.clone(), Box::new([])),
                    vec![a_ty.clone(), b_ty.clone(), a_t, b_t],
                );
                let ty = mk_eterm_apps(
                    ETerm::Const(prod_id, lvls, Box::new([])),
                    vec![a_ty, b_ty],
                );
                return Ok((term, ty, total_eff));
            }
        }
        Err(ElabError::TypeMismatch(String::from(
            "cannot infer ⟨a, b⟩ without expected type (neither Prop DAnd nor Type Prod)",
        )))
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
    let m = elaborate_module_ext(module, seed_env, seed_root_id, None)?;
    let root_id = m.root_id.ok_or_else(|| {
        ElabError::MissingGoalRoot(String::from("module contains no theorem or definition root"))
    })?;
    Ok((m.state, root_id, m.decls))
}

/// `M5.3` elaboration: like [`elaborate_module`], plus `引` import seeding, `构`/`类`
/// structures with kernel-checked projections, and `例` instance registration.
/// Library modules may have no root (`root_id == None`).
pub fn elaborate_module_ext(
    module: &SModule,
    seed_env: Option<&Env>,
    seed_root_id: Option<ConstId>,
    imports: Option<&ImportSeed>,
) -> Result<ModuleElab, ElabError> {
    elaborate_module_ext_detailed(module, seed_env, seed_root_id, imports).map_err(|(e, _)| e)
}

/// Detailed version of [`elaborate_module_ext`] that also preserves the structured
/// `OmissionReport` (including `E-OPEN-LOCUS` `needs_guidance` on unresolved holes).
pub fn elaborate_module_ext_detailed(
    module: &SModule,
    seed_env: Option<&Env>,
    seed_root_id: Option<ConstId>,
    imports: Option<&ImportSeed>,
) -> Result<ModuleElab, (ElabError, OmissionReport)> {
    elaborate_module_ext_detailed_with_budget(module, seed_env, seed_root_id, imports, None)
}

/// Budget-configurable variant of [`elaborate_module_ext_detailed`].
pub fn elaborate_module_ext_detailed_with_budget(
    module: &SModule,
    seed_env: Option<&Env>,
    seed_root_id: Option<ConstId>,
    imports: Option<&ImportSeed>,
    budget_opt: Option<&KernelBudget>,
) -> Result<ModuleElab, (ElabError, OmissionReport)> {
    let base_budget = budget_opt.cloned().unwrap_or_default();
    let mut state = ElabState::new();
    state.budget = base_budget.clone();
    let mut decl_inputs: Vec<DeclInput> = Vec::new();
    let mut last_value_id: Option<ConstId> = None;
    let mut tc = TcRegistry::default();
    let mut report = OmissionReport::default();

    if let Some(env) = seed_env {
        // Seed vocabulary from caller-supplied goal bundle!
        seed_from_env(&mut state, env, &mut decl_inputs).map_err(|e| (e, report.clone()))?;
    }
    if let Some(seed) = imports {
        apply_import_seed(&mut state, seed, &mut decl_inputs).map_err(|e| (e, report.clone()))?;
        tc.merge(&seed.tc);
    }

    let mut initial_shadowed: BTreeSet<String> = state.name_to_id.keys().cloned().collect();
    initial_shadowed.extend(state.offers.keys().cloned());
    initial_shadowed.extend(state.readings.keys().cloned());
    let (expanded, expand_report) =
        expand_m53_decls(&module.decls, &initial_shadowed).map_err(|e| (e, report.clone()))?;
    report.merge(&expand_report);
    let last_decl = expanded.last().cloned();

    for decl in &expanded {
        state.budget = base_budget.clone();
        match decl {
            SDecl::Domain { .. } | SDecl::EndDomain => {}
            SDecl::Import { module: mname, .. } => {
                if imports.is_none() {
                    return Err((
                        ElabError::UnknownModule(format!(
                            "module '{}' imported outside compile_module_graph (no module map supplied)",
                            mname
                        )),
                        report,
                    ));
                }
                // Already seeded (topologically, taint-checked) by `module_graph`.
            }
            SDecl::Struct { .. } => {
                elab_struct_projections(&mut state, &mut decl_inputs, &mut tc, decl)
                    .map_err(|e| (e, report.clone()))?;
            }
            SDecl::Instance {
                name,
                params,
                inst_premises,
                ..
            } => {
                register_instance(&state, &mut tc, name, params.len(), inst_premises)
                    .map_err(|e| (e, report.clone()))?;
            }
            SDecl::Prelude => {
                install_prelude(&mut state, &mut decl_inputs).map_err(|e| (e, report.clone()))?;
            }
            SDecl::Offer {
                id,
                name,
                summary,
                has_lean_anchors,
            } => {
                if *has_lean_anchors {
                    return Err((
                        ElabError::OfferLeanAnchor(format!(
                            "offer '{}' attempted to declare lean_anchor",
                            name
                        )),
                        report,
                    ));
                }
                state
                    .env
                    .metadata
                    .register_offer(*id, name.clone(), summary.clone(), *has_lean_anchors)
                    .map_err(|e| (ElabError::from(e), report.clone()))?;
                state.offers.insert(name.clone(), (*id, summary.clone()));
            }
            SDecl::Reading { id, name, summary } => {
                state
                    .env
                    .metadata
                    .register_reading(*id, name.clone(), summary.clone());
                state.readings.insert(name.clone(), (*id, summary.clone()));
            }
            SDecl::Guitu {
                name,
                level_params,
                eff_params,
                declared_eff,
                params,
                ty,
                stub_desc,
                val_fallback,
            } => {
                let is_guitu_name = !name.is_empty()
                    && name.chars().all(|c| {
                        c.is_ascii_alphanumeric()
                            || c == '_'
                            || c == '.'
                            || matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ω')
                    });
                if !is_guitu_name {
                    return Err((
                        ElabError::TypeMismatch(format!(
                            "E-GUITU-MISSING: 归图 symbol '{}' must be ASCII/Greek/dotted",
                            name
                        )),
                        report,
                    ));
                }
                if let Some(desc) = stub_desc {
                    if desc.is_empty() {
                        return Err((
                            ElabError::TypeMismatch(format!(
                                "E-GUITU-UNANCHORED: 归图 '{}' requires non-empty 域桩 description",
                                name
                            )),
                            report,
                        ));
                    }
                }
                if state.name_to_id.contains_key(name) {
                    return Err((ElabError::DuplicateDecl(name.clone()), report));
                }
                let decl_id = state.alloc_id();
                let mut ectx =
                    ElabContext::new(&mut state, level_params.clone(), eff_params.clone());
                ectx.tc = core::mem::take(&mut tc);
                let decl_eff = match declared_eff {
                    Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
                    None => TaintEffect::clean_s1(),
                };
                decl_eff
                    .forbid_reading_u()
                    .map_err(|e| (ElabError::from(e), report.clone()))?;
                let mut p_ctx: Vec<LocalBinder> = Vec::new();
                let mut p_terms: Vec<(SBinder, ETerm, TaintEffect)> = Vec::new();
                for pb in params {
                    let dom_expr = pb.ty.as_ref().ok_or_else(|| {
                        (
                            ElabError::TypeMismatch(format!(
                                "parameter '{}' in 归图 '{}' requires a type",
                                pb.name, name
                            )),
                            report.clone(),
                        )
                    })?;
                    let (dom_t, _, dom_eff_inf) = ectx
                        .infer_sort(&mut p_ctx, dom_expr, 0)
                        .map_err(|e| (e, report.clone()))?;
                    if !dom_eff_inf.le_taint(&decl_eff) {
                        return Err((
                            ElabError::TaintDrop(String::from(
                                "归图 parameter domain taint exceeds declared effect",
                            )),
                            report,
                        ));
                    }
                    let dom_eff = match &pb.dom_eff {
                        Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
                        None => TaintEffect::clean_s1(),
                    };
                    dom_eff
                        .forbid_reading_u()
                        .map_err(|e| (ElabError::from(e), report.clone()))?;
                    p_ctx.push(LocalBinder {
                        name: pb.name.clone(),
                        role: pb.role,
                        ty: dom_t.clone(),
                        eff: dom_eff.clone(),
                        val: None,
                    });
                    p_terms.push((pb.clone(), dom_t, dom_eff));
                }
                let (ret_ty_et, _, ret_eff) = ectx
                    .infer_sort(&mut p_ctx, ty, 0)
                    .map_err(|e| (e, report.clone()))?;
                if !ret_eff.le_taint(&decl_eff) {
                    return Err((
                        ElabError::TaintDrop(String::from(
                            "归图 return type taint exceeds declared effect",
                        )),
                        report,
                    ));
                }
                let is_stub = stub_desc.is_some();
                let mut body_et = if is_stub {
                    let ret_wn = eterm_whnf(ectx.state, &p_ctx, &ret_ty_et, 0)
                        .map_err(|e| (e, report.clone()))?;
                    if let ETerm::Sort(Level::Succ(u)) = ret_wn {
                        ETerm::Sort(*u)
                    } else {
                        ETerm::prop()
                    }
                } else if let Some(vf) = val_fallback {
                    let (bt, be) = ectx
                        .check(&mut p_ctx, vf, &ret_ty_et, &decl_eff, 0)
                        .map_err(|e| (e, report.clone()))?;
                    if !be.le_taint(&decl_eff) {
                        return Err((
                            ElabError::TaintDrop(String::from(
                                "归图 body taint exceeds declared effect",
                            )),
                            report,
                        ));
                    }
                    bt
                } else {
                    ETerm::prop()
                };
                let mut full_ty_et = ret_ty_et;
                for (pb, dom_t, dom_eff) in p_terms.iter().rev() {
                    full_ty_et = ETerm::Pi {
                        role: pb.role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: TaintEffect::clean_s1(),
                        dom: Box::new(dom_t.clone()),
                        cod: Box::new(full_ty_et),
                    };
                    body_et = ETerm::Lam {
                        role: pb.role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: TaintEffect::clean_s1(),
                        dom: Box::new(dom_t.clone()),
                        body: Box::new(body_et),
                    };
                }
                let final_ty = ectx
                    .finalize_eterm(&full_ty_et)
                    .map_err(|e| (e, report.clone()))?;
                let final_val = ectx
                    .finalize_eterm(&body_et)
                    .map_err(|e| (e, report.clone()))?;
                report.preserved_count += 1 + params.len();
                if let Some(desc) = stub_desc {
                    let st = match decl_eff.stratum {
                        Stratum::S1 => "S1",
                        Stratum::S2 => "S2",
                        Stratum::S3 => "S3",
                        Stratum::U => "U",
                    };
                    report.guitu_stubs.push(GuituStubReport {
                        symbol: name.clone(),
                        summary: desc.clone(),
                        stratum: st,
                    });
                }
                report.recompute_total();
                tc = core::mem::take(&mut ectx.tc);
                let di = DeclInput::Def {
                    id: decl_id,
                    name: name.clone(),
                    level_params: level_params.len() as u32,
                    eff_params: eff_params.len() as u32,
                    declared_eff: decl_eff,
                    totality: Totality::Total,
                    ty: final_ty,
                    val: final_val,
                    transparent: !is_stub,
                    level_constraints: vec![],
                };
                let mut kbudget = state.budget.clone();
                state
                    .env
                    .add_decl(di.clone(), &mut kbudget)
                    .map_err(|e| (ElabError::from(e), report.clone()))?;
                state.budget = kbudget;
                decl_inputs.push(di);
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
                if last_decl.as_ref() == Some(decl) {
                    last_value_id = Some(decl_id);
                }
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
                    return Err((ElabError::DuplicateDecl(name.clone()), report));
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
                    Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
                    None => TaintEffect::clean_s1(),
                };
                decl_eff.forbid_reading_u().map_err(|e| (ElabError::from(e), report.clone()))?;

                // Elaborate parameter binders + inductive type signature
                let mut p_ctx: Vec<LocalBinder> = Vec::new();
                let mut p_terms: Vec<(SBinder, ETerm, TaintEffect)> = Vec::new();
                for pb in params {
                    let dom_expr = pb.ty.as_ref().ok_or_else(|| {
                        (
                            ElabError::TypeMismatch(format!(
                                "inductive parameter '{}' requires a type",
                                pb.name
                            )),
                            report.clone(),
                        )
                    })?;
                    let (dom_t, _, _) = ectx
                        .infer_sort(&mut p_ctx, dom_expr, 0)
                        .map_err(|e| (e, report.clone()))?;
                    let dom_eff = match &pb.dom_eff {
                        Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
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
                let (mut ind_ty_et, _, _) = ectx
                    .infer_sort(&mut p_ctx, ty, 0)
                    .map_err(|e| (e, report.clone()))?;
                for (pb, dom_t, dom_eff) in p_terms.iter().rev() {
                    ind_ty_et = ETerm::Pi {
                        role: pb.role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: TaintEffect::clean_s1(),
                        dom: Box::new(dom_t.clone()),
                        cod: Box::new(ind_ty_et),
                    };
                }
                let ind_ty = ectx.finalize_eterm(&ind_ty_et).map_err(|e| (e, report.clone()))?;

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
                            (
                                ElabError::TypeMismatch(format!(
                                    "constructor field '{}' requires a type",
                                    fb.name
                                )),
                                report.clone(),
                            )
                        })?;
                        let (dom_t, _, _) = infer_sort_with_self(
                            &mut ectx,
                            &mut c_ctx,
                            dom_expr,
                            Some((name, ind_id, &ind_ty_eterm, level_params.len() as u32, eff_params.len() as u32)),
                            0,
                        ).map_err(|e| (e, report.clone()))?;
                        let dom_eff = match &fb.dom_eff {
                            Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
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
                        ).map_err(|e| (e, report.clone()))?;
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

                    let cty = ectx.finalize_eterm(&cty_et).map_err(|e| (e, report.clone()))?;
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

                report.omitted_universe_params += ectx.omitted_universe_uses;
                report.omitted_implicit_binders += ectx.omitted_implicit_uses;
                report.recompute_total();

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
                state
                    .env
                    .add_decl(ind_input.clone(), &mut kbudget)
                    .map_err(|e| (ElabError::from(e), report.clone()))?;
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
                    return Err((
                        ElabError::PartialInLogical(format!(
                            "partial declaration '{}' cannot enter logical environment",
                            name
                        )),
                        report,
                    ));
                }
                // Allow overriding/defining the goal root if seed_root_id is supplied and name matches!
                let decl_id = if state.name_to_id.contains_key(name) {
                    return Err((ElabError::DuplicateDecl(name.clone()), report));
                } else if let Some(srid) = seed_root_id {
                    if seed_env.is_some() && last_decl.as_ref() == Some(decl) {
                        srid
                    } else {
                        state.alloc_id()
                    }
                } else {
                    state.alloc_id()
                };

                let mut ectx =
                    ElabContext::new(&mut state, level_params.clone(), eff_params.clone());
                ectx.tc = core::mem::take(&mut tc);
                let decl_eff = match declared_eff {
                    Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
                    None => TaintEffect::clean_s1(),
                };
                decl_eff
                    .forbid_reading_u()
                    .map_err(|e| (ElabError::from(e), report.clone()))?;

                // Build parameter telescope
                let mut p_ctx: Vec<LocalBinder> = Vec::new();
                let mut p_terms: Vec<(SBinder, ETerm, TaintEffect)> = Vec::new();
                for pb in params {
                    let dom_expr = pb.ty.as_ref().ok_or_else(|| {
                        (
                            ElabError::TypeMismatch(format!(
                                "parameter '{}' requires a type",
                                pb.name
                            )),
                            report.clone(),
                        )
                    })?;
                    let (dom_t, _, dom_eff_inf) = ectx
                        .infer_sort(&mut p_ctx, dom_expr, 0)
                        .map_err(|e| (e, report.clone()))?;
                    if !dom_eff_inf.le_taint(&decl_eff) {
                        return Err((
                            ElabError::TaintDrop(String::from(
                                "parameter domain taint exceeds declaration effect",
                            )),
                            report,
                        ));
                    }
                    let dom_eff = match &pb.dom_eff {
                        Some(se) => ectx.elab_eff(se).map_err(|e| (e, report.clone()))?,
                        None => TaintEffect::clean_s1(),
                    };
                    dom_eff
                        .forbid_reading_u()
                        .map_err(|e| (ElabError::from(e), report.clone()))?;
                    p_ctx.push(LocalBinder {
                        name: pb.name.clone(),
                        role: pb.role,
                        ty: dom_t.clone(),
                        eff: dom_eff.clone(),
                        val: None,
                    });
                    p_terms.push((pb.clone(), dom_t, dom_eff));
                }

                let (ret_ty_et, _, ret_eff) = ectx
                    .infer_sort(&mut p_ctx, ty, 0)
                    .map_err(|e| (e, report.clone()))?;
                if !ret_eff.le_taint(&decl_eff) {
                    return Err((
                        ElabError::TaintDrop(String::from(
                            "return type taint exceeds declaration effect",
                        )),
                        report,
                    ));
                }

                let (mut body_et, body_eff) = match ectx.check(&mut p_ctx, val, &ret_ty_et, &decl_eff, 0) {
                    Ok(v) => v,
                    Err(e) => {
                        let loci = if !ectx.open_loci.is_empty() {
                            core::mem::take(&mut ectx.open_loci)
                        } else {
                            ectx.collect_all_unsolved_holes()
                        };
                        if !loci.is_empty() {
                            report.needs_guidance.extend(loci);
                        }
                        return Err((e, report));
                    }
                };
                ectx.resolve_pending_instances()
                    .map_err(|e| (e, report.clone()))?;
                if !ectx.tc_pending.is_empty() {
                    return Err((
                        ElabError::InstanceNotFound(format!(
                            "unresolved 类 instance argument in '{}' (class parameters not determined)",
                            name
                        )),
                        report,
                    ));
                }
                if !body_eff.le_taint(&decl_eff) {
                    return Err((
                        ElabError::TaintDrop(String::from(
                            "body taint exceeds declaration effect",
                        )),
                        report,
                    ));
                }

                // Wrap parameter binders around both type and body
                let mut full_ty_et = ret_ty_et;
                let mut cap_acc = body_eff;
                for (pb, dom_t, dom_eff) in p_terms.iter().rev() {
                    let outer_cap = ectx.compute_outer_capture(&[], &body_et).unwrap_or_else(|_| TaintEffect::clean_s1());
                    let _ = outer_cap;
                    let lat = cap_acc
                        .join(dom_eff)
                        .map_err(|e| (ElabError::from(e), report.clone()))?;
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
                        let outer_cap = ectx
                            .compute_outer_capture(outer_ctx, &rebuilt_body)
                            .map_err(|e| (e, report.clone()))?;
                        let (_, b_eff) = {
                            let mut tmp_ctx = p_ctx[..=idx].to_vec();
                            ectx.infer_eterm_type(&mut tmp_ctx, &rebuilt_body, 0)
                                .map_err(|e| (e, report.clone()))?
                        };
                        let cap = outer_cap
                            .join(&b_eff)
                            .and_then(|x| x.join(&decl_eff))
                            .map_err(|e| (ElabError::from(e), report.clone()))?;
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

                let body_loci = ectx.collect_open_loci(&body_et_fixed);
                if !body_loci.is_empty() {
                    let msg = format!(
                        "E-OPEN-LOCUS: unresolved hole `{}` expects `{}`",
                        body_loci[0].locus, body_loci[0].expected_type
                    );
                    report.needs_guidance.extend(body_loci);
                    return Err((ElabError::TacticFailed(msg), report));
                }

                let final_ty = ectx
                    .finalize_eterm(&full_ty_et_fixed)
                    .map_err(|e| (e, report.clone()))?;
                let final_val = ectx
                    .finalize_eterm(&body_et_fixed)
                    .map_err(|e| (e, report.clone()))?;
                report.omitted_universe_params += ectx.omitted_universe_uses;
                report.omitted_implicit_binders += ectx.omitted_implicit_uses;
                report.recompute_total();
                tc = core::mem::take(&mut ectx.tc);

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
                state
                    .env
                    .add_decl(decl_input.clone(), &mut kbudget)
                    .map_err(|e| (ElabError::from(e), report.clone()))?;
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

    report.recompute_total();
    Ok(ModuleElab {
        state,
        root_id: last_value_id,
        decls: decl_inputs,
        tc,
        omission_report: report,
    })
}

/// Desugar `域`/`境` contextual domains, implicit `其` carriers, `构`/`类` -> `Inductive` +
/// projection marker, and `例` -> `Def` + registration marker, plus auto-generalize free
/// universe identifiers in headers/binders and count omission metrics.
fn expand_m53_decls(
    decls: &[SDecl],
    initial_shadowed: &BTreeSet<String>,
) -> Result<(Vec<SDecl>, OmissionReport), ElabError> {
    let mut out = Vec::with_capacity(decls.len());
    let mut active_domains: Vec<SBinder> = Vec::new();
    let mut active_lps: Vec<String> = Vec::new();
    let mut shadowed: BTreeSet<String> = initial_shadowed.clone();
    let mut report = OmissionReport::default();
    expand_m53_into(
        decls,
        &mut active_domains,
        &mut active_lps,
        &mut shadowed,
        &mut out,
        &mut report,
    )?;
    report.recompute_total();
    Ok((out, report))
}

fn collect_free_slevel_params_in_level(sl: &SLevel, bound: &[String], out: &mut Vec<String>) {
    match sl {
        SLevel::Param(p) => {
            if !bound.contains(p) && !out.contains(p) {
                out.push(p.clone());
            }
        }
        SLevel::Succ(inner) => collect_free_slevel_params_in_level(inner, bound, out),
        SLevel::Max(a, b) | SLevel::IMax(a, b) => {
            collect_free_slevel_params_in_level(a, bound, out);
            collect_free_slevel_params_in_level(b, bound, out);
        }
        SLevel::Zero | SLevel::Num(_) => {}
    }
}

fn collect_free_slevel_params_in_expr(e: &SExpr, bound: &[String], out: &mut Vec<String>) {
    match e {
        SExpr::Sort(sl) => collect_free_slevel_params_in_level(sl, bound, out),
        SExpr::Ident { levels, .. } => {
            if let Some(ls) = levels {
                for l in ls {
                    collect_free_slevel_params_in_level(l, bound, out);
                }
            }
        }
        SExpr::NatLit(_) | SExpr::Hole(_) | SExpr::By(_) => {}
        SExpr::AnonCtor(items) => {
            for it in items {
                collect_free_slevel_params_in_expr(it, bound, out);
            }
        }
        SExpr::Pi { binder, cod, .. } => {
            if let Some(t) = &binder.ty {
                collect_free_slevel_params_in_expr(t, bound, out);
            }
            collect_free_slevel_params_in_expr(cod, bound, out);
        }
        SExpr::Lam { binder, body, .. } => {
            if let Some(t) = &binder.ty {
                collect_free_slevel_params_in_expr(t, bound, out);
            }
            collect_free_slevel_params_in_expr(body, bound, out);
        }
        SExpr::Let { ty, val, body, .. } => {
            if let Some(t) = ty {
                collect_free_slevel_params_in_expr(t, bound, out);
            }
            collect_free_slevel_params_in_expr(val, bound, out);
            collect_free_slevel_params_in_expr(body, bound, out);
        }
        SExpr::App(a, b)
        | SExpr::Eq(a, b)
        | SExpr::And(a, b)
        | SExpr::Or(a, b)
        | SExpr::Iff(a, b)
        | SExpr::Asc(a, b) => {
            collect_free_slevel_params_in_expr(a, bound, out);
            collect_free_slevel_params_in_expr(b, bound, out);
        }
        SExpr::Not(a) | SExpr::Proj(a, _) => collect_free_slevel_params_in_expr(a, bound, out),
        SExpr::UnifyCheck { lhs, rhs, body } => {
            collect_free_slevel_params_in_expr(lhs, bound, out);
            collect_free_slevel_params_in_expr(rhs, bound, out);
            collect_free_slevel_params_in_expr(body, bound, out);
        }
    }
}

fn collect_free_slevel_params_from_parts(
    bound: &[String],
    params: &[SBinder],
    extra_exprs: &[&SExpr],
    fields: Option<&[SBinder]>,
    ctors: Option<&[SCtor]>,
) -> Vec<String> {
    let mut out = Vec::new();
    for p in params {
        if let Some(t) = &p.ty {
            collect_free_slevel_params_in_expr(t, bound, &mut out);
        }
    }
    for e in extra_exprs {
        collect_free_slevel_params_in_expr(e, bound, &mut out);
    }
    if let Some(fs) = fields {
        for f in fs {
            if let Some(t) = &f.ty {
                collect_free_slevel_params_in_expr(t, bound, &mut out);
            }
        }
    }
    if let Some(cs) = ctors {
        for c in cs {
            for f in &c.fields {
                if let Some(t) = &f.ty {
                    collect_free_slevel_params_in_expr(t, bound, &mut out);
                }
            }
            if let Some(r) = &c.ret {
                collect_free_slevel_params_in_expr(r, bound, &mut out);
            }
        }
    }
    out
}

fn format_eterm_brief(env: &Env, ctx: &[LocalBinder], t: &ETerm, depth: usize) -> String {
    if depth > 6 {
        return String::from("...");
    }
    match t {
        ETerm::Sort(Level::Zero) => String::from("Prop"),
        ETerm::Sort(Level::Succ(l)) if matches!(**l, Level::Zero) => String::from("Type"),
        ETerm::Sort(_) => String::from("Sort _"),
        ETerm::Var(i) => ctx
            .len()
            .checked_sub(1 + *i as usize)
            .and_then(|idx| ctx.get(idx))
            .map(|b| b.name.clone())
            .unwrap_or_else(|| format!("v{}", i)),
        ETerm::Const(cid, ..) => env
            .get(*cid)
            .map(|d| d.name.clone())
            .unwrap_or_else(|| format!("#{}", cid)),
        ETerm::Meta(id, _) => format!("?m{}", id),
        ETerm::App(f, a) => format!(
            "({} {})",
            format_eterm_brief(env, ctx, f, depth + 1),
            format_eterm_brief(env, ctx, a, depth + 1)
        ),
        ETerm::Pi { dom, cod, .. } => format!(
            "{} -> {}",
            format_eterm_brief(env, ctx, dom, depth + 1),
            format_eterm_brief(env, ctx, cod, depth + 1)
        ),
        ETerm::Lam { dom, body, .. } => format!(
            "fun (_ : {}) => {}",
            format_eterm_brief(env, ctx, dom, depth + 1),
            format_eterm_brief(env, ctx, body, depth + 1)
        ),
        ETerm::Let { val, body, .. } => format!(
            "let _ := {}; {}",
            format_eterm_brief(env, ctx, val, depth + 1),
            format_eterm_brief(env, ctx, body, depth + 1)
        ),
    }
}

fn expand_m53_into(
    decls: &[SDecl],
    active_domains: &mut Vec<SBinder>,
    active_lps: &mut Vec<String>,
    shadowed: &mut BTreeSet<String>,
    out: &mut Vec<SDecl>,
    report: &mut OmissionReport,
) -> Result<(), ElabError> {
    let shadow_name = |active: &mut Vec<SBinder>, shad: &mut BTreeSet<String>, n: &str| {
        active.retain(|b| b.name != n);
        shad.insert(String::from(n));
    };

    for d in decls {
        match d {
            SDecl::Prelude => {
                for &alias in &[
                    "DBool", "Bool", "DBool.bfalse", "bfalse", "DBool.btrue", "btrue",
                    "DBool.rec", "DNat", "Nat", "DNat.zero", "zero", "DNat.succ", "succ",
                    "DNat.rec", "dadd", "bnot", "band", "DEq", "Eq", "DEq.refl", "refl",
                    "DEq.rec", "DFalse", "False", "DFalse.rec", "DTrue", "True",
                    "DTrue.intro", "trivial", "DTrue.rec", "DAnd", "And", "DAnd.conj", "conj",
                    "DAnd.rec", "DOr", "Or", "DOr.inl", "inl", "DOr.inr", "inr", "DOr.rec",
                    "dnot", "Not", "然否", "否", "然否.否", "然", "然否.然", "然否.归",
                    "数", "零", "数.零", "继", "数.继", "数.归", "加", "反", "兼",
                    "同", "自同", "同.自同", "同.归", "悖", "悖.归", "固", "固然",
                    "固.证", "固.归", "并", "并证", "并.证", "并.归", "择", "左择",
                    "择.左", "右择", "择.右", "择.归", "否命",
                ] {
                    shadow_name(active_domains, shadowed, alias);
                }
                out.push(d.clone());
            }
            SDecl::Domain { level_params, binders, body } => {
                let saved_state = if body.is_some() {
                    Some((active_domains.clone(), active_lps.clone()))
                } else {
                    None
                };
                for lp in level_params {
                    if !active_lps.contains(lp) {
                        active_lps.push(lp.clone());
                    }
                }
                let auto_dlps = if level_params.is_empty() {
                    collect_free_slevel_params_from_parts(
                        active_lps,
                        binders,
                        &[],
                        None,
                        None,
                    )
                } else {
                    Vec::new()
                };
                report.preserved_count += level_params.len();
                report.omitted_universe_params += auto_dlps.len();
                for lp in auto_dlps {
                    if !active_lps.contains(&lp) {
                        active_lps.push(lp);
                    }
                }
                for b in binders {
                    if shadowed.contains(&b.name) {
                        continue;
                    }
                    if let Some(entry) = active_domains.iter_mut().find(|db| db.name == b.name) {
                        *entry = b.clone();
                    } else {
                        active_domains.push(b.clone());
                    }
                }
                if let Some(inner) = body {
                    expand_m53_into(inner, active_domains, active_lps, shadowed, out, report)?;
                    let (mut restored_doms, restored_lps) = saved_state.unwrap();
                    restored_doms.retain(|b| !shadowed.contains(&b.name));
                    *active_domains = restored_doms;
                    *active_lps = restored_lps;
                }
            }
            SDecl::EndDomain => {
                active_domains.clear();
                active_lps.clear();
            }
            SDecl::Offer { name, .. } | SDecl::Reading { name, .. } => {
                shadow_name(active_domains, shadowed, name);
                out.push(d.clone());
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
                let dom_prefix = collect_decl_domain_prefix(
                    active_domains,
                    shadowed,
                    Some(name.as_str()),
                    params,
                    &[ty],
                    None,
                    Some(ctors),
                );
                let mut combined_lps = collect_decl_domain_lps(
                    active_lps,
                    level_params,
                    &dom_prefix,
                    params,
                    &[ty],
                    None,
                    Some(ctors),
                );
                let auto_lps = if level_params.is_empty() {
                    collect_free_slevel_params_from_parts(
                        &combined_lps,
                        params,
                        &[ty],
                        None,
                        Some(ctors),
                    )
                } else {
                    Vec::new()
                };
                report.preserved_count +=
                    1 + level_params.len() + params.iter().filter(|b| b.kind == BinderKind::Explicit).count();
                report.omitted_universe_params += auto_lps.len();
                report.scope_binders += dom_prefix.len();
                combined_lps.extend(auto_lps);
                let mut new_params = dom_prefix;
                new_params.extend(params.iter().cloned());
                out.push(SDecl::Inductive {
                    name: name.clone(),
                    level_params: combined_lps,
                    eff_params: eff_params.clone(),
                    declared_eff: declared_eff.clone(),
                    params: new_params,
                    ty: ty.clone(),
                    ctors: ctors.clone(),
                });
                shadow_name(active_domains, shadowed, name);
                for c in ctors {
                    if !c.name.contains('.') {
                        shadow_name(active_domains, shadowed, &c.name);
                        let full = format!("{}.{}", name, c.name);
                        shadow_name(active_domains, shadowed, &full);
                    } else {
                        shadow_name(active_domains, shadowed, &c.name);
                    }
                }
            }
            SDecl::Struct {
                name,
                level_params,
                eff_params,
                declared_eff,
                params,
                ty,
                fields,
                is_class,
            } => {
                if !eff_params.is_empty() {
                    return Err(ElabError::TypeMismatch(format!(
                        "structure/class '{}' with effect parameters is outside M5.3",
                        name
                    )));
                }
                for (i, f) in fields.iter().enumerate() {
                    if let Some(ft) = &f.ty {
                        for prev in &fields[..i] {
                            if sexpr_mentions(ft, &prev.name) {
                                return Err(ElabError::TypeMismatch(format!(
                                    "dependent field '{}' of '{}' mentions earlier field '{}' (outside M5.3)",
                                    f.name, name, prev.name
                                )));
                            }
                        }
                    }
                }
                let explicit_names: BTreeSet<String> =
                    params.iter().map(|b| b.name.clone()).collect();
                let qi_shadowed = explicit_names.contains("其")
                    || active_domains.iter().any(|b| b.name == "其")
                    || shadowed.contains("其")
                    || name == "其";
                let mut qi_bound = explicit_names;
                qi_bound.insert(name.clone());
                let needs_qi = !qi_shadowed
                    && fields.iter().any(|f| {
                        f.ty.as_ref()
                            .is_some_and(|t| sexpr_mentions_free(t, "其", &qi_bound))
                    });

                let extra: Vec<&SExpr> = ty.iter().collect();
                let dom_prefix = collect_decl_domain_prefix(
                    active_domains,
                    shadowed,
                    Some(name.as_str()),
                    params,
                    &extra,
                    Some(fields),
                    None,
                );
                let mut combined_lps = collect_decl_domain_lps(
                    active_lps,
                    level_params,
                    &dom_prefix,
                    params,
                    &extra,
                    Some(fields),
                    None,
                );
                let auto_lps = if level_params.is_empty() {
                    collect_free_slevel_params_from_parts(
                        &combined_lps,
                        params,
                        &extra,
                        Some(fields),
                        None,
                    )
                } else {
                    Vec::new()
                };
                report.preserved_count +=
                    1 + level_params.len() + params.iter().filter(|b| b.kind == BinderKind::Explicit).count();
                report.omitted_universe_params += auto_lps.len();
                report.scope_binders += dom_prefix.len();
                combined_lps.extend(auto_lps);
                let mut new_params = Vec::new();
                if needs_qi {
                    new_params.push(SBinder {
                        name: String::from("其"),
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Value,
                        dom_eff: None,
                        ty: Some(SExpr::Sort(SLevel::Num(1))),
                    });
                }
                new_params.extend(dom_prefix);
                new_params.extend(params.iter().cloned());

                out.push(SDecl::Inductive {
                    name: name.clone(),
                    level_params: combined_lps.clone(),
                    eff_params: eff_params.clone(),
                    declared_eff: declared_eff.clone(),
                    params: new_params.clone(),
                    ty: ty.clone().unwrap_or(SExpr::Sort(SLevel::Num(1))),
                    ctors: vec![SCtor {
                        name: String::from("mk"),
                        fields: fields.clone(),
                        ret: None,
                    }],
                });
                out.push(SDecl::Struct {
                    name: name.clone(),
                    level_params: combined_lps,
                    eff_params: eff_params.clone(),
                    declared_eff: declared_eff.clone(),
                    params: new_params,
                    ty: ty.clone(),
                    fields: fields.clone(),
                    is_class: *is_class,
                });
                shadow_name(active_domains, shadowed, name);
                shadow_name(active_domains, shadowed, "mk");
                let mk_full = format!("{}.mk", name);
                shadow_name(active_domains, shadowed, &mk_full);
                for f in fields {
                    let pfull = format!("{}.{}", name, f.name);
                    shadow_name(active_domains, shadowed, &pfull);
                }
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
                let dom_prefix = collect_decl_domain_prefix(
                    active_domains,
                    shadowed,
                    None,
                    params,
                    &[ty, val],
                    None,
                    None,
                );
                let mut combined_lps = collect_decl_domain_lps(
                    active_lps,
                    level_params,
                    &dom_prefix,
                    params,
                    &[ty, val],
                    None,
                    None,
                );
                let auto_lps = if level_params.is_empty() {
                    collect_free_slevel_params_from_parts(
                        &combined_lps,
                        params,
                        &[ty],
                        None,
                        None,
                    )
                } else {
                    Vec::new()
                };
                report.preserved_count +=
                    1 + level_params.len() + params.iter().filter(|b| b.kind == BinderKind::Explicit).count();
                report.omitted_universe_params += auto_lps.len();
                report.scope_binders += dom_prefix.len();
                combined_lps.extend(auto_lps);
                let mut new_params = dom_prefix;
                new_params.extend(params.iter().cloned());
                out.push(SDecl::Def {
                    name: name.clone(),
                    level_params: combined_lps,
                    eff_params: eff_params.clone(),
                    declared_eff: declared_eff.clone(),
                    totality: *totality,
                    transparent: *transparent,
                    params: new_params,
                    ty: ty.clone(),
                    val: val.clone(),
                    is_thm: *is_thm,
                });
                shadow_name(active_domains, shadowed, name);
            }
            SDecl::Instance {
                name,
                level_params,
                declared_eff,
                params,
                inst_premises,
                ty,
                val,
            } => {
                let dom_prefix = collect_decl_domain_prefix(
                    active_domains,
                    shadowed,
                    None,
                    params,
                    &[ty, val],
                    None,
                    None,
                );
                let mut combined_lps = collect_decl_domain_lps(
                    active_lps,
                    level_params,
                    &dom_prefix,
                    params,
                    &[ty, val],
                    None,
                    None,
                );
                let auto_lps = if level_params.is_empty() {
                    collect_free_slevel_params_from_parts(
                        &combined_lps,
                        params,
                        &[ty],
                        None,
                        None,
                    )
                } else {
                    Vec::new()
                };
                report.preserved_count +=
                    1 + level_params.len() + params.iter().filter(|b| b.kind == BinderKind::Explicit).count();
                report.omitted_universe_params += auto_lps.len();
                report.scope_binders += dom_prefix.len();
                combined_lps.extend(auto_lps);
                let dom_len = dom_prefix.len();
                let mut new_params = dom_prefix;
                new_params.extend(params.iter().cloned());
                let mut new_inst_premises = vec![false; dom_len];
                new_inst_premises.extend(inst_premises.iter().copied());
                out.push(SDecl::Def {
                    name: name.clone(),
                    level_params: combined_lps.clone(),
                    eff_params: Vec::new(),
                    declared_eff: declared_eff.clone(),
                    totality: Totality::Total,
                    transparent: true,
                    params: new_params.clone(),
                    ty: ty.clone(),
                    val: val.clone(),
                    is_thm: false,
                });
                out.push(SDecl::Instance {
                    name: name.clone(),
                    level_params: combined_lps,
                    declared_eff: declared_eff.clone(),
                    params: new_params,
                    inst_premises: new_inst_premises,
                    ty: ty.clone(),
                    val: val.clone(),
                });
                shadow_name(active_domains, shadowed, name);
            }
            SDecl::Guitu { name, .. } => {
                shadow_name(active_domains, shadowed, name);
                out.push(d.clone());
            }
            _ => out.push(d.clone()),
        }
    }
    Ok(())
}

fn slevel_mentions(sl: &SLevel, lp: &str) -> bool {
    match sl {
        SLevel::Param(p) => p == lp,
        SLevel::Succ(inner) => slevel_mentions(inner, lp),
        SLevel::Max(a, b) | SLevel::IMax(a, b) => {
            slevel_mentions(a, lp) || slevel_mentions(b, lp)
        }
        SLevel::Zero | SLevel::Num(_) => false,
    }
}

fn sexpr_mentions_level(e: &SExpr, lp: &str) -> bool {
    match e {
        SExpr::Sort(sl) => slevel_mentions(sl, lp),
        SExpr::Ident { levels, .. } => levels
            .as_ref()
            .is_some_and(|ls| ls.iter().any(|l| slevel_mentions(l, lp))),
        SExpr::NatLit(_) | SExpr::Hole(_) => false,
        SExpr::AnonCtor(items) => items.iter().any(|it| sexpr_mentions_level(it, lp)),
        SExpr::By(tacs) => tactics_mentions_level(tacs, lp),
        SExpr::Pi { binder, cod, .. } => {
            binder
                .ty
                .as_ref()
                .is_some_and(|t| sexpr_mentions_level(t, lp))
                || sexpr_mentions_level(cod, lp)
        }
        SExpr::Lam { binder, body, .. } => {
            binder
                .ty
                .as_ref()
                .is_some_and(|t| sexpr_mentions_level(t, lp))
                || sexpr_mentions_level(body, lp)
        }
        SExpr::Let { ty, val, body, .. } => {
            ty.as_ref().is_some_and(|t| sexpr_mentions_level(t, lp))
                || sexpr_mentions_level(val, lp)
                || sexpr_mentions_level(body, lp)
        }
        SExpr::App(a, b)
        | SExpr::Eq(a, b)
        | SExpr::And(a, b)
        | SExpr::Or(a, b)
        | SExpr::Iff(a, b)
        | SExpr::Asc(a, b) => sexpr_mentions_level(a, lp) || sexpr_mentions_level(b, lp),
        SExpr::Not(a) | SExpr::Proj(a, _) => sexpr_mentions_level(a, lp),
        SExpr::UnifyCheck { lhs, rhs, body } => {
            sexpr_mentions_level(lhs, lp)
                || sexpr_mentions_level(rhs, lp)
                || sexpr_mentions_level(body, lp)
        }
    }
}

fn tactics_mentions_level(tacs: &[STactic], lp: &str) -> bool {
    tacs.iter().any(|t| match t {
        STactic::Apply(e)
        | STactic::Exact(e)
        | STactic::Cases(e)
        | STactic::Induction(e)
        | STactic::Rewrite { eq: e, .. }
        | STactic::Rcases { scrut: e, .. } => sexpr_mentions_level(e, lp),
        STactic::Unify(a, b) => sexpr_mentions_level(a, lp) || sexpr_mentions_level(b, lp),
        STactic::Simp(es)
        | STactic::Constructor(es)
        | STactic::Forward { lemmas: es, .. } => es.iter().any(|e| sexpr_mentions_level(e, lp)),
        STactic::Have { ty, proof, .. } => {
            sexpr_mentions_level(ty, lp)
                || proof.as_ref().is_some_and(|p| sexpr_mentions_level(p, lp))
        }
        STactic::Calc(steps) => steps
            .iter()
            .any(|(a, b)| sexpr_mentions_level(a, lp) || sexpr_mentions_level(b, lp)),
        STactic::Contradict(Some(e)) => sexpr_mentions_level(e, lp),
        _ => false,
    })
}

fn collect_decl_domain_lps(
    active_lps: &[String],
    own_lps: &[String],
    dom_prefix: &[SBinder],
    params: &[SBinder],
    extra_exprs: &[&SExpr],
    fields: Option<&[SBinder]>,
    ctors: Option<&[SCtor]>,
) -> Vec<String> {
    if active_lps.is_empty() {
        return own_lps.to_vec();
    }
    let mut out = Vec::new();
    for lp in active_lps {
        let used = own_lps.contains(lp)
            || dom_prefix
                .iter()
                .any(|b| b.ty.as_ref().is_some_and(|t| sexpr_mentions_level(t, lp)))
            || params
                .iter()
                .any(|b| b.ty.as_ref().is_some_and(|t| sexpr_mentions_level(t, lp)))
            || extra_exprs.iter().any(|e| sexpr_mentions_level(e, lp))
            || fields.is_some_and(|fs| {
                fs.iter()
                    .any(|f| f.ty.as_ref().is_some_and(|t| sexpr_mentions_level(t, lp)))
            })
            || ctors.is_some_and(|cs| {
                cs.iter().any(|c| {
                    c.fields
                        .iter()
                        .any(|f| f.ty.as_ref().is_some_and(|t| sexpr_mentions_level(t, lp)))
                        || c.ret.as_ref().is_some_and(|r| sexpr_mentions_level(r, lp))
                })
            });
        if used {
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

fn collect_decl_domain_prefix(
    active_domains: &[SBinder],
    shadowed: &BTreeSet<String>,
    self_name: Option<&str>,
    params: &[SBinder],
    extra_exprs: &[&SExpr],
    fields: Option<&[SBinder]>,
    ctors: Option<&[SCtor]>,
) -> Vec<SBinder> {
    if active_domains.is_empty() {
        return Vec::new();
    }
    let explicit_names: BTreeSet<String> = params.iter().map(|b| b.name.clone()).collect();
    let n = active_domains.len();
    let mut needed = vec![false; n];

    for (i, db) in active_domains.iter().enumerate() {
        let dname = &db.name;
        if shadowed.contains(dname)
            || explicit_names.contains(dname)
            || self_name == Some(dname.as_str())
        {
            continue;
        }
        let mut pbound = BTreeSet::new();
        if let Some(sn) = self_name {
            pbound.insert(String::from(sn));
        }
        let mut hit = false;
        for pb in params {
            if pb
                .ty
                .as_ref()
                .is_some_and(|t| sexpr_mentions_free(t, dname, &pbound))
            {
                hit = true;
                break;
            }
            pbound.insert(pb.name.clone());
        }
        if !hit {
            for e in extra_exprs {
                if sexpr_mentions_free(e, dname, &pbound) {
                    hit = true;
                    break;
                }
            }
        }
        if !hit {
            if let Some(fs) = fields {
                for f in fs {
                    if f.ty
                        .as_ref()
                        .is_some_and(|t| sexpr_mentions_free(t, dname, &pbound))
                    {
                        hit = true;
                        break;
                    }
                }
            }
        }
        if !hit {
            if let Some(cs) = ctors {
                for c in cs {
                    let mut cbound = pbound.clone();
                    for f in &c.fields {
                        if f.ty
                            .as_ref()
                            .is_some_and(|t| sexpr_mentions_free(t, dname, &cbound))
                        {
                            hit = true;
                            break;
                        }
                        cbound.insert(f.name.clone());
                    }
                    if !hit
                        && c.ret
                            .as_ref()
                            .is_some_and(|r| sexpr_mentions_free(r, dname, &cbound))
                    {
                        hit = true;
                    }
                    if hit {
                        break;
                    }
                }
            }
        }
        needed[i] = hit;
    }

    let empty = BTreeSet::new();
    for i in (0..n).rev() {
        if !needed[i] {
            continue;
        }
        for j in 0..i {
            if needed[j] {
                continue;
            }
            let dname_j = &active_domains[j].name;
            if shadowed.contains(dname_j)
                || explicit_names.contains(dname_j)
                || self_name == Some(dname_j.as_str())
            {
                continue;
            }
            if active_domains[i]
                .ty
                .as_ref()
                .is_some_and(|t| sexpr_mentions_free(t, dname_j, &empty))
            {
                needed[j] = true;
            }
        }
    }

    let mut prefix = Vec::new();
    for (i, db) in active_domains.iter().enumerate() {
        if needed[i] {
            prefix.push(db.clone());
        }
    }
    prefix
}

fn sexpr_mentions_free(e: &SExpr, target: &str, bound: &BTreeSet<String>) -> bool {
    if bound.contains(target) {
        return false;
    }
    match e {
        SExpr::Ident { name, .. } => {
            name == target
                || name
                    .split('.')
                    .next()
                    .is_some_and(|head| head == target)
        }
        SExpr::Proj(a, _) => sexpr_mentions_free(a, target, bound),
        SExpr::Sort(_) | SExpr::NatLit(_) | SExpr::Hole(_) => false,
        SExpr::AnonCtor(items) => items.iter().any(|it| sexpr_mentions_free(it, target, bound)),
        SExpr::By(tacs) => tactics_mentions_free(tacs, target, bound),
        SExpr::Pi { binder, cod, .. } => {
            binder
                .ty
                .as_ref()
                .is_some_and(|t| sexpr_mentions_free(t, target, bound))
                || (binder.name != target && sexpr_mentions_free(cod, target, bound))
        }
        SExpr::Lam { binder, body, .. } => {
            binder
                .ty
                .as_ref()
                .is_some_and(|t| sexpr_mentions_free(t, target, bound))
                || (binder.name != target && sexpr_mentions_free(body, target, bound))
        }
        SExpr::Let {
            name: n,
            ty,
            val,
            body,
        } => {
            ty.as_ref()
                .is_some_and(|t| sexpr_mentions_free(t, target, bound))
                || sexpr_mentions_free(val, target, bound)
                || (n != target && sexpr_mentions_free(body, target, bound))
        }
        SExpr::App(a, b)
        | SExpr::Eq(a, b)
        | SExpr::And(a, b)
        | SExpr::Or(a, b)
        | SExpr::Iff(a, b)
        | SExpr::Asc(a, b) => {
            sexpr_mentions_free(a, target, bound) || sexpr_mentions_free(b, target, bound)
        }
        SExpr::Not(a) => sexpr_mentions_free(a, target, bound),
        SExpr::UnifyCheck { lhs, rhs, body } => {
            sexpr_mentions_free(lhs, target, bound)
                || sexpr_mentions_free(rhs, target, bound)
                || sexpr_mentions_free(body, target, bound)
        }
    }
}

fn tactics_mentions_free(tacs: &[STactic], target: &str, bound: &BTreeSet<String>) -> bool {
    let mut local_bound = bound.clone();
    for t in tacs {
        if local_bound.contains(target) {
            return false;
        }
        match t {
            STactic::Intro(ns) => {
                for (n, _) in ns {
                    local_bound.insert(n.clone());
                }
            }
            STactic::Apply(e)
            | STactic::Exact(e)
            | STactic::Cases(e)
            | STactic::Induction(e)
            | STactic::Rewrite { eq: e, .. } => {
                if sexpr_mentions_free(e, target, &local_bound) {
                    return true;
                }
            }
            STactic::Unify(a, b) => {
                if sexpr_mentions_free(a, target, &local_bound)
                    || sexpr_mentions_free(b, target, &local_bound)
                {
                    return true;
                }
            }
            STactic::Simp(es) => {
                if es
                    .iter()
                    .any(|e| sexpr_mentions_free(e, target, &local_bound))
                {
                    return true;
                }
            }
            STactic::Have { name, ty, proof } => {
                if sexpr_mentions_free(ty, target, &local_bound)
                    || proof
                        .as_ref()
                        .is_some_and(|p| sexpr_mentions_free(p, target, &local_bound))
                {
                    return true;
                }
                local_bound.insert(name.clone());
            }
            STactic::Calc(steps) => {
                if steps.iter().any(|(a, b)| {
                    sexpr_mentions_free(a, target, &local_bound)
                        || sexpr_mentions_free(b, target, &local_bound)
                }) {
                    return true;
                }
            }
            STactic::Rcases { scrut, pat } => {
                if sexpr_mentions_free(scrut, target, &local_bound) {
                    return true;
                }
                if let Some(p) = pat {
                    collect_rcases_pat_names(p, &mut local_bound);
                }
            }
            STactic::Constructor(es) | STactic::Forward { lemmas: es, .. } => {
                if es
                    .iter()
                    .any(|e| sexpr_mentions_free(e, target, &local_bound))
                {
                    return true;
                }
            }
            STactic::Contradict(Some(e)) => {
                if sexpr_mentions_free(e, target, &local_bound) {
                    return true;
                }
            }
            STactic::Rfl | STactic::Decide | STactic::Smt | STactic::Contradict(None) => {}
        }
    }
    false
}

fn collect_rcases_pat_names(pat: &crate::ast::RcasesPat, out: &mut BTreeSet<String>) {
    match pat {
        crate::ast::RcasesPat::Name(n) => {
            if n != "_" {
                out.insert(n.clone());
            }
        }
        crate::ast::RcasesPat::Tuple(items) | crate::ast::RcasesPat::Alts(items) => {
            for item in items {
                collect_rcases_pat_names(item, out);
            }
        }
    }
}

fn sexpr_mentions(e: &SExpr, name: &str) -> bool {
    match e {
        SExpr::Ident { name: n, .. } => {
            n == name || n.split('.').next().is_some_and(|head| head == name)
        }
        SExpr::Proj(a, _) => sexpr_mentions(a, name),
        SExpr::Sort(_) | SExpr::NatLit(_) | SExpr::Hole(_) | SExpr::By(_) => false,
        SExpr::AnonCtor(items) => items.iter().any(|it| sexpr_mentions(it, name)),
        SExpr::Pi { binder, cod, .. } => {
            binder.ty.as_ref().is_some_and(|t| sexpr_mentions(t, name))
                || (binder.name != name && sexpr_mentions(cod, name))
        }
        SExpr::Lam { binder, body, .. } => {
            binder.ty.as_ref().is_some_and(|t| sexpr_mentions(t, name))
                || (binder.name != name && sexpr_mentions(body, name))
        }
        SExpr::Let {
            name: n,
            ty,
            val,
            body,
        } => {
            ty.as_ref().is_some_and(|t| sexpr_mentions(t, name))
                || sexpr_mentions(val, name)
                || (n != name && sexpr_mentions(body, name))
        }
        SExpr::App(a, b)
        | SExpr::Eq(a, b)
        | SExpr::And(a, b)
        | SExpr::Or(a, b)
        | SExpr::Iff(a, b)
        | SExpr::Asc(a, b) => sexpr_mentions(a, name) || sexpr_mentions(b, name),
        SExpr::Not(a) => sexpr_mentions(a, name),
        SExpr::UnifyCheck { lhs, rhs, body } => {
            sexpr_mentions(lhs, name) || sexpr_mentions(rhs, name) || sexpr_mentions(body, name)
        }
    }
}

/// Build one kernel-checked projection `S.f := fun {params} (s : S params) => S.rec … s`
/// per field of an already-added single-constructor structure inductive.
fn elab_struct_projections(
    state: &mut ElabState,
    decl_inputs: &mut Vec<DeclInput>,
    tc: &mut TcRegistry,
    decl: &SDecl,
) -> Result<(), ElabError> {
    let SDecl::Struct {
        name,
        level_params,
        eff_params,
        declared_eff,
        params,
        fields,
        is_class,
        ..
    } = decl
    else {
        return Ok(());
    };
    if !eff_params.is_empty() {
        return Err(ElabError::TypeMismatch(format!(
            "structure/class '{}' with effect parameters is outside M5.3",
            name
        )));
    }
    for (i, f) in fields.iter().enumerate() {
        if let Some(t) = &f.ty {
            for prev in &fields[..i] {
                if sexpr_mentions(t, &prev.name) {
                    return Err(ElabError::TypeMismatch(format!(
                        "dependent field '{}' of '{}' mentions earlier field '{}' (outside M5.3)",
                        f.name, name, prev.name
                    )));
                }
            }
        }
    }
    let ind_id = *state
        .name_to_id
        .get(name)
        .ok_or_else(|| ElabError::UnknownIdent(name.clone()))?;
    let (ctor_ids, rec_id, large, num_indices) = match state.env.get(ind_id).map(|d| &d.kind) {
        Some(DeclKind::Inductive(i)) => (
            i.ctor_ids.clone(),
            i.rec_id,
            i.allows_large_elim,
            i.num_indices,
        ),
        _ => {
            return Err(ElabError::TypeMismatch(format!(
                "'{}' is not a structure inductive",
                name
            )))
        }
    };
    if ctor_ids.len() != 1 || num_indices != 0 {
        return Err(ElabError::TypeMismatch(format!(
            "structure '{}' must have exactly one constructor and no indices",
            name
        )));
    }
    let ctor_id = ctor_ids[0];
    let np = params.len();
    let nf = fields.len();
    let lvls: Vec<Level> = (0..level_params.len())
        .map(|i| Level::Param(i as u32))
        .collect();

    let mut built: Vec<(String, Term, Term)> = Vec::with_capacity(nf);
    {
        let mut ectx = ElabContext::new(state, level_params.clone(), Vec::new());
        let decl_eff = match declared_eff {
            Some(se) => ectx.elab_eff(se)?,
            None => TaintEffect::clean_s1(),
        };
        if decl_eff != TaintEffect::clean_s1() {
            return Err(ElabError::TypeMismatch(format!(
                "structure/class '{}' must be clean [S1] in M5.3 (got {:?})",
                name, decl_eff
            )));
        }
        let mut p_ctx: Vec<LocalBinder> = Vec::new();
        let mut p_terms: Vec<ETerm> = Vec::new();
        for pb in params {
            let dom_expr = pb.ty.as_ref().ok_or_else(|| {
                ElabError::TypeMismatch(format!("structure parameter '{}' requires a type", pb.name))
            })?;
            let (dom_t, _, _) = ectx.infer_sort(&mut p_ctx, dom_expr, 0)?;
            p_ctx.push(LocalBinder {
                name: pb.name.clone(),
                role: pb.role,
                ty: dom_t.clone(),
                eff: TaintEffect::clean_s1(),
                val: None,
            });
            p_terms.push(dom_t);
        }
        let mut f_tys: Vec<ETerm> = Vec::with_capacity(nf);
        let mut f_lvls: Vec<Level> = Vec::with_capacity(nf);
        for fb in fields {
            let fty = fb.ty.as_ref().ok_or_else(|| {
                ElabError::TypeMismatch(format!("structure field '{}' requires a type", fb.name))
            })?;
            let (t, l, _) = ectx.infer_sort(&mut p_ctx.clone(), fty, 0)?;
            f_tys.push(t);
            f_lvls.push(ectx.zonk_level(&l, true));
        }
        let s_params = mk_eterm_apps(
            ETerm::Const(ind_id, lvls.clone().into_boxed_slice(), Box::new([])),
            (0..np).map(|j| ETerm::Var((np - 1 - j) as u32)).collect(),
        );
        for (i, fb) in fields.iter().enumerate() {
            let fi = &f_tys[i];
            let li = f_lvls[i].clone();
            let li_zero = daoli_kernel::level_is_always_zero(&li, &mut ectx.state.budget)?;
            if !large && !li_zero {
                return Err(ElabError::SubsingletonForbidden(format!(
                    "projection '{}.{}' would eliminate a Prop structure into Type",
                    name, fb.name
                )));
            }
            let mut rec_lvls = lvls.clone();
            if large {
                rec_lvls.push(li);
            }
            let motive = ETerm::lam_clean(
                RoleSlot::Value,
                eterm_shift(&s_params, 1, 0),
                eterm_shift(fi, 2, 0),
            );
            let mut minor = ETerm::Var((nf - 1 - i) as u32);
            for j in (0..nf).rev() {
                minor = ETerm::lam_clean(
                    RoleSlot::Value,
                    eterm_shift(&f_tys[j], 1 + j as u32, 0),
                    minor,
                );
            }
            let mut rec_args: Vec<ETerm> = (0..np).map(|j| ETerm::Var((np - j) as u32)).collect();
            rec_args.push(motive);
            rec_args.push(minor);
            rec_args.push(ETerm::Var(0));
            let body = mk_eterm_apps(
                ETerm::Const(rec_id, rec_lvls.into_boxed_slice(), Box::new([])),
                rec_args,
            );
            let mut ty = ETerm::pi_clean(RoleSlot::Value, s_params.clone(), eterm_shift(fi, 1, 0));
            let mut val = ETerm::lam_clean(RoleSlot::Value, s_params.clone(), body);
            for j in (0..np).rev() {
                ty = ETerm::pi_clean(RoleSlot::Domain, p_terms[j].clone(), ty);
                val = ETerm::lam_clean(RoleSlot::Domain, p_terms[j].clone(), val);
            }
            built.push((
                fb.name.clone(),
                ectx.finalize_eterm(&ty)?,
                ectx.finalize_eterm(&val)?,
            ));
        }
    }

    let mut field_ids = Vec::with_capacity(nf);
    for (fname, ty, val) in built {
        let id = state.alloc_id();
        let full = format!("{}.{}", name, fname);
        if state.name_to_id.contains_key(&full) {
            return Err(ElabError::DuplicateDecl(full));
        }
        let di = DeclInput::Def {
            id,
            name: full.clone(),
            level_params: level_params.len() as u32,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty,
            val,
            transparent: true,
            level_constraints: vec![],
        };
        let mut kb = state.budget.clone();
        state.env.add_decl(di.clone(), &mut kb)?;
        state.budget = kb;
        decl_inputs.push(di);
        state.name_to_id.insert(full.clone(), id);
        let mut bk = vec![BinderKind::Implicit; np];
        bk.push(BinderKind::Explicit);
        state.decl_metas.insert(
            id,
            DeclElabMeta {
                id,
                name: full,
                binder_kinds: bk,
            },
        );
        field_ids.push((fname, id));
    }
    // Structure parameters are implicit on the constructor (`S.mk f₁ … fₙ`).
    if let Some(m) = state.decl_metas.get_mut(&ctor_id) {
        for k in m.binder_kinds.iter_mut().take(np) {
            *k = BinderKind::Implicit;
        }
    }
    if *is_class {
        for (_, pid) in &field_ids {
            tc.methods.insert(*pid, ind_id);
        }
    }
    tc.structs.insert(
        ind_id,
        StructInfo {
            name: name.clone(),
            ind_id,
            ctor_id,
            num_params: np as u32,
            fields: field_ids,
            is_class: *is_class,
        },
    );
    Ok(())
}

fn register_instance(
    state: &ElabState,
    tc: &mut TcRegistry,
    name: &str,
    n_params: usize,
    premises: &[bool],
) -> Result<(), ElabError> {
    let id = *state
        .name_to_id
        .get(name)
        .ok_or_else(|| ElabError::UnknownIdent(String::from(name)))?;
    let decl = state
        .env
        .get(id)
        .ok_or_else(|| ElabError::UnknownIdent(String::from(name)))?;
    let mut t = term_to_eterm(&decl.ty);
    for _ in 0..n_params {
        match t {
            ETerm::Pi { cod, .. } => t = *cod,
            _ => {
                return Err(ElabError::TypeMismatch(format!(
                    "instance '{}' parameter telescope mismatch",
                    name
                )))
            }
        }
    }
    let class_id = match unfold_eterm_apps(&t).0 {
        ETerm::Const(cid, _, _) if tc.structs.get(cid).is_some_and(|s| s.is_class) => *cid,
        _ => {
            return Err(ElabError::TypeMismatch(format!(
                "例 instance '{}' does not conclude a registered 类 class",
                name
            )))
        }
    };
    tc.instances.push(InstanceInfo {
        id,
        name: String::from(name),
        class_id,
        premises: premises.to_vec(),
    });
    Ok(())
}

fn apply_import_seed(
    state: &mut ElabState,
    seed: &ImportSeed,
    decl_inputs: &mut Vec<DeclInput>,
) -> Result<(), ElabError> {
    for (name, (id, summary)) in &seed.offers {
        if !state.offers.contains_key(name) {
            state
                .env
                .metadata
                .register_offer(*id, name.clone(), summary.clone(), false)?;
            state.offers.insert(name.clone(), (*id, summary.clone()));
        }
    }
    for (name, (id, summary)) in &seed.readings {
        state
            .env
            .metadata
            .register_reading(*id, name.clone(), summary.clone());
        state.readings.insert(name.clone(), (*id, summary.clone()));
    }
    for d in &seed.decls {
        let mut kb = KernelBudget::default();
        state.env.add_decl(d.clone(), &mut kb)?;
        decl_inputs.push(d.clone());
    }
    for (k, v) in &seed.name_to_id {
        state.name_to_id.insert(k.clone(), *v);
    }
    for (k, v) in &seed.decl_metas {
        state.decl_metas.insert(*k, v.clone());
    }
    state.next_const_id = state.next_const_id.max(seed.next_id_floor);
    Ok(())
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
                let bk = match d.name.as_str() {
                    "DEq.refl" => vec![BinderKind::Implicit],
                    "DAnd.conj" | "DOr.inl" | "DOr.inr" => {
                        vec![BinderKind::Implicit, BinderKind::Implicit]
                    }
                    _ => Vec::new(),
                };
                state.decl_metas.insert(
                    d.id,
                    DeclElabMeta {
                        id: d.id,
                        name: d.name.clone(),
                        binder_kinds: bk,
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
    if state.name_to_id.contains_key("DBool") {
        register_classical_prelude_aliases(&mut state.name_to_id);
    }
    Ok(())
}

fn register_classical_prelude_aliases(name_to_id: &mut BTreeMap<String, ConstId>) {
    for &(alias, id) in &[
        ("然否", 1),
        ("否", 2),
        ("然否.否", 2),
        ("然", 3),
        ("然否.然", 3),
        ("然否.归", 4),
        ("数", 10),
        ("零", 11),
        ("数.零", 11),
        ("继", 12),
        ("数.继", 12),
        ("数.归", 13),
        ("加", 14),
        ("反", 15),
        ("兼", 16),
        ("同", 20),
        ("自同", 21),
        ("同.自同", 21),
        ("同.归", 22),
        ("悖", 23),
        ("悖.归", 24),
        ("固", 25),
        ("固然", 26),
        ("固.证", 26),
        ("固.归", 27),
        ("并", 28),
        ("并证", 29),
        ("并.证", 29),
        ("并.归", 30),
        ("择", 31),
        ("左择", 32),
        ("择.左", 32),
        ("右择", 33),
        ("择.右", 33),
        ("择.归", 34),
        ("否命", 35),
    ] {
        name_to_id.entry(String::from(alias)).or_insert(id);
    }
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

    register_classical_prelude_aliases(&mut state.name_to_id);
    state.next_const_id = state.next_const_id.max(40);
    Ok(())
}
