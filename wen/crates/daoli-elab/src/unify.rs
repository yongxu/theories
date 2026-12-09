//! Contextual Miller-pattern metavariable unification and `ETerm` reduction/zonking.
//!
//! Outside-wall discipline: any unification constraint involving a metavariable
//! applied outside the Miller pattern fragment (non-variable or duplicate-variable
//! spine) returns `ElabError::HigherOrderUnification` (`WALL_UNDECIDABLE_DELEGATE` /
//! `E-ELAB-HIGHER-ORDER-UNIFICATION`) rather than guessing or looping.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::check::LocalEntry;
use daoli_kernel::{
    level_eq, ConstId, DeclKind, Env, KernelBudget, Level, RoleSlot, TaintEffect, Term,
};

use crate::ast::{DeclElabMeta, ETerm};
use crate::error::ElabError;

pub const MAX_UNIFY_DEPTH: u32 = 256;

#[derive(Clone, Debug)]
pub struct LocalBinder {
    pub name: String,
    pub role: RoleSlot,
    pub ty: ETerm,
    pub eff: TaintEffect,
    pub val: Option<ETerm>,
}

#[derive(Clone, Debug)]
pub struct MetaEntry {
    pub id: u32,
    pub ctx: Vec<LocalBinder>,
    pub ty: ETerm,
    pub eff: TaintEffect,
    pub solution: Option<ETerm>,
}

pub const LEVEL_META_BASE: u32 = 0x8000_0000;

#[derive(Clone, Debug)]
pub struct MetaSnapshot {
    pub metas: Vec<Option<ETerm>>,
    pub levels: Vec<Option<Level>>,
}

pub struct ElabState {
    pub env: Env,
    pub decl_metas: BTreeMap<ConstId, DeclElabMeta>,
    pub name_to_id: BTreeMap<String, ConstId>,
    pub offers: BTreeMap<String, (u32, String)>,
    pub readings: BTreeMap<String, (u32, String)>,
    pub metas: Vec<MetaEntry>,
    pub level_metas: Vec<Option<Level>>,
    pub budget: KernelBudget,
    pub next_const_id: ConstId,
}

impl ElabState {
    pub fn new() -> Self {
        Self {
            env: Env::new(),
            decl_metas: BTreeMap::new(),
            name_to_id: BTreeMap::new(),
            offers: BTreeMap::new(),
            readings: BTreeMap::new(),
            metas: Vec::new(),
            level_metas: Vec::new(),
            budget: KernelBudget::default(),
            next_const_id: 1,
        }
    }

    pub fn fresh_level_meta(&mut self) -> Level {
        let idx = self.level_metas.len() as u32;
        self.level_metas.push(None);
        Level::Param(LEVEL_META_BASE + idx)
    }

    pub fn zonk_level(&self, l: &Level, default_zero: bool) -> Level {
        match l {
            Level::Zero => Level::Zero,
            Level::Succ(inner) => Level::Succ(Box::new(self.zonk_level(inner, default_zero))),
            Level::Max(a, b) => Level::Max(
                Box::new(self.zonk_level(a, default_zero)),
                Box::new(self.zonk_level(b, default_zero)),
            ),
            Level::IMax(a, b) => Level::IMax(
                Box::new(self.zonk_level(a, default_zero)),
                Box::new(self.zonk_level(b, default_zero)),
            ),
            Level::Param(p) if *p >= LEVEL_META_BASE => {
                let idx = (*p - LEVEL_META_BASE) as usize;
                if let Some(Some(rep)) = self.level_metas.get(idx) {
                    self.zonk_level(rep, default_zero)
                } else if default_zero {
                    Level::Zero
                } else {
                    Level::Param(*p)
                }
            }
            Level::Param(p) => Level::Param(*p),
        }
    }

    fn level_mentions_meta(l: &Level, target_param: u32) -> bool {
        match l {
            Level::Zero => false,
            Level::Succ(inner) => Self::level_mentions_meta(inner, target_param),
            Level::Max(a, b) | Level::IMax(a, b) => {
                Self::level_mentions_meta(a, target_param)
                    || Self::level_mentions_meta(b, target_param)
            }
            Level::Param(p) => *p == target_param,
        }
    }

    pub fn unify_levels(&mut self, l1: &Level, l2: &Level) -> Result<(), ElabError> {
        let zl1 = self.zonk_level(l1, false);
        let zl2 = self.zonk_level(l2, false);
        match (&zl1, &zl2) {
            (Level::Param(p), other) if *p >= LEVEL_META_BASE => {
                let idx = (*p - LEVEL_META_BASE) as usize;
                if *other != Level::Param(*p) {
                    if Self::level_mentions_meta(other, *p) {
                        return Err(ElabError::TypeMismatch(format!(
                            "universe level occurs check failed: {:?} vs {:?}",
                            zl1, zl2
                        )));
                    }
                    self.level_metas[idx] = Some(other.clone());
                }
                Ok(())
            }
            (other, Level::Param(p)) if *p >= LEVEL_META_BASE => {
                let idx = (*p - LEVEL_META_BASE) as usize;
                if *other != Level::Param(*p) {
                    if Self::level_mentions_meta(other, *p) {
                        return Err(ElabError::TypeMismatch(format!(
                            "universe level occurs check failed: {:?} vs {:?}",
                            zl1, zl2
                        )));
                    }
                    self.level_metas[idx] = Some(other.clone());
                }
                Ok(())
            }
            (Level::Succ(a), Level::Succ(b)) => self.unify_levels(a, b),
            (Level::Max(a1, a2), Level::Max(b1, b2))
            | (Level::IMax(a1, a2), Level::IMax(b1, b2)) => {
                let mut has_meta = false;
                for m in 0..self.level_metas.len() {
                    let p = LEVEL_META_BASE + m as u32;
                    if Self::level_mentions_meta(&zl1, p) || Self::level_mentions_meta(&zl2, p) {
                        has_meta = true;
                        break;
                    }
                }
                if has_meta {
                    let saved = self.level_metas.clone();
                    if self.unify_levels(a1, b1).is_ok() && self.unify_levels(a2, b2).is_ok() {
                        return Ok(());
                    }
                    self.level_metas = saved;
                }
                if level_eq(&zl1, &zl2, &mut self.budget)? {
                    Ok(())
                } else {
                    Err(ElabError::TypeMismatch(format!(
                        "universe level mismatch: {:?} vs {:?}",
                        zl1, zl2
                    )))
                }
            }
            _ => {
                if level_eq(&zl1, &zl2, &mut self.budget)? {
                    Ok(())
                } else {
                    Err(ElabError::TypeMismatch(format!(
                        "universe level mismatch: {:?} vs {:?}",
                        zl1, zl2
                    )))
                }
            }
        }
    }

    pub fn alloc_id(&mut self) -> ConstId {
        while self.env.get(self.next_const_id).is_some() {
            self.next_const_id += 1;
        }
        let id = self.next_const_id;
        self.next_const_id += 1;
        id
    }

    pub fn fresh_meta(&mut self, ctx: &[LocalBinder], ty: ETerm, eff: TaintEffect) -> ETerm {
        let id = self.metas.len() as u32;
        let n = ctx.len() as u32;
        let args: Vec<ETerm> = (0..n).map(|i| ETerm::Var(n - 1 - i)).collect();
        self.metas.push(MetaEntry {
            id,
            ctx: ctx.to_vec(),
            ty,
            eff,
            solution: None,
        });
        ETerm::Meta(id, args)
    }

    pub fn snapshot(&self) -> MetaSnapshot {
        MetaSnapshot {
            metas: self.metas.iter().map(|m| m.solution.clone()).collect(),
            levels: self.level_metas.clone(),
        }
    }

    pub fn restore(&mut self, snap: MetaSnapshot) {
        for (m, sol) in self.metas.iter_mut().zip(snap.metas) {
            m.solution = sol;
        }
        self.level_metas = snap.levels;
    }
}

pub fn term_to_eterm(t: &Term) -> ETerm {
    match t {
        Term::Sort(l) => ETerm::Sort(l.clone()),
        Term::Var(i) => ETerm::Var(*i),
        Term::Const(id, lvls, effs) => ETerm::Const(*id, lvls.clone(), effs.clone()),
        Term::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => ETerm::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(term_to_eterm(dom)),
            cod: Box::new(term_to_eterm(cod)),
        },
        Term::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => ETerm::Lam {
            role: *role,
            dom_eff: dom_eff.clone(),
            capture_eff: capture_eff.clone(),
            dom: Box::new(term_to_eterm(dom)),
            body: Box::new(term_to_eterm(body)),
        },
        Term::App(f, a) => ETerm::App(Box::new(term_to_eterm(f)), Box::new(term_to_eterm(a))),
        Term::Let { dom, val, body } => ETerm::Let {
            dom: Box::new(term_to_eterm(dom)),
            val: Box::new(term_to_eterm(val)),
            body: Box::new(term_to_eterm(body)),
        },
    }
}

pub fn eterm_shift(t: &ETerm, amount: u32, cutoff: u32) -> ETerm {
    if amount == 0 {
        return t.clone();
    }
    match t {
        ETerm::Sort(l) => ETerm::Sort(l.clone()),
        ETerm::Var(i) => {
            if *i >= cutoff {
                ETerm::Var(i.saturating_add(amount))
            } else {
                ETerm::Var(*i)
            }
        }
        ETerm::Const(id, lvls, effs) => ETerm::Const(*id, lvls.clone(), effs.clone()),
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
            dom: Box::new(eterm_shift(dom, amount, cutoff)),
            cod: Box::new(eterm_shift(cod, amount, cutoff + 1)),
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
            dom: Box::new(eterm_shift(dom, amount, cutoff)),
            body: Box::new(eterm_shift(body, amount, cutoff + 1)),
        },
        ETerm::App(f, a) => ETerm::App(
            Box::new(eterm_shift(f, amount, cutoff)),
            Box::new(eterm_shift(a, amount, cutoff)),
        ),
        ETerm::Let { dom, val, body } => ETerm::Let {
            dom: Box::new(eterm_shift(dom, amount, cutoff)),
            val: Box::new(eterm_shift(val, amount, cutoff)),
            body: Box::new(eterm_shift(body, amount, cutoff + 1)),
        },
        ETerm::Meta(id, args) => ETerm::Meta(
            *id,
            args.iter()
                .map(|a| eterm_shift(a, amount, cutoff))
                .collect(),
        ),
    }
}

pub fn eterm_subst_top(body: &ETerm, arg: &ETerm) -> ETerm {
    fn go(t: &ETerm, arg: &ETerm, depth: u32) -> ETerm {
        match t {
            ETerm::Sort(l) => ETerm::Sort(l.clone()),
            ETerm::Var(i) => {
                if *i == depth {
                    eterm_shift(arg, depth, 0)
                } else if *i > depth {
                    ETerm::Var(*i - 1)
                } else {
                    ETerm::Var(*i)
                }
            }
            ETerm::Const(id, lvls, effs) => ETerm::Const(*id, lvls.clone(), effs.clone()),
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
                dom: Box::new(go(dom, arg, depth)),
                cod: Box::new(go(cod, arg, depth + 1)),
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
                dom: Box::new(go(dom, arg, depth)),
                body: Box::new(go(body, arg, depth + 1)),
            },
            ETerm::App(f, a) => ETerm::App(Box::new(go(f, arg, depth)), Box::new(go(a, arg, depth))),
            ETerm::Let { dom, val, body } => ETerm::Let {
                dom: Box::new(go(dom, arg, depth)),
                val: Box::new(go(val, arg, depth)),
                body: Box::new(go(body, arg, depth + 1)),
            },
            ETerm::Meta(id, args) => {
                ETerm::Meta(*id, args.iter().map(|a| go(a, arg, depth)).collect())
            }
        }
    }
    go(body, arg, 0)
}

/// Instantiate `solution` (written in a context of length `args.len()`) with `args`.
pub fn subst_meta_args(solution: &ETerm, args: &[ETerm]) -> ETerm {
    fn go(t: &ETerm, args: &[ETerm], bdepth: u32) -> ETerm {
        let n = args.len() as u32;
        match t {
            ETerm::Sort(l) => ETerm::Sort(l.clone()),
            ETerm::Var(i) => {
                if *i < bdepth {
                    ETerm::Var(*i)
                } else {
                    let rel = *i - bdepth;
                    if rel < n {
                        let idx = (n - 1 - rel) as usize;
                        eterm_shift(&args[idx], bdepth, 0)
                    } else {
                        ETerm::Var(*i)
                    }
                }
            }
            ETerm::Const(id, lvls, effs) => ETerm::Const(*id, lvls.clone(), effs.clone()),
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
                dom: Box::new(go(dom, args, bdepth)),
                cod: Box::new(go(cod, args, bdepth + 1)),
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
                dom: Box::new(go(dom, args, bdepth)),
                body: Box::new(go(body, args, bdepth + 1)),
            },
            ETerm::App(f, a) => {
                ETerm::App(Box::new(go(f, args, bdepth)), Box::new(go(a, args, bdepth)))
            }
            ETerm::Let { dom, val, body } => ETerm::Let {
                dom: Box::new(go(dom, args, bdepth)),
                val: Box::new(go(val, args, bdepth)),
                body: Box::new(go(body, args, bdepth + 1)),
            },
            ETerm::Meta(id, margs) => {
                ETerm::Meta(*id, margs.iter().map(|a| go(a, args, bdepth)).collect())
            }
        }
    }
    go(solution, args, 0)
}

pub fn eterm_zonk(metas: &[MetaEntry], t: &ETerm) -> ETerm {
    match t {
        ETerm::Sort(l) => ETerm::Sort(l.clone()),
        ETerm::Var(i) => ETerm::Var(*i),
        ETerm::Const(id, lvls, effs) => ETerm::Const(*id, lvls.clone(), effs.clone()),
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
            dom: Box::new(eterm_zonk(metas, dom)),
            cod: Box::new(eterm_zonk(metas, cod)),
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
            dom: Box::new(eterm_zonk(metas, dom)),
            body: Box::new(eterm_zonk(metas, body)),
        },
        ETerm::App(f, a) => ETerm::App(
            Box::new(eterm_zonk(metas, f)),
            Box::new(eterm_zonk(metas, a)),
        ),
        ETerm::Let { dom, val, body } => ETerm::Let {
            dom: Box::new(eterm_zonk(metas, dom)),
            val: Box::new(eterm_zonk(metas, val)),
            body: Box::new(eterm_zonk(metas, body)),
        },
        ETerm::Meta(id, args) => {
            let z_args: Vec<ETerm> = args.iter().map(|a| eterm_zonk(metas, a)).collect();
            if let Some(Some(sol)) = metas.get(*id as usize).map(|m| &m.solution) {
                let inst = subst_meta_args(sol, &z_args);
                eterm_zonk(metas, &inst)
            } else {
                ETerm::Meta(*id, z_args)
            }
        }
    }
}

pub fn unfold_eterm_apps(t: &ETerm) -> (&ETerm, Vec<&ETerm>) {
    let mut cur = t;
    let mut rev = Vec::new();
    while let ETerm::App(f, a) = cur {
        rev.push(a.as_ref());
        cur = f.as_ref();
    }
    rev.reverse();
    (cur, rev)
}

pub fn mk_eterm_apps(mut head: ETerm, args: Vec<ETerm>) -> ETerm {
    for a in args {
        head = ETerm::App(Box::new(head), Box::new(a));
    }
    head
}

/// WHNF on `ETerm` (`beta`, `zeta`, `delta`, `iota`, plus solved `Meta` expansion).
pub fn eterm_whnf(
    state: &mut ElabState,
    ctx: &[LocalBinder],
    term: &ETerm,
    depth: u32,
) -> Result<ETerm, ElabError> {
    if depth > MAX_UNIFY_DEPTH {
        return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
    }
    state.budget.charge_step()?;
    let mut cur = term.clone();
    let mut spine: Vec<ETerm> = Vec::new();

    loop {
        match cur {
            ETerm::App(f, a) => {
                spine.push(*a);
                cur = *f;
            }
            ETerm::Let { val, body, .. } => {
                cur = eterm_subst_top(&body, &val);
            }
            ETerm::Meta(id, args) => {
                if let Some(Some(sol)) = state.metas.get(id as usize).map(|m| m.solution.clone()) {
                    cur = subst_meta_args(&sol, &args);
                    continue;
                }
                cur = ETerm::Meta(id, args);
                break;
            }
            ETerm::Var(i) => {
                let idx = i as usize;
                if idx < ctx.len() {
                    if let Some(ref val) = ctx[ctx.len() - 1 - idx].val {
                        cur = eterm_shift(val, i + 1, 0);
                        continue;
                    }
                }
                cur = ETerm::Var(i);
                break;
            }
            ETerm::Lam { body, .. } if !spine.is_empty() => {
                let arg = spine.pop().unwrap();
                cur = eterm_subst_top(&body, &arg);
            }
            ETerm::Const(id, lvls, effs) => {
                if let Some(decl) = state.env.get(id).cloned() {
                    match &decl.kind {
                        DeclKind::Def {
                            val,
                            transparent: true,
                        } => {
                            let inst = val.inst_levels_and_effs(&lvls, &effs, &mut state.budget)?;
                            cur = term_to_eterm(&inst);
                            continue;
                        }
                        DeclKind::Recursor(rec_info) if spine.len() > rec_info.major_arg_pos => {
                            let major_rev_idx = spine.len() - 1 - rec_info.major_arg_pos;
                            let major_norm =
                                eterm_whnf(state, ctx, &spine[major_rev_idx], depth + 1)?;
                            let (mhead, margs) = unfold_eterm_apps(&major_norm);
                            if let ETerm::Const(ctor_id, _, _) = mhead {
                                if let Some(ctor_decl) = state.env.get(*ctor_id).cloned() {
                                    if let DeclKind::Ctor(cinfo) = &ctor_decl.kind {
                                        if cinfo.ind_id == rec_info.ind_id
                                            && margs.len()
                                                == (cinfo.num_params + cinfo.num_fields) as usize
                                        {
                                            let prefix_len = (rec_info.num_params as usize)
                                                + 1
                                                + (rec_info.num_minors as usize);
                                            let total_consumed = rec_info.major_arg_pos + 1;
                                            let mut consumed = Vec::with_capacity(total_consumed);
                                            for _ in 0..total_consumed {
                                                consumed.push(spine.pop().unwrap());
                                            }
                                            let minor_pos = (rec_info.num_params as usize)
                                                + 1
                                                + (cinfo.ctor_idx as usize);
                                            let minor = consumed[minor_pos].clone();
                                            let mut call_args: Vec<ETerm> = Vec::new();
                                            for fa in &margs[(cinfo.num_params as usize)..] {
                                                call_args.push((*fa).clone());
                                            }
                                            let rec_prefix = &consumed[..prefix_len];
                                            for rf in &cinfo.rec_fields {
                                                let ih = build_eterm_rec_ih(
                                                    id,
                                                    &lvls,
                                                    &effs,
                                                    &decl.declared_eff,
                                                    rec_prefix,
                                                    &margs,
                                                    cinfo.num_params,
                                                    rf,
                                                    &mut state.budget,
                                                )?;
                                                call_args.push(ih);
                                            }
                                            for a in call_args.into_iter().rev() {
                                                spine.push(a);
                                            }
                                            cur = minor;
                                            continue;
                                        }
                                    }
                                }
                            }
                            cur = ETerm::Const(id, lvls, effs);
                            break;
                        }
                        _ => {
                            cur = ETerm::Const(id, lvls, effs);
                            break;
                        }
                    }
                } else {
                    cur = ETerm::Const(id, lvls, effs);
                    break;
                }
            }
            other => {
                cur = other;
                break;
            }
        }
    }

    spine.reverse();
    Ok(mk_eterm_apps(cur, spine))
}

#[allow(clippy::too_many_arguments)]
fn build_eterm_rec_ih(
    rec_id: ConstId,
    rec_lvls: &[Level],
    rec_effs: &[TaintEffect],
    declared_eff: &TaintEffect,
    rec_prefix: &[ETerm],
    ctor_args: &[&ETerm],
    num_params: u32,
    rf: &daoli_kernel::env::RecFieldInfo,
    budget: &mut KernelBudget,
) -> Result<ETerm, ElabError> {
    let bc = rf.binder_count;
    let sub_count = (num_params + rf.field_idx) as usize;
    let subst_prefix = |t: &Term, kept_inner: u32, budget: &mut KernelBudget| -> Result<ETerm, ElabError> {
        let inst = t.inst_levels_and_effs(rec_lvls, rec_effs, budget)?;
        let et = term_to_eterm(&inst);
        fn rw(node: &ETerm, depth: u32, sub_count: usize, ctor_args: &[&ETerm]) -> ETerm {
            match node {
                ETerm::Var(index) => {
                    if *index < depth {
                        ETerm::Var(*index)
                    } else {
                        let rel = (*index - depth) as usize;
                        if rel < sub_count {
                            eterm_shift(ctor_args[sub_count - 1 - rel], depth, 0)
                        } else {
                            ETerm::Var(*index - sub_count as u32)
                        }
                    }
                }
                ETerm::Sort(l) => ETerm::Sort(l.clone()),
                ETerm::Const(id, l, e) => ETerm::Const(*id, l.clone(), e.clone()),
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
                    dom: Box::new(rw(dom, depth, sub_count, ctor_args)),
                    cod: Box::new(rw(cod, depth + 1, sub_count, ctor_args)),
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
                    dom: Box::new(rw(dom, depth, sub_count, ctor_args)),
                    body: Box::new(rw(body, depth + 1, sub_count, ctor_args)),
                },
                ETerm::App(f, a) => ETerm::App(
                    Box::new(rw(f, depth, sub_count, ctor_args)),
                    Box::new(rw(a, depth, sub_count, ctor_args)),
                ),
                ETerm::Let { dom, val, body } => ETerm::Let {
                    dom: Box::new(rw(dom, depth, sub_count, ctor_args)),
                    val: Box::new(rw(val, depth, sub_count, ctor_args)),
                    body: Box::new(rw(body, depth + 1, sub_count, ctor_args)),
                },
                ETerm::Meta(id, args) => ETerm::Meta(
                    *id,
                    args.iter()
                        .map(|a| rw(a, depth, sub_count, ctor_args))
                        .collect(),
                ),
            }
        }
        Ok(rw(&et, kept_inner, sub_count, ctor_args))
    };

    let mut rec_args = Vec::with_capacity(rec_prefix.len() + rf.target_indices.len() + 1);
    for pa in rec_prefix {
        rec_args.push(eterm_shift(pa, bc, 0));
    }
    for tidx in &rf.target_indices {
        rec_args.push(subst_prefix(tidx, bc, budget)?);
    }
    let field_val = eterm_shift(ctor_args[(num_params + rf.field_idx) as usize], bc, 0);
    let f_args: Vec<ETerm> = (0..bc).map(|b| ETerm::Var(bc - 1 - b)).collect();
    let major = mk_eterm_apps(field_val, f_args);
    rec_args.push(major);

    let mut body = mk_eterm_apps(
        ETerm::Const(
            rec_id,
            rec_lvls.to_vec().into_boxed_slice(),
            rec_effs.to_vec().into_boxed_slice(),
        ),
        rec_args,
    );

    let mut captures = declared_eff.subst_eff_vars(rec_effs)?;
    for eff in rec_effs {
        captures = captures.join(eff)?;
    }
    for (b_idx, (role, dom_eff, latent_eff, dom)) in rf.binders.iter().enumerate().rev() {
        let inst_dom = subst_prefix(dom, b_idx as u32, budget)?;
        let domain = dom_eff.subst_eff_vars(rec_effs)?;
        captures = captures
            .join(&domain)?
            .join(&latent_eff.subst_eff_vars(rec_effs)?)?;
        body = ETerm::Lam {
            role: *role,
            dom_eff: domain,
            capture_eff: captures.clone(),
            dom: Box::new(inst_dom),
            body: Box::new(body),
        };
    }

    Ok(body)
}

/// Occurs check: does unsolved `?m` appear anywhere in zonked `t`?
fn occurs(metas: &[MetaEntry], target_id: u32, t: &ETerm) -> bool {
    match t {
        ETerm::Sort(_) | ETerm::Var(_) | ETerm::Const(..) => false,
        ETerm::Pi { dom, cod, .. } | ETerm::Lam { dom, body: cod, .. } => {
            occurs(metas, target_id, dom) || occurs(metas, target_id, cod)
        }
        ETerm::App(f, a) => occurs(metas, target_id, f) || occurs(metas, target_id, a),
        ETerm::Let { dom, val, body } => {
            occurs(metas, target_id, dom)
                || occurs(metas, target_id, val)
                || occurs(metas, target_id, body)
        }
        ETerm::Meta(id, args) => {
            if *id == target_id {
                return true;
            }
            if let Some(Some(sol)) = metas.get(*id as usize).map(|m| &m.solution) {
                let z = subst_meta_args(sol, args);
                occurs(metas, target_id, &z)
            } else {
                args.iter().any(|a| occurs(metas, target_id, a))
            }
        }
    }
}

/// Check if an `ETerm` contains any unsolved `Meta`.
pub fn has_unsolved_meta(metas: &[MetaEntry], t: &ETerm) -> bool {
    match t {
        ETerm::Sort(_) | ETerm::Var(_) | ETerm::Const(..) => false,
        ETerm::Pi { dom, cod, .. } | ETerm::Lam { dom, body: cod, .. } => {
            has_unsolved_meta(metas, dom) || has_unsolved_meta(metas, cod)
        }
        ETerm::App(f, a) => has_unsolved_meta(metas, f) || has_unsolved_meta(metas, a),
        ETerm::Let { dom, val, body } => {
            has_unsolved_meta(metas, dom)
                || has_unsolved_meta(metas, val)
                || has_unsolved_meta(metas, body)
        }
        ETerm::Meta(id, args) => {
            if let Some(Some(sol)) = metas.get(*id as usize).map(|m| &m.solution) {
                let z = subst_meta_args(sol, args);
                has_unsolved_meta(metas, &z)
            } else {
                true
            }
        }
    }
}

/// Check Miller pattern condition on `all_args`: all elements (after WHNF) must be
/// distinct `Var(v)`. Returns `Some(vars)` if Miller pattern, or `None` if non-Miller.
fn check_miller_spine(
    state: &mut ElabState,
    ctx: &[LocalBinder],
    all_args: &[ETerm],
    depth: u32,
) -> Result<Option<Vec<u32>>, ElabError> {
    let mut vars = Vec::with_capacity(all_args.len());
    let mut seen = BTreeSet::new();
    for a in all_args {
        let v = if let ETerm::Var(v) = a {
            *v
        } else {
            let norm = eterm_whnf(state, ctx, a, depth + 1)?;
            match norm {
                ETerm::Var(v) => v,
                _ => return Ok(None), // non-variable argument -> non-Miller!
            }
        };
        if !seen.insert(v) {
            return Ok(None); // duplicate variable -> non-Miller!
        }
        vars.push(v);
    }
    Ok(Some(vars))
}

/// Invert `rhs` under Miller spine `vars[0..n+e]` where `n = meta_ctx_len` and `e = extra_args`.
fn invert_miller(
    rhs: &ETerm,
    vars: &[u32],
    meta_ctx_len: usize,
    extra_args: usize,
) -> Result<ETerm, ElabError> {
    fn go(
        node: &ETerm,
        vars: &[u32],
        n: usize,
        e: usize,
        bdepth: u32,
    ) -> Result<ETerm, ElabError> {
        match node {
            ETerm::Sort(l) => Ok(ETerm::Sort(l.clone())),
            ETerm::Var(i) => {
                if *i < bdepth {
                    Ok(ETerm::Var(*i))
                } else {
                    let amb = *i - bdepth;
                    let Some(j) = vars.iter().position(|&v| v == amb) else {
                        return Err(ElabError::UnifyScope(format!(
                            "variable Var({}) escapes metavariable scope",
                            amb
                        )));
                    };
                    let mapped = if j < n {
                        bdepth + (e as u32) + ((n - 1 - j) as u32)
                    } else {
                        bdepth + ((e - 1 - (j - n)) as u32)
                    };
                    Ok(ETerm::Var(mapped))
                }
            }
            ETerm::Const(id, lvls, effs) => Ok(ETerm::Const(*id, lvls.clone(), effs.clone())),
            ETerm::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } => Ok(ETerm::Pi {
                role: *role,
                dom_eff: dom_eff.clone(),
                latent_eff: latent_eff.clone(),
                dom: Box::new(go(dom, vars, n, e, bdepth)?),
                cod: Box::new(go(cod, vars, n, e, bdepth + 1)?),
            }),
            ETerm::Lam {
                role,
                dom_eff,
                capture_eff,
                dom,
                body,
            } => Ok(ETerm::Lam {
                role: *role,
                dom_eff: dom_eff.clone(),
                capture_eff: capture_eff.clone(),
                dom: Box::new(go(dom, vars, n, e, bdepth)?),
                body: Box::new(go(body, vars, n, e, bdepth + 1)?),
            }),
            ETerm::App(f, a) => Ok(ETerm::App(
                Box::new(go(f, vars, n, e, bdepth)?),
                Box::new(go(a, vars, n, e, bdepth)?),
            )),
            ETerm::Let { dom, val, body } => Ok(ETerm::Let {
                dom: Box::new(go(dom, vars, n, e, bdepth)?),
                val: Box::new(go(val, vars, n, e, bdepth)?),
                body: Box::new(go(body, vars, n, e, bdepth + 1)?),
            }),
            ETerm::Meta(id, args) => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(go(a, vars, n, e, bdepth)?);
                }
                Ok(ETerm::Meta(*id, new_args))
            }
        }
    }
    go(rhs, vars, meta_ctx_len, extra_args, 0)
}

fn solve_miller(
    state: &mut ElabState,
    ctx: &[LocalBinder],
    meta_id: u32,
    spine: &[ETerm],
    extra_args: &[&ETerm],
    rhs: &ETerm,
    depth: u32,
) -> Result<(), ElabError> {
    let mut all_args: Vec<ETerm> = spine.to_vec();
    for a in extra_args {
        all_args.push((*a).clone());
    }
    let Some(vars) = check_miller_spine(state, ctx, &all_args, depth)? else {
        return Err(ElabError::HigherOrderUnification(format!(
            "non-Miller spine on ?m{} (outside decidable pattern fragment)",
            meta_id
        )));
    };

    let z_rhs = eterm_zonk(&state.metas, rhs);
    if occurs(&state.metas, meta_id, &z_rhs) {
        return Err(ElabError::OccursCheck);
    }

    let meta_entry = state.metas[meta_id as usize].clone();
    let n = meta_entry.ctx.len();
    let e = extra_args.len();
    let mut body = invert_miller(&z_rhs, &vars, n, e)?;

    // Peel `e` Pi binders from `meta_entry.ty` to wrap `e` lambdas around `body`.
    let mut ty_cursor = eterm_zonk(&state.metas, &meta_entry.ty);
    let mut lam_binders = Vec::with_capacity(e);
    let mut mctx = meta_entry.ctx.clone();
    for _ in 0..e {
        let norm = eterm_whnf(state, &mctx, &ty_cursor, depth + 1)?;
        let ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } = norm
        else {
            return Err(ElabError::TypeMismatch(format!(
                "metavariable ?m{} applied to too many arguments",
                meta_id
            )));
        };
        lam_binders.push((role, dom_eff.clone(), latent_eff, (*dom).clone()));
        mctx.push(LocalBinder {
            name: String::from("_u"),
            role,
            ty: *dom,
            eff: dom_eff,
            val: None,
        });
        ty_cursor = *cod;
    }

    for (role, dom_eff, capture_eff, dom) in lam_binders.into_iter().rev() {
        body = ETerm::Lam {
            role,
            dom_eff,
            capture_eff,
            dom: Box::new(dom),
            body: Box::new(body),
        };
    }

    state.metas[meta_id as usize].solution = Some(body);
    Ok(())
}

/// Unify `lhs` and `rhs` in context `ctx`.
pub fn unify(
    state: &mut ElabState,
    ctx: &mut Vec<LocalBinder>,
    lhs: &ETerm,
    rhs: &ETerm,
    depth: u32,
) -> Result<(), ElabError> {
    if depth > MAX_UNIFY_DEPTH {
        return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
    }
    state.budget.charge_step()?;

    let zl = eterm_zonk(&state.metas, lhs);
    let zr = eterm_zonk(&state.metas, rhs);
    if zl == zr {
        return Ok(());
    }

    let nl = eterm_whnf(state, ctx, &zl, depth + 1)?;
    let nr = eterm_whnf(state, ctx, &zr, depth + 1)?;
    if nl == nr {
        return Ok(());
    }

    let (h1, a1s) = unfold_eterm_apps(&nl);
    let (h2, a2s) = unfold_eterm_apps(&nr);

    // Same unsolved metavariable on both sides.
    if let (ETerm::Meta(id1, sp1), ETerm::Meta(id2, sp2)) = (h1, h2) {
        if id1 == id2 {
            let mut full1: Vec<ETerm> = sp1.clone();
            for a in &a1s {
                full1.push((*a).clone());
            }
            let mut full2: Vec<ETerm> = sp2.clone();
            for a in &a2s {
                full2.push((*a).clone());
            }
            if full1.len() == full2.len() {
                if full1 == full2 {
                    return Ok(());
                }
                let is_m1 = check_miller_spine(state, ctx, &full1, depth + 1)?.is_some();
                let is_m2 = check_miller_spine(state, ctx, &full2, depth + 1)?.is_some();
                if !is_m1 || !is_m2 {
                    return Err(ElabError::HigherOrderUnification(format!(
                        "non-Miller flex-flex unification on ?m{}",
                        id1
                    )));
                }
                // Check positional equality (safe subset): if all args unify, fine; otherwise cannot safely guess.
                let snap = state.snapshot();
                let mut ok = true;
                for (x, y) in full1.iter().zip(full2.iter()) {
                    if unify(state, ctx, x, y, depth + 1).is_err() {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return Ok(());
                }
                state.restore(snap);
                return Err(ElabError::HigherOrderUnification(format!(
                    "non-trivial flex-flex unification on ?m{}",
                    id1
                )));
            }
        }
    }

    // Flex-rigid or distinct flex-flex: try Miller pattern solution.
    if let ETerm::Meta(id1, sp1) = h1 {
        return solve_miller(state, ctx, *id1, sp1, &a1s, &nr, depth + 1);
    }
    if let ETerm::Meta(id2, sp2) = h2 {
        return solve_miller(state, ctx, *id2, sp2, &a2s, &nl, depth + 1);
    }

    match (&nl, &nr) {
        (ETerm::Sort(l1), ETerm::Sort(l2)) => state.unify_levels(l1, l2),
        (ETerm::Var(i), ETerm::Var(j)) => {
            if i == j {
                Ok(())
            } else {
                Err(ElabError::TypeMismatch(format!(
                    "variable mismatch: Var({}) vs Var({})",
                    i, j
                )))
            }
        }
        (ETerm::Const(c1, l1, e1), ETerm::Const(c2, l2, e2)) => {
            if c1 != c2 || l1.len() != l2.len() || e1 != e2 {
                return Err(ElabError::TypeMismatch(format!(
                    "constant mismatch: Const({}) vs Const({})",
                    c1, c2
                )));
            }
            for (la, lb) in l1.iter().zip(l2.iter()) {
                state.unify_levels(la, lb)?;
            }
            Ok(())
        }
        (
            ETerm::Pi {
                dom_eff: de1,
                latent_eff: le1,
                dom: d1,
                cod: c1,
                ..
            },
            ETerm::Pi {
                dom_eff: de2,
                latent_eff: le2,
                dom: d2,
                cod: c2,
                ..
            },
        )
        | (
            ETerm::Lam {
                dom_eff: de1,
                capture_eff: le1,
                dom: d1,
                body: c1,
                ..
            },
            ETerm::Lam {
                dom_eff: de2,
                capture_eff: le2,
                dom: d2,
                body: c2,
                ..
            },
        ) => {
            if de1 != de2 || le1 != le2 {
                return Err(ElabError::TaintDrop(String::from(
                    "binder taint effect mismatch",
                )));
            }
            unify(state, ctx, d1, d2, depth + 1)?;
            ctx.push(LocalBinder {
                name: String::from("_u"),
                role: RoleSlot::Value,
                ty: eterm_zonk(&state.metas, d1),
                eff: de1.clone(),
                val: None,
            });
            let res = unify(state, ctx, c1, c2, depth + 1);
            ctx.pop();
            res
        }
        (
            ETerm::Lam {
                role,
                dom_eff,
                dom,
                body,
                ..
            },
            other,
        ) => {
            ctx.push(LocalBinder {
                name: String::from("_eta"),
                role: *role,
                ty: eterm_zonk(&state.metas, dom),
                eff: dom_eff.clone(),
                val: None,
            });
            let applied = ETerm::app(eterm_shift(other, 1, 0), ETerm::Var(0));
            let res = unify(state, ctx, body, &applied, depth + 1);
            ctx.pop();
            res
        }
        (
            other,
            ETerm::Lam {
                role,
                dom_eff,
                dom,
                body,
                ..
            },
        ) => {
            ctx.push(LocalBinder {
                name: String::from("_eta"),
                role: *role,
                ty: eterm_zonk(&state.metas, dom),
                eff: dom_eff.clone(),
                val: None,
            });
            let applied = ETerm::app(eterm_shift(other, 1, 0), ETerm::Var(0));
            let res = unify(state, ctx, &applied, body, depth + 1);
            ctx.pop();
            res
        }
        (ETerm::App(_, _), ETerm::App(_, _)) if a1s.len() == a2s.len() => {
            unify(state, ctx, h1, h2, depth + 1)?;
            for (x, y) in a1s.into_iter().zip(a2s.into_iter()) {
                unify(state, ctx, x, y, depth + 1)?;
            }
            Ok(())
        }
        _ => {
            // If no unsolved metas remain in either side, defer to kernel's def_eq (which handles proof irrelevance).
            if !has_unsolved_meta(&state.metas, &nl) && !has_unsolved_meta(&state.metas, &nr) {
                if let (Ok(t1), Ok(t2)) = (eterm_to_term(&nl), eterm_to_term(&nr)) {
                    let mut kctx: Vec<LocalEntry> = ctx
                        .iter()
                        .filter_map(|b| {
                            Some(LocalEntry {
                                ty: eterm_to_term(&eterm_zonk(&state.metas, &b.ty)).ok()?,
                                eff: b.eff.clone(),
                                val: match &b.val {
                                    Some(v) => Some(eterm_to_term(&eterm_zonk(&state.metas, v)).ok()?),
                                    None => None,
                                },
                            })
                        })
                        .collect();
                    if kctx.len() == ctx.len()
                        && daoli_kernel::is_def_eq_with_ctx(
                            &state.env,
                            &mut kctx,
                            &t1,
                            &t2,
                            &mut state.budget,
                        )
                        .unwrap_or(false)
                    {
                        return Ok(());
                    }
                }
            }
            Err(ElabError::TypeMismatch(format!(
                "cannot unify {:?} with {:?}",
                nl, nr
            )))
        }
    }
}

/// Lower a zonked `ETerm` (with zero remaining `Meta`s) to `daoli_kernel::Term`.
pub fn eterm_to_term(t: &ETerm) -> Result<Term, ElabError> {
    match t {
        ETerm::Sort(l) => Ok(Term::Sort(l.clone())),
        ETerm::Var(i) => Ok(Term::Var(*i)),
        ETerm::Const(id, lvls, effs) => Ok(Term::Const(*id, lvls.clone(), effs.clone())),
        ETerm::Pi {
            role,
            dom_eff,
            latent_eff,
            dom,
            cod,
        } => Ok(Term::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(eterm_to_term(dom)?),
            cod: Box::new(eterm_to_term(cod)?),
        }),
        ETerm::Lam {
            role,
            dom_eff,
            capture_eff,
            dom,
            body,
        } => Ok(Term::Lam {
            role: *role,
            dom_eff: dom_eff.clone(),
            capture_eff: capture_eff.clone(),
            dom: Box::new(eterm_to_term(dom)?),
            body: Box::new(eterm_to_term(body)?),
        }),
        ETerm::App(f, a) => Ok(Term::App(
            Box::new(eterm_to_term(f)?),
            Box::new(eterm_to_term(a)?),
        )),
        ETerm::Let { dom, val, body } => Ok(Term::Let {
            dom: Box::new(eterm_to_term(dom)?),
            val: Box::new(eterm_to_term(val)?),
            body: Box::new(eterm_to_term(body)?),
        }),
        ETerm::Meta(id, _) => Err(ElabError::UnsolvedMeta(*id)),
    }
}
