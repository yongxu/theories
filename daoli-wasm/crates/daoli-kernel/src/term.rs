//! Strictly 7-constructor de Bruijn `Term` with explicit closure capture & latent effects
//! (DESIGN.md §1.2). All tree operations use explicit heap continuation frames under
//! `KernelBudget` (zero unbounded native/WASM call-stack recursion).

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::error::KernelError;
use crate::level::Level;
use crate::taint::TaintEffect;

pub type ConstId = u32;

/// Semantic role tag preserved on binders (`Pi` / `Lam`) for Role-Typed IR alignment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoleSlot {
    Any,
    Premise,
    Witness,
    Domain,
    Value,
    Proof,
    Motive,
    Elim,
}

impl RoleSlot {
    pub fn to_u8(self) -> u8 {
        match self {
            Self::Any => 0,
            Self::Premise => 1,
            Self::Witness => 2,
            Self::Domain => 3,
            Self::Value => 4,
            Self::Proof => 5,
            Self::Motive => 6,
            Self::Elim => 7,
        }
    }

    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Any),
            1 => Some(Self::Premise),
            2 => Some(Self::Witness),
            3 => Some(Self::Domain),
            4 => Some(Self::Value),
            5 => Some(Self::Proof),
            6 => Some(Self::Motive),
            7 => Some(Self::Elim),
            _ => None,
        }
    }
}

/// Strictly 7-constructor `Daoli-μCIC` term AST.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Term {
    Sort(Level),
    Var(u32),
    Const(ConstId, Box<[Level]>, Box<[TaintEffect]>),
    Pi {
        role: RoleSlot,
        dom_eff: TaintEffect,
        latent_eff: TaintEffect,
        dom: Box<Term>,
        cod: Box<Term>,
    },
    Lam {
        role: RoleSlot,
        dom_eff: TaintEffect,
        capture_eff: TaintEffect,
        dom: Box<Term>,
        body: Box<Term>,
    },
    App(Box<Term>, Box<Term>),
    Let {
        dom: Box<Term>,
        val: Box<Term>,
        body: Box<Term>,
    },
}

impl Term {
    pub fn sort(l: Level) -> Self {
        Self::Sort(l)
    }

    pub fn prop() -> Self {
        Self::Sort(Level::Zero)
    }

    pub fn type0() -> Self {
        Self::Sort(Level::one())
    }

    pub fn var(i: u32) -> Self {
        Self::Var(i)
    }

    pub fn const_simple(id: ConstId) -> Self {
        Self::Const(id, Box::new([]), Box::new([]))
    }

    pub fn const_with(id: ConstId, levels: Vec<Level>, effs: Vec<TaintEffect>) -> Self {
        Self::Const(id, levels.into_boxed_slice(), effs.into_boxed_slice())
    }

    pub fn pi_clean(role: RoleSlot, dom: Term, cod: Term) -> Self {
        Self::Pi {
            role,
            dom_eff: TaintEffect::clean_s1(),
            latent_eff: TaintEffect::clean_s1(),
            dom: Box::new(dom),
            cod: Box::new(cod),
        }
    }

    pub fn lam_clean(role: RoleSlot, dom: Term, body: Term) -> Self {
        Self::Lam {
            role,
            dom_eff: TaintEffect::clean_s1(),
            capture_eff: TaintEffect::clean_s1(),
            dom: Box::new(dom),
            body: Box::new(body),
        }
    }

    pub fn app(f: Term, a: Term) -> Self {
        Self::App(Box::new(f), Box::new(a))
    }

    pub fn let_in(dom: Term, val: Term, body: Term) -> Self {
        Self::Let {
            dom: Box::new(dom),
            val: Box::new(val),
            body: Box::new(body),
        }
    }

    /// Iterative de Bruijn lifting: increment all free `Var(i)` with `i >= cutoff` by `amount`.
    pub fn shift(
        &self,
        amount: u32,
        cutoff: u32,
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelError> {
        if amount == 0 {
            return self.clone_budgeted(budget);
        }
        enum Frame<'a> {
            Visit(&'a Term, u32, u32), // (term, cutoff, depth)
            BuildPi(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildLam(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildApp,
            BuildLet,
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, cutoff, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, cut, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => {
                            budget.charge_alloc(24)?;
                            vals.push(Term::Sort(l.clone()));
                        }
                        Term::Var(i) => {
                            let new_i = if *i >= cut {
                                i.checked_add(amount).ok_or(KernelError::LimitDepth)?
                            } else {
                                *i
                            };
                            vals.push(Term::Var(new_i));
                        }
                        Term::Const(id, lvls, effs) => {
                            budget.charge_alloc(32 + (lvls.len() + effs.len()) as u64 * 24)?;
                            vals.push(Term::Const(*id, lvls.clone(), effs.clone()));
                        }
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            stack.push(Frame::BuildPi(*role, dom_eff, latent_eff));
                            stack.push(Frame::Visit(cod, cut + 1, depth + 1));
                            stack.push(Frame::Visit(dom, cut, depth + 1));
                        }
                        Term::Lam {
                            role,
                            dom_eff,
                            capture_eff,
                            dom,
                            body,
                        } => {
                            stack.push(Frame::BuildLam(*role, dom_eff, capture_eff));
                            stack.push(Frame::Visit(body, cut + 1, depth + 1));
                            stack.push(Frame::Visit(dom, cut, depth + 1));
                        }
                        Term::App(f, a) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Visit(a, cut, depth + 1));
                            stack.push(Frame::Visit(f, cut, depth + 1));
                        }
                        Term::Let { dom, val, body } => {
                            stack.push(Frame::BuildLet);
                            stack.push(Frame::Visit(body, cut + 1, depth + 1));
                            stack.push(Frame::Visit(val, cut, depth + 1));
                            stack.push(Frame::Visit(dom, cut, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role, dom_eff, latent_eff) => {
                    let cod = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Pi {
                        role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: latent_eff.clone(),
                        dom: Box::new(dom),
                        cod: Box::new(cod),
                    });
                }
                Frame::BuildLam(role, dom_eff, capture_eff) => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Lam {
                        role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: capture_eff.clone(),
                        dom: Box::new(dom),
                        body: Box::new(body),
                    });
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let f = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(32)?;
                    vals.push(Term::App(Box::new(f), Box::new(a)));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let val = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(48)?;
                    vals.push(Term::Let {
                        dom: Box::new(dom),
                        val: Box::new(val),
                        body: Box::new(body),
                    });
                }
            }
        }
        vals.pop().ok_or(KernelError::LimitDepth)
    }

    /// Budget-checked iterative deep clone (safe on 5,000-deep skewed terms!).
    pub fn clone_budgeted(&self, budget: &mut KernelBudget) -> Result<Term, KernelError> {
        enum Frame<'a> {
            Visit(&'a Term, u32),
            BuildPi(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildLam(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildApp,
            BuildLet,
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => {
                            budget.charge_alloc(24)?;
                            vals.push(Term::Sort(l.clone()));
                        }
                        Term::Var(i) => vals.push(Term::Var(*i)),
                        Term::Const(id, lvls, effs) => {
                            budget.charge_alloc(32 + (lvls.len() + effs.len()) as u64 * 24)?;
                            vals.push(Term::Const(*id, lvls.clone(), effs.clone()));
                        }
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            stack.push(Frame::BuildPi(*role, dom_eff, latent_eff));
                            stack.push(Frame::Visit(cod, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::Lam {
                            role,
                            dom_eff,
                            capture_eff,
                            dom,
                            body,
                        } => {
                            stack.push(Frame::BuildLam(*role, dom_eff, capture_eff));
                            stack.push(Frame::Visit(body, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::App(f, a) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Visit(a, depth + 1));
                            stack.push(Frame::Visit(f, depth + 1));
                        }
                        Term::Let { dom, val, body } => {
                            stack.push(Frame::BuildLet);
                            stack.push(Frame::Visit(body, depth + 1));
                            stack.push(Frame::Visit(val, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role, dom_eff, latent_eff) => {
                    let cod = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Pi {
                        role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: latent_eff.clone(),
                        dom: Box::new(dom),
                        cod: Box::new(cod),
                    });
                }
                Frame::BuildLam(role, dom_eff, capture_eff) => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Lam {
                        role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: capture_eff.clone(),
                        dom: Box::new(dom),
                        body: Box::new(body),
                    });
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let f = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(32)?;
                    vals.push(Term::App(Box::new(f), Box::new(a)));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let val = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(48)?;
                    vals.push(Term::Let {
                        dom: Box::new(dom),
                        val: Box::new(val),
                        body: Box::new(body),
                    });
                }
            }
        }
        vals.pop().ok_or(KernelError::LimitDepth)
    }

    /// Iterative beta-substitution `self[Var(0) := arg]`, shifting down free vars `> 0`.
    pub fn subst_top(&self, arg: &Term, budget: &mut KernelBudget) -> Result<Term, KernelError> {
        enum Frame<'a> {
            Visit(&'a Term, u32, u32), // (node, binder_depth, tree_depth)
            BuildPi(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildLam(RoleSlot, &'a TaintEffect, &'a TaintEffect),
            BuildApp,
            BuildLet,
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, 0, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, bdepth, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => {
                            budget.charge_alloc(24)?;
                            vals.push(Term::Sort(l.clone()));
                        }
                        Term::Var(i) => {
                            if *i == bdepth {
                                let shifted = arg.shift(bdepth, 0, budget)?;
                                vals.push(shifted);
                            } else if *i > bdepth {
                                vals.push(Term::Var(*i - 1));
                            } else {
                                vals.push(Term::Var(*i));
                            }
                        }
                        Term::Const(id, lvls, effs) => {
                            budget.charge_alloc(32 + (lvls.len() + effs.len()) as u64 * 24)?;
                            vals.push(Term::Const(*id, lvls.clone(), effs.clone()));
                        }
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            stack.push(Frame::BuildPi(*role, dom_eff, latent_eff));
                            stack.push(Frame::Visit(cod, bdepth + 1, depth + 1));
                            stack.push(Frame::Visit(dom, bdepth, depth + 1));
                        }
                        Term::Lam {
                            role,
                            dom_eff,
                            capture_eff,
                            dom,
                            body,
                        } => {
                            stack.push(Frame::BuildLam(*role, dom_eff, capture_eff));
                            stack.push(Frame::Visit(body, bdepth + 1, depth + 1));
                            stack.push(Frame::Visit(dom, bdepth, depth + 1));
                        }
                        Term::App(f, a) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Visit(a, bdepth, depth + 1));
                            stack.push(Frame::Visit(f, bdepth, depth + 1));
                        }
                        Term::Let { dom, val, body } => {
                            stack.push(Frame::BuildLet);
                            stack.push(Frame::Visit(body, bdepth + 1, depth + 1));
                            stack.push(Frame::Visit(val, bdepth, depth + 1));
                            stack.push(Frame::Visit(dom, bdepth, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role, dom_eff, latent_eff) => {
                    let cod = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Pi {
                        role,
                        dom_eff: dom_eff.clone(),
                        latent_eff: latent_eff.clone(),
                        dom: Box::new(dom),
                        cod: Box::new(cod),
                    });
                }
                Frame::BuildLam(role, dom_eff, capture_eff) => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Lam {
                        role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: capture_eff.clone(),
                        dom: Box::new(dom),
                        body: Box::new(body),
                    });
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let f = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(32)?;
                    vals.push(Term::App(Box::new(f), Box::new(a)));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let val = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(48)?;
                    vals.push(Term::Let {
                        dom: Box::new(dom),
                        val: Box::new(val),
                        body: Box::new(body),
                    });
                }
            }
        }
        vals.pop().ok_or(KernelError::LimitDepth)
    }

    /// Iterative instantiation of universe level params and effect variables inside a term.
    pub fn inst_levels_and_effs(
        &self,
        levels: &[Level],
        effs: &[TaintEffect],
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelError> {
        enum Frame<'a> {
            Visit(&'a Term, u32),
            BuildPi(RoleSlot, TaintEffect, TaintEffect),
            BuildLam(RoleSlot, TaintEffect, TaintEffect),
            BuildApp,
            BuildLet,
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => {
                            let nl = l.subst(levels, budget)?;
                            vals.push(Term::Sort(nl));
                        }
                        Term::Var(i) => vals.push(Term::Var(*i)),
                        Term::Const(id, lvls, teffs) => {
                            let mut nlvls = Vec::with_capacity(lvls.len());
                            for l in lvls.iter() {
                                nlvls.push(l.subst(levels, budget)?);
                            }
                            let mut neffs = Vec::with_capacity(teffs.len());
                            for e in teffs.iter() {
                                neffs.push(e.subst_eff_vars(effs)?);
                            }
                            budget.charge_alloc(32 + (nlvls.len() + neffs.len()) as u64 * 24)?;
                            vals.push(Term::Const(
                                *id,
                                nlvls.into_boxed_slice(),
                                neffs.into_boxed_slice(),
                            ));
                        }
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            let ndom = dom_eff.subst_eff_vars(effs)?;
                            let nlat = latent_eff.subst_eff_vars(effs)?;
                            stack.push(Frame::BuildPi(*role, ndom, nlat));
                            stack.push(Frame::Visit(cod, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::Lam {
                            role,
                            dom_eff,
                            capture_eff,
                            dom,
                            body,
                        } => {
                            let ndom = dom_eff.subst_eff_vars(effs)?;
                            let ncap = capture_eff.subst_eff_vars(effs)?;
                            stack.push(Frame::BuildLam(*role, ndom, ncap));
                            stack.push(Frame::Visit(body, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::App(f, a) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Visit(a, depth + 1));
                            stack.push(Frame::Visit(f, depth + 1));
                        }
                        Term::Let { dom, val, body } => {
                            stack.push(Frame::BuildLet);
                            stack.push(Frame::Visit(body, depth + 1));
                            stack.push(Frame::Visit(val, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role, dom_eff, latent_eff) => {
                    let cod = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Pi {
                        role,
                        dom_eff,
                        latent_eff,
                        dom: Box::new(dom),
                        cod: Box::new(cod),
                    });
                }
                Frame::BuildLam(role, dom_eff, capture_eff) => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(64)?;
                    vals.push(Term::Lam {
                        role,
                        dom_eff,
                        capture_eff,
                        dom: Box::new(dom),
                        body: Box::new(body),
                    });
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let f = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(32)?;
                    vals.push(Term::App(Box::new(f), Box::new(a)));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let val = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let dom = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(48)?;
                    vals.push(Term::Let {
                        dom: Box::new(dom),
                        val: Box::new(val),
                        body: Box::new(body),
                    });
                }
            }
        }
        vals.pop().ok_or(KernelError::LimitDepth)
    }

    /// Iteratively checks whether constant `target` occurs anywhere in `self`.
    pub fn mentions_const(
        &self,
        target: ConstId,
        budget: &mut KernelBudget,
    ) -> Result<bool, KernelError> {
        let mut stack: Vec<(&Term, u32)> = vec![(self, 0)];
        while let Some((node, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Term::Sort(_) | Term::Var(_) => {}
                Term::Const(id, _, _) => {
                    if *id == target {
                        return Ok(true);
                    }
                }
                Term::Pi { dom, cod, .. } => {
                    stack.push((cod, depth + 1));
                    stack.push((dom, depth + 1));
                }
                Term::Lam { dom, body, .. } => {
                    stack.push((body, depth + 1));
                    stack.push((dom, depth + 1));
                }
                Term::App(f, a) => {
                    stack.push((a, depth + 1));
                    stack.push((f, depth + 1));
                }
                Term::Let { dom, val, body } => {
                    stack.push((body, depth + 1));
                    stack.push((val, depth + 1));
                    stack.push((dom, depth + 1));
                }
            }
        }
        Ok(false)
    }

    /// Iteratively collects all free variable indices (adjusted to outer scope at `base_depth = 0`)
    /// referenced anywhere in `self`. Used for exact closure capture effect enforcement.
    pub fn collect_free_vars(
        &self,
        budget: &mut KernelBudget,
    ) -> Result<BTreeSet<u32>, KernelError> {
        let mut out = BTreeSet::new();
        let mut stack: Vec<(&Term, u32, u32)> = vec![(self, 0, 0)];
        while let Some((node, bdepth, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Term::Sort(_) | Term::Const(_, _, _) => {}
                Term::Var(i) => {
                    if *i >= bdepth {
                        out.insert(*i - bdepth);
                    }
                }
                Term::Pi { dom, cod, .. } => {
                    stack.push((cod, bdepth + 1, depth + 1));
                    stack.push((dom, bdepth, depth + 1));
                }
                Term::Lam { dom, body, .. } => {
                    stack.push((body, bdepth + 1, depth + 1));
                    stack.push((dom, bdepth, depth + 1));
                }
                Term::App(f, a) => {
                    stack.push((a, bdepth, depth + 1));
                    stack.push((f, bdepth, depth + 1));
                }
                Term::Let { dom, val, body } => {
                    stack.push((body, bdepth + 1, depth + 1));
                    stack.push((val, bdepth, depth + 1));
                    stack.push((dom, bdepth, depth + 1));
                }
            }
        }
        Ok(out)
    }

    /// Unwrap nested `App` spines iteratively into `(head, args_in_order)`.
    pub fn unfold_apps<'a>(&'a self, budget: &mut KernelBudget) -> Result<(&'a Term, Vec<&'a Term>), KernelError> {
        let mut cur = self;
        let mut rev_args: Vec<&'a Term> = Vec::new();
        let mut depth = 0u32;
        while let Term::App(f, a) = cur {
            depth += 1;
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            rev_args.push(a);
            cur = f;
        }
        rev_args.reverse();
        Ok((cur, rev_args))
    }

    /// Rebuild `App(App(head, a0), a1)...` iteratively.
    pub fn mk_apps(mut head: Term, args: Vec<Term>, budget: &mut KernelBudget) -> Result<Term, KernelError> {
        for a in args {
            budget.charge_alloc(32)?;
            head = Term::App(Box::new(head), Box::new(a));
        }
        Ok(head)
    }
}
