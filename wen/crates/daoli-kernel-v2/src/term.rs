//! Core μCIC + Wall-4 stratified `Quote` (`述`) de Bruijn `Term` AST.
//!
//! All tree traversals use explicit heap continuation frames under `KernelBudget`
//! (zero unbounded native recursion, zero `unsafe`).

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::error::KernelErrorV2;
use crate::level::Level;

pub type ConstId = u32;

/// Semantic role tag preserved on binders (`Pi` / `Lam`) for Wen 4.0 slot-fiber alignment.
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

/// Core `Daoli-μCIC v2` term AST with native Wall-4 stratified `Quote` (`述`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Term {
    Sort(Level),
    Var(u32),
    Const(ConstId, Vec<Level>),
    Pi {
        role: RoleSlot,
        dom: Box<Term>,
        cod: Box<Term>,
    },
    Lam {
        role: RoleSlot,
        dom: Box<Term>,
        body: Box<Term>,
    },
    App(Box<Term>, Box<Term>),
    Let {
        dom: Box<Term>,
        val: Box<Term>,
        body: Box<Term>,
    },
    /// Wall-4 strictly stratified quotation (`处上格理<meta_stratum>，述下格理<target_stratum>`).
    /// Kernel enforces `target_stratum < meta_stratum` (`E-WALL4-STRATA`).
    Quote {
        meta_stratum: u32,
        target_stratum: u32,
        inner: Box<Term>,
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
        Self::Const(id, Vec::new())
    }

    pub fn const_with(id: ConstId, levels: Vec<Level>) -> Self {
        Self::Const(id, levels)
    }

    pub fn pi(role: RoleSlot, dom: Term, cod: Term) -> Self {
        Self::Pi {
            role,
            dom: Box::new(dom),
            cod: Box::new(cod),
        }
    }

    pub fn arrow(dom: Term, cod: Term) -> Self {
        Self::pi(RoleSlot::Any, dom, cod)
    }

    pub fn lam(role: RoleSlot, dom: Term, body: Term) -> Self {
        Self::Lam {
            role,
            dom: Box::new(dom),
            body: Box::new(body),
        }
    }

    pub fn app(f: Term, a: Term) -> Self {
        Self::App(Box::new(f), Box::new(a))
    }

    pub fn app_many(mut head: Term, args: impl IntoIterator<Item = Term>) -> Self {
        for a in args {
            head = Self::app(head, a);
        }
        head
    }

    pub fn let_in(dom: Term, val: Term, body: Term) -> Self {
        Self::Let {
            dom: Box::new(dom),
            val: Box::new(val),
            body: Box::new(body),
        }
    }

    pub fn quote(meta_stratum: u32, target_stratum: u32, inner: Term) -> Self {
        Self::Quote {
            meta_stratum,
            target_stratum,
            inner: Box::new(inner),
        }
    }

    /// Collect head and spine arguments of a nested application `((f a_0) a_1) ... a_k`.
    pub fn collect_app_spine(&self) -> (&Term, Vec<&Term>) {
        let mut cur = self;
        let mut rev_args = Vec::new();
        while let Term::App(f, a) = cur {
            rev_args.push(a.as_ref());
            cur = f.as_ref();
        }
        rev_args.reverse();
        (cur, rev_args)
    }

    /// Shift all free de Bruijn variables `>= cutoff` upward by `amount`.
    pub fn shift(
        &self,
        amount: u32,
        cutoff: u32,
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelErrorV2> {
        if amount == 0 {
            return Ok(self.clone());
        }
        enum Frame<'a> {
            Visit(&'a Term, u32, u32), // (term, cutoff, depth)
            BuildPi(RoleSlot),
            BuildLam(RoleSlot),
            BuildApp,
            BuildLet,
            BuildQuote(u32, u32),
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, cutoff, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, cut, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => vals.push(Term::Sort(l.clone())),
                        Term::Var(i) => {
                            let ni = if *i >= cut {
                                i.checked_add(amount)
                                    .ok_or(KernelErrorV2::BudgetDepthExceeded)?
                            } else {
                                *i
                            };
                            vals.push(Term::Var(ni));
                        }
                        Term::Const(id, ls) => vals.push(Term::Const(*id, ls.clone())),
                        Term::Pi { role, dom, cod } => {
                            stack.push(Frame::BuildPi(*role));
                            stack.push(Frame::Visit(cod, cut + 1, depth + 1));
                            stack.push(Frame::Visit(dom, cut, depth + 1));
                        }
                        Term::Lam { role, dom, body } => {
                            stack.push(Frame::BuildLam(*role));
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
                        Term::Quote {
                            meta_stratum,
                            target_stratum,
                            inner,
                        } => {
                            stack.push(Frame::BuildQuote(*meta_stratum, *target_stratum));
                            stack.push(Frame::Visit(inner, cut, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role) => {
                    let cod = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::pi(role, dom, cod));
                }
                Frame::BuildLam(role) => {
                    let body = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::lam(role, dom, body));
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let f = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::app(f, a));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let val = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::let_in(dom, val, body));
                }
                Frame::BuildQuote(m, t) => {
                    let inner = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::quote(m, t, inner));
                }
            }
        }
        vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)
    }

    /// Substitute `Var(target)` with `replacement` (shifted by binder depth) and shift
    /// variables `> target` down by 1.
    pub fn subst_var(
        &self,
        target: u32,
        replacement: &Term,
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelErrorV2> {
        enum Frame<'a> {
            Visit(&'a Term, u32, u32), // (term, binder_depth, stack_depth)
            BuildPi(RoleSlot),
            BuildLam(RoleSlot),
            BuildApp,
            BuildLet,
            BuildQuote(u32, u32),
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, 0, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, bdepth, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => vals.push(Term::Sort(l.clone())),
                        Term::Var(i) => {
                            let cur_target = target + bdepth;
                            if *i == cur_target {
                                let shifted = replacement.shift(bdepth, 0, budget)?;
                                vals.push(shifted);
                            } else if *i > cur_target {
                                vals.push(Term::Var(*i - 1));
                            } else {
                                vals.push(Term::Var(*i));
                            }
                        }
                        Term::Const(id, ls) => vals.push(Term::Const(*id, ls.clone())),
                        Term::Pi { role, dom, cod } => {
                            stack.push(Frame::BuildPi(*role));
                            stack.push(Frame::Visit(cod, bdepth + 1, depth + 1));
                            stack.push(Frame::Visit(dom, bdepth, depth + 1));
                        }
                        Term::Lam { role, dom, body } => {
                            stack.push(Frame::BuildLam(*role));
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
                        Term::Quote {
                            meta_stratum,
                            target_stratum,
                            inner,
                        } => {
                            stack.push(Frame::BuildQuote(*meta_stratum, *target_stratum));
                            stack.push(Frame::Visit(inner, bdepth, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role) => {
                    let cod = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::pi(role, dom, cod));
                }
                Frame::BuildLam(role) => {
                    let body = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::lam(role, dom, body));
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let f = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::app(f, a));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let val = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::let_in(dom, val, body));
                }
                Frame::BuildQuote(m, t) => {
                    let inner = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::quote(m, t, inner));
                }
            }
        }
        vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)
    }

    /// Instantiate universe level parameters throughout `self`.
    pub fn subst_levels(
        &self,
        levels: &[Level],
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelErrorV2> {
        if levels.is_empty() {
            return Ok(self.clone());
        }
        enum Frame<'a> {
            Visit(&'a Term, u32),
            BuildPi(RoleSlot),
            BuildLam(RoleSlot),
            BuildApp,
            BuildLet,
            BuildQuote(u32, u32),
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, 0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Term::Sort(l) => vals.push(Term::Sort(l.subst(levels, budget)?)),
                        Term::Var(i) => vals.push(Term::Var(*i)),
                        Term::Const(id, ls) => {
                            let mut nls = Vec::with_capacity(ls.len());
                            for l in ls {
                                nls.push(l.subst(levels, budget)?);
                            }
                            vals.push(Term::Const(*id, nls));
                        }
                        Term::Pi { role, dom, cod } => {
                            stack.push(Frame::BuildPi(*role));
                            stack.push(Frame::Visit(cod, depth + 1));
                            stack.push(Frame::Visit(dom, depth + 1));
                        }
                        Term::Lam { role, dom, body } => {
                            stack.push(Frame::BuildLam(*role));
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
                        Term::Quote {
                            meta_stratum,
                            target_stratum,
                            inner,
                        } => {
                            stack.push(Frame::BuildQuote(*meta_stratum, *target_stratum));
                            stack.push(Frame::Visit(inner, depth + 1));
                        }
                    }
                }
                Frame::BuildPi(role) => {
                    let cod = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::pi(role, dom, cod));
                }
                Frame::BuildLam(role) => {
                    let body = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::lam(role, dom, body));
                }
                Frame::BuildApp => {
                    let a = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let f = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::app(f, a));
                }
                Frame::BuildLet => {
                    let body = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let val = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let dom = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::let_in(dom, val, body));
                }
                Frame::BuildQuote(m, t) => {
                    let inner = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Term::quote(m, t, inner));
                }
            }
        }
        vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)
    }

    /// True iff `Const(target, ..)` appears anywhere syntactically in `self`.
    pub fn mentions_const(
        &self,
        target: ConstId,
        budget: &mut KernelBudget,
    ) -> Result<bool, KernelErrorV2> {
        let mut stack: Vec<(&Term, u32)> = vec![(self, 0)];
        while let Some((node, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Term::Sort(_) | Term::Var(_) => {}
                Term::Const(id, _) => {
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
                Term::Quote { inner, .. } => stack.push((inner, depth + 1)),
            }
        }
        Ok(false)
    }
}
