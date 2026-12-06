//! Strictly 7-constructor de Bruijn `Term` with explicit closure capture & latent effects
//! (DESIGN.md §1.2). All tree operations use explicit heap continuation frames under
//! `KernelBudget` (zero unbounded native/WASM call-stack recursion).

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::error::KernelError;
use crate::level::{level_structurally_eq, Level};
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

type RewriteVar<'a> = dyn Fn(u32, u32, &mut KernelBudget) -> Result<Term, KernelError> + 'a;

enum Rewrite<'a> {
    Variables(&'a RewriteVar<'a>),
    Instantiate(&'a [Level], &'a [TaintEffect]),
}

impl Rewrite<'_> {
    fn effect(&self, effect: &TaintEffect) -> Result<TaintEffect, KernelError> {
        match self {
            Self::Variables(_) => Ok(effect.clone()),
            Self::Instantiate(_, args) => effect.subst_eff_vars(args),
        }
    }
}

/// Charge the capacity of each freshly allocated traversal buffer, including
/// growth. Leaves require no auxiliary storage.
pub(crate) fn push_pending<T>(
    stack: &mut Vec<T>,
    item: T,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    if stack.len() == stack.capacity() {
        let next = stack.len().max(2).checked_mul(2)
            .ok_or(KernelError::LimitMemoryBudget)?;
        let bytes = next.checked_mul(core::mem::size_of::<T>())
            .ok_or(KernelError::LimitMemoryBudget)?;
        budget.charge_alloc(bytes as u64)?;
        stack.reserve_exact(next - stack.len());
    }
    stack.push(item);
    Ok(())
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
        self.rewrite_vars(0, budget, &|i, depth, _| {
            let index = if i >= depth && i - depth >= cutoff {
                i.checked_add(amount).ok_or(KernelError::LimitDepth)?
            } else {
                i
            };
            Ok(Term::Var(index))
        })
    }

    /// Rewrite variables in one budgeted traversal, tracking the enclosing binders.
    pub(crate) fn rewrite_vars(
        &self,
        cutoff: u32,
        budget: &mut KernelBudget,
        rewrite: &RewriteVar<'_>,
    ) -> Result<Term, KernelError> {
        self.rewrite(cutoff, Rewrite::Variables(rewrite), budget)
    }

    fn rewrite(
        &self,
        cutoff: u32,
        rewrite: Rewrite<'_>,
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelError> {
        enum Frame<'a> {
            Visit(&'a Term, u32, u32), // (term, cutoff, depth)
            BuildPi(RoleSlot, TaintEffect, TaintEffect),
            BuildLam(RoleSlot, TaintEffect, TaintEffect),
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
                            let lvl = match rewrite {
                                Rewrite::Instantiate(levels, _) => l.subst(levels, budget)?,
                                Rewrite::Variables(_) => {
                                    budget.charge_alloc(24)?;
                                    l.clone()
                                }
                            };
                            vals.push(Term::Sort(lvl));
                        }
                        Term::Var(i) => vals.push(match rewrite {
                            Rewrite::Variables(f) => f(*i, cut, budget)?,
                            Rewrite::Instantiate(..) => Term::Var(*i),
                        }),
                        Term::Const(id, lvls, effs) => {
                            budget.charge_alloc(32 + (lvls.len() + effs.len()) as u64 * 24)?;
                            let (levels, effects) = match rewrite {
                                Rewrite::Variables(_) => (lvls.clone(), effs.clone()),
                                Rewrite::Instantiate(levels, _) => {
                                    let mut new_levels = Vec::with_capacity(lvls.len());
                                    for lvl in lvls.iter() {
                                        new_levels.push(lvl.subst(levels, budget)?);
                                    }
                                    let mut new_effects = Vec::with_capacity(effs.len());
                                    for eff in effs.iter() {
                                        new_effects.push(rewrite.effect(eff)?);
                                    }
                                    (new_levels.into_boxed_slice(), new_effects.into_boxed_slice())
                                }
                            };
                            vals.push(Term::Const(*id, levels, effects));
                        }
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            stack.push(Frame::BuildPi(
                                *role,
                                rewrite.effect(dom_eff)?,
                                rewrite.effect(latent_eff)?,
                            ));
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
                            stack.push(Frame::BuildLam(
                                *role,
                                rewrite.effect(dom_eff)?,
                                rewrite.effect(capture_eff)?,
                            ));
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

    /// Budget-checked iterative deep clone (safe on 5,000-deep skewed terms!).
    pub fn clone_budgeted(&self, budget: &mut KernelBudget) -> Result<Term, KernelError> {
        self.shift(0, 0, budget)
    }

    /// Iterative beta-substitution `self[Var(0) := arg]`, shifting down free vars `> 0`.
    pub fn subst_top(&self, arg: &Term, budget: &mut KernelBudget) -> Result<Term, KernelError> {
        self.rewrite_vars(0, budget, &|i, depth, budget| {
            if i == depth {
                arg.shift(depth, 0, budget)
            } else {
                Ok(Term::Var(if i > depth { i - 1 } else { i }))
            }
        })
    }

    /// Open an owned binder in place. Only substituted arguments need a
    /// fresh copy; the other nodes retain their boxes and annotations.
    pub(crate) fn subst_top_owned(
        mut self,
        arg: &Term,
        budget: &mut KernelBudget,
    ) -> Result<Self, KernelError> {
        let mut siblings = Vec::new();
        let (mut node, mut bound, mut depth) = (&mut self, 0, 0);
        loop {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Term::Var(i) if *i == bound => *node = arg.shift(bound, 0, budget)?,
                Term::Var(i) if *i > bound => *i -= 1,
                Term::Var(_) | Term::Sort(_) | Term::Const(..) => {}
                Term::App(f, x) => {
                    push_pending(&mut siblings, (x.as_mut(), bound, depth + 1), budget)?;
                    node = f;
                    depth += 1;
                    continue;
                }
                Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
                    push_pending(&mut siblings, (body.as_mut(), bound + 1, depth + 1), budget)?;
                    node = dom;
                    depth += 1;
                    continue;
                }
                Term::Let { dom, val, body } => {
                    push_pending(&mut siblings, (body.as_mut(), bound + 1, depth + 1), budget)?;
                    push_pending(&mut siblings, (val.as_mut(), bound, depth + 1), budget)?;
                    node = dom;
                    depth += 1;
                    continue;
                }
            }
            match siblings.pop() {
                Some(next) => (node, bound, depth) = next,
                None => break,
            }
        }
        Ok(self)
    }

    /// Iterative instantiation of universe level params and effect variables inside a term.
    pub fn inst_levels_and_effs(
        &self,
        levels: &[Level],
        effs: &[TaintEffect],
        budget: &mut KernelBudget,
    ) -> Result<Term, KernelError> {
        self.rewrite(0, Rewrite::Instantiate(levels, effs), budget)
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

    /// Unwrap nested `App` spines by move into `(head, rev_args)` where
    /// `rev_args` starts with the outermost argument.
    pub(crate) fn unfold_apps_owned(
        mut self,
        budget: &mut KernelBudget,
    ) -> Result<(Term, Vec<Term>), KernelError> {
        let mut rev_args: Vec<Term> = Vec::new();
        let mut depth = 0u32;
        while let Term::App(f, a) = self {
            depth += 1;
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            push_pending(&mut rev_args, *a, budget)?;
            self = *f;
        }
        Ok((self, rev_args))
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

/// O(1) root-constructor compatibility filter prior to iterative `term_structurally_eq`.
#[inline]
pub(crate) fn term_head_matches(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Sort(_), Term::Sort(_)) => true,
        (Term::Var(i), Term::Var(j)) => i == j,
        (Term::Const(c1, l1, e1), Term::Const(c2, l2, e2)) => {
            c1 == c2 && l1.len() == l2.len() && e1 == e2
        }
        (
            Term::Pi {
                role: r1,
                dom_eff: de1,
                latent_eff: le1,
                ..
            },
            Term::Pi {
                role: r2,
                dom_eff: de2,
                latent_eff: le2,
                ..
            },
        )
        | (
            Term::Lam {
                role: r1,
                dom_eff: de1,
                capture_eff: le1,
                ..
            },
            Term::Lam {
                role: r2,
                dom_eff: de2,
                capture_eff: le2,
                ..
            },
        ) => r1 == r2 && de1 == de2 && le1 == le2,
        (Term::App(..), Term::App(..)) | (Term::Let { .. }, Term::Let { .. }) => true,
        _ => false,
    }
}

/// Iterative, budget-metered syntactic structural equality (zero native recursion).
pub(crate) fn term_structurally_eq(
    mut a: &Term,
    mut b: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    let mut stack: Vec<(&Term, &Term, u32)> = Vec::new();
    let mut depth = 0u32;
    loop {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match (a, b) {
            (Term::Sort(l1), Term::Sort(l2)) => {
                if !level_structurally_eq(l1, l2, budget)? {
                    return Ok(false);
                }
            }
            (Term::Var(i), Term::Var(j)) => {
                if i != j {
                    return Ok(false);
                }
            }
            (Term::Const(c1, l1, e1), Term::Const(c2, l2, e2)) => {
                if c1 != c2 || l1.len() != l2.len() || e1 != e2 {
                    return Ok(false);
                }
                for (la, lb) in l1.iter().zip(l2.iter()) {
                    if !level_structurally_eq(la, lb, budget)? {
                        return Ok(false);
                    }
                }
            }
            (
                Term::Pi {
                    role: r1,
                    dom_eff: de1,
                    latent_eff: le1,
                    dom: d1,
                    cod: c1,
                },
                Term::Pi {
                    role: r2,
                    dom_eff: de2,
                    latent_eff: le2,
                    dom: d2,
                    cod: c2,
                },
            )
            | (
                Term::Lam {
                    role: r1,
                    dom_eff: de1,
                    capture_eff: le1,
                    dom: d1,
                    body: c1,
                },
                Term::Lam {
                    role: r2,
                    dom_eff: de2,
                    capture_eff: le2,
                    dom: d2,
                    body: c2,
                },
            ) => {
                if r1 != r2 || de1 != de2 || le1 != le2 {
                    return Ok(false);
                }
                push_pending(&mut stack, (c1, c2, depth + 1), budget)?;
                a = d1;
                b = d2;
                depth += 1;
                continue;
            }
            (Term::App(f1, a1), Term::App(f2, a2)) => {
                push_pending(&mut stack, (a1, a2, depth + 1), budget)?;
                a = f1;
                b = f2;
                depth += 1;
                continue;
            }
            (
                Term::Let {
                    dom: d1,
                    val: v1,
                    body: b1,
                },
                Term::Let {
                    dom: d2,
                    val: v2,
                    body: b2,
                },
            ) => {
                push_pending(&mut stack, (b1, b2, depth + 1), budget)?;
                push_pending(&mut stack, (v1, v2, depth + 1), budget)?;
                a = d1;
                b = d2;
                depth += 1;
                continue;
            }
            _ => return Ok(false),
        }
        match stack.pop() {
            Some((na, nb, nd)) => {
                a = na;
                b = nb;
                depth = nd;
            }
            None => return Ok(true),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owned_substitution_preserves_binders_and_annotations() {
        let effect = TaintEffect::s2([7].into_iter().collect());
        // Under the lambda and let the replaced variable has index 2.
        // Index 1 is locally bound and index 3 refers past the removed binder.
        let body = Term::Lam {
            role: RoleSlot::Proof,
            dom_eff: effect.clone(),
            capture_eff: effect,
            dom: Box::new(Term::pi_clean(RoleSlot::Domain, Term::var(0), Term::var(1))),
            body: Box::new(Term::let_in(
                Term::var(1),
                Term::var(0),
                Term::app(Term::var(2), Term::app(Term::var(1), Term::var(3))),
            )),
        };
        let argument = Term::app(Term::var(0), Term::var(1));
        let expected = body.subst_top(&argument, &mut KernelBudget::default()).unwrap();
        let actual = body.subst_top_owned(&argument, &mut KernelBudget::default()).unwrap();
        assert_eq!(actual, expected);
    }
}
