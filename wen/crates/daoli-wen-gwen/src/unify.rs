//! Elaborator-side metavariable representations, first-order Miller pattern
//! unification, universe-level constraint solving, and single-constructor
//! inductive inspection for general Wen (`.gwen`).
//!
//! Crucially, `daoli_wen_skin::tm::Tm` and `daoli_wen_li::Level` carry NO `Meta`
//! variants, so this module never widens the TCB (`daoli-wen-li` /
//! `daoli-wen-ti`). All metavariables live strictly inside [`MetaCtx`] and
//! must be completely solved before [`MetaCtx::zonk_tm`] or
//! [`MetaCtx::zonk_level`] emits concrete terms/levels. Unsolved metas fail
//! closed with `E-GEN-UNSOLVED-META`.
//!
//! Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats.
//! - Every recursion is bounded by `daoli_wen_skin::MAX_DEPTH`; every reduction respects
//!   a step budget.
//! - Unfolding uses `Sem` strictly on `Shown` non-inductive definitions (never
//!   `Hidden` or `Posited`/`Opaque`).
//! - Zero guessing, zero backtracking: ambiguous constraints fail closed with
//!   `E-GEN-AMBIGUOUS`.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::level::level_eq;
use daoli_wen_li::Level;
use daoli_wen_ti::Fuel;

use daoli_wen_skin::engine::{Entry, Sem, SemBody};
use daoli_wen_skin::tm::{
    deeper, inst, level_copy_tick, mk, shift, spine, tick, GRef, Tm, LEVEL_NODE_STEPS, STEPS_SPENT, T, TOO_DEEP,
};
use daoli_wen_skin::MAX_DEPTH;

/// Upper bound on transparent unfolding steps performed inside a single
/// [`MetaCtx::unify_tm`] call.
pub const MAX_UNIFY_UNFOLD_STEPS: u32 = 128;
const UNFOLDS_SPENT: &str = "too many unfoldings in one comparison";
const LEVELS_SPENT: &str = "universe levels too large to compare";

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

/// Diagnostic error from metavariable unification, level solving, zonking, or
/// single-constructor inspection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifyError {
    pub code: &'static str,
    pub msg: String,
}

impl UnifyError {
    pub fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self { code, msg: msg.into() }
    }

    pub fn unify(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-UNIFY", msg)
    }

    pub fn occurs(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-OCCURS", msg)
    }

    pub fn scope(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-SCOPE", msg)
    }

    pub fn unsolved(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-UNSOLVED-META", msg)
    }

    pub fn construct(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-CONSTRUCT", msg)
    }

    pub fn ambiguous(msg: impl Into<String>) -> Self {
        Self::new("E-GEN-AMBIGUOUS", msg)
    }

    /// Whether a limit stopped the comparison before it found out if the two sides fit.
    pub(crate) fn undecided(&self) -> bool {
        stopped(&self.msg)
    }
}

/// Does `msg` say that a limit stopped a comparison?
pub(crate) fn stopped(msg: &str) -> bool {
    [STEPS_SPENT, TOO_DEEP, UNFOLDS_SPENT, LEVELS_SPENT].iter().any(|limit| msg.contains(limit))
}

impl core::fmt::Display for UnifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.code, self.msg)
    }
}

// ---------------------------------------------------------------------------
// Meta IDs & elaborator-side Universe Levels (`ULevel`)
// ---------------------------------------------------------------------------

/// Identifier for an elaborator-side universe-level metavariable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelMeta(pub u32);

/// Identifier for an elaborator-side term metavariable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermMeta(pub u32);

/// Elaborator-side universe level extended with [`LevelMeta`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ULevel {
    Zero,
    Succ(Box<ULevel>),
    Max(Box<ULevel>, Box<ULevel>),
    IMax(Box<ULevel>, Box<ULevel>),
    Param(u16),
    Meta(LevelMeta),
}

impl ULevel {
    pub fn succ(a: ULevel) -> ULevel {
        ULevel::Succ(Box::new(a))
    }

    pub fn max(a: ULevel, b: ULevel) -> ULevel {
        ULevel::Max(Box::new(a), Box::new(b))
    }

    pub fn imax(a: ULevel, b: ULevel) -> ULevel {
        ULevel::IMax(Box::new(a), Box::new(b))
    }

    pub fn from_level(l: &Level) -> ULevel {
        match l {
            Level::Zero => ULevel::Zero,
            Level::Succ(a) => ULevel::succ(Self::from_level(a)),
            Level::Max(a, b) => ULevel::max(Self::from_level(a), Self::from_level(b)),
            Level::IMax(a, b) => ULevel::imax(Self::from_level(a), Self::from_level(b)),
            Level::Param(p) => ULevel::Param(*p),
        }
    }

    /// Lower a meta-free `ULevel` back into the kernel's `daoli_wen_li::Level`.
    pub fn to_level(&self) -> Result<Level, UnifyError> {
        let mut unsolved = BTreeSet::new();
        self.collect_metas(&mut unsolved);
        if !unsolved.is_empty() {
            let names: Vec<String> = unsolved.iter().map(|m| format!("?u{}", m.0)).collect();
            return Err(UnifyError::unsolved(format!(
                "unsolved universe level metavariable(s): {}",
                names.join(", ")
            )));
        }
        self.to_level_inner(0)
    }

    fn to_level_inner(&self, d: u32) -> Result<Level, UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match self {
            ULevel::Zero => Level::Zero,
            ULevel::Succ(a) => Level::succ(a.to_level_inner(d)?),
            ULevel::Max(a, b) => Level::max(a.to_level_inner(d)?, b.to_level_inner(d)?),
            ULevel::IMax(a, b) => Level::imax(a.to_level_inner(d)?, b.to_level_inner(d)?),
            ULevel::Param(p) => Level::Param(*p),
            ULevel::Meta(m) => {
                return Err(UnifyError::unsolved(format!(
                    "unsolved universe level metavariable ?u{}",
                    m.0
                )));
            }
        })
    }

    pub fn collect_metas_ordered(&self, out: &mut Vec<LevelMeta>) {
        match self {
            ULevel::Zero | ULevel::Param(_) => {}
            ULevel::Meta(m) => {
                if !out.contains(m) {
                    out.push(*m);
                }
            }
            ULevel::Succ(a) => a.collect_metas_ordered(out),
            ULevel::Max(a, b) | ULevel::IMax(a, b) => {
                a.collect_metas_ordered(out);
                b.collect_metas_ordered(out);
            }
        }
    }

    pub fn collect_metas(&self, out: &mut BTreeSet<LevelMeta>) {
        match self {
            ULevel::Zero | ULevel::Param(_) => {}
            ULevel::Meta(m) => {
                out.insert(*m);
            }
            ULevel::Succ(a) => a.collect_metas(out),
            ULevel::Max(a, b) | ULevel::IMax(a, b) => {
                a.collect_metas(out);
                b.collect_metas(out);
            }
        }
    }

    pub fn has_meta(&self) -> bool {
        match self {
            ULevel::Zero | ULevel::Param(_) => false,
            ULevel::Meta(_) => true,
            ULevel::Succ(a) => a.has_meta(),
            ULevel::Max(a, b) | ULevel::IMax(a, b) => a.has_meta() || b.has_meta(),
        }
    }

    pub fn contains_meta(&self, target: LevelMeta) -> bool {
        match self {
            ULevel::Zero | ULevel::Param(_) => false,
            ULevel::Meta(m) => *m == target,
            ULevel::Succ(a) => a.contains_meta(target),
            ULevel::Max(a, b) | ULevel::IMax(a, b) => {
                a.contains_meta(target) || b.contains_meta(target)
            }
        }
    }

    /// Sound local simplification mirroring `Level::normalize`.
    pub fn normalize(&self) -> ULevel {
        match self {
            ULevel::Zero | ULevel::Param(_) | ULevel::Meta(_) => self.clone(),
            ULevel::Succ(a) => ULevel::succ(a.normalize()),
            ULevel::Max(a, b) => norm_umax(a.normalize(), b.normalize()),
            ULevel::IMax(a, b) => {
                let (a, b) = (a.normalize(), b.normalize());
                match &b {
                    ULevel::Zero => ULevel::Zero,
                    ULevel::Succ(_) => norm_umax(a, b),
                    _ if a == ULevel::Zero || a == b => b,
                    _ => ULevel::imax(a, b),
                }
            }
        }
    }

    /// A copy of a universe argument, paid for before each node is made.
    pub(crate) fn copied(&self, d: u32, steps: &mut u64) -> Result<ULevel, UnifyError> {
        let below = match self {
            ULevel::Zero | ULevel::Param(_) | ULevel::Meta(_) => 0,
            ULevel::Succ(_) => 1,
            ULevel::Max(..) | ULevel::IMax(..) => 2,
        };
        let d = level_copy_tick(d, below, steps).map_err(UnifyError::unify)?;
        Ok(match self {
            ULevel::Zero | ULevel::Param(_) | ULevel::Meta(_) => self.clone(),
            ULevel::Succ(a) => ULevel::succ(a.copied(d, steps)?),
            ULevel::Max(a, b) => ULevel::max(a.copied(d, steps)?, b.copied(d, steps)?),
            ULevel::IMax(a, b) => ULevel::imax(a.copied(d, steps)?, b.copied(d, steps)?),
        })
    }

    fn weight(&self) -> u64 {
        1 + match self {
            ULevel::Zero | ULevel::Param(_) | ULevel::Meta(_) => 0,
            ULevel::Succ(a) => a.weight(),
            ULevel::Max(a, b) | ULevel::IMax(a, b) => a.weight() + b.weight(),
        }
    }

    pub(crate) fn inst_params(&self, ls: &[ULevel], d: u32, steps: &mut u64) -> Result<ULevel, UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match self {
            ULevel::Zero => ULevel::Zero,
            ULevel::Param(p) => ls
                .get(*p as usize)
                .ok_or_else(|| UnifyError::unify(format!("universe parameter {} out of range", p)))
                .and_then(|a| a.copied(d, steps))?,
            ULevel::Meta(m) => ULevel::Meta(*m),
            ULevel::Succ(a) => ULevel::succ(a.inst_params(ls, d, steps)?),
            ULevel::Max(a, b) => ULevel::max(a.inst_params(ls, d, steps)?, b.inst_params(ls, d, steps)?),
            ULevel::IMax(a, b) => ULevel::imax(a.inst_params(ls, d, steps)?, b.inst_params(ls, d, steps)?),
        })
    }
}

fn norm_umax(a: ULevel, b: ULevel) -> ULevel {
    if a == ULevel::Zero || a == b {
        b
    } else if b == ULevel::Zero {
        a
    } else {
        ULevel::max(a, b)
    }
}

/// Compare two ground `Level`s with the exact decision procedure in `daoli-wen-li`.
pub(crate) fn levels_eq(a: &Level, b: &Level) -> Result<bool, UnifyError> {
    let mut fuel = Fuel::new(1 << 20);
    level_eq(a, b, &mut fuel).map_err(|_| UnifyError::unify(LEVELS_SPENT))
}

// ---------------------------------------------------------------------------
// Elaborator-side Terms (`UTm`)
// ---------------------------------------------------------------------------

/// Elaborator-side de Bruijn term extended with [`UTm::Meta`].
///
/// Mirrors every variant of `daoli_wen_skin::tm::Tm` (including `Fix`) so conversion
/// between `Tm` and `UTm` is lossless.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UTm {
    Sort(ULevel),
    Var(u32),
    Const(GRef, Vec<ULevel>),
    Ctor(GRef, u16, Vec<ULevel>),
    Rec(GRef, Vec<ULevel>),
    Pi(Box<UTm>, Box<UTm>),
    Lam(Box<UTm>, Box<UTm>),
    App(Box<UTm>, Box<UTm>),
    Let(Box<UTm>, Box<UTm>, Box<UTm>),
    Fix(Box<UTm>, Box<UTm>),
    Meta(TermMeta, Vec<UTm>),
    SelfInd,
}

impl UTm {
    pub fn app(f: UTm, a: UTm) -> UTm {
        UTm::App(Box::new(f), Box::new(a))
    }

    pub fn apps(mut f: UTm, args: &[UTm]) -> UTm {
        for a in args {
            f = UTm::app(f, a.clone());
        }
        f
    }

    pub fn spine(&self) -> (UTm, Vec<UTm>) {
        let mut args = Vec::new();
        let mut cur = self;
        while let UTm::App(f, a) = cur {
            args.push((**a).clone());
            cur = f;
        }
        args.reverse();
        (cur.clone(), args)
    }

    pub fn from_tm(t: &T) -> UTm {
        match &**t {
            Tm::Sort(l) => UTm::Sort(ULevel::from_level(l)),
            Tm::Var(i) => UTm::Var(*i),
            Tm::Const(g, ls) => UTm::Const(*g, ls.iter().map(ULevel::from_level).collect()),
            Tm::Ctor(g, c, ls) => UTm::Ctor(*g, *c, ls.iter().map(ULevel::from_level).collect()),
            Tm::Rec(g, ls) => UTm::Rec(*g, ls.iter().map(ULevel::from_level).collect()),
            Tm::Pi(a, b) => UTm::Pi(Box::new(Self::from_tm(a)), Box::new(Self::from_tm(b))),
            Tm::Lam(a, b) => UTm::Lam(Box::new(Self::from_tm(a)), Box::new(Self::from_tm(b))),
            Tm::App(f, a) => UTm::App(Box::new(Self::from_tm(f)), Box::new(Self::from_tm(a))),
            Tm::Let(a, v, b) => UTm::Let(
                Box::new(Self::from_tm(a)),
                Box::new(Self::from_tm(v)),
                Box::new(Self::from_tm(b)),
            ),
            Tm::Fix(a, b) => UTm::Fix(Box::new(Self::from_tm(a)), Box::new(Self::from_tm(b))),
            Tm::SelfInd => UTm::SelfInd,
        }
    }

    /// Lower a meta-free `UTm` back into `daoli_wen_skin::tm::T`. Fails closed with
    /// `E-GEN-UNSOLVED-META` if any term or level metavariable remains.
    pub fn to_tm(&self) -> Result<T, UnifyError> {
        let mut tmetas = BTreeSet::new();
        let mut lmetas = BTreeSet::new();
        self.collect_metas(&mut tmetas, &mut lmetas);
        if !tmetas.is_empty() || !lmetas.is_empty() {
            return Err(format_unsolved(&tmetas, &lmetas));
        }
        self.to_tm_inner(0)
    }

    fn to_tm_inner(&self, d: u32) -> Result<T, UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match self {
            UTm::Sort(l) => mk(Tm::Sort(l.to_level()?)),
            UTm::Var(i) => mk(Tm::Var(*i)),
            UTm::Const(g, ls) => {
                let lv = ls.iter().map(ULevel::to_level).collect::<Result<Vec<_>, _>>()?;
                mk(Tm::Const(*g, lv.into()))
            }
            UTm::Ctor(g, c, ls) => {
                let lv = ls.iter().map(ULevel::to_level).collect::<Result<Vec<_>, _>>()?;
                mk(Tm::Ctor(*g, *c, lv.into()))
            }
            UTm::Rec(g, ls) => {
                let lv = ls.iter().map(ULevel::to_level).collect::<Result<Vec<_>, _>>()?;
                mk(Tm::Rec(*g, lv.into()))
            }
            UTm::Pi(a, b) => mk(Tm::Pi(a.to_tm_inner(d)?, b.to_tm_inner(d)?)),
            UTm::Lam(a, b) => mk(Tm::Lam(a.to_tm_inner(d)?, b.to_tm_inner(d)?)),
            UTm::App(f, a) => mk(Tm::App(f.to_tm_inner(d)?, a.to_tm_inner(d)?)),
            UTm::Let(a, v, b) => mk(Tm::Let(a.to_tm_inner(d)?, v.to_tm_inner(d)?, b.to_tm_inner(d)?)),
            UTm::Fix(a, b) => mk(Tm::Fix(a.to_tm_inner(d)?, b.to_tm_inner(d)?)),
            UTm::Meta(m, _) => {
                return Err(UnifyError::unsolved(format!(
                    "unsolved term metavariable ?{}",
                    m.0
                )));
            }
            UTm::SelfInd => mk(Tm::SelfInd),
        })
    }

    pub fn collect_level_metas_ordered(&self, out: &mut Vec<LevelMeta>) {
        match self {
            UTm::Sort(l) => l.collect_metas_ordered(out),
            UTm::Var(_) | UTm::SelfInd => {}
            UTm::Const(_, ls) | UTm::Ctor(_, _, ls) | UTm::Rec(_, ls) => {
                for l in ls {
                    l.collect_metas_ordered(out);
                }
            }
            UTm::Pi(a, b) | UTm::Lam(a, b) | UTm::App(a, b) | UTm::Fix(a, b) => {
                a.collect_level_metas_ordered(out);
                b.collect_level_metas_ordered(out);
            }
            UTm::Let(a, v, b) => {
                a.collect_level_metas_ordered(out);
                v.collect_level_metas_ordered(out);
                b.collect_level_metas_ordered(out);
            }
            UTm::Meta(_, args) => {
                for a in args {
                    a.collect_level_metas_ordered(out);
                }
            }
        }
    }

    pub fn collect_metas(&self, tmetas: &mut BTreeSet<TermMeta>, lmetas: &mut BTreeSet<LevelMeta>) {
        match self {
            UTm::Sort(l) => l.collect_metas(lmetas),
            UTm::Var(_) | UTm::SelfInd => {}
            UTm::Const(_, ls) | UTm::Ctor(_, _, ls) | UTm::Rec(_, ls) => {
                for l in ls {
                    l.collect_metas(lmetas);
                }
            }
            UTm::Pi(a, b) | UTm::Lam(a, b) | UTm::App(a, b) | UTm::Fix(a, b) => {
                a.collect_metas(tmetas, lmetas);
                b.collect_metas(tmetas, lmetas);
            }
            UTm::Let(a, v, b) => {
                a.collect_metas(tmetas, lmetas);
                v.collect_metas(tmetas, lmetas);
                b.collect_metas(tmetas, lmetas);
            }
            UTm::Meta(m, args) => {
                tmetas.insert(*m);
                for a in args {
                    a.collect_metas(tmetas, lmetas);
                }
            }
        }
    }

    pub fn has_any_meta(&self) -> bool {
        match self {
            UTm::Sort(l) => l.has_meta(),
            UTm::Var(_) | UTm::SelfInd => false,
            UTm::Const(_, ls) | UTm::Ctor(_, _, ls) | UTm::Rec(_, ls) => ls.iter().any(ULevel::has_meta),
            UTm::Pi(a, b) | UTm::Lam(a, b) | UTm::App(a, b) | UTm::Fix(a, b) => {
                a.has_any_meta() || b.has_any_meta()
            }
            UTm::Let(a, v, b) => a.has_any_meta() || v.has_any_meta() || b.has_any_meta(),
            UTm::Meta(..) => true,
        }
    }

    pub fn contains_term_meta(&self, target: TermMeta) -> bool {
        match self {
            UTm::Sort(_) | UTm::Var(_) | UTm::Const(..) | UTm::Ctor(..) | UTm::Rec(..) | UTm::SelfInd => {
                false
            }
            UTm::Pi(a, b) | UTm::Lam(a, b) | UTm::App(a, b) | UTm::Fix(a, b) => {
                a.contains_term_meta(target) || b.contains_term_meta(target)
            }
            UTm::Let(a, v, b) => {
                a.contains_term_meta(target)
                    || v.contains_term_meta(target)
                    || b.contains_term_meta(target)
            }
            UTm::Meta(m, args) => *m == target || args.iter().any(|a| a.contains_term_meta(target)),
        }
    }

    pub fn shift(&self, by: u32, cutoff: u32, d: u32) -> Result<UTm, UnifyError> {
        if by == 0 {
            return Ok(self.clone());
        }
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match self {
            UTm::Var(i) if *i >= cutoff => UTm::Var(
                i.checked_add(by)
                    .ok_or_else(|| UnifyError::unify("de Bruijn variable overflow"))?,
            ),
            UTm::Var(_) | UTm::Sort(_) | UTm::Const(..) | UTm::Ctor(..) | UTm::Rec(..) | UTm::SelfInd => {
                self.clone()
            }
            UTm::Pi(a, b) => UTm::Pi(
                Box::new(a.shift(by, cutoff, d)?),
                Box::new(b.shift(by, cutoff + 1, d)?),
            ),
            UTm::Lam(a, b) => UTm::Lam(
                Box::new(a.shift(by, cutoff, d)?),
                Box::new(b.shift(by, cutoff + 1, d)?),
            ),
            UTm::Fix(a, b) => UTm::Fix(
                Box::new(a.shift(by, cutoff, d)?),
                Box::new(b.shift(by, cutoff + 1, d)?),
            ),
            UTm::App(f, a) => UTm::App(Box::new(f.shift(by, cutoff, d)?), Box::new(a.shift(by, cutoff, d)?)),
            UTm::Let(a, v, b) => UTm::Let(
                Box::new(a.shift(by, cutoff, d)?),
                Box::new(v.shift(by, cutoff, d)?),
                Box::new(b.shift(by, cutoff + 1, d)?),
            ),
            UTm::Meta(m, args) => UTm::Meta(
                *m,
                args.iter()
                    .map(|a| a.shift(by, cutoff, d))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
        })
    }

    pub fn subst(&self, k: u32, arg: &UTm, d: u32) -> Result<UTm, UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match self {
            UTm::Var(i) if *i == k => arg.shift(k, 0, d)?,
            UTm::Var(i) if *i > k => UTm::Var(i - 1),
            UTm::Var(_) | UTm::Sort(_) | UTm::Const(..) | UTm::Ctor(..) | UTm::Rec(..) | UTm::SelfInd => {
                self.clone()
            }
            UTm::Pi(a, b) => UTm::Pi(
                Box::new(a.subst(k, arg, d)?),
                Box::new(b.subst(k + 1, arg, d)?),
            ),
            UTm::Lam(a, b) => UTm::Lam(
                Box::new(a.subst(k, arg, d)?),
                Box::new(b.subst(k + 1, arg, d)?),
            ),
            UTm::Fix(a, b) => UTm::Fix(
                Box::new(a.subst(k, arg, d)?),
                Box::new(b.subst(k + 1, arg, d)?),
            ),
            UTm::App(f, a) => UTm::App(Box::new(f.subst(k, arg, d)?), Box::new(a.subst(k, arg, d)?)),
            UTm::Let(a, v, b) => UTm::Let(
                Box::new(a.subst(k, arg, d)?),
                Box::new(v.subst(k, arg, d)?),
                Box::new(b.subst(k + 1, arg, d)?),
            ),
            UTm::Meta(m, args) => UTm::Meta(
                *m,
                args.iter()
                    .map(|a| a.subst(k, arg, d))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
        })
    }

    /// How many nodes `self` has, levels included, once every `Var(at)` weighs `with` nodes.
    fn weight(&self, at: Option<u32>, with: u64) -> u64 {
        let under = at.map(|k| k + 1);
        let levels = |ls: &[ULevel]| ls.iter().fold(0u64, |n, l| n.saturating_add(l.weight()));
        let below = match self {
            UTm::Var(i) if Some(*i) == at => return with,
            UTm::Var(_) | UTm::SelfInd => 0,
            UTm::Sort(l) => l.weight(),
            UTm::Const(_, ls) | UTm::Ctor(_, _, ls) | UTm::Rec(_, ls) => levels(ls),
            UTm::Pi(a, b) | UTm::Lam(a, b) | UTm::Fix(a, b) => {
                a.weight(at, with).saturating_add(b.weight(under, with))
            }
            UTm::App(f, a) => f.weight(at, with).saturating_add(a.weight(at, with)),
            UTm::Let(a, v, b) => a
                .weight(at, with)
                .saturating_add(v.weight(at, with))
                .saturating_add(b.weight(under, with)),
            UTm::Meta(_, args) => args.iter().fold(0u64, |n, a| n.saturating_add(a.weight(at, with))),
        };
        below.saturating_add(1)
    }

    /// [`Self::inst`], paid for before anything is built.
    fn inst_paid(&self, arg: &UTm, steps: &mut u64) -> Result<UTm, UnifyError> {
        let nodes = self.weight(Some(0), arg.weight(None, 0));
        *steps = steps.saturating_add(nodes.saturating_mul(LEVEL_NODE_STEPS) - 1);
        tick(steps).map_err(UnifyError::unify)?;
        self.inst(arg)
    }

    /// [`Self::from_tm`], paid for before anything is built: `t` shares its nodes, the result
    /// does not.
    pub(crate) fn from_tm_paid(t: &T, steps: &mut u64) -> Result<UTm, UnifyError> {
        pay_unshared(t, 0, steps).map_err(UnifyError::unify)?;
        Ok(UTm::from_tm(t))
    }

    pub fn inst(&self, arg: &UTm) -> Result<UTm, UnifyError> {
        self.subst(0, arg, 0)
    }

    fn inst_univ(&self, ls: &[ULevel], d: u32, steps: &mut u64) -> Result<UTm, UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match self {
            UTm::Sort(l) => UTm::Sort(l.inst_params(ls, 0, steps)?),
            UTm::Const(g, v) => UTm::Const(
                *g,
                v.iter().map(|l| l.inst_params(ls, 0, steps)).collect::<Result<Vec<_>, _>>()?,
            ),
            UTm::Ctor(g, c, v) => UTm::Ctor(
                *g,
                *c,
                v.iter().map(|l| l.inst_params(ls, 0, steps)).collect::<Result<Vec<_>, _>>()?,
            ),
            UTm::Rec(g, v) => UTm::Rec(
                *g,
                v.iter().map(|l| l.inst_params(ls, 0, steps)).collect::<Result<Vec<_>, _>>()?,
            ),
            UTm::Var(_) | UTm::SelfInd => self.clone(),
            UTm::Pi(a, b) => UTm::Pi(Box::new(a.inst_univ(ls, d, steps)?), Box::new(b.inst_univ(ls, d, steps)?)),
            UTm::Lam(a, b) => UTm::Lam(Box::new(a.inst_univ(ls, d, steps)?), Box::new(b.inst_univ(ls, d, steps)?)),
            UTm::Fix(a, b) => UTm::Fix(Box::new(a.inst_univ(ls, d, steps)?), Box::new(b.inst_univ(ls, d, steps)?)),
            UTm::App(f, a) => UTm::App(Box::new(f.inst_univ(ls, d, steps)?), Box::new(a.inst_univ(ls, d, steps)?)),
            UTm::Let(a, v, b) => UTm::Let(
                Box::new(a.inst_univ(ls, d, steps)?),
                Box::new(v.inst_univ(ls, d, steps)?),
                Box::new(b.inst_univ(ls, d, steps)?),
            ),
            UTm::Meta(m, args) => UTm::Meta(
                *m,
                args.iter()
                    .map(|a| a.inst_univ(ls, d, steps))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
        })
    }
}

/// Whether an attempted comparison fits; an unfinished or ambiguous one is an error.
pub(crate) fn fits(r: Result<(), UnifyError>) -> Result<bool, UnifyError> {
    match r {
        Ok(()) => Ok(true),
        Err(e) if e.undecided() || e.code == "E-GEN-AMBIGUOUS" => Err(e),
        Err(_) => Ok(false),
    }
}

fn format_unsolved(tmetas: &BTreeSet<TermMeta>, lmetas: &BTreeSet<LevelMeta>) -> UnifyError {
    let mut parts: Vec<String> = Vec::new();
    for m in lmetas {
        parts.push(format!("?u{}", m.0));
    }
    for m in tmetas {
        parts.push(format!("?{}", m.0));
    }
    UnifyError::unsolved(format!("unsolved metavariable(s): {}", parts.join(", ")))
}

/// Shift down (`by`) every free variable `>= cutoff + by`; reject any free
/// variable in `[cutoff, cutoff + by)` with `E-GEN-SCOPE`.
fn unshift_checked_utm(t: &UTm, by: u32, cutoff: u32, d: u32, meta: TermMeta) -> Result<UTm, UnifyError> {
    if by == 0 {
        return Ok(t.clone());
    }
    let d = deeper(d).map_err(UnifyError::unify)?;
    Ok(match t {
        UTm::Var(i) if *i >= cutoff + by => UTm::Var(*i - by),
        UTm::Var(i) if *i >= cutoff => {
            return Err(UnifyError::scope(format!(
                "metavariable ?{} cannot capture escaping local variable Var({}) bound inside its scope",
                meta.0,
                i - cutoff
            )));
        }
        UTm::Var(_) | UTm::Sort(_) | UTm::Const(..) | UTm::Ctor(..) | UTm::Rec(..) | UTm::SelfInd => {
            t.clone()
        }
        UTm::Pi(a, b) => UTm::Pi(
            Box::new(unshift_checked_utm(a, by, cutoff, d, meta)?),
            Box::new(unshift_checked_utm(b, by, cutoff + 1, d, meta)?),
        ),
        UTm::Lam(a, b) => UTm::Lam(
            Box::new(unshift_checked_utm(a, by, cutoff, d, meta)?),
            Box::new(unshift_checked_utm(b, by, cutoff + 1, d, meta)?),
        ),
        UTm::Fix(a, b) => UTm::Fix(
            Box::new(unshift_checked_utm(a, by, cutoff, d, meta)?),
            Box::new(unshift_checked_utm(b, by, cutoff + 1, d, meta)?),
        ),
        UTm::App(f, a) => UTm::App(
            Box::new(unshift_checked_utm(f, by, cutoff, d, meta)?),
            Box::new(unshift_checked_utm(a, by, cutoff, d, meta)?),
        ),
        UTm::Let(a, v, b) => UTm::Let(
            Box::new(unshift_checked_utm(a, by, cutoff, d, meta)?),
            Box::new(unshift_checked_utm(v, by, cutoff, d, meta)?),
            Box::new(unshift_checked_utm(b, by, cutoff + 1, d, meta)?),
        ),
        UTm::Meta(m, args) => UTm::Meta(
            *m,
            args.iter()
                .map(|a| unshift_checked_utm(a, by, cutoff, d, meta))
                .collect::<Result<Vec<_>, _>>()?,
        ),
    })
}

/// Invert `rhs` over a Miller pattern spine `spine_vars` (distinct `Var(k)`s at
/// `cur_ctx_len`) into the body of a lambda living at `meta_ctx_len` under
/// `spine_vars.len()` bound variables.
fn invert_miller_pattern(
    t: &UTm,
    spine_vars: &[u32],
    cur_ctx_len: usize,
    meta_ctx_len: usize,
    depth: u32,
    meta: TermMeta,
) -> Result<UTm, UnifyError> {
    let _ = deeper(depth).map_err(UnifyError::unify)?;
    let n = spine_vars.len() as u32;
    let delta = cur_ctx_len
        .checked_sub(meta_ctx_len)
        .ok_or_else(|| UnifyError::scope(format!("metavariable ?{} used outside its creation context", meta.0)))?
        as u32;
    Ok(match t {
        UTm::Var(v) => {
            if *v < depth {
                // Locally bound inside `rhs`.
                UTm::Var(*v)
            } else {
                let v0 = *v - depth;
                if let Some(pos) = spine_vars.iter().position(|&k| k == v0) {
                    // Captured by Miller pattern parameter `pos`.
                    UTm::Var((n - 1 - pos as u32) + depth)
                } else if v0 >= delta {
                    // Free variable older than `?m`'s creation context.
                    UTm::Var((v0 - delta) + n + depth)
                } else {
                    return Err(UnifyError::scope(format!(
                        "metavariable ?{} cannot capture local variable Var({}) outside its Miller pattern",
                        meta.0, v0
                    )));
                }
            }
        }
        UTm::Sort(_) | UTm::Const(..) | UTm::Ctor(..) | UTm::Rec(..) | UTm::SelfInd => t.clone(),
        UTm::Pi(a, b) => UTm::Pi(
            Box::new(invert_miller_pattern(a, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
            Box::new(invert_miller_pattern(b, spine_vars, cur_ctx_len, meta_ctx_len, depth + 1, meta)?),
        ),
        UTm::Lam(a, b) => UTm::Lam(
            Box::new(invert_miller_pattern(a, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
            Box::new(invert_miller_pattern(b, spine_vars, cur_ctx_len, meta_ctx_len, depth + 1, meta)?),
        ),
        UTm::Fix(a, b) => UTm::Fix(
            Box::new(invert_miller_pattern(a, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
            Box::new(invert_miller_pattern(b, spine_vars, cur_ctx_len, meta_ctx_len, depth + 1, meta)?),
        ),
        UTm::App(f, a) => UTm::App(
            Box::new(invert_miller_pattern(f, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
            Box::new(invert_miller_pattern(a, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
        ),
        UTm::Let(a, v, b) => UTm::Let(
            Box::new(invert_miller_pattern(a, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
            Box::new(invert_miller_pattern(v, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta)?),
            Box::new(invert_miller_pattern(b, spine_vars, cur_ctx_len, meta_ctx_len, depth + 1, meta)?),
        ),
        UTm::Meta(m, args) => UTm::Meta(
            *m,
            args.iter()
                .map(|a| invert_miller_pattern(a, spine_vars, cur_ctx_len, meta_ctx_len, depth, meta))
                .collect::<Result<Vec<_>, _>>()?,
        ),
    })
}

/// If `args` consists exclusively of distinct de Bruijn variables, return them.
fn as_miller_pattern(args: &[UTm]) -> Option<Vec<u32>> {
    let mut vars = Vec::with_capacity(args.len());
    let mut seen = BTreeSet::new();
    for a in args {
        let UTm::Var(k) = a else {
            return None;
        };
        if !seen.insert(*k) {
            return None;
        }
        vars.push(*k);
    }
    Some(vars)
}

// ---------------------------------------------------------------------------
// MetaCtx: state + unification + level solving + zonking
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct TermMetaEntry {
    ctx_len: usize,
    expected_ty: UTm,
    solution: Option<UTm>,
    /// Where the variables stand that the solution may not use.
    unseen: BTreeSet<usize>,
    /// Optional human-readable diagnostic label (e.g. implicit parameter name & callee).
    label: Option<String>,
}

/// Elaborator-side metavariable context.
///
/// Supports lightweight snapshotting (`clone`) for Rule A1 ambiguity checks
/// (without ever backtracking silently during unification).
#[derive(Clone, Debug, Default)]
pub(crate) struct MetaCtx {
    level_sols: Vec<Option<ULevel>>,
    term_metas: Vec<TermMetaEntry>,
}

impl MetaCtx {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh_level_meta(&mut self) -> LevelMeta {
        let id = self.level_sols.len() as u32;
        self.level_sols.push(None);
        LevelMeta(id)
    }

    /// Allocate a fresh term metavariable valid in a local context of length
    /// `ctx_len` with expected type `expected_ty`.
    pub fn fresh_term_meta(&mut self, ctx_len: usize, expected_ty: UTm) -> TermMeta {
        let id = self.term_metas.len() as u32;
        self.term_metas.push(TermMetaEntry {
            ctx_len,
            expected_ty,
            solution: None,
            unseen: BTreeSet::new(),
            label: None,
        });
        TermMeta(id)
    }

    /// Attach a human-readable diagnostic label (such as an implicit parameter site) to `m`.
    pub fn set_term_meta_label(&mut self, m: TermMeta, label: String) {
        if let Some(entry) = self.term_metas.get_mut(m.0 as usize) {
            entry.label = Some(label);
        }
    }

    /// Whoever wrote `m` cannot see the variables that stand at `unseen`.
    pub fn hide_from(&mut self, m: TermMeta, unseen: &BTreeSet<usize>) {
        if let Some(entry) = self.term_metas.get_mut(m.0 as usize) {
            let len = entry.ctx_len;
            entry.unseen.extend(unseen.iter().filter(|at| **at < len));
        }
    }

    pub fn term_meta_count(&self) -> usize {
        self.term_metas.len()
    }

    pub fn term_meta_ty(&self, m: TermMeta) -> Option<&UTm> {
        self.term_metas.get(m.0 as usize).map(|e| &e.expected_ty)
    }

    pub fn term_meta_ctx_len(&self, m: TermMeta) -> Option<usize> {
        self.term_metas.get(m.0 as usize).map(|e| e.ctx_len)
    }

    pub fn assign_term_meta(&mut self, m: TermMeta, sol: UTm) -> Result<(), UnifyError> {
        let entry = self
            .term_metas
            .get(m.0 as usize)
            .ok_or_else(|| UnifyError::unify(format!("unknown term metavariable ?{}", m.0)))?;
        if entry.solution.is_some() {
            return Err(UnifyError::unify(format!("term metavariable ?{} is already solved", m.0)));
        }
        let z = self.zonk_utm_at(&sol, entry.ctx_len)?;
        if z.contains_term_meta(m) {
            return Err(UnifyError::occurs(format!(
                "occurs check failed: ?{} occurs in its own solution",
                m.0
            )));
        }
        if !entry.unseen.is_empty() {
            let (unseen, len) = (entry.unseen.clone(), entry.ctx_len);
            for at in &unseen {
                unshift_checked_utm(&z, 1, (len - 1 - at) as u32, 0, m)?;
            }
            let (mut inside, mut levels) = (BTreeSet::new(), BTreeSet::new());
            z.collect_metas(&mut inside, &mut levels);
            for part in inside {
                self.hide_from(part, &unseen);
            }
        }
        self.term_metas[m.0 as usize].solution = Some(z);
        Ok(())
    }

    /// Generalize unsolved `LevelMeta`s appearing in the given signature roots
    /// (in deterministic left-to-right order) to fresh `Level::Param`s.
    /// Any unsolved `LevelMeta` appearing only outside `sig_roots` remains
    /// unsolved so zonking fails closed (`E-GEN-UNSOLVED-META`).
    pub fn generalize_level_metas(
        &mut self,
        sig_roots: &[(&UTm, usize)],
        existing_univs: &mut Vec<String>,
    ) {
        let mut order: Vec<LevelMeta> = Vec::new();
        for (root, ctx_len) in sig_roots {
            if let Ok(z) = self.zonk_utm_at(root, *ctx_len) {
                z.collect_level_metas_ordered(&mut order);
            } else {
                root.collect_level_metas_ordered(&mut order);
            }
        }
        let mut next_idx = existing_univs.len();
        for m in order {
            if self.level_sols.get(m.0 as usize).and_then(|s| s.as_ref()).is_some() {
                continue;
            }
            let mut candidate = format!("u{next_idx}");
            let mut bump = next_idx;
            while existing_univs.iter().any(|u| u == &candidate) {
                bump += 1;
                candidate = format!("u{bump}");
            }
            let Ok(idx16) = u16::try_from(next_idx) else {
                break;
            };
            if self.assign_level_meta(m, ULevel::Param(idx16)).is_ok() {
                existing_univs.push(candidate);
                next_idx += 1;
            }
        }
    }

    pub fn assign_level_meta(&mut self, m: LevelMeta, sol: ULevel) -> Result<(), UnifyError> {
        if m.0 as usize >= self.level_sols.len() {
            return Err(UnifyError::unify(format!("unknown level metavariable ?u{}", m.0)));
        }
        if self.level_sols[m.0 as usize].is_some() {
            return Err(UnifyError::unify(format!("level metavariable ?u{} is already solved", m.0)));
        }
        let z = self.zonk_ulevel(&sol).normalize();
        if z.contains_meta(m) {
            return Err(UnifyError::occurs(format!(
                "occurs check failed: ?u{} occurs in its own solution",
                m.0
            )));
        }
        self.level_sols[m.0 as usize] = Some(z);
        Ok(())
    }

    // -------------------------------------------------------- zonking

    /// Substitute all currently solved level metas (leaving unsolved metas intact).
    pub fn zonk_ulevel(&self, l: &ULevel) -> ULevel {
        self.zonk_ulevel_inner(l, 0)
    }

    fn zonk_ulevel_inner(&self, l: &ULevel, d: u32) -> ULevel {
        if d >= MAX_DEPTH {
            return l.clone();
        }
        match l {
            ULevel::Zero | ULevel::Param(_) => l.clone(),
            ULevel::Meta(m) => match self.level_sols.get(m.0 as usize).and_then(|s| s.as_ref()) {
                Some(sol) => self.zonk_ulevel_inner(sol, d + 1),
                None => l.clone(),
            },
            ULevel::Succ(a) => ULevel::succ(self.zonk_ulevel_inner(a, d + 1)),
            ULevel::Max(a, b) => ULevel::max(
                self.zonk_ulevel_inner(a, d + 1),
                self.zonk_ulevel_inner(b, d + 1),
            ),
            ULevel::IMax(a, b) => ULevel::imax(
                self.zonk_ulevel_inner(a, d + 1),
                self.zonk_ulevel_inner(b, d + 1),
            ),
        }
    }

    /// Zonk a [`ULevel`] into a concrete kernel `Level`, failing with
    /// `E-GEN-UNSOLVED-META` if any level metavariable remains unsolved.
    pub fn zonk_level(&self, l: &ULevel) -> Result<Level, UnifyError> {
        self.zonk_ulevel(l).normalize().to_level()
    }

    /// Substitute all currently solved term/level metas in `t` at local context
    /// depth `cur_ctx_len` (leaving unsolved metas intact).
    pub fn zonk_utm_at(&self, t: &UTm, cur_ctx_len: usize) -> Result<UTm, UnifyError> {
        self.zonk_utm_inner(t, cur_ctx_len, 0)
    }

    fn zonk_utm_inner(&self, t: &UTm, cur_ctx_len: usize, d: u32) -> Result<UTm, UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        Ok(match t {
            UTm::Sort(l) => UTm::Sort(self.zonk_ulevel(l).normalize()),
            UTm::Var(_) | UTm::SelfInd => t.clone(),
            UTm::Const(g, ls) => {
                UTm::Const(*g, ls.iter().map(|l| self.zonk_ulevel(l).normalize()).collect())
            }
            UTm::Ctor(g, c, ls) => {
                UTm::Ctor(*g, *c, ls.iter().map(|l| self.zonk_ulevel(l).normalize()).collect())
            }
            UTm::Rec(g, ls) => {
                UTm::Rec(*g, ls.iter().map(|l| self.zonk_ulevel(l).normalize()).collect())
            }
            UTm::Pi(a, b) => UTm::Pi(
                Box::new(self.zonk_utm_inner(a, cur_ctx_len, d)?),
                Box::new(self.zonk_utm_inner(b, cur_ctx_len + 1, d)?),
            ),
            UTm::Lam(a, b) => UTm::Lam(
                Box::new(self.zonk_utm_inner(a, cur_ctx_len, d)?),
                Box::new(self.zonk_utm_inner(b, cur_ctx_len + 1, d)?),
            ),
            UTm::Fix(a, b) => UTm::Fix(
                Box::new(self.zonk_utm_inner(a, cur_ctx_len, d)?),
                Box::new(self.zonk_utm_inner(b, cur_ctx_len + 1, d)?),
            ),
            UTm::App(f, a) => UTm::App(
                Box::new(self.zonk_utm_inner(f, cur_ctx_len, d)?),
                Box::new(self.zonk_utm_inner(a, cur_ctx_len, d)?),
            ),
            UTm::Let(a, v, b) => UTm::Let(
                Box::new(self.zonk_utm_inner(a, cur_ctx_len, d)?),
                Box::new(self.zonk_utm_inner(v, cur_ctx_len, d)?),
                Box::new(self.zonk_utm_inner(b, cur_ctx_len + 1, d)?),
            ),
            UTm::Meta(m, args) => {
                let zargs = args
                    .iter()
                    .map(|a| self.zonk_utm_inner(a, cur_ctx_len, d))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(entry) = self.term_metas.get(m.0 as usize) {
                    if let Some(sol) = &entry.solution {
                        let zsol = self.zonk_utm_inner(sol, entry.ctx_len, d)?;
                        let delta = cur_ctx_len.checked_sub(entry.ctx_len).ok_or_else(|| {
                            UnifyError::scope(format!(
                                "metavariable ?{} zonked outside its creation context",
                                m.0
                            ))
                        })? as u32;
                        let lifted = zsol.shift(delta, 0, d)?;
                        let mut applied = lifted;
                        for a in zargs {
                            applied = beta_apply_one(applied, a, d)?;
                        }
                        return Ok(applied);
                    }
                }
                UTm::Meta(*m, zargs)
            }
        })
    }

    /// Zonk a [`UTm`] into a concrete kernel `T` at local context depth
    /// `cur_ctx_len`, failing closed with `E-GEN-UNSOLVED-META` if any meta
    /// remains unsolved.
    pub fn zonk_tm_at(&self, t: &UTm, cur_ctx_len: usize) -> Result<T, UnifyError> {
        let z = self.zonk_utm_at(t, cur_ctx_len)?;
        z.to_tm().map_err(|e| {
            if e.code != "E-GEN-UNSOLVED-META" {
                return e;
            }
            let mut tmetas = BTreeSet::new();
            let mut lmetas = BTreeSet::new();
            z.collect_metas(&mut tmetas, &mut lmetas);
            let mut notes = Vec::new();
            for m in &tmetas {
                if let Some(Some(lbl)) = self.term_metas.get(m.0 as usize).map(|ent| &ent.label) {
                    notes.push(format!("?{} ({lbl})", m.0));
                }
            }
            if notes.is_empty() {
                e
            } else {
                UnifyError::unsolved(format!(
                    "规则 A1 无法唯一确定隐式参数或空洞：{}；请补充类型注解或使用 `(@ 词)` 显式传参 ({})",
                    notes.join("、"),
                    e.msg
                ))
            }
        })
    }

    /// Convenience wrapper for zonking a [`UTm`] in the empty (closed) context.
    #[cfg(test)]
    pub fn zonk_tm(&self, t: &UTm) -> Result<T, UnifyError> {
        self.zonk_tm_at(t, 0)
    }

    // -------------------------------------------------------- level unification

    /// Solve a universe-level constraint `a = b`.
    ///
    /// Rules:
    /// - Identical normalized terms succeed.
    /// - Direct `?u = L` or `L = ?u` solves with occurs check.
    /// - `Succ a = Succ b` solves `a = b`.
    /// - `IMax a1 a2 = IMax b1 b2` solves structurally `(a1 = b1, a2 = b2)`.
    /// - `Max a1 a2 = Max b1 b2` checks direct and swapped pairings; if both
    ///   succeed with distinct meta assignments, rejects with `E-GEN-AMBIGUOUS`.
    /// - Ground levels use the exact `daoli_wen_li::level::level_eq` procedure.
    /// - Any remaining ambiguous meta constraint rejects with `E-GEN-AMBIGUOUS`.
    pub fn unify_level(&mut self, a: &ULevel, b: &ULevel) -> Result<(), UnifyError> {
        self.unify_level_inner(a, b, 0)
    }

    fn unify_level_inner(&mut self, a: &ULevel, b: &ULevel, d: u32) -> Result<(), UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        let a = self.zonk_ulevel(a).normalize();
        let b = self.zonk_ulevel(b).normalize();

        if a == b {
            return Ok(());
        }
        if !a.has_meta() && !b.has_meta() {
            let la = a.to_level()?;
            let lb = b.to_level()?;
            if levels_eq(&la, &lb)? {
                return Ok(());
            }
            return Err(UnifyError::unify(format!("universe level mismatch: {:?} != {:?}", la, lb)));
        }

        match (&a, &b) {
            (ULevel::Meta(m), rhs) => self.assign_level_meta(*m, rhs.clone()),
            (lhs, ULevel::Meta(m)) => self.assign_level_meta(*m, lhs.clone()),
            (ULevel::Succ(x), ULevel::Succ(y)) => self.unify_level_inner(x, y, d),
            (ULevel::Succ(_), ULevel::Zero) | (ULevel::Zero, ULevel::Succ(_)) => {
                Err(UnifyError::unify(format!("universe level mismatch: {:?} != {:?}", a, b)))
            }
            (ULevel::IMax(a1, a2), ULevel::IMax(b1, b2)) => {
                self.unify_level_inner(a1, b1, d)?;
                self.unify_level_inner(a2, b2, d)
            }
            (ULevel::Max(a1, a2), ULevel::Max(b1, b2)) => {
                let mut direct = self.clone();
                let direct_ok = direct
                    .unify_level_inner(a1, b1, d)
                    .and_then(|()| direct.unify_level_inner(a2, b2, d));
                let direct_ok = fits(direct_ok)?;

                let mut swapped = self.clone();
                let swapped_ok = swapped
                    .unify_level_inner(a1, b2, d)
                    .and_then(|()| swapped.unify_level_inner(a2, b1, d));
                let swapped_ok = fits(swapped_ok)?;

                match (direct_ok, swapped_ok) {
                    (true, false) => {
                        *self = direct;
                        Ok(())
                    }
                    (false, true) => {
                        *self = swapped;
                        Ok(())
                    }
                    (true, true) => {
                        if direct.level_sols == swapped.level_sols {
                            *self = direct;
                            Ok(())
                        } else {
                            Err(UnifyError::ambiguous(format!(
                                "ambiguous max-level constraint: {:?} = {:?} admits two distinct solutions",
                                a, b
                            )))
                        }
                    }
                    (false, false) => Err(UnifyError::unify(format!(
                        "universe level mismatch: {:?} != {:?}",
                        a, b
                    ))),
                }
            }
            _ => Err(UnifyError::ambiguous(format!(
                "ambiguous or unsupported universe level constraint: {:?} = {:?}",
                a, b
            ))),
        }
    }

    // -------------------------------------------------------- term unification

    /// First-order Miller pattern unification over `UTm`, with bounded
    /// transparent unfolding (`Shown` definitions only) via `Sem`.
    ///
    /// Does not backtrack or guess. On error, `self` is left untouched (rolled
    /// back to its pre-call snapshot) so callers can probe candidates cleanly.
    pub fn unify_tm(
        &mut self,
        sem: &mut Sem,
        ctx: &[Entry],
        lhs: &UTm,
        rhs: &UTm,
    ) -> Result<(), UnifyError> {
        self.unify_tm_with_budget(sem, ctx, lhs, rhs, MAX_UNIFY_UNFOLD_STEPS)
    }

    /// Strict first-order Miller pattern unification with zero transparent
    /// unfolding (used by rewrite Step A before falling back to Step B).
    pub fn unify_tm_strict(
        &mut self,
        sem: &mut Sem,
        ctx: &[Entry],
        lhs: &UTm,
        rhs: &UTm,
    ) -> Result<(), UnifyError> {
        self.unify_tm_with_budget(sem, ctx, lhs, rhs, 0)
    }

    fn unify_tm_with_budget(
        &mut self,
        sem: &mut Sem,
        ctx: &[Entry],
        lhs: &UTm,
        rhs: &UTm,
        max_unfolds: u32,
    ) -> Result<(), UnifyError> {
        let mut work = self.clone();
        let mut ctx_buf = ctx.to_vec();
        let mut unfolds = 0u32;
        work.unify_tm_inner(sem, &mut ctx_buf, lhs, rhs, 0, &mut unfolds, max_unfolds)?;
        *self = work;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn unify_tm_inner(
        &mut self,
        sem: &mut Sem,
        ctx: &mut Vec<Entry>,
        lhs: &UTm,
        rhs: &UTm,
        d: u32,
        unfolds: &mut u32,
        max_unfolds: u32,
    ) -> Result<(), UnifyError> {
        let d = deeper(d).map_err(UnifyError::unify)?;
        sem.tick().map_err(UnifyError::unify)?;

        let l = self.zonk_utm_at(lhs, ctx.len())?;
        let r = self.zonk_utm_at(rhs, ctx.len())?;

        if l == r {
            return Ok(());
        }

        // Fast-path: check meta head on either side (never unfold a meta head).
        let (lh, largs) = l.spine();
        let (rh, rargs) = r.spine();
        if let UTm::Meta(m, margs) = &lh {
            if let UTm::Meta(m2, margs2) = &rh {
                if m == m2 {
                    let mut all_l = margs.clone();
                    all_l.extend(largs.clone());
                    let mut all_r = margs2.clone();
                    all_r.extend(rargs.clone());
                    if all_l == all_r {
                        return Ok(());
                    }
                    // Same unsolved meta with different spines (including arity): do not guess!
                    return Err(UnifyError::ambiguous(format!(
                        "cannot unambiguously unify ?{} with itself on distinct arguments",
                        m.0
                    )));
                }
            }
            let mut full_args = margs.clone();
            full_args.extend(largs);
            return self.solve_meta_eq(sem, ctx, *m, &full_args, &r);
        }
        if let UTm::Meta(m, margs) = &rh {
            let mut full_args = margs.clone();
            full_args.extend(rargs);
            return self.solve_meta_eq(sem, ctx, *m, &full_args, &l);
        }

        // Attempt rigid / structural matching first (snapshot so a failed
        // rigid match on a `Shown` constant can cleanly fall back to WHNF).
        let mut structural = self.clone();
        let mut ctx_struct = ctx.clone();
        let mut unf_struct = *unfolds;
        let mismatch = match structural
            .try_unify_structural(sem, &mut ctx_struct, &l, &r, d, &mut unf_struct, max_unfolds)
        {
            Ok(()) => {
                *self = structural;
                *unfolds = unf_struct;
                return Ok(());
            }
            Err(e) => e,
        };

        // Try one transparent WHNF step on lhs or rhs (never unfolding `Hidden`/`Opaque`).
        if *unfolds < max_unfolds {
            if let Some(l_next) = whnf_step_utm(sem, ctx, &l)? {
                *unfolds += 1;
                return self.unify_tm_inner(sem, ctx, &l_next, &r, d, unfolds, max_unfolds);
            }
            if let Some(r_next) = whnf_step_utm(sem, ctx, &r)? {
                *unfolds += 1;
                return self.unify_tm_inner(sem, ctx, &l, &r_next, d, unfolds, max_unfolds);
            }
        }

        // A strict comparison (no unfolding allowed) is complete as it is. One that was allowed to
        // unfold and ran out is not.
        if max_unfolds > 0
            && *unfolds >= max_unfolds
            && (whnf_step_utm(sem, ctx, &l)?.is_some() || whnf_step_utm(sem, ctx, &r)?.is_some())
        {
            return Err(UnifyError::unify(UNFOLDS_SPENT));
        }

        // Nothing left to unfold: the structural mismatch is the precise error
        // (e.g. `E-GEN-OCCURS`, `E-GEN-SCOPE`, `E-GEN-AMBIGUOUS`, or `E-GEN-UNIFY`).
        Err(mismatch)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_unify_structural(
        &mut self,
        sem: &mut Sem,
        ctx: &mut Vec<Entry>,
        l: &UTm,
        r: &UTm,
        d: u32,
        unfolds: &mut u32,
        max_unfolds: u32,
    ) -> Result<(), UnifyError> {
        match (l, r) {
            (UTm::Sort(a), UTm::Sort(b)) => self.unify_level(a, b),
            (UTm::Var(i), UTm::Var(j)) if i == j => Ok(()),
            (UTm::SelfInd, UTm::SelfInd) => Ok(()),
            (UTm::Const(g1, ls1), UTm::Const(g2, ls2)) if g1 == g2 && ls1.len() == ls2.len() => {
                for (a, b) in ls1.iter().zip(ls2.iter()) {
                    self.unify_level(a, b)?;
                }
                Ok(())
            }
            (UTm::Ctor(g1, c1, ls1), UTm::Ctor(g2, c2, ls2))
                if g1 == g2 && c1 == c2 && ls1.len() == ls2.len() =>
            {
                for (a, b) in ls1.iter().zip(ls2.iter()) {
                    self.unify_level(a, b)?;
                }
                Ok(())
            }
            (UTm::Rec(g1, ls1), UTm::Rec(g2, ls2)) if g1 == g2 && ls1.len() == ls2.len() => {
                for (a, b) in ls1.iter().zip(ls2.iter()) {
                    self.unify_level(a, b)?;
                }
                Ok(())
            }
            (UTm::Pi(a1, b1), UTm::Pi(a2, b2)) | (UTm::Lam(a1, b1), UTm::Lam(a2, b2)) => {
                self.unify_tm_inner(sem, ctx, a1, a2, d, unfolds, max_unfolds)?;
                let entry_ty = self
                    .zonk_utm_at(a1, ctx.len())
                    .and_then(|u| u.to_tm())
                    .unwrap_or_else(|_| mk(Tm::Sort(Level::Zero)));
                ctx.push(Entry { ty: entry_ty, val: None });
                let res = self.unify_tm_inner(sem, ctx, b1, b2, d, unfolds, max_unfolds);
                ctx.pop();
                res
            }
            (UTm::Fix(a1, b1), UTm::Fix(a2, b2)) => {
                self.unify_tm_inner(sem, ctx, a1, a2, d, unfolds, max_unfolds)?;
                let entry_ty = self
                    .zonk_utm_at(a1, ctx.len())
                    .and_then(|u| u.to_tm())
                    .unwrap_or_else(|_| mk(Tm::Sort(Level::Zero)));
                ctx.push(Entry { ty: entry_ty, val: None });
                let res = self.unify_tm_inner(sem, ctx, b1, b2, d, unfolds, max_unfolds);
                ctx.pop();
                res
            }
            (UTm::App(..), UTm::App(..)) => {
                let (lh, largs) = l.spine();
                let (rh, rargs) = r.spine();
                if largs.len() != rargs.len() {
                    return Err(UnifyError::unify(format!(
                        "application arity mismatch: {} vs {}",
                        largs.len(),
                        rargs.len()
                    )));
                }
                self.unify_tm_inner(sem, ctx, &lh, &rh, d, unfolds, max_unfolds)?;
                for (la, ra) in largs.iter().zip(rargs.iter()) {
                    self.unify_tm_inner(sem, ctx, la, ra, d, unfolds, max_unfolds)?;
                }
                Ok(())
            }
            _ => Err(UnifyError::unify(format!("terms are not unifiable: {:?} vs {:?}", l, r))),
        }
    }

    /// Solve `?m args = rhs` under Miller pattern discipline.
    fn solve_meta_eq(
        &mut self,
        sem: &mut Sem,
        ctx: &[Entry],
        meta: TermMeta,
        args: &[UTm],
        rhs: &UTm,
    ) -> Result<(), UnifyError> {
        let entry = self
            .term_metas
            .get(meta.0 as usize)
            .ok_or_else(|| UnifyError::unify(format!("unknown term metavariable ?{}", meta.0)))?;
        let meta_ctx_len = entry.ctx_len;
        let cur_ctx_len = ctx.len();

        let zrhs = self.zonk_utm_at(rhs, cur_ctx_len)?;
        if zrhs.contains_term_meta(meta) {
            return Err(UnifyError::occurs(format!(
                "occurs check failed: ?{} occurs in {:?}",
                meta.0, zrhs
            )));
        }

        if args.is_empty() {
            let delta = cur_ctx_len.checked_sub(meta_ctx_len).ok_or_else(|| {
                UnifyError::scope(format!(
                    "metavariable ?{} used outside its creation context",
                    meta.0
                ))
            })? as u32;
            let sol = unshift_checked_utm(&zrhs, delta, 0, 0, meta)?;
            return self.assign_term_meta(meta, sol);
        }

        let Some(spine_vars) = as_miller_pattern(args) else {
            return Err(UnifyError::unify(format!(
                "non-pattern metavariable application for ?{} with {} argument(s); refusing to guess",
                meta.0,
                args.len()
            )));
        };

        let mut body = invert_miller_pattern(&zrhs, &spine_vars, cur_ctx_len, meta_ctx_len, 0, meta)?;
        // Wrap `body` in `λ x_1 : T_1, ... λ x_n : T_n, body`.
        for (idx, &k) in spine_vars.iter().enumerate().rev() {
            let slot = cur_ctx_len
                .checked_sub(k as usize + 1)
                .ok_or_else(|| UnifyError::scope(format!("invalid Miller pattern variable Var({})", k)))?;
            let var_ty = shift(&ctx[slot].ty, k + 1, 0, 0, sem.steps())
                .map_err(UnifyError::unify)?;
            let dom_at_cur = UTm::from_tm(&var_ty);
            let dom_in_lam =
                invert_miller_pattern(&dom_at_cur, &spine_vars[..idx], cur_ctx_len, meta_ctx_len, 0, meta)?;
            body = UTm::Lam(Box::new(dom_in_lam), Box::new(body));
        }
        self.assign_term_meta(meta, body)
    }
}

fn beta_apply_one(f: UTm, a: UTm, d: u32) -> Result<UTm, UnifyError> {
    let _ = deeper(d).map_err(UnifyError::unify)?;
    match f {
        UTm::Lam(_, body) => body.inst(&a),
        other => Ok(UTm::app(other, a)),
    }
}

fn pay_unshared(t: &T, d: u32, steps: &mut u64) -> Result<(), String> {
    fn level(l: &Level) -> u64 {
        1 + match l {
            Level::Zero | Level::Param(_) => 0,
            Level::Succ(a) => level(a),
            Level::Max(a, b) | Level::IMax(a, b) => level(a) + level(b),
        }
    }
    let d = deeper(d)?;
    let own = 1 + match &**t {
        Tm::Sort(l) => level(l),
        Tm::Const(_, ls) | Tm::Ctor(_, _, ls) | Tm::Rec(_, ls) => ls.iter().map(level).sum(),
        _ => 0,
    };
    *steps = steps.saturating_add(own * LEVEL_NODE_STEPS - 1);
    tick(steps)?;
    match &**t {
        Tm::Pi(a, b) | Tm::Lam(a, b) | Tm::Fix(a, b) | Tm::App(a, b) => {
            pay_unshared(a, d, steps)?;
            pay_unshared(b, d, steps)
        }
        Tm::Let(a, v, b) => {
            pay_unshared(a, d, steps)?;
            pay_unshared(v, d, steps)?;
            pay_unshared(b, d, steps)
        }
        Tm::Sort(_) | Tm::Var(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => Ok(()),
    }
}

/// Perform a single weak-head reduction step on `t` (`β`, `ζ`, `δ` on `Shown`
/// definitions only, and `ι` when meta-free). Never unfolds `Hidden`/`Opaque`.
pub(crate) fn whnf_step_utm(sem: &mut Sem, ctx: &[Entry], t: &UTm) -> Result<Option<UTm>, UnifyError> {
    let (h, args) = t.spine();
    match &h {
        UTm::Lam(_, b) if !args.is_empty() => {
            let next = b.inst_paid(&args[0], sem.steps())?;
            Ok(Some(UTm::apps(next, &args[1..])))
        }
        UTm::Let(_, v, b) => {
            let next = b.inst_paid(v, sem.steps())?;
            Ok(Some(UTm::apps(next, &args)))
        }
        UTm::Var(i) => {
            let idx = *i as usize;
            let Some(val) = ctx.len().checked_sub(idx + 1).and_then(|k| ctx[k].val.clone()) else {
                return Ok(None);
            };
            let shifted = shift(&val, *i + 1, 0, 0, sem.steps()).map_err(UnifyError::unify)?;
            Ok(Some(UTm::apps(UTm::from_tm_paid(&shifted, sem.steps())?, &args)))
        }
        UTm::Const(g, ls) => {
            let item = sem.item(*g).map_err(UnifyError::unify)?;
            match &item.body {
                SemBody::Def(body) => {
                    let body_u = UTm::from_tm_paid(body, sem.steps())?;
                    let inst_body = body_u.inst_univ(ls, 0, sem.steps())?;
                    Ok(Some(UTm::apps(inst_body, &args)))
                }
                SemBody::Opaque | SemBody::Ind(_) => Ok(None),
            }
        }
        UTm::Rec(..) if !t.has_any_meta() => {
            let tm = t.to_tm()?;
            let w = sem.whnf(ctx, &tm).map_err(UnifyError::unify)?;
            let wu = UTm::from_tm_paid(&w, sem.steps())?;
            if wu == *t {
                Ok(None)
            } else {
                Ok(Some(wu))
            }
        }
        _ => Ok(None),
    }
}

// ---------------------------------------------------------------------------
// Single-constructor inductive inspection & construct arity planning
// ---------------------------------------------------------------------------

/// Metadata for any single-constructor inductive type (zero domain hardcoding:
/// works equally for `合`/`有`/`积` and custom n-field records such as 3-field
/// `阈带` or 7-field `刹态`).
#[derive(Clone, Debug)]
pub(crate) struct SingleCtorInfo {
    pub gref: GRef,
    pub levels: Vec<Level>,
    pub params: Vec<T>,
    pub indices: Vec<T>,
    pub ctor_idx: u16,
    pub fields: usize,
    pub is_recursive: bool,
    /// Instantiated field types: `field_tys[k]` lives under the `k` preceding
    /// field binders (exact de Bruijn discipline of the constructor telescope).
    pub field_tys: Vec<T>,
}

/// Strategy for lowering `成(e₁, …, eₙ)` / `⟨e₁, …, eₙ⟩` against a
/// single-constructor inductive type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstructPlan {
    /// `arg_count == info.fields`: apply constructor directly to all arguments.
    Flat,
    /// `info.fields == 2 && arg_count > 2`: right-nested pair construction
    /// `c(e₁, c(e₂, …))`.
    RightNested,
}

/// Inspect `ty` (after transparent WHNF) and return [`SingleCtorInfo`] if it
/// is headed by a visible single-constructor inductive type.
pub(crate) fn inspect_single_ctor(
    sem: &mut Sem,
    ctx: &[Entry],
    ty: &T,
) -> Result<SingleCtorInfo, UnifyError> {
    let w = sem.whnf(ctx, ty).map_err(UnifyError::construct)?;
    let (h, args) = spine(&w);
    let Tm::Const(g, ls) = &*h else {
        return Err(UnifyError::construct("expected a single-constructor inductive type"));
    };
    let gref = *g;
    let levels: Vec<Level> = ls.iter().cloned().collect();
    let ind = sem.ind(gref).map_err(UnifyError::construct)?;
    if ind.ctors.len() != 1 {
        return Err(UnifyError::construct(format!(
            "expected a single-constructor inductive type, found {} constructors",
            ind.ctors.len()
        )));
    }
    let expected_args = ind.params + ind.indices;
    if args.len() != expected_args {
        return Err(UnifyError::construct(format!(
            "inductive expects {} argument(s) ({} params, {} indices), found {}",
            expected_args,
            ind.params,
            ind.indices,
            args.len()
        )));
    }
    let params = args[..ind.params].to_vec();
    let indices = args[ind.params..].to_vec();
    let csem = &ind.ctors[0];
    let is_recursive = !csem.rec.is_empty();

    // Peel parameters from constructor 0's type and collect each field type.
    let mut cur = sem
        .ctor_type(gref, 0, &levels)
        .map_err(UnifyError::construct)?;
    for p in &params {
        let cw = sem.whnf(ctx, &cur).map_err(UnifyError::construct)?;
        let Tm::Pi(_, b) = &*cw else {
            return Err(UnifyError::construct("constructor telescope lost a parameter binder"));
        };
        cur = inst(b, p, sem.steps()).map_err(UnifyError::construct)?;
    }
    let mut field_tys = Vec::with_capacity(csem.fields);
    let mut local_ctx = ctx.to_vec();
    for _ in 0..csem.fields {
        let cw = sem.whnf(&local_ctx, &cur).map_err(UnifyError::construct)?;
        let Tm::Pi(dom, cod) = &*cw else {
            return Err(UnifyError::construct("constructor telescope lost a field binder"));
        };
        field_tys.push(dom.clone());
        local_ctx.push(Entry { ty: dom.clone(), val: None });
        cur = cod.clone();
    }

    Ok(SingleCtorInfo {
        gref,
        levels,
        params,
        indices,
        ctor_idx: 0,
        fields: csem.fields,
        is_recursive,
        field_tys,
    })
}

/// Decide whether `arg_count` arguments construct `info` flatly or via
/// right-nested binary pairing.
pub(crate) fn plan_construct_arity(
    info: &SingleCtorInfo,
    arg_count: usize,
) -> Result<ConstructPlan, UnifyError> {
    if arg_count == info.fields {
        Ok(ConstructPlan::Flat)
    } else if info.fields == 2 && arg_count > 2 {
        Ok(ConstructPlan::RightNested)
    } else {
        Err(UnifyError::construct(format!(
            "constructor expects {} field(s) (or >2 for right-nested binary pairs), got {}",
            info.fields, arg_count
        )))
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use daoli_wen_skin::elab::admit_source;
    use daoli_wen_skin::keywords::Skin;
    use daoli_wen_skin::table::SkinSideTable;
    use daoli_wen_skin::tm::{app, apps, mk};
    use daoli_wen_skin::STEP_BUDGET;
    use daoli_wen_li::WenLiLaw;
    use daoli_wen_ti::Store;

    const BOOTSTRAP: &str = include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");

    fn load_bootstrap() -> (Store<daoli_wen_li::Xing, WenLiLaw>, SkinSideTable) {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        admit_source(&mut store, &mut table, BOOTSTRAP, Skin::Zh, &mut fuel)
            .expect("bootstrap should admit");
        (store, table)
    }

    fn item_gref(table: &SkinSideTable, name: &str) -> GRef {
        let (face, item) = table.item_by_name(name).expect("item should exist");
        GRef::Ext(face, item.0)
    }

    #[test]
    fn inferring_a_type_pays_for_the_levels_it_copies() {
        let (store, _) = load_bootstrap();
        let large = |p| {
            (0..12).fold(Level::Param(p), |l, _| Level::max(l.clone(), Level::succ(l)))
        };
        let mut ctx: Vec<Entry> =
            [large(0), large(1)].map(|l| Entry { ty: mk(Tm::Sort(l)), val: None }).into();
        // X → Y → X → Y → … → Prop
        let t = (0..60u32).rev().fold(mk(Tm::Sort(Level::Zero)), |b, i| mk(Tm::Pi(mk(Tm::Var(i + i % 2)), b)));
        let err = Sem::new(store.view()).infer(&mut ctx, &t, 0).unwrap_err();
        assert_eq!(err, STEPS_SPENT);
    }

    #[test]
    fn a_comparison_cut_short_is_undecided() {
        let (store, _) = load_bootstrap();
        let compare = |lets: u32| {
            let sort = |l| Box::new(UTm::Sort(l));
            let mut t = UTm::Sort(ULevel::Zero);
            for _ in 0..lets {
                t = UTm::Let(sort(ULevel::succ(ULevel::Zero)), sort(ULevel::Zero), Box::new(t));
            }
            let mut sem = Sem::new(store.view());
            fits(MetaCtx::new().unify_tm(&mut sem, &[], &t, &UTm::Sort(ULevel::succ(ULevel::Zero))))
        };
        assert_eq!(compare(MAX_UNIFY_UNFOLD_STEPS), Ok(false));
        assert_eq!(compare(MAX_UNIFY_UNFOLD_STEPS + 1).unwrap_err().msg, UNFOLDS_SPENT);

        // Equal levels, too large to compare.
        let mut big = Level::Param(0);
        for _ in 0..20 {
            big = Level::max(big.clone(), big);
        }
        assert_eq!(levels_eq(&big, &Level::Param(0)).unwrap_err().msg, LEVELS_SPENT);
        assert_eq!(levels_eq(&Level::Param(0), &Level::Param(1)), Ok(false));
    }

    #[test]
    fn a_level_doubled_at_every_unfolding_exhausts_the_budget() {
        let twice = ULevel::max(ULevel::Param(0), ULevel::succ(ULevel::Param(0)));
        let mut steps = 0;
        let mut arg = ULevel::Zero;
        let mut stopped = None;
        for _ in 0..22 {
            match twice.inst_params(core::slice::from_ref(&arg), 0, &mut steps) {
                Ok(next) => arg = next,
                Err(e) => {
                    stopped = Some(e.msg);
                    break;
                }
            }
        }
        assert_eq!(stopped.as_deref(), Some("reduction step budget exhausted"));
    }

    #[test]
    fn meta_solve_term_and_level_basic() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let nat = item_gref(&table, "数");
        let nat_u = UTm::Const(nat, vec![]);

        let mut mctx = MetaCtx::new();
        let um = mctx.fresh_level_meta();
        let tm = mctx.fresh_term_meta(0, UTm::Sort(ULevel::Meta(um)));

        mctx.unify_level(&ULevel::succ(ULevel::Meta(um)), &ULevel::succ(ULevel::succ(ULevel::Zero)))
            .expect("level constraint should solve");
        assert_eq!(mctx.zonk_level(&ULevel::Meta(um)).unwrap(), Level::one());

        mctx.unify_tm(&mut sem, &[], &UTm::Meta(tm, vec![]), &nat_u)
            .expect("term meta should solve");
        assert_eq!(mctx.zonk_tm(&UTm::Meta(tm, vec![])).unwrap(), mk(Tm::Const(nat, vec![].into())));
    }

    #[test]
    fn meta_occurs_check_rejects_cycle() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let nat = item_gref(&table, "数");
        let mut mctx = MetaCtx::new();
        let m = mctx.fresh_term_meta(0, UTm::Sort(ULevel::Zero));
        let rhs = UTm::app(UTm::Ctor(nat, 1, vec![]), UTm::Meta(m, vec![]));

        let err = mctx
            .unify_tm(&mut sem, &[], &UTm::Meta(m, vec![]), &rhs)
            .expect_err("cyclic term meta must fail occurs check");
        assert_eq!(err.code, "E-GEN-OCCURS");

        let u = mctx.fresh_level_meta();
        let lerr = mctx
            .unify_level(&ULevel::Meta(u), &ULevel::succ(ULevel::Meta(u)))
            .expect_err("cyclic level meta must fail occurs check");
        assert_eq!(lerr.code, "E-GEN-OCCURS");
    }

    #[test]
    fn meta_scope_escape_rejected() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let nat_u = UTm::from_tm(&nat);

        let mut mctx = MetaCtx::new();
        // Created at outer scope (ctx_len = 0).
        let m = mctx.fresh_term_meta(0, nat_u.clone());

        // Under `λ x : 数, ?m = λ x : 数, x` -> `?m` cannot capture `x`.
        let lhs = UTm::Lam(Box::new(nat_u.clone()), Box::new(UTm::Meta(m, vec![])));
        let rhs = UTm::Lam(Box::new(nat_u), Box::new(UTm::Var(0)));

        let err = mctx
            .unify_tm(&mut sem, &[], &lhs, &rhs)
            .expect_err("scope escape must fail");
        assert_eq!(err.code, "E-GEN-SCOPE");
    }

    #[test]
    fn meta_miller_pattern_solves_lambda() {
        let (store, table) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let nat_g = item_gref(&table, "数");
        let nat = mk(Tm::Const(nat_g, vec![].into()));
        let nat_u = UTm::from_tm(&nat);

        let mut mctx = MetaCtx::new();
        let m = mctx.fresh_term_meta(0, UTm::Pi(Box::new(nat_u.clone()), Box::new(nat_u.clone())));

        // `λ x : 数, ?m x = λ x : 数, 数继 x`  =>  `?m := λ x : 数, 数继 x`.
        let lhs = UTm::Lam(
            Box::new(nat_u.clone()),
            Box::new(UTm::Meta(m, vec![UTm::Var(0)])),
        );
        let rhs = UTm::Lam(
            Box::new(nat_u.clone()),
            Box::new(UTm::app(UTm::Ctor(nat_g, 1, vec![]), UTm::Var(0))),
        );

        mctx.unify_tm(&mut sem, &[], &lhs, &rhs)
            .expect("Miller pattern should solve");
        let solved = mctx.zonk_tm(&UTm::Meta(m, vec![])).unwrap();
        let expected = mk(Tm::Lam(nat, app(mk(Tm::Ctor(nat_g, 1, vec![].into())), mk(Tm::Var(0)))));
        assert_eq!(solved, expected);
    }

    #[test]
    fn unsolved_meta_rejected() {
        let mut mctx = MetaCtx::new();
        let u = mctx.fresh_level_meta();
        let m = mctx.fresh_term_meta(0, UTm::Sort(ULevel::Meta(u)));

        let lerr = mctx.zonk_level(&ULevel::Meta(u)).expect_err("unsolved level meta");
        assert_eq!(lerr.code, "E-GEN-UNSOLVED-META");
        assert!(lerr.msg.contains(&format!("?u{}", u.0)));

        let terr = mctx.zonk_tm(&UTm::Meta(m, vec![])).expect_err("unsolved term meta");
        assert_eq!(terr.code, "E-GEN-UNSOLVED-META");
        assert!(terr.msg.contains(&format!("?{}", m.0)));
    }

    #[test]
    fn level_max_ambiguity_rejected() {
        let mut mctx = MetaCtx::new();
        let u = mctx.fresh_level_meta();
        let v = mctx.fresh_level_meta();
        let a = ULevel::max(ULevel::Meta(u), ULevel::Meta(v));
        let b = ULevel::max(ULevel::Zero, ULevel::succ(ULevel::Zero));
        let err = mctx
            .unify_level(&a, &b)
            .expect_err("ambiguous max constraint must be rejected (Rule A1)");
        assert_eq!(err.code, "E-GEN-AMBIGUOUS");
    }

    #[test]
    fn unify_transparent_shown_def_only() {
        let (mut store, mut table) = load_bootstrap();
        let mut fuel = Fuel::new(STEP_BUDGET);
        let src = r#"
(子 UTEST|"测试透藏"|"UnifyVisTest"
  (出 用 透 透恒|shown_id (理) ([x : 数]) : 数 := x)
  (出 用 藏 藏恒|hidden_id (理) ([x : 数]) : 数 := x)
)
"#;
        admit_source(&mut store, &mut table, src, Skin::Zh, &mut fuel).expect("test unit admits");
        let mut sem = Sem::new(store.view());
        let shown = item_gref(&table, "透恒");
        let hidden = item_gref(&table, "藏恒");
        let zero = mk(Tm::Ctor(item_gref(&table, "数"), 0, vec![].into()));
        let zero_u = UTm::from_tm(&zero);

        let mut mctx = MetaCtx::new();
        mctx.unify_tm(
            &mut sem,
            &[],
            &UTm::app(UTm::Const(shown, vec![]), zero_u.clone()),
            &zero_u,
        )
        .expect("Shown definition must unfold during unification");

        let mut mctx2 = MetaCtx::new();
        let err = mctx2
            .unify_tm(
                &mut sem,
                &[],
                &UTm::app(UTm::Const(hidden, vec![]), zero_u.clone()),
                &zero_u,
            )
            .expect_err("Hidden definition must NEVER unfold during unification");
        assert_eq!(err.code, "E-GEN-UNIFY");
    }

    #[test]
    fn inspect_single_ctor_and_plan_arity() {
        let (mut store, mut table) = load_bootstrap();
        let mut fuel = Fuel::new(STEP_BUDGET);
        let src = r#"
(子 CTOR3|"三域测试"|"Ctor3Test"
  (出 体 透 阈带|Band 阈带归|Band.rec (理) () : (型 零)
    (构 阈带立|Band.mk ([lo : 数] [mid : 数] [hi : 数]) : 阈带))
)
"#;
        admit_source(&mut store, &mut table, src, Skin::Zh, &mut fuel).expect("Band admits");
        let mut sem = Sem::new(store.view());

        let nat = mk(Tm::Const(item_gref(&table, "数"), vec![].into()));
        let true_prop = mk(Tm::Const(item_gref(&table, "真"), vec![].into()));

        // 合 : Prop → Prop → Prop (2 fields, non-recursive).
        let and_ty = apps(mk(Tm::Const(item_gref(&table, "合"), vec![].into())), &[true_prop.clone(), true_prop.clone()]);
        let and_info = inspect_single_ctor(&mut sem, &[], &and_ty).expect("合 is single-ctor");
        assert_eq!(and_info.fields, 2);
        assert!(!and_info.is_recursive);
        assert_eq!(and_info.params.len(), 2);
        assert_eq!(plan_construct_arity(&and_info, 2).unwrap(), ConstructPlan::Flat);
        assert_eq!(plan_construct_arity(&and_info, 4).unwrap(), ConstructPlan::RightNested);
        assert_eq!(plan_construct_arity(&and_info, 1).unwrap_err().code, "E-GEN-CONSTRUCT");

        // 有 : (A : Sort u) → (A → Prop) → Prop (2 dependent fields, non-recursive).
        let pred = mk(Tm::Lam(nat.clone(), true_prop));
        let ex_ty = apps(
            mk(Tm::Const(item_gref(&table, "有"), vec![Level::one()].into())),
            &[nat.clone(), pred],
        );
        let ex_info = inspect_single_ctor(&mut sem, &[], &ex_ty).expect("有 is single-ctor");
        assert_eq!(ex_info.fields, 2);
        assert!(!ex_info.is_recursive);
        assert_eq!(ex_info.field_tys.len(), 2);
        assert_eq!(ex_info.field_tys[0], nat);

        // Custom 3-field record 阈带 (flat only, no right-nesting).
        let band_ty = mk(Tm::Const(item_gref(&table, "阈带"), vec![].into()));
        let band_info = inspect_single_ctor(&mut sem, &[], &band_ty).expect("阈带 is single-ctor");
        assert_eq!(band_info.fields, 3);
        assert!(!band_info.is_recursive);
        assert_eq!(plan_construct_arity(&band_info, 3).unwrap(), ConstructPlan::Flat);
        assert_eq!(plan_construct_arity(&band_info, 4).unwrap_err().code, "E-GEN-CONSTRUCT");
        assert_eq!(plan_construct_arity(&band_info, 2).unwrap_err().code, "E-GEN-CONSTRUCT");
    }

    #[test]
    fn fits_propagates_ambiguous_and_max_does_not_swallow() {
        assert_eq!(fits(Ok(())), Ok(true));
        assert_eq!(fits(Err(UnifyError::unify("mismatch"))), Ok(false));
        let amb = fits(Err(UnifyError::ambiguous("ambiguous"))).unwrap_err();
        assert_eq!(amb.code, "E-GEN-AMBIGUOUS");

        let mut mctx = MetaCtx::new();
        let u = mctx.fresh_level_meta();
        let v = mctx.fresh_level_meta();
        let a = ULevel::max(ULevel::max(ULevel::Meta(u), ULevel::Meta(v)), ULevel::Param(0));
        let b = ULevel::max(ULevel::Param(1), ULevel::Param(0));
        let err = mctx
            .unify_level(&a, &b)
            .expect_err("ambiguous nested max constraint must not be swallowed as E-GEN-UNIFY");
        assert_eq!(err.code, "E-GEN-AMBIGUOUS");
    }

    #[test]
    fn same_meta_mismatched_spine_lengths_returns_ambiguous() {
        let (store, _) = load_bootstrap();
        let mut sem = Sem::new(store.view());
        let ty = mk(Tm::Sort(Level::Zero));
        let ctx = [Entry { ty: ty.clone(), val: None }, Entry { ty, val: None }];

        let mut mctx = MetaCtx::new();
        let m = mctx.fresh_term_meta(0, UTm::Sort(ULevel::Zero));
        let x = UTm::Var(0);
        let y = UTm::Var(1);

        // Direct Meta args with different lengths.
        let err1 = mctx
            .unify_tm(
                &mut sem,
                &ctx,
                &UTm::Meta(m, vec![x.clone()]),
                &UTm::Meta(m, vec![x.clone(), y.clone()]),
            )
            .expect_err("same meta with different Meta-arg arity must be ambiguous");
        assert_eq!(err1.code, "E-GEN-AMBIGUOUS");

        // Spine args via App with different lengths.
        let err2 = mctx
            .unify_tm(
                &mut sem,
                &ctx,
                &UTm::app(UTm::Meta(m, vec![]), x.clone()),
                &UTm::app(UTm::app(UTm::Meta(m, vec![]), x.clone()), y.clone()),
            )
            .expect_err("same meta with different App-spine arity must be ambiguous");
        assert_eq!(err2.code, "E-GEN-AMBIGUOUS");

        // Different split, identical flattened spine: succeeds.
        mctx.unify_tm(
            &mut sem,
            &ctx,
            &UTm::Meta(m, vec![x.clone(), y.clone()]),
            &UTm::app(UTm::Meta(m, vec![x]), y),
        )
        .expect("same meta with identical flattened spine must unify");
    }
}
