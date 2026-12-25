//! The skin's own working terms: de Bruijn trees with global references by
//! item, shared by the elaborator (surface → [`Xing`]) and the printer
//! ([`Xing`] → surface). Every walk is depth-bounded, and every walk that can
//! copy or revisit shared subterms charges the caller's step budget.

use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{FaceId, Import};

use crate::ast::{LevelAst, MAX_LEVEL_LIT};
use crate::{MAX_DEPTH, STEP_BUDGET};

pub(crate) type R<X> = Result<X, String>;

/// An item: of the unit being built or printed (`Local`), or of a committed unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum GRef {
    Local(u16),
    Ext(FaceId, u16),
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Tm {
    Sort(Level),
    Var(u32),
    Const(GRef, Rc<[Level]>),
    Ctor(GRef, u16, Rc<[Level]>),
    Rec(GRef, Rc<[Level]>),
    Pi(T, T),
    Lam(T, T),
    App(T, T),
    Let(T, T, T),
    SelfInd,
    Fix(T, T),
}

pub(crate) type T = Rc<Tm>;

impl Tm {
    /// The child slots of this node.
    fn slots(&mut self) -> [Option<&mut T>; 3] {
        match self {
            Tm::Pi(a, b) | Tm::Lam(a, b) | Tm::App(a, b) | Tm::Fix(a, b) => [Some(a), Some(b), None],
            Tm::Let(a, v, b) => [Some(a), Some(v), Some(b)],
            Tm::Sort(_) | Tm::Var(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
                [None, None, None]
            }
        }
    }

    /// Move every child this node alone owns onto `stack`, leaving `tomb` behind.
    fn cut(&mut self, tomb: &T, stack: &mut Vec<T>) {
        for c in self.slots().into_iter().flatten() {
            if Rc::strong_count(c) == 1 {
                stack.push(core::mem::replace(c, tomb.clone()));
            }
        }
    }
}

/// Terms can be nested far deeper than the native stack (a 50 000-domain `箭`
/// is one `Π` chain). Dropping one frees what it alone owns through a
/// worklist: each owned child is cut out (a shared leaf `tomb` takes its slot)
/// before its parent goes, so no drop ever recurses.
impl Drop for Tm {
    fn drop(&mut self) {
        if !self.slots().into_iter().flatten().any(|c| Rc::strong_count(c) == 1) {
            return;
        }
        let tomb: T = Rc::new(Tm::SelfInd);
        let mut stack: Vec<T> = Vec::new();
        self.cut(&tomb, &mut stack);
        while let Some(t) = stack.pop() {
            if let Ok(mut tm) = Rc::try_unwrap(t) {
                tm.cut(&tomb, &mut stack);
                // `tm` now holds only tombs and shared children: dropping it is shallow.
            }
        }
    }
}

/// A comparison that ends with one of these was not finished: nobody may read it as "different".
pub(crate) const TOO_DEEP: &str = "term nested deeper than the skin's depth bound";
pub(crate) const STEPS_SPENT: &str = "reduction step budget exhausted";

pub(crate) fn deeper(d: u32) -> R<u32> {
    if d >= MAX_DEPTH {
        Err(String::from(TOO_DEEP))
    } else {
        Ok(d + 1)
    }
}

/// The level a numeral stands for. Every elaborator builds numerals here, whatever parser or
/// caller made the tree.
pub(crate) fn level_literal(n: u32) -> R<Level> {
    if n > MAX_LEVEL_LIT {
        return Err(format!("universe literal {n} is above the cap {MAX_LEVEL_LIT}"));
    }
    Ok((0..n).fold(Level::Zero, |acc, _| Level::succ(acc)))
}

fn level_lit(l: &Level) -> Option<u32> {
    let mut n = 0u32;
    let mut cur = l;
    while let Level::Succ(a) = cur {
        n = n.checked_add(1)?;
        cur = a;
    }
    matches!(cur, Level::Zero).then_some(n)
}

/// Convert a kernel [`Level`] back into a syntactic [`LevelAst`] using the
/// enclosing item's exact universe parameter names.
pub(crate) fn level_to_ast(l: &Level, univs: &[String]) -> R<LevelAst> {
    level_to_ast_d(l, univs, 0)
}

fn level_to_ast_d(l: &Level, univs: &[String], d: u32) -> R<LevelAst> {
    let d = deeper(d)?;
    if let Some(n) = level_lit(l) {
        return Ok(if n == 0 { LevelAst::Zero } else { LevelAst::Lit(n) });
    }
    Ok(match l {
        Level::Zero => LevelAst::Zero,
        Level::Succ(a) => LevelAst::Succ(alloc::boxed::Box::new(level_to_ast_d(a, univs, d)?)),
        Level::Max(a, b) => LevelAst::Max(
            alloc::boxed::Box::new(level_to_ast_d(a, univs, d)?),
            alloc::boxed::Box::new(level_to_ast_d(b, univs, d)?),
        ),
        Level::IMax(a, b) => LevelAst::IMax(
            alloc::boxed::Box::new(level_to_ast_d(a, univs, d)?),
            alloc::boxed::Box::new(level_to_ast_d(b, univs, d)?),
        ),
        Level::Param(p) => match univs.get(*p as usize) {
            Some(u) => LevelAst::Param(u.clone()),
            None => return Err(format!("universe parameter {} out of range", p)),
        },
    })
}

/// Charge one step of the budget behind `steps`.
pub(crate) fn tick(steps: &mut u64) -> R<()> {
    *steps += 1;
    if *steps > STEP_BUDGET {
        Err(String::from(STEPS_SPENT))
    } else {
        Ok(())
    }
}

/// Steps charged for each copied node of a universe argument after its first, and for each node of
/// a boxed term built by an unfolding: [`STEP_BUDGET`] runs out after about three million of them.
/// Paid for: levels copied while universe arguments are put in, levels copied while [`crate::engine::Sem`]
/// infers a type, and terms built by `whnf_step_utm`. Not paid for: what the general elaborator
/// copies when it fills in metavariables or infers the type of a term that still has some.
pub(crate) const LEVEL_NODE_STEPS: u64 = 16;

/// Pay for copying `below` further nodes under one node of a universe argument, and go deeper.
pub(crate) fn level_copy_tick(d: u32, below: u64, steps: &mut u64) -> R<u32> {
    if below > 0 {
        *steps += (below * LEVEL_NODE_STEPS).saturating_sub(1);
        tick(steps)?;
    }
    deeper(d)
}

pub(crate) fn mk(t: Tm) -> T {
    Rc::new(t)
}

pub(crate) fn app(f: T, a: T) -> T {
    mk(Tm::App(f, a))
}

pub(crate) fn apps(mut f: T, args: &[T]) -> T {
    for a in args {
        f = app(f, a.clone());
    }
    f
}

/// `f a₁ … aₙ` ↦ `(f, [a₁ … aₙ])` (iterative).
pub(crate) fn spine(t: &T) -> (T, Vec<T>) {
    let mut args = Vec::new();
    let mut cur = t.clone();
    while let Tm::App(f, a) = &*cur {
        args.push(a.clone());
        let f = f.clone();
        cur = f;
    }
    args.reverse();
    (cur, args)
}

/// `t` with each child `c` replaced by `f(c, binders c is under within t)`;
/// `t` itself, shared rather than copied, when every child comes back
/// unchanged. A walk over a shared subterm with nothing to change therefore
/// costs steps but never memory.
fn map_children(t: &T, mut f: impl FnMut(&T, u32) -> R<T>) -> R<T> {
    let two = |a: &T, b: &T, x: T, y: T, node: fn(T, T) -> Tm| {
        if Rc::ptr_eq(a, &x) && Rc::ptr_eq(b, &y) {
            t.clone()
        } else {
            mk(node(x, y))
        }
    };
    Ok(match &**t {
        Tm::Pi(a, b) => two(a, b, f(a, 0)?, f(b, 1)?, Tm::Pi),
        Tm::Lam(a, b) => two(a, b, f(a, 0)?, f(b, 1)?, Tm::Lam),
        Tm::Fix(a, b) => two(a, b, f(a, 0)?, f(b, 1)?, Tm::Fix),
        Tm::App(a, b) => two(a, b, f(a, 0)?, f(b, 0)?, Tm::App),
        Tm::Let(a, v, b) => {
            let (x, y, z) = (f(a, 0)?, f(v, 0)?, f(b, 1)?);
            if Rc::ptr_eq(a, &x) && Rc::ptr_eq(v, &y) && Rc::ptr_eq(b, &z) {
                t.clone()
            } else {
                mk(Tm::Let(x, y, z))
            }
        }
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => t.clone(),
    })
}

/// Shift free variables `≥ cutoff` up by `by`.
pub(crate) fn shift(t: &T, by: u32, cutoff: u32, d: u32, steps: &mut u64) -> R<T> {
    if by == 0 {
        return Ok(t.clone());
    }
    let d = deeper(d)?;
    tick(steps)?;
    match &**t {
        Tm::Var(i) if *i >= cutoff => {
            Ok(mk(Tm::Var(i.checked_add(by).ok_or_else(|| String::from("variable overflow"))?)))
        }
        _ => map_children(t, |c, under| shift(c, by, cutoff + under, d, steps)),
    }
}

/// Replace `Var(k)` by `arg` (lifted under `k` binders); variables above `k` drop by one.
fn subst(t: &T, k: u32, arg: &T, d: u32, steps: &mut u64) -> R<T> {
    let d = deeper(d)?;
    tick(steps)?;
    match &**t {
        Tm::Var(i) if *i == k => shift(arg, k, 0, d, steps),
        Tm::Var(i) if *i > k => Ok(mk(Tm::Var(i - 1))),
        _ => map_children(t, |c, under| subst(c, k + under, arg, d, steps)),
    }
}

/// `body[arg/0]`.
pub(crate) fn inst(body: &T, arg: &T, steps: &mut u64) -> R<T> {
    subst(body, 0, arg, 0, steps)
}

/// Does `Var(k)` occur free in `t`?
pub(crate) fn has_var(t: &T, k: u32, d: u32, steps: &mut u64) -> R<bool> {
    let d = deeper(d)?;
    tick(steps)?;
    Ok(match &**t {
        Tm::Var(i) => *i == k,
        Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => false,
        Tm::Pi(a, b) | Tm::Lam(a, b) | Tm::Fix(a, b) => has_var(a, k, d, steps)? || has_var(b, k + 1, d, steps)?,
        Tm::App(f, a) => has_var(f, k, d, steps)? || has_var(a, k, d, steps)?,
        Tm::Let(a, v, b) => {
            has_var(a, k, d, steps)? || has_var(v, k, d, steps)? || has_var(b, k + 1, d, steps)?
        }
    })
}

/// A copy of a universe argument, paid for before each node is made.
pub(crate) fn copy_level(l: &Level, d: u32, steps: &mut u64) -> R<Level> {
    let below = match l {
        Level::Zero | Level::Param(_) => 0,
        Level::Succ(_) => 1,
        Level::Max(..) | Level::IMax(..) => 2,
    };
    let d = level_copy_tick(d, below, steps)?;
    Ok(match l {
        Level::Zero => Level::Zero,
        Level::Param(p) => Level::Param(*p),
        Level::Succ(a) => Level::succ(copy_level(a, d, steps)?),
        Level::Max(a, b) => Level::max(copy_level(a, d, steps)?, copy_level(b, d, steps)?),
        Level::IMax(a, b) => Level::imax(copy_level(a, d, steps)?, copy_level(b, d, steps)?),
    })
}

/// Substitute universe arguments for `Param(i)`. The caller pays for `l`; the arguments copied
/// into it are paid for here.
fn inst_level(l: &Level, ls: &[Level], d: u32, steps: &mut u64) -> R<Level> {
    let d = deeper(d)?;
    Ok(match l {
        Level::Zero => Level::Zero,
        Level::Param(p) => ls
            .get(*p as usize)
            .ok_or_else(|| format!("universe parameter {} out of range", p))
            .and_then(|a| copy_level(a, d, steps))?,
        Level::Succ(a) => Level::succ(inst_level(a, ls, d, steps)?),
        Level::Max(a, b) => Level::max(inst_level(a, ls, d, steps)?, inst_level(b, ls, d, steps)?),
        Level::IMax(a, b) => Level::imax(inst_level(a, ls, d, steps)?, inst_level(b, ls, d, steps)?),
    })
}

fn inst_levels(v: &[Level], ls: &[Level], steps: &mut u64) -> R<Rc<[Level]>> {
    let out = v.iter().map(|l| inst_level(l, ls, 0, steps)).collect::<R<Vec<_>>>()?;
    Ok(out.into())
}

/// Instantiate universe parameters with `ls` and, when `self_ref` is given,
/// read `SelfInd` as that inductive at `ls`.
pub(crate) fn inst_univ(t: &T, ls: &[Level], self_ref: Option<GRef>, d: u32, steps: &mut u64) -> R<T> {
    let d = deeper(d)?;
    tick(steps)?;
    Ok(match &**t {
        Tm::Sort(l) => mk(Tm::Sort(inst_level(l, ls, 0, steps)?)),
        Tm::Const(g, v) => mk(Tm::Const(*g, inst_levels(v, ls, steps)?)),
        Tm::Ctor(g, c, v) => mk(Tm::Ctor(*g, *c, inst_levels(v, ls, steps)?)),
        Tm::Rec(g, v) => mk(Tm::Rec(*g, inst_levels(v, ls, steps)?)),
        Tm::SelfInd => match self_ref {
            Some(g) => {
                let own = ls.iter().map(|l| copy_level(l, 0, steps)).collect::<R<Vec<_>>>()?;
                mk(Tm::Const(g, own.into()))
            }
            None => t.clone(),
        },
        _ => map_children(t, |c, _| inst_univ(c, ls, self_ref, d, steps))?,
    })
}

/// An `Ind` node read back from a sealed unit.
#[derive(Debug)]
pub(crate) struct IndNode {
    pub tag: u16,
    pub num_params: u16,
    pub arity: T,
    pub ctor_tys: Vec<T>,
}

#[derive(Debug, Clone)]
pub(crate) enum DNode {
    T(T),
    Ind(Rc<IndNode>),
}

impl DNode {
    pub fn term(&self) -> R<&T> {
        match self {
            DNode::T(t) => Ok(t),
            DNode::Ind(_) => Err(String::from("an inductive node used as a term")),
        }
    }
}

fn lv(ls: &[Level]) -> Rc<[Level]> {
    ls.to_vec().into()
}

/// Decoded nodes. Dropped parents-first, so a long chain of shared nodes is
/// released without deep recursion.
#[derive(Debug)]
pub(crate) struct Nodes(pub Vec<DNode>);

impl Drop for Nodes {
    fn drop(&mut self) {
        while self.0.pop().is_some() {}
    }
}

/// Read a sealed unit's nodes (topologically ordered) back into terms.
///
/// `self_face = None` keeps the unit's own items `Local` (printing it);
/// `Some(face)` names them as items of that committed unit (citing it).
pub(crate) fn decode(nodes: &[Xing], imports: &[Import], self_face: Option<FaceId>) -> R<Nodes> {
    decode_vec(nodes, imports, self_face).map(Nodes)
}

fn decode_vec(nodes: &[Xing], imports: &[Import], self_face: Option<FaceId>) -> R<Vec<DNode>> {
    let mut out: Vec<DNode> = Vec::with_capacity(nodes.len());
    for (i, n) in nodes.iter().enumerate() {
        let get = |l: daoli_wen_ti::Local| -> R<T> {
            if (l.0 as usize) < i {
                out[l.0 as usize].term().cloned()
            } else {
                Err(format!("node {} is not topologically ordered", i))
            }
        };
        let own = |item: daoli_wen_ti::ItemIdx| match self_face {
            None => GRef::Local(item.0),
            Some(f) => GRef::Ext(f, item.0),
        };
        let ext = |k: daoli_wen_ti::ImportIdx| -> R<GRef> {
            let imp = imports.get(k.0 as usize).ok_or_else(|| String::from("import out of range"))?;
            Ok(GRef::Ext(imp.face, imp.item.0))
        };
        let d = match n {
            Xing::Sort(l) => DNode::T(mk(Tm::Sort(l.clone()))),
            Xing::Var(v) => DNode::T(mk(Tm::Var(u32::from(*v)))),
            Xing::Ext { import, levels } => DNode::T(mk(Tm::Const(ext(*import)?, lv(levels)))),
            Xing::ItemRef { item, levels } => DNode::T(mk(Tm::Const(own(*item), lv(levels)))),
            Xing::Pi { dom, cod } => DNode::T(mk(Tm::Pi(get(*dom)?, get(*cod)?))),
            Xing::Lam { dom, body } => DNode::T(mk(Tm::Lam(get(*dom)?, get(*body)?))),
            Xing::App { fun, arg } => DNode::T(mk(Tm::App(get(*fun)?, get(*arg)?))),
            Xing::Let { ty, val, body } => DNode::T(mk(Tm::Let(get(*ty)?, get(*val)?, get(*body)?))),
            Xing::Ind { tag, num_params, arity, ctor_tys } => DNode::Ind(Rc::new(IndNode {
                tag: *tag,
                num_params: *num_params,
                arity: get(*arity)?,
                ctor_tys: ctor_tys.iter().map(|c| get(*c)).collect::<R<Vec<_>>>()?,
            })),
            Xing::SelfInd => DNode::T(mk(Tm::SelfInd)),
            Xing::ExtCtor { import, ctor_idx, levels } => {
                DNode::T(mk(Tm::Ctor(ext(*import)?, *ctor_idx, lv(levels))))
            }
            Xing::ItemCtor { item, ctor_idx, levels } => DNode::T(mk(Tm::Ctor(own(*item), *ctor_idx, lv(levels)))),
            Xing::ExtRec { import, levels } => DNode::T(mk(Tm::Rec(ext(*import)?, lv(levels)))),
            Xing::ItemRec { item, levels } => DNode::T(mk(Tm::Rec(own(*item), lv(levels)))),
            Xing::Fix { ty, body } => DNode::T(mk(Tm::Fix(get(*ty)?, get(*body)?))),
        };
        out.push(d);
    }
    Ok(out)
}
