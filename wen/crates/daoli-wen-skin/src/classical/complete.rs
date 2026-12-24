//! S3 type-directed completion for the classical skin (`CLASSICAL-NOTATION.md` §6, §9).
//!
//! Turns a [`RawItem`] produced by the notation-aware reader into a plain
//! [`ClassicalItem`] with every omitted parameter (`省一`) and every omitted
//! universe level (`阶二`) filled in by directed reading — **zero unification,
//! zero backtracking, zero guessing, zero defaults**. Everything recovered is
//! returned alongside the item as [`CompletionRecord`] entries (for `省六`),
//! and the ordinary elaborator and law remain the sole judge of validity.
//!
//! Completion proceeds strictly inside-out:
//!
//! 1. **`省一` ([`recover_omitted_by_type`])**: for each said argument `i`
//!    referenced by an `Omit::Type(i)` slot, infer its type with
//!    [`Sem::infer`] (no unfolding, no reduction) and match it syntactically
//!    against the declared domain `D_i`, respecting de Bruijn shifts under
//!    `Tm::Pi` (mirroring `notation::pattern_slots`). If an omitted parameter
//!    occurs multiple times, every extracted subterm must be syntactically
//!    equal; otherwise fail closed with `E-CLS-UNSAID`.
//! 2. **`阶二` ([`recover_levels`])**: for each universe parameter
//!    `p in 0..univ_count`, scan declared parameter domains `D_0, ..., D_{m-1}`
//!    in order and take the **first** readable position:
//!    - `(甲)`: `D_k = Sort(Param(p))` reads `sem.sort_of(full_args[k])`;
//!      `D_k = Sort(Succ(Param(p)))` requires `sem.sort_of(full_args[k])` to
//!      be syntactically `Succ(inner)` and reads `inner`.
//!    - `(乙)`: `D_k` is a `Π`-chain of length `L >= 1` ending in
//!      `Sort(Param(p))` or `Sort(Succ(Param(p)))`; `sem.infer(full_args[k])`
//!      must be syntactically a `Π`-chain of identical length `L` ending in
//!      `Sort(s)`, read as in `(甲)`.
//!    Any unreadable level fails closed with `E-CLS-LEVEL-UNSAID`.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, FaceId, ItemIdx, Reach, StoreView};

use super::lexer::local_name;
use super::notation::{Note, NoteClass, Omit};
use super::parser::{ClassicalItem, SigKind};
use super::ClassicalError;
use crate::ast::{Binder, LevelAst, Term};
use crate::engine::{Entry, ItemSem, Sem, SemBody};
use crate::table::SkinSideTable;
use crate::tm::{apps, decode, deeper, has_var, inst_univ, level_literal, mk, spine, tick, DNode, GRef, Tm, T};

/// A binder in a [`RawTerm`] or [`RawItem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawBinder {
    pub name: String,
    pub ty: RawTerm,
}

/// Surface term before S3 completion (`省一` and `阶二`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawTerm {
    Prop,
    Type(LevelAst),
    Sort(LevelAst),
    Ident(String),
    Inst { name: String, levels: Vec<LevelAst> },
    Arrow { doms: Vec<RawTerm>, cod: Box<RawTerm> },
    Forall { binders: Vec<RawBinder>, body: Box<RawTerm> },
    Fun { binders: Vec<RawBinder>, body: Box<RawTerm> },
    App { head: Box<RawTerm>, args: Vec<RawTerm> },
    Let { name: String, ty: Box<RawTerm>, val: Box<RawTerm>, body: Box<RawTerm> },
    NoteApp { item: String, arity: usize, said: Vec<(usize, RawTerm)>, omit: Vec<(usize, Omit)> },
}

/// One item's signature before S3 completion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawItem {
    pub kind: SigKind,
    pub name: String,
    pub univs: Vec<String>,
    pub params: Vec<RawBinder>,
    pub ty: RawTerm,
    pub ctors: Vec<(String, RawTerm)>,
    pub rec_name: Option<String>,
}

/// What a [`CompletionRecord`] recovered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompletionKind {
    /// A universe level argument recovered by `阶二`.
    Level,
    /// A term argument recovered syntactically by `省一`.
    ByType,
}

/// One diagnostic record of a value recovered during completion (`省六`).
/// Lives outside the content-addressed store and never affects a `FaceId`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompletionRecord {
    pub item: String,
    pub kind: CompletionKind,
    pub slot: usize,
    pub recovered: String,
}

fn cerr(code: &'static str, msg: impl Into<String>) -> ClassicalError {
    ClassicalError { code, pos: 0, msg: msg.into() }
}

fn unsaid(msg: impl Into<String>) -> ClassicalError {
    cerr("E-CLS-UNSAID", msg)
}

fn level_unsaid(msg: impl Into<String>) -> ClassicalError {
    cerr("E-CLS-LEVEL-UNSAID", msg)
}

// ------------------------------------------------------------------ plain AST

fn raw_to_plain(t: RawTerm, d: u32) -> Result<Term, ClassicalError> {
    let d = deeper(d).map_err(|m| cerr("E-CLS-DEPTH", m))?;
    Ok(match t {
        RawTerm::Prop => Term::Prop,
        RawTerm::Type(l) => Term::Type(l),
        RawTerm::Sort(l) => Term::Sort(l),
        RawTerm::Ident(s) => Term::Ident(s),
        RawTerm::Inst { name, levels } => Term::Inst { name, levels },
        RawTerm::Arrow { doms, cod } => Term::Arrow {
            doms: doms.into_iter().map(|x| raw_to_plain(x, d)).collect::<Result<_, _>>()?,
            cod: Box::new(raw_to_plain(*cod, d)?),
        },
        RawTerm::Forall { binders, body } => Term::Forall {
            binders: binders
                .into_iter()
                .map(|b| Ok(Binder { name: b.name, ty: raw_to_plain(b.ty, d)? }))
                .collect::<Result<_, ClassicalError>>()?,
            body: Box::new(raw_to_plain(*body, d)?),
        },
        RawTerm::Fun { binders, body } => Term::Fun {
            binders: binders
                .into_iter()
                .map(|b| Ok(Binder { name: b.name, ty: raw_to_plain(b.ty, d)? }))
                .collect::<Result<_, ClassicalError>>()?,
            body: Box::new(raw_to_plain(*body, d)?),
        },
        RawTerm::App { head, args } => Term::App {
            head: Box::new(raw_to_plain(*head, d)?),
            args: args.into_iter().map(|x| raw_to_plain(x, d)).collect::<Result<_, _>>()?,
        },
        RawTerm::Let { name, ty, val, body } => Term::Let {
            name,
            ty: Box::new(raw_to_plain(*ty, d)?),
            val: Box::new(raw_to_plain(*val, d)?),
            body: Box::new(raw_to_plain(*body, d)?),
        },
        RawTerm::NoteApp { item, .. } => {
            return Err(unsaid(format!("notation application `{}` requires completion", item)));
        }
    })
}

impl RawItem {
    /// Pure syntactic conversion to [`ClassicalItem`] when no [`RawTerm::NoteApp`]
    /// is present. Any `NoteApp` fails closed with `E-CLS-UNSAID`.
    pub fn into_plain(self) -> Result<ClassicalItem, ClassicalError> {
        let params = self
            .params
            .into_iter()
            .map(|b| Ok(Binder { name: b.name, ty: raw_to_plain(b.ty, 0)? }))
            .collect::<Result<Vec<_>, ClassicalError>>()?;
        let ty = raw_to_plain(self.ty, 0)?;
        let ctors = self
            .ctors
            .into_iter()
            .map(|(name, t)| Ok((name, raw_to_plain(t, 0)?)))
            .collect::<Result<Vec<_>, ClassicalError>>()?;
        Ok(ClassicalItem {
            kind: self.kind,
            name: self.name,
            univs: self.univs,
            params,
            ty,
            ctors,
            rec_name: self.rec_name,
        })
    }
}

// ------------------------------------------------------------------ level & term conversion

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
pub fn level_to_ast(l: &Level, univs: &[String]) -> Result<LevelAst, ClassicalError> {
    level_to_ast_d(l, univs, 0)
}

fn level_to_ast_d(l: &Level, univs: &[String], d: u32) -> Result<LevelAst, ClassicalError> {
    let d = deeper(d).map_err(|m| cerr("E-CLS-DEPTH", m))?;
    if let Some(n) = level_lit(l) {
        return Ok(if n == 0 { LevelAst::Zero } else { LevelAst::Lit(n) });
    }
    Ok(match l {
        Level::Zero => LevelAst::Zero,
        Level::Succ(a) => LevelAst::Succ(Box::new(level_to_ast_d(a, univs, d)?)),
        Level::Max(a, b) => {
            LevelAst::Max(Box::new(level_to_ast_d(a, univs, d)?), Box::new(level_to_ast_d(b, univs, d)?))
        }
        Level::IMax(a, b) => {
            LevelAst::IMax(Box::new(level_to_ast_d(a, univs, d)?), Box::new(level_to_ast_d(b, univs, d)?))
        }
        Level::Param(p) => match univs.get(*p as usize) {
            Some(u) => LevelAst::Param(u.clone()),
            None => return Err(cerr("E-CLS-LEVEL", format!("universe parameter {} out of range", p))),
        },
    })
}

fn eval_level(l: &LevelAst, univs: &[String], d: u32) -> Result<Level, ClassicalError> {
    let d = deeper(d).map_err(|m| cerr("E-CLS-DEPTH", m))?;
    Ok(match l {
        LevelAst::Zero => Level::Zero,
        LevelAst::Lit(n) => level_literal(*n).map_err(|m| cerr("E-CLS-LEVEL", m))?,
        LevelAst::Succ(a) => Level::succ(eval_level(a, univs, d)?),
        LevelAst::Max(a, b) => Level::max(eval_level(a, univs, d)?, eval_level(b, univs, d)?),
        LevelAst::IMax(a, b) => Level::imax(eval_level(a, univs, d)?, eval_level(b, univs, d)?),
        LevelAst::Param(p) => match univs.iter().position(|u| u == p) {
            Some(i) => Level::Param(i as u16),
            None => return Err(cerr("E-CLS-LEVEL", format!("unknown universe parameter `{}`", p))),
        },
    })
}

fn fresh_binder(names: &[String], table: &SkinSideTable) -> Result<String, ClassicalError> {
    for k in 0.. {
        let Some(cand) = local_name(k) else {
            return Err(cerr("E-CLS-NAME", "exhausted local names while rebuilding term"));
        };
        if !names.iter().any(|n| n == &cand) && table.lookup(&cand).is_none() {
            return Ok(cand);
        }
    }
    unreachable!()
}

fn resolve_gref_name(
    g: GRef,
    ctor: Option<u16>,
    is_rec: bool,
    table: &SkinSideTable,
    unit_face: Option<FaceId>,
    self_ind: Option<(u16, &str)>,
) -> Result<String, ClassicalError> {
    if let (GRef::Local(i), None, false) = (g, ctor, is_rec) {
        if let Some((si, sname)) = self_ind {
            if i == si {
                return Ok(sname.to_string());
            }
        }
    }
    let (face, idx) = match g {
        GRef::Ext(face, i) => (face, ItemIdx(i)),
        GRef::Local(i) => match unit_face {
            Some(face) => (face, ItemIdx(i)),
            None => return Err(cerr("E-CLS-NODE", format!("local item {} has no unit face", i))),
        },
    };
    let inames = table
        .item_names(face, idx)
        .ok_or_else(|| cerr("E-CLS-NODE", format!("item {} missing from side table", idx.0)))?;
    if is_rec {
        inames
            .rec
            .as_ref()
            .map(|r| r.zh.clone())
            .ok_or_else(|| cerr("E-CLS-NODE", format!("item `{}` has no recursor name", inames.name.zh)))
    } else if let Some(c) = ctor {
        inames
            .ctors
            .get(c as usize)
            .map(|cn| cn.name.zh.clone())
            .ok_or_else(|| cerr("E-CLS-NODE", format!("constructor {} of `{}` missing", c, inames.name.zh)))
    } else {
        Ok(inames.name.zh.clone())
    }
}

fn ref_to_ast(name: String, ls: &[Level], univs: &[String]) -> Result<Term, ClassicalError> {
    if ls.is_empty() {
        Ok(Term::Ident(name))
    } else {
        let levels = ls.iter().map(|l| level_to_ast(l, univs)).collect::<Result<Vec<_>, _>>()?;
        Ok(Term::Inst { name, levels })
    }
}

/// Convert a working term [`T`] back into a surface [`Term`] using the exact
/// local binder names in `names` (outermost first) and universe parameter names
/// in `univs`.
pub(crate) fn tm_to_ast(
    t: &T,
    names: &[String],
    univs: &[String],
    table: &SkinSideTable,
    unit_face: Option<FaceId>,
    self_ind: Option<(u16, &str)>,
) -> Result<Term, ClassicalError> {
    let mut scope = names.to_vec();
    let mut steps = 0u64;
    tm_to_ast_d(t, &mut scope, univs, table, unit_face, self_ind, 0, &mut steps)
}

#[allow(clippy::too_many_arguments)]
fn tm_to_ast_d(
    t: &T,
    names: &mut Vec<String>,
    univs: &[String],
    table: &SkinSideTable,
    unit_face: Option<FaceId>,
    self_ind: Option<(u16, &str)>,
    d: u32,
    steps: &mut u64,
) -> Result<Term, ClassicalError> {
    let d = deeper(d).map_err(|m| cerr("E-CLS-DEPTH", m))?;
    tick(steps).map_err(|m| cerr("E-CLS-NODE", m))?;
    Ok(match &**t {
        Tm::Sort(Level::Zero) => Term::Prop,
        Tm::Sort(Level::Succ(inner)) => Term::Type(level_to_ast(inner, univs)?),
        Tm::Sort(l) => Term::Sort(level_to_ast(l, univs)?),
        Tm::Var(i) => {
            let idx = names
                .len()
                .checked_sub(*i as usize + 1)
                .ok_or_else(|| cerr("E-CLS-UNBOUND", format!("de Bruijn index {} out of range", i)))?;
            let n = &names[idx];
            if n.is_empty() {
                return Err(cerr("E-CLS-NODE", format!("unnamed binder referenced at index {}", i)));
            }
            Term::Ident(n.clone())
        }
        Tm::Const(g, ls) => {
            if let (GRef::Local(i), Some((si, sname))) = (*g, self_ind) {
                if i == si {
                    return Ok(Term::Ident(sname.to_string()));
                }
            }
            let name = resolve_gref_name(*g, None, false, table, unit_face, self_ind)?;
            ref_to_ast(name, ls, univs)?
        }
        Tm::Ctor(g, c, ls) => {
            let name = resolve_gref_name(*g, Some(*c), false, table, unit_face, self_ind)?;
            ref_to_ast(name, ls, univs)?
        }
        Tm::Rec(g, ls) => {
            let name = resolve_gref_name(*g, None, true, table, unit_face, self_ind)?;
            ref_to_ast(name, ls, univs)?
        }
        Tm::SelfInd => match self_ind {
            Some((_, sname)) => Term::Ident(sname.to_string()),
            None => return Err(cerr("E-CLS-NODE", "SelfInd outside an inductive constructor")),
        },
        Tm::App(..) => {
            let (h, args) = spine(t);
            let head = Box::new(tm_to_ast_d(&h, names, univs, table, unit_face, self_ind, d, steps)?);
            let args = args
                .iter()
                .map(|a| tm_to_ast_d(a, names, univs, table, unit_face, self_ind, d, steps))
                .collect::<Result<Vec<_>, _>>()?;
            Term::App { head, args }
        }
        Tm::Pi(a, b) => {
            let dom = tm_to_ast_d(a, names, univs, table, unit_face, self_ind, d, steps)?;
            let dep = has_var(b, 0, 0, steps).map_err(|m| cerr("E-CLS-NODE", m))?;
            if dep {
                let bn = fresh_binder(names, table)?;
                names.push(bn.clone());
                let body = tm_to_ast_d(b, names, univs, table, unit_face, self_ind, d, steps);
                names.pop();
                Term::Forall { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
            } else {
                names.push(String::new());
                let cod = tm_to_ast_d(b, names, univs, table, unit_face, self_ind, d, steps);
                names.pop();
                Term::Arrow { doms: vec![dom], cod: Box::new(cod?) }
            }
        }
        Tm::Lam(a, b) => {
            let dom = tm_to_ast_d(a, names, univs, table, unit_face, self_ind, d, steps)?;
            let bn = fresh_binder(names, table)?;
            names.push(bn.clone());
            let body = tm_to_ast_d(b, names, univs, table, unit_face, self_ind, d, steps);
            names.pop();
            Term::Fun { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
        }
        Tm::Let(a, v, b) => {
            let ty = tm_to_ast_d(a, names, univs, table, unit_face, self_ind, d, steps)?;
            let val = tm_to_ast_d(v, names, univs, table, unit_face, self_ind, d, steps)?;
            let bn = fresh_binder(names, table)?;
            names.push(bn.clone());
            let body = tm_to_ast_d(b, names, univs, table, unit_face, self_ind, d, steps);
            names.pop();
            Term::Let { name: bn, ty: Box::new(ty), val: Box::new(val), body: Box::new(body?) }
        }
        Tm::Fix(..) => return Err(cerr("E-CLS-NODE", "fixpoints have no classical representation")),
    })
}

fn fmt_level(l: &LevelAst) -> String {
    match l {
        LevelAst::Zero => String::from("0"),
        LevelAst::Lit(n) => n.to_string(),
        LevelAst::Succ(a) => format!("(succ {})", fmt_level(a)),
        LevelAst::Max(a, b) => format!("(max {} {})", fmt_level(a), fmt_level(b)),
        LevelAst::IMax(a, b) => format!("(imax {} {})", fmt_level(a), fmt_level(b)),
        LevelAst::Param(p) => p.clone(),
    }
}

fn fmt_term(t: &Term) -> String {
    match t {
        Term::Prop => String::from("理境"),
        Term::Type(l) => format!("(型 {})", fmt_level(l)),
        Term::Sort(l) => format!("(界 {})", fmt_level(l)),
        Term::Ident(s) => s.clone(),
        Term::Inst { name, levels } => {
            let ls = levels.iter().map(fmt_level).collect::<Vec<_>>().join(" ");
            format!("(@ {} {})", name, ls)
        }
        Term::Arrow { doms, cod } => {
            let ds = doms.iter().map(fmt_term).collect::<Vec<_>>().join(" ");
            format!("(箭 {} {})", ds, fmt_term(cod))
        }
        Term::Forall { binders, body } => {
            let bs = binders.iter().map(|b| format!("[{} : {}]", b.name, fmt_term(&b.ty))).collect::<Vec<_>>().join(" ");
            format!("(全 ({}) {})", bs, fmt_term(body))
        }
        Term::Fun { binders, body } => {
            let bs = binders.iter().map(|b| format!("[{} : {}]", b.name, fmt_term(&b.ty))).collect::<Vec<_>>().join(" ");
            format!("(函 ({}) {})", bs, fmt_term(body))
        }
        Term::App { head, args } => {
            let mut parts = vec![fmt_term(head)];
            parts.extend(args.iter().map(fmt_term));
            format!("({})", parts.join(" "))
        }
        Term::Let { name, ty, val, body } => {
            format!("(若 [{} : {} := {}] {})", name, fmt_term(ty), fmt_term(val), fmt_term(body))
        }
        Term::Match { .. } => String::from("<match>"),
        Term::Fix { .. } => String::from("<fix>"),
    }
}

// ------------------------------------------------------------------ 省一: by type

/// Peel `count` raw `Tm::Pi` domains from `sig` without unfolding or reducing.
fn peel_pi_doms(sig: &T, count: usize) -> Vec<T> {
    let mut doms = Vec::with_capacity(count);
    let mut cur = sig.clone();
    while doms.len() < count {
        let next = match &*cur {
            Tm::Pi(dom, body) => {
                doms.push(dom.clone());
                body.clone()
            }
            _ => break,
        };
        cur = next;
    }
    doms
}

/// Lower every free de Bruijn variable `>= cutoff` by `by`.
/// Any free variable in `cutoff .. cutoff + by` refers to a binder introduced
/// inside a `dom_i` pattern and cannot escape to an omitted argument slot.
fn unshift(t: &T, by: u32, cutoff: u32, d: u32, steps: &mut u64) -> Result<T, ClassicalError> {
    if by == 0 {
        return Ok(t.clone());
    }
    let d = deeper(d).map_err(|m| cerr("E-CLS-DEPTH", m))?;
    tick(steps).map_err(|m| unsaid(m))?;
    Ok(match &**t {
        Tm::Var(i) if *i < cutoff => t.clone(),
        Tm::Var(i) if *i < cutoff + by => {
            return Err(unsaid("recovered argument refers to a binder local to the pattern"));
        }
        Tm::Var(i) => mk(Tm::Var(*i - by)),
        Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => t.clone(),
        Tm::App(f, x) => mk(Tm::App(unshift(f, by, cutoff, d, steps)?, unshift(x, by, cutoff, d, steps)?)),
        Tm::Pi(a, b) => mk(Tm::Pi(unshift(a, by, cutoff, d, steps)?, unshift(b, by, cutoff + 1, d, steps)?)),
        Tm::Lam(a, b) => mk(Tm::Lam(unshift(a, by, cutoff, d, steps)?, unshift(b, by, cutoff + 1, d, steps)?)),
        Tm::Fix(a, b) => mk(Tm::Fix(unshift(a, by, cutoff, d, steps)?, unshift(b, by, cutoff + 1, d, steps)?)),
        Tm::Let(a, v, b) => mk(Tm::Let(
            unshift(a, by, cutoff, d, steps)?,
            unshift(v, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
    })
}

/// Syntactic match of inferred `actual` against declared pattern `pat` at
/// telescope position `source` (mirroring `notation::pattern_slots`).
/// No unfolding, no reduction, no unification, no backtracking.
fn match_pattern(
    pat: &T,
    actual: &T,
    source: usize,
    note: &Note,
    recovered: &mut [Option<T>],
    steps: &mut u64,
) -> Result<(), ClassicalError> {
    let mut todo = alloc::vec![(pat.clone(), actual.clone(), 0usize, false)];
    while let Some((p, a, depth, head)) = todo.pop() {
        tick(steps).map_err(|m| unsaid(m))?;
        match (&*p, &*a) {
            (Tm::Const(g1, _), Tm::Const(g2, _)) if g1 == g2 => {}
            (Tm::Ctor(g1, c1, _), Tm::Ctor(g2, c2, _)) if g1 == g2 && c1 == c2 => {}
            (Tm::Rec(g1, _), Tm::Rec(g2, _)) if g1 == g2 => {}
            (Tm::SelfInd, Tm::SelfInd) => {}
            (Tm::Sort(_), Tm::Sort(_)) if !head => {}
            (Tm::Var(v), _) if !head => {
                let slot = (*v as usize)
                    .checked_sub(depth)
                    .and_then(|j| source.checked_sub(j)?.checked_sub(1));
                let Some(k) = slot.filter(|k| note.omitted(*k).is_some()) else {
                    return Err(unsaid(format!(
                        "`{}`: argument {}'s pattern requires a bare omitted parameter",
                        note.item, source
                    )));
                };
                let by = u32::try_from(depth).map_err(|_| unsaid("pattern depth overflow"))?;
                let extracted = unshift(&a, by, 0, 0, steps)?;
                match &recovered[k] {
                    None => recovered[k] = Some(extracted),
                    Some(prev) if *prev == extracted => {}
                    Some(_) => {
                        return Err(unsaid(format!(
                            "`{}`: conflicting subterms recovered for omitted argument {}",
                            note.item, k
                        )));
                    }
                }
            }
            (Tm::App(f1, x1), Tm::App(f2, x2)) => {
                todo.push((f1.clone(), f2.clone(), depth, true));
                todo.push((x1.clone(), x2.clone(), depth, false));
            }
            (Tm::Pi(a1, b1), Tm::Pi(a2, b2)) if !head => {
                todo.push((a1.clone(), a2.clone(), depth, false));
                todo.push((b1.clone(), b2.clone(), depth + 1, false));
            }
            _ => {
                return Err(unsaid(format!(
                    "`{}`: inferred type of argument {} does not match declared pattern",
                    note.item, source
                )));
            }
        }
    }
    Ok(())
}

/// `省一`: recover every omitted argument of `note` syntactically from the
/// inferred types of its said arguments, returning the complete argument list
/// of length `note.arity` in the item's own slot order.
pub(crate) fn recover_omitted_by_type(
    sem: &mut Sem<'_>,
    ctx: &mut Vec<Entry>,
    sig: &T,
    note: &Note,
    said_terms: &[(usize, T)],
) -> Result<Vec<T>, ClassicalError> {
    let mut full: Vec<Option<T>> = alloc::vec![None; note.arity];
    for &(slot, ref tm) in said_terms {
        if slot >= note.arity {
            return Err(unsaid(format!("`{}`: said argument {} out of range {}", note.item, slot, note.arity)));
        }
        if full[slot].is_some() {
            return Err(unsaid(format!("`{}`: said argument {} provided twice", note.item, slot)));
        }
        if note.omitted(slot).is_some() {
            return Err(unsaid(format!("`{}`: argument {} is marked both said and omitted", note.item, slot)));
        }
        full[slot] = Some(tm.clone());
    }
    for &s in &note.said {
        if s >= note.arity || full[s].is_none() {
            return Err(unsaid(format!("`{}`: missing said argument {}", note.item, s)));
        }
    }
    let mut sources = BTreeSet::new();
    for &(k, how) in &note.omit {
        if k >= note.arity {
            return Err(unsaid(format!("`{}`: omitted argument {} out of range {}", note.item, k, note.arity)));
        }
        match how {
            Omit::Type(src) => {
                if src >= note.arity || full[src].is_none() {
                    return Err(unsaid(format!(
                        "`{}`: omitted argument {} reads from unsaid argument {}",
                        note.item, k, src
                    )));
                }
                sources.insert(src);
            }
            Omit::Ctx => {
                return Err(unsaid(format!(
                    "`{}`: context-based omission (`省二`) for argument {} is not enabled",
                    note.item, k
                )));
            }
        }
    }
    if !sources.is_empty() {
        let doms = peel_pi_doms(sig, note.arity);
        if doms.len() < note.arity {
            return Err(unsaid(format!(
                "`{}`: declared signature has fewer than {} parameters",
                note.item, note.arity
            )));
        }
        for src in sources {
            let said_arg = full[src].as_ref().unwrap().clone();
            let actual_ty = sem.infer(ctx, &said_arg, 0).map_err(|m| unsaid(format!("`{}`: {}", note.item, m)))?;
            match_pattern(&doms[src], &actual_ty, src, note, &mut full, sem.steps())?;
        }
    }
    let mut out = Vec::with_capacity(note.arity);
    for (k, slot) in full.into_iter().enumerate() {
        match slot {
            Some(t) => out.push(t),
            None => return Err(unsaid(format!("`{}`: argument {} could not be recovered", note.item, k))),
        }
    }
    Ok(out)
}

// ------------------------------------------------------------------ 阶二: levels

/// If `dom` is a `Π`-chain of length `L >= 0` ending in `Sort(Param(p))` or
/// `Sort(Succ(Param(p)))`, return `Some((L, is_type))`.
fn match_level_dom(dom: &T, p: u16) -> Option<(usize, bool)> {
    let mut cur = dom.clone();
    let mut len = 0usize;
    loop {
        let next = match &*cur {
            Tm::Pi(_, body) => {
                len += 1;
                body.clone()
            }
            Tm::Sort(Level::Param(q)) if *q == p => return Some((len, false)),
            Tm::Sort(Level::Succ(inner)) if matches!(inner.as_ref(), Level::Param(q) if *q == p) => {
                return Some((len, true));
            }
            _ => return None,
        };
        cur = next;
    }
}

/// Extract the level from `s` according to `is_type` (`界 u` vs `型 u`).
fn extract_sort_level(s: &Level, is_type: bool, p: u16, pos: usize) -> Result<Level, ClassicalError> {
    if !is_type {
        return Ok(s.clone());
    }
    match s {
        Level::Succ(inner) => Ok((**inner).clone()),
        other => Err(level_unsaid(format!(
            "universe parameter {}: domain {} expects `型 u`, got non-succ sort `{:?}`",
            p, pos, other
        ))),
    }
}

/// `阶二`: recover all `univ_count` universe levels of an item from its
/// declared signature `sig` and complete argument list `full_args`.
pub(crate) fn recover_levels(
    sem: &mut Sem<'_>,
    ctx: &mut Vec<Entry>,
    sig: &T,
    univ_count: usize,
    full_args: &[T],
) -> Result<Vec<Level>, ClassicalError> {
    if univ_count == 0 {
        return Ok(Vec::new());
    }
    let doms = peel_pi_doms(sig, full_args.len());
    let mut levels = Vec::with_capacity(univ_count);
    for p in 0..univ_count {
        let p16 = u16::try_from(p).map_err(|_| level_unsaid("universe parameter index overflow"))?;
        let mut found = None;
        for (k, dom) in doms.iter().enumerate() {
            let Some((chain_len, is_type)) = match_level_dom(dom, p16) else {
                continue;
            };
            if chain_len == 0 {
                // (甲): Sort(Param(p)) or Sort(Succ(Param(p)))
                let s = sem
                    .sort_of(ctx, &full_args[k])
                    .map_err(|m| level_unsaid(format!("universe parameter {}: {}", p, m)))?;
                found = Some(extract_sort_level(&s, is_type, p16, k)?);
            } else {
                // (乙): Π-chain of length L >= 1 ending in Sort(Param(p)) or Sort(Succ(Param(p)))
                let mut ty_k = sem
                    .infer(ctx, &full_args[k], 0)
                    .map_err(|m| level_unsaid(format!("universe parameter {}: {}", p, m)))?;
                for _ in 0..chain_len {
                    let next = match &*ty_k {
                        Tm::Pi(_, body) => body.clone(),
                        _ => {
                            return Err(level_unsaid(format!(
                                "universe parameter {}: argument {} type is shorter than the declared {}-arrow pattern",
                                p, k, chain_len
                            )));
                        }
                    };
                    ty_k = next;
                }
                match &*ty_k {
                    Tm::Sort(s) => {
                        found = Some(extract_sort_level(s, is_type, p16, k)?);
                    }
                    _ => {
                        return Err(level_unsaid(format!(
                            "universe parameter {}: argument {} type does not end in a sort after {} arrows",
                            p, k, chain_len
                        )));
                    }
                }
            }
            break;
        }
        match found {
            Some(l) => levels.push(l),
            None => {
                return Err(level_unsaid(format!(
                    "universe parameter {} has no readable argument position",
                    p
                )));
            }
        }
    }
    Ok(levels)
}

// ------------------------------------------------------------------ item completion

#[derive(Clone, Copy, Debug)]
enum Target {
    Item(GRef),
    Ctor(GRef, u16),
    Rec(GRef),
}

struct Completer<'v, 't> {
    sem: Sem<'v>,
    view: StoreView<'v, Xing>,
    table: &'t SkinSideTable,
    unit_face: Option<FaceId>,
    /// Number of earlier unit items loaded into `sem.locals`.
    earlier_len: usize,
    /// Universe parameter names of the item being completed.
    univs: Vec<String>,
    /// Local binder names (outermost first) aligned with `ctx`.
    names: Vec<String>,
    ctx: Vec<Entry>,
    /// Inside an inductive's constructors: `(self_local_idx, self_name)`.
    self_ind: Option<(u16, String)>,
    records: Vec<CompletionRecord>,
}

impl<'v, 't> Completer<'v, 't> {
    fn new(
        view: StoreView<'v, Xing>,
        table: &'t SkinSideTable,
        unit_face: Option<FaceId>,
        item_idx: usize,
        univs: Vec<String>,
    ) -> Result<Self, ClassicalError> {
        let mut sem = Sem::new(view);
        let mut earlier_len = 0;
        if let Some(face) = unit_face {
            let zi = view
                .get(face)
                .ok_or_else(|| cerr("E-CLS-NODE", "unit face is not in the store"))?;
            let unames = table
                .unit(face)
                .ok_or_else(|| cerr("E-CLS-NODE", "unit has no names in the side table"))?;
            if unames.items.len() != zi.items().len() {
                return Err(cerr("E-CLS-NODE", "side table and unit disagree on item count"));
            }
            if item_idx > zi.items().len() {
                return Err(cerr("E-CLS-NODE", format!("item index {} out of range", item_idx)));
            }
            let nodes = decode(zi.nodes(), zi.imports(), None).map_err(|m| cerr("E-CLS-NODE", m))?;
            for (i, meta) in zi.items().iter().take(item_idx).enumerate() {
                let node = |l: daoli_wen_ti::Local| nodes.0.get(l.0 as usize);
                let univ = meta.univ_params as usize;
                let sig = match node(meta.sig).map(|n| n.term()) {
                    Some(Ok(t)) => t.clone(),
                    _ => return Err(cerr("E-CLS-NODE", "an earlier item's signature is not a term")),
                };
                sem.locals.push(Rc::new(ItemSem { univ, sig: sig.clone(), body: SemBody::Opaque }));
                if let Body::Shown(l) = meta.body {
                    let body = match node(l) {
                        Some(DNode::T(t)) => Some(SemBody::Def(t.clone())),
                        Some(DNode::Ind(ind)) => sem
                            .ind_sem(GRef::Local(i as u16), univ, ind)
                            .ok()
                            .map(|s| SemBody::Ind(Rc::new(s))),
                        None => None,
                    };
                    if let Some(body) = body {
                        sem.locals[i] = Rc::new(ItemSem { univ, sig, body });
                    }
                }
            }
            earlier_len = item_idx;
        }
        Ok(Completer {
            sem,
            view,
            table,
            unit_face,
            earlier_len,
            univs,
            names: Vec::new(),
            ctx: Vec::new(),
            self_ind: None,
            records: Vec::new(),
        })
    }

    fn lookup_local(&self, name: &str) -> Option<u32> {
        self.names.iter().rev().position(|n| n == name).map(|i| i as u32)
    }

    fn resolve_target(&self, name: &str) -> Result<Option<Target>, ClassicalError> {
        if let Some(face) = self.unit_face {
            if let Some(unames) = self.table.unit(face) {
                for (i, it) in unames.items.iter().take(self.earlier_len).enumerate() {
                    let g = GRef::Local(i as u16);
                    if it.name.is(name) {
                        return Ok(Some(Target::Item(g)));
                    }
                    if it.rec.as_ref().map_or(false, |r| r.is(name)) {
                        return Ok(Some(Target::Rec(g)));
                    }
                    for (c, cn) in it.ctors.iter().enumerate() {
                        if cn.name.is(name) {
                            return Ok(Some(Target::Ctor(g, c as u16)));
                        }
                    }
                }
            }
        }
        let Some(r) = self.table.lookup(name) else {
            return Ok(None);
        };
        let (face, item, t) = match r {
            crate::table::NameRef::Item { face, item } => (face, item, Target::Item(GRef::Ext(face, item.0))),
            crate::table::NameRef::Ctor { face, item, ctor } => {
                (face, item, Target::Ctor(GRef::Ext(face, item.0), ctor))
            }
            crate::table::NameRef::Rec { face, item } => (face, item, Target::Rec(GRef::Ext(face, item.0))),
        };
        match self.view.item_meta(face, item) {
            None => Err(cerr("E-CLS-NODE", format!("`{}` names a unit not in the store", name))),
            Some(m) if m.reach != Reach::Out => Err(cerr(
                "E-CLS-UNBOUND",
                format!("`{}` is an `In` item of another unit and cannot be cited", name),
            )),
            Some(_) => Ok(Some(t)),
        }
    }

    /// Fetch `(univ_count, raw_sig_for_recovery)` for a target.
    /// For constructors, `SelfInd` is instantiated to `Const(g, ident)` so
    /// pattern matching works uniformly against inferred types.
    fn target_sig(&mut self, name: &str, t: Target) -> Result<(usize, Option<T>), ClassicalError> {
        match t {
            Target::Item(g) => {
                let s = self.sem.item(g).map_err(|m| cerr("E-CLS-NODE", m))?;
                Ok((s.univ, Some(s.sig.clone())))
            }
            Target::Ctor(g, c) => {
                let ind = self.sem.ind(g).map_err(|m| cerr("E-CLS-NODE", m))?;
                let ct = ind
                    .ctor_tys
                    .get(c as usize)
                    .ok_or_else(|| cerr("E-CLS-NODE", format!("constructor `{}` out of range", name)))?;
                let ident: Vec<Level> = (0..ind.univ).map(|i| Level::Param(i as u16)).collect();
                let inst_ct = inst_univ(ct, &ident, Some(g), 0, self.sem.steps())
                    .map_err(|m| cerr("E-CLS-NODE", m))?;
                Ok((ind.univ, Some(inst_ct)))
            }
            Target::Rec(g) => {
                let ind = self.sem.ind(g).map_err(|m| cerr("E-CLS-NODE", m))?;
                Ok((ind.rec_levels(), None))
            }
        }
    }

    fn build_head_tm(&self, t: Target, ls: Vec<Level>) -> T {
        let ls: Rc<[Level]> = ls.into();
        mk(match t {
            Target::Item(g) => Tm::Const(g, ls),
            Target::Ctor(g, c) => Tm::Ctor(g, c, ls),
            Target::Rec(g) => Tm::Rec(g, ls),
        })
    }

    fn self_ind_ref(&self) -> Option<(u16, &str)> {
        self.self_ind.as_ref().map(|(i, s)| (*i, s.as_str()))
    }

    fn self_ident_levels(&self) -> Vec<Level> {
        (0..self.univs.len()).map(|i| Level::Param(i as u16)).collect()
    }

    fn push(&mut self, name: String, ty: T, val: Option<T>) {
        self.names.push(name);
        self.ctx.push(Entry { ty, val });
    }

    fn truncate(&mut self, base: usize) {
        self.names.truncate(base);
        self.ctx.truncate(base);
    }

    fn complete_term(&mut self, t: &RawTerm, d: u32) -> Result<(Term, T), ClassicalError> {
        let d = deeper(d).map_err(|m| cerr("E-CLS-DEPTH", m))?;
        match t {
            RawTerm::Prop => Ok((Term::Prop, mk(Tm::Sort(Level::Zero)))),
            RawTerm::Type(l) => {
                let lv = eval_level(l, &self.univs, 0)?;
                Ok((Term::Type(l.clone()), mk(Tm::Sort(Level::succ(lv)))))
            }
            RawTerm::Sort(l) => {
                let lv = eval_level(l, &self.univs, 0)?;
                Ok((Term::Sort(l.clone()), mk(Tm::Sort(lv))))
            }
            RawTerm::Ident(name) => {
                if let Some(i) = self.lookup_local(name) {
                    return Ok((Term::Ident(name.clone()), mk(Tm::Var(i))));
                }
                if let Some((si, sname)) = &self.self_ind {
                    if name == sname {
                        let ls = self.self_ident_levels();
                        return Ok((Term::Ident(name.clone()), mk(Tm::Const(GRef::Local(*si), ls.into()))));
                    }
                }
                let Some(tg) = self.resolve_target(name)? else {
                    return Err(cerr("E-CLS-UNBOUND", format!("unbound name `{}`", name)));
                };
                let (want, _) = self.target_sig(name, tg)?;
                if want > 0 {
                    return Err(level_unsaid(format!(
                        "`{}` takes {} universe level(s) and has no arguments to read them from",
                        name, want
                    )));
                }
                Ok((Term::Ident(name.clone()), self.build_head_tm(tg, Vec::new())))
            }
            RawTerm::Inst { name, levels } => {
                if let Some((si, sname)) = &self.self_ind {
                    if name == sname {
                        let own = levels.len() == self.univs.len()
                            && levels
                                .iter()
                                .zip(&self.univs)
                                .all(|(l, u)| matches!(l, LevelAst::Param(p) if p == u));
                        if !own {
                            return Err(cerr(
                                "E-CLS-LEVEL",
                                format!("`{}` inside its own constructors takes its own universe parameters", name),
                            ));
                        }
                        let ls = self.self_ident_levels();
                        return Ok((
                            Term::Inst { name: name.clone(), levels: levels.clone() },
                            mk(Tm::Const(GRef::Local(*si), ls.into())),
                        ));
                    }
                }
                let ls = levels
                    .iter()
                    .map(|l| eval_level(l, &self.univs, 0))
                    .collect::<Result<Vec<_>, _>>()?;
                let Some(tg) = self.resolve_target(name)? else {
                    return Err(cerr("E-CLS-UNBOUND", format!("unbound name `{}`", name)));
                };
                let (want, _) = self.target_sig(name, tg)?;
                if ls.len() != want {
                    return Err(cerr(
                        "E-CLS-LEVEL",
                        format!("`{}` takes {} universe level(s), given {}", name, want, ls.len()),
                    ));
                }
                Ok((
                    Term::Inst { name: name.clone(), levels: levels.clone() },
                    self.build_head_tm(tg, ls),
                ))
            }
            RawTerm::Arrow { doms, cod } => {
                let base = self.names.len();
                let mut dom_asts = Vec::with_capacity(doms.len());
                let mut dom_tms = Vec::with_capacity(doms.len());
                for dm in doms {
                    let (a, tm) = self.complete_term(dm, d)?;
                    self.push(String::new(), tm.clone(), None);
                    dom_asts.push(a);
                    dom_tms.push(tm);
                }
                let (cod_ast, cod_tm) = self.complete_term(cod, d)?;
                self.truncate(base);
                let tm = dom_tms.into_iter().rev().fold(cod_tm, |acc, dm| mk(Tm::Pi(dm, acc)));
                Ok((Term::Arrow { doms: dom_asts, cod: Box::new(cod_ast) }, tm))
            }
            RawTerm::Forall { binders, body } => {
                let base = self.names.len();
                let mut b_asts = Vec::with_capacity(binders.len());
                let mut b_tms = Vec::with_capacity(binders.len());
                for b in binders {
                    let (ty_ast, ty_tm) = self.complete_term(&b.ty, d)?;
                    self.push(b.name.clone(), ty_tm.clone(), None);
                    b_asts.push(Binder { name: b.name.clone(), ty: ty_ast });
                    b_tms.push(ty_tm);
                }
                let (body_ast, body_tm) = self.complete_term(body, d)?;
                self.truncate(base);
                let tm = b_tms.into_iter().rev().fold(body_tm, |acc, dm| mk(Tm::Pi(dm, acc)));
                Ok((Term::Forall { binders: b_asts, body: Box::new(body_ast) }, tm))
            }
            RawTerm::Fun { binders, body } => {
                let base = self.names.len();
                let mut b_asts = Vec::with_capacity(binders.len());
                let mut b_tms = Vec::with_capacity(binders.len());
                for b in binders {
                    let (ty_ast, ty_tm) = self.complete_term(&b.ty, d)?;
                    self.push(b.name.clone(), ty_tm.clone(), None);
                    b_asts.push(Binder { name: b.name.clone(), ty: ty_ast });
                    b_tms.push(ty_tm);
                }
                let (body_ast, body_tm) = self.complete_term(body, d)?;
                self.truncate(base);
                let tm = b_tms.into_iter().rev().fold(body_tm, |acc, dm| mk(Tm::Lam(dm, acc)));
                Ok((Term::Fun { binders: b_asts, body: Box::new(body_ast) }, tm))
            }
            RawTerm::Let { name, ty, val, body } => {
                let (ty_ast, ty_tm) = self.complete_term(ty, d)?;
                let (val_ast, val_tm) = self.complete_term(val, d)?;
                self.push(name.clone(), ty_tm.clone(), Some(val_tm.clone()));
                let res = self.complete_term(body, d);
                self.names.pop();
                self.ctx.pop();
                let (body_ast, body_tm) = res?;
                Ok((
                    Term::Let {
                        name: name.clone(),
                        ty: Box::new(ty_ast),
                        val: Box::new(val_ast),
                        body: Box::new(body_ast),
                    },
                    mk(Tm::Let(ty_tm, val_tm, body_tm)),
                ))
            }
            RawTerm::App { head, args } => {
                // Inside-out: complete arguments first.
                let mut arg_asts = Vec::with_capacity(args.len());
                let mut arg_tms = Vec::with_capacity(args.len());
                for a in args {
                    let (ast, tm) = self.complete_term(a, d)?;
                    arg_asts.push(ast);
                    arg_tms.push(tm);
                }
                // Check for unranked registered head `Ident(name)`.
                if let RawTerm::Ident(name) = head.as_ref() {
                    if let Some(i) = self.lookup_local(name) {
                        let htm = mk(Tm::Var(i));
                        return Ok((
                            Term::App { head: Box::new(Term::Ident(name.clone())), args: arg_asts },
                            apps(htm, &arg_tms),
                        ));
                    }
                    if let Some((si, sname)) = &self.self_ind {
                        if name == sname {
                            let ls = self.self_ident_levels();
                            let htm = mk(Tm::Const(GRef::Local(*si), ls.into()));
                            return Ok((
                                Term::App { head: Box::new(Term::Ident(name.clone())), args: arg_asts },
                                apps(htm, &arg_tms),
                            ));
                        }
                    }
                    let Some(tg) = self.resolve_target(name)? else {
                        return Err(cerr("E-CLS-UNBOUND", format!("unbound name `{}`", name)));
                    };
                    let (want, sig_opt) = self.target_sig(name, tg)?;
                    let (head_ast, ls) = if want == 0 {
                        (Term::Ident(name.clone()), Vec::new())
                    } else {
                        let Some(sig) = sig_opt else {
                            return Err(level_unsaid(format!(
                                "`{}` takes {} universe level(s) that cannot be read from arguments",
                                name, want
                            )));
                        };
                        let ls = recover_levels(&mut self.sem, &mut self.ctx, &sig, want, &arg_tms)?;
                        let level_asts = ls
                            .iter()
                            .map(|l| level_to_ast(l, &self.univs))
                            .collect::<Result<Vec<_>, _>>()?;
                        for (slot, la) in level_asts.iter().enumerate() {
                            self.records.push(CompletionRecord {
                                item: name.clone(),
                                kind: CompletionKind::Level,
                                slot,
                                recovered: fmt_level(la),
                            });
                        }
                        (Term::Inst { name: name.clone(), levels: level_asts }, ls)
                    };
                    let htm = self.build_head_tm(tg, ls);
                    return Ok((Term::App { head: Box::new(head_ast), args: arg_asts }, apps(htm, &arg_tms)));
                }
                let (head_ast, head_tm) = self.complete_term(head, d)?;
                Ok((Term::App { head: Box::new(head_ast), args: arg_asts }, apps(head_tm, &arg_tms)))
            }
            RawTerm::NoteApp { item, arity, said, omit } => {
                // Inside-out: complete every said argument first.
                let mut said_asts: Vec<Option<Term>> = alloc::vec![None; *arity];
                let mut said_tms: Vec<(usize, T)> = Vec::with_capacity(said.len());
                for (slot, rt) in said {
                    if *slot >= *arity {
                        return Err(unsaid(format!("`{}`: said argument {} out of range {}", item, slot, arity)));
                    }
                    if said_asts[*slot].is_some() {
                        return Err(unsaid(format!("`{}`: said argument {} provided twice", item, slot)));
                    }
                    let (ast, tm) = self.complete_term(rt, d)?;
                    said_asts[*slot] = Some(ast);
                    said_tms.push((*slot, tm));
                }
                let Some(tg) = self.resolve_target(item)? else {
                    return Err(cerr("E-CLS-UNBOUND", format!("unbound notation target `{}`", item)));
                };
                let (want, sig_opt) = self.target_sig(item, tg)?;
                let Some(sig) = sig_opt else {
                    return Err(unsaid(format!("`{}`: recursor cannot be completed via notation", item)));
                };
                let note = Note {
                    item: item.clone(),
                    class: NoteClass::Role,
                    word: item.clone(),
                    arity: *arity,
                    said: said.iter().map(|(s, _)| *s).collect(),
                    subject: None,
                    yi: Vec::new(),
                    yu: Vec::new(),
                    open: false,
                    omit: omit.clone(),
                };
                // Step 1: 省一 — recover omitted arguments by type.
                let full_tms = recover_omitted_by_type(&mut self.sem, &mut self.ctx, &sig, &note, &said_tms)?;
                let mut full_asts = Vec::with_capacity(*arity);
                for (slot, tm) in full_tms.iter().enumerate() {
                    if let Some(ast) = said_asts[slot].take() {
                        full_asts.push(ast);
                    } else {
                        let ast = tm_to_ast(
                            tm,
                            &self.names,
                            &self.univs,
                            self.table,
                            self.unit_face,
                            self.self_ind_ref(),
                        )?;
                        self.records.push(CompletionRecord {
                            item: item.clone(),
                            kind: CompletionKind::ByType,
                            slot,
                            recovered: fmt_term(&ast),
                        });
                        full_asts.push(ast);
                    }
                }
                // Step 2: 阶二 — recover omitted universe levels.
                let (head_ast, ls) = if want == 0 {
                    (Term::Ident(item.clone()), Vec::new())
                } else {
                    let ls = recover_levels(&mut self.sem, &mut self.ctx, &sig, want, &full_tms)?;
                    let level_asts = ls
                        .iter()
                        .map(|l| level_to_ast(l, &self.univs))
                        .collect::<Result<Vec<_>, _>>()?;
                    for (slot, la) in level_asts.iter().enumerate() {
                        self.records.push(CompletionRecord {
                            item: item.clone(),
                            kind: CompletionKind::Level,
                            slot,
                            recovered: fmt_level(la),
                        });
                    }
                    (Term::Inst { name: item.clone(), levels: level_asts }, ls)
                };
                let htm = self.build_head_tm(tg, ls);
                let full_tm = apps(htm, &full_tms);
                let full_ast = if full_asts.is_empty() {
                    head_ast
                } else {
                    Term::App { head: Box::new(head_ast), args: full_asts }
                };
                Ok((full_ast, full_tm))
            }
        }
    }
}

/// Complete a [`RawItem`] into a [`ClassicalItem`] with all omitted arguments
/// (`省一`) and universe levels (`阶二`) filled in, returning the completed item
/// and the diagnostic [`CompletionRecord`] log.
///
/// When `unit_face` is `Some(face)`, earlier declarations `0..item_idx` of that
/// unit are loaded into the inferencer (so private `In` items declared earlier
/// in the same unit resolve cleanly).
pub fn complete_item(
    raw: &RawItem,
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    unit_face: Option<FaceId>,
    item_idx: usize,
) -> Result<(ClassicalItem, Vec<CompletionRecord>), ClassicalError> {
    let mut c = Completer::new(view, table, unit_face, item_idx, raw.univs.clone())?;
    let mut params = Vec::with_capacity(raw.params.len());
    let mut param_tms = Vec::with_capacity(raw.params.len());
    for p in &raw.params {
        let (ty_ast, ty_tm) = c.complete_term(&p.ty, 0)?;
        c.push(p.name.clone(), ty_tm.clone(), None);
        params.push(Binder { name: p.name.clone(), ty: ty_ast });
        param_tms.push(ty_tm);
    }
    let (ty, ty_tm) = c.complete_term(&raw.ty, 0)?;
    let mut ctors = Vec::with_capacity(raw.ctors.len());
    if raw.kind == SigKind::Ind {
        let arity_tm = param_tms.into_iter().rev().fold(ty_tm, |acc, dm| mk(Tm::Pi(dm, acc)));
        let self_idx = u16::try_from(c.sem.locals.len()).map_err(|_| cerr("E-CLS-NODE", "too many local items"))?;
        c.sem.locals.push(Rc::new(ItemSem {
            univ: raw.univs.len(),
            sig: arity_tm,
            body: SemBody::Opaque,
        }));
        c.self_ind = Some((self_idx, raw.name.clone()));
        let base = c.names.len();
        for (cname, cty) in &raw.ctors {
            let (cty_ast, _) = c.complete_term(cty, 0)?;
            c.truncate(base);
            ctors.push((cname.clone(), cty_ast));
        }
        c.self_ind = None;
    }
    let item = ClassicalItem {
        kind: raw.kind,
        name: raw.name.clone(),
        univs: raw.univs.clone(),
        params,
        ty,
        ctors,
        rec_name: raw.rec_name.clone(),
    };
    Ok((item, c.records))
}

/// S3 completion hook for `printer` (`印一`, `阶二`, `阶三`, `省一`).
///
/// Returns `true` iff omitting `levels` (and, when `note` is `Some`, its
/// `omit` arguments) syntactically recovers the exact original `levels` and
/// `args` with zero guessing.
pub(crate) fn complete_omit_check(
    sem: &mut Sem<'_>,
    ctx: &mut Vec<Entry>,
    head: &T,
    levels: &[Level],
    note: Option<&Note>,
    args: &[T],
) -> bool {
    let (univ_count, sig) = match &**head {
        Tm::Const(g, _) => match sem.item(*g) {
            Ok(s) => (s.univ, s.sig.clone()),
            Err(_) => return false,
        },
        Tm::Ctor(g, c, _) => {
            let ind = match sem.ind(*g) {
                Ok(ind) => ind,
                Err(_) => return false,
            };
            let Some(ct) = ind.ctor_tys.get(*c as usize) else {
                return false;
            };
            let ident: Vec<Level> = (0..ind.univ).map(|i| Level::Param(i as u16)).collect();
            let inst_ct = match inst_univ(ct, &ident, Some(*g), 0, sem.steps()) {
                Ok(t) => t,
                Err(_) => return false,
            };
            (ind.univ, inst_ct)
        }
        Tm::SelfInd => return levels.is_empty() && note.map_or(true, |n| n.omit.is_empty()),
        _ => return false,
    };
    let full_args: Vec<T> = if let Some(n) = note {
        if n.omits() {
            if args.len() != n.arity {
                return false;
            }
            let Some(said) = n.said.iter().map(|&s| args.get(s).map(|t| (s, t.clone()))).collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            let Ok(rec) = recover_omitted_by_type(sem, ctx, &sig, n, &said) else {
                return false;
            };
            if rec.len() != args.len() || !rec.iter().zip(args.iter()).all(|(a, b)| a == b) {
                return false;
            }
            rec
        } else {
            args.to_vec()
        }
    } else {
        args.to_vec()
    };
    if !levels.is_empty() {
        if levels.len() != univ_count {
            return false;
        }
        let Ok(rec_lv) = recover_levels(sem, ctx, &sig, univ_count, &full_args) else {
            return false;
        };
        if rec_lv != levels {
            return false;
        }
    }
    true
}

// ------------------------------------------------------------------ tests

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{admit_source, admit_unit, elaborate_unit, parse_wenz, Skin, UnitAst, UnitNames};
    use daoli_wen_li::WenLiLaw;
    use daoli_wen_ti::{Fuel, Store};

    const C0: &str = include_str!("../../../../wen-native/00_c0_bootstrap.wenz");
    const C1: &str = include_str!("../../../../wen-native/01_c1_four_laws.wenz");
    const C2: &str = include_str!("../../../../wen-native/02_c2_emergence_and_genesis.wenz");
    const CORPUS: [&str; 3] = [C0, C1, C2];

    fn fuel() -> Fuel {
        Fuel::new(u64::MAX)
    }

    fn load_c0() -> (Store<Xing, WenLiLaw>, SkinSideTable) {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        admit_source(&mut store, &mut table, C0, Skin::Zh, &mut fuel()).expect("C0 admits");
        (store, table)
    }

    fn load_c2() -> (Store<Xing, WenLiLaw>, SkinSideTable) {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut f = fuel();
        for s in CORPUS {
            admit_source(&mut store, &mut table, s, Skin::Zh, &mut f).expect("corpus admits");
        }
        (store, table)
    }

    fn same(store: &Store<Xing, WenLiLaw>, table: &SkinSideTable, unit: &UnitAst, want: &UnitNames) {
        let elab = elaborate_unit(store.view(), table, unit).expect("elaborates");
        assert_eq!(elab.names.face, want.face, "face mismatch for {}", unit.id);
        assert_eq!(elab.names.root, want.root, "root mismatch for {}", unit.id);
    }

    fn id(s: &str) -> RawTerm {
        RawTerm::Ident(s.to_string())
    }

    fn app(head: &str, args: Vec<RawTerm>) -> RawTerm {
        RawTerm::App { head: Box::new(id(head)), args }
    }

    fn note_app(item: &str, arity: usize, said: Vec<(usize, RawTerm)>, omit: Vec<(usize, Omit)>) -> RawTerm {
        RawTerm::NoteApp { item: item.to_string(), arity, said, omit }
    }

    /// The exact S1 blocker: identical unranked `有甲属试域使真` completes to
    /// `一阶之有` in store 1 (`试域 : 界 1 := 理境`) and `二阶之有` in store 2
    /// (`试域 : 界 2 := (型 零)`), and both graft & elaborate bit-for-bit to
    /// their exact original `FaceId` and `RootId`.
    #[test]
    fn two_store_unranked_existential_completes_to_exact_faces() {
        let mut completed_items = Vec::new();
        for (domain, rank, expected_level) in [
            ("理境", "1", LevelAst::Lit(1)),
            ("(型 零)", "2", LevelAst::Lit(2)),
        ] {
            let (mut store, mut table) = load_c0();
            let domain_unit = format!(
                "(子 CLS-DOM|\"域单元\"|\"Domain\" (出 用 透 试域|Carrier (理) () : (界 {rank}) := {domain}))"
            );
            admit_source(&mut store, &mut table, &domain_unit, Skin::Zh, &mut fuel()).unwrap();
            let prop_src = format!("((@ 有 {rank}) 试域 (函 ([x : 试域]) 真))");
            let source = format!(
                "(子 CLS-USE|\"句单元\"|\"Use\" (出 律 藏 试律|Law (理) ([h : {prop_src}]) : {prop_src} := h))"
            );
            let mut unit = parse_wenz(&source, Skin::Zh).unwrap().remove(0);
            let want = elaborate_unit(store.view(), &table, &unit).unwrap().names;

            let unranked_prop = app(
                "有",
                vec![
                    id("试域"),
                    RawTerm::Fun {
                        binders: vec![RawBinder { name: "甲".to_string(), ty: id("试域") }],
                        body: Box::new(id("真")),
                    },
                ],
            );
            let raw = RawItem {
                kind: SigKind::Law,
                name: "试律".to_string(),
                univs: Vec::new(),
                params: Vec::new(),
                ty: RawTerm::Arrow { doms: vec![unranked_prop.clone()], cod: Box::new(unranked_prop) },
                ctors: Vec::new(),
                rec_name: None,
            };

            let (item, records) = complete_item(&raw, store.view(), &table, None, 0).expect("completes");
            assert_eq!(records.len(), 2);
            assert!(records.iter().all(|r| r.item == "有" && r.kind == CompletionKind::Level && r.slot == 0));
            match &item.ty {
                Term::Arrow { doms, cod } => {
                    for side in [&doms[0], cod.as_ref()] {
                        match side {
                            Term::App { head, .. } => match head.as_ref() {
                                Term::Inst { name, levels } => {
                                    assert_eq!(name, "有");
                                    assert_eq!(levels, core::slice::from_ref(&expected_level));
                                }
                                other => panic!("expected Inst, got {:?}", other),
                            },
                            other => panic!("expected App, got {:?}", other),
                        }
                    }
                }
                other => panic!("expected Arrow, got {:?}", other),
            }
            completed_items.push(item.clone());
            unit.decls[0] = item.graft(&unit.decls[0]).unwrap();
            same(&store, &table, &unit, &want);
        }
        assert_ne!(completed_items[0], completed_items[1]);
    }

    #[test]
    fn into_plain_converts_clean_and_rejects_note_app() {
        let ok = RawItem {
            kind: SigKind::Law,
            name: "空消命".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![RawBinder { name: "甲".to_string(), ty: RawTerm::Prop }],
                body: Box::new(RawTerm::Arrow { doms: vec![id("空")], cod: Box::new(id("甲")) }),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let plain = ok.into_plain().expect("plain conversion succeeds");
        assert_eq!(plain.name, "空消命");

        let bad = RawItem {
            kind: SigKind::Law,
            name: "试".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: note_app("同", 3, vec![(1, id("数零")), (2, id("数零"))], vec![(0, Omit::Type(1))]),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(bad.into_plain().unwrap_err().code, "E-CLS-UNSAID");
    }

    /// `省一` + `阶二` on `同`, `积首`, `积次`, `闭`, `单调算子`, `大极`,
    /// `参无关`, `焦蕴`, `子境`, `子储`, `子守`.
    #[test]
    fn sheng_yi_and_jie_er_recover_trunk_notations() {
        let (store, table) = load_c2();

        // 同: omit 0 from 1; level 0 from 0 (数 : Type 0 = Sort 1 -> level 1)
        let eq_raw = RawItem {
            kind: SigKind::Law,
            name: "试同".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![RawBinder { name: "甲".to_string(), ty: id("数") }],
                body: Box::new(note_app("同", 3, vec![(1, id("甲")), (2, id("甲"))], vec![(0, Omit::Type(1))])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (item, recs) = complete_item(&eq_raw, store.view(), &table, None, 0).expect("同 completes");
        assert!(recs.iter().any(|r| r.item == "同" && r.kind == CompletionKind::ByType && r.slot == 0 && r.recovered == "数"));
        assert!(recs.iter().any(|r| r.item == "同" && r.kind == CompletionKind::Level && r.slot == 0 && r.recovered == "1"));
        assert!(matches!(item.ty, Term::Forall { .. }));

        // 积首 / 积次: omit 0,1 from 2; levels 0,1 from 0,1
        for op in ["积首", "积次"] {
            let raw = RawItem {
                kind: SigKind::Def,
                name: "试积".to_string(),
                univs: vec!["甲".to_string()],
                params: vec![
                    RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder {
                        name: "丙".to_string(),
                        ty: app("积", vec![id("乙"), id("数")]),
                    },
                ],
                ty: note_app(op, 3, vec![(2, id("丙"))], vec![(0, Omit::Type(2)), (1, Omit::Type(2))]),
                ctors: Vec::new(),
                rec_name: None,
            };
            let (_, recs) = complete_item(&raw, store.view(), &table, None, 0).unwrap_or_else(|e| panic!("{op}: {e}"));
            assert_eq!(recs.iter().filter(|r| r.item == op && r.kind == CompletionKind::ByType).count(), 2, "{op}");
            assert_eq!(recs.iter().filter(|r| r.item == op && r.kind == CompletionKind::Level).count(), 2, "{op}");
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 0 && r.recovered == "甲"));
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 1 && r.recovered == "0"));
        }

        // 闭: said [(2, P), (1, R)] (sentence order reversed!), omit [(0, Type(2))]
        let closed_raw = RawItem {
            kind: SigKind::Law,
            name: "试闭".to_string(),
            univs: vec!["甲".to_string()],
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![
                    RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder {
                        name: "丙".to_string(),
                        ty: RawTerm::Arrow { doms: vec![id("乙"), id("乙")], cod: Box::new(RawTerm::Prop) },
                    },
                    RawBinder {
                        name: "丁".to_string(),
                        ty: RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) },
                    },
                ],
                body: Box::new(note_app("闭", 3, vec![(2, id("丁")), (1, id("丙"))], vec![(0, Omit::Type(2))])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (closed_item, recs) = complete_item(&closed_raw, store.view(), &table, None, 0).expect("闭 completes");
        assert!(recs.iter().any(|r| r.item == "闭" && r.kind == CompletionKind::ByType && r.slot == 0 && r.recovered == "乙"));
        assert!(recs.iter().any(|r| r.item == "闭" && r.kind == CompletionKind::Level && r.slot == 0 && r.recovered == "甲"));
        if let Term::Forall { body, .. } = closed_item.ty {
            if let Term::App { args, .. } = *body {
                assert_eq!(args, vec![Term::Ident("乙".into()), Term::Ident("丙".into()), Term::Ident("丁".into())]);
            } else {
                panic!("expected App");
            }
        } else {
            panic!("expected Forall");
        }

        // 单调算子: slot 0 appears twice in dom_1 ((S -> Prop) -> (S -> Prop))
        let mono_raw = RawItem {
            kind: SigKind::Law,
            name: "试单调".to_string(),
            univs: vec!["甲".to_string()],
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![
                    RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder {
                        name: "丙".to_string(),
                        ty: RawTerm::Arrow {
                            doms: vec![RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) }],
                            cod: Box::new(RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) }),
                        },
                    },
                ],
                body: Box::new(note_app("单调算子", 2, vec![(1, id("丙"))], vec![(0, Omit::Type(1))])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (_, recs) = complete_item(&mono_raw, store.view(), &table, None, 0).expect("单调算子 completes");
        assert!(recs.iter().any(|r| r.item == "单调算子" && r.kind == CompletionKind::ByType && r.recovered == "乙"));
        assert!(recs.iter().any(|r| r.item == "单调算子" && r.kind == CompletionKind::Level && r.recovered == "甲"));

        // 大极: both role (arity 3) and poss (arity 2)
        let gfp_role = RawItem {
            kind: SigKind::Law,
            name: "试大极".to_string(),
            univs: vec!["甲".to_string()],
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![
                    RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder {
                        name: "丙".to_string(),
                        ty: RawTerm::Arrow {
                            doms: vec![RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) }],
                            cod: Box::new(RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) }),
                        },
                    },
                    RawBinder { name: "丁".to_string(), ty: id("乙") },
                ],
                body: Box::new(note_app("大极", 3, vec![(1, id("丙")), (2, id("丁"))], vec![(0, Omit::Type(1))])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (_, recs) = complete_item(&gfp_role, store.view(), &table, None, 0).expect("大极 role completes");
        assert!(recs.iter().any(|r| r.item == "大极" && r.kind == CompletionKind::ByType && r.slot == 0 && r.recovered == "乙"));

        let gfp_poss = RawItem {
            kind: SigKind::Def,
            name: "试大极集".to_string(),
            univs: vec!["甲".to_string()],
            params: vec![
                RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                RawBinder {
                    name: "丙".to_string(),
                    ty: RawTerm::Arrow {
                        doms: vec![RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) }],
                        cod: Box::new(RawTerm::Arrow { doms: vec![id("乙")], cod: Box::new(RawTerm::Prop) }),
                    },
                },
            ],
            ty: RawTerm::Arrow {
                doms: vec![note_app("大极", 2, vec![(1, id("丙"))], vec![(0, Omit::Type(1))])],
                cod: Box::new(RawTerm::Prop),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (_, recs) = complete_item(&gfp_poss, store.view(), &table, None, 0).expect("大极 poss completes");
        assert!(recs.iter().any(|r| r.item == "大极" && r.kind == CompletionKind::ByType && r.slot == 0 && r.recovered == "乙"));

        // 参无关: omit 0,1 from 2; levels 0,1 from 0,1
        let indep_raw = RawItem {
            kind: SigKind::Law,
            name: "试参无关".to_string(),
            univs: vec!["甲".to_string(), "乙".to_string()],
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![
                    RawBinder { name: "丙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder { name: "丁".to_string(), ty: RawTerm::Type(LevelAst::Param("乙".to_string())) },
                    RawBinder {
                        name: "戊".to_string(),
                        ty: RawTerm::Arrow { doms: vec![id("丙"), id("丁")], cod: Box::new(RawTerm::Prop) },
                    },
                ],
                body: Box::new(note_app("参无关", 3, vec![(2, id("戊"))], vec![(0, Omit::Type(2)), (1, Omit::Type(2))])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (_, recs) = complete_item(&indep_raw, store.view(), &table, None, 0).expect("参无关 completes");
        assert_eq!(recs.iter().filter(|r| r.item == "参无关" && r.kind == CompletionKind::ByType).count(), 2);
        assert_eq!(recs.iter().filter(|r| r.item == "参无关" && r.kind == CompletionKind::Level).count(), 2);

        // 焦蕴: omit 0,1,2 from 3; levels 0,1,2 from 0,1,2
        let focus_raw = RawItem {
            kind: SigKind::Law,
            name: "试焦蕴".to_string(),
            univs: vec!["甲".to_string(), "乙".to_string(), "丙".to_string()],
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![
                    RawBinder { name: "丁".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder { name: "戊".to_string(), ty: RawTerm::Type(LevelAst::Param("乙".to_string())) },
                    RawBinder { name: "己".to_string(), ty: RawTerm::Type(LevelAst::Param("丙".to_string())) },
                    RawBinder { name: "庚".to_string(), ty: app("切片族", vec![id("丁"), id("戊"), id("己")]) },
                    RawBinder { name: "辛".to_string(), ty: app("列表", vec![id("戊")]) },
                    RawBinder { name: "壬".to_string(), ty: id("丁") },
                ],
                body: Box::new(note_app(
                    "焦蕴",
                    7,
                    vec![(3, id("庚")), (4, id("辛")), (5, id("壬")), (6, id("壬"))],
                    vec![(0, Omit::Type(3)), (1, Omit::Type(3)), (2, Omit::Type(3))],
                )),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (_, recs) = complete_item(&focus_raw, store.view(), &table, None, 0).expect("焦蕴 completes");
        assert_eq!(recs.iter().filter(|r| r.item == "焦蕴" && r.kind == CompletionKind::ByType).count(), 3);
        assert_eq!(recs.iter().filter(|r| r.item == "焦蕴" && r.kind == CompletionKind::Level).count(), 3);

        // 子境 / 子储 / 子守: omit 0,1,2,3 from 4; levels 0,1,2,3 from 0,1,2,3
        for op in ["子境", "子储", "子守"] {
            let raw = RawItem {
                kind: SigKind::Law,
                name: "试子".to_string(),
                univs: vec!["甲".to_string()],
                params: Vec::new(),
                ty: RawTerm::Forall {
                    binders: vec![
                        RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                        RawBinder { name: "丙".to_string(), ty: id("数") },
                        RawBinder { name: "丁".to_string(), ty: app("子", vec![id("乙"), id("数"), id("然否"), id("乙")]) },
                        RawBinder { name: "戊".to_string(), ty: id("乙") },
                    ],
                    body: Box::new(note_app(
                        op,
                        6,
                        vec![(4, id("丁")), (5, id("戊"))],
                        vec![
                            (0, Omit::Type(4)),
                            (1, Omit::Type(4)),
                            (2, Omit::Type(4)),
                            (3, Omit::Type(4)),
                        ],
                    )),
                },
                ctors: Vec::new(),
                rec_name: None,
            };
            let (_, recs) = complete_item(&raw, store.view(), &table, None, 0).unwrap_or_else(|e| panic!("{op}: {e}"));
            assert_eq!(recs.iter().filter(|r| r.item == op && r.kind == CompletionKind::ByType).count(), 4, "{op}");
            assert_eq!(recs.iter().filter(|r| r.item == op && r.kind == CompletionKind::Level).count(), 4, "{op}");
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 0 && r.recovered == "甲"));
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 1 && r.recovered == "0"));
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 2 && r.recovered == "0"));
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 3 && r.recovered == "甲"));
        }
    }

    /// `阶二` `(乙)` on `依积`, `依首`, `依次`.
    #[test]
    fn jie_er_beta_recovers_family_levels_on_sigma() {
        let (store, table) = load_c0();

        // 依积 [u v] (A : Type u) (B : A -> Type v) : Type (max u v)
        let sigma_raw = RawItem {
            kind: SigKind::Def,
            name: "试依积".to_string(),
            univs: vec!["甲".to_string(), "乙".to_string()],
            params: vec![
                RawBinder { name: "丙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                RawBinder {
                    name: "丁".to_string(),
                    ty: RawTerm::Arrow {
                        doms: vec![id("丙")],
                        cod: Box::new(RawTerm::Type(LevelAst::Param("乙".to_string()))),
                    },
                },
            ],
            ty: app("依积", vec![id("丙"), id("丁")]),
            ctors: Vec::new(),
            rec_name: None,
        };
        let (item, recs) = complete_item(&sigma_raw, store.view(), &table, None, 0).expect("依积 completes");
        assert!(recs.iter().any(|r| r.item == "依积" && r.kind == CompletionKind::Level && r.slot == 0 && r.recovered == "甲"));
        assert!(recs.iter().any(|r| r.item == "依积" && r.kind == CompletionKind::Level && r.slot == 1 && r.recovered == "乙"));
        if let Term::App { head, .. } = item.ty {
            assert_eq!(
                *head,
                Term::Inst {
                    name: "依积".to_string(),
                    levels: vec![LevelAst::Param("甲".into()), LevelAst::Param("乙".into())],
                }
            );
        } else {
            panic!("expected App");
        }

        // 依首 and 依次: omit 0,1 from 2; level 1 recovered via (乙) from B's arrow type.
        for op in ["依首", "依次"] {
            let raw = RawItem {
                kind: SigKind::Def,
                name: "试依投".to_string(),
                univs: vec!["甲".to_string(), "乙".to_string()],
                params: vec![
                    RawBinder { name: "丙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) },
                    RawBinder {
                        name: "丁".to_string(),
                        ty: RawTerm::Arrow {
                            doms: vec![id("丙")],
                            cod: Box::new(RawTerm::Type(LevelAst::Param("乙".to_string()))),
                        },
                    },
                    RawBinder { name: "戊".to_string(), ty: app("依积", vec![id("丙"), id("丁")]) },
                ],
                ty: note_app(op, 3, vec![(2, id("戊"))], vec![(0, Omit::Type(2)), (1, Omit::Type(2))]),
                ctors: Vec::new(),
                rec_name: None,
            };
            let (_, recs) = complete_item(&raw, store.view(), &table, None, 0).unwrap_or_else(|e| panic!("{op}: {e}"));
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 0 && r.recovered == "甲"));
            assert!(recs.iter().any(|r| r.item == op && r.kind == CompletionKind::Level && r.slot == 1 && r.recovered == "乙"));
        }
    }

    /// Inductive constructor self-reference (`SelfInd`) and earlier `unit_face`
    /// item loading both work inside `complete_item`.
    #[test]
    fn self_ind_and_unit_face_earlier_items_complete_cleanly() {
        let (mut store, mut table) = load_c0();
        let unit_src = r#"
(子 CLS-SELF|"自引"|"Self"
  (内 用 透 秘型|Secret (理) () : (型 零) := 数)
  (内 用 透 用秘|UseSecret (理) ([x : 秘型]) : ((@ 同 1) 秘型 x x) := ((@ 同反 1) 秘型 x))
  (出 用 透 外占位|OutStub (理) () : 理境 := 真)
)"#;
        let unit = parse_wenz(unit_src, Skin::Zh).unwrap().remove(0);
        let want = elaborate_unit(store.view(), &table, &unit).unwrap().names;
        admit_unit(&mut store, &mut table, &unit, &mut fuel()).unwrap();

        // Complete item 1 (`用秘`) citing earlier `In` item 0 (`秘型`) via `unit_face`.
        let raw_use = RawItem {
            kind: SigKind::Def,
            name: "用秘".to_string(),
            univs: Vec::new(),
            params: vec![RawBinder { name: "甲".to_string(), ty: id("秘型") }],
            ty: note_app("同", 3, vec![(1, id("甲")), (2, id("甲"))], vec![(0, Omit::Type(1))]),
            ctors: Vec::new(),
            rec_name: None,
        };
        let (item, recs) =
            complete_item(&raw_use, store.view(), &table, Some(want.face), 1).expect("earlier In item resolves");
        assert!(recs.iter().any(|r| r.item == "同" && r.kind == CompletionKind::ByType && r.recovered == "秘型"));
        assert!(recs.iter().any(|r| r.item == "同" && r.kind == CompletionKind::Level && r.recovered == "1"));
        assert_eq!(item.name, "用秘");

        // SelfInd inside an inductive constructor using `有` over the inductive being declared.
        let ind_raw = RawItem {
            kind: SigKind::Ind,
            name: "试表".to_string(),
            univs: vec!["甲".to_string()],
            params: vec![RawBinder { name: "乙".to_string(), ty: RawTerm::Type(LevelAst::Param("甲".to_string())) }],
            ty: RawTerm::Type(LevelAst::Param("甲".to_string())),
            ctors: vec![
                ("试表空".to_string(), app("试表", vec![id("乙")])),
                (
                    "试表验".to_string(),
                    RawTerm::Forall {
                        binders: vec![RawBinder { name: "丙".to_string(), ty: app("试表", vec![id("乙")]) }],
                        body: Box::new(RawTerm::Arrow {
                            doms: vec![app(
                                "有",
                                vec![
                                    app("试表", vec![id("乙")]),
                                    RawTerm::Fun {
                                        binders: vec![RawBinder { name: "丁".to_string(), ty: app("试表", vec![id("乙")]) }],
                                        body: Box::new(note_app("同", 3, vec![(1, id("丁")), (2, id("丙"))], vec![(0, Omit::Type(1))])),
                                    },
                                ],
                            )],
                            cod: Box::new(app("试表", vec![id("乙")])),
                        }),
                    },
                ),
            ],
            rec_name: Some("试表归".to_string()),
        };
        let (ind_item, ind_recs) = complete_item(&ind_raw, store.view(), &table, None, 0).expect("SelfInd completes");
        assert!(ind_recs.iter().any(|r| r.item == "有" && r.kind == CompletionKind::Level && r.recovered == "(succ 甲)"));
        assert!(ind_recs.iter().any(|r| r.item == "同" && r.kind == CompletionKind::ByType && r.recovered == "(试表 乙)"));
        assert_eq!(ind_item.ctors.len(), 2);
        // Graft onto a matching wenz inductive declaration to confirm exact elaboration.
        let ind_src = r#"
(子 CLS-IND|"表"|"Tbl"
  (出 体 透 试表|Tbl 试表归|Tbl.rec [甲] (理) ([乙 : (型 甲)]) : (型 甲)
    (构 试表空|Tbl.nil () : (试表 乙))
    (构 试表验|Tbl.chk ([丙 : (试表 乙)] [_ : ((@ 有 (升 甲)) (试表 乙) (函 ([丁 : (试表 乙)]) ((@ 同 (升 甲)) (试表 乙) 丁 丙)))]) : (试表 乙)))
)"#;
        let mut ind_unit = parse_wenz(ind_src, Skin::Zh).unwrap().remove(0);
        let want_ind = elaborate_unit(store.view(), &table, &ind_unit).unwrap().names;
        ind_unit.decls[0] = ind_item.graft(&ind_unit.decls[0]).unwrap();
        same(&store, &table, &ind_unit, &want_ind);
    }

    /// Fail-closed negative tests for `E-CLS-LEVEL-UNSAID` and `E-CLS-UNSAID`.
    #[test]
    fn fail_closed_on_unreadable_levels_and_mismatched_patterns() {
        let (store, table) = load_c0();

        // 1. Recursor application without explicit levels -> E-CLS-LEVEL-UNSAID
        let rec_raw = RawItem {
            kind: SigKind::Law,
            name: "试归".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: app("同归", vec![id("数")]),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&rec_raw, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-LEVEL-UNSAID"
        );

        // 2. Partial application missing the readable argument -> E-CLS-LEVEL-UNSAID
        let partial_raw = RawItem {
            kind: SigKind::Def,
            name: "试缺".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: id("同"),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&partial_raw, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-LEVEL-UNSAID"
        );

        let partial_app = RawItem {
            kind: SigKind::Def,
            name: "试缺二".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: app("积", vec![id("数")]),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&partial_app, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-LEVEL-UNSAID"
        );

        // 3. Non-Succ sort (`Prop : Sort 0`) where `型 u` (`Sort (Succ u)`) is expected -> E-CLS-LEVEL-UNSAID
        let non_succ = RawItem {
            kind: SigKind::Law,
            name: "试非升".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![RawBinder { name: "甲".to_string(), ty: RawTerm::Prop }],
                body: Box::new(app("积", vec![id("甲"), id("数")])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&non_succ, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-LEVEL-UNSAID"
        );

        // 4. Pattern mismatch: `积首` expects `积 A B`, given `数` -> E-CLS-UNSAID
        let mismatch = RawItem {
            kind: SigKind::Law,
            name: "试不合".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: note_app("积首", 3, vec![(2, id("数零"))], vec![(0, Omit::Type(2)), (1, Omit::Type(2))]),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&mismatch, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-UNSAID"
        );

        // 5. Conflicting omitted slot occurrences: `单调算子` expects `(A -> Prop) -> (A -> Prop)`,
        //    given `(数 -> Prop) -> (然否 -> Prop)` -> E-CLS-UNSAID
        let conflict = RawItem {
            kind: SigKind::Law,
            name: "试冲突".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![RawBinder {
                    name: "甲".to_string(),
                    ty: RawTerm::Arrow {
                        doms: vec![RawTerm::Arrow { doms: vec![id("数")], cod: Box::new(RawTerm::Prop) }],
                        cod: Box::new(RawTerm::Arrow { doms: vec![id("然否")], cod: Box::new(RawTerm::Prop) }),
                    },
                }],
                body: Box::new(note_app("单调算子", 2, vec![(1, id("甲"))], vec![(0, Omit::Type(1))])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        let (store2, table2) = load_c2();
        let err = complete_item(&conflict, store2.view(), &table2, None, 0).unwrap_err();
        assert_eq!(err.code, "E-CLS-UNSAID");
        assert!(err.msg.contains("conflicting"), "{err}");

        // 6. `Omit::Ctx` (省二) is not enabled in S3 -> E-CLS-UNSAID
        let ctx_omit = RawItem {
            kind: SigKind::Law,
            name: "试境".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: note_app("同", 3, vec![(1, id("数零")), (2, id("数零"))], vec![(0, Omit::Ctx)]),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&ctx_omit, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-UNSAID"
        );

        // 7. `(甲)` takes the FIRST matching domain and does not skip a non-Succ failure
        let (mut s3, mut t3) = load_c0();
        let first_bad_src = r#"(子 CLS-FIRST|"先失"|"First"
          (出 用 透 先失|FirstBad [u] (理) ([A : (型 u)] [B : (型 u)]) : 理境 := 真))"#;
        admit_source(&mut s3, &mut t3, first_bad_src, Skin::Zh, &mut fuel()).unwrap();
        let first_bad = RawItem {
            kind: SigKind::Law,
            name: "试先失".to_string(),
            univs: Vec::new(),
            params: Vec::new(),
            ty: RawTerm::Forall {
                binders: vec![RawBinder { name: "甲".to_string(), ty: RawTerm::Prop }],
                body: Box::new(app("先失", vec![id("甲"), id("数")])),
            },
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&first_bad, s3.view(), &t3, None, 0).unwrap_err().code,
            "E-CLS-LEVEL-UNSAID"
        );

        // 8. `(乙)` arrow-length mismatch: `依积` expects `B : A -> Type v`, given `B : A -> A -> Type v`
        let bad_beta = RawItem {
            kind: SigKind::Def,
            name: "试乙失配".to_string(),
            univs: vec!["甲".to_string()],
            params: vec![RawBinder {
                name: "乙".to_string(),
                ty: RawTerm::Arrow {
                    doms: vec![id("数"), id("数")],
                    cod: Box::new(RawTerm::Type(LevelAst::Param("甲".to_string()))),
                },
            }],
            ty: app("依积", vec![id("数"), id("乙")]),
            ctors: Vec::new(),
            rec_name: None,
        };
        assert_eq!(
            complete_item(&bad_beta, store.view(), &table, None, 0).unwrap_err().code,
            "E-CLS-LEVEL-UNSAID"
        );
    }
}
