//! Checked nodes → classical text.
//!
//! The printer reads a committed unit's nodes and says each item's signature
//! by the rules of `CLASSICAL.md`. Three things are decided here and nowhere
//! else:
//!
//! * **Local names** are the heavenly stems, then the earthly branches, by
//!   scope position: the `k`-th named thing in scope (universe parameter,
//!   binder or naming step) is the `k`-th name of 甲 乙 丙 … that is not a
//!   registered name. A name is free again when its scope ends, and no binder
//!   ever reuses a name in scope.
//! * **Register.** A `Π` whose variable is not used and whose domain is a
//!   proposition is a hypothesis, `若…`. A chain of `Π`s that never use their
//!   variables, none over a proposition, ending in something that is not a
//!   `Π`, is a function type, `自…至…之映`. Every other binder is named with
//!   `凡`. Which of these is chosen never changes what the text reads back
//!   to: the trusting inferencer is consulted for style only.
//! * **Naming steps.** An argument that is not the last and cannot be said as
//!   a `之` chain, and a head that is not a word, are named first with
//!   `令名为…；`. The reader substitutes them back.
//!
//! Every text is lexed again before it is returned: if the words do not come
//! back as they were written, the item is refused (`E-CLS-COLLISION`).

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::level::level_is_always_zero;
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, FaceId, Fuel, ItemMeta, Role, StoreView};

use crate::lexer::{ck_text, lex, local_name, numeral, numeral_value, Ck, Lexicon, Tok};
use crate::notation::{Note, NoteClass, Notation};
use crate::parser::SigKind;
use crate::ClassicalError;
use crate::engine::{Entry, ItemSem, Sem, SemBody};
use daoli_wen_skin::{ItemNames, SkinSideTable, UnitNames};
use crate::tm::{decode, deeper, has_var, inst_univ, spine, tick, DNode, GRef, Nodes, Tm, R, T};

/// Wave-2 completion hook for the printer (`印一`, `阶二`, `阶三`, `省一`).
///
/// Returns `true` when omitting `levels` and/or `note.omit` arguments on an
/// application of `head` (with full `args`) syntactically recovers the exact
/// original `levels` and `args`. Wave 1 uses [`default_omit_check`], which
/// permits emission only when `levels` and `note.omit` are both empty.
pub(crate) type OmitCheck<'a> =
    dyn FnMut(&mut Sem<'_>, &mut Vec<Entry>, &T, &[Level], Option<&Note>, &[T]) -> bool + 'a;

/// Default Wave-1 hook: no omitted universe levels or type-directed arguments yet.
pub(crate) fn default_omit_check(
    _sem: &mut Sem<'_>,
    _ctx: &mut Vec<Entry>,
    _head: &T,
    levels: &[Level],
    note: Option<&Note>,
    _args: &[T],
) -> bool {
    levels.is_empty() && note.map_or(true, |n| n.omit.is_empty())
}

/// What the printer writes: a token, or a line break (layout only).
#[derive(Clone, Debug, PartialEq, Eq)]
enum W {
    T(Tok),
    Br,
}

type Toks = Vec<W>;

/// Naming steps, each `令名为…；`, in the order they must be written.
type Pre = Vec<Toks>;

fn kw(k: Ck) -> W {
    W::T(Tok::Kw(k))
}

fn local(n: String) -> W {
    W::T(Tok::Local(n))
}

const COMMA: W = W::T(Tok::Comma);
const SEMI: W = W::T(Tok::Semi);
const PAUSE: W = W::T(Tok::Pause);
const STOP: W = W::T(Tok::Stop);

/// Why a naming step (`令`) was needed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NamingKind {
    /// A non-final argument that is an application and cannot be said as a
    /// `之` chain (one of its own arguments after the first is not a word).
    Application,
    /// A non-final argument that is a binder form (`凡`, `若`, `函`, `置`).
    Clause,
    /// A head that is not a single word (a β-redex).
    Head,
}

/// One item's signature in the classical skin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassicalSig {
    /// The item's zh name.
    pub name: String,
    pub kind: SigKind,
    pub text: String,
    pub tokens: Vec<Tok>,
    /// One entry per naming step, in the order written.
    pub naming: Vec<NamingKind>,
}

fn word(s: &mut String, t: &Tok) {
    match t {
        Tok::Kw(k) => s.push_str(ck_text(*k)),
        Tok::Stop => s.push_str("。\n"),
        Tok::Comma => s.push('，'),
        Tok::Pause => s.push('、'),
        Tok::Semi => s.push('；'),
        Tok::Global(n) | Tok::Local(n) | Tok::Decl(n) | Tok::Note(n) => s.push_str(n),
        Tok::Num(n) => s.push_str(&numeral(*n).unwrap_or_default()),
        Tok::Ord(n) => {
            s.push_str(&numeral(*n).unwrap_or_default());
            s.push('曰');
        }
    }
}

/// The text of a token sequence: words are written without spaces, and a line
/// ends after `。`.
pub fn render(toks: &[Tok]) -> String {
    let mut s = String::new();
    for t in toks {
        word(&mut s, t);
    }
    s
}

/// The printer's own layout: as [`render`], and each item of a sentence-level
/// telescope starts a line.
fn layout(ws: &[W]) -> String {
    let mut s = String::new();
    for w in ws {
        match w {
            W::T(t) => word(&mut s, t),
            W::Br => {
                if !s.ends_with('\n') {
                    s.push('\n');
                }
            }
        }
    }
    s
}

enum Slot {
    /// A universe parameter (it holds a name of the sequence).
    Level,
    Named(String),
    Anon,
    /// A naming step whose text is being written (its name is taken).
    Reserved,
    Abbr { name: String, term: T, depth: u32 },
}

enum It {
    Group { kw: Ck, names: Vec<String>, ty: Toks },
    Hyp { h: Toks, compound: bool },
    LetI { name: String, ty: Toks, val: Toks },
    /// One naming step: `令名为…；`.
    Abbr(Toks),
}

/// Does the text of a slot hold a `，`, `；`, `使`, or ordinal `曰` of its own?
fn compound(ws: &[W]) -> bool {
    ws.iter().any(|w| matches!(w, W::T(Tok::Comma | Tok::Semi | Tok::Kw(Ck::Such) | Tok::Ord(_))))
}

/// What closes a slot that a stop closes: `，`, or `；` when the slot holds a
/// `，` or `；` of its own.
fn closer(ws: &[W]) -> W {
    if compound(ws) {
        SEMI
    } else {
        COMMA
    }
}

fn add_pre(its: &mut Vec<It>, pre: Pre) {
    its.extend(pre.into_iter().map(It::Abbr));
}

fn add_binder(its: &mut Vec<It>, pre: Pre, k: Ck, name: String, ty: Toks) {
    add_pre(its, pre);
    if let Some(It::Group { kw: k0, names, ty: t0 }) = its.last_mut() {
        if *k0 == k && *t0 == ty {
            names.push(name);
            return;
        }
    }
    its.push(It::Group { kw: k, names: vec![name], ty });
}

/// Items, then (when given) the conclusion. In a sentence-level telescope
/// (`top`) each run of binders, each run of hypotheses, each naming step and
/// the conclusion starts a line.
fn render_items(its: Vec<It>, top: bool, concl: Option<Toks>) -> Toks {
    #[derive(PartialEq)]
    enum Prev {
        None,
        Group(Ck),
        Hyp(bool),
        Other,
    }
    let mut out = Toks::new();
    let mut prev = Prev::None;
    let mut need_then = false;
    let close_hyp = |prev: &Prev, out: &mut Toks| {
        if let Prev::Hyp(compound) = prev {
            out.push(if *compound { SEMI } else { COMMA });
        }
    };
    let br = |prev: &Prev, out: &mut Toks| {
        if top && *prev != Prev::None {
            out.push(W::Br);
        }
    };
    for it in its {
        match it {
            It::Group { kw: k, names, ty } => {
                close_hyp(&prev, &mut out);
                if prev != Prev::Group(k) {
                    br(&prev, &mut out);
                    out.push(kw(k));
                }
                for (i, n) in names.into_iter().enumerate() {
                    if i > 0 {
                        out.push(PAUSE);
                    }
                    out.push(local(n));
                }
                out.push(kw(Ck::Of));
                let close = closer(&ty);
                out.extend(ty);
                out.push(close);
                prev = Prev::Group(k);
                need_then = false;
            }
            It::Hyp { h, compound } => {
                match prev {
                    Prev::Hyp(c) => {
                        if c {
                            out.push(SEMI);
                        }
                        if c || compound {
                            br(&prev, &mut out);
                        }
                        out.push(kw(Ck::And));
                    }
                    _ => {
                        br(&prev, &mut out);
                        out.push(kw(Ck::If));
                    }
                }
                out.extend(h);
                prev = Prev::Hyp(compound);
                need_then = true;
            }
            It::LetI { name, ty, val } => {
                close_hyp(&prev, &mut out);
                br(&prev, &mut out);
                out.push(kw(Ck::Let));
                out.push(local(name));
                out.push(kw(Ck::Of));
                out.extend(ty);
                out.push(kw(Ck::As));
                let close = closer(&val);
                out.extend(val);
                out.push(close);
                prev = Prev::Other;
                need_then = false;
            }
            It::Abbr(t) => {
                close_hyp(&prev, &mut out);
                br(&prev, &mut out);
                out.extend(t);
                prev = Prev::Other;
            }
        }
    }
    if let Some(c) = concl {
        if let Prev::Hyp(compound) = prev {
            if compound {
                out.push(SEMI);
            } else if top {
                out.push(COMMA);
            }
        }
        br(&prev, &mut out);
        if need_then {
            out.push(kw(Ck::Then));
        }
        out.extend(c);
    }
    out
}

fn lit(l: &Level) -> Option<u32> {
    let mut n = 0u32;
    let mut cur = l;
    loop {
        match cur {
            Level::Zero => return Some(n),
            Level::Succ(a) => {
                n += 1;
                cur = &**a;
            }
            _ => return None,
        }
    }
}

/// `a` shifted up by `k` (free variables only) equals `b`.
fn eq_shifted(a: &T, b: &T, k: u32, cutoff: u32, d: u32, steps: &mut u64) -> R<bool> {
    if k == 0 && Rc::ptr_eq(a, b) {
        return Ok(true);
    }
    let d = deeper(d)?;
    tick(steps)?;
    Ok(match (&**a, &**b) {
        (Tm::Var(i), Tm::Var(j)) => {
            if *i < cutoff {
                i == j
            } else {
                i.checked_add(k) == Some(*j)
            }
        }
        (Tm::Sort(x), Tm::Sort(y)) => x == y,
        (Tm::Const(g, x), Tm::Const(h, y)) => g == h && x == y,
        (Tm::Ctor(g, c, x), Tm::Ctor(h, e, y)) => g == h && c == e && x == y,
        (Tm::Rec(g, x), Tm::Rec(h, y)) => g == h && x == y,
        (Tm::SelfInd, Tm::SelfInd) => true,
        (Tm::Pi(a1, b1), Tm::Pi(a2, b2)) | (Tm::Lam(a1, b1), Tm::Lam(a2, b2)) | (Tm::Fix(a1, b1), Tm::Fix(a2, b2)) => {
            eq_shifted(a1, a2, k, cutoff, d, steps)? && eq_shifted(b1, b2, k, cutoff + 1, d, steps)?
        }
        (Tm::App(f1, x1), Tm::App(f2, x2)) => {
            eq_shifted(f1, f2, k, cutoff, d, steps)? && eq_shifted(x1, x2, k, cutoff, d, steps)?
        }
        (Tm::Let(a1, v1, b1), Tm::Let(a2, v2, b2)) => {
            eq_shifted(a1, a2, k, cutoff, d, steps)?
                && eq_shifted(v1, v2, k, cutoff, d, steps)?
                && eq_shifted(b1, b2, k, cutoff + 1, d, steps)?
        }
        _ => false,
    })
}

struct Cp<'a, 'v, 'h> {
    table: &'a SkinSideTable,
    unit: &'a UnitNames,
    lex: Lexicon,
    notation: Notation,
    omit_check: &'h mut OmitCheck<'h>,
    sem: Sem<'v>,
    /// Types of the binders in scope, for the register choice only.
    ctx: Vec<Entry>,
    scope: Vec<Slot>,
    used_in_sent: BTreeSet<String>,
    univs: Vec<String>,
    /// Inside an inductive's constructors: the inductive, its zh name and its
    /// universe parameter count.
    self_ind: Option<(GRef, &'a str, usize)>,
    steps: u64,
    naming: Vec<NamingKind>,
}

impl<'a, 'v, 'h> Cp<'a, 'v, 'h> {
    // ------------------------------------------------------------ scope

    fn depth(&self) -> u32 {
        self.scope.iter().filter(|s| matches!(s, Slot::Named(_) | Slot::Anon)).count() as u32
    }

    fn name_in_scope(&self, name: &str) -> bool {
        self.univs.iter().any(|u| u == name)
            || self.scope.iter().any(|s| match s {
                Slot::Named(n) | Slot::Abbr { name: n, .. } => n == name,
                _ => false,
            })
    }

    /// The next local name: the name of the fixed sequence (rule 词五) at the
    /// count of every named thing in scope (Layer 1), or the first unused name
    /// in the current `.` sentence not currently in scope (Layer 2, `名一`).
    fn fresh(&mut self) -> R<String> {
        if self.notation.is_empty() {
            let idx = self.scope.iter().filter(|s| !matches!(s, Slot::Anon)).count();
            return local_name(idx)
                .ok_or_else(|| String::from("E-CLS-NAME: more local names in scope than the sequence gives"));
        }
        let mut idx = 0usize;
        loop {
            let n = local_name(idx)
                .ok_or_else(|| String::from("E-CLS-NAME: more local names in scope than the sequence gives"))?;
            if !self.used_in_sent.contains(&n) && !self.name_in_scope(&n) {
                self.used_in_sent.insert(n.clone());
                return Ok(n);
            }
            idx += 1;
        }
    }

    fn push_binder(&mut self, name: Option<String>, ty: &T, val: Option<&T>) {
        self.scope.push(match name {
            Some(n) => Slot::Named(n),
            None => Slot::Anon,
        });
        let e = Entry { ty: self.for_infer(ty), val: val.map(|v| self.for_infer(v)) };
        self.ctx.push(e);
    }

    fn var_name(&self, i: u32) -> R<&str> {
        let mut k = i;
        for s in self.scope.iter().rev() {
            match s {
                Slot::Named(n) => {
                    if k == 0 {
                        return Ok(n);
                    }
                    k -= 1;
                }
                Slot::Anon => {
                    if k == 0 {
                        return Err(String::from("E-CLS-NODE: a variable refers to an unnamed hypothesis"));
                    }
                    k -= 1;
                }
                _ => {}
            }
        }
        Err(String::from("E-CLS-NODE: a variable is not bound in its signature"))
    }

    /// The name of a naming step in scope that stands for `t` here.
    fn lookup(&mut self, t: &T) -> R<Option<String>> {
        if matches!(&**t, Tm::Sort(_) | Tm::Var(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd) {
            return Ok(None);
        }
        let cur = self.depth();
        for s in self.scope.iter().rev() {
            if let Slot::Abbr { name, term, depth } = s {
                if *depth <= cur && eq_shifted(term, t, cur - *depth, 0, 0, &mut self.steps)? {
                    return Ok(Some(name.clone()));
                }
            }
        }
        Ok(None)
    }

    // ------------------------------------------------------------ register

    /// `t` as the inferencer may read it (inside a constructor the inductive
    /// stands for itself).
    fn for_infer(&mut self, t: &T) -> T {
        match self.self_ind {
            Some((g, _, univ)) => {
                let ident: Vec<Level> = (0..univ).map(|i| Level::Param(i as u16)).collect();
                inst_univ(t, &ident, Some(g), 0, &mut self.steps).unwrap_or_else(|_| t.clone())
            }
            None => t.clone(),
        }
    }

    /// Is `a` a proposition here? Any failure of the inferencer reads as "no".
    fn is_prop(&mut self, a: &T) -> bool {
        let a = self.for_infer(a);
        match self.sem.sort_of(&mut self.ctx, &a) {
            Ok(l) => level_is_always_zero(&l, &mut Fuel::new(1 << 20)).unwrap_or(false),
            Err(_) => false,
        }
    }

    /// A plain function type: a chain of `Π`s that never use their variable,
    /// none of them over a proposition, ending in something that is not a `Π`.
    fn pure_arrow(&mut self, t: &T) -> R<bool> {
        if !matches!(&**t, Tm::Pi(..)) {
            return Ok(false);
        }
        let (bs, bc) = (self.scope.len(), self.ctx.len());
        let mut cur = t.clone();
        let mut ok = true;
        while let Tm::Pi(a, b) = &*cur {
            if has_var(b, 0, 0, &mut self.steps)? || self.is_prop(a) {
                ok = false;
                break;
            }
            self.push_binder(None, a, None);
            let b = b.clone();
            cur = b;
        }
        self.scope.truncate(bs);
        self.ctx.truncate(bc);
        Ok(ok)
    }

    fn is_atomic(&mut self, t: &T) -> R<bool> {
        Ok(match &**t {
            Tm::Sort(_) | Tm::Var(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => true,
            Tm::Pi(..) => self.pure_arrow(t)?,
            _ => false,
        })
    }

    /// A binder form: it is said as a clause, not as a term.
    fn clause_level(&mut self, t: &T) -> R<bool> {
        Ok(match &**t {
            Tm::Pi(..) => !self.pure_arrow(t)?,
            Tm::Lam(..) | Tm::Let(..) => true,
            _ => false,
        })
    }

    /// A single word here: an atom, or the name of a naming step.
    fn word_ready(&mut self, f: &T) -> R<bool> {
        Ok(self.is_atomic(f)? || self.lookup(f)?.is_some())
    }

    /// The zh name and universe levels of a registered constant/constructor head.
    fn head_const_info<'b>(&self, h: &'b T) -> Option<(&'a str, &'b [Level])> {
        match &**h {
            Tm::Const(g, ls) => self.item_names(*g).ok().map(|n| (n.name.zh.as_str(), &ls[..])),
            Tm::Ctor(g, c, ls) => self
                .item_names(*g)
                .ok()
                .and_then(|n| n.ctors.get(*c as usize))
                .map(|cn| (cn.name.zh.as_str(), &ls[..])),
            Tm::SelfInd => self.self_ind.map(|(_, name, _)| (name, &[][..])),
            _ => None,
        }
    }

    fn note_tok(&self, w: &str) -> W {
        if self.lex.contains(w) {
            W::T(Tok::Global(String::from(w)))
        } else {
            W::T(Tok::Note(String::from(w)))
        }
    }

    fn note_ready(&mut self, h: &T, args: &[T], note: &Note) -> bool {
        if note.open {
            if args.len() < note.yi.len() {
                return false;
            }
        } else if args.len() != note.arity {
            return false;
        }
        let ls = match &**h {
            Tm::Const(_, ls) | Tm::Ctor(_, _, ls) => &ls[..],
            Tm::SelfInd => &[],
            _ => return false,
        };
        if self.head_const_info(h).is_none() {
            return false;
        }
        (self.omit_check)(&mut self.sem, &mut self.ctx, h, ls, Some(note), args)
    }

    fn plain_unranked_ready(&mut self, h: &T, args: &[T]) -> bool {
        let ls = match &**h {
            Tm::Const(_, ls) | Tm::Ctor(_, _, ls) => &ls[..],
            _ => return false,
        };
        if ls.is_empty() || self.head_const_info(h).is_none() {
            return false;
        }
        (self.omit_check)(&mut self.sem, &mut self.ctx, h, ls, None, args)
    }

    /// Is `a` a `之` head known to be unary (for `序二` #2 / `E-CLS-TRAP`)?
    fn known_unary_head(&mut self, h: &T, args: &[T]) -> bool {
        if let Some((name, _)) = self.head_const_info(h) {
            if let Some(note) = self.notation.poss_for_item(name).cloned() {
                if self.note_ready(h, args, &note) && note.said.len() == 1 {
                    return true;
                }
            }
            return false;
        }
        if let Ok(Some(abbr_name)) = self.lookup(h) {
            let _ = abbr_name;
            return matches!(&**h, Tm::Lam(_, body) if !matches!(&**body, Tm::Lam(..)));
        }
        if let Tm::Var(i) = &**h {
            let idx = self.ctx.len().checked_sub(*i as usize + 1);
            if let Some(e) = idx.and_then(|k| self.ctx.get(k)) {
                let ty = e.ty.clone();
                if let Tm::Pi(a, b) = &*ty {
                    if !matches!(&**b, Tm::Pi(..)) && !has_var(b, 0, 0, &mut self.steps).unwrap_or(true) {
                        return !self.is_prop(a);
                    }
                }
            }
        }
        false
    }

    /// Would emitting `a` as a `之` chain after `与` trigger `E-CLS-TRAP`?
    fn would_trap_after_with(&mut self, a: &T) -> bool {
        if self.notation.is_empty() || !matches!(&**a, Tm::App(..)) {
            return false;
        }
        let Ok(None) = self.lookup(a) else {
            return false;
        };
        let (h, args) = spine(a);
        // Check the outermost application AND recurse down its first-arg chain spine.
        if let Some((name, _)) = self.head_const_info(&h) {
            if let Some(note) = self.notation.poss_for_item(name).cloned() {
                if self.note_ready(&h, &args, &note) {
                    if note.said.len() == 1 && !self.known_unary_head(&h, &args) {
                        return true;
                    }
                    return note.said.first().map_or(false, |&idx| self.would_trap_after_with(&args[idx]));
                }
            }
        }
        if args.len() == 1 && !self.known_unary_head(&h, &args) {
            return true;
        }
        args.first().map_or(false, |first| self.would_trap_after_with(first))
    }

    /// A `之` chain, using a `Poss` notation when active and approved (`印二`).
    fn layer2_poss_args(&mut self, h: &T, args: &[T]) -> Option<(Note, Vec<T>)> {
        if self.notation.is_empty() {
            return None;
        }
        let (name, _) = self.head_const_info(h)?;
        let note = self.notation.poss_for_item(name)?.clone();
        if !self.note_ready(h, args, &note) {
            return None;
        }
        let said: Vec<T> = note.said.iter().map(|&i| args[i].clone()).collect();
        Some((note, said))
    }

    /// Collect a left-associated chain of the SAME infix operator (`句二`).
    fn op_chain(&mut self, t: &T) -> Option<(Note, Vec<T>)> {
        if self.notation.is_empty() || !matches!(&**t, Tm::App(..)) {
            return None;
        }
        let (h, args) = spine(t);
        let (name, _) = self.head_const_info(&h)?;
        let note = self.notation.for_item(name, NoteClass::Op)?.clone();
        if !self.note_ready(&h, &args, &note) {
            return None;
        }
        let mut operands = vec![args[note.said[1]].clone()];
        let mut cur = args[note.said[0]].clone();
        while let Tm::App(..) = &*cur {
            let (ch, cargs) = spine(&cur);
            if let Some((cname, _)) = self.head_const_info(&ch) {
                if let Some(cn) = self.notation.for_item(cname, NoteClass::Op).cloned() {
                    if cn.word == note.word && self.note_ready(&ch, &cargs, &cn) {
                        operands.push(cargs[cn.said[1]].clone());
                        cur = cargs[cn.said[0]].clone();
                        continue;
                    }
                }
            }
            break;
        }
        operands.push(cur);
        operands.reverse();
        Some((note, operands))
    }

    fn emit_obj(&mut self, t: &T, d: u32) -> R<Option<Toks>> {
        if let Some((note, ops)) = self.op_chain(t) {
            let mut ok = true;
            for o in &ops {
                if !self.chainable(o, d)? {
                    ok = false;
                    break;
                }
            }
            if ok {
                let mut out = Toks::new();
                for (i, o) in ops.iter().enumerate() {
                    if i > 0 {
                        out.push(self.note_tok(&note.word));
                    }
                    out.extend(self.chain(o, d)?);
                }
                return Ok(Some(out));
            }
        }
        if self.chainable(t, d)? {
            return Ok(Some(self.chain(t, d)?));
        }
        Ok(None)
    }

    /// Match a `有…属…使…` existential (`句七`), flattening consecutive same-domain binders.
    fn match_exists(&mut self, t: &T) -> Option<(T, Vec<T>, T)> {
        let ex_note = self.notation.slot(NoteClass::Exists)?.clone();
        let (h, args) = spine(t);
        let (name, _) = self.head_const_info(&h)?;
        if name != ex_note.item || !self.note_ready(&h, &args, &ex_note) {
            return None;
        }
        let dom = args[0].clone();
        let Tm::Lam(lam_dom, body) = &*args[1] else {
            return None;
        };
        if **lam_dom != *dom {
            return None;
        }
        let mut doms = vec![lam_dom.clone()];
        let mut cur = body.clone();
        while let Tm::App(..) = &*cur {
            let (ch, cargs) = spine(&cur);
            if let Some((cname, _)) = self.head_const_info(&ch) {
                if cname == ex_note.item && self.note_ready(&ch, &cargs, &ex_note) && *cargs[0] == *dom {
                    if let Tm::Lam(ld2, b2) = &*cargs[1] {
                        if **ld2 == *dom {
                            doms.push(ld2.clone());
                            cur = b2.clone();
                            continue;
                        }
                    }
                }
            }
            break;
        }
        Some((dom, doms, cur))
    }

    /// Match a single `And`/`Or` binary application (`句五`).
    fn match_bin(&mut self, t: &T, class: NoteClass) -> Option<(T, T)> {
        let note = self.notation.slot(class)?.clone();
        if !matches!(&**t, Tm::App(..)) {
            return None;
        }
        let (h, args) = spine(t);
        let (name, _) = self.head_const_info(&h)?;
        if name != note.item || !self.note_ready(&h, &args, &note) {
            return None;
        }
        Some((args[0].clone(), args[1].clone()))
    }

    /// Match a single `非` negation application (`句四`).
    fn match_not(&mut self, t: &T) -> Option<T> {
        let note = self.notation.slot(NoteClass::Not)?.clone();
        if !matches!(&**t, Tm::App(..)) {
            return None;
        }
        let (h, args) = spine(t);
        let (name, _) = self.head_const_info(&h)?;
        if name != note.item || !self.note_ready(&h, &args, &note) {
            return None;
        }
        Some(args[0].clone())
    }

    fn is_bform(&mut self, t: &T) -> R<bool> {
        if self.clause_level(t)? {
            return Ok(true);
        }
        Ok(self.match_exists(t).is_some())
    }

    /// Whether `t` is a `Rel` (or `同` application) whose RHS is a binding form
    /// (such as `Tm::Lam`), triggering `句八` enumeration in `emit_concl`.
    fn is_rel_with_bform_rhs(&mut self, t: &T) -> R<bool> {
        if !matches!(&**t, Tm::App(..)) {
            return Ok(false);
        }
        let (h, args) = spine(t);
        if let Some((name, _)) = self.head_const_info(&h) {
            if let Some(rel) = self.notation.for_item(name, NoteClass::Rel).cloned() {
                if self.note_ready(&h, &args, &rel) && self.is_bform(&args[rel.said[1]])? {
                    return Ok(true);
                }
            }
            if name == "同" && args.len() == 3 && self.is_bform(&args[2])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn can_emit_role(&mut self, args: &[T], role: &Note, allow_bform_tail: bool, d: u32) -> R<bool> {
        if let Some(subj_idx) = role.subject {
            let Some(subj) = self.emit_obj(&args[subj_idx], d)? else {
                return Ok(false);
            };
            if let Some(W::T(Tok::Global(s) | Tok::Local(s) | Tok::Note(s))) = subj.last() {
                if self.lex.contains(&format!("{}{}", s, role.word)) {
                    return Ok(false);
                }
            }
        }
        if !role.yi.is_empty() {
            for (i, &idx) in role.yi.iter().enumerate() {
                if !self.chainable(&args[idx], d)? || (i > 0 && self.would_trap_after_with(&args[idx])) {
                    return Ok(false);
                }
            }
        }
        let yu_indices: Vec<usize> = if role.open {
            (role.yi.len()..args.len()).collect()
        } else {
            role.yu.clone()
        };
        if !yu_indices.is_empty() {
            let n = yu_indices.len();
            for (i, &idx) in yu_indices.iter().enumerate() {
                let a = &args[idx];
                if i + 1 < n {
                    if !self.chainable(a, d)? || (i > 0 && self.would_trap_after_with(a)) {
                        return Ok(false);
                    }
                } else if !self.tail_chain(a, n, d)?
                    && (!allow_bform_tail || (!self.is_bform(a)? && !self.can_emit_head_role(a, true, d)?))
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn can_emit_head_role(&mut self, a: &T, allow_bform_tail: bool, d: u32) -> R<bool> {
        if self.notation.is_empty() || !matches!(&**a, Tm::App(..)) {
            return Ok(false);
        }
        let (h, args) = spine(a);
        if let Some((name, _)) = self.head_const_info(&h) {
            if let Some(role) = self.notation.for_item(name, NoteClass::Role).cloned() {
                if role.subject.is_none() && !role.yi.is_empty() && self.note_ready(&h, &args, &role) {
                    return self.can_emit_role(&args, &role, allow_bform_tail, d);
                }
            }
        }
        Ok(false)
    }

    fn try_emit_head_role(&mut self, a: &T, in_enum: bool, allow_bform_tail: bool, d: u32) -> R<Option<Toks>> {
        if self.notation.is_empty() || !matches!(&**a, Tm::App(..)) {
            return Ok(None);
        }
        let (h, args) = spine(a);
        if let Some((name, _)) = self.head_const_info(&h) {
            if let Some(role) = self.notation.for_item(name, NoteClass::Role).cloned() {
                if role.subject.is_none() && !role.yi.is_empty() && self.note_ready(&h, &args, &role) {
                    return self.emit_role(&h, &args, &role, in_enum, allow_bform_tail, d);
                }
            }
        }
        Ok(None)
    }

    /// Emit `a` as a Layer-2 `simple` sentence (`句三`: relation, subject-first
    /// role, head-first role, operator expression, or bare chain).
    fn emit_simple(&mut self, t: &T, in_enum: bool, allow_bform_tail: bool, d: u32) -> R<Option<Toks>> {
        if self.notation.is_empty() {
            return Ok(None);
        }
        if self.op_chain(t).is_some() {
            if let Some(toks) = self.emit_obj(t, d)? {
                return Ok(Some(toks));
            }
        }
        if let Tm::App(..) = &**t {
            let (h, args) = spine(t);
            if let Some((name, _)) = self.head_const_info(&h) {
                // Relation: `左 词 右`.
                if let Some(rel) = self.notation.for_item(name, NoteClass::Rel).cloned() {
                    if self.note_ready(&h, &args, &rel) {
                        let lhs = &args[rel.said[0]];
                        let rhs = &args[rel.said[1]];
                        if let Some(lhs_toks) = self.emit_obj(lhs, d)? {
                            let joined_collision = matches!(
                                lhs_toks.last(),
                                Some(W::T(Tok::Global(s) | Tok::Local(s) | Tok::Note(s)))
                                    if self.lex.contains(&format!("{}{}", s, rel.word))
                            );
                            if !joined_collision {
                                let rhs_toks = if self.is_bform(rhs)? {
                                    if allow_bform_tail {
                                        Some(self.emit_bform(rhs, in_enum, d)?)
                                    } else {
                                        None
                                    }
                                } else if let Some(obj) = self.emit_obj(rhs, d)? {
                                    Some(obj)
                                } else {
                                    self.emit_app_sentence(rhs, in_enum, allow_bform_tail, d)?
                                };
                                if let Some(rhs_toks) = rhs_toks {
                                    let mut out = lhs_toks;
                                    out.push(self.note_tok(&rel.word));
                                    out.extend(rhs_toks);
                                    return Ok(Some(out));
                                }
                            }
                        }
                    }
                }
                // Explicit (authored) role sentence (subject-first or head-first `以…于…`, `句九`).
                if let Some(role) = self.notation.for_item(name, NoteClass::Role).cloned() {
                    if !role.open && self.note_ready(&h, &args, &role) {
                        if let Some(toks) = self.emit_role(&h, &args, &role, in_enum, allow_bform_tail, d)? {
                            return Ok(Some(toks));
                        }
                    }
                }
                // Possessive (`印二`): emit `乙之量` / `戊之列表` / `乙、己之积` before default open roles.
                // Guard (`表四`): skip `Poss` when `<numeral>阶之<Global>` would collide with a Layer-1
                // ranked reference (e.g. `三阶之量` = `(@ 量 0) 三阶` vs `(@ 量 3)`).
                if let Some((poss, said)) = self.layer2_poss_args(&h, &args) {
                    if self.chainable(t, d)? {
                        let toks = self.chain(t, d)?;
                        let rank_collision = said.len() == 1
                            && self.lex.contains(&poss.word)
                            && matches!(
                                toks.first(),
                                Some(W::T(Tok::Global(s)))
                                    if s.strip_suffix('阶').and_then(numeral_value).is_some()
                            )
                            && toks.len() == 3;
                        if !rank_collision {
                            return Ok(Some(toks));
                        }
                    }
                }
                // Default open role sentence (`以…于…`, `句九`).
                if let Some(role) = self.notation.for_item(name, NoteClass::Role).cloned() {
                    if role.open && self.note_ready(&h, &args, &role) {
                        if let Some(toks) = self.emit_role(&h, &args, &role, in_enum, allow_bform_tail, d)? {
                            return Ok(Some(toks));
                        }
                    }
                }
            }
            if let Some(app) = self.emit_app_sentence(t, in_enum, allow_bform_tail, d)? {
                return Ok(Some(app));
            }
        }
        // A bare word or `之` chain is also a valid `simple` (`term ::= obj`).
        if self.chainable(t, d)? {
            return Ok(Some(self.chain(t, d)?));
        }
        Ok(None)
    }

    fn emit_app_sentence(&mut self, t: &T, in_enum: bool, allow_bform_tail: bool, d: u32) -> R<Option<Toks>> {
        if !matches!(&**t, Tm::App(..)) {
            return Ok(None);
        }
        let (h, args) = spine(t);
        if let Some((name, _)) = self.head_const_info(&h) {
            if let Some(role) = self.notation.for_item(name, NoteClass::Role).cloned() {
                if role.subject.is_none() && self.note_ready(&h, &args, &role) {
                    if let Some(toks) = self.emit_role(&h, &args, &role, in_enum, allow_bform_tail, d)? {
                        return Ok(Some(toks));
                    }
                }
            }
        }
        // Plain `头于参` (if unranked or empty levels and all args chainable/tail).
        if self.word_ready(&h)? {
            let n = args.len();
            let mut ok = true;
            for (i, a) in args.iter().enumerate() {
                if i + 1 < n {
                    if !self.chainable(a, d)? || (i > 0 && self.would_trap_after_with(a)) {
                        ok = false;
                        break;
                    }
                } else if !self.tail_chain(a, n, d)?
                    && (!allow_bform_tail
                        || (!self.clause_level(a)?
                            && self.match_exists(a).is_none()
                            && !self.can_emit_head_role(a, true, d)?))
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                let mut out = if self.plain_unranked_ready(&h, &args) {
                    vec![W::T(Tok::Global(String::from(self.head_const_info(&h).unwrap().0)))]
                } else {
                    self.word(&h, d)?
                };
                out.push(kw(Ck::At));
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(kw(Ck::With));
                    }
                    if i + 1 < n {
                        out.extend(self.chain(a, d)?);
                    } else if self.is_bform(a)? {
                        out.extend(self.emit_bform(a, in_enum, d)?);
                    } else {
                        out.extend(self.tail_in(a, n, in_enum, allow_bform_tail, d)?);
                    }
                }
                return Ok(Some(out));
            }
        }
        Ok(None)
    }

    fn emit_role(&mut self, _h: &T, args: &[T], role: &Note, in_enum: bool, allow_bform_tail: bool, d: u32) -> R<Option<Toks>> {
        let mut out = Toks::new();
        if let Some(subj_idx) = role.subject {
            let Some(subj) = self.emit_obj(&args[subj_idx], d)? else {
                return Ok(None);
            };
            // 表四: do not emit `subj + role.word` when the joined spelling is a registered word.
            if let Some(W::T(Tok::Global(s) | Tok::Local(s) | Tok::Note(s))) = subj.last() {
                if self.lex.contains(&format!("{}{}", s, role.word)) {
                    return Ok(None);
                }
            }
            out.extend(subj);
            out.push(self.note_tok(&role.word));
        } else {
            out.push(W::T(Tok::Global(role.item.clone())));
        }
        if !role.yi.is_empty() {
            for &idx in &role.yi {
                if !self.chainable(&args[idx], d)? {
                    return Ok(None);
                }
            }
            for (i, &idx) in role.yi.iter().enumerate() {
                if i > 0 && self.would_trap_after_with(&args[idx]) {
                    return Ok(None);
                }
            }
            out.push(kw(Ck::By));
            for (i, &idx) in role.yi.iter().enumerate() {
                if i > 0 {
                    out.push(kw(Ck::With));
                }
                out.extend(self.chain(&args[idx], d)?);
            }
        }
        let yu_indices: Vec<usize> = if role.open {
            (role.yi.len()..args.len()).collect()
        } else {
            role.yu.clone()
        };
        if !yu_indices.is_empty() {
            let n = yu_indices.len();
            for (i, &idx) in yu_indices.iter().enumerate() {
                let a = &args[idx];
                if i + 1 < n {
                    if !self.chainable(a, d)? || (i > 0 && self.would_trap_after_with(a)) {
                        return Ok(None);
                    }
                } else if !self.tail_chain(a, n, d)?
                    && (!allow_bform_tail || (!self.is_bform(a)? && !self.can_emit_head_role(a, true, d)?))
                {
                    return Ok(None);
                }
            }
            out.push(kw(Ck::At));
            for (i, &idx) in yu_indices.iter().enumerate() {
                if i > 0 {
                    out.push(kw(Ck::With));
                }
                let a = &args[idx];
                if i + 1 < n {
                    out.extend(self.chain(a, d)?);
                } else if self.is_bform(a)? {
                    out.extend(self.emit_bform(a, in_enum, d)?);
                } else {
                    out.extend(self.tail_in(a, n, in_enum, allow_bform_tail, d)?);
                }
            }
        }
        Ok(Some(out))
    }

    fn emit_bform(&mut self, t: &T, in_enum: bool, d: u32) -> R<Toks> {
        if let Some((dom, doms, body)) = self.match_exists(t) {
            return self.emit_exists(&dom, &doms, &body, in_enum, d);
        }
        self.clause_in(t, false, in_enum, d)
    }

    fn emit_exists(&mut self, dom: &T, doms: &[T], body: &T, in_enum: bool, d: u32) -> R<Toks> {
        let ex_word = self.notation.slot(NoteClass::Exists).expect("exists note").word.clone();
        let (bs, bc) = (self.scope.len(), self.ctx.len());
        let mut names = Vec::with_capacity(doms.len());
        for _ in doms {
            names.push(self.fresh()?);
        }
        let dom_toks = self.inslot(dom, d)?;
        for (n, ld) in names.iter().zip(doms) {
            self.push_binder(Some(n.clone()), ld, None);
        }
        let body_toks = self.emit_concl(body, false, false, in_enum, d)?;
        self.scope.truncate(bs);
        self.ctx.truncate(bc);
        let mut out = vec![W::T(Tok::Global(ex_word))];
        for (i, n) in names.into_iter().enumerate() {
            if i > 0 {
                out.push(PAUSE);
            }
            out.push(local(n));
        }
        out.push(kw(Ck::Of));
        out.extend(dom_toks);
        out.push(kw(Ck::Such));
        out.extend(body_toks);
        Ok(out)
    }

    /// Emit `neg ::= 非 neg | simple` (`句四`).
    fn emit_neg(&mut self, t: &T, in_enum: bool, allow_bform_tail: bool, d: u32) -> R<Option<Toks>> {
        if let Some(inner) = self.match_not(t) {
            if self.match_bin(&inner, NoteClass::And).is_some()
                || self.match_bin(&inner, NoteClass::Or).is_some()
            {
                return Ok(None);
            }
            if let Some(it) = self.emit_neg(&inner, in_enum, allow_bform_tail, d)? {
                let not_note = self.notation.slot(NoteClass::Not).expect("not note");
                let mut out = vec![W::T(Tok::Global(not_note.word.clone()))];
                out.extend(it);
                return Ok(Some(out));
            }
            return Ok(None);
        }
        if let Some(s) = self.emit_simple(t, in_enum, allow_bform_tail, d)? {
            return Ok(Some(s));
        }
        self.emit_app_sentence(t, in_enum, allow_bform_tail, d)
    }

    /// Emit a conclusion (`句四`, `句五`, `句七`, `句八`), falling back cleanly to Layer 1.
    /// When `in_hyp` is `true`, bare `且` is NOT emitted (it would split hypotheses under `句六`).
    fn emit_concl(&mut self, t: &T, top: bool, in_hyp: bool, in_enum: bool, d: u32) -> R<Toks> {
        if !self.notation.is_empty() {
            // `句七`: `有…属…使…`
            if let Some((dom, doms, body)) = self.match_exists(t) {
                return self.emit_exists(&dom, &doms, &body, in_enum, d);
            }
            // `句八`: `一曰…；二曰…` for top-level right-associated conjunctions with a binding conjunct.
            if !in_enum && self.notation.slot(NoteClass::And).is_some() {
                let mut parts = Vec::new();
                let mut cur = t.clone();
                while let Some((a, b)) = self.match_bin(&cur, NoteClass::And) {
                    parts.push(a);
                    cur = b;
                }
                parts.push(cur);
                if parts.len() >= 2 {
                    let mut has_bform = false;
                    for p in &parts {
                        let inner = self.match_not(p).unwrap_or_else(|| p.clone());
                        if self.is_bform(&inner)? || self.is_rel_with_bform_rhs(&inner)? {
                            has_bform = true;
                            break;
                        }
                    }
                    if has_bform {
                        let mut out = Toks::new();
                        for (i, p) in parts.iter().enumerate() {
                            if i > 0 {
                                out.push(SEMI);
                                if top {
                                    out.push(W::Br);
                                }
                            }
                            out.push(W::T(Tok::Ord(i as u32 + 1)));
                            out.extend(self.clause_in(p, false, true, d)?);
                        }
                        return Ok(out);
                    }
                }
            }
            // `句四`: `非+ bform`
            if let Some(inner) = self.match_not(t) {
                if self.is_bform(&inner)? {
                    let not_note = self.notation.slot(NoteClass::Not).expect("not note");
                    let mut out = vec![W::T(Tok::Global(not_note.word.clone()))];
                    out.extend(self.emit_bform(&inner, in_enum, d)?);
                    return Ok(out);
                }
            }
            // `句五`: right-associated `且` or `或`
            for (class, kw_tok) in [(NoteClass::And, Ck::And), (NoteClass::Or, Ck::Or)] {
                if in_hyp && class == NoteClass::And {
                    continue;
                }
                if self.match_bin(t, class).is_some() {
                    let mut parts = Vec::new();
                    let mut cur = t.clone();
                    while let Some((a, b)) = self.match_bin(&cur, class) {
                        parts.push(a);
                        cur = b;
                    }
                    parts.push(cur);
                    let mut rendered = Vec::with_capacity(parts.len());
                    let mut ok = true;
                    let n = parts.len();
                    for (i, p) in parts.iter().enumerate() {
                        if i + 1 < n {
                            if let Some(r) = self.emit_neg(p, in_enum, false, d)? {
                                rendered.push(r);
                            } else {
                                ok = false;
                                break;
                            }
                        } else if let Some(inner) = self.match_not(p) {
                            if self.is_bform(&inner)? {
                                let not_note = self.notation.slot(NoteClass::Not).expect("not note");
                                let mut out = vec![W::T(Tok::Global(not_note.word.clone()))];
                                out.extend(self.emit_bform(&inner, in_enum, d)?);
                                rendered.push(out);
                            } else if let Some(r) = self.emit_neg(p, in_enum, true, d)? {
                                rendered.push(r);
                            } else {
                                ok = false;
                                break;
                            }
                        } else if self.is_bform(p)? {
                            rendered.push(self.emit_bform(p, in_enum, d)?);
                        } else if let Some(r) = self.emit_neg(p, in_enum, true, d)? {
                            rendered.push(r);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        let mut out = Toks::new();
                        for (i, r) in rendered.into_iter().enumerate() {
                            if i > 0 {
                                out.push(kw(kw_tok));
                            }
                            out.extend(r);
                        }
                        return Ok(out);
                    }
                }
            }
            if let Some(r) = self.emit_neg(t, in_enum, true, d)? {
                return Ok(r);
            }
        }
        if self.clause_level(t)? {
            return self.clause_in(t, false, in_enum, d);
        }
        let mut pre = Pre::new();
        self.prep(t, &mut pre, d)?;
        let mut out: Toks = pre.into_iter().flatten().collect();
        out.extend(self.term_in(t, in_enum, d)?);
        Ok(out)
    }

    /// Lower free de Bruijn indices `>= cutoff` by `by` (for `pure_arrow` domains,
    /// which never reference the surrounding anonymous binders).
    fn shift_down(t: &T, by: u32, cutoff: u32) -> T {
        if by == 0 {
            return t.clone();
        }
        Rc::new(match &**t {
            Tm::Var(i) if *i >= cutoff + by => Tm::Var(*i - by),
            Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
                return t.clone();
            }
            Tm::App(f, x) => Tm::App(Self::shift_down(f, by, cutoff), Self::shift_down(x, by, cutoff)),
            Tm::Pi(a, b) => Tm::Pi(Self::shift_down(a, by, cutoff), Self::shift_down(b, by, cutoff + 1)),
            Tm::Lam(a, b) => Tm::Lam(Self::shift_down(a, by, cutoff), Self::shift_down(b, by, cutoff + 1)),
            Tm::Fix(a, b) => Tm::Fix(Self::shift_down(a, by, cutoff), Self::shift_down(b, by, cutoff + 1)),
            Tm::Let(a, v, b) => Tm::Let(
                Self::shift_down(a, by, cutoff),
                Self::shift_down(v, by, cutoff),
                Self::shift_down(b, by, cutoff + 1),
            ),
        })
    }

    /// `印三`: in Layer 2, name any nested `自…至…之映` inside a function type first.
    fn prep_nested_arrows(&mut self, t: &T, pre: &mut Pre, d: u32) -> R<()> {
        if self.notation.is_empty() || !matches!(&**t, Tm::Pi(..)) || !self.pure_arrow(t)? {
            return Ok(());
        }
        let (bs, bc) = (self.scope.len(), self.ctx.len());
        let mut cur = t.clone();
        let mut depth = 0u32;
        let mut inner_arrows = Vec::new();
        while let Tm::Pi(a, b) = &*cur {
            if self.pure_arrow(a)? {
                inner_arrows.push(Self::shift_down(a, depth, 0));
            }
            self.push_binder(None, a, None);
            depth += 1;
            cur = b.clone();
        }
        if self.pure_arrow(&cur)? {
            inner_arrows.push(Self::shift_down(&cur, depth, 0));
        }
        self.scope.truncate(bs);
        self.ctx.truncate(bc);
        for inner in inner_arrows {
            if self.lookup(&inner)?.is_none() {
                self.prep_nested_arrows(&inner, pre, d)?;
                self.abbreviate(&inner, pre, NamingKind::Clause, d)?;
            }
        }
        Ok(())
    }

    /// Can `a` be said as a `之` chain with the naming steps in scope? A word;
    /// or an application of a word whose first argument is such a chain and
    /// whose other arguments are words.
    fn chainable(&mut self, a: &T, d: u32) -> R<bool> {
        let d = deeper(d)?;
        if self.word_ready(a)? {
            return Ok(true);
        }
        if !matches!(&**a, Tm::App(..)) {
            return Ok(false);
        }
        let (h, args) = spine(a);
        if let Some((_, said)) = self.layer2_poss_args(&h, &args) {
            if said.is_empty() || !self.chainable(&said[0], d)? {
                return Ok(false);
            }
            for x in &said[1..] {
                if !self.word_ready(x)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if !self.word_ready(&h)? || !self.chainable(&args[0], d)? {
            return Ok(false);
        }
        for x in &args[1..] {
            if !self.word_ready(x)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // ------------------------------------------------------------ words

    fn level(&self, l: &Level, out: &mut Toks, d: u32) -> R<()> {
        let d = deeper(d)?;
        if let Some(n) = lit(l) {
            if n == 0 {
                out.push(kw(Ck::Zero));
            } else {
                for _ in 99..n.max(99) {
                    out.push(kw(Ck::Succ));
                }
                out.push(W::T(Tok::Num(n.min(99))));
            }
            return Ok(());
        }
        match l {
            Level::Zero => out.push(kw(Ck::Zero)),
            Level::Succ(a) => {
                out.push(kw(Ck::Succ));
                self.level(a, out, d)?;
            }
            Level::Max(a, b) | Level::IMax(a, b) => {
                out.push(kw(if matches!(l, Level::Max(..)) { Ck::Max } else { Ck::IMax }));
                self.level(a, out, d)?;
                out.push(kw(Ck::With));
                self.level(b, out, d)?;
            }
            Level::Param(p) => match self.univs.get(*p as usize) {
                Some(u) => out.push(local(u.clone())),
                None => return Err(format!("E-CLS-NODE: universe parameter {} out of range", p)),
            },
        }
        Ok(())
    }

    fn ranked(&self, ls: &[Level], out: &mut Toks) -> R<()> {
        for (i, l) in ls.iter().enumerate() {
            if i > 0 {
                out.push(PAUSE);
            }
            self.level(l, out, 0)?;
        }
        out.push(kw(Ck::Rank));
        out.push(kw(Ck::Poss));
        Ok(())
    }

    fn reference(&self, name: &str, ls: &[Level]) -> R<Toks> {
        if !self.lex.contains(name) {
            return Err(format!("E-CLS-NAME: `{}` is not a name the classical skin can say", name));
        }
        let mut out = Toks::new();
        if !ls.is_empty() {
            self.ranked(ls, &mut out)?;
        }
        out.push(W::T(Tok::Global(String::from(name))));
        Ok(out)
    }

    fn item_names(&self, g: GRef) -> R<&'a ItemNames> {
        let (unit, i) = match g {
            GRef::Local(i) => (self.unit, i),
            GRef::Ext(f, i) => {
                (self.table.unit(f).ok_or_else(|| String::from("E-CLS-NAME: a cited unit has no names"))?, i)
            }
        };
        unit.items.get(i as usize).ok_or_else(|| String::from("E-CLS-NAME: a cited item has no names"))
    }

    /// A word that stands by itself anywhere: a name, a sort, a function type.
    fn atom(&mut self, t: &T, d: u32) -> R<Option<Toks>> {
        let d = deeper(d)?;
        Ok(Some(match &**t {
            Tm::Sort(Level::Zero) => vec![kw(Ck::Prop)],
            Tm::Sort(Level::Succ(l)) => {
                let mut o = Toks::new();
                self.ranked(core::slice::from_ref(&**l), &mut o)?;
                o.push(kw(Ck::Type));
                o
            }
            Tm::Sort(l) => {
                let mut o = Toks::new();
                self.ranked(core::slice::from_ref(l), &mut o)?;
                o.push(kw(Ck::Sort));
                o
            }
            Tm::Var(i) => vec![local(String::from(self.var_name(*i)?))],
            Tm::Const(g, ls) => {
                let n = self.item_names(*g)?;
                self.reference(&n.name.zh, ls)?
            }
            Tm::Ctor(g, c, ls) => {
                let n = self.item_names(*g)?;
                let cn =
                    n.ctors.get(*c as usize).ok_or_else(|| String::from("E-CLS-NAME: a constructor has no name"))?;
                self.reference(&cn.name.zh, ls)?
            }
            Tm::Rec(g, ls) => {
                let n = self.item_names(*g)?;
                let rn = n.rec.as_ref().ok_or_else(|| String::from("E-CLS-NAME: a recursor has no name"))?;
                self.reference(&rn.zh, ls)?
            }
            Tm::SelfInd => match self.self_ind {
                Some((_, name, _)) => vec![W::T(Tok::Global(String::from(name)))],
                None => return Err(String::from("E-CLS-NODE: SelfInd outside a constructor")),
            },
            Tm::Pi(..) if self.pure_arrow(t)? => self.block(t, d)?,
            _ => return Ok(None),
        }))
    }

    /// `自域至域至终之映`.
    fn block(&mut self, t: &T, d: u32) -> R<Toks> {
        let (bs, bc) = (self.scope.len(), self.ctx.len());
        let r = self.block_(t, d);
        self.scope.truncate(bs);
        self.ctx.truncate(bc);
        r
    }

    fn block_(&mut self, t: &T, d: u32) -> R<Toks> {
        let mut out = vec![kw(Ck::From)];
        let mut cur = t.clone();
        while let Tm::Pi(a, b) = &*cur {
            out.extend(self.inslot(a, d)?);
            out.push(kw(Ck::To));
            self.push_binder(None, a, None);
            let b = b.clone();
            cur = b;
        }
        out.extend(self.inslot(&cur, d)?);
        out.push(kw(Ck::Poss));
        out.push(kw(Ck::Map));
        Ok(out)
    }

    /// A slot that is closed by a keyword: its naming steps stand at its head
    /// and end with it.
    fn inslot(&mut self, a: &T, d: u32) -> R<Toks> {
        let bs = self.scope.len();
        let r = self.slot(a, d).map(|(pre, t)| {
            let mut out: Toks = pre.into_iter().flatten().collect();
            out.extend(t);
            out
        });
        self.scope.truncate(bs);
        r
    }

    /// A slot of a telescope item: the naming steps it needs (to be written
    /// before the item) and its text.
    fn slot(&mut self, a: &T, d: u32) -> R<(Pre, Toks)> {
        self.slot_in(a, false, false, d)
    }

    fn slot_in(&mut self, a: &T, in_hyp: bool, in_enum: bool, d: u32) -> R<(Pre, Toks)> {
        if self.lookup(a)?.is_none() && self.clause_level(a)? {
            return Ok((Pre::new(), self.clause_in(a, false, in_enum, d)?));
        }
        let mut pre = Pre::new();
        self.prep_nested_arrows(a, &mut pre, d)?;
        if !self.notation.is_empty() && !self.pure_arrow(a)? {
            if self.lookup(a)?.is_none() {
                if let Some(toks) = self.try_emit_layer2_slot(a, in_hyp, in_enum, d)? {
                    return Ok((pre, toks));
                }
            }
        }
        self.prep(a, &mut pre, d)?;
        Ok((pre, self.term_in(a, in_enum, d)?))
    }

    fn try_emit_layer2_slot(&mut self, a: &T, in_hyp: bool, in_enum: bool, d: u32) -> R<Option<Toks>> {
        // Avoid Layer-2 sentence emission when `prep` wouldn't have had to name anything
        // and the term is already a simple word or plain chain.
        if self.match_exists(a).is_some()
            || self.match_not(a).is_some()
            || self.match_bin(a, NoteClass::Or).is_some()
            || (!in_hyp && self.match_bin(a, NoteClass::And).is_some())
            || self.op_chain(a).is_some()
        {
            return Ok(Some(self.emit_concl(a, false, in_hyp, in_enum, d)?));
        }
        if let Some(toks) = self.emit_simple(a, in_enum, true, d)? {
            return Ok(Some(toks));
        }
        Ok(None)
    }

    /// A single word: the name of a naming step, or an atom.
    fn word(&mut self, h: &T, d: u32) -> R<Toks> {
        if let Some(n) = self.lookup(h)? {
            return Ok(vec![local(n)]);
        }
        self.atom(h, d)?.ok_or_else(|| String::from("E-CLS-INTERNAL: a word was not named before use"))
    }

    /// A `之` chain: `首、次、次之头`, the first member being a chain itself.
    fn chain(&mut self, a: &T, d: u32) -> R<Toks> {
        let d = deeper(d)?;
        if self.word_ready(a)? {
            return self.word(a, d);
        }
        let (h, args) = spine(a);
        if let Some((note, said)) = self.layer2_poss_args(&h, &args) {
            let mut out = self.chain(&said[0], d)?;
            for x in &said[1..] {
                out.push(PAUSE);
                out.extend(self.word(x, d)?);
            }
            out.push(kw(Ck::Poss));
            out.push(self.note_tok(&note.word));
            return Ok(out);
        }
        if args.is_empty() {
            return Err(String::from("E-CLS-INTERNAL: an argument was not named before use"));
        }
        let mut out = self.chain(&args[0], d)?;
        for x in &args[1..] {
            out.push(PAUSE);
            out.extend(self.word(x, d)?);
        }
        out.push(kw(Ck::Poss));
        out.extend(self.word(&h, d)?);
        Ok(out)
    }

    /// Is the last of `n` arguments said as a `之` chain? A word always is. In
    /// a list of two or more, an application is whenever it can be, like the
    /// arguments before it. An only argument is when it can be and is an
    /// object (and in Layer 2, obeys `印二` & `序二` #2).
    fn tail_chain(&mut self, a: &T, n: usize, d: u32) -> R<bool> {
        if self.word_ready(a)? {
            return Ok(true);
        }
        if !self.chainable(a, d)? {
            return Ok(false);
        }
        if n >= 2 {
            return Ok(self.notation.is_empty() || !self.would_trap_after_with(a));
        }
        if self.is_prop(a) {
            return Ok(false);
        }
        if !self.notation.is_empty() {
            let (h, args) = spine(a);
            if self.layer2_poss_args(&h, &args).is_none() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The last of `n` arguments: anything, to the end of the frame.
    fn tail(&mut self, a: &T, n: usize, in_enum: bool, d: u32) -> R<Toks> {
        self.tail_in(a, n, in_enum, false, d)
    }

    fn tail_in(&mut self, a: &T, n: usize, in_enum: bool, allow_bform_tail: bool, d: u32) -> R<Toks> {
        if allow_bform_tail && matches!(&**a, Tm::App(..)) {
            let (h, args) = spine(a);
            let explicit_head_role = self.head_const_info(&h).is_some_and(|(name, _)| {
                self.notation
                    .for_item(name, NoteClass::Role)
                    .is_some_and(|r| !r.open && r.subject.is_none() && !r.yi.is_empty())
            });
            if explicit_head_role && (n >= 2 || self.layer2_poss_args(&h, &args).is_none()) {
                if let Some(toks) = self.try_emit_head_role(a, in_enum, true, d)? {
                    return Ok(toks);
                }
            }
        }
        if self.tail_chain(a, n, d)? {
            self.chain(a, d)
        } else if allow_bform_tail {
            if let Some(toks) = self.try_emit_head_role(a, in_enum, true, d)? {
                return Ok(toks);
            }
            if self.clause_level(a)? {
                self.clause_in(a, false, in_enum, d)
            } else {
                self.term_in(a, in_enum, d)
            }
        } else if self.clause_level(a)? {
            self.clause_in(a, false, in_enum, d)
        } else {
            self.term_in(a, in_enum, d)
        }
    }

    /// A term in clause position: a word, or `头于参与参…`.
    fn term(&mut self, t: &T, d: u32) -> R<Toks> {
        self.term_in(t, false, d)
    }

    fn term_in(&mut self, t: &T, in_enum: bool, d: u32) -> R<Toks> {
        let d = deeper(d)?;
        if let Some(n) = self.lookup(t)? {
            return Ok(vec![local(n)]);
        }
        if let Some(a) = self.atom(t, d)? {
            return Ok(a);
        }
        match &**t {
            Tm::App(..) => {
                let (h, args) = spine(t);
                let mut out = self.word(&h, d)?;
                out.push(kw(Ck::At));
                let n = args.len();
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(kw(Ck::With));
                    }
                    if i + 1 < n {
                        out.extend(self.chain(a, d)?);
                    } else {
                        out.extend(self.tail(a, n, in_enum, d)?);
                    }
                }
                Ok(out)
            }
            Tm::Fix(..) => Err(String::from("E-CLS-NODE: a fixpoint (驻) has no classical form in a signature")),
            _ => Err(String::from("E-CLS-INTERNAL: a binder form reached term position")),
        }
    }

    // ------------------------------------------------------------ naming steps

    /// Write into `pre` every naming step `term(t)` will need.
    fn prep(&mut self, t: &T, pre: &mut Pre, d: u32) -> R<()> {
        let d = deeper(d)?;
        if self.word_ready(t)? {
            return Ok(());
        }
        if let Tm::App(..) = &**t {
            let (h, args) = spine(t);
            if !self.word_ready(&h)? {
                self.abbreviate(&h, pre, NamingKind::Head, d)?;
            }
            let n = args.len();
            for (i, a) in args.iter().enumerate() {
                if i + 1 < n {
                    self.prep_chain(a, pre, i > 0, d)?;
                } else if !self.tail_chain(a, n, d)? && !self.clause_level(a)? {
                    self.prep(a, pre, d)?;
                }
            }
        }
        Ok(())
    }

    /// Make the non-final argument `a` sayable as a chain: name its head when
    /// only the head stands in the way, else name `a` whole.
    fn prep_chain(&mut self, a: &T, pre: &mut Pre, after_with: bool, d: u32) -> R<()> {
        let d = deeper(d)?;
        if self.chainable(a, d)? && !(after_with && self.would_trap_after_with(a)) {
            return Ok(());
        }
        if !after_with || self.notation.is_empty() {
            if let Tm::App(..) = &**a {
                let (h, args) = spine(a);
                if !self.word_ready(&h)? {
                    let mut rest = self.chainable(&args[0], d)?;
                    for x in &args[1..] {
                        rest = rest && self.word_ready(x)?;
                    }
                    if rest {
                        return self.abbreviate(&h, pre, NamingKind::Head, d);
                    }
                }
            }
        }
        let kind = if self.clause_level(a)? { NamingKind::Clause } else { NamingKind::Application };
        self.abbreviate(a, pre, kind, d)
    }

    /// `令名为…；`: what `x` needs is named first, then `x` itself.
    fn abbreviate(&mut self, x: &T, pre: &mut Pre, kind: NamingKind, d: u32) -> R<()> {
        let clause = self.clause_level(x)?;
        if !clause {
            self.prep(x, pre, d)?;
        }
        let name = self.fresh()?;
        let idx = self.scope.len();
        self.scope.push(Slot::Reserved);
        let def = if clause { self.clause(x, false, d)? } else { self.term(x, d)? };
        let depth = self.depth();
        self.scope[idx] = Slot::Abbr { name: name.clone(), term: x.clone(), depth };
        let mut step = vec![kw(Ck::Abbr), local(name), kw(Ck::As)];
        step.extend(def);
        step.push(SEMI);
        pre.push(step);
        self.naming.push(kind);
        Ok(())
    }

    // ------------------------------------------------------------ clauses

    /// `t` as a clause: binding items, then the conclusion. Its names end with it.
    fn clause(&mut self, t: &T, top: bool, d: u32) -> R<Toks> {
        self.clause_in(t, top, false, d)
    }

    fn clause_in(&mut self, t: &T, top: bool, in_enum: bool, d: u32) -> R<Toks> {
        let d = deeper(d)?;
        let (bs, bc) = (self.scope.len(), self.ctx.len());
        let r = self.clause_(t, top, in_enum, d);
        self.scope.truncate(bs);
        self.ctx.truncate(bc);
        r
    }

    fn clause_(&mut self, t: &T, top: bool, in_enum: bool, d: u32) -> R<Toks> {
        let mut its: Vec<It> = Vec::new();
        let mut cur = t.clone();
        loop {
            if self.lookup(&cur)?.is_some() {
                break;
            }
            let next = match &*cur {
                Tm::Pi(a, b) => {
                    let dep = has_var(b, 0, 0, &mut self.steps)?;
                    if !dep && self.pure_arrow(&cur)? {
                        break;
                    }
                    if !dep && self.is_prop(a) {
                        let (pre, h) = self.slot_in(a, true, in_enum, d)?;
                        add_pre(&mut its, pre);
                        let compound = compound(&h);
                        its.push(It::Hyp { h, compound });
                        self.push_binder(None, a, None);
                    } else {
                        let pre_name = if !self.notation.is_empty() { Some(self.fresh()?) } else { None };
                        let (pre, ty) = self.slot(a, d)?;
                        let name = match pre_name {
                            Some(n) => n,
                            None => self.fresh()?,
                        };
                        add_binder(&mut its, pre, Ck::Forall, name.clone(), ty);
                        self.push_binder(Some(name), a, None);
                    }
                    b.clone()
                }
                Tm::Lam(a, b) => {
                    let pre_name = if !self.notation.is_empty() { Some(self.fresh()?) } else { None };
                    let (pre, ty) = self.slot(a, d)?;
                    let name = match pre_name {
                        Some(n) => n,
                        None => self.fresh()?,
                    };
                    add_binder(&mut its, pre, Ck::Fun, name.clone(), ty);
                    self.push_binder(Some(name), a, None);
                    b.clone()
                }
                Tm::Let(a, v, b) => {
                    let pre_name = if !self.notation.is_empty() { Some(self.fresh()?) } else { None };
                    let (pre, ty) = self.slot(a, d)?;
                    add_pre(&mut its, pre);
                    let (pre, val) = self.slot(v, d)?;
                    add_pre(&mut its, pre);
                    let name = match pre_name {
                        Some(n) => n,
                        None => self.fresh()?,
                    };
                    its.push(It::LetI { name: name.clone(), ty, val });
                    self.push_binder(Some(name), a, Some(v));
                    b.clone()
                }
                _ => break,
            };
            cur = next;
        }
        let concl = if self.notation.is_empty() {
            let mut pre = Pre::new();
            self.prep(&cur, &mut pre, d)?;
            add_pre(&mut its, pre);
            self.term(&cur, d)?
        } else {
            self.emit_concl(&cur, top, false, in_enum, d)?
        };
        Ok(render_items(its, top, Some(concl)))
    }

    /// `入…，` for the first `n` binders of `t`; they stay in scope. Returns
    /// what follows them.
    fn params(&mut self, t: &T, n: usize, out: &mut Toks, d: u32) -> R<T> {
        let mut its: Vec<It> = Vec::new();
        let mut cur = t.clone();
        for _ in 0..n {
            let next = match &*cur {
                Tm::Pi(a, b) => {
                    let pre_name = if !self.notation.is_empty() { Some(self.fresh()?) } else { None };
                    let (pre, ty) = self.slot(a, d)?;
                    let name = match pre_name {
                        Some(n) => n,
                        None => self.fresh()?,
                    };
                    add_binder(&mut its, pre, Ck::Param, name.clone(), ty);
                    self.push_binder(Some(name), a, None);
                    b.clone()
                }
                _ => return Err(String::from("E-CLS-NODE: fewer binders than declared parameters")),
            };
            cur = next;
        }
        out.extend(render_items(its, false, None));
        Ok(cur)
    }

    // ------------------------------------------------------------ items

    fn item(&mut self, i: usize, meta: &ItemMeta, nodes: &Nodes, names: &'a ItemNames) -> R<(SigKind, Toks)> {
        let node = |l: daoli_wen_ti::Local| nodes.0.get(l.0 as usize).ok_or_else(|| String::from("node out of range"));
        let sig = node(meta.sig)?.term()?.clone();
        let ind = match meta.body {
            Body::Shown(l) | Body::Hidden(l) => match node(l)? {
                DNode::Ind(ind) => Some(ind.clone()),
                DNode::T(_) => None,
            },
            Body::Posited => None,
        };
        self.scope.clear();
        self.used_in_sent.clear();
        self.ctx.clear();
        self.univs.clear();
        self.self_ind = None;
        self.naming.clear();
        let kind = if ind.is_some() {
            SigKind::Ind
        } else if meta.role == Role::Lv {
            SigKind::Law
        } else {
            SigKind::Def
        };
        let mut out = vec![
            kw(match kind {
                SigKind::Law => Ck::Law,
                SigKind::Def => Ck::Def,
                SigKind::Ind => Ck::Ind,
            }),
            W::T(Tok::Decl(names.name.zh.clone())),
            STOP,
        ];
        if meta.univ_params > 0 {
            out.push(kw(Ck::Univs));
            for k in 0..meta.univ_params {
                let u = self.fresh()?;
                if k > 0 {
                    out.push(PAUSE);
                }
                out.push(local(u.clone()));
                self.scope.push(Slot::Level);
                self.univs.push(u);
            }
            out.push(STOP);
        }
        match (kind, ind) {
            (SigKind::Law, _) => {
                out.extend(self.clause(&sig, true, 0)?);
                out.push(STOP);
            }
            (SigKind::Ind, Some(ind)) => {
                if !Rc::ptr_eq(&ind.arity, &sig) && *ind.arity != *sig {
                    return Err(String::from("E-CLS-NODE: an inductive's signature is not its arity"));
                }
                let p = ind.num_params as usize;
                let mut doms = Vec::with_capacity(p);
                let mut cur = sig.clone();
                for _ in 0..p {
                    let next = match &*cur {
                        Tm::Pi(a, b) => {
                            doms.push(a.clone());
                            b.clone()
                        }
                        _ => return Err(String::from("E-CLS-NODE: an inductive's arity lacks its parameters")),
                    };
                    cur = next;
                }
                let rest = self.params(&sig, p, &mut out, 0)?;
                out.push(kw(Ck::Of));
                out.extend(self.clause(&rest, true, 0)?);
                out.push(STOP);
                self.self_ind = Some((GRef::Local(i as u16), names.name.zh.as_str(), meta.univ_params as usize));
                for (c, ct) in ind.ctor_tys.iter().enumerate() {
                    self.used_in_sent.clear();
                    let cn = names.ctors.get(c).ok_or_else(|| String::from("E-CLS-NAME: a constructor has no name"))?;
                    let mut cur = ct.clone();
                    for dom in &doms {
                        let next = match &*cur {
                            Tm::Pi(a, b) if Rc::ptr_eq(a, dom) || **a == **dom => b.clone(),
                            _ => {
                                return Err(String::from(
                                    "E-CLS-NODE: a constructor does not repeat the declared parameters",
                                ))
                            }
                        };
                        cur = next;
                    }
                    out.push(kw(Ck::Ctor));
                    out.push(W::T(Tok::Decl(cn.name.zh.clone())));
                    out.push(COMMA);
                    out.push(kw(Ck::Of));
                    out.extend(self.clause(&cur, true, 0)?);
                    out.push(STOP);
                }
                let rn = names.rec.as_ref().ok_or_else(|| String::from("E-CLS-NAME: a recursor has no name"))?;
                out.push(kw(Ck::Rec));
                out.push(W::T(Tok::Decl(rn.zh.clone())));
                out.push(STOP);
            }
            _ => {
                let mut lead = 0;
                let mut cur = sig.clone();
                while lead < names.params.len() {
                    let next = match &*cur {
                        Tm::Pi(_, b) => b.clone(),
                        _ => break,
                    };
                    cur = next;
                    lead += 1;
                }
                let rest = self.params(&sig, lead, &mut out, 0)?;
                out.push(kw(Ck::Of));
                out.extend(self.clause(&rest, true, 0)?);
                out.push(STOP);
            }
        }
        Ok((kind, out))
    }
}

fn split(e: String) -> ClassicalError {
    const CODES: &[&str] = &["E-CLS-NAME", "E-CLS-NODE", "E-CLS-INTERNAL"];
    for c in CODES {
        if let Some(rest) = e.strip_prefix(c) {
            return ClassicalError { code: c, pos: 0, msg: String::from(rest.trim_start_matches(':').trim_start()) };
        }
    }
    ClassicalError { code: "E-CLS-NODE", pos: 0, msg: e }
}

/// The signature of every item of the committed unit `face`, in the classical
/// skin's first layer (no notation). The outer error is about the unit
/// (unknown face, undecodable nodes); an inner error says why one item was
/// refused. Each item is said against the names it can see
/// ([`Lexicon::visible`]).
pub fn unit_signatures_to_classical(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    face: FaceId,
) -> Result<Vec<Result<ClassicalSig, ClassicalError>>, ClassicalError> {
    unit_signatures_with(view, table, face, &Notation::new())
}

/// As [`unit_signatures_to_classical`], in the second layer: with the
/// notation table `notation` (`CLASSICAL-NOTATION.md`). Layer 1
/// (`notation.is_empty()`) keeps [`default_omit_check`]; non-empty Layer-2
/// tables run [`crate::complete::complete_omit_check`].
pub fn unit_signatures_with(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    face: FaceId,
    notation: &Notation,
) -> Result<Vec<Result<ClassicalSig, ClassicalError>>, ClassicalError> {
    if notation.is_empty() {
        let mut hook = default_omit_check;
        unit_signatures_with_hook(view, table, face, notation, &mut hook)
    } else {
        let mut hook = crate::complete::complete_omit_check;
        unit_signatures_with_hook(view, table, face, notation, &mut hook)
    }
}

/// Print one item's signature from an uncommitted [`CandidateZi`] (used by
/// `notation.rs` fresh-variable admission probes).
#[allow(clippy::too_many_arguments)]
pub(crate) fn candidate_item_signature_with_hook(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    candidate: &CandidateZi<Xing>,
    unit: &UnitNames,
    item_idx: usize,
    base_lex: &Lexicon,
    notation: &Notation,
    omit_check: &mut OmitCheck<'_>,
) -> Result<ClassicalSig, ClassicalError> {
    let uerr = |msg: &str| ClassicalError { code: "E-CLS-NODE", pos: 0, msg: String::from(msg) };
    if unit.items.len() != candidate.items().len() {
        return Err(uerr("the side table and the candidate disagree on the item count"));
    }
    let meta = candidate.items().get(item_idx).ok_or_else(|| uerr("candidate item index out of range"))?;
    let names = unit.items.get(item_idx).ok_or_else(|| uerr("candidate item name missing"))?;
    let nodes = decode(candidate.nodes(), candidate.imports(), None).map_err(split)?;
    let mut cp = Cp {
        table,
        unit,
        lex: base_lex.clone().with_notation(notation),
        notation: Notation::new(),
        omit_check,
        sem: Sem::new(view),
        ctx: Vec::new(),
        scope: Vec::new(),
        used_in_sent: BTreeSet::new(),
        univs: Vec::new(),
        self_ind: None,
        steps: 0,
        naming: Vec::new(),
    };
    cp.notation = cp.lex.notation().clone();
    for (i, m) in candidate.items().iter().enumerate() {
        let node = |l: daoli_wen_ti::Local| nodes.0.get(l.0 as usize);
        let univ = m.univ_params as usize;
        let sig = match node(m.sig).map(|n| n.term()) {
            Some(Ok(t)) => t.clone(),
            _ => return Err(uerr("an item's signature is not a term")),
        };
        let opaque = Rc::new(ItemSem { univ, sig: sig.clone(), body: SemBody::Opaque });
        cp.sem.locals.push(opaque);
        if let Body::Shown(l) = m.body {
            let body = match node(l) {
                Some(DNode::T(t)) => Some(SemBody::Def(t.clone())),
                Some(DNode::Ind(ind)) => {
                    cp.sem.ind_sem(GRef::Local(i as u16), univ, ind).ok().map(|s| SemBody::Ind(Rc::new(s)))
                }
                None => None,
            };
            if let Some(body) = body {
                cp.sem.locals[i] = Rc::new(ItemSem { univ, sig, body });
            }
        }
    }
    let (kind, ws) = cp.item(item_idx, meta, &nodes, names).map_err(split)?;
    let text = layout(&ws);
    let tokens: Vec<Tok> = ws
        .into_iter()
        .filter_map(|w| match w {
            W::T(t) => Some(t),
            W::Br => None,
        })
        .collect();
    let again: Vec<Tok> = lex(&text, &cp.lex)?.into_iter().map(|t| t.tok).collect();
    if again != tokens {
        return Err(ClassicalError {
            code: "E-CLS-COLLISION",
            pos: 0,
            msg: String::from("the words of the text do not lex back as they were written"),
        });
    }
    Ok(ClassicalSig { name: names.name.zh.clone(), kind, text, tokens, naming: cp.naming.clone() })
}

/// As [`unit_signatures_with`], with a custom Wave-2 completion hook
/// (`complete.rs` plugs its recoverability checks here).
pub(crate) fn unit_signatures_with_hook(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    face: FaceId,
    notation: &Notation,
    omit_check: &mut OmitCheck<'_>,
) -> Result<Vec<Result<ClassicalSig, ClassicalError>>, ClassicalError> {
    let uerr = |msg: &str| ClassicalError { code: "E-CLS-NODE", pos: 0, msg: String::from(msg) };
    let zi = view.get(face).ok_or_else(|| uerr("the face is not in the store"))?;
    let unit = table.unit(face).ok_or_else(|| uerr("the unit has no names in the side table"))?;
    if unit.items.len() != zi.items().len() {
        return Err(uerr("the side table and the unit disagree on the item count"));
    }
    let nodes = decode(zi.nodes(), zi.imports(), None).map_err(split)?;
    let mut cp = Cp {
        table,
        unit,
        lex: Lexicon::new(),
        notation: Notation::new(),
        omit_check,
        sem: Sem::new(view),
        ctx: Vec::new(),
        scope: Vec::new(),
        used_in_sent: BTreeSet::new(),
        univs: Vec::new(),
        self_ind: None,
        steps: 0,
        naming: Vec::new(),
    };
    // What the inferencer knows about the unit's own items (as the elaborator
    // builds it, item by item).
    for (i, meta) in zi.items().iter().enumerate() {
        let node = |l: daoli_wen_ti::Local| nodes.0.get(l.0 as usize);
        let univ = meta.univ_params as usize;
        let sig = match node(meta.sig).map(|n| n.term()) {
            Some(Ok(t)) => t.clone(),
            _ => return Err(uerr("an item's signature is not a term")),
        };
        let opaque = Rc::new(ItemSem { univ, sig: sig.clone(), body: SemBody::Opaque });
        cp.sem.locals.push(opaque);
        if let Body::Shown(l) = meta.body {
            let body = match node(l) {
                Some(DNode::T(t)) => Some(SemBody::Def(t.clone())),
                Some(DNode::Ind(ind)) => {
                    cp.sem.ind_sem(GRef::Local(i as u16), univ, ind).ok().map(|s| SemBody::Ind(Rc::new(s)))
                }
                None => None,
            };
            if let Some(body) = body {
                cp.sem.locals[i] = Rc::new(ItemSem { univ, sig, body });
            }
        }
    }
    let mut out = Vec::with_capacity(unit.items.len());
    for (i, (meta, names)) in zi.items().iter().zip(&unit.items).enumerate() {
        cp.steps = 0;
        cp.lex = Lexicon::visible(view, table, face, i).with_notation(notation);
        cp.notation = cp.lex.notation().clone();
        let r = cp.item(i, meta, &nodes, names).map_err(split).and_then(|(kind, ws)| {
            let text = layout(&ws);
            let tokens: Vec<Tok> = ws
                .into_iter()
                .filter_map(|w| match w {
                    W::T(t) => Some(t),
                    W::Br => None,
                })
                .collect();
            let again: Vec<Tok> = lex(&text, &cp.lex)?.into_iter().map(|t| t.tok).collect();
            if again != tokens {
                return Err(ClassicalError {
                    code: "E-CLS-COLLISION",
                    pos: 0,
                    msg: String::from("the words of the text do not lex back as they were written"),
                });
            }
            Ok(ClassicalSig { name: names.name.zh.clone(), kind, text, tokens, naming: cp.naming.clone() })
        });
        out.push(r);
    }
    Ok(out)
}

/// The classical signature of the item named `name` (zh or en), first layer.
pub fn signature_to_classical(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    name: &str,
) -> Result<ClassicalSig, ClassicalError> {
    signature_with(view, table, name, &Notation::new())
}

/// The classical signature of the item named `name`, with `notation`.
pub fn signature_with(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    name: &str,
    notation: &Notation,
) -> Result<ClassicalSig, ClassicalError> {
    if notation.is_empty() {
        let mut hook = default_omit_check;
        signature_with_hook(view, table, name, notation, &mut hook)
    } else {
        let mut hook = crate::complete::complete_omit_check;
        signature_with_hook(view, table, name, notation, &mut hook)
    }
}

/// As [`signature_with`], with a custom Wave-2 completion hook.
pub(crate) fn signature_with_hook(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    name: &str,
    notation: &Notation,
    omit_check: &mut OmitCheck<'_>,
) -> Result<ClassicalSig, ClassicalError> {
    let (face, item) = table.item_by_name(name).ok_or_else(|| ClassicalError {
        code: "E-CLS-NAME",
        pos: 0,
        msg: format!("`{}` names no item", name),
    })?;
    let mut all = unit_signatures_with_hook(view, table, face, notation, omit_check)?;
    if (item.0 as usize) < all.len() {
        all.swap_remove(item.0 as usize)
    } else {
        Err(ClassicalError { code: "E-CLS-NAME", pos: 0, msg: format!("`{}` names no item", name) })
    }
}
