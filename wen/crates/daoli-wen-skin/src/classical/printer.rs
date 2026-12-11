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

use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::level::level_is_always_zero;
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, FaceId, Fuel, ItemMeta, Role, StoreView};

use super::lexer::{ck_text, lex, local_name, numeral, Ck, Lexicon, Tok};
use super::notation::Notation;
use super::parser::SigKind;
use super::ClassicalError;
use crate::engine::{Entry, ItemSem, Sem, SemBody};
use crate::table::{ItemNames, SkinSideTable, UnitNames};
use crate::tm::{decode, deeper, has_var, inst_univ, spine, tick, DNode, GRef, Nodes, Tm, R, T};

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

/// Does the text of a slot hold a `，` or a `；` of its own?
fn compound(ws: &[W]) -> bool {
    ws.iter().any(|w| *w == COMMA || *w == SEMI)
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

struct Cp<'a, 'v> {
    table: &'a SkinSideTable,
    unit: &'a UnitNames,
    lex: Lexicon,
    sem: Sem<'v>,
    /// Types of the binders in scope, for the register choice only.
    ctx: Vec<Entry>,
    scope: Vec<Slot>,
    univs: Vec<String>,
    /// Inside an inductive's constructors: the inductive, its zh name and its
    /// universe parameter count.
    self_ind: Option<(GRef, &'a str, usize)>,
    steps: u64,
    naming: Vec<NamingKind>,
}

impl<'a, 'v> Cp<'a, 'v> {
    // ------------------------------------------------------------ scope

    fn depth(&self) -> u32 {
        self.scope.iter().filter(|s| matches!(s, Slot::Named(_) | Slot::Anon)).count() as u32
    }

    /// The next local name: the name of the fixed sequence (rule 词五) at the
    /// count of every named thing in scope.
    fn fresh(&self) -> R<String> {
        let idx = self.scope.iter().filter(|s| !matches!(s, Slot::Anon)).count();
        local_name(idx).ok_or_else(|| String::from("E-CLS-NAME: more local names in scope than the sequence gives"))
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
        if self.lookup(a)?.is_none() && self.clause_level(a)? {
            return Ok((Pre::new(), self.clause(a, false, d)?));
        }
        let mut pre = Pre::new();
        self.prep(a, &mut pre, d)?;
        Ok((pre, self.term(a, d)?))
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
    /// object: an only argument that is a proposition is said as a sentence
    /// (`头于参与参`).
    fn tail_chain(&mut self, a: &T, n: usize, d: u32) -> R<bool> {
        Ok(self.word_ready(a)? || (self.chainable(a, d)? && (n >= 2 || !self.is_prop(a))))
    }

    /// The last of `n` arguments: anything, to the end of the frame.
    fn tail(&mut self, a: &T, n: usize, d: u32) -> R<Toks> {
        if self.tail_chain(a, n, d)? {
            self.chain(a, d)
        } else if self.clause_level(a)? {
            self.clause(a, false, d)
        } else {
            self.term(a, d)
        }
    }

    /// A term in clause position: a word, or `头于参与参…`.
    fn term(&mut self, t: &T, d: u32) -> R<Toks> {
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
                        out.extend(self.tail(a, n, d)?);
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
                    self.prep_chain(a, pre, d)?;
                } else if !self.tail_chain(a, n, d)? && !self.clause_level(a)? {
                    self.prep(a, pre, d)?;
                }
            }
        }
        Ok(())
    }

    /// Make the non-final argument `a` sayable as a chain: name its head when
    /// only the head stands in the way, else name `a` whole.
    fn prep_chain(&mut self, a: &T, pre: &mut Pre, d: u32) -> R<()> {
        let d = deeper(d)?;
        if self.chainable(a, d)? {
            return Ok(());
        }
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
        let d = deeper(d)?;
        let (bs, bc) = (self.scope.len(), self.ctx.len());
        let r = self.clause_(t, top, d);
        self.scope.truncate(bs);
        self.ctx.truncate(bc);
        r
    }

    fn clause_(&mut self, t: &T, top: bool, d: u32) -> R<Toks> {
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
                        let (pre, h) = self.slot(a, d)?;
                        add_pre(&mut its, pre);
                        let compound = compound(&h);
                        its.push(It::Hyp { h, compound });
                        self.push_binder(None, a, None);
                    } else {
                        let (pre, ty) = self.slot(a, d)?;
                        let name = self.fresh()?;
                        add_binder(&mut its, pre, Ck::Forall, name.clone(), ty);
                        self.push_binder(Some(name), a, None);
                    }
                    b.clone()
                }
                Tm::Lam(a, b) => {
                    let (pre, ty) = self.slot(a, d)?;
                    let name = self.fresh()?;
                    add_binder(&mut its, pre, Ck::Fun, name.clone(), ty);
                    self.push_binder(Some(name), a, None);
                    b.clone()
                }
                Tm::Let(a, v, b) => {
                    let (pre, ty) = self.slot(a, d)?;
                    add_pre(&mut its, pre);
                    let (pre, val) = self.slot(v, d)?;
                    add_pre(&mut its, pre);
                    let name = self.fresh()?;
                    its.push(It::LetI { name: name.clone(), ty, val });
                    self.push_binder(Some(name), a, Some(v));
                    b.clone()
                }
                _ => break,
            };
            cur = next;
        }
        let mut pre = Pre::new();
        self.prep(&cur, &mut pre, d)?;
        add_pre(&mut its, pre);
        let concl = self.term(&cur, d)?;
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
                    let (pre, ty) = self.slot(a, d)?;
                    let name = self.fresh()?;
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
/// notation table `notation` (`CLASSICAL-NOTATION.md`).
pub fn unit_signatures_with(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    face: FaceId,
    notation: &Notation,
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
        sem: Sem::new(view),
        ctx: Vec::new(),
        scope: Vec::new(),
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
    let (face, item) = table.item_by_name(name).ok_or_else(|| ClassicalError {
        code: "E-CLS-NAME",
        pos: 0,
        msg: format!("`{}` names no item", name),
    })?;
    let mut all = unit_signatures_with(view, table, face, notation)?;
    if (item.0 as usize) < all.len() {
        all.swap_remove(item.0 as usize)
    } else {
        Err(ClassicalError { code: "E-CLS-NAME", pos: 0, msg: format!("`{}` names no item", name) })
    }
}
