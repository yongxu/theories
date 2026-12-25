//! Every reading of a classical text: the fail-closed rule made mechanical.
//!
//! The reader of [`crate::parser`] is deterministic: longest match at the
//! lexer, no backtracking in the grammar. That alone does not show that a text
//! has *one* legal reading; it shows that the reader picks one. This module is
//! a second, independent reader that picks nothing. It reads the grammar of
//! `CLASSICAL.md` §7 and `CLASSICAL-NOTATION.md` §5.1–§5.2 & §7 (`句一`–`句九`,
//! `序二`) as a relation, over **every segmentation** of the text into words,
//! and returns every complete derivation it finds.
//!
//! [`crate::parse_raw_signature`] accepts a text only when this reader finds
//! exactly one derivation and that derivation is the deterministic reader's
//! tree (rule A1). Two derivations are refused (`E-CLS-AMBIGUOUS`), even when
//! they happen to give the same tree; a search that does not end within its
//! budget is refused too: fail closed.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::lexer::{is_han, is_local_name, lex, numeral_value, punct, Ck, Lexicon, Tok, CLASSICAL_KEYWORDS};
use crate::notation::{Note, NoteClass, Notation};
use crate::parser::{is_unary_arrow, is_unary_fun, make_note_app, ClassicalItem, RawBinder, RawItem, RawTerm, SigKind, MAX_CLASSICAL_NESTING};
use crate::ClassicalError;

/// Steps the search may take for one text before it gives up (and the text
/// is refused). The longest corpus signature takes well under a tenth of it.
pub const READINGS_BUDGET: u64 = 4_000_000;

/// What the all-readings reader found (plain Layer-1 / completed trees).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Readings {
    /// Complete derivations: segmentation and grammar together.
    pub derivations: usize,
    /// The distinct trees among them, in the order found.
    pub trees: Vec<ClassicalItem>,
    /// Steps spent.
    pub steps: u64,
}

/// What the all-readings reader found (Layer-2 pre-completion trees).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawReadings {
    /// Complete derivations: segmentation and grammar together.
    pub derivations: usize,
    /// The distinct trees among them, in the order found.
    pub trees: Vec<RawItem>,
    /// Steps spent.
    pub steps: u64,
}

#[derive(Clone)]
enum K {
    Level,
    Bound { unary: bool },
    Abbr { term: RawTerm, unary: bool },
}

#[derive(Clone)]
enum Bk {
    Global(String),
    Other,
}

#[derive(Clone)]
struct CInfo {
    bare: bool,
    head_kind: Bk,
    is_single_head_chain: bool,
    single_head_unary: bool,
}

type Sc = Vec<(String, K)>;
type Used = BTreeSet<String>;

#[derive(Clone)]
enum It {
    Pi(String, RawTerm),
    Lam(String, RawTerm),
    Hyp(RawTerm),
    Let(String, RawTerm, RawTerm),
}

fn fold(items: &[It], concl: RawTerm) -> RawTerm {
    items.iter().rev().fold(concl, |acc, it| {
        let body = Box::new(acc);
        match it.clone() {
            It::Pi(name, ty) => RawTerm::Forall { binders: vec![RawBinder { name, ty }], body },
            It::Lam(name, ty) => RawTerm::Fun { binders: vec![RawBinder { name, ty }], body },
            It::Hyp(h) => RawTerm::Arrow { doms: vec![h], cod: body },
            It::Let(name, ty, val) => RawTerm::Let { name, ty: Box::new(ty), val: Box::new(val), body },
        }
    })
}

fn fold_binary_right(item: &str, parts: &[RawTerm]) -> RawTerm {
    let mut it = parts.iter().rev();
    let last = it.next().expect("non-empty").clone();
    it.fold(last, |acc, x| RawTerm::App {
        head: Box::new(RawTerm::Ident(String::from(item))),
        args: vec![x.clone(), acc],
    })
}

fn lookup<'s>(sc: &'s Sc, n: &str) -> Option<&'s K> {
    sc.iter().rev().find(|(m, _)| m == n).map(|(_, k)| k)
}

fn with(sc: &Sc, n: &str, k: K) -> Sc {
    let mut s = sc.clone();
    s.push((String::from(n), k));
    s
}

fn word_of(t: &Tok) -> Option<&str> {
    match t {
        Tok::Global(n) | Tok::Note(n) => Some(n.as_str()),
        _ => None,
    }
}

struct E<'a> {
    cs: Vec<char>,
    notation: &'a Notation,
    /// Every word that starts at each character, with where it ends.
    words: Vec<Vec<(Tok, usize)>>,
    /// Character positions that hold `，`, `；`, `使`, or an ordinal `曰`.
    ord_at: Vec<bool>,
    steps: u64,
    over: bool,
}

/// The class of one string (L6 / 词二 / 词三 tie rule), or `None` when not a word.
fn classify(s: &str, lexicon: &Lexicon, declared: bool) -> Option<Tok> {
    if let Some((k, _)) = CLASSICAL_KEYWORDS.iter().find(|(_, t)| *t == s) {
        return Some(Tok::Kw(*k));
    }
    if let Some(n) = s.strip_suffix('曰').and_then(numeral_value) {
        return Some(Tok::Ord(n));
    }
    if declared || lexicon.contains(s) {
        return Some(Tok::Global(String::from(s)));
    }
    if lexicon.is_note(s) {
        return Some(Tok::Note(String::from(s)));
    }
    if is_local_name(s) {
        return Some(Tok::Local(String::from(s)));
    }
    numeral_value(s).map(Tok::Num)
}

impl<'a> E<'a> {
    fn new(src: &str, lexicon: &'a Lexicon, declared: &[(String, usize)]) -> Self {
        let cs: Vec<char> = src.chars().filter(|c| !c.is_whitespace()).collect();
        let text: String = cs.iter().collect();
        let mut offs = Vec::with_capacity(cs.len() + 1);
        let mut o = 0;
        for c in &cs {
            offs.push(o);
            o += c.len_utf8();
        }
        offs.push(o);
        let mut words = Vec::with_capacity(cs.len());
        let mut ord_at = vec![false; cs.len()];
        for i in 0..cs.len() {
            let mut here: Vec<(Tok, usize)> = Vec::new();
            if let Some(t) = punct(cs[i]) {
                here.push((t, i + 1));
                words.push(here);
                continue;
            }
            let mut lens: Vec<usize> = (1..=4).filter(|l| i + l <= cs.len()).collect();
            for b in lexicon.prefixes(&text[offs[i]..]) {
                if let Ok(j) = offs.binary_search(&(offs[i] + b)) {
                    lens.push(j - i);
                }
            }
            for b in lexicon.note_prefixes(&text[offs[i]..]) {
                if let Ok(j) = offs.binary_search(&(offs[i] + b)) {
                    lens.push(j - i);
                }
            }
            for (d, from) in declared {
                let n = d.chars().count();
                if *from <= i && i + n <= cs.len() && cs[i..i + n].iter().copied().eq(d.chars()) {
                    lens.push(n);
                }
            }
            lens.sort_unstable();
            lens.dedup();
            for l in lens {
                if !cs[i..i + l].iter().all(|c| is_han(*c)) {
                    continue;
                }
                let s: String = cs[i..i + l].iter().collect();
                let decl = declared.iter().any(|(d, from)| *from <= i && *d == s);
                if let Some(t) = classify(&s, lexicon, decl) {
                    if matches!(t, Tok::Ord(_)) {
                        ord_at[i] = true;
                    }
                    here.push((t, i + l));
                }
            }
            words.push(here);
        }
        E { cs, notation: lexicon.notation(), words, ord_at, steps: 0, over: false }
    }

    /// Build a single-segmentation enumerator directly from tokens (for the
    /// exhaustive small-alphabet ambiguity gate in `classical_gates.rs`).
    fn from_tokens(toks: &[Tok], notation: &'a Notation) -> Self {
        let mut words = Vec::with_capacity(toks.len());
        let mut ord_at = vec![false; toks.len()];
        let mut cs = Vec::with_capacity(toks.len());
        for (i, t) in toks.iter().enumerate() {
            let c = match t {
                Tok::Comma => '，',
                Tok::Semi => '；',
                Tok::Stop => '。',
                Tok::Pause => '、',
                Tok::Kw(Ck::Such) => '使',
                Tok::Ord(_) => {
                    ord_at[i] = true;
                    '曰'
                }
                _ => '甲',
            };
            cs.push(c);
            words.push(vec![(t.clone(), i + 1)]);
        }
        E { cs, notation, words, ord_at, steps: 0, over: false }
    }

    fn tick(&mut self) -> bool {
        self.steps += 1;
        if self.steps > READINGS_BUDGET {
            self.over = true;
        }
        !self.over
    }

    fn ws(&self, i: usize) -> Vec<(Tok, usize)> {
        self.words.get(i).cloned().unwrap_or_default()
    }

    fn at(&self, i: usize, t: &Tok) -> Option<usize> {
        self.words.get(i)?.iter().find(|(w, _)| w == t).map(|(_, e)| *e)
    }

    fn kw(&self, i: usize, k: Ck) -> Option<usize> {
        self.at(i, &Tok::Kw(k))
    }

    fn ord(&self, i: usize) -> Vec<(u32, usize)> {
        self.words
            .get(i)
            .into_iter()
            .flatten()
            .filter_map(|(w, e)| if let Tok::Ord(n) = w { Some((*n, *e)) } else { None })
            .collect()
    }

    /// Does span `[a..b)` contain `，`, `；`, `使`, or an ordinal `曰` (`句六`)?
    /// Note: punctuation is never part of a registered name; `使` and `曰` are
    /// only counted when the notation table actually enables `exists` / `enum`
    /// (`And`), or when `ord_at` is set on a standalone `Tok::Ord`, so a plain
    /// registered name such as `信使` or `古曰` is never falsely marked compound.
    fn compound(&self, a: usize, b: usize) -> bool {
        let has_exists = self.notation.slot(NoteClass::Exists).is_some();
        let has_enum = self.notation.slot(NoteClass::And).is_some();
        (a..b).any(|i| {
            matches!(self.cs[i], '，' | '；')
                || (has_enum && self.ord_at.get(i).copied().unwrap_or(false))
                || (has_exists && self.kw(i, Ck::Such).map_or(false, |e| e <= b))
        })
    }

    fn deep(&mut self, d: u32) -> bool {
        if d > MAX_CLASSICAL_NESTING {
            self.over = true;
        }
        self.over
    }

    fn rel_at(&self, i: usize) -> Vec<(&'a Note, usize)> {
        let mut out = Vec::new();
        if let Some(ws) = self.words.get(i) {
            for (w, e) in ws {
                if let Some(s) = word_of(w) {
                    if let Some(n) = self.notation.rel_or_op(s).filter(|n| n.class == NoteClass::Rel) {
                        out.push((n, *e));
                    }
                }
            }
        }
        out
    }

    fn op_at(&self, i: usize) -> Vec<(&'a Note, usize)> {
        let mut out = Vec::new();
        if let Some(ws) = self.words.get(i) {
            for (w, e) in ws {
                if let Some(s) = word_of(w) {
                    if let Some(n) = self.notation.rel_or_op(s).filter(|n| n.class == NoteClass::Op) {
                        out.push((n, *e));
                    }
                }
            }
        }
        out
    }

    fn pred_at(&self, i: usize) -> Vec<(&'a Note, usize)> {
        let mut out = Vec::new();
        if let Some(ws) = self.words.get(i) {
            for (w, e) in ws {
                if let Some(s) = word_of(w) {
                    if let Some(n) = self.notation.subj_role(s) {
                        out.push((n, *e));
                    }
                }
            }
        }
        out
    }

    /// Is position `p` closed for a `bform` (`句一`, §5.2 condition)?
    fn bform_closed(&self, p: usize, hyp_open: bool) -> bool {
        if p >= self.cs.len() {
            return true;
        }
        let Some(ws) = self.words.get(p) else {
            return true;
        };
        ws.iter().any(|(w, e)| match w {
            Tok::Stop | Tok::Comma | Tok::Semi => true,
            Tok::Kw(Ck::To | Ck::Such | Ck::As | Ck::Then) => true,
            Tok::Kw(Ck::Poss) => self.kw(*e, Ck::Map).is_some(),
            Tok::Kw(Ck::And) => hyp_open,
            _ => false,
        })
    }

    /// Every `非` prefix token starting at `i` (only when NOT followed by 于/之/、/closer).
    fn not_prefix_at(&self, i: usize) -> Vec<(&'a Note, usize)> {
        let mut out = Vec::new();
        let Some(ws) = self.words.get(i) else {
            return out;
        };
        for (w, e) in ws {
            if let Tok::Global(name) = w {
                if let Some(note) = self.notation.is_not_word(name) {
                    let blocked = self.words.get(*e).map_or(true, |next| {
                        next.iter().all(|(nw, _)| {
                            matches!(
                                nw,
                                Tok::Stop
                                    | Tok::Comma
                                    | Tok::Semi
                                    | Tok::Pause
                                    | Tok::Kw(
                                        Ck::At
                                            | Ck::Poss
                                            | Ck::Then
                                            | Ck::To
                                            | Ck::Such
                                            | Ck::As
                                            | Ck::With
                                            | Ck::And
                                            | Ck::Or
                                    )
                            )
                        })
                    });
                    if !blocked {
                        out.push((note, *e));
                    }
                }
            }
        }
        out
    }

    /// Every `有` existential prefix token starting at `i` (only when followed by a fresh local).
    fn exists_prefix_at(&self, i: usize, sc: &Sc, used: &Used) -> Vec<(&'a Note, usize)> {
        let mut out = Vec::new();
        let Some(ws) = self.words.get(i) else {
            return out;
        };
        for (w, e) in ws {
            if let Tok::Global(name) = w {
                if let Some(note) = self.notation.is_exists_word(name) {
                    if !self.fresh(*e, sc, used).is_empty() {
                        out.push((note, *e));
                    }
                }
            }
        }
        out
    }

    fn starts_bform(&self, i: usize, sc: &Sc, used: &Used) -> bool {
        let kw_bform = self
            .ws(i)
            .iter()
            .any(|(w, _)| matches!(w, Tok::Kw(Ck::Forall | Ck::Fun | Ck::If | Ck::Let | Ck::Abbr)));
        kw_bform || !self.exists_prefix_at(i, sc, used).is_empty()
    }

    // ------------------------------------------------------------ levels

    fn level(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(daoli_wen_skin::LevelAst, usize)> {
        use daoli_wen_skin::LevelAst;
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (w, e) in self.ws(i) {
            match w {
                Tok::Kw(Ck::Zero) => out.push((LevelAst::Zero, e)),
                Tok::Num(n) => out.push((LevelAst::Lit(n), e)),
                Tok::Kw(Ck::Succ) => {
                    for (l, e2) in self.level(e, sc, d + 1) {
                        out.push((LevelAst::Succ(Box::new(l)), e2));
                    }
                }
                Tok::Kw(k @ (Ck::Max | Ck::IMax)) => {
                    for (a, e2) in self.level(e, sc, d + 1) {
                        if let Some(e3) = self.kw(e2, Ck::With) {
                            for (b, e4) in self.level(e3, sc, d + 1) {
                                let (a, b) = (Box::new(a.clone()), Box::new(b));
                                out.push((if k == Ck::Max { LevelAst::Max(a, b) } else { LevelAst::IMax(a, b) }, e4));
                            }
                        }
                    }
                }
                Tok::Local(n) if matches!(lookup(sc, &n), Some(K::Level)) => out.push((LevelAst::Param(n), e)),
                _ => {}
            }
        }
        out
    }

    /// `级、级阶之型` / `…阶之界` / `…阶之名`.
    fn ranked(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(RawTerm, usize)> {
        let mut out = Vec::new();
        let mut todo: Vec<(Vec<daoli_wen_skin::LevelAst>, usize)> =
            self.level(i, sc, d + 1).into_iter().map(|(l, e)| (vec![l], e)).collect();
        while let Some((ls, p)) = todo.pop() {
            if !self.tick() {
                return out;
            }
            if let Some(q) = self.kw(p, Ck::Rank).and_then(|q| self.kw(q, Ck::Poss)) {
                for (w, r) in self.ws(q) {
                    match w {
                        Tok::Kw(Ck::Type) if ls.len() == 1 => out.push((RawTerm::Type(ls[0].clone()), r)),
                        Tok::Kw(Ck::Sort) if ls.len() == 1 => out.push((RawTerm::Sort(ls[0].clone()), r)),
                        Tok::Global(n) => out.push((RawTerm::Inst { name: n, levels: ls.clone() }, r)),
                        _ => {}
                    }
                }
            }
            if let Some(q) = self.at(p, &Tok::Pause) {
                for (l, r) in self.level(q, sc, d + 1) {
                    let mut v = ls.clone();
                    v.push(l);
                    todo.push((v, r));
                }
            }
        }
        out
    }

    // ------------------------------------------------------------ terms

    fn track(&self, used: &Used, n: &str) -> Used {
        if self.notation.is_empty() {
            return Used::new();
        }
        let mut u = used.clone();
        u.insert(String::from(n));
        u
    }

    fn atom(&mut self, i: usize, sc: &Sc, used: &Used, d: u32) -> Vec<((RawTerm, Bk), Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        let mut ranked = false;
        for (w, e) in self.ws(i) {
            match w {
                Tok::Global(n) => out.push(((RawTerm::Ident(n.clone()), Bk::Global(n)), used.clone(), e)),
                Tok::Local(n) => match lookup(sc, &n).cloned() {
                    Some(K::Bound { .. }) => out.push(((RawTerm::Ident(n), Bk::Other), used.clone(), e)),
                    Some(K::Abbr { term, .. }) => out.push(((term, Bk::Other), used.clone(), e)),
                    Some(K::Level) => ranked = true,
                    None => {}
                },
                Tok::Kw(Ck::Prop) => out.push(((RawTerm::Prop, Bk::Other), used.clone(), e)),
                Tok::Kw(Ck::Zero | Ck::Succ | Ck::Max | Ck::IMax) | Tok::Num(_) => ranked = true,
                Tok::Kw(Ck::From) => {
                    for (c, u1, p) in self.clause(e, sc, used, false, false, d + 1) {
                        self.fn_type(p, vec![c], sc, &u1, d, &mut out);
                    }
                }
                _ => {}
            }
        }
        if ranked {
            out.extend(self.ranked(i, sc, d).into_iter().map(|(t, e)| ((t, Bk::Other), used.clone(), e)));
        }
        out
    }

    /// After `自D`: `至C` then either `之映` or another `至`.
    fn fn_type(
        &mut self,
        p: usize,
        doms: Vec<RawTerm>,
        sc: &Sc,
        used: &Used,
        d: u32,
        out: &mut Vec<((RawTerm, Bk), Used, usize)>,
    ) {
        let Some(q) = self.kw(p, Ck::To) else {
            return;
        };
        for (c, u1, r) in self.clause(q, sc, used, false, false, d + 1) {
            if let Some(t) = self.kw(r, Ck::Poss).and_then(|s| self.kw(s, Ck::Map)) {
                out.push(((RawTerm::Arrow { doms: doms.clone(), cod: Box::new(c.clone()) }, Bk::Other), u1.clone(), t));
            }
            let mut more = doms.clone();
            more.push(c);
            self.fn_type(r, more, sc, &u1, d + 1, out);
        }
    }

    /// Every head valid right after `之` given the argument list `args`.
    fn poss_head(&mut self, q: usize, args: &[RawTerm], sc: &Sc, used: &Used, d: u32) -> Vec<((RawTerm, bool), Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (w, r) in self.ws(q) {
            match w {
                Tok::Note(name) => {
                    for note in self.notation.poss_by_word(&name) {
                        if args.len() == note.said.len() {
                            let said: Vec<(usize, RawTerm)> =
                                note.said.iter().copied().zip(args.iter().cloned()).collect();
                            out.push(((make_note_app(note, said), note.said.len() == 1), used.clone(), r));
                        }
                    }
                }
                Tok::Global(n) => {
                    if let Some(note) = self.notation.poss_for_item(&n) {
                        if args.len() == note.said.len() {
                            let said: Vec<(usize, RawTerm)> =
                                note.said.iter().copied().zip(args.iter().cloned()).collect();
                            out.push(((make_note_app(note, said), note.said.len() == 1), used.clone(), r));
                        }
                    } else {
                        out.push(((RawTerm::App { head: Box::new(RawTerm::Ident(n)), args: args.to_vec() }, false), used.clone(), r));
                    }
                }
                Tok::Local(n) => match lookup(sc, &n).cloned() {
                    Some(K::Bound { unary }) => {
                        out.push(((RawTerm::App { head: Box::new(RawTerm::Ident(n)), args: args.to_vec() }, unary), used.clone(), r));
                    }
                    Some(K::Abbr { term, unary }) => {
                        out.push(((RawTerm::App { head: Box::new(term), args: args.to_vec() }, unary), used.clone(), r));
                    }
                    _ => {}
                },
                Tok::Kw(Ck::Prop) => {
                    out.push(((RawTerm::App { head: Box::new(RawTerm::Prop), args: args.to_vec() }, false), used.clone(), r));
                }
                Tok::Kw(Ck::From) => {
                    let mut fns = Vec::new();
                    for (c, u1, p) in self.clause(r, sc, used, false, false, d + 1) {
                        self.fn_type(p, vec![c], sc, &u1, d, &mut fns);
                    }
                    for ((f, _), u2, end) in fns {
                        out.push(((RawTerm::App { head: Box::new(f), args: args.to_vec() }, false), u2, end));
                    }
                }
                _ => {}
            }
        }
        // Ranked heads (`甲阶之名`) after `之`: plain Layer-1 application (`表六` #1).
        for (f, r) in self.ranked(q, sc, d) {
            out.push(((RawTerm::App { head: Box::new(f), args: args.to_vec() }, false), used.clone(), r));
        }
        out
    }

    /// Every chain that starts at `i` (T5 / 序二), with `CInfo`.
    fn chain(&mut self, i: usize, sc: &Sc, used: &Used, d: u32) -> Vec<((RawTerm, CInfo), Used, usize)> {
        let mut out = Vec::new();
        let mut todo: Vec<(Vec<RawTerm>, bool, Bk, bool, bool, bool, Used, usize)> = self
            .atom(i, sc, used, d + 1)
            .into_iter()
            .map(|((a, bk), u, e)| (vec![a], true, bk, false, false, true, u, e))
            .collect();
        while let Some((list, bare, bk, seen_poss, is_single, single_unary, u, p)) = todo.pop() {
            if !self.tick() {
                return out;
            }
            if list.len() == 1 {
                let info = CInfo {
                    bare,
                    head_kind: if bare { bk.clone() } else { Bk::Other },
                    is_single_head_chain: is_single,
                    single_head_unary: single_unary,
                };
                out.push(((list[0].clone(), info), u.clone(), p));
            }
            if let Some(q) = self.kw(p, Ck::Poss) {
                let first_len = list.len();
                for ((app, unary), u2, r) in self.poss_head(q, &list, sc, &u, d + 1) {
                    let (new_is_single, new_single_unary) = if !seen_poss {
                        if first_len == 1 {
                            (true, unary)
                        } else {
                            (false, true)
                        }
                    } else {
                        (is_single, single_unary)
                    };
                    todo.push((vec![app], false, Bk::Other, true, new_is_single, new_single_unary, u2, r));
                }
            }
            if let Some(q) = self.at(p, &Tok::Pause) {
                for ((a, _), u2, r) in self.atom(q, sc, &u, d + 1) {
                    let mut v = list.clone();
                    v.push(a);
                    todo.push((v, false, Bk::Other, seen_poss, is_single, single_unary, u2, r));
                }
            }
        }
        out
    }

    fn chain_arg(&mut self, i: usize, sc: &Sc, used: &Used, after_with: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        self.chain(i, sc, used, d)
            .into_iter()
            .filter(|((_, info), _, _)| {
                !(after_with && !self.notation.is_empty() && info.is_single_head_chain && !info.single_head_unary)
            })
            .map(|((t, _), u, e)| (t, u, e))
            .collect()
    }

    /// `obj ::= chain ( OP chain )*` (`句二`, single operator, left-associative).
    fn obj(&mut self, i: usize, sc: &Sc, used: &Used, d: u32) -> Vec<((RawTerm, CInfo, bool), Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        let mut todo: Vec<(RawTerm, CInfo, Option<String>, Used, usize)> = Vec::new();
        for ((lhs, info), u1, p) in self.chain(i, sc, used, d + 1) {
            out.push(((lhs.clone(), info.clone(), false), u1.clone(), p));
            for (op, q) in self.op_at(p) {
                for ((rhs, _), u2, r) in self.chain(q, sc, &u1, d + 1) {
                    let app = make_note_app(op, vec![(op.said[0], lhs.clone()), (op.said[1], rhs)]);
                    todo.push((app, CInfo { bare: false, head_kind: Bk::Other, is_single_head_chain: false, single_head_unary: true }, Some(op.word.clone()), u2, r));
                }
            }
        }
        while let Some((lhs, info, op_word, u1, p)) = todo.pop() {
            if !self.tick() {
                return out;
            }
            out.push(((lhs.clone(), info.clone(), true), u1.clone(), p));
            for (op, q) in self.op_at(p) {
                if op_word.as_deref() == Some(op.word.as_str()) {
                    for ((rhs, _), u2, r) in self.chain(q, sc, &u1, d + 1) {
                        let app = make_note_app(op, vec![(op.said[0], lhs.clone()), (op.said[1], rhs)]);
                        todo.push((app, info.clone(), op_word.clone(), u2, r));
                    }
                }
            }
        }
        out
    }

    /// `yi_args ::= chain ( 与 chain )*`
    #[allow(clippy::too_many_arguments)]
    fn yi_args(
        &mut self,
        p: usize,
        sc: &Sc,
        used: &Used,
        prior: Vec<RawTerm>,
        after_with: bool,
        d: u32,
        out: &mut Vec<(Vec<RawTerm>, Used, usize)>,
    ) {
        if self.deep(d) || !self.tick() {
            return;
        }
        for (a, u1, q) in self.chain_arg(p, sc, used, after_with, d + 1) {
            let mut v = prior.clone();
            v.push(a);
            out.push((v.clone(), u1.clone(), q));
            if let Some(r) = self.kw(q, Ck::With) {
                self.yi_args(r, sc, &u1, v, true, d + 1, out);
            }
        }
    }

    /// `args ::= ( chain 与 )* last`
    #[allow(clippy::too_many_arguments)]
    fn args(
        &mut self,
        p: usize,
        prior: Vec<RawTerm>,
        after_with: bool,
        sc: &Sc,
        used: &Used,
        hyp_open: bool,
        in_enum: bool,
        d: u32,
        out: &mut Vec<(Vec<RawTerm>, Used, usize)>,
    ) {
        if self.deep(d) || !self.tick() {
            return;
        }
        let app = |a: RawTerm| {
            let mut v = prior.clone();
            v.push(a);
            v
        };
        if self.starts_bform(p, sc, used) {
            for (c, u1, q) in self.bform(p, sc, used, hyp_open, in_enum, d + 1) {
                if self.bform_closed(q, hyp_open) {
                    out.push((app(c), u1, q));
                }
            }
        }
        for (a, applied, u1, q) in self.last_term(p, after_with, sc, used, hyp_open, in_enum, d + 1) {
            let v = app(a);
            out.push((v.clone(), u1.clone(), q));
            if !applied {
                if let Some(r) = self.kw(q, Ck::With) {
                    self.args(r, v, true, sc, &u1, hyp_open, in_enum, d + 1, out);
                }
            }
        }
    }

    /// `last_term`: `chain | NAME 以 … | word 于 …`
    #[allow(clippy::too_many_arguments)]
    fn last_term(
        &mut self,
        i: usize,
        after_with: bool,
        sc: &Sc,
        used: &Used,
        hyp_open: bool,
        in_enum: bool,
        d: u32,
    ) -> Vec<(RawTerm, bool, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for ((h, info), u1, j) in self.chain(i, sc, used, d + 1) {
            if after_with && !self.notation.is_empty() && info.is_single_head_chain && !info.single_head_unary {
                continue;
            }
            out.push((h.clone(), false, u1.clone(), j));
            if info.bare {
                if let Some(k) = self.kw(j, Ck::At) {
                    let mut ys = Vec::new();
                    self.args(k, Vec::new(), false, sc, &u1, hyp_open, in_enum, d + 1, &mut ys);
                    for (vs, u2, end) in ys {
                        out.push((RawTerm::App { head: Box::new(h.clone()), args: vs }, true, u2, end));
                    }
                }
                if let Some(k) = self.kw(j, Ck::By) {
                    for (t, u2, end) in self.role_head_after_by(k, &info.head_kind, sc, &u1, hyp_open, in_enum, d + 1) {
                        out.push((t, true, u2, end));
                    }
                }
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn role_head_after_by(
        &mut self,
        k: usize,
        head_kind: &Bk,
        sc: &Sc,
        used: &Used,
        hyp_open: bool,
        in_enum: bool,
        d: u32,
    ) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        let Bk::Global(name) = head_kind else {
            return out;
        };
        let Some(note) = self.notation.head_role(name) else {
            return out;
        };
        let mut yis = Vec::new();
        self.yi_args(k, sc, used, Vec::new(), false, d + 1, &mut yis);
        for (yi_args, u1, q) in yis {
            if yi_args.len() != note.yi.len() {
                continue;
            }
            if note.open {
                out.push((RawTerm::App { head: Box::new(RawTerm::Ident(note.item.clone())), args: yi_args.clone() }, u1.clone(), q));
                if let Some(r) = self.kw(q, Ck::At) {
                    let mut yus = Vec::new();
                    self.args(r, Vec::new(), false, sc, &u1, hyp_open, in_enum, d + 1, &mut yus);
                    for (yu_args, u2, end) in yus {
                        let mut args = yi_args.clone();
                        args.extend(yu_args);
                        out.push((RawTerm::App { head: Box::new(RawTerm::Ident(note.item.clone())), args }, u2, end));
                    }
                }
            } else if note.yu.is_empty() {
                let said: Vec<(usize, RawTerm)> = note.yi.iter().copied().zip(yi_args).collect();
                out.push((make_note_app(note, said), u1, q));
            } else if let Some(r) = self.kw(q, Ck::At) {
                let mut yus = Vec::new();
                self.args(r, Vec::new(), false, sc, &u1, hyp_open, in_enum, d + 1, &mut yus);
                for (yu_args, u2, end) in yus {
                    if yu_args.len() == note.yu.len() {
                        let mut said = Vec::with_capacity(yi_args.len() + yu_args.len());
                        for (idx, a) in note.yi.iter().copied().zip(&yi_args) {
                            said.push((idx, a.clone()));
                        }
                        for (idx, a) in note.yu.iter().copied().zip(yu_args) {
                            said.push((idx, a));
                        }
                        out.push((make_note_app(note, said), u2, end));
                    }
                }
            }
        }
        out
    }

    /// `robj ::= obj | NAME 以 … | word 于 … | bform` (`句三`).
    fn robj(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        if self.starts_bform(i, sc, used) {
            for (c, u1, q) in self.bform(i, sc, used, hyp_open, in_enum, d + 1) {
                if self.bform_closed(q, hyp_open) {
                    out.push((c, u1, q));
                }
            }
        }
        for ((rhs, info, has_op), u1, j) in self.obj(i, sc, used, d + 1) {
            out.push((rhs.clone(), u1.clone(), j));
            if !has_op && info.bare {
                if let Some(k) = self.kw(j, Ck::At) {
                    let mut ys = Vec::new();
                    self.args(k, Vec::new(), false, sc, &u1, hyp_open, in_enum, d + 1, &mut ys);
                    for (vs, u2, end) in ys {
                        out.push((RawTerm::App { head: Box::new(rhs.clone()), args: vs }, u2, end));
                    }
                }
                if let Some(k) = self.kw(j, Ck::By) {
                    out.extend(self.role_head_after_by(k, &info.head_kind, sc, &u1, hyp_open, in_enum, d + 1));
                }
            }
        }
        out
    }

    /// `simple ::= obj REL robj | obj PRED … | term` (`句三`).
    fn simple(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for ((lhs, info, has_op), u1, j) in self.obj(i, sc, used, d + 1) {
            // Bare chain or operator expression
            out.push((lhs.clone(), u1.clone(), j));
            // `word 于 args` or `NAME 以 …`
            if !has_op && info.bare {
                if let Some(k) = self.kw(j, Ck::At) {
                    let mut ys = Vec::new();
                    self.args(k, Vec::new(), false, sc, &u1, hyp_open, in_enum, d + 1, &mut ys);
                    for (vs, u2, end) in ys {
                        out.push((RawTerm::App { head: Box::new(lhs.clone()), args: vs }, u2, end));
                    }
                }
                if let Some(k) = self.kw(j, Ck::By) {
                    out.extend(self.role_head_after_by(k, &info.head_kind, sc, &u1, hyp_open, in_enum, d + 1));
                }
            }
            // `obj REL robj`
            for (rel, q) in self.rel_at(j) {
                for (rhs, u2, end) in self.robj(q, sc, &u1, hyp_open, in_enum, d + 1) {
                    out.push((make_note_app(rel, vec![(rel.said[0], lhs.clone()), (rel.said[1], rhs)]), u2, end));
                }
            }
            // `obj PRED (以…)? (于…)?`
            for (pred, q) in self.pred_at(j) {
                let subj = pred.subject.expect("subject role");
                let mut yi_opts: Vec<(Vec<RawTerm>, Used, usize)> = Vec::new();
                if pred.yi.is_empty() {
                    yi_opts.push((Vec::new(), u1.clone(), q));
                } else if let Some(k) = self.kw(q, Ck::By) {
                    let mut tmp = Vec::new();
                    self.yi_args(k, sc, &u1, Vec::new(), false, d + 1, &mut tmp);
                    yi_opts = tmp.into_iter().filter(|(v, _, _)| v.len() == pred.yi.len()).collect();
                }
                for (yi_args, u2, r) in yi_opts {
                    if pred.yu.is_empty() {
                        let mut said = vec![(subj, lhs.clone())];
                        for (idx, a) in pred.yi.iter().copied().zip(yi_args) {
                            said.push((idx, a));
                        }
                        out.push((make_note_app(pred, said), u2, r));
                    } else if let Some(s) = self.kw(r, Ck::At) {
                        let mut yus = Vec::new();
                        self.args(s, Vec::new(), false, sc, &u2, hyp_open, in_enum, d + 1, &mut yus);
                        for (yu_args, u3, end) in yus {
                            if yu_args.len() == pred.yu.len() {
                                let mut said = vec![(subj, lhs.clone())];
                                for (idx, a) in pred.yi.iter().copied().zip(&yi_args) {
                                    said.push((idx, a.clone()));
                                }
                                for (idx, a) in pred.yu.iter().copied().zip(yu_args) {
                                    said.push((idx, a));
                                }
                                out.push((make_note_app(pred, said), u3, end));
                            }
                        }
                    }
                }
            }
        }
        out
    }

    // ------------------------------------------------------------ Layer-2 connectives & quantifiers

    /// `exists ::= 有 LOCAL ( 、 LOCAL )* 属 clause 使 concl` (`句七`).
    fn exists(&mut self, i: usize, sc: &Sc, used: &Used, _hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (ex_note, e) in self.exists_prefix_at(i, sc, used) {
            let mut named: Vec<(Vec<String>, Used, usize)> = Vec::new();
            let mut todo: Vec<(Vec<String>, Used, usize)> = vec![(Vec::new(), used.clone(), e)];
            while let Some((ns, u_cur, p)) = todo.pop() {
                for (n, q) in self.fresh(p, sc, &u_cur) {
                    if ns.contains(&n) {
                        continue;
                    }
                    let u_next = self.track(&u_cur, &n);
                    let mut v = ns.clone();
                    v.push(n);
                    if let Some(r) = self.kw(q, Ck::Of) {
                        named.push((v.clone(), u_next.clone(), r));
                    }
                    if let Some(r) = self.at(q, &Tok::Pause) {
                        todo.push((v, u_next, r));
                    }
                }
            }
            for (ns, u1, r) in named {
                for (dom, u2, s) in self.clause(r, sc, &u1, false, in_enum, d + 1) {
                    let Some(t) = self.kw(s, Ck::Such) else {
                        continue;
                    };
                    let unary = is_unary_arrow(&dom);
                    let mut sc2 = sc.clone();
                    for n in &ns {
                        sc2.push((n.clone(), K::Bound { unary }));
                    }
                    for (body, u3, end) in self.clause(t, &sc2, &u2, false, in_enum, d + 1) {
                        let folded = ns.iter().rev().fold(body, |acc, name| RawTerm::App {
                            head: Box::new(RawTerm::Ident(ex_note.item.clone())),
                            args: vec![
                                dom.clone(),
                                RawTerm::Fun {
                                    binders: vec![RawBinder { name: name.clone(), ty: dom.clone() }],
                                    body: Box::new(acc),
                                },
                            ],
                        });
                        out.push((folded, u3, end));
                    }
                }
            }
        }
        out
    }

    fn bform(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = self.exists(i, sc, used, hyp_open, in_enum, d);
        if self.ws(i).iter().any(|(w, _)| matches!(w, Tok::Kw(Ck::Forall | Ck::Fun | Ck::If | Ck::Let | Ck::Abbr))) {
            out.extend(self.clause(i, sc, used, hyp_open, in_enum, d));
        }
        out
    }

    /// `neg ::= 非 neg | simple` (`句四`).
    fn neg(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (not_note, e) in self.not_prefix_at(i) {
            for (inner, u1, end) in self.neg(e, sc, used, hyp_open, in_enum, d + 1) {
                out.push((RawTerm::App { head: Box::new(RawTerm::Ident(not_note.item.clone())), args: vec![inner] }, u1, end));
            }
        }
        out.extend(self.simple(i, sc, used, hyp_open, in_enum, d + 1));
        out
    }

    /// `非* bform` (closed at frame end).
    fn not_star_bform(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (b, u1, end) in self.bform(i, sc, used, hyp_open, in_enum, d + 1) {
            if self.bform_closed(end, hyp_open) {
                out.push((b, u1, end));
            }
        }
        for (not_note, e) in self.not_prefix_at(i) {
            for (inner, u1, end) in self.not_star_bform(e, sc, used, hyp_open, in_enum, d + 1) {
                out.push((RawTerm::App { head: Box::new(RawTerm::Ident(not_note.item.clone())), args: vec![inner] }, u1, end));
            }
        }
        out
    }

    /// `非+ bform` (closed at frame end).
    fn not_plus_bform(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (not_note, e) in self.not_prefix_at(i) {
            for (inner, u1, end) in self.not_star_bform(e, sc, used, hyp_open, in_enum, d + 1) {
                out.push((RawTerm::App { head: Box::new(RawTerm::Ident(not_note.item.clone())), args: vec![inner] }, u1, end));
            }
        }
        out
    }

    /// `crest ::= neg ( 且 crest )? | 非* bform` (only when `hyp_open == false`).
    #[allow(clippy::too_many_arguments)]
    fn crest(&mut self, i: usize, sc: &Sc, used: &Used, in_enum: bool, and_item: &str, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = self.not_star_bform(i, sc, used, false, in_enum, d + 1);
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (lhs, u1, q) in self.neg(i, sc, used, false, in_enum, d + 1) {
            out.push((lhs.clone(), u1.clone(), q));
            if let Some(r) = self.kw(q, Ck::And) {
                for (rhs, u2, end) in self.crest(r, sc, &u1, in_enum, and_item, d + 1) {
                    out.push((RawTerm::App { head: Box::new(RawTerm::Ident(String::from(and_item))), args: vec![lhs.clone(), rhs] }, u2, end));
                }
            }
        }
        out
    }

    /// `drest ::= neg ( 或 drest )? | 非* bform`.
    #[allow(clippy::too_many_arguments)]
    fn drest(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, or_item: &str, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = self.not_star_bform(i, sc, used, hyp_open, in_enum, d + 1);
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (lhs, u1, q) in self.neg(i, sc, used, hyp_open, in_enum, d + 1) {
            out.push((lhs.clone(), u1.clone(), q));
            if let Some(r) = self.kw(q, Ck::Or) {
                for (rhs, u2, end) in self.drest(r, sc, &u1, hyp_open, in_enum, or_item, d + 1) {
                    out.push((RawTerm::App { head: Box::new(RawTerm::Ident(String::from(or_item))), args: vec![lhs.clone(), rhs] }, u2, end));
                }
            }
        }
        out
    }

    /// `flat ::= neg ( 且 crest | 或 drest )? | 非+ bform | exists`.
    fn flat(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        for (ex, u1, end) in self.exists(i, sc, used, hyp_open, in_enum, d + 1) {
            if self.bform_closed(end, hyp_open) {
                out.push((ex, u1, end));
            }
        }
        out.extend(self.not_plus_bform(i, sc, used, hyp_open, in_enum, d + 1));
        let and_item = self.notation.slot(NoteClass::And).map(|n| n.item.clone());
        let or_item = self.notation.slot(NoteClass::Or).map(|n| n.item.clone());
        for (lhs, u1, q) in self.neg(i, sc, used, hyp_open, in_enum, d + 1) {
            out.push((lhs.clone(), u1.clone(), q));
            if !hyp_open {
                if let (Some(item), Some(r)) = (and_item.as_deref(), self.kw(q, Ck::And)) {
                    for (rhs, u2, end) in self.crest(r, sc, &u1, in_enum, item, d + 1) {
                        out.push((RawTerm::App { head: Box::new(RawTerm::Ident(String::from(item))), args: vec![lhs.clone(), rhs] }, u2, end));
                    }
                }
            }
            if let (Some(item), Some(r)) = (or_item.as_deref(), self.kw(q, Ck::Or)) {
                for (rhs, u2, end) in self.drest(r, sc, &u1, hyp_open, in_enum, item, d + 1) {
                    out.push((RawTerm::App { head: Box::new(RawTerm::Ident(String::from(item))), args: vec![lhs.clone(), rhs] }, u2, end));
                }
            }
        }
        out
    }

    /// `concl ::= flat | enum` (`句八`).
    fn concl(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = self.flat(i, sc, used, hyp_open, in_enum, d);
        if !in_enum {
            if let Some(and_note) = self.notation.slot(NoteClass::And) {
                let and_item = and_note.item.clone();
                for (n, e) in self.ord(i) {
                    if n == 1 {
                        self.enum_rest(e, sc, used, 2, Vec::new(), &and_item, d + 1, &mut out);
                    }
                }
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn enum_rest(
        &mut self,
        p: usize,
        sc: &Sc,
        used: &Used,
        next_ord: u32,
        acc: Vec<RawTerm>,
        and_item: &str,
        d: u32,
        out: &mut Vec<(RawTerm, Used, usize)>,
    ) {
        if self.deep(d) || !self.tick() {
            return;
        }
        for (b, u1, q) in self.clause(p, sc, used, false, true, d + 1) {
            let mut v = acc.clone();
            v.push(b);
            if v.len() >= 2 {
                out.push((fold_binary_right(and_item, &v), u1.clone(), q));
            }
            if let Some(r) = self.at(q, &Tok::Semi) {
                for (m, s) in self.ord(r) {
                    if m == next_ord {
                        self.enum_rest(s, sc, &u1, next_ord + 1, v.clone(), and_item, d + 1, out);
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------ clauses

    fn slot(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<((RawTerm, bool), Used, usize)> {
        self.clause(i, sc, used, hyp_open, in_enum, d)
            .into_iter()
            .map(|(t, u, e)| ((t, self.compound(i, e)), u, e))
            .collect()
    }

    fn close(&self, compound: bool, p: usize) -> Option<usize> {
        self.at(p, if compound { &Tok::Semi } else { &Tok::Comma })
    }

    fn fresh(&self, i: usize, sc: &Sc, used: &Used) -> Vec<(String, usize)> {
        let mut out = Vec::new();
        for (w, e) in self.ws(i) {
            if let Tok::Local(n) = w {
                if lookup(sc, &n).is_none() && (self.notation.is_empty() || !used.contains(&n)) {
                    out.push((n, e));
                }
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn groups(
        &mut self,
        i: usize,
        sc: &Sc,
        used: &Used,
        acc: Vec<(String, RawTerm)>,
        d: u32,
        out: &mut Vec<(Vec<(String, RawTerm)>, Sc, Used, usize)>,
    ) {
        if self.deep(d) || !self.tick() {
            return;
        }
        let mut named: Vec<(Vec<String>, Used, usize)> = Vec::new();
        let mut todo: Vec<(Vec<String>, Used, usize)> = vec![(Vec::new(), used.clone(), i)];
        while let Some((ns, u_cur, p)) = todo.pop() {
            for (n, e) in self.fresh(p, sc, &u_cur) {
                if ns.contains(&n) {
                    continue;
                }
                let u_next = self.track(&u_cur, &n);
                let mut v = ns.clone();
                v.push(n);
                if let Some(q) = self.kw(e, Ck::Of) {
                    named.push((v.clone(), u_next.clone(), q));
                }
                if let Some(q) = self.at(e, &Tok::Pause) {
                    todo.push((v, u_next, q));
                }
            }
        }
        for (ns, u1, q) in named {
            for ((ty, comp), u2, r) in self.slot(q, sc, &u1, false, false, d + 1) {
                let Some(s) = self.close(comp, r) else {
                    continue;
                };
                let unary = is_unary_arrow(&ty);
                let mut sc2 = sc.clone();
                let mut acc2 = acc.clone();
                for n in &ns {
                    sc2.push((n.clone(), K::Bound { unary }));
                    acc2.push((n.clone(), ty.clone()));
                }
                out.push((acc2.clone(), sc2.clone(), u2.clone(), s));
                self.groups(s, &sc2, &u2, acc2, d + 1, out);
            }
        }
    }

    /// `若H且H…` (C3, C7, `句六`).
    #[allow(clippy::too_many_arguments)]
    fn hyps(
        &mut self,
        p: usize,
        sc: &Sc,
        used: &Used,
        acc: Vec<RawTerm>,
        in_enum: bool,
        d: u32,
        out: &mut Vec<(Vec<RawTerm>, bool, Used, usize)>,
    ) {
        if self.deep(d) || !self.tick() {
            return;
        }
        for ((h, comp), u1, q) in self.slot(p, sc, used, true, in_enum, d + 1) {
            let mut acc2 = acc.clone();
            acc2.push(h);
            if comp {
                if let Some(r) = self.at(q, &Tok::Semi) {
                    if let Some(s) = self.kw(r, Ck::And) {
                        self.hyps(s, sc, &u1, acc2.clone(), in_enum, d + 1, out);
                    }
                    out.push((acc2, true, u1, r));
                }
            } else {
                if let Some(s) = self.kw(q, Ck::And) {
                    self.hyps(s, sc, &u1, acc2.clone(), in_enum, d + 1, out);
                }
                if let Some(s) = self.at(q, &Tok::Comma) {
                    out.push((acc2.clone(), false, u1.clone(), s));
                }
                if self.kw(q, Ck::Then).is_some() {
                    out.push((acc2, false, u1, q));
                }
            }
        }
    }

    fn abbr(&mut self, i: usize, sc: &Sc, used: &Used, d: u32) -> Vec<(String, RawTerm, Used, usize)> {
        let mut out = Vec::new();
        for (n, q1) in self.fresh(i, sc, used) {
            let Some(q2) = self.kw(q1, Ck::As) else {
                continue;
            };
            let u1 = self.track(used, &n);
            for (t, u2, q3) in self.clause(q2, sc, &u1, false, false, d + 1) {
                if let Some(q4) = self.at(q3, &Tok::Semi) {
                    out.push((n.clone(), t, u2, q4));
                }
            }
        }
        out
    }

    fn clause(&mut self, i: usize, sc: &Sc, used: &Used, hyp_open: bool, in_enum: bool, d: u32) -> Vec<(RawTerm, Used, usize)> {
        let mut out = Vec::new();
        self.clause_rest(i, sc, used, &[], false, hyp_open, in_enum, d, &mut out);
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn clause_rest(
        &mut self,
        p: usize,
        sc: &Sc,
        used: &Used,
        items: &[It],
        need_then: bool,
        hyp_open: bool,
        in_enum: bool,
        d: u32,
        out: &mut Vec<(RawTerm, Used, usize)>,
    ) {
        if self.deep(d) || !self.tick() {
            return;
        }
        for (w, e) in self.ws(p) {
            match w {
                Tok::Kw(k @ (Ck::Forall | Ck::Fun)) => {
                    let mut gs = Vec::new();
                    self.groups(e, sc, used, Vec::new(), d + 1, &mut gs);
                    for (g, sc2, u2, q) in gs {
                        let mut it2 = items.to_vec();
                        it2.extend(g.into_iter().map(|(n, t)| if k == Ck::Fun { It::Lam(n, t) } else { It::Pi(n, t) }));
                        self.clause_rest(q, &sc2, &u2, &it2, false, false, in_enum, d + 1, out);
                    }
                }
                Tok::Kw(Ck::If) => {
                    let mut hs = Vec::new();
                    self.hyps(e, sc, used, Vec::new(), in_enum, d + 1, &mut hs);
                    for (h, any_comp, u2, q) in hs {
                        let mut it2 = items.to_vec();
                        it2.extend(h.into_iter().map(It::Hyp));
                        let next_hyp = if any_comp { false } else { hyp_open };
                        self.clause_rest(q, sc, &u2, &it2, true, next_hyp, in_enum, d + 1, out);
                    }
                }
                Tok::Kw(Ck::Let) => {
                    for (n, q1) in self.fresh(e, sc, used) {
                        let Some(q2) = self.kw(q1, Ck::Of) else {
                            continue;
                        };
                        let u1 = self.track(used, &n);
                        for (ty, u2, q3) in self.clause(q2, sc, &u1, false, false, d + 1) {
                            let Some(q4) = self.kw(q3, Ck::As) else {
                                continue;
                            };
                            for ((v, comp), u3, q5) in self.slot(q4, sc, &u2, false, false, d + 1) {
                                if let Some(q6) = self.close(comp, q5) {
                                    let unary = is_unary_arrow(&ty);
                                    let mut it2 = items.to_vec();
                                    it2.push(It::Let(n.clone(), ty.clone(), v));
                                    self.clause_rest(q6, &with(sc, &n, K::Bound { unary }), &u3, &it2, false, false, in_enum, d + 1, out);
                                }
                            }
                        }
                    }
                }
                Tok::Kw(Ck::Abbr) => {
                    for (n, t, u2, q) in self.abbr(e, sc, used, d) {
                        let unary = is_unary_fun(&t);
                        self.clause_rest(q, &with(sc, &n, K::Abbr { term: t, unary }), &u2, items, need_then, false, in_enum, d + 1, out);
                    }
                }
                Tok::Kw(Ck::Then) if need_then => {
                    for (c, u2, q) in self.clause(e, sc, used, hyp_open, in_enum, d + 1) {
                        out.push((fold(items, c), u2, q));
                    }
                }
                _ => {}
            }
        }
        if !need_then {
            for (t, u2, q) in self.concl(p, sc, used, hyp_open, in_enum, d + 1) {
                out.push((fold(items, t), u2, q));
            }
        }
    }

    // ------------------------------------------------------------ items

    fn decl(&self, i: usize) -> Option<(String, usize)> {
        let mut j = i;
        while j < self.cs.len() && is_han(self.cs[j]) {
            j += 1;
        }
        (j > i).then(|| (self.cs[i..j].iter().collect(), j))
    }

    fn univs(&mut self, p: usize) -> Vec<(Vec<String>, Sc, usize)> {
        let mut out = vec![(Vec::new(), Sc::new(), p)];
        let Some(q) = self.kw(p, Ck::Univs) else {
            return out;
        };
        let empty = Used::new();
        let mut todo: Vec<(Vec<String>, Sc, usize)> = vec![(Vec::new(), Sc::new(), q)];
        while let Some((us, sc, r)) = todo.pop() {
            if !self.tick() {
                break;
            }
            for (n, e) in self.fresh(r, &sc, &empty) {
                let mut v = us.clone();
                v.push(n.clone());
                let sc2 = with(&sc, &n, K::Level);
                if let Some(s) = self.at(e, &Tok::Stop) {
                    out.push((v.clone(), sc2.clone(), s));
                }
                if let Some(s) = self.at(e, &Tok::Pause) {
                    todo.push((v, sc2, s));
                }
            }
        }
        out
    }

    fn params(&mut self, p: usize, sc: &Sc, used: &Used, acc: Vec<RawBinder>, out: &mut Vec<(Vec<RawBinder>, Sc, Used, usize)>) {
        if !self.tick() {
            return;
        }
        for (w, e) in self.ws(p) {
            match w {
                Tok::Kw(Ck::Param) => {
                    let mut gs = Vec::new();
                    self.groups(e, sc, used, Vec::new(), 1, &mut gs);
                    for (g, sc2, u2, q) in gs {
                        let mut a2 = acc.clone();
                        a2.extend(g.into_iter().map(|(name, ty)| RawBinder { name, ty }));
                        self.params(q, &sc2, &u2, a2, out);
                    }
                }
                Tok::Kw(Ck::Abbr) => {
                    for (n, t, u2, q) in self.abbr(e, sc, used, 1) {
                        let unary = is_unary_fun(&t);
                        self.params(q, &with(sc, &n, K::Abbr { term: t, unary }), &u2, acc.clone(), out);
                    }
                }
                Tok::Kw(Ck::Of) => out.push((acc.clone(), sc.clone(), used.clone(), e)),
                _ => {}
            }
        }
    }

    fn ctors(&mut self, p: usize, sc: &Sc, acc: Vec<(String, RawTerm)>, out: &mut Vec<(Vec<(String, RawTerm)>, Option<String>)>) {
        if !self.tick() {
            return;
        }
        let n = self.cs.len();
        if p == n {
            out.push((acc.clone(), None));
        }
        if let Some(e) = self.kw(p, Ck::Rec) {
            if let Some((r, q)) = self.decl(e) {
                if self.at(q, &Tok::Stop) == Some(n) {
                    out.push((acc.clone(), Some(r)));
                }
            }
        }
        if let Some(e) = self.kw(p, Ck::Ctor) {
            let Some((c, q)) = self.decl(e) else {
                return;
            };
            let Some(q2) = self.at(q, &Tok::Comma).and_then(|q1| self.kw(q1, Ck::Of)) else {
                return;
            };
            let empty = Used::new();
            for (t, _, q3) in self.clause(q2, sc, &empty, false, false, 1) {
                if let Some(q4) = self.at(q3, &Tok::Stop) {
                    let mut a2 = acc.clone();
                    a2.push((c.clone(), t));
                    self.ctors(q4, sc, a2, out);
                }
            }
        }
    }

    fn item(&mut self) -> Vec<RawItem> {
        let mut out = Vec::new();
        let n = self.cs.len();
        let empty = Used::new();
        for (w, e) in self.ws(0) {
            let kind = match w {
                Tok::Kw(Ck::Law) => SigKind::Law,
                Tok::Kw(Ck::Def) => SigKind::Def,
                Tok::Kw(Ck::Ind) => SigKind::Ind,
                _ => continue,
            };
            let Some((name, q)) = self.decl(e) else {
                continue;
            };
            let Some(q) = self.at(q, &Tok::Stop) else {
                continue;
            };
            for (univs, sc, p) in self.univs(q) {
                let mut heads = Vec::new();
                if kind == SigKind::Law {
                    heads.push((Vec::new(), sc.clone(), empty.clone(), p));
                } else {
                    self.params(p, &sc, &empty, Vec::new(), &mut heads);
                }
                for (params, sc2, u1, r) in heads {
                    for (ty, _, s) in self.clause(r, &sc2, &u1, false, false, 1) {
                        let Some(t) = self.at(s, &Tok::Stop) else {
                            continue;
                        };
                        let mut tails = Vec::new();
                        if kind == SigKind::Ind {
                            self.ctors(t, &sc2, Vec::new(), &mut tails);
                        } else if t == n {
                            tails.push((Vec::new(), None));
                        }
                        for (ctors, rec_name) in tails {
                            out.push(RawItem {
                                kind,
                                name: name.clone(),
                                univs: univs.clone(),
                                params: params.clone(),
                                ty: ty.clone(),
                                ctors,
                                rec_name,
                            });
                        }
                    }
                }
            }
        }
        out
    }
}

/// Every Layer-2 reading of `src` as one item's pre-completion signature.
pub fn raw_readings(src: &str, lexicon: &Lexicon) -> Result<RawReadings, ClassicalError> {
    let declared: Vec<(String, usize)> = lex(src, lexicon)?
        .into_iter()
        .filter_map(|t| match t.tok {
            Tok::Decl(n) => Some((n, src[..t.pos].chars().filter(|c| !c.is_whitespace()).count())),
            _ => None,
        })
        .collect();
    let mut e = E::new(src, lexicon, &declared);
    let found = e.item();
    if e.over {
        return Err(ClassicalError {
            code: "E-CLS-AMBIGUOUS",
            pos: 0,
            msg: format!(
                "whether this text has one reading could not be decided within {} steps and {} levels of nesting",
                READINGS_BUDGET, MAX_CLASSICAL_NESTING
            ),
        });
    }
    let derivations = found.len();
    let mut trees: Vec<RawItem> = Vec::new();
    for t in found {
        if !trees.contains(&t) {
            trees.push(t);
        }
    }
    Ok(RawReadings { derivations, trees, steps: e.steps })
}

/// Every reading of `src` as one item's plain signature (`CLASSICAL.md` §7 +
/// non-omitting Layer-2 forms).
pub fn readings(src: &str, lexicon: &Lexicon) -> Result<Readings, ClassicalError> {
    let r = raw_readings(src, lexicon)?;
    let mut trees = Vec::with_capacity(r.trees.len());
    for t in r.trees {
        trees.push(t.into_plain()?);
    }
    Ok(Readings { derivations: r.derivations, trees, steps: r.steps })
}

/// Count complete derivations of a single token slice as a `clause` (with `甲`
/// bound in scope), using the real relational enumerator [`E`]. Used by the
/// exhaustive small-alphabet ambiguity gate (`CLASSICAL-NOTATION.md` §5.4).
pub fn count_clause_derivations(toks: &[Tok], notation: &Notation) -> usize {
    let mut e = E::from_tokens(toks, notation);
    let sc: Sc = vec![(String::from("甲"), K::Bound { unary: false })];
    let used = Used::new();
    let n = toks.len();
    e.clause(0, &sc, &used, false, false, 1).into_iter().filter(|(_, _, end)| *end == n).count()
}
