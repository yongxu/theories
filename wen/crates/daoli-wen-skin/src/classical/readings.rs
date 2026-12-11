//! Every reading of a classical text: the fail-closed rule made mechanical.
//!
//! The reader of [`super::parser`] is deterministic: longest match at the
//! lexer, no backtracking in the grammar. That alone does not show that a text
//! has *one* legal reading; it shows that the reader picks one. This module is
//! a second, independent reader that picks nothing. It reads the grammar of
//! `CLASSICAL.md` §7 (with the stop rule C7 and the scope rules C2, C6) as a
//! relation, over **every segmentation** of the text into words, not only the
//! longest-match one, and returns every complete derivation it finds.
//!
//! [`super::parse_signature`] accepts a text only when this reader finds
//! exactly one derivation and that derivation is the deterministic reader's
//! tree (rule A1 of `CLASSICAL.md`). Two derivations are refused
//! (`E-CLS-AMBIGUOUS`), even when they happen to give the same tree; a search
//! that does not end within its budget is refused too: fail closed.
//!
//! What this reader shares with the deterministic one: the token type, the
//! keyword table, the word classes (L3 to L5) and the class of a given string
//! (L6's tie rule, keyword over registered name over local name over numeral,
//! which is about what a string *is*, not about where words end). What it does
//! not share: where words end, where clauses, terms, chains and applications
//! end, and which alternative is taken at any point.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::lexer::{is_han, is_local_name, lex, numeral_value, punct, Ck, Lexicon, Tok, CLASSICAL_KEYWORDS};
use super::parser::{ClassicalItem, SigKind, MAX_CLASSICAL_NESTING};
use super::ClassicalError;
use crate::ast::{Binder, LevelAst, Term};

/// Steps the search may take for one text before it gives up (and the text
/// is refused). The longest corpus signature takes well under a tenth of it.
pub const READINGS_BUDGET: u64 = 4_000_000;

/// What the all-readings reader found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Readings {
    /// Complete derivations: segmentation and grammar together.
    pub derivations: usize,
    /// The distinct trees among them, in the order found.
    pub trees: Vec<ClassicalItem>,
    /// Steps spent.
    pub steps: u64,
}

#[derive(Clone)]
enum K {
    Level,
    Bound,
    Abbr(Term),
}

type Sc = Vec<(String, K)>;

#[derive(Clone)]
enum It {
    Pi(String, Term),
    Lam(String, Term),
    Hyp(Term),
    Let(String, Term, Term),
}

fn fold(items: &[It], concl: Term) -> Term {
    items.iter().rev().fold(concl, |acc, it| {
        let body = Box::new(acc);
        match it.clone() {
            It::Pi(name, ty) => Term::Forall { binders: vec![Binder { name, ty }], body },
            It::Lam(name, ty) => Term::Fun { binders: vec![Binder { name, ty }], body },
            It::Hyp(h) => Term::Arrow { doms: vec![h], cod: body },
            It::Let(name, ty, val) => Term::Let { name, ty: Box::new(ty), val: Box::new(val), body },
        }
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

struct E {
    cs: Vec<char>,
    /// Every word that starts at each character, with where it ends.
    words: Vec<Vec<(Tok, usize)>>,
    steps: u64,
    over: bool,
}

/// The class of one string (L6's tie rule), or `None` when it is not a word.
fn classify(s: &str, lexicon: &Lexicon, declared: bool) -> Option<Tok> {
    if let Some((k, _)) = CLASSICAL_KEYWORDS.iter().find(|(_, t)| *t == s) {
        return Some(Tok::Kw(*k));
    }
    if declared || lexicon.contains(s) {
        return Some(Tok::Global(String::from(s)));
    }
    if is_local_name(s) {
        return Some(Tok::Local(String::from(s)));
    }
    numeral_value(s).map(Tok::Num)
}

impl E {
    fn new(src: &str, lexicon: &Lexicon, declared: &[(String, usize)]) -> Self {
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
        for i in 0..cs.len() {
            let mut here: Vec<(Tok, usize)> = Vec::new();
            if let Some(t) = punct(cs[i]) {
                here.push((t, i + 1));
                words.push(here);
                continue;
            }
            // Candidate lengths: the open classes and keywords are at most
            // four characters; registered and declared names can be longer.
            let mut lens: Vec<usize> = (1..=4).filter(|l| i + l <= cs.len()).collect();
            for b in lexicon.prefixes(&text[offs[i]..]) {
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
                    here.push((t, i + l));
                }
            }
            words.push(here);
        }
        E { cs, words, steps: 0, over: false }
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

    fn compound(&self, a: usize, b: usize) -> bool {
        self.cs[a..b].iter().any(|c| matches!(c, '，' | '；'))
    }

    fn deep(&mut self, d: u32) -> bool {
        if d > MAX_CLASSICAL_NESTING {
            // Not a reading to drop silently: the search is incomplete.
            self.over = true;
        }
        self.over
    }

    // ------------------------------------------------------------ levels

    fn level(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(LevelAst, usize)> {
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
    fn ranked(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(Term, usize)> {
        let mut out = Vec::new();
        let mut todo: Vec<(Vec<LevelAst>, usize)> =
            self.level(i, sc, d + 1).into_iter().map(|(l, e)| (vec![l], e)).collect();
        while let Some((ls, p)) = todo.pop() {
            if !self.tick() {
                return out;
            }
            if let Some(q) = self.kw(p, Ck::Rank).and_then(|q| self.kw(q, Ck::Poss)) {
                for (w, r) in self.ws(q) {
                    match w {
                        Tok::Kw(Ck::Type) if ls.len() == 1 => out.push((Term::Type(ls[0].clone()), r)),
                        Tok::Kw(Ck::Sort) if ls.len() == 1 => out.push((Term::Sort(ls[0].clone()), r)),
                        Tok::Global(n) => out.push((Term::Inst { name: n, levels: ls.clone() }, r)),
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

    fn atom(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(Term, usize)> {
        let mut out = Vec::new();
        if self.deep(d) || !self.tick() {
            return out;
        }
        let mut ranked = false;
        for (w, e) in self.ws(i) {
            match w {
                Tok::Global(n) => out.push((Term::Ident(n), e)),
                Tok::Local(n) => match lookup(sc, &n).cloned() {
                    Some(K::Bound) => out.push((Term::Ident(n), e)),
                    Some(K::Abbr(t)) => out.push((t, e)),
                    Some(K::Level) => ranked = true,
                    None => {}
                },
                Tok::Kw(Ck::Prop) => out.push((Term::Prop, e)),
                Tok::Kw(Ck::Zero | Ck::Succ | Ck::Max | Ck::IMax) | Tok::Num(_) => ranked = true,
                Tok::Kw(Ck::From) => {
                    for (c, p) in self.clause(e, sc, d + 1) {
                        self.fn_type(p, vec![c], sc, d, &mut out);
                    }
                }
                _ => {}
            }
        }
        if ranked {
            out.extend(self.ranked(i, sc, d));
        }
        out
    }

    /// After `自D`: `至C` then either `之映` or another `至`.
    fn fn_type(&mut self, p: usize, doms: Vec<Term>, sc: &Sc, d: u32, out: &mut Vec<(Term, usize)>) {
        let Some(q) = self.kw(p, Ck::To) else {
            return;
        };
        for (c, r) in self.clause(q, sc, d + 1) {
            if let Some(t) = self.kw(r, Ck::Poss).and_then(|s| self.kw(s, Ck::Map)) {
                out.push((Term::Arrow { doms: doms.clone(), cod: Box::new(c.clone()) }, t));
            }
            let mut more = doms.clone();
            more.push(c);
            self.fn_type(r, more, sc, d + 1, out);
        }
    }

    /// Every chain that starts at `i` (T5), with whether it is a single word.
    fn chain(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<((Term, bool), usize)> {
        let mut out = Vec::new();
        let mut todo: Vec<(Vec<Term>, bool, usize)> =
            self.atom(i, sc, d + 1).into_iter().map(|(a, e)| (vec![a], true, e)).collect();
        while let Some((list, bare, p)) = todo.pop() {
            if !self.tick() {
                return out;
            }
            if list.len() == 1 {
                out.push(((list[0].clone(), bare), p));
            }
            if let Some(q) = self.kw(p, Ck::Poss) {
                for (f, r) in self.atom(q, sc, d + 1) {
                    todo.push((vec![Term::App { head: Box::new(f), args: list.clone() }], false, r));
                }
            }
            if let Some(q) = self.at(p, &Tok::Pause) {
                for (a, r) in self.atom(q, sc, d + 1) {
                    let mut v = list.clone();
                    v.push(a);
                    todo.push((v, false, r));
                }
            }
        }
        out
    }

    /// Every term that starts at `i` (T6), with whether `于` was read.
    fn term(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<((Term, bool), usize)> {
        let mut out = Vec::new();
        if self.deep(d) {
            return out;
        }
        for ((h, bare), j) in self.chain(i, sc, d + 1) {
            out.push(((h.clone(), false), j));
            if bare {
                if let Some(k) = self.kw(j, Ck::At) {
                    self.args(k, Vec::new(), &h, sc, d + 1, &mut out);
                }
            }
        }
        out
    }

    fn args(&mut self, p: usize, prior: Vec<Term>, head: &Term, sc: &Sc, d: u32, out: &mut Vec<((Term, bool), usize)>) {
        if self.deep(d) || !self.tick() {
            return;
        }
        let app = |a: Term| {
            let mut v = prior.clone();
            v.push(a);
            v
        };
        let opens = self
            .ws(p)
            .iter()
            .any(|(w, _)| matches!(w, Tok::Kw(Ck::Forall | Ck::Fun | Ck::If | Ck::Let | Ck::Abbr)));
        if opens {
            for (c, q) in self.clause(p, sc, d + 1) {
                out.push(((Term::App { head: Box::new(head.clone()), args: app(c) }, true), q));
            }
        }
        for ((a, applied), q) in self.term(p, sc, d + 1) {
            let v = app(a);
            out.push(((Term::App { head: Box::new(head.clone()), args: v.clone() }, true), q));
            if !applied {
                if let Some(r) = self.kw(q, Ck::With) {
                    self.args(r, v, head, sc, d + 1, out);
                }
            }
        }
    }

    // ------------------------------------------------------------ clauses

    fn slot(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<((Term, bool), usize)> {
        self.clause(i, sc, d).into_iter().map(|(t, e)| ((t, self.compound(i, e)), e)).collect()
    }

    fn close(&self, compound: bool, p: usize) -> Option<usize> {
        self.at(p, if compound { &Tok::Semi } else { &Tok::Comma })
    }

    fn fresh(&self, i: usize, sc: &Sc) -> Vec<(String, usize)> {
        let mut out = Vec::new();
        for (w, e) in self.ws(i) {
            if let Tok::Local(n) = w {
                if lookup(sc, &n).is_none() {
                    out.push((n, e));
                }
            }
        }
        out
    }

    /// Runs of `名、名属句，` groups (C2), each run with the scope it leaves.
    fn groups(&mut self, i: usize, sc: &Sc, acc: Vec<(String, Term)>, d: u32, out: &mut Vec<(Vec<(String, Term)>, Sc, usize)>) {
        if self.deep(d) || !self.tick() {
            return;
        }
        // The names of one group, up to `属`.
        let mut named: Vec<(Vec<String>, usize)> = Vec::new();
        let mut todo: Vec<(Vec<String>, usize)> = vec![(Vec::new(), i)];
        while let Some((ns, p)) = todo.pop() {
            for (n, e) in self.fresh(p, sc) {
                if ns.contains(&n) {
                    continue;
                }
                let mut v = ns.clone();
                v.push(n);
                if let Some(q) = self.kw(e, Ck::Of) {
                    named.push((v.clone(), q));
                }
                if let Some(q) = self.at(e, &Tok::Pause) {
                    todo.push((v, q));
                }
            }
        }
        for (ns, q) in named {
            for ((ty, comp), r) in self.slot(q, sc, d + 1) {
                let Some(s) = self.close(comp, r) else {
                    continue;
                };
                let mut sc2 = sc.clone();
                let mut acc2 = acc.clone();
                for n in &ns {
                    sc2.push((n.clone(), K::Bound));
                    acc2.push((n.clone(), ty.clone()));
                }
                out.push((acc2.clone(), sc2.clone(), s));
                self.groups(s, &sc2, acc2, d + 1, out);
            }
        }
    }

    /// `若H且H…` (C3, C7): the hypotheses and where the run ends.
    fn hyps(&mut self, p: usize, sc: &Sc, acc: Vec<Term>, d: u32, out: &mut Vec<(Vec<Term>, usize)>) {
        if self.deep(d) || !self.tick() {
            return;
        }
        for ((h, comp), q) in self.slot(p, sc, d + 1) {
            let mut acc2 = acc.clone();
            acc2.push(h);
            if comp {
                if let Some(r) = self.at(q, &Tok::Semi) {
                    if let Some(s) = self.kw(r, Ck::And) {
                        self.hyps(s, sc, acc2.clone(), d + 1, out);
                    }
                    out.push((acc2, r));
                }
            } else {
                if let Some(s) = self.kw(q, Ck::And) {
                    self.hyps(s, sc, acc2.clone(), d + 1, out);
                }
                if let Some(s) = self.at(q, &Tok::Comma) {
                    out.push((acc2.clone(), s));
                }
                if self.kw(q, Ck::Then).is_some() {
                    out.push((acc2, q));
                }
            }
        }
    }

    /// `令名为句；` (C6): the name, what it names, and where the step ends.
    fn abbr(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(String, Term, usize)> {
        let mut out = Vec::new();
        for (n, q1) in self.fresh(i, sc) {
            let Some(q2) = self.kw(q1, Ck::As) else {
                continue;
            };
            for (t, q3) in self.clause(q2, sc, d + 1) {
                if let Some(q4) = self.at(q3, &Tok::Semi) {
                    out.push((n.clone(), t, q4));
                }
            }
        }
        out
    }

    fn clause(&mut self, i: usize, sc: &Sc, d: u32) -> Vec<(Term, usize)> {
        let mut out = Vec::new();
        self.clause_rest(i, sc, &[], false, d, &mut out);
        out
    }

    fn clause_rest(&mut self, p: usize, sc: &Sc, items: &[It], need_then: bool, d: u32, out: &mut Vec<(Term, usize)>) {
        if self.deep(d) || !self.tick() {
            return;
        }
        for (w, e) in self.ws(p) {
            match w {
                Tok::Kw(k @ (Ck::Forall | Ck::Fun)) => {
                    let mut gs = Vec::new();
                    self.groups(e, sc, Vec::new(), d + 1, &mut gs);
                    for (g, sc2, q) in gs {
                        let mut it2 = items.to_vec();
                        it2.extend(g.into_iter().map(|(n, t)| if k == Ck::Fun { It::Lam(n, t) } else { It::Pi(n, t) }));
                        self.clause_rest(q, &sc2, &it2, false, d + 1, out);
                    }
                }
                Tok::Kw(Ck::If) => {
                    let mut hs = Vec::new();
                    self.hyps(e, sc, Vec::new(), d + 1, &mut hs);
                    for (h, q) in hs {
                        let mut it2 = items.to_vec();
                        it2.extend(h.into_iter().map(It::Hyp));
                        self.clause_rest(q, sc, &it2, true, d + 1, out);
                    }
                }
                Tok::Kw(Ck::Let) => {
                    for (n, q1) in self.fresh(e, sc) {
                        let Some(q2) = self.kw(q1, Ck::Of) else {
                            continue;
                        };
                        for (ty, q3) in self.clause(q2, sc, d + 1) {
                            let Some(q4) = self.kw(q3, Ck::As) else {
                                continue;
                            };
                            for ((v, comp), q5) in self.slot(q4, sc, d + 1) {
                                if let Some(q6) = self.close(comp, q5) {
                                    let mut it2 = items.to_vec();
                                    it2.push(It::Let(n.clone(), ty.clone(), v));
                                    self.clause_rest(q6, &with(sc, &n, K::Bound), &it2, false, d + 1, out);
                                }
                            }
                        }
                    }
                }
                Tok::Kw(Ck::Abbr) => {
                    for (n, t, q) in self.abbr(e, sc, d) {
                        self.clause_rest(q, &with(sc, &n, K::Abbr(t)), items, need_then, d + 1, out);
                    }
                }
                Tok::Kw(Ck::Then) if need_then => {
                    for (c, q) in self.clause(e, sc, d + 1) {
                        out.push((fold(items, c), q));
                    }
                }
                _ => {}
            }
        }
        if !need_then {
            for ((t, _), q) in self.term(p, sc, d + 1) {
                out.push((fold(items, t), q));
            }
        }
    }

    // ------------------------------------------------------------ items

    /// The name a 曰-head declares: the Han characters up to the next mark.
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
        let mut todo: Vec<(Vec<String>, Sc, usize)> = vec![(Vec::new(), Sc::new(), q)];
        while let Some((us, sc, r)) = todo.pop() {
            if !self.tick() {
                break;
            }
            for (n, e) in self.fresh(r, &sc) {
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

    /// `(入 groups | 令 …；)* 属`: the parameters, the scope, and where the type starts.
    fn params(&mut self, p: usize, sc: &Sc, acc: Vec<Binder>, out: &mut Vec<(Vec<Binder>, Sc, usize)>) {
        if !self.tick() {
            return;
        }
        for (w, e) in self.ws(p) {
            match w {
                Tok::Kw(Ck::Param) => {
                    let mut gs = Vec::new();
                    self.groups(e, sc, Vec::new(), 1, &mut gs);
                    for (g, sc2, q) in gs {
                        let mut a2 = acc.clone();
                        a2.extend(g.into_iter().map(|(name, ty)| Binder { name, ty }));
                        self.params(q, &sc2, a2, out);
                    }
                }
                Tok::Kw(Ck::Abbr) => {
                    for (n, t, q) in self.abbr(e, sc, 1) {
                        self.params(q, &with(sc, &n, K::Abbr(t)), acc.clone(), out);
                    }
                }
                Tok::Kw(Ck::Of) => out.push((acc.clone(), sc.clone(), e)),
                _ => {}
            }
        }
    }

    /// `(其构曰名，属句。)* (其归曰名。)?` to the end of the text.
    fn ctors(&mut self, p: usize, sc: &Sc, acc: Vec<(String, Term)>, out: &mut Vec<(Vec<(String, Term)>, Option<String>)>) {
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
            for (t, q3) in self.clause(q2, sc, 1) {
                if let Some(q4) = self.at(q3, &Tok::Stop) {
                    let mut a2 = acc.clone();
                    a2.push((c.clone(), t));
                    self.ctors(q4, sc, a2, out);
                }
            }
        }
    }

    fn item(&mut self) -> Vec<ClassicalItem> {
        let mut out = Vec::new();
        let n = self.cs.len();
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
                    heads.push((Vec::new(), sc.clone(), p));
                } else {
                    self.params(p, &sc, Vec::new(), &mut heads);
                }
                for (params, sc2, r) in heads {
                    for (ty, s) in self.clause(r, &sc2, 1) {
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
                            out.push(ClassicalItem {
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

/// Every reading of `src` as one item's signature: every segmentation into
/// words and every derivation in the grammar of `CLASSICAL.md` §7.
///
/// The names the text declares (L7) are words from where they are declared;
/// they are found with the lexer, whose rule for them (the Han characters
/// after a 曰-head, up to the next mark) has no alternative. Refused with
/// `E-CLS-AMBIGUOUS` when the search does not end within [`READINGS_BUDGET`]
/// steps or the nesting bound; with the lexer's code when the text has a
/// character or a declared name the skin does not admit.
pub fn readings(src: &str, lexicon: &Lexicon) -> Result<Readings, ClassicalError> {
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
    let mut trees: Vec<ClassicalItem> = Vec::new();
    for t in found {
        if !trees.contains(&t) {
            trees.push(t);
        }
    }
    Ok(Readings { derivations, trees, steps: e.steps })
}
