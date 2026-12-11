//! Classical text → the skin-independent surface tree ([`Term`]), by recursive
//! descent with at most two tokens of lookahead and no backtracking.
//!
//! The parser builds no nodes: what it returns is lowered by the same
//! elaborator the bracketed skins use. A naming step (`令…为…；`) is read back
//! by substitution, which is capture-free because no binder may reuse a name
//! that is in scope.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::lexer::{ck_text, lex, numeral, Ck, Lexicon, Tok, Token};
use super::ClassicalError;
use crate::ast::{Arm, Binder, CtorAst, DeclAst, LevelAst, Term};

/// Bound on nested clauses, terms and levels in classical text.
pub const MAX_CLASSICAL_NESTING: u32 = 128;

type R<T> = Result<T, ClassicalError>;

/// Which of the three item forms a classical signature is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SigKind {
    /// 立律曰: a statement.
    Law,
    /// 立定曰: parameters and a type.
    Def,
    /// 立型曰: parameters, an arity and constructors.
    Ind,
}

/// One item's signature as read from classical text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassicalItem {
    pub kind: SigKind,
    pub name: String,
    /// The universe parameters (`设阶`), in order.
    pub univs: Vec<String>,
    /// The `入` parameters of a definition or an inductive (empty for a law).
    pub params: Vec<Binder>,
    /// The statement (law), or what follows the parameters (the type of a
    /// definition, the arity of an inductive).
    pub ty: Term,
    /// `(name, type after the parameters)` of each constructor.
    pub ctors: Vec<(String, Term)>,
    pub rec_name: Option<String>,
}

#[derive(Clone)]
enum Kind {
    Level,
    Bound,
    Abbr(Term),
}

enum Item {
    Pi(String, Term),
    Lam(String, Term),
    Hyp(Term),
    Let(String, Term, Term),
}

struct P<'a> {
    toks: &'a [Token],
    i: usize,
    end: usize,
    scope: Vec<(String, Kind)>,
    depth: u32,
}

fn show(t: Option<&Tok>) -> String {
    match t {
        None => String::from("the end of the text"),
        Some(Tok::Kw(k)) => format!("`{}`", ck_text(*k)),
        Some(Tok::Stop) => String::from("`。`"),
        Some(Tok::Comma) => String::from("`，`"),
        Some(Tok::Pause) => String::from("`、`"),
        Some(Tok::Semi) => String::from("`；`"),
        Some(Tok::Global(n)) | Some(Tok::Local(n)) | Some(Tok::Decl(n)) | Some(Tok::Note(n)) => format!("`{}`", n),
        Some(Tok::Num(n)) => format!("`{}`", numeral(*n).unwrap_or_default()),
    }
}

fn fold(items: Vec<Item>, concl: Term) -> Term {
    items.into_iter().rev().fold(concl, |acc, it| {
        let body = Box::new(acc);
        match it {
            Item::Pi(name, ty) => Term::Forall { binders: vec![Binder { name, ty }], body },
            Item::Lam(name, ty) => Term::Fun { binders: vec![Binder { name, ty }], body },
            Item::Hyp(h) => Term::Arrow { doms: vec![h], cod: body },
            Item::Let(name, ty, val) => Term::Let { name, ty: Box::new(ty), val: Box::new(val), body },
        }
    })
}

impl<'a> P<'a> {
    fn pos(&self) -> usize {
        self.toks.get(self.i).map_or(self.end, |t| t.pos)
    }

    fn err<X>(&self, code: &'static str, msg: impl Into<String>) -> R<X> {
        Err(ClassicalError { code, pos: self.pos(), msg: msg.into() })
    }

    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.i).map(|t| &t.tok)
    }

    fn peek2(&self) -> Option<&'a Tok> {
        self.toks.get(self.i + 1).map(|t| &t.tok)
    }

    fn at_kw(&self, k: Ck) -> bool {
        self.peek() == Some(&Tok::Kw(k))
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == Some(t) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: Tok) -> R<()> {
        if self.eat(&t) {
            Ok(())
        } else {
            self.err("E-CLS-SYNTAX", format!("expected {}, found {}", show(Some(&t)), show(self.peek())))
        }
    }

    fn expect_kw(&mut self, k: Ck) -> R<()> {
        self.expect(Tok::Kw(k))
    }

    fn enter(&mut self) -> R<()> {
        if self.depth >= MAX_CLASSICAL_NESTING {
            return self.err("E-CLS-DEPTH", "nested deeper than the classical skin's bound");
        }
        self.depth += 1;
        Ok(())
    }

    fn lookup(&self, name: &str) -> Option<&Kind> {
        self.scope.iter().rev().find(|(n, _)| n == name).map(|(_, k)| k)
    }

    /// A local name that is not in scope yet.
    fn fresh_local(&mut self) -> R<String> {
        match self.peek() {
            Some(Tok::Local(n)) => {
                if self.lookup(n).is_some() {
                    return self.err("E-CLS-SHADOW", format!("`{}` is already in scope; a name is bound once", n));
                }
                self.i += 1;
                Ok(n.clone())
            }
            Some(Tok::Global(n)) => {
                self.err("E-CLS-SHADOW", format!("`{}` is a registered name and cannot be bound", n))
            }
            other => self.err("E-CLS-SYNTAX", format!("expected a new local name, found {}", show(other))),
        }
    }

    fn decl_name(&mut self) -> R<String> {
        match self.peek() {
            Some(Tok::Decl(n)) => {
                self.i += 1;
                Ok(n.clone())
            }
            other => self.err("E-CLS-SYNTAX", format!("expected the declared name, found {}", show(other))),
        }
    }

    // ------------------------------------------------------------ levels

    fn level(&mut self) -> R<LevelAst> {
        self.enter()?;
        let r = self.level_();
        self.depth -= 1;
        r
    }

    fn level_(&mut self) -> R<LevelAst> {
        let l = match self.peek() {
            Some(Tok::Kw(Ck::Zero)) => {
                self.i += 1;
                LevelAst::Zero
            }
            Some(Tok::Num(n)) => {
                self.i += 1;
                LevelAst::Lit(*n)
            }
            Some(Tok::Kw(Ck::Succ)) => {
                self.i += 1;
                LevelAst::Succ(Box::new(self.level()?))
            }
            Some(Tok::Kw(k @ (Ck::Max | Ck::IMax))) => {
                self.i += 1;
                let a = Box::new(self.level()?);
                self.expect_kw(Ck::With)?;
                let b = Box::new(self.level()?);
                if *k == Ck::Max {
                    LevelAst::Max(a, b)
                } else {
                    LevelAst::IMax(a, b)
                }
            }
            Some(Tok::Local(n)) if matches!(self.lookup(n), Some(Kind::Level)) => {
                self.i += 1;
                LevelAst::Param(n.clone())
            }
            other => return self.err("E-CLS-LEVEL", format!("expected a level, found {}", show(other))),
        };
        Ok(l)
    }

    /// `级、级阶之型` / `…阶之界` / `…阶之名`.
    fn ranked(&mut self) -> R<Term> {
        let mut levels = vec![self.level()?];
        while self.eat(&Tok::Pause) {
            levels.push(self.level()?);
        }
        self.expect_kw(Ck::Rank)?;
        self.expect_kw(Ck::Poss)?;
        match self.peek() {
            Some(Tok::Kw(k @ (Ck::Type | Ck::Sort))) => {
                if levels.len() != 1 {
                    return self.err("E-CLS-LEVEL", "a sort has exactly one level");
                }
                self.i += 1;
                let l = levels.remove(0);
                Ok(if *k == Ck::Type { Term::Type(l) } else { Term::Sort(l) })
            }
            Some(Tok::Global(n)) => {
                self.i += 1;
                Ok(Term::Inst { name: n.clone(), levels })
            }
            other => self.err(
                "E-CLS-SYNTAX",
                format!("after `阶之` comes 型, 界 or a registered name, found {}", show(other)),
            ),
        }
    }

    // ------------------------------------------------------------ terms

    fn atom(&mut self) -> R<Term> {
        match self.peek() {
            Some(Tok::Global(n)) => {
                self.i += 1;
                Ok(Term::Ident(n.clone()))
            }
            Some(Tok::Local(n)) => match self.lookup(n) {
                Some(Kind::Bound) => {
                    self.i += 1;
                    Ok(Term::Ident(n.clone()))
                }
                Some(Kind::Abbr(t)) => {
                    let t = t.clone();
                    self.i += 1;
                    Ok(t)
                }
                Some(Kind::Level) => self.ranked(),
                None => self.err("E-CLS-UNBOUND", format!("`{}` is not in scope", n)),
            },
            Some(Tok::Kw(Ck::Prop)) => {
                self.i += 1;
                Ok(Term::Prop)
            }
            Some(Tok::Kw(Ck::Zero | Ck::Succ | Ck::Max | Ck::IMax)) | Some(Tok::Num(_)) => self.ranked(),
            Some(Tok::Kw(Ck::From)) => {
                self.i += 1;
                let mut doms = vec![self.clause()?];
                self.expect_kw(Ck::To)?;
                let mut cod = self.clause()?;
                while self.eat(&Tok::Kw(Ck::To)) {
                    doms.push(core::mem::replace(&mut cod, self.clause()?));
                }
                self.expect_kw(Ck::Poss)?;
                self.expect_kw(Ck::Map)?;
                Ok(Term::Arrow { doms, cod: Box::new(cod) })
            }
            other => self.err("E-CLS-SYNTAX", format!("expected a term, found {}", show(other))),
        }
    }

    /// A chain, read from left to right: `、原子` adds a word to the list so
    /// far, `之原子` applies that word to the whole list and leaves the result
    /// as the only member. The flag says whether it is a single atom.
    fn chain(&mut self) -> R<(Term, bool)> {
        let mut list = vec![self.atom()?];
        let mut bare = true;
        loop {
            if self.at_kw(Ck::Poss) && self.peek2() != Some(&Tok::Kw(Ck::Map)) {
                self.i += 1;
                let f = self.atom()?;
                let args = core::mem::take(&mut list);
                list.push(Term::App { head: Box::new(f), args });
            } else if self.eat(&Tok::Pause) {
                list.push(self.atom()?);
            } else {
                break;
            }
            bare = false;
        }
        match list.pop() {
            Some(t) if list.is_empty() => Ok((t, bare)),
            _ => self.err(
                "E-CLS-TUPLE",
                "words joined by `、` are arguments: `之` and the word applied to them must follow",
            ),
        }
    }

    /// A chain, or `头于参与参…`; the flag says whether `于` was read.
    fn term(&mut self) -> R<(Term, bool)> {
        self.enter()?;
        let r = self.term_();
        self.depth -= 1;
        r
    }

    fn term_(&mut self) -> R<(Term, bool)> {
        let (head, bare) = self.chain()?;
        if !self.at_kw(Ck::At) {
            return Ok((head, false));
        }
        if !bare {
            return self.err("E-CLS-HEAD", "`于` applies a single word; a `之` chain cannot be the head");
        }
        self.i += 1;
        let mut args = Vec::new();
        loop {
            let last = if matches!(self.peek(), Some(Tok::Kw(Ck::Forall | Ck::Fun | Ck::If | Ck::Let | Ck::Abbr))) {
                args.push(self.clause()?);
                true
            } else {
                let (a, applied) = self.term()?;
                args.push(a);
                applied
            };
            if last {
                if self.at_kw(Ck::With) {
                    return self.err(
                        "E-CLS-TAIL",
                        "an argument that is a clause is the last one: name it with `令` to say more after it",
                    );
                }
                break;
            }
            if !self.eat(&Tok::Kw(Ck::With)) {
                break;
            }
        }
        Ok((Term::App { head: Box::new(head), args }, true))
    }

    // ------------------------------------------------------------ clauses

    /// A clause in a slot that a stop closes, and whether it holds a `，` or a
    /// `；` of its own.
    fn slot(&mut self) -> R<(Term, bool)> {
        let start = self.i;
        let t = self.clause()?;
        let compound = self.toks[start..self.i].iter().any(|t| matches!(t.tok, Tok::Comma | Tok::Semi));
        Ok((t, compound))
    }

    /// The stop after such a slot: `，`, or `；` when the slot holds a stop of
    /// its own (so that the reader sees where the inner clause ends).
    fn close(&mut self, compound: bool) -> R<()> {
        let want = if compound { Tok::Semi } else { Tok::Comma };
        if self.eat(&want) {
            return Ok(());
        }
        self.err(
            "E-CLS-CLOSE",
            format!(
                "a slot is closed by `，`, or by `；` when it holds `，` or `；` itself: expected {}, found {}",
                show(Some(&want)),
                show(self.peek())
            ),
        )
    }

    /// `名、名属句，` repeated while a new local name follows.
    fn groups(&mut self) -> R<Vec<(String, Term)>> {
        let mut out: Vec<(String, Term)> = Vec::new();
        loop {
            let mut names: Vec<String> = Vec::new();
            loop {
                let n = self.fresh_local()?;
                if names.contains(&n) {
                    self.i -= 1;
                    return self.err("E-CLS-SHADOW", format!("`{}` is bound twice in one group", n));
                }
                names.push(n);
                if !self.eat(&Tok::Pause) {
                    break;
                }
            }
            self.expect_kw(Ck::Of)?;
            let (ty, compound) = self.slot()?;
            self.close(compound)?;
            for n in names {
                self.scope.push((n.clone(), Kind::Bound));
                out.push((n, ty.clone()));
            }
            match self.peek() {
                Some(Tok::Local(n)) if self.lookup(n).is_none() => continue,
                _ => break,
            }
        }
        Ok(out)
    }

    /// `令名为句；`
    fn abbr(&mut self) -> R<()> {
        self.expect_kw(Ck::Abbr)?;
        let name = self.fresh_local()?;
        self.expect_kw(Ck::As)?;
        let t = self.clause()?;
        self.expect(Tok::Semi)?;
        self.scope.push((name, Kind::Abbr(t)));
        Ok(())
    }

    /// A clause: binding items, then one conclusion. Its names end with it.
    fn clause(&mut self) -> R<Term> {
        self.enter()?;
        let base = self.scope.len();
        let r = self.clause_();
        self.scope.truncate(base);
        self.depth -= 1;
        r
    }

    fn clause_(&mut self) -> R<Term> {
        let mut items: Vec<Item> = Vec::new();
        let mut need_then = false;
        loop {
            match self.peek() {
                Some(Tok::Kw(k @ (Ck::Forall | Ck::Fun))) => {
                    self.i += 1;
                    for (n, ty) in self.groups()? {
                        items.push(if *k == Ck::Fun { Item::Lam(n, ty) } else { Item::Pi(n, ty) });
                    }
                    need_then = false;
                }
                Some(Tok::Kw(Ck::If)) => {
                    self.i += 1;
                    loop {
                        let (h, compound) = self.slot()?;
                        items.push(Item::Hyp(h));
                        if compound {
                            self.close(true)?;
                        }
                        if self.eat(&Tok::Kw(Ck::And)) {
                            continue;
                        }
                        // A simple hypothesis is followed by 且, by 则, or by `，`.
                        if !compound && !self.eat(&Tok::Comma) && !self.at_kw(Ck::Then) {
                            return self.err(
                                "E-CLS-CLOSE",
                                format!("after a hypothesis comes `且`, `则` or `，`, found {}", show(self.peek())),
                            );
                        }
                        break;
                    }
                    need_then = true;
                }
                Some(Tok::Kw(Ck::Let)) => {
                    self.i += 1;
                    let name = self.fresh_local()?;
                    self.expect_kw(Ck::Of)?;
                    let ty = self.clause()?;
                    self.expect_kw(Ck::As)?;
                    let (val, compound) = self.slot()?;
                    self.close(compound)?;
                    self.scope.push((name.clone(), Kind::Bound));
                    items.push(Item::Let(name, ty, val));
                    need_then = false;
                }
                Some(Tok::Kw(Ck::Abbr)) => self.abbr()?,
                _ => break,
            }
        }
        let concl = if self.at_kw(Ck::Then) {
            if !need_then {
                return self.err("E-CLS-THEN", "`则` introduces a conclusion only after `若`");
            }
            self.i += 1;
            self.clause()?
        } else {
            if need_then {
                return self.err(
                    "E-CLS-THEN",
                    format!("after `若` the conclusion is introduced by `则`, found {}", show(self.peek())),
                );
            }
            self.term()?.0
        };
        Ok(fold(items, concl))
    }

    // ------------------------------------------------------------ items

    fn item(&mut self) -> R<ClassicalItem> {
        let kind = match self.peek() {
            Some(Tok::Kw(Ck::Law)) => SigKind::Law,
            Some(Tok::Kw(Ck::Def)) => SigKind::Def,
            Some(Tok::Kw(Ck::Ind)) => SigKind::Ind,
            other => {
                return self.err(
                    "E-CLS-SYNTAX",
                    format!("an item opens with 立律曰, 立定曰 or 立型曰, found {}", show(other)),
                )
            }
        };
        self.i += 1;
        let name = self.decl_name()?;
        self.expect(Tok::Stop)?;
        let mut univs = Vec::new();
        if self.eat(&Tok::Kw(Ck::Univs)) {
            loop {
                let u = self.fresh_local()?;
                self.scope.push((u.clone(), Kind::Level));
                univs.push(u);
                if !self.eat(&Tok::Pause) {
                    break;
                }
            }
            self.expect(Tok::Stop)?;
        }
        let mut params = Vec::new();
        if kind != SigKind::Law {
            loop {
                if self.eat(&Tok::Kw(Ck::Param)) {
                    for (name, ty) in self.groups()? {
                        params.push(Binder { name, ty });
                    }
                } else if self.at_kw(Ck::Abbr) {
                    self.abbr()?;
                } else {
                    break;
                }
            }
            self.expect_kw(Ck::Of)?;
        }
        let ty = self.clause()?;
        self.expect(Tok::Stop)?;
        let mut ctors = Vec::new();
        let mut rec_name = None;
        if kind == SigKind::Ind {
            while self.eat(&Tok::Kw(Ck::Ctor)) {
                let c = self.decl_name()?;
                self.expect(Tok::Comma)?;
                self.expect_kw(Ck::Of)?;
                let t = self.clause()?;
                self.expect(Tok::Stop)?;
                ctors.push((c, t));
            }
            if self.eat(&Tok::Kw(Ck::Rec)) {
                rec_name = Some(self.decl_name()?);
                self.expect(Tok::Stop)?;
            }
        }
        if self.peek().is_some() {
            return self.err("E-CLS-SYNTAX", format!("text after the end of the item: {}", show(self.peek())));
        }
        Ok(ClassicalItem { kind, name, univs, params, ty, ctors, rec_name })
    }
}

/// Read one item's signature from classical text. `lexicon` holds the
/// registered names the text may use; the names it declares itself are added
/// as they are met.
///
/// Fail closed (rule A1 of `CLASSICAL.md`): the text is accepted only when
/// the all-readings reader ([`super::readings`]), which tries every
/// segmentation into words and every derivation of the grammar, finds exactly
/// one, and it is the tree read here. Two readings are refused with
/// `E-CLS-AMBIGUOUS`, never decided by a preference.
pub fn parse_signature(src: &str, lexicon: &Lexicon) -> Result<ClassicalItem, ClassicalError> {
    let item = parse_signature_deterministic(src, lexicon)?;
    let r = super::readings::readings(src, lexicon)?;
    match (r.derivations, r.trees.first()) {
        (1, Some(t)) if *t == item => Ok(item),
        (0, _) | (1, _) => Err(ClassicalError {
            code: "E-CLS-INTERNAL",
            pos: 0,
            msg: String::from("the deterministic reader and the all-readings reader disagree"),
        }),
        (n, _) => Err(ClassicalError {
            code: "E-CLS-AMBIGUOUS",
            pos: 0,
            msg: format!(
                "the text has {} derivations ({} distinct readings): a text with two legal readings is refused",
                n,
                r.trees.len()
            ),
        }),
    }
}

/// The deterministic reader alone: longest match, no backtracking, no check
/// that the reading it picks is the only one. For the gates that compare the
/// two readers; [`parse_signature`] is what reads text.
pub fn parse_signature_deterministic(src: &str, lexicon: &Lexicon) -> Result<ClassicalItem, ClassicalError> {
    let toks = lex(src, lexicon)?;
    let mut p = P { toks: &toks, i: 0, end: src.len(), scope: Vec::new(), depth: 0 };
    p.item()
}

fn ren_level(l: &LevelAst, from: &[String], to: &[String]) -> LevelAst {
    let b = |x: &LevelAst| Box::new(ren_level(x, from, to));
    match l {
        LevelAst::Zero => LevelAst::Zero,
        LevelAst::Lit(n) => LevelAst::Lit(*n),
        LevelAst::Succ(a) => LevelAst::Succ(b(a)),
        LevelAst::Max(x, y) => LevelAst::Max(b(x), b(y)),
        LevelAst::IMax(x, y) => LevelAst::IMax(b(x), b(y)),
        LevelAst::Param(p) => match from.iter().position(|f| f == p) {
            Some(i) => LevelAst::Param(to[i].clone()),
            None => LevelAst::Param(p.clone()),
        },
    }
}

fn ren_term(t: &Term, from: &[String], to: &[String]) -> Term {
    let r = |x: &Term| ren_term(x, from, to);
    let b = |x: &Term| Box::new(ren_term(x, from, to));
    let bs = |v: &[Binder]| -> Vec<Binder> { v.iter().map(|x| Binder { name: x.name.clone(), ty: r(&x.ty) }).collect() };
    match t {
        Term::Prop => Term::Prop,
        Term::Type(l) => Term::Type(ren_level(l, from, to)),
        Term::Sort(l) => Term::Sort(ren_level(l, from, to)),
        Term::Ident(n) => Term::Ident(n.clone()),
        Term::Inst { name, levels } => {
            Term::Inst { name: name.clone(), levels: levels.iter().map(|l| ren_level(l, from, to)).collect() }
        }
        Term::Arrow { doms, cod } => Term::Arrow { doms: doms.iter().map(r).collect(), cod: b(cod) },
        Term::Forall { binders, body } => Term::Forall { binders: bs(binders), body: b(body) },
        Term::Fun { binders, body } => Term::Fun { binders: bs(binders), body: b(body) },
        Term::App { head, args } => Term::App { head: b(head), args: args.iter().map(r).collect() },
        Term::Let { name, ty, val, body } => Term::Let { name: name.clone(), ty: b(ty), val: b(val), body: b(body) },
        Term::Match { scrutinee, motive, arms } => Term::Match {
            scrutinee: b(scrutinee),
            motive: b(motive),
            arms: arms
                .iter()
                .map(|a| Arm { ctor: a.ctor.clone(), binders: a.binders.clone(), body: r(&a.body) })
                .collect(),
        },
        Term::Fix { name, ty, body } => Term::Fix { name: name.clone(), ty: b(ty), body: b(body) },
    }
}

impl ClassicalItem {
    /// The closed signature: the parameters bound in front of the type.
    pub fn signature(&self) -> Term {
        if self.params.is_empty() {
            self.ty.clone()
        } else {
            Term::Forall { binders: self.params.clone(), body: Box::new(self.ty.clone()) }
        }
    }

    /// `orig` with its signature replaced by this one, everything else kept
    /// (reach, role, walls, body, names).
    ///
    /// The body of a definition or law keeps its own binder names: it is
    /// wrapped in a `函` over the original parameters, and the declaration
    /// itself takes none, so the elaborator builds the signature from the
    /// classical text alone and the body from the original text alone. An
    /// inductive takes its parameters, arity and constructor types from the
    /// classical text. Universe parameters keep the original names (the body
    /// uses them); the classical ones are renamed by position.
    pub fn graft(&self, orig: &DeclAst) -> Result<DeclAst, ClassicalError> {
        let bad = |msg: String| Err(ClassicalError { code: "E-CLS-GRAFT", pos: 0, msg });
        if self.name != orig.name.zh {
            return bad(format!("the text declares `{}`, the declaration is `{}`", self.name, orig.name.zh));
        }
        if (self.kind == SigKind::Ind) != orig.rec_name.is_some() {
            return bad(format!("`{}`: one side is an inductive type and the other is not", self.name));
        }
        if self.univs.len() != orig.univs.len() {
            return bad(format!(
                "`{}`: {} universe parameter(s) in the text, {} in the declaration",
                self.name,
                self.univs.len(),
                orig.univs.len()
            ));
        }
        let ren = |t: &Term| ren_term(t, &self.univs, &orig.univs);
        let mut out = orig.clone();
        if self.kind == SigKind::Ind {
            if self.ctors.len() != orig.ctors.len() {
                return bad(format!("`{}`: the constructor counts differ", self.name));
            }
            out.params = self.params.iter().map(|b| Binder { name: b.name.clone(), ty: ren(&b.ty) }).collect();
            out.ty = ren(&self.ty);
            out.ctors = Vec::with_capacity(self.ctors.len());
            for ((cname, cty), oc) in self.ctors.iter().zip(&orig.ctors) {
                if *cname != oc.name.zh {
                    return bad(format!("`{}`: constructor `{}` where `{}` is declared", self.name, cname, oc.name.zh));
                }
                out.ctors.push(CtorAst { name: oc.name.clone(), fields: Vec::new(), ret: ren(cty) });
            }
            if let (Some(r), Some(or)) = (&self.rec_name, &orig.rec_name) {
                if *r != or.zh {
                    return bad(format!("`{}`: recursor `{}` where `{}` is declared", self.name, r, or.zh));
                }
            }
        } else {
            out.params = Vec::new();
            out.ty = ren(&self.signature());
            out.value = match (&orig.value, orig.params.is_empty()) {
                (Some(v), false) => Some(Term::Fun { binders: orig.params.clone(), body: Box::new(v.clone()) }),
                (v, _) => v.clone(),
            };
        }
        Ok(out)
    }
}
