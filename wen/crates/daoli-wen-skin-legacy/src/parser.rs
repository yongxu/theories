//! Classical text → the skin-independent surface tree ([`Term`] or [`RawTerm`]),
//! by recursive descent with at most two tokens of lookahead and no
//! backtracking.
//!
//! The parser builds no nodes: what it returns is lowered by the same
//! elaborator the bracketed skins use. A naming step (`令…为…；`) is read back
//! by substitution, which is capture-free because no binder may reuse a name
//! that is in scope.
//!
//! Layer 1 ([`parse_signature`]) uses the empty notation table. Layer 2
//! ([`parse_raw_signature`]) adds the S1+S2 productions of
//! `CLASSICAL-NOTATION.md` §5.1–§5.2 and §7 (`句一`–`句九`, `序二`), verified in
//! lockstep by [`crate::readings::raw_readings`] under rule A1.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::lexer::{ck_text, lex, numeral, Ck, Lexicon, Tok, Token};
use crate::notation::{Note, NoteClass, Notation};
use crate::ClassicalError;
use daoli_wen_skin::{Arm, Binder, CtorAst, DeclAst, LevelAst, Term};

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

pub use crate::complete::{RawBinder, RawItem, RawTerm};

pub(super) fn is_unary_arrow(t: &RawTerm) -> bool {
    matches!(t, RawTerm::Arrow { doms, .. } if doms.len() == 1)
}

pub(super) fn is_unary_fun(t: &RawTerm) -> bool {
    matches!(t, RawTerm::Fun { binders, body } if binders.len() == 1 && !matches!(body.as_ref(), RawTerm::Fun { .. }))
}

pub(super) fn make_note_app(note: &Note, said: Vec<(usize, RawTerm)>) -> RawTerm {
    if note.omit.is_empty() && !note.open && said.len() == note.arity {
        let mut ordered: Vec<Option<RawTerm>> = (0..note.arity).map(|_| None).collect();
        let mut ok = true;
        for (idx, t) in &said {
            if *idx >= note.arity || ordered[*idx].is_some() {
                ok = false;
                break;
            }
            ordered[*idx] = Some(t.clone());
        }
        if ok {
            if let Some(args) = ordered.into_iter().collect::<Option<Vec<_>>>() {
                return RawTerm::App { head: Box::new(RawTerm::Ident(note.item.clone())), args };
            }
        }
    }
    RawTerm::NoteApp {
        item: note.item.clone(),
        arity: note.arity,
        said,
        omit: note.omit.clone(),
    }
}

#[derive(Clone)]
enum Kind {
    Level,
    Bound { unary: bool },
    Abbr { term: RawTerm, unary: bool },
}

#[derive(Clone)]
enum BareKind {
    Global(String),
    Local,
    Other,
}

struct ChainInfo {
    bare: bool,
    head_kind: BareKind,
    is_single_head_chain: bool,
    single_head_unary: bool,
}

enum Item {
    Pi(String, RawTerm),
    Lam(String, RawTerm),
    Hyp(RawTerm),
    Let(String, RawTerm, RawTerm),
}

struct P<'a> {
    toks: &'a [Token],
    notation: &'a Notation,
    i: usize,
    end: usize,
    scope: Vec<(String, Kind)>,
    used: BTreeSet<String>,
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
        Some(Tok::Ord(n)) => format!("`{}曰`", numeral(*n).unwrap_or_default()),
    }
}

fn word_of(t: &Tok) -> Option<&str> {
    match t {
        Tok::Global(n) | Tok::Note(n) => Some(n.as_str()),
        _ => None,
    }
}

fn fold(items: Vec<Item>, concl: RawTerm) -> RawTerm {
    items.into_iter().rev().fold(concl, |acc, it| {
        let body = Box::new(acc);
        match it {
            Item::Pi(name, ty) => RawTerm::Forall { binders: vec![RawBinder { name, ty }], body },
            Item::Lam(name, ty) => RawTerm::Fun { binders: vec![RawBinder { name, ty }], body },
            Item::Hyp(h) => RawTerm::Arrow { doms: vec![h], cod: body },
            Item::Let(name, ty, val) => RawTerm::Let { name, ty: Box::new(ty), val: Box::new(val), body },
        }
    })
}

fn fold_binary_right(item: &str, mut parts: Vec<RawTerm>) -> RawTerm {
    let last = parts.pop().expect("non-empty binary chain");
    parts.into_iter().rev().fold(last, |acc, x| RawTerm::App {
        head: Box::new(RawTerm::Ident(String::from(item))),
        args: vec![x, acc],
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

    fn rel_note(&self, t: Option<&'a Tok>) -> Option<&'a Note> {
        let w = word_of(t?)?;
        self.notation.rel_or_op(w).filter(|n| n.class == NoteClass::Rel)
    }

    fn op_note(&self, t: Option<&'a Tok>) -> Option<&'a Note> {
        let w = word_of(t?)?;
        self.notation.rel_or_op(w).filter(|n| n.class == NoteClass::Op)
    }

    fn pred_note(&self, t: Option<&'a Tok>) -> Option<&'a Note> {
        let w = word_of(t?)?;
        self.notation.subj_role(w)
    }

    fn is_rel_op_or_pred(&self, t: Option<&'a Tok>) -> bool {
        self.rel_note(t).is_some() || self.op_note(t).is_some() || self.pred_note(t).is_some()
    }

    fn is_exists_prefix(&self) -> bool {
        matches!(self.peek(), Some(Tok::Global(w)) if w == "有" || self.notation.is_exists_word(w).is_some())
            && matches!(self.peek2(), Some(Tok::Local(_)))
    }

    fn is_not_prefix(&self) -> bool {
        let Some(Tok::Global(w)) = self.peek() else {
            return false;
        };
        if self.notation.is_not_word(w).is_none() && w != "非" {
            return false;
        }
        // Only treat `非` as a prefix negation when it is NOT followed by 于/之/、 or a closer.
        !matches!(
            self.peek2(),
            None | Some(
                Tok::Stop
                    | Tok::Comma
                    | Tok::Semi
                    | Tok::Pause
                    | Tok::Kw(Ck::At | Ck::Poss | Ck::Then | Ck::To | Ck::Such | Ck::As | Ck::With | Ck::And | Ck::Or)
            )
        )
    }

    fn starts_bform(&self) -> bool {
        matches!(self.peek(), Some(Tok::Kw(Ck::Forall | Ck::Fun | Ck::If | Ck::Let | Ck::Abbr)))
            || self.is_exists_prefix()
    }

    fn bform_closed(&self, hyp_open: bool) -> bool {
        match self.peek() {
            None
            | Some(Tok::Stop | Tok::Comma | Tok::Semi)
            | Some(Tok::Kw(Ck::To | Ck::Such | Ck::As | Ck::Then)) => true,
            Some(Tok::Kw(Ck::Poss)) => self.peek2() == Some(&Tok::Kw(Ck::Map)),
            Some(Tok::Kw(Ck::And)) => hyp_open,
            _ => false,
        }
    }

    /// A local name that is not in scope yet (and under Layer 2, not already
    /// used earlier in the current `.` sentence, `名一`).
    fn fresh_local(&mut self) -> R<String> {
        match self.peek() {
            Some(Tok::Local(n)) => {
                if self.lookup(n).is_some() {
                    return self.err("E-CLS-SHADOW", format!("`{}` is already in scope; a name is bound once", n));
                }
                if !self.notation.is_empty() && self.used.contains(n) {
                    return self.err(
                        "E-CLS-REUSE",
                        format!("`{}` was already bound earlier in this sentence (rule 名一)", n),
                    );
                }
                let n = n.clone();
                if !self.notation.is_empty() {
                    self.used.insert(n.clone());
                }
                self.i += 1;
                Ok(n)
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
    fn ranked(&mut self) -> R<RawTerm> {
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
                Ok(if *k == Ck::Type { RawTerm::Type(l) } else { RawTerm::Sort(l) })
            }
            Some(Tok::Global(n)) => {
                self.i += 1;
                Ok(RawTerm::Inst { name: n.clone(), levels })
            }
            other => self.err(
                "E-CLS-SYNTAX",
                format!("after `阶之` comes 型, 界 or a registered name, found {}", show(other)),
            ),
        }
    }

    // ------------------------------------------------------------ terms

    fn atom(&mut self) -> R<(RawTerm, BareKind)> {
        match self.peek() {
            Some(Tok::Global(n)) => {
                let n = n.clone();
                self.i += 1;
                Ok((RawTerm::Ident(n.clone()), BareKind::Global(n)))
            }
            Some(Tok::Note(n)) => {
                let n = n.clone();
                self.err("E-CLS-NOTATION", format!("`{}` is a notation word and cannot stand alone as a term", n))
            }
            Some(Tok::Local(n)) => match self.lookup(n).cloned() {
                Some(Kind::Bound { .. }) => {
                    let n = n.clone();
                    self.i += 1;
                    Ok((RawTerm::Ident(n), BareKind::Local))
                }
                Some(Kind::Abbr { term, .. }) => {
                    self.i += 1;
                    Ok((term, BareKind::Local))
                }
                Some(Kind::Level) => self.ranked().map(|t| (t, BareKind::Other)),
                None => self.err("E-CLS-UNBOUND", format!("`{}` is not in scope", n)),
            },
            Some(Tok::Kw(Ck::Prop)) => {
                self.i += 1;
                Ok((RawTerm::Prop, BareKind::Other))
            }
            Some(Tok::Kw(Ck::Zero | Ck::Succ | Ck::Max | Ck::IMax)) | Some(Tok::Num(_)) => {
                self.ranked().map(|t| (t, BareKind::Other))
            }
            Some(Tok::Kw(Ck::From)) => {
                self.i += 1;
                let mut doms = vec![self.clause(false, false)?];
                self.expect_kw(Ck::To)?;
                let mut cod = self.clause(false, false)?;
                while self.eat(&Tok::Kw(Ck::To)) {
                    doms.push(core::mem::replace(&mut cod, self.clause(false, false)?));
                }
                self.expect_kw(Ck::Poss)?;
                self.expect_kw(Ck::Map)?;
                Ok((RawTerm::Arrow { doms, cod: Box::new(cod) }, BareKind::Other))
            }
            other => self.err("E-CLS-SYNTAX", format!("expected a term, found {}", show(other))),
        }
    }

    /// Parse the head word after `之` in a chain (may be a short `Tok::Note` possessive).
    fn poss_head(&mut self, args: Vec<RawTerm>) -> R<(RawTerm, bool)> {
        match self.peek() {
            Some(Tok::Note(w)) => {
                let w = w.clone();
                let notes = self.notation.poss_by_word(&w);
                let Some(note) = notes.first().copied() else {
                    return self.err("E-CLS-NOTATION", format!("`{}` has no possessive notation in this table", w));
                };
                if args.len() != note.said.len() {
                    return self.err(
                        "E-CLS-ARITY",
                        format!(
                            "`{}` expects {} argument(s) in a `之` chain, found {}: write `甲、乙之{}` for all arguments or `{}于…` for partial application",
                            w,
                            note.said.len(),
                            args.len(),
                            w,
                            note.item
                        ),
                    );
                }
                let unary = note.said.len() == 1;
                let said: Vec<(usize, RawTerm)> = note.said.iter().copied().zip(args).collect();
                self.i += 1;
                Ok((make_note_app(note, said), unary))
            }
            Some(Tok::Global(n)) => {
                let n = n.clone();
                if let Some(note) = self.notation.poss_for_item(&n) {
                    if args.len() != note.said.len() {
                        return self.err(
                            "E-CLS-ARITY",
                            format!(
                                "`{}` expects {} argument(s) in a `之` chain, found {}: write `甲、乙之{}` for all arguments or `{}于…` for partial application",
                                n,
                                note.said.len(),
                                args.len(),
                                n,
                                n
                            ),
                        );
                    }
                    let unary = note.said.len() == 1;
                    let said: Vec<(usize, RawTerm)> = note.said.iter().copied().zip(args).collect();
                    self.i += 1;
                    return Ok((make_note_app(note, said), unary));
                }
                self.i += 1;
                Ok((RawTerm::App { head: Box::new(RawTerm::Ident(n)), args }, false))
            }
            _ => {
                let is_unary = match self.peek() {
                    Some(Tok::Local(n)) => matches!(
                        self.lookup(n),
                        Some(Kind::Bound { unary: true } | Kind::Abbr { unary: true, .. })
                    ),
                    _ => false,
                };
                let (f, _) = self.atom()?;
                Ok((RawTerm::App { head: Box::new(f), args }, is_unary))
            }
        }
    }

    /// A chain, read from left to right: `、原子` adds a word to the list so
    /// far, `之原子` applies that word to the whole list and leaves the result
    /// as the only member.
    fn chain(&mut self) -> R<(RawTerm, ChainInfo)> {
        let (first, head_kind) = self.atom()?;
        let mut list = vec![first];
        let mut bare = true;
        let mut seen_poss = false;
        let mut is_single_head_chain = false;
        let mut single_head_unary = true;
        loop {
            if self.at_kw(Ck::Poss) && self.peek2() != Some(&Tok::Kw(Ck::Map)) {
                self.i += 1;
                let first_len = list.len();
                let args = core::mem::take(&mut list);
                let (app, unary) = self.poss_head(args)?;
                if !seen_poss {
                    seen_poss = true;
                    if first_len == 1 {
                        is_single_head_chain = true;
                        single_head_unary = unary;
                    }
                }
                list.push(app);
            } else if self.eat(&Tok::Pause) {
                list.push(self.atom()?.0);
            } else {
                break;
            }
            bare = false;
        }
        match list.pop() {
            Some(t) if list.is_empty() => Ok((
                t,
                ChainInfo {
                    bare,
                    head_kind: if bare { head_kind } else { BareKind::Other },
                    is_single_head_chain,
                    single_head_unary,
                },
            )),
            _ => self.err(
                "E-CLS-TUPLE",
                "words joined by `、` are arguments: `之` and the word applied to them must follow",
            ),
        }
    }

    /// A `chain`, enforcing `序二` #2 (`E-CLS-TRAP`) when immediately after `与`.
    fn chain_arg(&mut self, after_with: bool) -> R<(RawTerm, ChainInfo)> {
        let pos = self.pos();
        let (t, info) = self.chain()?;
        if after_with && !self.notation.is_empty() && info.is_single_head_chain && !info.single_head_unary {
            return Err(ClassicalError {
                code: "E-CLS-TRAP",
                pos,
                msg: String::from(
                    "a single-head `之` chain after `与` must have a known unary head (a unary possessive, a `自甲至乙之映` local, or a 1-arg `函` naming step)",
                ),
            });
        }
        Ok((t, info))
    }

    /// `obj ::= chain ( OP chain )*` (left-associative, single operator; `句二`).
    fn obj(&mut self) -> R<(RawTerm, ChainInfo, bool)> {
        let (mut lhs, info) = self.chain()?;
        let Some(first_op) = self.op_note(self.peek()) else {
            return Ok((lhs, info, false));
        };
        let op_word = first_op.word.clone();
        while let Some(op) = self.op_note(self.peek()) {
            if op.word != op_word {
                return self.err(
                    "E-CLS-MIX",
                    format!("cannot mix operators `{}` and `{}` without grouping via a `之` chain or `令`", op_word, op.word),
                );
            }
            self.i += 1;
            let (rhs, _) = self.chain()?;
            lhs = make_note_app(op, vec![(op.said[0], lhs), (op.said[1], rhs)]);
        }
        Ok((lhs, info, true))
    }

    /// `args ::= ( chain 与 )* last` (for `于` and `以…于…`).
    fn parse_args(&mut self, after_with_start: bool, hyp_open: bool, in_enum: bool) -> R<Vec<RawTerm>> {
        let mut args = Vec::new();
        let mut after_with = after_with_start;
        loop {
            let last = if self.starts_bform() {
                let c = self.bform(hyp_open, in_enum)?;
                if !self.bform_closed(hyp_open) {
                    return self.err("E-CLS-TAIL", "a binding form argument runs to the end of its frame");
                }
                args.push(c);
                true
            } else if self.is_not_prefix() {
                return self.err("E-CLS-TAIL", "a negation sentence cannot be the last argument of `于`; name it or use `非于…`");
            } else {
                let (a, applied) = self.last_term(after_with, hyp_open, in_enum)?;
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
                if self.is_rel_op_or_pred(self.peek()) {
                    return self.err(
                        "E-CLS-TAIL",
                        "a notation sentence cannot be the last argument of `于`",
                    );
                }
                break;
            }
            if self.is_rel_op_or_pred(self.peek()) {
                return self.err(
                    "E-CLS-TAIL",
                    "a notation sentence cannot be the last argument of `于`",
                );
            }
            if !self.eat(&Tok::Kw(Ck::With)) {
                break;
            }
            after_with = true;
        }
        Ok(args)
    }

    /// `yi_args ::= chain ( 与 chain )*` (for `以`).
    fn parse_yi_args(&mut self) -> R<Vec<RawTerm>> {
        let mut args = Vec::new();
        let mut after_with = false;
        loop {
            let (a, _) = self.chain_arg(after_with)?;
            args.push(a);
            if !self.eat(&Tok::Kw(Ck::With)) {
                break;
            }
            after_with = true;
        }
        Ok(args)
    }

    /// `last_term`: `chain | NAME 以 … | word 于 …` (no `REL`/`OP`/`PRED` allowed inside `last`).
    fn last_term(&mut self, after_with: bool, hyp_open: bool, in_enum: bool) -> R<(RawTerm, bool)> {
        self.enter()?;
        let r = self.last_term_(after_with, hyp_open, in_enum);
        self.depth -= 1;
        r
    }

    fn last_term_(&mut self, after_with: bool, hyp_open: bool, in_enum: bool) -> R<(RawTerm, bool)> {
        let (head, info) = self.chain_arg(after_with)?;
        if self.at_kw(Ck::At) {
            if !info.bare {
                return self.err("E-CLS-HEAD", "`于` applies a single word; a `之` chain cannot be the head");
            }
            self.i += 1;
            let args = self.parse_args(false, hyp_open, in_enum)?;
            return Ok((RawTerm::App { head: Box::new(head), args }, true));
        }
        if self.at_kw(Ck::By) {
            if !info.bare {
                return self.err("E-CLS-HEAD", "`以` applies a single registered name; a `之` chain cannot be the head");
            }
            let t = self.role_head_app(info.head_kind, hyp_open, in_enum)?;
            return Ok((t, true));
        }
        Ok((head, false))
    }

    /// `NAME 以 chain (与 chain)* (于 args)?` (`句九`).
    fn role_head_app(&mut self, head_kind: BareKind, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        let name = match head_kind {
            BareKind::Global(n) => n,
            BareKind::Local => {
                return self.err("E-CLS-ROLE", "a local name cannot use `以`; use `于`");
            }
            BareKind::Other => {
                return self.err("E-CLS-HEAD", "`以` applies an unranked registered name; ranked references use `于`");
            }
        };
        let Some(note) = self.notation.head_role(&name) else {
            return self.err("E-CLS-NOTATION", format!("`{}` has no role notation (`以…`) in this table", name));
        };
        self.expect_kw(Ck::By)?;
        let yi_args = self.parse_yi_args()?;
        let yu_args = if self.eat(&Tok::Kw(Ck::At)) {
            self.parse_args(false, hyp_open, in_enum)?
        } else {
            Vec::new()
        };
        if note.open {
            if yi_args.len() != note.yi.len() {
                return self.err(
                    "E-CLS-ROLE",
                    format!("`{}` expects {} argument(s) after `以`, found {}", name, note.yi.len(), yi_args.len()),
                );
            }
            let mut args = yi_args;
            args.extend(yu_args);
            Ok(RawTerm::App { head: Box::new(RawTerm::Ident(note.item.clone())), args })
        } else {
            if yi_args.len() != note.yi.len() || yu_args.len() != note.yu.len() {
                return self.err(
                    "E-CLS-ROLE",
                    format!(
                        "`{}` expects {} argument(s) after `以` and {} after `于`, found {} and {}",
                        name,
                        note.yi.len(),
                        note.yu.len(),
                        yi_args.len(),
                        yu_args.len()
                    ),
                );
            }
            let mut said = Vec::with_capacity(yi_args.len() + yu_args.len());
            for (idx, a) in note.yi.iter().copied().zip(yi_args) {
                said.push((idx, a));
            }
            for (idx, a) in note.yu.iter().copied().zip(yu_args) {
                said.push((idx, a));
            }
            Ok(make_note_app(note, said))
        }
    }

    /// `robj ::= obj | NAME 以 … | word 于 … | bform` (`句三`).
    fn robj(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        if self.starts_bform() {
            let t = self.bform(hyp_open, in_enum)?;
            if !self.bform_closed(hyp_open) {
                return self.err("E-CLS-TAIL", "a binding form on the right of a relation runs to the end of its frame");
            }
            return Ok(t);
        }
        if self.is_not_prefix() {
            return self.err("E-CLS-TAIL", "a negation cannot stand directly on the right of a relation");
        }
        let (rhs, info, has_op) = self.obj()?;
        if self.at_kw(Ck::At) {
            if has_op || !info.bare {
                return self.err("E-CLS-HEAD", "`于` applies a single word; a chain or operator expression cannot be the head");
            }
            self.i += 1;
            let args = self.parse_args(false, hyp_open, in_enum)?;
            if self.is_rel_op_or_pred(self.peek()) {
                return self.err("E-CLS-TAIL", "a notation sentence cannot follow an application here");
            }
            return Ok(RawTerm::App { head: Box::new(rhs), args });
        }
        if self.at_kw(Ck::By) {
            if has_op || !info.bare {
                return self.err("E-CLS-HEAD", "`以` applies a single registered name; a chain or operator expression cannot be the head");
            }
            let t = self.role_head_app(info.head_kind, hyp_open, in_enum)?;
            if self.is_rel_op_or_pred(self.peek()) {
                return self.err("E-CLS-TAIL", "a notation sentence cannot follow a role application here");
            }
            return Ok(t);
        }
        if self.rel_note(self.peek()).is_some() {
            return self.err("E-CLS-MIX", "relations do not chain (`甲同乙同丙` is refused)");
        }
        Ok(rhs)
    }

    /// `simple ::= obj REL robj | obj PRED … | term` (`句三`).
    fn simple(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        self.enter()?;
        let r = self.simple_(hyp_open, in_enum);
        self.depth -= 1;
        r
    }

    fn simple_(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        let (lhs, info, has_op) = self.obj()?;
        if self.at_kw(Ck::At) {
            if has_op || !info.bare {
                return self.err("E-CLS-HEAD", "`于` applies a single word; a `之` chain or operator expression cannot be the head");
            }
            self.i += 1;
            let args = self.parse_args(false, hyp_open, in_enum)?;
            if self.is_rel_op_or_pred(self.peek()) {
                return self.err("E-CLS-TAIL", "a notation sentence cannot follow a `头于…` application (`E-CLS-TAIL`)");
            }
            return Ok(RawTerm::App { head: Box::new(lhs), args });
        }
        if self.at_kw(Ck::By) {
            if has_op || !info.bare {
                return self.err("E-CLS-HEAD", "`以` applies a single registered name; a `之` chain or operator expression cannot be the head");
            }
            let t = self.role_head_app(info.head_kind, hyp_open, in_enum)?;
            if self.is_rel_op_or_pred(self.peek()) {
                return self.err("E-CLS-TAIL", "a notation sentence cannot follow a `头以…` application (`E-CLS-TAIL`)");
            }
            return Ok(t);
        }
        if let Some(rel) = self.rel_note(self.peek()) {
            self.i += 1;
            let rhs = self.robj(hyp_open, in_enum)?;
            return Ok(make_note_app(rel, vec![(rel.said[0], lhs), (rel.said[1], rhs)]));
        }
        if let Some(pred) = self.pred_note(self.peek()) {
            self.i += 1;
            let yi_args = if self.eat(&Tok::Kw(Ck::By)) {
                self.parse_yi_args()?
            } else {
                Vec::new()
            };
            let yu_args = if self.eat(&Tok::Kw(Ck::At)) {
                self.parse_args(false, hyp_open, in_enum)?
            } else {
                Vec::new()
            };
            if yi_args.len() != pred.yi.len() || yu_args.len() != pred.yu.len() {
                return self.err(
                    "E-CLS-ROLE",
                    format!(
                        "`{}` expects {} argument(s) after `以` and {} after `于`, found {} and {}",
                        pred.word,
                        pred.yi.len(),
                        pred.yu.len(),
                        yi_args.len(),
                        yu_args.len()
                    ),
                );
            }
            let subj = pred.subject.expect("subject role");
            let mut said = Vec::with_capacity(1 + yi_args.len() + yu_args.len());
            said.push((subj, lhs));
            for (idx, a) in pred.yi.iter().copied().zip(yi_args) {
                said.push((idx, a));
            }
            for (idx, a) in pred.yu.iter().copied().zip(yu_args) {
                said.push((idx, a));
            }
            if self.is_rel_op_or_pred(self.peek()) {
                return self.err("E-CLS-TAIL", "a notation sentence cannot follow a predicate sentence");
            }
            return Ok(make_note_app(pred, said));
        }
        Ok(lhs)
    }

    // ------------------------------------------------------------ Layer-2 connectives & quantifiers

    /// `exists ::= 有 LOCAL ( 、 LOCAL )* 属 clause 使 concl` (`句七`).
    fn exists(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        let Some(Tok::Global(w)) = self.peek() else {
            return self.err("E-CLS-SYNTAX", "expected `有`");
        };
        let w = w.clone();
        let Some(ex_note) = self.notation.is_exists_word(&w) else {
            return self.err("E-CLS-NOTATION", format!("`{}` is not bound to the existential slot in this table", w));
        };
        let ex_item = ex_note.item.clone();
        self.i += 1;
        let mut names = Vec::new();
        loop {
            let n = self.fresh_local()?;
            if names.contains(&n) {
                self.i -= 1;
                return self.err("E-CLS-SHADOW", format!("`{}` is bound twice in one `有` group", n));
            }
            names.push(n);
            if !self.eat(&Tok::Pause) {
                break;
            }
        }
        self.expect_kw(Ck::Of)?;
        let dom = self.clause(false, in_enum)?;
        self.expect_kw(Ck::Such)?;
        let unary = is_unary_arrow(&dom);
        let base = self.scope.len();
        for n in &names {
            self.scope.push((n.clone(), Kind::Bound { unary }));
        }
        // `使` closes the existential's type slot; inside the body `hyp_open` is always false (`句六`).
        let _ = hyp_open;
        let body = self.clause(false, in_enum)?;
        self.scope.truncate(base);
        Ok(names.into_iter().rev().fold(body, |acc, name| RawTerm::App {
            head: Box::new(RawTerm::Ident(ex_item.clone())),
            args: vec![
                dom.clone(),
                RawTerm::Fun { binders: vec![RawBinder { name, ty: dom.clone() }], body: Box::new(acc) },
            ],
        }))
    }

    /// `bform ::= (凡|函|若|置|令)-clause | exists` (`句一`).
    fn bform(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        if self.is_exists_prefix() {
            self.exists(hyp_open, in_enum)
        } else {
            self.clause(hyp_open, in_enum)
        }
    }

    /// `neg ::= 非 neg | simple` (`句四`).
    fn neg(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        self.enter()?;
        let r = self.neg_(hyp_open, in_enum);
        self.depth -= 1;
        r
    }

    fn neg_(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        if self.is_not_prefix() {
            let Some(Tok::Global(w)) = self.peek() else { unreachable!() };
            let w = w.clone();
            let Some(not_note) = self.notation.is_not_word(&w) else {
                return self.err("E-CLS-NOTATION", format!("`{}` is not bound to the negation slot in this table", w));
            };
            let not_item = not_note.item.clone();
            self.i += 1;
            let inner = self.neg(hyp_open, in_enum)?;
            return Ok(RawTerm::App { head: Box::new(RawTerm::Ident(not_item)), args: vec![inner] });
        }
        self.simple(hyp_open, in_enum)
    }

    /// `flat ::= neg ( 且 crest | 或 drest )? | 非+ bform | exists` (`句四`, `句五`).
    fn flat(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        self.enter()?;
        let r = self.flat_(hyp_open, in_enum);
        self.depth -= 1;
        r
    }

    fn flat_(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        if self.is_exists_prefix() {
            let t = self.exists(hyp_open, in_enum)?;
            if !self.bform_closed(hyp_open) {
                return self.err("E-CLS-CLOSE", "an existential `有…使…` runs to the end of its frame");
            }
            return Ok(t);
        }
        // Count leading `非` prefixes so `非+ bform` runs to frame end.
        let mut not_items: Vec<String> = Vec::new();
        while self.is_not_prefix() {
            let Some(Tok::Global(w)) = self.peek() else { unreachable!() };
            let w = w.clone();
            let Some(not_note) = self.notation.is_not_word(&w) else {
                return self.err("E-CLS-NOTATION", format!("`{}` is not bound to the negation slot in this table", w));
            };
            not_items.push(not_note.item.clone());
            self.i += 1;
        }
        let wrap_nots = |mut t: RawTerm, nots: Vec<String>| -> RawTerm {
            for item in nots.into_iter().rev() {
                t = RawTerm::App { head: Box::new(RawTerm::Ident(item)), args: vec![t] };
            }
            t
        };
        if !not_items.is_empty() && self.starts_bform() {
            let b = self.bform(hyp_open, in_enum)?;
            if !self.bform_closed(hyp_open) {
                return self.err("E-CLS-CLOSE", "a negated binding form runs to the end of its frame");
            }
            return Ok(wrap_nots(b, not_items));
        }
        let first = wrap_nots(self.simple(hyp_open, in_enum)?, not_items);
        if self.at_kw(Ck::And) && !hyp_open {
            let Some(and_note) = self.notation.slot(NoteClass::And) else {
                return self.err("E-CLS-NOTATION", "`且` as a conjunction requires a binding for the `且` slot in the notation table");
            };
            let and_item = and_note.item.clone();
            let mut parts = vec![first];
            while self.eat(&Tok::Kw(Ck::And)) {
                if let Some(t) = self.conn_tail(hyp_open, in_enum)? {
                    parts.push(t);
                    break;
                }
                parts.push(self.neg(hyp_open, in_enum)?);
            }
            if self.at_kw(Ck::Or) {
                return self.err("E-CLS-MIX", "cannot mix `且` and `或` in the same frame");
            }
            return Ok(fold_binary_right(&and_item, parts));
        }
        if self.at_kw(Ck::Or) {
            let Some(or_note) = self.notation.slot(NoteClass::Or) else {
                return self.err("E-CLS-NOTATION", "`或` requires a binding for the `或` slot in the notation table");
            };
            let or_item = or_note.item.clone();
            let mut parts = vec![first];
            while self.eat(&Tok::Kw(Ck::Or)) {
                if let Some(t) = self.conn_tail(hyp_open, in_enum)? {
                    parts.push(t);
                    break;
                }
                parts.push(self.neg(hyp_open, in_enum)?);
            }
            if self.at_kw(Ck::And) && !hyp_open {
                return self.err("E-CLS-MIX", "cannot mix `或` and `且` in the same frame");
            }
            return Ok(fold_binary_right(&or_item, parts));
        }
        Ok(first)
    }

    /// If the next operand after `且`/`或` is `非* bform`, consume it (it must be last!).
    fn conn_tail(&mut self, hyp_open: bool, in_enum: bool) -> R<Option<RawTerm>> {
        let save = self.i;
        let mut not_items: Vec<String> = Vec::new();
        while self.is_not_prefix() {
            let Some(Tok::Global(w)) = self.peek() else { unreachable!() };
            let w = w.clone();
            let Some(not_note) = self.notation.is_not_word(&w) else {
                return self.err("E-CLS-NOTATION", format!("`{}` is not bound to the negation slot in this table", w));
            };
            not_items.push(not_note.item.clone());
            self.i += 1;
        }
        if self.starts_bform() {
            let mut b = self.bform(hyp_open, in_enum)?;
            if !self.bform_closed(hyp_open) {
                return self.err("E-CLS-CLOSE", "a binding form at the end of a conjunction/disjunction runs to the end of its frame");
            }
            for item in not_items.into_iter().rev() {
                b = RawTerm::App { head: Box::new(RawTerm::Ident(item)), args: vec![b] };
            }
            return Ok(Some(b));
        }
        self.i = save;
        Ok(None)
    }

    /// `concl ::= flat | enum` (`句八`).
    fn concl(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        if let Some(Tok::Ord(n)) = self.peek() {
            let first = *n;
            if in_enum {
                return self.err("E-CLS-ORDINAL", "enumerated conclusions (`一曰…；二曰…`) allow only one level");
            }
            if first != 1 {
                return self.err("E-CLS-ORDINAL", format!("an enumeration must start with `一曰`, found `{}曰`", numeral(first).unwrap_or_default()));
            }
            let Some(and_note) = self.notation.slot(NoteClass::And) else {
                return self.err("E-CLS-NOTATION", "an enumeration (`一曰…；二曰…`) requires a binding for the `且` slot in the notation table");
            };
            let and_item = and_note.item.clone();
            self.i += 1;
            let mut branches = vec![self.clause(false, true)?];
            let mut expected = 2u32;
            while self.peek() == Some(&Tok::Semi) {
                if let Some(Tok::Ord(m)) = self.peek2() {
                    let m = *m;
                    if m != expected {
                        return self.err(
                            "E-CLS-ORDINAL",
                            format!(
                                "expected `{}曰`, found `{}曰`",
                                numeral(expected).unwrap_or_default(),
                                numeral(m).unwrap_or_default()
                            ),
                        );
                    }
                    self.i += 2;
                    branches.push(self.clause(false, true)?);
                    expected += 1;
                } else {
                    break;
                }
            }
            if branches.len() < 2 {
                return self.err("E-CLS-ORDINAL", "an enumeration must have at least two branches (`一曰…；二曰…`)");
            }
            return Ok(fold_binary_right(&and_item, branches));
        }
        self.flat(hyp_open, in_enum)
    }

    // ------------------------------------------------------------ clauses

    fn is_compound_span(&self, start: usize, end: usize) -> bool {
        self.toks[start..end]
            .iter()
            .any(|t| matches!(t.tok, Tok::Comma | Tok::Semi | Tok::Kw(Ck::Such) | Tok::Ord(_)))
    }

    /// A clause in a slot that a stop closes, and whether it holds a `，`, `；`,
    /// `使`, or ordinal `曰` of its own (`句六`).
    fn slot(&mut self, hyp_open: bool, in_enum: bool) -> R<(RawTerm, bool)> {
        let start = self.i;
        let t = self.clause(hyp_open, in_enum)?;
        let compound = self.is_compound_span(start, self.i);
        Ok((t, compound))
    }

    /// The stop after such a slot: `，`, or `；` when the slot is compound.
    fn close(&mut self, compound: bool) -> R<()> {
        let want = if compound { Tok::Semi } else { Tok::Comma };
        if self.eat(&want) {
            return Ok(());
        }
        self.err(
            "E-CLS-CLOSE",
            format!(
                "a slot is closed by `，`, or by `；` when it holds `，`, `；`, `使` or an ordinal `曰`: expected {}, found {}",
                show(Some(&want)),
                show(self.peek())
            ),
        )
    }

    /// `名、名属句，` repeated while a new local name follows.
    fn groups(&mut self) -> R<Vec<(String, RawTerm)>> {
        let mut out: Vec<(String, RawTerm)> = Vec::new();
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
            let (ty, compound) = self.slot(false, false)?;
            self.close(compound)?;
            let unary = is_unary_arrow(&ty);
            for n in names {
                self.scope.push((n.clone(), Kind::Bound { unary }));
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
        let t = self.clause(false, false)?;
        self.expect(Tok::Semi)?;
        let unary = is_unary_fun(&t);
        self.scope.push((name, Kind::Abbr { term: t, unary }));
        Ok(())
    }

    /// A clause: binding items, then one conclusion. Its names end with it.
    fn clause(&mut self, hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        self.enter()?;
        let base = self.scope.len();
        let r = self.clause_(hyp_open, in_enum);
        self.scope.truncate(base);
        self.depth -= 1;
        r
    }

    fn clause_(&mut self, mut hyp_open: bool, in_enum: bool) -> R<RawTerm> {
        let mut items: Vec<Item> = Vec::new();
        let mut need_then = false;
        loop {
            match self.peek() {
                Some(Tok::Kw(k @ (Ck::Forall | Ck::Fun))) => {
                    self.i += 1;
                    for (n, ty) in self.groups()? {
                        items.push(if *k == Ck::Fun { Item::Lam(n, ty) } else { Item::Pi(n, ty) });
                    }
                    hyp_open = false;
                    need_then = false;
                }
                Some(Tok::Kw(Ck::If)) => {
                    self.i += 1;
                    loop {
                        let (h, compound) = self.slot(true, in_enum)?;
                        items.push(Item::Hyp(h));
                        if compound {
                            self.close(true)?;
                            hyp_open = false;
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
                    let ty = self.clause(false, false)?;
                    self.expect_kw(Ck::As)?;
                    let (val, compound) = self.slot(false, false)?;
                    self.close(compound)?;
                    let unary = is_unary_arrow(&ty);
                    self.scope.push((name.clone(), Kind::Bound { unary }));
                    items.push(Item::Let(name, ty, val));
                    hyp_open = false;
                    need_then = false;
                }
                Some(Tok::Kw(Ck::Abbr)) => {
                    self.abbr()?;
                    hyp_open = false;
                }
                _ => break,
            }
        }
        let concl = if self.at_kw(Ck::Then) {
            if !need_then {
                return self.err("E-CLS-THEN", "`则` introduces a conclusion only after `若`");
            }
            self.i += 1;
            self.clause(hyp_open, in_enum)?
        } else {
            if need_then {
                return self.err(
                    "E-CLS-THEN",
                    format!("after `若` the conclusion is introduced by `则`, found {}", show(self.peek())),
                );
            }
            self.concl(hyp_open, in_enum)?
        };
        Ok(fold(items, concl))
    }

    // ------------------------------------------------------------ items

    fn item(&mut self) -> R<RawItem> {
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
                        params.push(RawBinder { name, ty });
                    }
                } else if self.at_kw(Ck::Abbr) {
                    self.abbr()?;
                } else {
                    break;
                }
            }
            self.expect_kw(Ck::Of)?;
        }
        let ty = self.clause(false, false)?;
        self.expect(Tok::Stop)?;
        let mut ctors = Vec::new();
        let mut rec_name = None;
        if kind == SigKind::Ind {
            while self.eat(&Tok::Kw(Ck::Ctor)) {
                self.used.clear();
                let c = self.decl_name()?;
                self.expect(Tok::Comma)?;
                self.expect_kw(Ck::Of)?;
                let t = self.clause(false, false)?;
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
        Ok(RawItem { kind, name, univs, params, ty, ctors, rec_name })
    }
}

/// Read one item's pre-completion signature from Layer-2 classical text.
/// Fail closed under rule A1 via [`crate::readings::raw_readings`].
pub fn parse_raw_signature(src: &str, lexicon: &Lexicon) -> Result<RawItem, ClassicalError> {
    let item = parse_raw_signature_deterministic(src, lexicon)?;
    let r = crate::readings::raw_readings(src, lexicon)?;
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

/// The deterministic Layer-2 reader alone (for gate comparisons).
pub fn parse_raw_signature_deterministic(src: &str, lexicon: &Lexicon) -> Result<RawItem, ClassicalError> {
    let toks = lex(src, lexicon)?;
    let mut p = P {
        toks: &toks,
        notation: lexicon.notation(),
        i: 0,
        end: src.len(),
        scope: Vec::new(),
        used: BTreeSet::new(),
        depth: 0,
    };
    p.item()
}

/// Read one item's signature from classical text (plain Layer-1 or Layer-2
/// forms with no omitted arguments).
pub fn parse_signature(src: &str, lexicon: &Lexicon) -> Result<ClassicalItem, ClassicalError> {
    parse_raw_signature(src, lexicon)?.into_plain()
}

/// The deterministic reader alone, lowered to [`ClassicalItem`].
pub fn parse_signature_deterministic(src: &str, lexicon: &Lexicon) -> Result<ClassicalItem, ClassicalError> {
    parse_raw_signature_deterministic(src, lexicon)?.into_plain()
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
