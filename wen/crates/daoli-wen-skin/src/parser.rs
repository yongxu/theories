//! Skin-aware parser: tokens → [`UnitAst`]s and [`Term`]s.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use daoli_wen_ti::{Reach, Role};

use crate::ast::{Arm, Binder, BodyKind, CtorAst, DeclAst, DualName, LevelAst, Term, UnitAst, WallTag};
use crate::error::SkinError;
use crate::keywords::{is_kw, Kw, Skin};
use crate::lexer::{tokenize, Token, TokenKind};
use crate::MAX_PARSE_DEPTH;

/// Largest numeric level literal accepted (levels stay far below the law's depth cap).
const MAX_LEVEL_LIT: u32 = 128;

type R<T> = Result<T, SkinError>;

/// Half-open UTF-8 byte ranges in the original `.wenz` input. These describe
/// surface syntax only. They carry no claim about which assumptions were used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclSpans {
    /// Entire declaration, including its parentheses.
    pub decl: Range<usize>,
    /// Declared name, including both spellings when written as a pair.
    pub name: Range<usize>,
    /// One name per [`DeclAst::params`] entry. Excludes nested binders and fields.
    pub params: Vec<Range<usize>>,
    /// Written type after the declaration's colon.
    pub ty: Range<usize>,
    /// Written term after `:=`, absent for inductives and posited declarations.
    pub value: Option<Range<usize>>,
}

struct P<'a> {
    toks: &'a [Token],
    i: usize,
    skin: Skin,
    depth: u32,
}

impl<'a> P<'a> {
    fn pos(&self) -> usize {
        self.toks
            .get(self.i)
            .or_else(|| self.toks.last())
            .map_or(0, |t| t.pos)
    }

    /// A successfully parsed name, term or declaration always ends in an
    /// unescaped atom or ')'. The next token's offset would include trivia.
    fn span_from(&self, start: usize) -> Range<usize> {
        let last = &self.toks[self.i - 1];
        let width = match &last.kind {
            TokenKind::Atom(s) => s.len(),
            TokenKind::RParen => 1,
            _ => unreachable!("name, term or declaration terminator"),
        };
        start..last.pos + width
    }

    fn err<X>(&self, msg: impl Into<String>) -> R<X> {
        Err(SkinError::Parse { pos: self.pos(), msg: msg.into() })
    }

    fn peek(&self) -> Option<&'a TokenKind> {
        self.toks.get(self.i).map(|t| &t.kind)
    }

    fn peek2(&self) -> Option<&'a TokenKind> {
        self.toks.get(self.i + 1).map(|t| &t.kind)
    }

    fn at(&self, k: &TokenKind) -> bool {
        self.peek() == Some(k)
    }

    fn bump(&mut self) -> R<&'a TokenKind> {
        match self.toks.get(self.i) {
            Some(t) => {
                self.i += 1;
                Ok(&t.kind)
            }
            None => self.err("unexpected end of input"),
        }
    }

    fn expect(&mut self, k: TokenKind, what: &str) -> R<()> {
        let got = self.bump()?;
        if *got == k {
            Ok(())
        } else {
            self.i -= 1;
            self.err(format!("expected {}, found {:?}", what, got))
        }
    }

    fn atom(&mut self) -> R<&'a str> {
        match self.bump()? {
            TokenKind::Atom(s) => Ok(s.as_str()),
            other => {
                self.i -= 1;
                self.err(format!("expected a name, found {:?}", other))
            }
        }
    }

    fn string(&mut self) -> R<String> {
        match self.bump()? {
            TokenKind::Str(s) => Ok(s.clone()),
            other => {
                self.i -= 1;
                self.err(format!("expected a string, found {:?}", other))
            }
        }
    }

    fn atom_is(&self, k: Kw) -> bool {
        matches!(self.peek(), Some(TokenKind::Atom(s)) if is_kw(s, k, self.skin))
    }

    /// `(` followed by keyword `k`.
    fn paren_kw(&self, k: Kw) -> bool {
        self.at(&TokenKind::LParen) && matches!(self.peek2(), Some(TokenKind::Atom(s)) if is_kw(s, k, self.skin))
    }

    fn enter(&mut self) -> R<()> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            return self.err("nesting deeper than the skin's depth bound");
        }
        Ok(())
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    /// `primary|secondary` in the current skin (or a single atom for both).
    fn dual(&mut self) -> R<DualName> {
        let first = String::from(self.atom()?);
        let second = if self.at(&TokenKind::Bar) {
            self.bump()?;
            String::from(self.atom()?)
        } else {
            first.clone()
        };
        Ok(match self.skin {
            Skin::Zh => DualName::new(first, second),
            Skin::En => DualName::new(second, first),
        })
    }

    // ------------------------------------------------------------ levels

    fn level(&mut self) -> R<LevelAst> {
        self.enter()?;
        let r = self.level_();
        self.leave();
        r
    }

    fn level_(&mut self) -> R<LevelAst> {
        match self.bump()? {
            TokenKind::Atom(s) => {
                if is_kw(s, Kw::LZero, self.skin) {
                    return Ok(LevelAst::Zero);
                }
                if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
                    let n: u32 = match s.parse() {
                        Ok(n) if n <= MAX_LEVEL_LIT => n,
                        _ => {
                            self.i -= 1;
                            return self.err(format!("level literal `{}` too large", s));
                        }
                    };
                    return Ok(if n == 0 { LevelAst::Zero } else { LevelAst::Lit(n) });
                }
                Ok(LevelAst::Param(s.clone()))
            }
            TokenKind::LParen => {
                let op = self.atom()?;
                let l = if is_kw(op, Kw::LSucc, self.skin) {
                    LevelAst::Succ(Box::new(self.level()?))
                } else if is_kw(op, Kw::LMax, self.skin) {
                    let a = self.level()?;
                    LevelAst::Max(Box::new(a), Box::new(self.level()?))
                } else if is_kw(op, Kw::LIMax, self.skin) {
                    let a = self.level()?;
                    LevelAst::IMax(Box::new(a), Box::new(self.level()?))
                } else {
                    self.i -= 1;
                    return self.err(format!("unknown level operator `{}`", op));
                };
                self.expect(TokenKind::RParen, "`)` after a level")?;
                Ok(l)
            }
            other => {
                self.i -= 1;
                self.err(format!("expected a level, found {:?}", other))
            }
        }
    }

    // ------------------------------------------------------------ terms

    fn binders(&mut self, mut names: Option<&mut Vec<Range<usize>>>) -> R<Vec<Binder>> {
        self.expect(TokenKind::LParen, "`(` before binders")?;
        let mut v = Vec::new();
        while !self.at(&TokenKind::RParen) {
            self.expect(TokenKind::LBracket, "`[`")?;
            let start = self.pos();
            let name = String::from(self.atom()?);
            if let Some(names) = &mut names {
                names.push(start..start + name.len());
            }
            self.expect(TokenKind::Colon, "`:` in a binder")?;
            let ty = self.term()?;
            self.expect(TokenKind::RBracket, "`]` after a binder")?;
            v.push(Binder { name, ty });
        }
        self.bump()?;
        Ok(v)
    }

    fn term(&mut self) -> R<Term> {
        self.enter()?;
        let r = self.term_();
        self.leave();
        r
    }

    fn term_(&mut self) -> R<Term> {
        match self.bump()? {
            TokenKind::Atom(s) => Ok(if is_kw(s, Kw::Prop, self.skin) {
                Term::Prop
            } else {
                Term::Ident(s.clone())
            }),
            TokenKind::LParen => {
                let t = self.paren_term()?;
                self.expect(TokenKind::RParen, "`)` closing a term")?;
                Ok(t)
            }
            other => {
                self.i -= 1;
                self.err(format!("expected a term, found {:?}", other))
            }
        }
    }

    fn paren_term(&mut self) -> R<Term> {
        if self.at(&TokenKind::At) {
            self.bump()?;
            let name = String::from(self.atom()?);
            let mut levels = Vec::new();
            while !self.at(&TokenKind::RParen) {
                levels.push(self.level()?);
            }
            return Ok(Term::Inst { name, levels });
        }
        let sk = self.skin;
        if let Some(TokenKind::Atom(s)) = self.peek() {
            let s: &str = s;
            if is_kw(s, Kw::Type, sk) {
                self.bump()?;
                return Ok(Term::Type(self.level()?));
            }
            if is_kw(s, Kw::Sort, sk) {
                self.bump()?;
                return Ok(Term::Sort(self.level()?));
            }
            if is_kw(s, Kw::Arrow, sk) {
                self.bump()?;
                let mut items = Vec::new();
                while !self.at(&TokenKind::RParen) {
                    items.push(self.term()?);
                }
                let Some(cod) = items.pop().filter(|_| !items.is_empty()) else {
                    return self.err("an arrow needs at least two terms");
                };
                return Ok(Term::Arrow { doms: items, cod: Box::new(cod) });
            }
            if is_kw(s, Kw::Forall, sk) || is_kw(s, Kw::Fun, sk) {
                let pi = is_kw(s, Kw::Forall, sk);
                self.bump()?;
                let binders = self.binders(None)?;
                if binders.is_empty() {
                    return self.err("a binder form needs at least one binder");
                }
                let body = Box::new(self.term()?);
                return Ok(if pi { Term::Forall { binders, body } } else { Term::Fun { binders, body } });
            }
            if is_kw(s, Kw::Let, sk) {
                self.bump()?;
                self.expect(TokenKind::LBracket, "`[` in a let")?;
                let name = String::from(self.atom()?);
                self.expect(TokenKind::Colon, "`:` in a let")?;
                let ty = Box::new(self.term()?);
                self.expect(TokenKind::Assign, "`:=` in a let")?;
                let val = Box::new(self.term()?);
                self.expect(TokenKind::RBracket, "`]` in a let")?;
                let body = Box::new(self.term()?);
                return Ok(Term::Let { name, ty, val, body });
            }
            if is_kw(s, Kw::Fix, sk) {
                self.bump()?;
                self.expect(TokenKind::LBracket, "`[` in a fixpoint")?;
                let name = String::from(self.atom()?);
                self.expect(TokenKind::Colon, "`:` in a fixpoint")?;
                let ty = Box::new(self.term()?);
                self.expect(TokenKind::RBracket, "`]` in a fixpoint")?;
                let body = Box::new(self.term()?);
                return Ok(Term::Fix { name, ty, body });
            }
            if is_kw(s, Kw::Match, sk) {
                self.bump()?;
                let scrutinee = Box::new(self.term()?);
                self.expect(TokenKind::Colon, "`:` before the motive")?;
                let motive = Box::new(self.term()?);
                let mut arms = Vec::new();
                while !self.at(&TokenKind::RParen) {
                    self.expect(TokenKind::LBracket, "`[` opening an arm")?;
                    let ctor = String::from(self.atom()?);
                    self.expect(TokenKind::LParen, "`(` before arm binders")?;
                    let mut binders = Vec::new();
                    while !self.at(&TokenKind::RParen) {
                        binders.push(String::from(self.atom()?));
                    }
                    self.bump()?;
                    match self.atom()? {
                        "=>" => {}
                        _ => {
                            self.i -= 1;
                            return self.err("expected `=>` in an arm");
                        }
                    }
                    let body = self.term()?;
                    self.expect(TokenKind::RBracket, "`]` closing an arm")?;
                    arms.push(Arm { ctor, binders, body });
                }
                return Ok(Term::Match { scrutinee, motive, arms });
            }
        }
        let head = self.term()?;
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) {
            args.push(self.term()?);
        }
        Ok(if args.is_empty() { head } else { Term::App { head: Box::new(head), args } })
    }

    // ------------------------------------------------------------ declarations

    fn decl(&mut self, spans: Option<&mut Vec<DeclSpans>>) -> R<DeclAst> {
        let start = self.pos();
        self.expect(TokenKind::LParen, "`(` opening a declaration")?;
        let sk = self.skin;
        let w = self.atom()?;
        let reach = if is_kw(w, Kw::Out, sk) {
            Reach::Out
        } else if is_kw(w, Kw::In, sk) {
            Reach::In
        } else {
            self.i -= 1;
            return self.err(format!("expected a reach keyword, found `{}`", w));
        };
        let w = self.atom()?;
        let role = if is_kw(w, Kw::Ti, sk) {
            Role::Ti
        } else if is_kw(w, Kw::Yong, sk) {
            Role::Yong
        } else if is_kw(w, Kw::Lv, sk) {
            Role::Lv
        } else {
            self.i -= 1;
            return self.err(format!("expected a role keyword, found `{}`", w));
        };
        let w = self.atom()?;
        let body = if is_kw(w, Kw::Shown, sk) {
            BodyKind::Shown
        } else if is_kw(w, Kw::Hidden, sk) {
            BodyKind::Hidden
        } else if is_kw(w, Kw::Posited, sk) {
            BodyKind::Posited
        } else {
            self.i -= 1;
            return self.err(format!("expected a body keyword, found `{}`", w));
        };
        let name_start = self.pos();
        let name = self.dual()?;
        let name_span = self.span_from(name_start);
        let rec_name = if role == Role::Ti && body != BodyKind::Posited && matches!(self.peek(), Some(TokenKind::Atom(_)))
        {
            Some(self.dual()?)
        } else {
            None
        };
        let mut univs = Vec::new();
        if self.at(&TokenKind::LBracket) {
            self.bump()?;
            while !self.at(&TokenKind::RBracket) {
                univs.push(String::from(self.atom()?));
            }
            self.bump()?;
        }
        self.expect(TokenKind::LParen, "`(` before walls")?;
        let mut walls = Vec::new();
        while !self.at(&TokenKind::RParen) {
            let w = self.atom()?;
            let tag = [
                (Kw::WallLi, WallTag::Li),
                (Kw::WallYan, WallTag::Yan),
                (Kw::WallYuan, WallTag::Yuan),
                (Kw::WallWen, WallTag::Wen),
                (Kw::WallYun, WallTag::Yun),
                (Kw::WallGui, WallTag::Gui),
            ]
            .iter()
            .find(|(k, _)| is_kw(w, *k, sk))
            .map(|(_, t)| *t);
            match tag {
                Some(t) => walls.push(t),
                None => {
                    self.i -= 1;
                    return self.err(format!("unknown wall `{}`", w));
                }
            }
        }
        self.bump()?;
        let mut param_names = Vec::new();
        let params = self.binders(spans.as_ref().map(|_| &mut param_names))?;
        self.expect(TokenKind::Colon, "`:` before the type")?;
        let ty_start = self.pos();
        let ty = self.term()?;
        let ty_span = self.span_from(ty_start);
        let mut ctors = Vec::new();
        let mut value = None;
        let mut value_span = None;
        if rec_name.is_some() {
            while self.paren_kw(Kw::Ctor) {
                self.bump()?;
                self.bump()?;
                let name = self.dual()?;
                let fields = self.binders(None)?;
                self.expect(TokenKind::Colon, "`:` before a constructor's type")?;
                let ret = self.term()?;
                self.expect(TokenKind::RParen, "`)` closing a constructor")?;
                ctors.push(CtorAst { name, fields, ret });
            }
        } else if body != BodyKind::Posited {
            self.expect(TokenKind::Assign, "`:=` before the body")?;
            let value_start = self.pos();
            value = Some(self.term()?);
            value_span = Some(self.span_from(value_start));
        }
        self.expect(TokenKind::RParen, "`)` closing a declaration")?;
        if let Some(spans) = spans {
            spans.push(DeclSpans {
                decl: self.span_from(start),
                name: name_span,
                params: param_names,
                ty: ty_span,
                value: value_span,
            });
        }
        Ok(DeclAst { reach, role, body, name, rec_name, univs, walls, params, ty, ctors, value })
    }

    fn unit(&mut self, mut spans: Option<&mut Vec<DeclSpans>>) -> R<UnitAst> {
        self.expect(TokenKind::LParen, "`(` opening a unit")?;
        if !self.atom_is(Kw::Zi) {
            return self.err("a top-level form must be a unit (子 / zi)");
        }
        self.bump()?;
        let id = String::from(self.atom()?);
        let (mut zh_label, mut en_label) = (id.clone(), id.clone());
        if self.at(&TokenKind::Bar) {
            self.bump()?;
            let first = self.string()?;
            self.expect(TokenKind::Bar, "`|` between unit labels")?;
            let second = self.string()?;
            (zh_label, en_label) = match self.skin {
                Skin::Zh => (first, second),
                Skin::En => (second, first),
            };
        }
        let mut stratum = None;
        if self.paren_kw(Kw::Stratum) {
            self.bump()?;
            self.bump()?;
            let s = self.atom()?;
            match s.parse::<u16>() {
                Ok(n) if s.bytes().all(|b| b.is_ascii_digit()) => stratum = Some(n),
                _ => {
                    self.i -= 1;
                    return self.err(format!("bad stratum `{}`", s));
                }
            }
            self.expect(TokenKind::RParen, "`)` after the stratum")?;
        }
        let mut decls = Vec::new();
        while !self.at(&TokenKind::RParen) {
            if self.peek().is_none() {
                return self.err("unit not closed");
            }
            decls.push(self.decl(spans.as_deref_mut())?);
        }
        self.bump()?;
        Ok(UnitAst { id, zh_label, en_label, stratum, decls })
    }
}

fn check_token_depth(toks: &[Token]) -> R<()> {
    let mut depth: u32 = 0;
    for tok in toks {
        match tok.kind {
            TokenKind::LParen | TokenKind::LBracket => {
                depth += 1;
                if depth > MAX_PARSE_DEPTH {
                    return Err(SkinError::Parse {
                        pos: tok.pos,
                        msg: String::from("nesting deeper than the skin's depth bound"),
                    });
                }
            }
            TokenKind::RParen | TokenKind::RBracket => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    Ok(())
}

/// Parse every top-level unit of `.wenz` text written in `skin`.
pub fn parse_wenz(src: &str, skin: Skin) -> Result<Vec<UnitAst>, SkinError> {
    parse_units(src, skin, None)
}

/// Parse as [`parse_wenz`], also returning source ranges indexed by unit and
/// declaration in the same order as the AST. Within a unit, a law rejection's
/// item index identifies the corresponding declaration, even on failed admission.
pub fn parse_wenz_with_spans(
    src: &str,
    skin: Skin,
) -> Result<(Vec<UnitAst>, Vec<Vec<DeclSpans>>), SkinError> {
    let mut spans = Vec::new();
    let units = parse_units(src, skin, Some(&mut spans))?;
    Ok((units, spans))
}

fn parse_units(src: &str, skin: Skin, mut spans: Option<&mut Vec<Vec<DeclSpans>>>) -> R<Vec<UnitAst>> {
    let toks = tokenize(src)?;
    check_token_depth(&toks)?;
    let mut p = P { toks: &toks, i: 0, skin, depth: 0 };
    let mut units = Vec::new();
    while p.peek().is_some() {
        let mut decls = Vec::new();
        units.push(p.unit(spans.as_ref().map(|_| &mut decls))?);
        if let Some(spans) = &mut spans {
            spans.push(decls);
        }
    }
    Ok(units)
}

/// Parse one term written in `skin` (for tools and tests that edit a unit).
pub fn parse_term(src: &str, skin: Skin) -> Result<Term, SkinError> {
    let toks = tokenize(src)?;
    check_token_depth(&toks)?;
    let mut p = P { toks: &toks, i: 0, skin, depth: 0 };
    let t = p.term()?;
    if p.peek().is_some() {
        return p.err("trailing tokens after a term");
    }
    Ok(t)
}
