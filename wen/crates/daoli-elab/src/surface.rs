//! Tri-Surface (`EN ASCII` / `Chinese skeleton` / `文`) lexer and bounded parser.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{RoleSlot, Stratum, Totality};

use crate::ast::{
    BinderKind, RcasesPat, SBinder, SCtor, SDecl, SEff, SExpr, SLevel, SModule, STactic,
};
use crate::error::ElabError;

pub const MAX_SOURCE_BYTES: usize = 1_048_576;
pub const MAX_TOKENS: usize = 65_536;
pub const MAX_PARSE_DEPTH: usize = 256;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokKind {
    Ident(String),
    Quoted(String),
    Num(u32),
    Str(String),
    Kw(Kw),
    Sym(Sym),
    Eof,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kw {
    Prelude,
    Inductive,
    Def,
    Theorem,
    Partial,
    Transparent,
    Opaque,
    Offer,
    Reading,
    LeanAnchor,
    Where,
    Prop,
    Type,
    Sort,
    Max,
    IMax,
    Succ,
    Fun,
    Forall,
    Let,
    In,
    By,
    If,
    Then,
    Pre,
    With,
    UnifyCheck,
    // Tactics
    Intro,
    Apply,
    Exact,
    Cases,
    Induction,
    Rfl,
    Decide,
    Rewrite,
    Unify,
    // M5.3 declarations (`引` at declaration level is `Import`, inside tactics `Intro`)
    Import,
    Struct,
    Class,
    Instance,
    // M5.3 tactics
    Smt,
    Simp,
    Have,
    Calc,
    // M1 high-leverage tactics & domain scope
    EndDomain,
    Rcases,
    Constructor,
    Forward,
    Contradict,
    // Hole placeholder (`待证`)
    Hole,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sym {
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    Colon,
    ColonEq,
    Comma,
    Dunhao,
    Period,
    Semi,
    Arrow,
    FatArrow,
    Iff,
    And,
    Or,
    Not,
    Eq,
    Neq,
    BackArrow,
    Turnstile,
    Pipe,
    Bullet,
    Times,
    At,
    Dot,
    DotLBrace,
    AtLBrace,
    Question,
    Underscore,
    Plus,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokKind,
    pub pos: usize,
}

fn is_han(c: char) -> bool {
    matches!(c as u32, 0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0x20000..=0x2A6DF)
}

fn is_sym_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ω')
}

fn is_ident_start(c: char) -> bool {
    is_sym_ident_start(c) || is_han(c)
}

fn is_sym_ident_cont(c: char) -> bool {
    is_sym_ident_start(c) || c.is_ascii_digit() || matches!(c, '\'' | '₀'..='₉')
}

fn kw_from_spec(k: daoli_spec::ElabKw) -> Kw {
    match k {
        daoli_spec::ElabKw::Prelude => Kw::Prelude,
        daoli_spec::ElabKw::Inductive => Kw::Inductive,
        daoli_spec::ElabKw::Def => Kw::Def,
        daoli_spec::ElabKw::Theorem => Kw::Theorem,
        daoli_spec::ElabKw::Partial => Kw::Partial,
        daoli_spec::ElabKw::Transparent => Kw::Transparent,
        daoli_spec::ElabKw::Opaque => Kw::Opaque,
        daoli_spec::ElabKw::Offer => Kw::Offer,
        daoli_spec::ElabKw::Reading => Kw::Reading,
        daoli_spec::ElabKw::LeanAnchor => Kw::LeanAnchor,
        daoli_spec::ElabKw::Where => Kw::Where,
        daoli_spec::ElabKw::Prop => Kw::Prop,
        daoli_spec::ElabKw::Type => Kw::Type,
        daoli_spec::ElabKw::Sort => Kw::Sort,
        daoli_spec::ElabKw::Max => Kw::Max,
        daoli_spec::ElabKw::IMax => Kw::IMax,
        daoli_spec::ElabKw::Succ => Kw::Succ,
        daoli_spec::ElabKw::Fun => Kw::Fun,
        daoli_spec::ElabKw::Forall => Kw::Forall,
        daoli_spec::ElabKw::Let => Kw::Let,
        daoli_spec::ElabKw::In => Kw::In,
        daoli_spec::ElabKw::By => Kw::By,
        daoli_spec::ElabKw::If => Kw::If,
        daoli_spec::ElabKw::Then => Kw::Then,
        daoli_spec::ElabKw::Pre => Kw::Pre,
        daoli_spec::ElabKw::With => Kw::With,
        daoli_spec::ElabKw::UnifyCheck => Kw::UnifyCheck,
        daoli_spec::ElabKw::Intro => Kw::Intro,
        daoli_spec::ElabKw::Apply => Kw::Apply,
        daoli_spec::ElabKw::Exact => Kw::Exact,
        daoli_spec::ElabKw::Cases => Kw::Cases,
        daoli_spec::ElabKw::Induction => Kw::Induction,
        daoli_spec::ElabKw::Rfl => Kw::Rfl,
        daoli_spec::ElabKw::Decide => Kw::Decide,
        daoli_spec::ElabKw::Rewrite => Kw::Rewrite,
        daoli_spec::ElabKw::Unify => Kw::Unify,
        daoli_spec::ElabKw::Import => Kw::Import,
        daoli_spec::ElabKw::Struct => Kw::Struct,
        daoli_spec::ElabKw::Class => Kw::Class,
        daoli_spec::ElabKw::Instance => Kw::Instance,
        daoli_spec::ElabKw::Smt => Kw::Smt,
        daoli_spec::ElabKw::Simp => Kw::Simp,
        daoli_spec::ElabKw::Have => Kw::Have,
        daoli_spec::ElabKw::Calc => Kw::Calc,
        daoli_spec::ElabKw::EndDomain => Kw::EndDomain,
        daoli_spec::ElabKw::Rcases => Kw::Rcases,
        daoli_spec::ElabKw::Constructor => Kw::Constructor,
        daoli_spec::ElabKw::Forward => Kw::Forward,
        daoli_spec::ElabKw::Contradict => Kw::Contradict,
        daoli_spec::ElabKw::Hole => Kw::Hole,
    }
}

fn stratum_from_spec(s: daoli_spec::Stratum) -> Stratum {
    match s {
        daoli_spec::Stratum::S1 => Stratum::S1,
        daoli_spec::Stratum::S2 => Stratum::S2,
        daoli_spec::Stratum::S3 => Stratum::S3,
        daoli_spec::Stratum::U => Stratum::U,
    }
}

pub fn keyword_of(word: &str) -> Option<Kw> {
    match word {
        "名" => Some(Kw::Def),
        "体" => Some(Kw::Type),
        _ => daoli_spec::keyword_of(word).map(kw_from_spec),
    }
}

pub fn stratum_of(token: &str) -> Option<Stratum> {
    daoli_spec::stratum_of(token).map(stratum_from_spec)
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, ElabError> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(ElabError::LimitExceeded("E-LIMIT:BYTES"));
    }
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0;

    let push_tok = |out: &mut Vec<Token>, kind: TokKind, pos: usize| -> Result<(), ElabError> {
        if out.len() >= MAX_TOKENS {
            return Err(ElabError::LimitExceeded("E-LIMIT:TOKENS"));
        }
        out.push(Token { kind, pos });
        Ok(())
    };

    while i < src.len() {
        let pos = i;
        let rest = &src[i..];
        let ch = rest.chars().next().unwrap();

        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        // Line comments (`--`, `//`, `#`)
        if rest.starts_with("--") || rest.starts_with("//") || ch == '#' {
            while i < src.len() && !src[i..].starts_with(['\n', '\r']) {
                i += src[i..].chars().next().unwrap().len_utf8();
            }
            continue;
        }
        // Block comments
        if rest.starts_with("/*") {
            i += 2;
            let mut closed = false;
            while i < src.len() {
                if src[i..].starts_with("*/") {
                    i += 2;
                    closed = true;
                    break;
                }
                i += src[i..].chars().next().unwrap().len_utf8();
            }
            if !closed {
                return Err(ElabError::Syntax {
                    pos,
                    msg: String::from("unterminated block comment"),
                });
            }
            continue;
        }
        // Quoted identifier «...»
        if ch == '«' {
            let start = i + '«'.len_utf8();
            let Some(rel_end) = src[start..].find('»') else {
                return Err(ElabError::Syntax {
                    pos,
                    msg: String::from("unterminated «...» identifier"),
                });
            };
            let name = &src[start..start + rel_end];
            if name.is_empty() {
                return Err(ElabError::Syntax {
                    pos,
                    msg: String::from("empty «» identifier"),
                });
            }
            push_tok(&mut out, TokKind::Quoted(String::from(name)), pos)?;
            i = start + rel_end + '»'.len_utf8();
            continue;
        }
        // Quoted form «/「...」 or 『...』 (Wall 4 nesting depth <= 4; preserved intact)
        if ch == '「' || ch == '『' {
            let mut stack: Vec<char> = vec![ch];
            i += ch.len_utf8();
            while i < src.len() && !stack.is_empty() {
                let c = src[i..].chars().next().unwrap();
                i += c.len_utf8();
                match c {
                    '「' | '『' => {
                        if stack.len() >= 4 {
                            return Err(ElabError::Syntax {
                                pos,
                                msg: String::from("quote nesting exceeds Wall 4 bound (depth > 4)"),
                            });
                        }
                        stack.push(c);
                    }
                    '」' => {
                        if stack.pop() != Some('「') {
                            return Err(ElabError::Syntax {
                                pos,
                                msg: String::from("unbalanced closing quote `」`"),
                            });
                        }
                    }
                    '』' => {
                        if stack.pop() != Some('『') {
                            return Err(ElabError::Syntax {
                                pos,
                                msg: String::from("unbalanced closing quote `』`"),
                            });
                        }
                    }
                    _ => {}
                }
            }
            if !stack.is_empty() {
                return Err(ElabError::Syntax {
                    pos,
                    msg: String::from("unterminated `「...」` or `『...』` quote span"),
                });
            }
            push_tok(&mut out, TokKind::Str(String::from(&src[pos..i])), pos)?;
            continue;
        }
        if ch == '」' || ch == '』' {
            return Err(ElabError::Syntax {
                pos,
                msg: format!("unmatched closing quote '{}'", ch),
            });
        }
        // String literal "..."
        if ch == '"' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < src.len() {
                let c = src[i..].chars().next().unwrap();
                i += c.len_utf8();
                if c == '"' {
                    closed = true;
                    break;
                } else if c == '\\' {
                    let Some(esc) = src[i..].chars().next() else {
                        return Err(ElabError::Syntax {
                            pos,
                            msg: String::from("unterminated string escape"),
                        });
                    };
                    i += esc.len_utf8();
                    match esc {
                        'n' => s.push('\n'),
                        'r' => s.push('\r'),
                        't' => s.push('\t'),
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        other => s.push(other),
                    }
                } else {
                    s.push(c);
                }
            }
            if !closed {
                return Err(ElabError::Syntax {
                    pos,
                    msg: String::from("unterminated string literal"),
                });
            }
            push_tok(&mut out, TokKind::Str(s), pos)?;
            continue;
        }

        // Multi-char symbols (check longest first)
        let multi: &[(&str, TokKind)] = &[
            (".{", TokKind::Sym(Sym::DotLBrace)),
            ("@{", TokKind::Sym(Sym::AtLBrace)),
            ("<->", TokKind::Sym(Sym::Iff)),
            ("即且仅即", TokKind::Sym(Sym::Iff)),
            ("当且仅当", TokKind::Sym(Sym::Iff)),
            ("同于", TokKind::Sym(Sym::Eq)),
            ("!=", TokKind::Sym(Sym::Neq)),
            (":=", TokKind::Sym(Sym::ColonEq)),
            ("->", TokKind::Sym(Sym::Arrow)),
            ("<-", TokKind::Sym(Sym::BackArrow)),
            ("=>", TokKind::Sym(Sym::FatArrow)),
            ("/\\", TokKind::Sym(Sym::And)),
            ("\\/", TokKind::Sym(Sym::Or)),
            ("|-", TokKind::Sym(Sym::Turnstile)),
            ("偏定", TokKind::Kw(Kw::Partial)),
            ("偏术", TokKind::Kw(Kw::Partial)),
        ];
        if let Some((pat, tok)) = multi.iter().find(|(p, _)| rest.starts_with(p)) {
            if *pat == "偏定" || *pat == "偏术" {
                push_tok(&mut out, TokKind::Kw(Kw::Partial), pos)?;
                push_tok(&mut out, TokKind::Kw(Kw::Def), pos)?;
            } else {
                push_tok(&mut out, tok.clone(), pos)?;
            }
            i += pat.len();
            continue;
        }

        // Single-char Unicode quantifier / lambda tokens (Unified 文 1.0)
        if ch == '∀' {
            push_tok(&mut out, TokKind::Kw(Kw::Forall), pos)?;
            i += ch.len_utf8();
            continue;
        }
        if ch == 'λ' {
            push_tok(&mut out, TokKind::Kw(Kw::Fun), pos)?;
            i += ch.len_utf8();
            continue;
        }

        // Single-char Unicode/ASCII symbols
        let single_sym = match ch {
            '(' | '（' => Some(Sym::LParen),
            ')' | '）' => Some(Sym::RParen),
            '{' | '｛' => Some(Sym::LBrace),
            '}' | '｝' => Some(Sym::RBrace),
            '[' | '［' => Some(Sym::LBracket),
            ']' | '］' => Some(Sym::RBracket),
            ':' | '：' => Some(Sym::Colon),
            ',' | '，' => Some(Sym::Comma),
            '、' => Some(Sym::Dunhao),
            '。' => Some(Sym::Period),
            ';' | '；' => Some(Sym::Semi),
            '→' | '即' => Some(Sym::Arrow),
            '↔' => Some(Sym::Iff),
            '∧' | '且' => Some(Sym::And),
            '∨' | '或' => Some(Sym::Or),
            '~' | '¬' | '非' => Some(Sym::Not),
            '=' => Some(Sym::Eq),
            '≠' => Some(Sym::Neq),
            '⟨' => Some(Sym::LAngle),
            '⟩' => Some(Sym::RAngle),
            '·' => Some(Sym::Bullet),
            '×' => Some(Sym::Times),
            '⊩' => Some(Sym::Turnstile),
            '|' => Some(Sym::Pipe),
            '@' => Some(Sym::At),
            '.' | '．' => Some(Sym::Dot),
            '?' => Some(Sym::Question),
            '+' => Some(Sym::Plus),
            _ => None,
        };
        if let Some(sym) = single_sym {
            push_tok(&mut out, TokKind::Sym(sym), pos)?;
            i += ch.len_utf8();
            continue;
        }

        // Numbers (reject float literals like 1.5!)
        if ch.is_ascii_digit() {
            let start = i;
            while i < src.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < src.len() && bytes[i] == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
                return Err(ElabError::Syntax {
                    pos,
                    msg: String::from("floating-point literals are forbidden"),
                });
            }
            let num: u32 = src[start..i].parse().map_err(|_| ElabError::Syntax {
                pos,
                msg: String::from("integer literal overflow"),
            })?;
            push_tok(&mut out, TokKind::Num(num), pos)?;
            continue;
        }

        // Identifiers & keywords (including dotted qualified names like `DNat.succ` or `DEq.refl`)
        if is_ident_start(ch) {
            if rest.starts_with("型0")
                && !src[i + "型0".len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || is_han(c))
            {
                push_tok(&mut out, TokKind::Kw(Kw::Type), pos)?;
                push_tok(&mut out, TokKind::Num(0), pos + "型".len())?;
                i += "型0".len();
                continue;
            }
            let start = i;
            if is_han(ch) {
                // Consume maximal pure Han run (breaking before Latin, Greek, digits, or CJK operators,
                // while allowing `.` before another Han char for qualified names like `态.存`).
                while i < src.len() {
                    let c = src[i..].chars().next().unwrap();
                    if c == '.'
                        && i > start
                        && src[i + 1..]
                            .chars()
                            .next()
                            .is_some_and(|n| is_han(n) && !matches!(n, '即' | '且' | '或' | '非' | '则'))
                    {
                        i += 1;
                        continue;
                    }
                    if !is_han(c) {
                        break;
                    }
                    // Stop before single-char CJK operators or `当且仅当` if we already accumulated chars
                    // (except preserving atomic compound identifiers like `而且`).
                    if i > start
                        && (src[i..].starts_with("当且仅当")
                            || (matches!(c, '即' | '且' | '或' | '非' | '则')
                                && !(c == '且' && &src[start..i] == "而")))
                    {
                        break;
                    }
                    i += c.len_utf8();
                }
            } else {
                i += ch.len_utf8();
                while i < src.len() {
                    let c = src[i..].chars().next().unwrap();
                    if is_sym_ident_cont(c) {
                        i += c.len_utf8();
                    } else if c == '.'
                        && src[i + 1..].chars().next().is_some_and(is_sym_ident_start)
                    {
                        i += 1;
                    } else {
                        break;
                    }
                }
            }
            let word = &src[start..i];
            if word == "_" {
                push_tok(&mut out, TokKind::Sym(Sym::Underscore), pos)?;
            } else if let Some(kw) = keyword_of(word) {
                push_tok(&mut out, TokKind::Kw(kw), pos)?;
            } else if word == "型0" {
                push_tok(&mut out, TokKind::Kw(Kw::Type), pos)?;
                push_tok(&mut out, TokKind::Num(0), pos)?;
            } else {
                push_tok(&mut out, TokKind::Ident(String::from(word)), pos)?;
            }
            continue;
        }

        return Err(ElabError::Syntax {
            pos,
            msg: format!("unexpected character '{}'", ch),
        });
    }

    out.push(Token {
        kind: TokKind::Eof,
        pos: src.len(),
    });
    Ok(out)
}

pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
    depth: usize,
    next_auto_id: u32,
    stop_at_then: u32,
}

impl Parser {
    pub fn new(toks: Vec<Token>) -> Self {
        Self {
            toks,
            pos: 0,
            depth: 0,
            next_auto_id: 1,
            stop_at_then: 0,
        }
    }

    fn is_tactic_start(tok: &TokKind) -> bool {
        matches!(
            tok,
            TokKind::Kw(
                Kw::Intro
                    | Kw::Apply
                    | Kw::Exact
                    | Kw::Cases
                    | Kw::Induction
                    | Kw::Rfl
                    | Kw::Decide
                    | Kw::Rewrite
                    | Kw::Unify
                    | Kw::Smt
                    | Kw::Simp
                    | Kw::Have
                    | Kw::Calc
                    | Kw::Rcases
                    | Kw::Constructor
                    | Kw::Forward
                    | Kw::Contradict
            )
        ) || matches!(tok, TokKind::Ident(s) if matches!(s.as_str(), "证有" | "对称" | "传递"))
    }

    fn enter(&mut self) -> Result<(), ElabError> {
        self.depth += 1;
        if self.depth > MAX_PARSE_DEPTH {
            return Err(ElabError::LimitExceeded("E-LIMIT:DEPTH"));
        }
        Ok(())
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    fn peek(&self) -> &TokKind {
        &self.toks[self.pos].kind
    }

    fn cur_pos(&self) -> usize {
        self.toks[self.pos].pos
    }

    fn bump(&mut self) -> TokKind {
        let k = self.toks[self.pos].kind.clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        k
    }

    fn err<T>(&self, msg: impl Into<String>) -> Result<T, ElabError> {
        Err(ElabError::Syntax {
            pos: self.cur_pos(),
            msg: msg.into(),
        })
    }

    fn expect_sym(&mut self, sym: Sym) -> Result<(), ElabError> {
        if self.peek() == &TokKind::Sym(sym) {
            self.bump();
            Ok(())
        } else {
            self.err(format!("expected {:?}, found {:?}", sym, self.peek()))
        }
    }

    fn expect_ident(&mut self) -> Result<String, ElabError> {
        match self.bump() {
            TokKind::Ident(s) | TokKind::Quoted(s) => Ok(s),
            TokKind::Kw(Kw::Type) => Ok(String::from("Type")),
            TokKind::Sym(Sym::Underscore) => Ok(String::from("_")),
            other => Err(ElabError::Syntax {
                pos: self.cur_pos(),
                msg: format!("expected identifier, found {:?}", other),
            }),
        }
    }

    fn eat_sym(&mut self, sym: Sym) -> bool {
        if self.peek() == &TokKind::Sym(sym) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_kw(&mut self, kw: Kw) -> bool {
        if self.peek() == &TokKind::Kw(kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_id(&mut self, expected: &str) -> bool {
        if matches!(self.peek(), TokKind::Ident(s) if s == expected) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect_id(&mut self, expected: &str) -> Result<(), ElabError> {
        if self.eat_id(expected) {
            Ok(())
        } else {
            self.err(format!("expected '{}', found {:?}", expected, self.peek()))
        }
    }

    fn is_type_sep_kind(kind: &TokKind) -> bool {
        matches!(kind, TokKind::Sym(Sym::Colon))
            || matches!(kind, TokKind::Ident(s) if s == "为")
    }

    fn is_ident_not_kw_op(kind: &TokKind) -> bool {
        match kind {
            TokKind::Ident(s) => {
                !matches!(s.as_str(), "为" | "至" | "而" | "不" | "缺" | "如")
            }
            TokKind::Quoted(_) | TokKind::Sym(Sym::Underscore) => true,
            _ => false,
        }
    }

    fn eat_type_sep(&mut self) -> bool {
        self.eat_sym(Sym::Colon) || self.eat_id("为")
    }

    fn expect_type_sep(&mut self) -> Result<(), ElabError> {
        if self.eat_type_sep() {
            Ok(())
        } else {
            self.err(format!("expected ':' or '为', found {:?}", self.peek()))
        }
    }

    fn looks_like_domain_decl_at(&self, idx: usize) -> bool {
        let kw = match self.toks.get(idx).map(|t| &t.kind) {
            Some(TokKind::Ident(s)) if s == "域" || s == "境" => s.as_str(),
            _ => return false,
        };
        let at_decl_start = idx == 0
            || matches!(
                self.toks.get(idx - 1).map(|t| &t.kind),
                Some(TokKind::Sym(Sym::Period | Sym::Semi))
            );
        match self.toks.get(idx + 1).map(|t| &t.kind) {
            Some(k) if Self::is_ident_not_kw_op(k) => kw == "域" || at_decl_start,
            Some(TokKind::Sym(Sym::DotLBrace)) => true,
            Some(TokKind::Sym(Sym::LParen)) => self.looks_like_binder_at(idx + 1, false),
            Some(TokKind::Sym(Sym::LBrace)) => self.looks_like_binder_at(idx + 1, true),
            _ => false,
        }
    }

    fn looks_like_inductive_decl_at(&self, idx: usize) -> bool {
        if self.toks.get(idx).map(|t| &t.kind) != Some(&TokKind::Kw(Kw::Inductive)) {
            return false;
        }
        if !matches!(
            self.toks.get(idx + 1).map(|t| &t.kind),
            Some(TokKind::Ident(_) | TokKind::Quoted(_))
        ) {
            return false;
        }
        match self.toks.get(idx + 2).map(|t| &t.kind) {
            Some(
                TokKind::Kw(Kw::Where)
                | TokKind::Sym(Sym::LBrace | Sym::DotLBrace | Sym::AtLBrace | Sym::Colon),
            ) => true,
            Some(TokKind::Ident(s)) if s == "为" => true,
            Some(TokKind::Sym(Sym::LBracket)) => matches!(
                self.toks.get(idx + 3).map(|t| &t.kind),
                Some(TokKind::Ident(s)) if stratum_of(s.as_str()).is_some()
            ) || matches!(
                self.toks.get(idx + 3).map(|t| &t.kind),
                Some(TokKind::Kw(Kw::Apply | Kw::Offer | Kw::Reading))
            ),
            Some(TokKind::Sym(Sym::LParen)) => self.looks_like_binder_at(idx + 2, false),
            _ => false,
        }
    }

    fn at_decl_start(&self) -> bool {
        matches!(
            self.peek(),
            TokKind::Kw(
                Kw::Prelude
                    | Kw::Inductive
                    | Kw::Offer
                    | Kw::Reading
                    | Kw::Import
                    | Kw::Intro
                    | Kw::Struct
                    | Kw::Class
                    | Kw::Instance
                    | Kw::Partial
                    | Kw::Transparent
                    | Kw::Opaque
                    | Kw::Theorem
                    | Kw::Def
                    | Kw::Fun
                    | Kw::EndDomain
            )
        ) || self.looks_like_domain_decl_at(self.pos)
    }

    pub fn parse_module(&mut self) -> Result<SModule, ElabError> {
        let mut decls = Vec::new();
        while *self.peek() != TokKind::Eof {
            while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
            if *self.peek() == TokKind::Eof {
                break;
            }
            decls.push(self.parse_decl()?);
            while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
        }
        Ok(SModule { decls })
    }

    /// Parse a single expression (used for goal/term inputs as well).
    pub fn parse_single_expr(&mut self) -> Result<SExpr, ElabError> {
        let e = self.parse_expr()?;
        if *self.peek() != TokKind::Eof {
            return self.err("trailing tokens after expression");
        }
        Ok(e)
    }

    fn parse_decl(&mut self) -> Result<SDecl, ElabError> {
        if self.eat_kw(Kw::Prelude) {
            return Ok(SDecl::Prelude);
        }
        if self.eat_kw(Kw::Offer) {
            return self.parse_offer();
        }
        if self.eat_kw(Kw::Reading) {
            return self.parse_reading();
        }
        // `引` is `intro` inside tactic blocks but `import` at declaration level.
        if self.eat_kw(Kw::Import) || self.eat_kw(Kw::Intro) {
            let module = self.expect_ident()?;
            let ack_eff = self.try_parse_eff_bracket()?;
            return Ok(SDecl::Import { module, ack_eff });
        }
        if self.eat_kw(Kw::Struct) {
            return self.parse_struct(false);
        }
        if self.eat_kw(Kw::Class) {
            return self.parse_struct(true);
        }
        if self.eat_kw(Kw::Instance) {
            return self.parse_instance();
        }
        if self.eat_id("域") || self.eat_id("境") {
            return self.parse_domain();
        }
        if self.eat_kw(Kw::EndDomain) {
            return Ok(SDecl::EndDomain);
        }
        if self.eat_id("归图") {
            return self.parse_guitu();
        }

        let mut totality = Totality::Total;
        let mut transparent = true;
        loop {
            if self.eat_kw(Kw::Partial) {
                totality = Totality::Partial;
            } else if self.eat_kw(Kw::Transparent) {
                transparent = true;
            } else if self.eat_kw(Kw::Opaque) {
                transparent = false;
            } else {
                break;
            }
        }

        if self.eat_kw(Kw::Inductive) {
            if totality == Totality::Partial {
                return Err(ElabError::PartialInLogical(String::from(
                    "inductive cannot be partial",
                )));
            }
            return self.parse_inductive();
        }

        let is_thm = if self.eat_kw(Kw::Theorem) {
            true
        } else if self.eat_kw(Kw::Def) || self.eat_kw(Kw::Fun) {
            false
        } else {
            return self.err(format!("expected declaration, found {:?}", self.peek()));
        };

        let name = self.expect_ident()?;
        let (level_params, eff_params) = self.parse_decl_params()?;
        let declared_eff = self.try_parse_eff_bracket()?;
        let params = self.parse_binders()?;
        if is_thm {
            if !self.eat_type_sep() && !self.eat_kw(Kw::Where) {
                return self.err("expected ':', '为', or '曰' in theorem signature");
            }
        } else {
            self.expect_type_sep()?;
        }
        let ty = self.parse_expr()?;
        let val = if self.eat_sym(Sym::ColonEq)
            || self.eat_kw(Kw::Where)
            || *self.peek() == TokKind::Kw(Kw::By)
        {
            self.parse_expr()?
        } else {
            return self.err("expected ':=', '曰', or '证'/'by' in definition/theorem");
        };

        Ok(SDecl::Def {
            name,
            level_params,
            eff_params,
            declared_eff,
            totality,
            transparent: if is_thm { false } else { transparent },
            params,
            ty,
            val,
            is_thm,
        })
    }

    /// `构 名 (params) [: Sort] 曰 { f : T; g : U }` / `struct N (A : Type) where (f : A) (g : A)`
    /// / `class C (A : Type) where | m : A -> A`.
    fn parse_struct(&mut self, is_class: bool) -> Result<SDecl, ElabError> {
        let name = self.expect_ident()?;
        let (level_params, eff_params) = self.parse_decl_params()?;
        let declared_eff = self.try_parse_eff_bracket()?;
        let params = self.parse_binders()?;
        let ty = if self.eat_type_sep() {
            Some(self.parse_expr()?)
        } else {
            None
        };
        let braced = if self.eat_kw(Kw::Where) || self.eat_sym(Sym::ColonEq) {
            self.eat_sym(Sym::LBrace)
        } else if self.eat_sym(Sym::LBrace) {
            true
        } else {
            return self.err("expected 'where' / '曰' / ':=' or '{' in structure/class declaration");
        };
        let mut fields = Vec::new();
        let push_field = |fields: &mut Vec<SBinder>, names: Vec<String>, ty: SExpr| {
            for n in names {
                fields.push(SBinder {
                    name: n,
                    kind: BinderKind::Explicit,
                    role: RoleSlot::Value,
                    dom_eff: None,
                    ty: Some(ty.clone()),
                });
            }
        };
        if braced {
            loop {
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Comma) {}
                if self.eat_sym(Sym::RBrace) {
                    break;
                }
                let names = self.parse_field_names()?;
                self.expect_type_sep()?;
                let fty = self.parse_expr()?;
                push_field(&mut fields, names, fty);
            }
        } else {
            loop {
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao) {}
                if *self.peek() == TokKind::Sym(Sym::Period)
                    || *self.peek() == TokKind::Eof
                    || self.at_decl_start()
                {
                    break;
                }
                if self.eat_sym(Sym::Pipe) {
                    let names = self.parse_field_names()?;
                    self.expect_type_sep()?;
                    let fty = self.parse_expr()?;
                    push_field(&mut fields, names, fty);
                    continue;
                }
                if (*self.peek() == TokKind::Sym(Sym::LParen) && self.looks_like_binder(false))
                    || (*self.peek() == TokKind::Sym(Sym::LBrace) && self.looks_like_binder(true))
                {
                    let bs = self.parse_binders()?;
                    for mut b in bs {
                        b.kind = BinderKind::Explicit;
                        b.role = RoleSlot::Value;
                        fields.push(b);
                    }
                    continue;
                }
                if Self::is_ident_not_kw_op(self.peek()) {
                    let names = self.parse_field_names()?;
                    self.expect_type_sep()?;
                    let fty = self.parse_expr()?;
                    push_field(&mut fields, names, fty);
                    let had_sep = self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao);
                    if !had_sep
                        && *self.peek() != TokKind::Sym(Sym::Pipe)
                        && !(*self.peek() == TokKind::Sym(Sym::LParen)
                            && self.looks_like_binder(false))
                        && !(*self.peek() == TokKind::Sym(Sym::LBrace)
                            && self.looks_like_binder(true))
                    {
                        break;
                    }
                    continue;
                }
                break;
            }
        }
        if fields.is_empty() {
            return self.err("structure/class declares no fields");
        }
        Ok(SDecl::Struct {
            name,
            level_params,
            eff_params,
            declared_eff,
            params,
            ty,
            fields,
            is_class,
        })
    }

    fn parse_domain(&mut self) -> Result<SDecl, ElabError> {
        let (level_params, eff_params) = self.parse_decl_params()?;
        if !eff_params.is_empty() {
            return self.err("domain '域' does not support effect parameters @{...}");
        }
        let mut binders = self.parse_binders()?;
        if binders.is_empty() {
            loop {
                let mut names = Vec::new();
                while !self.at_decl_start() && Self::is_ident_not_kw_op(self.peek()) {
                    names.push(self.expect_ident()?);
                }
                if names.is_empty() {
                    return self.err("expected domain name after '域'");
                }
                let ty = if self.eat_type_sep() {
                    self.parse_expr()?
                } else {
                    SExpr::Sort(SLevel::Num(1))
                };
                for name in names {
                    binders.push(SBinder {
                        name,
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Value,
                        dom_eff: None,
                        ty: Some(ty.clone()),
                    });
                }
                if self.eat_sym(Sym::Dunhao) || self.eat_sym(Sym::Comma) {
                    let next_bs = self.parse_binders()?;
                    if !next_bs.is_empty() {
                        binders.extend(next_bs);
                        if !self.eat_sym(Sym::Dunhao) && !self.eat_sym(Sym::Comma) {
                            break;
                        }
                    }
                    continue;
                }
                break;
            }
        }
        let body = if self.eat_kw(Kw::Where) {
            if self.eat_sym(Sym::LBrace) {
                let mut decls = Vec::new();
                loop {
                    while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
                    if self.eat_sym(Sym::RBrace) {
                        break;
                    }
                    decls.push(self.parse_decl()?);
                    while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
                }
                Some(decls)
            } else {
                let mut decls = Vec::new();
                loop {
                    while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
                    if self.eat_id("止") || self.eat_kw(Kw::EndDomain) {
                        break;
                    }
                    if *self.peek() == TokKind::Eof {
                        return self.err("unterminated '域 ... 曰 ... 止' block");
                    }
                    decls.push(self.parse_decl()?);
                    while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
                }
                Some(decls)
            }
        } else if self.eat_sym(Sym::LBrace) {
            let mut decls = Vec::new();
            loop {
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
                if self.eat_sym(Sym::RBrace) {
                    break;
                }
                decls.push(self.parse_decl()?);
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Period) {}
            }
            Some(decls)
        } else {
            None
        };
        Ok(SDecl::Domain {
            level_params,
            binders,
            body,
        })
    }

    fn parse_field_names(&mut self) -> Result<Vec<String>, ElabError> {
        let mut names = Vec::new();
        while Self::is_ident_not_kw_op(self.peek()) {
            names.push(self.expect_ident()?);
        }
        if names.is_empty() {
            return self.err("expected field name");
        }
        Ok(names)
    }

    fn peek_is_eff_bracket(&self) -> bool {
        if *self.peek() != TokKind::Sym(Sym::LBracket) {
            return false;
        }
        match self.toks.get(self.pos + 1).map(|t| &t.kind) {
            Some(TokKind::Ident(s)) => stratum_of(s.as_str()).is_some(),
            Some(TokKind::Kw(Kw::Apply | Kw::Offer | Kw::Reading)) => true,
            _ => false,
        }
    }

    /// `例 名 {A : Type} [C A] : C (F A) := C.mk …` / `instance i : Show DNat := Show.mk f`.
    fn parse_instance(&mut self) -> Result<SDecl, ElabError> {
        let name = self.expect_ident()?;
        let (level_params, _eff_params) = self.parse_decl_params()?;
        let declared_eff = if self.peek_is_eff_bracket() {
            self.try_parse_eff_bracket()?
        } else {
            None
        };
        let mut params = Vec::new();
        let mut inst_premises = Vec::new();
        loop {
            if self.eat_sym(Sym::LBracket) {
                let t = self.parse_expr()?;
                self.expect_sym(Sym::RBracket)?;
                params.push(SBinder {
                    name: format!("_inst{}", params.len()),
                    kind: BinderKind::Explicit,
                    role: RoleSlot::Value,
                    dom_eff: None,
                    ty: Some(t),
                });
                inst_premises.push(true);
                continue;
            }
            let bs = self.parse_binders()?;
            if bs.is_empty() {
                break;
            }
            for b in bs {
                params.push(b);
                inst_premises.push(false);
            }
        }
        self.expect_type_sep()?;
        let ty = self.parse_expr()?;
        if !self.eat_sym(Sym::ColonEq) && !self.eat_kw(Kw::Where) {
            return self.err("expected ':=' or '曰' in instance declaration");
        }
        let val = self.parse_expr()?;
        Ok(SDecl::Instance {
            name,
            level_params,
            declared_eff,
            params,
            inst_premises,
            ty,
            val,
        })
    }

    fn parse_offer(&mut self) -> Result<SDecl, ElabError> {
        let name = self.expect_ident()?;
        let mut explicit_id: Option<u32> = None;
        let mut has_lean_anchors = false;
        if self.eat_sym(Sym::LParen) {
            if let TokKind::Ident(k) = self.peek().clone() {
                if k == "id" {
                    self.bump();
                    self.expect_sym(Sym::ColonEq)?;
                    if let TokKind::Num(n) = self.bump() {
                        explicit_id = Some(n);
                    } else {
                        return self.err("expected numeric offer id");
                    }
                }
            }
            self.expect_sym(Sym::RParen)?;
        }
        let id = if let Some(eid) = explicit_id {
            self.next_auto_id = self.next_auto_id.max(eid.saturating_add(1));
            eid
        } else {
            let aid = self.next_auto_id;
            self.next_auto_id = self.next_auto_id.saturating_add(1);
            aid
        };
        if self.eat_sym(Sym::LBracket) {
            if self.eat_kw(Kw::LeanAnchor) {
                has_lean_anchors = true;
            }
            self.expect_sym(Sym::RBracket)?;
        } else if self.eat_kw(Kw::LeanAnchor) {
            has_lean_anchors = true;
        }
        let summary = if self.eat_type_sep() || self.eat_kw(Kw::Where) {
            match self.bump() {
                TokKind::Str(s) => s,
                _ => return self.err("expected string summary for offer"),
            }
        } else {
            name.clone()
        };
        Ok(SDecl::Offer {
            id,
            name,
            summary,
            has_lean_anchors,
        })
    }

    fn parse_reading(&mut self) -> Result<SDecl, ElabError> {
        let name = self.expect_ident()?;
        let mut explicit_id: Option<u32> = None;
        if self.eat_sym(Sym::LParen) {
            if let TokKind::Ident(k) = self.peek().clone() {
                if k == "id" {
                    self.bump();
                    self.expect_sym(Sym::ColonEq)?;
                    if let TokKind::Num(n) = self.bump() {
                        explicit_id = Some(n);
                    } else {
                        return self.err("expected numeric reading id");
                    }
                }
            }
            self.expect_sym(Sym::RParen)?;
        }
        let id = if let Some(eid) = explicit_id {
            self.next_auto_id = self.next_auto_id.max(eid.saturating_add(1));
            eid
        } else {
            let aid = self.next_auto_id;
            self.next_auto_id = self.next_auto_id.saturating_add(1);
            aid
        };
        let summary = if self.eat_type_sep() || self.eat_kw(Kw::Where) {
            match self.bump() {
                TokKind::Str(s) => s,
                _ => return self.err("expected string summary for reading"),
            }
        } else {
            name.clone()
        };
        Ok(SDecl::Reading { id, name, summary })
    }

    fn parse_guitu(&mut self) -> Result<SDecl, ElabError> {
        let name = self.expect_ident()?;
        let (level_params, eff_params) = self.parse_decl_params()?;
        let declared_eff = self.try_parse_eff_bracket()?;
        let params = self.parse_binders()?;
        let ty = if self.eat_type_sep() {
            self.parse_expr()?
        } else {
            SExpr::Sort(SLevel::Succ(Box::new(SLevel::Zero)))
        };
        if !self.eat_sym(Sym::ColonEq) && !self.eat_kw(Kw::Where) {
            return self.err("expected ':=' or '曰' in 归图 declaration");
        }
        let (stub_desc, val_fallback) = if self.eat_id("域桩") {
            self.expect_sym(Sym::LParen)?;
            let desc = match self.bump() {
                TokKind::Str(s) => s,
                _ => {
                    return Err(ElabError::TypeMismatch(String::from(
                        "E-GUITU-UNANCHORED: 域桩 expects a string summary",
                    )))
                }
            };
            self.expect_sym(Sym::RParen)?;
            (Some(desc), None)
        } else {
            (None, Some(self.parse_expr()?))
        };
        Ok(SDecl::Guitu {
            name,
            level_params,
            eff_params,
            declared_eff,
            params,
            ty,
            stub_desc,
            val_fallback,
        })
    }

    fn parse_decl_params(&mut self) -> Result<(Vec<String>, Vec<String>), ElabError> {
        let mut lps = Vec::new();
        let mut eps = Vec::new();
        if self.eat_sym(Sym::DotLBrace) {
            loop {
                lps.push(self.expect_ident()?);
                if !self.eat_sym(Sym::Comma) {
                    break;
                }
            }
            self.expect_sym(Sym::RBrace)?;
        }
        if self.eat_sym(Sym::AtLBrace) {
            loop {
                eps.push(self.expect_ident()?);
                if !self.eat_sym(Sym::Comma) {
                    break;
                }
            }
            self.expect_sym(Sym::RBrace)?;
        }
        Ok((lps, eps))
    }

    fn try_parse_eff_bracket(&mut self) -> Result<Option<SEff>, ElabError> {
        if !self.eat_sym(Sym::LBracket) {
            return Ok(None);
        }
        let eff = self.parse_eff_inner()?;
        self.expect_sym(Sym::RBracket)?;
        Ok(Some(eff))
    }

    fn parse_eff_inner(&mut self) -> Result<SEff, ElabError> {
        let mut stratum = match self.bump() {
            TokKind::Ident(head) => stratum_of(head.as_str()).ok_or_else(|| ElabError::Syntax {
                pos: self.cur_pos(),
                msg: format!("expected stratum S1/S2/S3/U, found {}", head),
            })?,
            TokKind::Kw(Kw::Apply) => stratum_of("用").unwrap_or(Stratum::S2),   // `[用]`
            TokKind::Kw(Kw::Offer) => stratum_of("愿").unwrap_or(Stratum::S3),   // `[愿]`
            TokKind::Kw(Kw::Reading) => stratum_of("读").unwrap_or(Stratum::U),  // `[读]`
            other => {
                return Err(ElabError::Syntax {
                    pos: self.cur_pos(),
                    msg: format!("expected stratum S1/S2/S3/U, found {:?}", other),
                })
            }
        };
        let mut offers = BTreeSet::new();
        let mut eff_vars = BTreeSet::new();
        if self.eat_sym(Sym::At) {
            match self.bump() {
                TokKind::Num(n) => {
                    offers.insert(n);
                }
                TokKind::Ident(v) => {
                    eff_vars.insert(v);
                }
                other => {
                    return Err(ElabError::Syntax {
                        pos: self.cur_pos(),
                        msg: format!("expected offer id or eff var after '@', found {:?}", other),
                    })
                }
            }
        } else if self.eat_sym(Sym::AtLBrace) {
            if !self.eat_sym(Sym::RBrace) {
                loop {
                    match self.bump() {
                        TokKind::Num(n) => {
                            offers.insert(n);
                        }
                        TokKind::Ident(v) => {
                            eff_vars.insert(v);
                        }
                        other => {
                            return Err(ElabError::Syntax {
                                pos: self.cur_pos(),
                                msg: format!("expected offer id or eff var, found {:?}", other),
                            })
                        }
                    }
                    if !self.eat_sym(Sym::Comma) {
                        break;
                    }
                }
                self.expect_sym(Sym::RBrace)?;
            }
        }
        if stratum == Stratum::S1 && !offers.is_empty() {
            // Note: leave stratum as S1 if user literally wrote [S1@1] so FW2 catches S1-with-offers!
            let _ = &mut stratum;
        }
        if self.eat_sym(Sym::Times) {
            let _role_tag = self.expect_ident()?;
        }
        Ok(SEff {
            stratum,
            offers,
            eff_vars,
        })
    }

    fn parse_inductive(&mut self) -> Result<SDecl, ElabError> {
        let name = self.expect_ident()?;
        let (level_params, eff_params) = self.parse_decl_params()?;
        let declared_eff = self.try_parse_eff_bracket()?;
        let params = self.parse_binders()?;
        let ty = if self.eat_type_sep() {
            self.parse_expr()?
        } else {
            SExpr::Sort(SLevel::Num(1))
        };
        let braced = if self.eat_kw(Kw::Where) {
            false
        } else if self.eat_sym(Sym::LBrace) {
            true
        } else {
            return self.err("expected 'where' / '曰' or '{' in inductive declaration");
        };

        let mut ctors = Vec::new();
        if braced {
            loop {
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao) {}
                if self.eat_sym(Sym::RBrace) {
                    break;
                }
                let _ = self.eat_sym(Sym::Pipe);
                let cname = self.expect_ident()?;
                let fields = self.parse_binders()?;
                let ret = if self.eat_type_sep() {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                ctors.push(SCtor {
                    name: cname,
                    fields,
                    ret,
                });
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao) {}
            }
        } else {
            loop {
                while self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao) {}
                if *self.peek() == TokKind::Sym(Sym::Period)
                    || *self.peek() == TokKind::Eof
                    || self.at_decl_start()
                {
                    break;
                }
                let has_pipe = self.eat_sym(Sym::Pipe);
                if !has_pipe && !matches!(self.peek(), TokKind::Ident(_) | TokKind::Quoted(_)) {
                    break;
                }
                let cname = self.expect_ident()?;
                let fields = self.parse_binders()?;
                let ret = if self.eat_type_sep() {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                ctors.push(SCtor {
                    name: cname,
                    fields,
                    ret,
                });
                let had_sep = self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao);
                if !had_sep && *self.peek() != TokKind::Sym(Sym::Pipe) {
                    break;
                }
            }
        }
        Ok(SDecl::Inductive {
            name,
            level_params,
            eff_params,
            declared_eff,
            params,
            ty,
            ctors,
        })
    }

    /// Parse zero or more `(x y : T [@[eff]])` or `{x y : T}` binders.
    fn parse_binders(&mut self) -> Result<Vec<SBinder>, ElabError> {
        let mut out = Vec::new();
        loop {
            let kind = if *self.peek() == TokKind::Sym(Sym::LParen) && self.looks_like_binder(false)
            {
                self.bump();
                BinderKind::Explicit
            } else if *self.peek() == TokKind::Sym(Sym::LBrace) && self.looks_like_binder(true) {
                self.bump();
                BinderKind::Implicit
            } else {
                break;
            };
            let close = if kind == BinderKind::Explicit {
                Sym::RParen
            } else {
                Sym::RBrace
            };
            let mut names = Vec::new();
            while Self::is_ident_not_kw_op(self.peek()) {
                let n = match self.bump() {
                    TokKind::Ident(s) | TokKind::Quoted(s) => s,
                    TokKind::Sym(Sym::Underscore) => String::from("_"),
                    _ => unreachable!(),
                };
                names.push(n);
            }
            if names.is_empty() {
                return self.err("expected binder name");
            }
            let (ty, dom_eff) = if self.eat_type_sep() {
                let t = self.parse_expr()?;
                let eff = if self.eat_sym(Sym::At) {
                    if self.eat_sym(Sym::LBracket) {
                        let e = self.parse_eff_inner()?;
                        self.expect_sym(Sym::RBracket)?;
                        Some(e)
                    } else {
                        Some(self.parse_eff_inner()?)
                    }
                } else {
                    None
                };
                (Some(t), eff)
            } else {
                (None, None)
            };
            self.expect_sym(close)?;
            let role = if kind == BinderKind::Implicit {
                RoleSlot::Domain
            } else {
                RoleSlot::Value
            };
            for name in names {
                out.push(SBinder {
                    name,
                    kind,
                    role,
                    dom_eff: dom_eff.clone(),
                    ty: ty.clone(),
                });
            }
        }
        Ok(out)
    }

    fn looks_like_binder(&self, brace: bool) -> bool {
        self.looks_like_binder_at(self.pos, brace)
    }

    fn looks_like_binder_at(&self, start: usize, brace: bool) -> bool {
        let close = if brace { Sym::RBrace } else { Sym::RParen };
        let mut idx = 1;
        let mut saw_name = false;
        while let Some(tok) = self.toks.get(start + idx) {
            if Self::is_ident_not_kw_op(&tok.kind) {
                saw_name = true;
                idx += 1;
            } else if Self::is_type_sep_kind(&tok.kind) {
                return saw_name;
            } else if matches!(&tok.kind, TokKind::Sym(s) if *s == close) {
                return brace && saw_name;
            } else {
                return false;
            }
        }
        false
    }

    fn looks_like_pi_binder(&self) -> bool {
        let brace = *self.peek() == TokKind::Sym(Sym::LBrace);
        let open = if brace { Sym::LBrace } else { Sym::LParen };
        let close = if brace { Sym::RBrace } else { Sym::RParen };
        if *self.peek() != TokKind::Sym(open) || !self.looks_like_binder(brace) {
            return false;
        }
        // Scan to matching close paren/brace and check if followed by Arrow (`->` / `→` / `即`).
        let mut depth = 0usize;
        let mut idx = 0usize;
        while let Some(tok) = self.toks.get(self.pos + idx) {
            if tok.kind == TokKind::Sym(open) {
                depth += 1;
            } else if tok.kind == TokKind::Sym(close) {
                depth -= 1;
                if depth == 0 {
                    return matches!(
                        self.toks.get(self.pos + idx + 1).map(|t| &t.kind),
                        Some(TokKind::Sym(Sym::Arrow))
                    ) || (self.stop_at_then == 0
                        && matches!(
                            self.toks.get(self.pos + idx + 1).map(|t| &t.kind),
                            Some(TokKind::Kw(Kw::Then))
                        ));
                }
            }
            idx += 1;
        }
        false
    }

    fn looks_like_ru_cond(&self) -> bool {
        if !matches!(self.peek(), TokKind::Ident(s) if s == "如") {
            return false;
        }
        let mut depth = 0usize;
        let mut idx = 1usize;
        while let Some(tok) = self.toks.get(self.pos + idx) {
            match &tok.kind {
                TokKind::Sym(
                    Sym::LParen
                    | Sym::LBrace
                    | Sym::LBracket
                    | Sym::LAngle
                    | Sym::DotLBrace
                    | Sym::AtLBrace,
                ) => depth += 1,
                TokKind::Sym(Sym::RParen | Sym::RBrace | Sym::RBracket | Sym::RAngle) => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokKind::Kw(Kw::Then) if depth == 0 => return true,
                TokKind::Sym(Sym::Semi | Sym::Period | Sym::ColonEq)
                | TokKind::Kw(Kw::Where | Kw::By)
                | TokKind::Eof
                    if depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            idx += 1;
        }
        false
    }

    fn looks_like_exists_binder(&self) -> bool {
        if !matches!(self.peek(), TokKind::Ident(s) if s == "有") {
            return false;
        }
        match self.toks.get(self.pos + 1).map(|t| &t.kind) {
            Some(TokKind::Sym(Sym::LParen)) => self.looks_like_binder_at(self.pos + 1, false),
            Some(TokKind::Sym(Sym::LBrace)) => self.looks_like_binder_at(self.pos + 1, true),
            Some(k) if Self::is_ident_not_kw_op(k) => {
                let mut i = 2usize;
                while let Some(tk) = self.toks.get(self.pos + i).map(|t| &t.kind) {
                    if Self::is_ident_not_kw_op(tk) {
                        i += 1;
                    } else {
                        return Self::is_type_sep_kind(tk) || matches!(tk, TokKind::Sym(Sym::Comma));
                    }
                }
                false
            }
            _ => false,
        }
    }

    pub fn parse_expr(&mut self) -> Result<SExpr, ElabError> {
        self.enter()?;
        let res = self.parse_expr_inner();
        self.leave();
        res
    }

    fn parse_expr_inner(&mut self) -> Result<SExpr, ElabError> {
        if self.eat_kw(Kw::Forall) {
            let mut binders = self.parse_binders()?;
            if binders.is_empty() {
                // Allow unparenthesized `forall x y : T, body` or `凡 甲 乙 为 命，甲 即 乙 即 甲`
                let mut names = Vec::new();
                while Self::is_ident_not_kw_op(self.peek()) {
                    names.push(self.expect_ident()?);
                }
                if names.is_empty() {
                    return self.err("expected binder name after forall/凡");
                }
                let ty = if self.eat_type_sep() {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                for name in names {
                    binders.push(SBinder {
                        name,
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Value,
                        dom_eff: None,
                        ty: ty.clone(),
                    });
                }
            }
            self.expect_sym(Sym::Comma)?;
            let mut body = self.parse_expr()?;
            for b in binders.into_iter().rev() {
                body = SExpr::Pi {
                    binder: Box::new(b),
                    latent_eff: None,
                    cod: Box::new(body),
                };
            }
            return Ok(body);
        }

        if self.eat_kw(Kw::Fun) {
            let mut binders = self.parse_binders()?;
            if binders.is_empty() {
                while matches!(
                    self.peek(),
                    TokKind::Ident(_) | TokKind::Quoted(_) | TokKind::Sym(Sym::Underscore)
                ) {
                    let name = match self.bump() {
                        TokKind::Ident(s) | TokKind::Quoted(s) => s,
                        TokKind::Sym(Sym::Underscore) => String::from("_"),
                        _ => unreachable!(),
                    };
                    binders.push(SBinder {
                        name,
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Value,
                        dom_eff: None,
                        ty: None,
                    });
                }
            }
            if binders.is_empty() {
                return self.err("expected parameter after fun/函/λ");
            }
            let capture_eff = if self.eat_sym(Sym::At) {
                if self.eat_sym(Sym::LBracket) {
                    let e = self.parse_eff_inner()?;
                    self.expect_sym(Sym::RBracket)?;
                    Some(e)
                } else {
                    Some(self.parse_eff_inner()?)
                }
            } else {
                None
            };
            self.expect_sym(Sym::FatArrow)?;
            let mut body = self.parse_expr()?;
            for (i, b) in binders.into_iter().enumerate().rev() {
                body = SExpr::Lam {
                    binder: Box::new(b),
                    capture_eff: if i == 0 { capture_eff.clone() } else { None },
                    body: Box::new(body),
                };
            }
            return Ok(body);
        }

        if self.eat_kw(Kw::Let) {
            let name = self.expect_ident()?;
            let ty = if self.eat_type_sep() {
                Some(Box::new(self.parse_expr()?))
            } else {
                None
            };
            self.expect_sym(Sym::ColonEq)?;
            let val = self.parse_expr()?;
            if !self.eat_kw(Kw::In) && !self.eat_sym(Sym::Semi) && !self.eat_sym(Sym::Dunhao) {
                return self.err("expected 'in', '、', or ';' after let value");
            }
            let body = self.parse_expr()?;
            return Ok(SExpr::Let {
                name,
                ty,
                val: Box::new(val),
                body: Box::new(body),
            });
        }

        if self.looks_like_exists_binder() {
            self.bump();
            let mut binders = self.parse_binders()?;
            if binders.is_empty() {
                let mut names = Vec::new();
                while Self::is_ident_not_kw_op(self.peek()) {
                    names.push(self.expect_ident()?);
                }
                if names.is_empty() {
                    return self.err("expected binder name after 有");
                }
                let ty = if self.eat_type_sep() {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                for name in names {
                    binders.push(SBinder {
                        name,
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Value,
                        dom_eff: None,
                        ty: ty.clone(),
                    });
                }
            }
            self.expect_sym(Sym::Comma)?;
            let mut body = self.parse_expr()?;
            for b in binders.into_iter().rev() {
                let lam = SExpr::Lam {
                    binder: Box::new(b),
                    capture_eff: None,
                    body: Box::new(body),
                };
                body = SExpr::App(
                    Box::new(SExpr::Ident {
                        name: String::from("Exists"),
                        explicit: false,
                        levels: None,
                        effs: None,
                    }),
                    Box::new(lam),
                );
            }
            return Ok(body);
        }

        if self.eat_kw(Kw::If) || self.looks_like_ru_cond() {
            if self.peek() == &TokKind::Ident(String::from("如")) {
                self.bump();
            }
            // `若/如 P1, P2 则 C` -> `P1 -> P2 -> C`
            self.stop_at_then += 1;
            let prems_res = (|| -> Result<Vec<SExpr>, ElabError> {
                let mut prems = vec![self.parse_expr()?];
                while self.eat_sym(Sym::Comma) || self.eat_sym(Sym::And) || self.eat_id("而") {
                    prems.push(self.parse_expr()?);
                }
                Ok(prems)
            })();
            self.stop_at_then -= 1;
            let prems = prems_res?;
            if !self.eat_kw(Kw::Then) {
                return self.err("expected '则' after '若 ...'");
            }
            let mut cod = self.parse_expr()?;
            for p in prems.into_iter().rev() {
                cod = SExpr::Pi {
                    binder: Box::new(SBinder {
                        name: String::from("_"),
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Premise,
                        dom_eff: None,
                        ty: Some(p),
                    }),
                    latent_eff: None,
                    cod: Box::new(cod),
                };
            }
            return Ok(cod);
        }

        if self.eat_kw(Kw::Pre) {
            // `前[P1; P2] ⊩ C`
            self.expect_sym(Sym::LBracket)?;
            let mut prems = Vec::new();
            if !self.eat_sym(Sym::RBracket) {
                loop {
                    prems.push(self.parse_expr()?);
                    if !self.eat_sym(Sym::Semi) && !self.eat_sym(Sym::Dunhao) && !self.eat_sym(Sym::Comma) {
                        break;
                    }
                }
                self.expect_sym(Sym::RBracket)?;
            }
            self.expect_sym(Sym::Turnstile)?;
            let mut cod = self.parse_expr()?;
            for p in prems.into_iter().rev() {
                cod = SExpr::Pi {
                    binder: Box::new(SBinder {
                        name: String::from("_"),
                        kind: BinderKind::Explicit,
                        role: RoleSlot::Premise,
                        dom_eff: None,
                        ty: Some(p),
                    }),
                    latent_eff: None,
                    cod: Box::new(cod),
                };
            }
            return Ok(cod);
        }

        if self.eat_kw(Kw::By) {
            let tacs = self.parse_tactic_block()?;
            return Ok(SExpr::By(tacs));
        }

        if self.eat_kw(Kw::UnifyCheck) {
            self.expect_sym(Sym::LParen)?;
            let lhs = self.parse_expr()?;
            self.expect_sym(Sym::RParen)?;
            self.expect_sym(Sym::LParen)?;
            let rhs = self.parse_expr()?;
            self.expect_sym(Sym::RParen)?;
            self.expect_kw_or_semi(Kw::In)?;
            let body = self.parse_expr()?;
            return Ok(SExpr::UnifyCheck {
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                body: Box::new(body),
            });
        }

        if self.eat_id("由") {
            let dom = self.parse_expr()?;
            self.expect_id("至")?;
            let cod = self.parse_expr()?;
            return Ok(SExpr::Pi {
                binder: Box::new(SBinder {
                    name: String::from("_"),
                    kind: BinderKind::Explicit,
                    role: RoleSlot::Value,
                    dom_eff: None,
                    ty: Some(dom),
                }),
                latent_eff: None,
                cod: Box::new(cod),
            });
        }

        if self.looks_like_pi_binder() {
            let mut binders = self.parse_binders()?;
            let latent_eff = if self.eat_sym(Sym::At) {
                if self.eat_sym(Sym::LBracket) {
                    let e = self.parse_eff_inner()?;
                    self.expect_sym(Sym::RBracket)?;
                    Some(e)
                } else {
                    Some(self.parse_eff_inner()?)
                }
            } else {
                None
            };
            if !self.eat_sym(Sym::Arrow) && !(self.stop_at_then == 0 && self.eat_kw(Kw::Then)) {
                return self.err("expected '->' or '则'");
            }
            let mut cod = self.parse_expr()?;
            let last_idx = binders.len().saturating_sub(1);
            for (i, b) in binders.drain(..).enumerate().rev() {
                cod = SExpr::Pi {
                    binder: Box::new(b),
                    latent_eff: if i == last_idx {
                        latent_eff.clone()
                    } else {
                        None
                    },
                    cod: Box::new(cod),
                };
            }
            return Ok(cod);
        }

        self.parse_arrow()
    }

    fn expect_kw_or_semi(&mut self, kw: Kw) -> Result<(), ElabError> {
        if self.eat_kw(kw) || self.eat_sym(Sym::Semi) {
            Ok(())
        } else {
            self.err(format!("expected {:?} or ';'", kw))
        }
    }

    fn parse_arrow(&mut self) -> Result<SExpr, ElabError> {
        let lhs = self.parse_or()?;
        if self.eat_sym(Sym::Arrow) || (self.stop_at_then == 0 && self.eat_kw(Kw::Then)) {
            let rhs = self.parse_expr()?;
            Ok(SExpr::Pi {
                binder: Box::new(SBinder {
                    name: String::from("_"),
                    kind: BinderKind::Explicit,
                    role: RoleSlot::Value,
                    dom_eff: None,
                    ty: Some(lhs),
                }),
                latent_eff: None,
                cod: Box::new(rhs),
            })
        } else if self.eat_sym(Sym::Iff) {
            let rhs = self.parse_or()?;
            Ok(SExpr::Iff(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<SExpr, ElabError> {
        let mut lhs = self.parse_and()?;
        while self.eat_sym(Sym::Or) {
            let rhs = self.parse_and()?;
            lhs = SExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<SExpr, ElabError> {
        let mut lhs = self.parse_eq()?;
        while self.eat_sym(Sym::And) || self.eat_id("而") {
            let rhs = self.parse_eq()?;
            lhs = SExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_eq(&mut self) -> Result<SExpr, ElabError> {
        let lhs = self.parse_prefix()?;
        if matches!(self.peek(), TokKind::Ident(s) if s == "如")
            && matches!(
                self.toks.get(self.pos + 1).map(|t| &t.kind),
                Some(TokKind::Sym(Sym::LBracket))
            )
        {
            self.bump();
            self.expect_sym(Sym::LBracket)?;
            let proj = self.parse_expr()?;
            self.expect_sym(Sym::RBracket)?;
            let rhs = self.parse_prefix()?;
            return Ok(SExpr::Eq(
                Box::new(SExpr::App(Box::new(proj.clone()), Box::new(lhs))),
                Box::new(SExpr::App(Box::new(proj), Box::new(rhs))),
            ));
        }
        if self.eat_sym(Sym::Eq) {
            let rhs = self.parse_prefix()?;
            Ok(SExpr::Eq(Box::new(lhs), Box::new(rhs)))
        } else if self.eat_sym(Sym::Neq) {
            let rhs = self.parse_prefix()?;
            Ok(SExpr::Not(Box::new(SExpr::Eq(Box::new(lhs), Box::new(rhs)))))
        } else {
            Ok(lhs)
        }
    }

    fn parse_prefix(&mut self) -> Result<SExpr, ElabError> {
        if self.eat_sym(Sym::Not) || self.eat_id("不") {
            let inner = self.parse_prefix()?;
            Ok(SExpr::Not(Box::new(inner)))
        } else {
            self.parse_app()
        }
    }

    fn parse_app(&mut self) -> Result<SExpr, ElabError> {
        let mut head = self.parse_atom()?;
        while self.can_start_atom() {
            let arg = self.parse_atom()?;
            head = SExpr::App(Box::new(head), Box::new(arg));
        }
        Ok(head)
    }

    fn can_start_atom(&self) -> bool {
        match self.peek() {
            TokKind::Ident(s) => {
                if s == "如"
                    && matches!(
                        self.toks.get(self.pos + 1).map(|t| &t.kind),
                        Some(TokKind::Sym(Sym::LBracket))
                    )
                {
                    return false;
                }
                if s == "之"
                    && matches!(
                        self.toks.get(self.pos + 1).map(|t| &t.kind),
                        Some(TokKind::Ident(_) | TokKind::Quoted(_))
                    )
                {
                    return false;
                }
                !matches!(s.as_str(), "为" | "至" | "而" | "不")
                    && !self.looks_like_domain_decl_at(self.pos)
            }
            TokKind::Kw(Kw::Inductive) => !self.looks_like_inductive_decl_at(self.pos),
            TokKind::Quoted(_)
            | TokKind::Num(_)
            | TokKind::Kw(Kw::Prop | Kw::Type | Kw::Sort | Kw::Hole | Kw::Contradict | Kw::Forward)
            | TokKind::Sym(Sym::LParen | Sym::LAngle | Sym::At | Sym::Underscore | Sym::Question) => true,
            _ => false,
        }
    }

    fn parse_atom(&mut self) -> Result<SExpr, ElabError> {
        let mut base = self.parse_atom_base()?;
        loop {
            if (*self.peek() == TokKind::Sym(Sym::Dot)
                || matches!(self.peek(), TokKind::Ident(s) if s == "之"))
                && matches!(
                    self.toks.get(self.pos + 1).map(|t| &t.kind),
                    Some(TokKind::Ident(_) | TokKind::Quoted(_))
                )
            {
                self.bump();
                let field = self.expect_ident()?;
                base = SExpr::Proj(Box::new(base), field);
            } else {
                break;
            }
        }
        Ok(base)
    }

    fn parse_atom_base(&mut self) -> Result<SExpr, ElabError> {
        if self.eat_kw(Kw::Prop) {
            return Ok(SExpr::Sort(SLevel::Zero));
        }
        if self.eat_kw(Kw::Type) {
            let lvl = if matches!(self.peek(), TokKind::Num(_) | TokKind::Sym(Sym::LParen))
                || (matches!(
                    self.peek(),
                    TokKind::Ident(s) if !matches!(s.as_str(), "为" | "至" | "而" | "不" | "缺" | "如")
                ) && !self.looks_like_domain_decl_at(self.pos))
            {
                self.parse_level_atom()?
            } else {
                SLevel::Zero
            };
            return Ok(SExpr::Sort(SLevel::Succ(Box::new(lvl))));
        }
        if self.eat_kw(Kw::Inductive) {
            let lvl = if let TokKind::Num(n) = self.peek().clone() {
                self.bump();
                SLevel::Num(n)
            } else {
                SLevel::Zero
            };
            return Ok(SExpr::Sort(SLevel::Succ(Box::new(lvl))));
        }
        if self.eat_kw(Kw::Sort) {
            let lvl = self.parse_level_atom()?;
            return Ok(SExpr::Sort(lvl));
        }
        if self.eat_sym(Sym::Underscore) {
            return Ok(SExpr::Hole(None));
        }
        if self.eat_sym(Sym::Question) {
            let name = self.expect_ident()?;
            return Ok(SExpr::Hole(Some(name)));
        }
        if self.eat_kw(Kw::Hole) {
            return Ok(SExpr::Hole(Some(String::from("待证"))));
        }
        if self.eat_id("缺") {
            return Ok(SExpr::Hole(Some(String::from("缺"))));
        }
        if self.eat_id("如证") {
            let witness = self.parse_expr()?;
            if !self.eat_kw(Kw::Where) && !self.eat_sym(Sym::Comma) && !self.eat_sym(Sym::ColonEq) {
                return self.err("expected '曰' after witness in '如证 w 曰 pf'");
            }
            let pf = self.parse_expr()?;
            return Ok(SExpr::AnonCtor(vec![witness, pf]));
        }
        if self.eat_id("如") {
            return Ok(SExpr::Hole(Some(String::from("如"))));
        }
        if self.eat_kw(Kw::Contradict) {
            return Ok(SExpr::Ident {
                name: String::from("反"),
                explicit: false,
                levels: None,
                effs: None,
            });
        }
        if self.eat_kw(Kw::Forward) {
            return Ok(SExpr::Ident {
                name: String::from("推"),
                explicit: false,
                levels: None,
                effs: None,
            });
        }
        if self.eat_sym(Sym::LParen) {
            let saved_stop = self.stop_at_then;
            self.stop_at_then = 0;
            let res = (|| -> Result<SExpr, ElabError> {
                let e = self.parse_expr()?;
                if self.eat_type_sep() {
                    let ty = self.parse_expr()?;
                    self.expect_sym(Sym::RParen)?;
                    return Ok(SExpr::Asc(Box::new(e), Box::new(ty)));
                }
                self.expect_sym(Sym::RParen)?;
                Ok(e)
            })();
            self.stop_at_then = saved_stop;
            return res;
        }
        if self.eat_sym(Sym::LAngle) {
            let mut items = Vec::new();
            if !self.eat_sym(Sym::RAngle) {
                loop {
                    items.push(self.parse_expr()?);
                    if !self.eat_sym(Sym::Comma) && !self.eat_sym(Sym::Dunhao) {
                        break;
                    }
                }
                self.expect_sym(Sym::RAngle)?;
            }
            return Ok(SExpr::AnonCtor(items));
        }
        if let TokKind::Num(n) = self.peek().clone() {
            self.bump();
            return Ok(SExpr::NatLit(n));
        }
        let explicit = self.eat_sym(Sym::At);
        match self.peek().clone() {
            TokKind::Ident(name) | TokKind::Quoted(name) => {
                self.bump();
                let levels = if self.eat_sym(Sym::DotLBrace) {
                    let mut ls = Vec::new();
                    if !self.eat_sym(Sym::RBrace) {
                        loop {
                            ls.push(self.parse_level()?);
                            if !self.eat_sym(Sym::Comma) {
                                break;
                            }
                        }
                        self.expect_sym(Sym::RBrace)?;
                    }
                    Some(ls)
                } else {
                    None
                };
                let effs = if self.eat_sym(Sym::AtLBrace) {
                    let mut es = Vec::new();
                    if !self.eat_sym(Sym::RBrace) {
                        loop {
                            es.push(self.parse_eff_inner()?);
                            if !self.eat_sym(Sym::Comma) {
                                break;
                            }
                        }
                        self.expect_sym(Sym::RBrace)?;
                    }
                    Some(es)
                } else {
                    None
                };
                Ok(SExpr::Ident {
                    name,
                    explicit,
                    levels,
                    effs,
                })
            }
            other => Err(ElabError::Syntax {
                pos: self.cur_pos(),
                msg: format!("expected expression atom, found {:?}", other),
            }),
        }
    }

    fn parse_level_atom(&mut self) -> Result<SLevel, ElabError> {
        if self.eat_sym(Sym::LParen) {
            let l = self.parse_level()?;
            self.expect_sym(Sym::RParen)?;
            return Ok(l);
        }
        match self.bump() {
            TokKind::Num(n) => Ok(SLevel::Num(n)),
            TokKind::Ident(s) => Ok(SLevel::Param(s)),
            other => Err(ElabError::Syntax {
                pos: self.cur_pos(),
                msg: format!("expected universe level, found {:?}", other),
            }),
        }
    }

    fn parse_level(&mut self) -> Result<SLevel, ElabError> {
        let mut l = if self.eat_kw(Kw::Succ) {
            SLevel::Succ(Box::new(self.parse_level_atom()?))
        } else if self.eat_kw(Kw::Max) {
            let a = self.parse_level_atom()?;
            let b = self.parse_level_atom()?;
            SLevel::Max(Box::new(a), Box::new(b))
        } else if self.eat_kw(Kw::IMax) {
            let a = self.parse_level_atom()?;
            let b = self.parse_level_atom()?;
            SLevel::IMax(Box::new(a), Box::new(b))
        } else {
            self.parse_level_atom()?
        };
        while self.eat_sym(Sym::Plus) {
            match self.bump() {
                TokKind::Num(n) => {
                    for _ in 0..n {
                        l = SLevel::Succ(Box::new(l));
                    }
                }
                _ => return self.err("expected integer after '+' in universe level"),
            }
        }
        Ok(l)
    }

    fn parse_tactic_block(&mut self) -> Result<Vec<STactic>, ElabError> {
        let braced = self.eat_sym(Sym::LBrace);
        let mut tacs = Vec::new();
        loop {
            while self.eat_sym(Sym::Semi)
                || self.eat_sym(Sym::Bullet)
                || (!braced && self.eat_sym(Sym::Dunhao))
            {}
            if braced && self.eat_sym(Sym::RBrace) {
                break;
            }
            if !braced && self.at_tactic_end() {
                break;
            }
            tacs.push(self.parse_tactic()?);
            if braced {
                if !self.eat_sym(Sym::Semi) {
                    if *self.peek() == TokKind::Sym(Sym::Bullet)
                        || Self::is_tactic_start(self.peek())
                    {
                        continue;
                    }
                    self.expect_sym(Sym::RBrace)?;
                    break;
                }
            } else {
                let sep = self.eat_sym(Sym::Semi) || self.eat_sym(Sym::Dunhao);
                if self.at_tactic_end() {
                    break;
                }
                if !sep
                    && !Self::is_tactic_start(self.peek())
                    && *self.peek() != TokKind::Sym(Sym::Bullet)
                {
                    break;
                }
            }
        }
        Ok(tacs)
    }

    fn at_tactic_end(&self) -> bool {
        matches!(
            self.peek(),
            TokKind::Eof
                | TokKind::Sym(Sym::RBrace | Sym::RParen | Sym::Comma | Sym::Period)
                | TokKind::Kw(
                    Kw::Prelude
                        | Kw::Inductive
                        | Kw::Def
                        | Kw::Theorem
                        | Kw::Partial
                        | Kw::Transparent
                        | Kw::Opaque
                        | Kw::Offer
                        | Kw::Reading
                        | Kw::Import
                        | Kw::Struct
                        | Kw::Class
                        | Kw::Instance
                        | Kw::EndDomain
                )
        ) || self.looks_like_domain_decl_at(self.pos)
            || matches!(self.peek(), TokKind::Ident(s) if s == "止")
    }

    fn parse_tactic(&mut self) -> Result<STactic, ElabError> {
        if self.eat_kw(Kw::Intro) {
            let mut names = Vec::new();
            loop {
                if self.eat_sym(Sym::LBrace) {
                    let n = self.expect_ident()?;
                    self.expect_sym(Sym::RBrace)?;
                    names.push((n, BinderKind::Implicit));
                } else if matches!(
                    self.peek(),
                    TokKind::Ident(_) | TokKind::Quoted(_) | TokKind::Sym(Sym::Underscore)
                ) {
                    let n = match self.bump() {
                        TokKind::Ident(s) | TokKind::Quoted(s) => s,
                        TokKind::Sym(Sym::Underscore) => String::from("_"),
                        _ => unreachable!(),
                    };
                    names.push((n, BinderKind::Explicit));
                } else if matches!(
                    self.peek(),
                    TokKind::Kw(Kw::Forward | Kw::Contradict)
                ) && matches!(
                    self.toks.get(self.pos + 1).map(|t| &t.kind),
                    Some(TokKind::Ident(_) | TokKind::Quoted(_) | TokKind::Sym(Sym::Underscore))
                ) {
                    let n = match self.bump() {
                        TokKind::Kw(Kw::Forward) => String::from("推"),
                        TokKind::Kw(Kw::Contradict) => String::from("反"),
                        _ => unreachable!(),
                    };
                    names.push((n, BinderKind::Explicit));
                } else {
                    break;
                }
            }
            return Ok(STactic::Intro(names));
        }
        if self.eat_kw(Kw::Apply) {
            return Ok(STactic::Apply(self.parse_expr()?));
        }
        if self.eat_kw(Kw::Exact) {
            return Ok(STactic::Exact(self.parse_expr()?));
        }
        if self.eat_kw(Kw::Cases) {
            return Ok(STactic::Cases(self.parse_expr()?));
        }
        if self.eat_kw(Kw::Induction) {
            return Ok(STactic::Induction(self.parse_expr()?));
        }
        if self.eat_kw(Kw::Rfl) {
            return Ok(STactic::Rfl);
        }
        if self.eat_kw(Kw::Decide) {
            return Ok(STactic::Decide);
        }
        if self.eat_kw(Kw::Rewrite) {
            let rev = self.eat_sym(Sym::BackArrow);
            let eq = self.parse_expr()?;
            return Ok(STactic::Rewrite { rev, eq });
        }
        if self.eat_kw(Kw::Unify) {
            let lhs = self.parse_expr()?;
            if !self.eat_kw(Kw::With) && !self.eat_sym(Sym::Comma) && !self.eat_sym(Sym::Eq) {
                return self.err("expected 'with' / '与' / '=' in unify tactic");
            }
            let rhs = self.parse_expr()?;
            return Ok(STactic::Unify(lhs, rhs));
        }
        if self.eat_kw(Kw::Smt) {
            return Ok(STactic::Smt);
        }
        if self.eat_kw(Kw::Simp) {
            let mut lemmas = Vec::new();
            if self.eat_sym(Sym::LBracket) && !self.eat_sym(Sym::RBracket) {
                loop {
                    lemmas.push(self.parse_expr()?);
                    if !self.eat_sym(Sym::Comma) {
                        break;
                    }
                }
                self.expect_sym(Sym::RBracket)?;
            }
            return Ok(STactic::Simp(lemmas));
        }
        if self.eat_kw(Kw::Have) {
            let name = self.expect_ident()?;
            self.expect_type_sep()?;
            let ty = self.parse_expr()?;
            let proof = if self.eat_sym(Sym::ColonEq) {
                Some(self.parse_expr()?)
            } else {
                None
            };
            return Ok(STactic::Have { name, ty, proof });
        }
        if self.eat_kw(Kw::Calc) {
            let close = if self.eat_sym(Sym::LBracket) {
                Some(Sym::RBracket)
            } else if self.eat_sym(Sym::LBrace) {
                Some(Sym::RBrace)
            } else {
                None
            };
            let mut steps = Vec::new();
            loop {
                while self.eat_sym(Sym::Semi) || (close.is_none() && self.eat_sym(Sym::Dunhao)) {}
                if let Some(c) = close {
                    if self.eat_sym(c) {
                        break;
                    }
                } else if self.at_tactic_end() || Self::is_tactic_start(self.peek()) {
                    break;
                }
                let rel = self.parse_expr()?;
                self.expect_sym(Sym::ColonEq)?;
                let pf = self.parse_expr()?;
                steps.push((rel, pf));
                if let Some(c) = close {
                    if !self.eat_sym(Sym::Semi) {
                        self.expect_sym(c)?;
                        break;
                    }
                } else if !self.eat_sym(Sym::Semi) && !self.eat_sym(Sym::Dunhao) {
                    break;
                }
            }
            if steps.is_empty() {
                return self.err("calc / 链 requires at least one step");
            }
            return Ok(STactic::Calc(steps));
        }
        if self.eat_kw(Kw::Rcases) {
            let scrut = self.parse_expr()?;
            let pat = if self.eat_id("为") || self.eat_kw(Kw::Where) || self.eat_kw(Kw::With) {
                Some(self.parse_rcases_pat()?)
            } else {
                None
            };
            return Ok(STactic::Rcases { scrut, pat });
        }
        if self.eat_kw(Kw::Constructor) {
            let mut args = Vec::new();
            while !self.at_tactic_end()
                && !matches!(
                    self.peek(),
                    TokKind::Sym(Sym::Semi | Sym::Dunhao | Sym::Bullet)
                )
                && !Self::is_tactic_start(self.peek())
                && self.can_start_atom()
            {
                args.push(self.parse_atom()?);
            }
            return Ok(STactic::Constructor(args));
        }
        if self.eat_kw(Kw::Forward) {
            let steps = if let TokKind::Num(n) = self.peek().clone() {
                self.bump();
                Some(n)
            } else {
                None
            };
            let mut lemmas = Vec::new();
            if self.eat_sym(Sym::LBracket) && !self.eat_sym(Sym::RBracket) {
                loop {
                    lemmas.push(self.parse_expr()?);
                    if !self.eat_sym(Sym::Comma) && !self.eat_sym(Sym::Dunhao) {
                        break;
                    }
                }
                self.expect_sym(Sym::RBracket)?;
            }
            return Ok(STactic::Forward { steps, lemmas });
        }
        if self.eat_kw(Kw::Contradict) {
            let arg = if self.at_tactic_end()
                || matches!(
                    self.peek(),
                    TokKind::Sym(Sym::Semi | Sym::Dunhao | Sym::Bullet)
                )
                || Self::is_tactic_start(self.peek())
            {
                None
            } else {
                Some(self.parse_expr()?)
            };
            return Ok(STactic::Contradict(arg));
        }
        if self.eat_sym(Sym::Underscore) {
            return Ok(STactic::Exact(SExpr::Hole(None)));
        }
        if self.eat_kw(Kw::Hole) {
            return Ok(STactic::Exact(SExpr::Hole(Some(String::from("待证")))));
        }
        if self.eat_id("缺") {
            return Ok(STactic::Exact(SExpr::Hole(Some(String::from("缺")))));
        }
        if self.eat_id("证有") {
            let mut args = Vec::new();
            while !self.at_tactic_end()
                && !matches!(
                    self.peek(),
                    TokKind::Sym(Sym::Semi | Sym::Dunhao | Sym::Bullet)
                )
                && !Self::is_tactic_start(self.peek())
                && self.can_start_atom()
            {
                args.push(self.parse_atom()?);
            }
            return Ok(STactic::Constructor(args));
        }
        if self.eat_id("对称") {
            if self.at_tactic_end()
                || matches!(
                    self.peek(),
                    TokKind::Sym(Sym::Semi | Sym::Dunhao | Sym::Bullet)
                )
                || Self::is_tactic_start(self.peek())
            {
                return Ok(STactic::Unify(
                    SExpr::Hole(Some(String::from("__wenli5_symm__"))),
                    SExpr::Hole(None),
                ));
            }
            let arg = self.parse_expr()?;
            return Ok(STactic::Unify(
                SExpr::Hole(Some(String::from("__wenli5_symm_arg__"))),
                arg,
            ));
        }
        if self.eat_id("传递") {
            let mid = self.parse_expr()?;
            return Ok(STactic::Unify(
                SExpr::Hole(Some(String::from("__wenli5_trans__"))),
                mid,
            ));
        }
        if self.eat_id("如") {
            return Ok(STactic::Exact(SExpr::Hole(Some(String::from("如")))));
        }
        self.err(format!("expected tactic, found {:?}", self.peek()))
    }

    fn parse_rcases_pat(&mut self) -> Result<RcasesPat, ElabError> {
        let mut alts = vec![self.parse_rcases_seq()?];
        while self.eat_sym(Sym::Pipe) {
            alts.push(self.parse_rcases_seq()?);
        }
        if alts.len() == 1 {
            Ok(alts.pop().unwrap())
        } else {
            Ok(RcasesPat::Alts(alts))
        }
    }

    fn parse_rcases_seq(&mut self) -> Result<RcasesPat, ElabError> {
        let mut items = Vec::new();
        while matches!(
            self.peek(),
            TokKind::Ident(_)
                | TokKind::Quoted(_)
                | TokKind::Sym(
                    Sym::Underscore | Sym::LAngle | Sym::LBracket | Sym::LParen
                )
        ) && !matches!(self.peek(), TokKind::Ident(s) if s == "止")
        {
            items.push(self.parse_rcases_atom()?);
        }
        if items.is_empty() {
            return self.err("expected rcases/拆 pattern");
        }
        if items.len() == 1 {
            Ok(items.pop().unwrap())
        } else {
            Ok(RcasesPat::Tuple(items))
        }
    }

    fn parse_rcases_atom(&mut self) -> Result<RcasesPat, ElabError> {
        let close = if self.eat_sym(Sym::LAngle) {
            Some(Sym::RAngle)
        } else if self.eat_sym(Sym::LBracket) {
            Some(Sym::RBracket)
        } else if self.eat_sym(Sym::LParen) {
            Some(Sym::RParen)
        } else {
            None
        };
        if let Some(c) = close {
            let mut items = Vec::new();
            if !self.eat_sym(c) {
                loop {
                    items.push(self.parse_rcases_pat()?);
                    if !self.eat_sym(Sym::Comma) && !self.eat_sym(Sym::Dunhao) {
                        break;
                    }
                }
                self.expect_sym(c)?;
            }
            return Ok(RcasesPat::Tuple(items));
        }
        Ok(RcasesPat::Name(self.expect_ident()?))
    }
}

pub fn parse_module(src: &str) -> Result<SModule, ElabError> {
    let toks = tokenize(src)?;
    Parser::new(toks).parse_module()
}

pub fn parse_expr(src: &str) -> Result<SExpr, ElabError> {
    let toks = tokenize(src)?;
    Parser::new(toks).parse_single_expr()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn surface_consumes_daoli_spec_keywords_strata_and_holes() {
        assert_eq!(keyword_of("愿景"), Some(Kw::Offer));
        assert_eq!(keyword_of("等链"), Some(Kw::Calc));
        assert_eq!(keyword_of("待证"), Some(Kw::Hole));
        assert_eq!(stratum_of("理"), Some(Stratum::S1));
        assert_eq!(stratum_of("用"), Some(Stratum::S2));
        assert_eq!(stratum_of("愿"), Some(Stratum::S3));
        assert_eq!(stratum_of("读"), Some(Stratum::U));

        let q = parse_expr("?goal_1").expect("?hole parses");
        assert_eq!(q, SExpr::Hole(Some(String::from("goal_1"))));

        let zh_hole = parse_expr("待证").expect("待证 parses as Hole");
        assert_eq!(zh_hole, SExpr::Hole(Some(String::from("待证"))));

        let toks = tokenize("当下 当今 担当 稳当 当且仅当 甲当且仅当乙 甲欲 敢行 相应 适宜 勿失 莫能 当")
            .expect("tokenize compounds, 当且仅当, and bare 当");
        let kinds: Vec<TokKind> = toks.into_iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokKind::Ident(String::from("当下")),
                TokKind::Ident(String::from("当今")),
                TokKind::Ident(String::from("担当")),
                TokKind::Ident(String::from("稳当")),
                TokKind::Sym(Sym::Iff),
                TokKind::Ident(String::from("甲")),
                TokKind::Sym(Sym::Iff),
                TokKind::Ident(String::from("乙")),
                TokKind::Ident(String::from("甲欲")),
                TokKind::Ident(String::from("敢行")),
                TokKind::Ident(String::from("相应")),
                TokKind::Ident(String::from("适宜")),
                TokKind::Ident(String::from("勿失")),
                TokKind::Ident(String::from("莫能")),
                TokKind::Ident(String::from("当")),
                TokKind::Eof,
            ]
        );
    }
}
