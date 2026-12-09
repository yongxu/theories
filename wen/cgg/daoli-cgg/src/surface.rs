//! Tri-Surface (`Zh` / `Math` / `Ascii`) lossless lexer, parser, and pretty-printer
//! for `CGG-IR v2`.
//!
//! Round-trip invariant: for every supported expression `e` and surface `lang`,
//! `parse(lang, print(lang, e)) == Ok(e)`.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ir::{
    AttitudeMode, CGGExpr, Diagnostic, FiberKind, RedupMode, RoleSlot, SenseTag, Stratum,
    SurfaceLang, Taint, TimeAtom, MAX_AST_DEPTH, MAX_SURFACE_BYTES,
};

#[derive(Clone, Debug, Eq, PartialEq)]
enum TokKind {
    Ident(String),
    Int(u32),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semi,
    At,
    Meet,      // ⊓
    Prod,      // ×
    Arrow,     // →
    Converse,  // ˘
    Not,       // ¬
    Forall,    // ∀
    Exists,    // ∃
    Eof,
}

#[derive(Clone, Debug)]
struct Tok {
    kind: TokKind,
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic()
        || c == '_'
        || (!c.is_ascii()
            && !matches!(
                c,
                '（' | '）'
                    | '【'
                    | '】'
                    | '，'
                    | '：'
                    | '；'
                    | '⊓'
                    | '×'
                    | '→'
                    | '˘'
                    | '¬'
                    | '∀'
                    | '∃'
                    | '⟨'
                    | '⟩'
            ))
}

fn is_ident_cont(c: char) -> bool {
    is_ident_start(c) || c.is_ascii_digit() || matches!(c, '.' | '\'' | '-')
}

fn tokenize(input: &str) -> Result<Vec<Tok>, Diagnostic> {
    if input.len() > MAX_SURFACE_BYTES {
        return Err(Diagnostic::err("E-CGG-LIMIT", "Input exceeds MAX_SURFACE_BYTES"));
    }
    let mut out = Vec::new();
    let chars: Vec<char> = input.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        match c {
            '(' | '（' => {
                out.push(Tok { kind: TokKind::LParen });
                i += 1;
            }
            ')' | '）' => {
                out.push(Tok { kind: TokKind::RParen });
                i += 1;
            }
            '[' | '【' => {
                out.push(Tok { kind: TokKind::LBracket });
                i += 1;
            }
            ']' | '】' => {
                out.push(Tok { kind: TokKind::RBracket });
                i += 1;
            }
            ',' | '，' => {
                out.push(Tok { kind: TokKind::Comma });
                i += 1;
            }
            ':' | '：' => {
                out.push(Tok { kind: TokKind::Colon });
                i += 1;
            }
            ';' | '；' => {
                out.push(Tok { kind: TokKind::Semi });
                i += 1;
            }
            '@' => {
                out.push(Tok { kind: TokKind::At });
                i += 1;
            }
            '⊓' => {
                out.push(Tok { kind: TokKind::Meet });
                i += 1;
            }
            '×' => {
                out.push(Tok { kind: TokKind::Prod });
                i += 1;
            }
            '→' => {
                out.push(Tok { kind: TokKind::Arrow });
                i += 1;
            }
            '˘' => {
                out.push(Tok { kind: TokKind::Converse });
                i += 1;
            }
            '¬' => {
                out.push(Tok { kind: TokKind::Not });
                i += 1;
            }
            '∀' => {
                out.push(Tok { kind: TokKind::Forall });
                i += 1;
            }
            '∃' => {
                out.push(Tok { kind: TokKind::Exists });
                i += 1;
            }
            '0'..='9' => {
                let mut n: u64 = 0;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    n = n * 10 + (chars[i] as u64 - '0' as u64);
                    if n > u32::MAX as u64 {
                        return Err(Diagnostic::err("E-CGG-LIMIT", "Integer literal overflow"));
                    }
                    i += 1;
                }
                out.push(Tok {
                    kind: TokKind::Int(n as u32),
                });
            }
            _ if is_ident_start(c) => {
                let mut s = String::new();
                while i < chars.len() && is_ident_cont(chars[i]) {
                    s.push(chars[i]);
                    i += 1;
                }
                out.push(Tok {
                    kind: TokKind::Ident(s),
                });
            }
            other => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("Unexpected character `{other}`"),
                ));
            }
        }
    }
    out.push(Tok { kind: TokKind::Eof });
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
    lang: SurfaceLang,
}

impl Parser {
    fn peek(&self) -> &TokKind {
        self.toks.get(self.pos).map(|t| &t.kind).unwrap_or(&TokKind::Eof)
    }

    fn peek_n(&self, n: usize) -> &TokKind {
        self.toks
            .get(self.pos + n)
            .map(|t| &t.kind)
            .unwrap_or(&TokKind::Eof)
    }

    fn bump(&mut self) -> TokKind {
        let k = self.peek().clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        k
    }

    fn expect(&mut self, expected: &TokKind) -> Result<(), Diagnostic> {
        let got = self.bump();
        if &got == expected {
            Ok(())
        } else {
            Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Expected {expected:?}, got {got:?}"),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<String, Diagnostic> {
        match self.bump() {
            TokKind::Ident(s) => Ok(s),
            other => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Expected identifier, got {other:?}"),
            )),
        }
    }

    fn expect_u32(&mut self) -> Result<u32, Diagnostic> {
        match self.bump() {
            TokKind::Int(n) => Ok(n),
            other => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Expected integer, got {other:?}"),
            )),
        }
    }

    fn check_depth(depth: usize) -> Result<(), Diagnostic> {
        if depth > MAX_AST_DEPTH {
            Err(Diagnostic::err("E-CGG-LIMIT", "Expression nesting exceeds MAX_AST_DEPTH"))
        } else {
            Ok(())
        }
    }

    fn parse_expr(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        Self::check_depth(depth)?;
        self.parse_imp(depth)
    }

    fn parse_imp(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        if self.lang == SurfaceLang::Zh
            && matches!(self.peek(), TokKind::Ident(s) if s == "若")
            && *self.peek_n(1) != TokKind::At
        {
            self.bump();
            let lhs = self.parse_prod(depth + 1)?;
            match self.bump() {
                TokKind::Ident(s) if s == "则" => {}
                other => {
                    return Err(Diagnostic::err(
                        "E-CGG-SYNTAX",
                        format!("Expected `则`, got {other:?}"),
                    ))
                }
            }
            let rhs = self.parse_imp(depth + 1)?;
            return Ok(CGGExpr::Implies(Box::new(lhs), Box::new(rhs)));
        }
        let lhs = self.parse_prod(depth + 1)?;
        if *self.peek() == TokKind::Arrow {
            self.bump();
            let rhs = self.parse_imp(depth + 1)?;
            return Ok(CGGExpr::Implies(Box::new(lhs), Box::new(rhs)));
        }
        if self.lang == SurfaceLang::Zh && matches!(self.peek(), TokKind::Ident(s) if s == "当且仅当") {
            self.bump();
            let rhs = self.parse_imp(depth + 1)?;
            return Ok(CGGExpr::SenseApp {
                sense: SenseTag::DangJi,
                args: alloc::vec![lhs, rhs],
            });
        }
        Ok(lhs)
    }

    fn parse_prod(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        let mut lhs = self.parse_meet(depth + 1)?;
        loop {
            let is_prod = *self.peek() == TokKind::Prod
                || (self.lang == SurfaceLang::Zh && matches!(self.peek(), TokKind::Ident(s) if s == "与"));
            if !is_prod {
                break;
            }
            self.bump();
            let rhs = self.parse_meet(depth + 1)?;
            lhs = CGGExpr::Prod(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_meet(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        let mut lhs = self.parse_seq(depth + 1)?;
        loop {
            let is_meet = *self.peek() == TokKind::Meet
                || (self.lang == SurfaceLang::Zh && matches!(self.peek(), TokKind::Ident(s) if s == "且"));
            if !is_meet {
                break;
            }
            self.bump();
            let rhs = self.parse_seq(depth + 1)?;
            lhs = CGGExpr::Meet(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_seq(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        let mut lhs = self.parse_not(depth + 1)?;
        loop {
            let is_seq = *self.peek() == TokKind::Semi
                || (self.lang == SurfaceLang::Zh && matches!(self.peek(), TokKind::Ident(s) if s == "而"));
            if !is_seq {
                break;
            }
            self.bump();
            let rhs = self.parse_not(depth + 1)?;
            lhs = CGGExpr::Seq(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_not(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        Self::check_depth(depth)?;
        if *self.peek() == TokKind::Not
            || (self.lang == SurfaceLang::Zh && matches!(self.peek(), TokKind::Ident(s) if s == "非"))
        {
            self.bump();
            let inner = self.parse_not(depth + 1)?;
            return Ok(CGGExpr::Not(Box::new(inner)));
        }
        self.parse_postfix(depth + 1)
    }

    fn parse_postfix(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        let mut expr = self.parse_unary(depth + 1)?;
        loop {
            if *self.peek() == TokKind::Converse
                || (self.lang == SurfaceLang::Zh && matches!(self.peek(), TokKind::Ident(s) if s == "逆"))
            {
                self.bump();
                expr = CGGExpr::Converse(Box::new(expr));
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_unary(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        Self::check_depth(depth)?;
        match self.peek().clone() {
            TokKind::Not => {
                self.bump();
                let inner = self.parse_unary(depth + 1)?;
                Ok(CGGExpr::Not(Box::new(inner)))
            }
            TokKind::Forall => {
                self.bump();
                let var = self.expect_ident()?;
                self.expect(&TokKind::Colon)?;
                let dom = self.parse_expr(depth + 1)?;
                self.expect(&TokKind::Comma)?;
                let body = self.parse_expr(depth + 1)?;
                Ok(CGGExpr::Forall {
                    var,
                    dom: Box::new(dom),
                    body: Box::new(body),
                })
            }
            TokKind::Exists => {
                self.bump();
                let var = self.expect_ident()?;
                self.expect(&TokKind::Colon)?;
                let dom = self.parse_expr(depth + 1)?;
                self.expect(&TokKind::Comma)?;
                let body = self.parse_expr(depth + 1)?;
                Ok(CGGExpr::Exists {
                    var,
                    dom: Box::new(dom),
                    body: Box::new(body),
                })
            }
            TokKind::Ident(ref kw) if kw == "非" && self.lang == SurfaceLang::Zh => {
                self.bump();
                let inner = self.parse_unary(depth + 1)?;
                Ok(CGGExpr::Not(Box::new(inner)))
            }
            TokKind::Ident(ref kw) if kw == "凡" && self.lang == SurfaceLang::Zh => {
                self.bump();
                let var = self.expect_ident()?;
                self.expect(&TokKind::Colon)?;
                let dom = self.parse_expr(depth + 1)?;
                self.expect(&TokKind::Comma)?;
                let body = self.parse_expr(depth + 1)?;
                Ok(CGGExpr::Forall {
                    var,
                    dom: Box::new(dom),
                    body: Box::new(body),
                })
            }
            TokKind::Ident(ref kw) if kw == "有" && self.lang == SurfaceLang::Zh => {
                self.bump();
                let var = self.expect_ident()?;
                self.expect(&TokKind::Colon)?;
                let dom = self.parse_expr(depth + 1)?;
                self.expect(&TokKind::Comma)?;
                let body = self.parse_expr(depth + 1)?;
                Ok(CGGExpr::Exists {
                    var,
                    dom: Box::new(dom),
                    body: Box::new(body),
                })
            }
            _ => self.parse_atom(depth + 1),
        }
    }

    fn parse_paren1(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        self.expect(&TokKind::LParen)?;
        let e = self.parse_expr(depth + 1)?;
        self.expect(&TokKind::RParen)?;
        Ok(e)
    }

    fn parse_paren2(&mut self, depth: usize) -> Result<(CGGExpr, CGGExpr), Diagnostic> {
        self.expect(&TokKind::LParen)?;
        let a = self.parse_expr(depth + 1)?;
        self.expect(&TokKind::Comma)?;
        let b = self.parse_expr(depth + 1)?;
        self.expect(&TokKind::RParen)?;
        Ok((a, b))
    }

    fn parse_paren3(&mut self, depth: usize) -> Result<(CGGExpr, CGGExpr, CGGExpr), Diagnostic> {
        self.expect(&TokKind::LParen)?;
        let a = self.parse_expr(depth + 1)?;
        self.expect(&TokKind::Comma)?;
        let b = self.parse_expr(depth + 1)?;
        self.expect(&TokKind::Comma)?;
        let c = self.parse_expr(depth + 1)?;
        self.expect(&TokKind::RParen)?;
        Ok((a, b, c))
    }

    fn parse_opt_paren_args(&mut self, depth: usize) -> Result<Vec<CGGExpr>, Diagnostic> {
        if *self.peek() != TokKind::LParen {
            return Ok(Vec::new());
        }
        self.bump();
        let mut args = Vec::new();
        args.push(self.parse_expr(depth + 1)?);
        while *self.peek() == TokKind::Comma {
            self.bump();
            args.push(self.parse_expr(depth + 1)?);
        }
        self.expect(&TokKind::RParen)?;
        Ok(args)
    }

    fn parse_bracket_list(&mut self, depth: usize) -> Result<Vec<CGGExpr>, Diagnostic> {
        self.expect(&TokKind::LBracket)?;
        let mut items = Vec::new();
        items.push(self.parse_expr(depth + 1)?);
        while *self.peek() == TokKind::Comma {
            self.bump();
            items.push(self.parse_expr(depth + 1)?);
        }
        self.expect(&TokKind::RBracket)?;
        Ok(items)
    }

    fn parse_sense_after_at(&mut self, glyph: &str, depth: usize) -> Result<CGGExpr, Diagnostic> {
        self.expect(&TokKind::At)?;
        let sense_name = self.expect_ident()?;
        let sense = SenseTag::from_glyph_sense(glyph, &sense_name).ok_or_else(|| {
            Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Unknown sense tag `{glyph}@{sense_name}`"),
            )
        })?;
        let args = self.parse_opt_paren_args(depth)?;
        Ok(CGGExpr::SenseApp { sense, args })
    }

    fn parse_bool_flag(&mut self) -> Result<bool, Diagnostic> {
        let s = self.expect_ident()?;
        match s.as_str() {
            "true" | "rw" | "clean" => Ok(true),
            "false" | "ro" | "locked" => Ok(false),
            _ => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Expected boolean write_access flag (true/false), got `{s}`"),
            )),
        }
    }

    fn parse_taint_bracket(&mut self) -> Result<Taint, Diagnostic> {
        self.expect(&TokKind::LBracket)?;
        let s = self.expect_ident()?;
        let stratum = match s.as_str() {
            "S1" | "s1" => Stratum::S1,
            "S2" | "s2" => Stratum::S2,
            "S3" | "s3" => Stratum::S3,
            "U" | "u" => Stratum::U,
            _ => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("Unknown stratum `{s}`"),
                ))
            }
        };
        let mut taint = Taint {
            stratum,
            offers: alloc::collections::BTreeSet::new(),
            eff_vars: alloc::collections::BTreeSet::new(),
        };
        if *self.peek() == TokKind::Colon {
            self.bump();
            let id = self.expect_u32()?;
            taint.offers.insert(id);
        }
        self.expect(&TokKind::RBracket)?;
        Ok(taint)
    }

    fn expand_zh_morphology(&self, word: &str) -> Option<CGGExpr> {
        let root = |s: &str| CGGExpr::Root {
            name: String::from(s),
            taint: Taint::clean_s1(),
        };
        match word {
            "生生" => Some(CGGExpr::Redup {
                mode: RedupMode::GfpRenewal,
                inner: Box::new(root("生")),
            }),
            "步步" => Some(CGGExpr::Redup {
                mode: RedupMode::TraceInd,
                inner: Box::new(root("步")),
            }),
            "层层" => Some(CGGExpr::Redup {
                mode: RedupMode::ScaleTower,
                inner: Box::new(root("层")),
            }),
            "人人" | "次次" => Some(CGGExpr::Redup {
                mode: RedupMode::EachCount,
                inner: Box::new(root(if word == "人人" { "人" } else { "次" })),
            }),
            "试试" | "探探" => Some(CGGExpr::Redup {
                mode: RedupMode::Tentative,
                inner: Box::new(root(if word == "试试" { "试" } else { "探" })),
            }),
            "化生" => Some(CGGExpr::Seq(
                Box::new(root("化")),
                Box::new(CGGExpr::CodProj(Box::new(root("生")))),
            )),
            "生化" => Some(CGGExpr::Prod(Box::new(root("生")), Box::new(root("化")))),
            // W3F1 M2/M3A Rule 2 unmapped_yet, idiom_drift, closed-vocab 否则, and Wall 3 compounds:
            "如" => Some(CGGExpr::UnmappedYet {
                glyph: String::from("如"),
            }),
            "假如" => Some(CGGExpr::UnmappedFrame {
                left: Box::new(root("假")),
                right: Box::new(CGGExpr::UnmappedYet {
                    glyph: String::from("如"),
                }),
            }),
            "如果" => Some(CGGExpr::UnmappedFrame {
                left: Box::new(CGGExpr::UnmappedYet {
                    glyph: String::from("如"),
                }),
                right: Box::new(root("果")),
            }),
            "如何" => Some(CGGExpr::UnmappedFrame {
                left: Box::new(CGGExpr::UnmappedYet {
                    glyph: String::from("如"),
                }),
                right: Box::new(root("何")),
            }),
            "东西" => Some(CGGExpr::IdiomDrift {
                word: String::from("东西"),
                coord: String::from("domain_entity_carrier"),
            }),
            "马上" => Some(CGGExpr::IdiomDrift {
                word: String::from("马上"),
                coord: String::from("temporal_immediate"),
            }),
            "左右" => Some(CGGExpr::IdiomDrift {
                word: String::from("左右"),
                coord: String::from("approx_neighborhood"),
            }),
            "否则" => Some(CGGExpr::Implies(
                Box::new(CGGExpr::Not(Box::new(root("然")))),
                Box::new(root("则")),
            )),
            "当且仅当" => Some(CGGExpr::SenseApp {
                sense: SenseTag::DangJi,
                args: Vec::new(),
            }),
            "当" => Some(CGGExpr::UnsplitDangClaim {
                token: String::from(word),
            }),
            "常" => Some(CGGExpr::UnsplitChangClaim {
                token: String::from(word),
            }),
            "界盲" => Some(CGGExpr::QuotPack {
                proj: String::from("界盲"),
                inner: Box::new(root("界")),
            }),
            "储耗" => Some(CGGExpr::Prod(Box::new(root("储")), Box::new(root("耗")))),
            "观者" => Some(CGGExpr::Bearer(Box::new(root("观")))),
            "生之" => Some(CGGExpr::RoleApp {
                role: RoleSlot::Patient,
                fn_expr: Box::new(root("生")),
                arg: Box::new(root("之")),
            }),
            _ => {
                let mut chs = word.chars();
                let first = chs.next()?;
                let rest: String = chs.collect();
                if rest.chars().count() == 1 {
                    match first {
                        '能' => Some(CGGExpr::DomProj(Box::new(root(&rest)))),
                        '所' => Some(CGGExpr::CodProj(Box::new(root(&rest)))),
                        '相' => Some(CGGExpr::Mutual(Box::new(root(&rest)))),
                        _ => None,
                    }
                } else {
                    None
                }
            }
        }
    }

    fn parse_atom(&mut self, depth: usize) -> Result<CGGExpr, Diagnostic> {
        Self::check_depth(depth)?;
        match self.bump() {
            TokKind::LParen => {
                let e = self.parse_expr(depth + 1)?;
                self.expect(&TokKind::RParen)?;
                Ok(e)
            }
            TokKind::Ident(kw) => match kw.as_str() {
                "var" | "元" => {
                    self.expect(&TokKind::LParen)?;
                    let v = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::Var(v))
                }
                "root" | "根" => {
                    let taint = if *self.peek() == TokKind::LBracket {
                        self.parse_taint_bracket()?
                    } else {
                        Taint::clean_s1()
                    };
                    self.expect(&TokKind::LParen)?;
                    let name = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::Root { name, taint })
                }
                "seq" => {
                    let (a, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::Seq(Box::new(a), Box::new(b)))
                }
                "meet" => {
                    let (a, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::Meet(Box::new(a), Box::new(b)))
                }
                "prod" => {
                    let (a, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::Prod(Box::new(a), Box::new(b)))
                }
                "converse" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Converse(Box::new(e)))
                }
                "mutual" | "Mutual" | "相" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Mutual(Box::new(e)))
                }
                "guard" | "Guard" | "护" => {
                    let (p, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::Guard {
                        pred: Box::new(p),
                        base: Box::new(b),
                    })
                }
                "restrict" | "Restrict" | "限" => {
                    let (d, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::Restrict {
                        domain: Box::new(d),
                        body: Box::new(b),
                    })
                }
                "dom" | "Dom" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::DomProj(Box::new(e)))
                }
                "能" => {
                    if *self.peek() == TokKind::At {
                        self.parse_sense_after_at("能", depth)
                    } else {
                        let e = self.parse_paren1(depth)?;
                        Ok(CGGExpr::DomProj(Box::new(e)))
                    }
                }
                "cod" | "Cod" | "所" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::CodProj(Box::new(e)))
                }
                "bearer" | "Bearer" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Bearer(Box::new(e)))
                }
                "者" => {
                    if *self.peek() == TokKind::At {
                        self.parse_sense_after_at("者", depth)
                    } else {
                        let e = self.parse_paren1(depth)?;
                        Ok(CGGExpr::Bearer(Box::new(e)))
                    }
                }
                "app" | "Role" | "施" => {
                    self.expect(&TokKind::LBracket)?;
                    let r_str = self.expect_ident()?;
                    let role = RoleSlot::from_str(&r_str).ok_or_else(|| {
                        Diagnostic::err("E-CGG-ROLE-MISSING", format!("Unknown role `{r_str}`"))
                    })?;
                    self.expect(&TokKind::RBracket)?;
                    let (f, a) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::RoleApp {
                        role,
                        fn_expr: Box::new(f),
                        arg: Box::new(a),
                    })
                }
                "class" | "Class" | "类" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::ClassPack(Box::new(e)))
                }
                "cont" | "Cont" | "续" => {
                    let (r, c) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::ContPack {
                        rel: Box::new(r),
                        class: Box::new(c),
                    })
                }
                "closed" | "Closed" | "闭" => {
                    let (r, p) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::ClosedPack {
                        rel: Box::new(r),
                        pred: Box::new(p),
                    })
                }
                "quot" | "Quot" | "凝化" => {
                    self.expect(&TokKind::LBracket)?;
                    let proj = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::QuotPack {
                        proj,
                        inner: Box::new(e),
                    })
                }
                "reify" | "Reify" | "物化" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Reify(Box::new(e)))
                }
                "unfold" | "Unfold" | "展开" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Unfold(Box::new(e)))
                }
                "lift" | "Lift" | "递升" => {
                    let (t, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::MetaLift {
                        transform: Box::new(t),
                        body: Box::new(b),
                    })
                }
                "reach" | "Reach" | "及" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Reach(Box::new(e)))
                }
                "box" | "Box" | "必" => {
                    if *self.peek() == TokKind::LBracket {
                        self.bump();
                        let r = self.parse_expr(depth + 1)?;
                        self.expect(&TokKind::RBracket)?;
                        let p = self.parse_paren1(depth)?;
                        Ok(CGGExpr::BoxModal {
                            rel: Box::new(r),
                            pred: Box::new(p),
                        })
                    } else {
                        let (r, p) = self.parse_paren2(depth)?;
                        Ok(CGGExpr::BoxModal {
                            rel: Box::new(r),
                            pred: Box::new(p),
                        })
                    }
                }
                "dia" | "Dia" | "可" => {
                    if *self.peek() == TokKind::LBracket {
                        self.bump();
                        let r = self.parse_expr(depth + 1)?;
                        self.expect(&TokKind::RBracket)?;
                        let p = self.parse_paren1(depth)?;
                        Ok(CGGExpr::DiaModal {
                            rel: Box::new(r),
                            pred: Box::new(p),
                        })
                    } else {
                        let (r, p) = self.parse_paren2(depth)?;
                        Ok(CGGExpr::DiaModal {
                            rel: Box::new(r),
                            pred: Box::new(p),
                        })
                    }
                }
                "lfp" | "Lfp" | "始" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Lfp(Box::new(e)))
                }
                "gfp" | "Gfp" | "核" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Gfp(Box::new(e)))
                }
                "redup" | "Redup" | "叠" => {
                    self.expect(&TokKind::LBracket)?;
                    let m_str = self.expect_ident()?;
                    let mode = RedupMode::from_str(&m_str).ok_or_else(|| {
                        Diagnostic::err("E-CGG-SYNTAX", format!("Unknown redup mode `{m_str}`"))
                    })?;
                    self.expect(&TokKind::RBracket)?;
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Redup {
                        mode,
                        inner: Box::new(e),
                    })
                }
                "at" | "At" | "位" => {
                    self.expect(&TokKind::LBracket)?;
                    let ctx = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::AtCtx {
                        ctx,
                        inner: Box::new(e),
                    })
                }
                "monitor" | "Monitor" | "验" => {
                    self.expect(&TokKind::LBracket)?;
                    let mon = self.expect_ident()?;
                    self.expect(&TokKind::Comma)?;
                    let horizon = self.expect_u32()?;
                    self.expect(&TokKind::RBracket)?;
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Monitor {
                        mon,
                        horizon,
                        inner: Box::new(e),
                    })
                }
                "offer" | "Offer" | "愿" => {
                    self.expect(&TokKind::LBracket)?;
                    let id = self.expect_u32()?;
                    self.expect(&TokKind::Comma)?;
                    let label = self.expect_ident()?;
                    let mut has_body = false;
                    let mut has_lean_anchors = false;
                    if *self.peek() == TokKind::Comma {
                        self.bump();
                        let flag = self.expect_ident()?;
                        match flag.as_str() {
                            "body" | "has_body" => has_body = true,
                            "anchors" | "lean_anchors" => has_lean_anchors = true,
                            _ => {
                                return Err(Diagnostic::err(
                                    "E-CGG-SYNTAX",
                                    format!("Unknown offer flag `{flag}`"),
                                ))
                            }
                        }
                    }
                    self.expect(&TokKind::RBracket)?;
                    Ok(CGGExpr::OfferNode {
                        id,
                        label,
                        has_body,
                        has_lean_anchors,
                    })
                }
                "forall" => {
                    self.expect(&TokKind::LParen)?;
                    let var = self.expect_ident()?;
                    self.expect(&TokKind::Comma)?;
                    let dom = self.parse_expr(depth + 1)?;
                    self.expect(&TokKind::Comma)?;
                    let body = self.parse_expr(depth + 1)?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::Forall {
                        var,
                        dom: Box::new(dom),
                        body: Box::new(body),
                    })
                }
                "exists" => {
                    self.expect(&TokKind::LParen)?;
                    let var = self.expect_ident()?;
                    self.expect(&TokKind::Comma)?;
                    let dom = self.parse_expr(depth + 1)?;
                    self.expect(&TokKind::Comma)?;
                    let body = self.parse_expr(depth + 1)?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::Exists {
                        var,
                        dom: Box::new(dom),
                        body: Box::new(body),
                    })
                }
                "imp" => {
                    let (a, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::Implies(Box::new(a), Box::new(b)))
                }
                "not" => {
                    let a = self.parse_paren1(depth)?;
                    Ok(CGGExpr::Not(Box::new(a)))
                }
                "self_complete" | "SelfComplete" | "自全" => {
                    self.expect(&TokKind::LParen)?;
                    let target = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::SelfCompleteClaim { target })
                }
                "eternal_cert" | "EternalCert" | "永证" => {
                    self.expect(&TokKind::LBracket)?;
                    let mon = self.expect_ident()?;
                    self.expect(&TokKind::Comma)?;
                    let horizon = self.expect_u32()?;
                    self.expect(&TokKind::RBracket)?;
                    Ok(CGGExpr::EternalCertClaim { mon, horizon })
                }
                "clock_gate" | "ClockGate" | "几" => {
                    let (obs, switch, fail) = self.parse_paren3(depth)?;
                    Ok(CGGExpr::ClockGate {
                        obs: Box::new(obs),
                        switch: Box::new(switch),
                        fail: Box::new(fail),
                    })
                }
                "inf_often" | "InfOften" | "屡" => {
                    let e = self.parse_paren1(depth)?;
                    Ok(CGGExpr::InfOften(Box::new(e)))
                }
                "catalytic_stride" | "CatalyticStride" | "Stride" => {
                    self.expect(&TokKind::LBracket)?;
                    let stride = self.expect_u32()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::CatalyticStride {
                        stride,
                        inner: Box::new(inner),
                    })
                }
                "步步" if *self.peek() == TokKind::LBracket => {
                    self.expect(&TokKind::LBracket)?;
                    let stride = self.expect_u32()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::CatalyticStride {
                        stride,
                        inner: Box::new(inner),
                    })
                }
                "fresh_read" | "FreshRead" | "序读" => {
                    self.expect(&TokKind::LBracket)?;
                    let ctx = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::FreshRead {
                        ctx,
                        inner: Box::new(inner),
                    })
                }
                "stale_read" | "StaleRead" | "陈读" => {
                    self.expect(&TokKind::LBracket)?;
                    let ctx = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::StaleRead {
                        ctx,
                        inner: Box::new(inner),
                    })
                }
                "witness" | "Witness" | "见证" => {
                    self.expect(&TokKind::LBracket)?;
                    let tag = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::WitnessTag {
                        tag,
                        inner: Box::new(inner),
                    })
                }
                "telescope" | "Telescope" | "显束" => {
                    self.expect(&TokKind::LBracket)?;
                    let var = self.expect_ident()?;
                    self.expect(&TokKind::Colon)?;
                    let dom = self.parse_expr(depth + 1)?;
                    self.expect(&TokKind::RBracket)?;
                    let body = self.parse_paren1(depth)?;
                    Ok(CGGExpr::TelescopePack {
                        var,
                        dom: Box::new(dom),
                        body: Box::new(body),
                    })
                }
                "meta_bundle" | "MetaBundle" | "合包" => {
                    self.expect(&TokKind::LBracket)?;
                    let label = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let (left, right) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::MetaBundle {
                        label,
                        left: Box::new(left),
                        right: Box::new(right),
                    })
                }
                "live_handle" | "LiveHandle" | "活柄" => {
                    self.expect(&TokKind::LBracket)?;
                    let ctx = self.expect_ident()?;
                    self.expect(&TokKind::Comma)?;
                    let write_access = self.parse_bool_flag()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::LiveHandle {
                        ctx,
                        write_access,
                        inner: Box::new(inner),
                    })
                }
                "frozen_symbol" | "FrozenSymbol" | "冻符" => {
                    self.expect(&TokKind::LBracket)?;
                    let label = self.expect_ident()?;
                    self.expect(&TokKind::Comma)?;
                    let write_access = self.parse_bool_flag()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::FrozenSymbol {
                        label,
                        write_access,
                        inner: Box::new(inner),
                    })
                }
                "fiber" | "Fiber" | "纤" => {
                    self.expect(&TokKind::LBracket)?;
                    let f_str = self.expect_ident()?;
                    let fiber = FiberKind::from_str(&f_str).ok_or_else(|| {
                        Diagnostic::err("E-CGG-SYNTAX", format!("Unknown fiber `{f_str}`"))
                    })?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::FiberCast {
                        fiber,
                        inner: Box::new(inner),
                    })
                }
                "role_pred" | "RolePred" | "名动" => {
                    let role = self.parse_paren1(depth)?;
                    Ok(CGGExpr::RolePred {
                        role: Box::new(role),
                    })
                }
                "putative" | "Putative" | "意动" => {
                    let (verb, target) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::ValenceAct {
                        mode: AttitudeMode::Putative,
                        verb: Box::new(verb),
                        target: Box::new(target),
                    })
                }
                "causative" | "Causative" | "使动" => {
                    let (verb, target) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::ValenceAct {
                        mode: AttitudeMode::Causative,
                        verb: Box::new(verb),
                        target: Box::new(target),
                    })
                }
                "dist_cross" | "DistCross" | "互文" => {
                    self.expect(&TokKind::LParen)?;
                    let subjects = self.parse_bracket_list(depth)?;
                    self.expect(&TokKind::Comma)?;
                    let predicates = self.parse_bracket_list(depth)?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::DistCross {
                        subjects,
                        predicates,
                    })
                }
                "当且仅当" if self.lang == SurfaceLang::Zh && *self.peek() == TokKind::LParen => {
                    let (a, b) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::SenseApp {
                        sense: SenseTag::DangJi,
                        args: alloc::vec![a, b],
                    })
                }
                "止" | "若" | "用" | "读" | "引" | "假" | "当" | "常" | "Zhi" | "zhi" | "Ruo"
                | "ruo" | "Zhe" | "zhe" | "Neng" | "neng" | "Yong" | "yong" | "Du" | "du"
                | "Yin" | "yin" | "Jia" | "jia" | "Dang" | "dang" | "Chang" | "chang"
                    if *self.peek() == TokKind::At =>
                {
                    self.parse_sense_after_at(&kw, depth)
                }
                "time" | "Time" | "时" if *self.peek() == TokKind::LBracket => {
                    self.expect(&TokKind::LBracket)?;
                    let atom_str = self.expect_ident()?;
                    let atom = TimeAtom::from_str(&atom_str).ok_or_else(|| {
                        Diagnostic::err("E-CGG-SYNTAX", format!("Unknown V4 time atom `{atom_str}`"))
                    })?;
                    self.expect(&TokKind::Comma)?;
                    let marker = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::TimeMark {
                        atom,
                        marker,
                        inner: Box::new(inner),
                    })
                }
                "已" | "曾" | "既"
                    if self.lang == SurfaceLang::Zh && *self.peek() == TokKind::LParen =>
                {
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::TimeMark {
                        atom: TimeAtom::Ji,
                        marker: kw,
                        inner: Box::new(inner),
                    })
                }
                "今" if self.lang == SurfaceLang::Zh && *self.peek() == TokKind::LParen => {
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::TimeMark {
                        atom: TimeAtom::Jin,
                        marker: kw,
                        inner: Box::new(inner),
                    })
                }
                "将" | "未" | "暂"
                    if self.lang == SurfaceLang::Zh && *self.peek() == TokKind::LParen =>
                {
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::TimeMark {
                        atom: TimeAtom::Wei,
                        marker: kw,
                        inner: Box::new(inner),
                    })
                }
                "永" if self.lang == SurfaceLang::Zh && *self.peek() == TokKind::LParen => {
                    let inner = self.parse_paren1(depth)?;
                    Ok(CGGExpr::TimeMark {
                        atom: TimeAtom::Dao,
                        marker: kw,
                        inner: Box::new(inner),
                    })
                }
                "quote" | "Quote" => {
                    self.expect(&TokKind::LBracket)?;
                    let src_level = self.expect_u32()?;
                    self.expect(&TokKind::Comma)?;
                    let tgt_level = self.expect_u32()?;
                    self.expect(&TokKind::RBracket)?;
                    let body = self.parse_paren1(depth)?;
                    Ok(CGGExpr::QuoteGate {
                        src_level,
                        tgt_level,
                        body: Box::new(body),
                    })
                }
                "称" => {
                    self.expect(&TokKind::LBracket)?;
                    let src_level = self.expect_u32()?;
                    if *self.peek() == TokKind::Comma {
                        self.bump();
                        let tgt_level = self.expect_u32()?;
                        self.expect(&TokKind::RBracket)?;
                        let body = self.parse_paren1(depth)?;
                        Ok(CGGExpr::QuoteGate {
                            src_level,
                            tgt_level,
                            body: Box::new(body),
                        })
                    } else {
                        self.expect(&TokKind::RBracket)?;
                        self.expect(&TokKind::LParen)?;
                        match self.expect_ident()?.as_str() {
                            "曰" => {}
                            other => {
                                return Err(Diagnostic::err(
                                    "E-CGG-SYNTAX",
                                    format!("Expected `曰`, got `{other}`"),
                                ))
                            }
                        }
                        self.expect(&TokKind::LBracket)?;
                        let tgt_level = self.expect_u32()?;
                        self.expect(&TokKind::RBracket)?;
                        let body = self.parse_paren1(depth)?;
                        self.expect(&TokKind::RParen)?;
                        Ok(CGGExpr::QuoteGate {
                            src_level,
                            tgt_level,
                            body: Box::new(body),
                        })
                    }
                }
                "unmapped_yet" | "UnmappedYet" | "未映射" => {
                    self.expect(&TokKind::LParen)?;
                    let glyph = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::UnmappedYet { glyph })
                }
                "unmapped_frame" | "UnmappedFrame" | "未映构" => {
                    let (left, right) = self.parse_paren2(depth)?;
                    Ok(CGGExpr::UnmappedFrame {
                        left: Box::new(left),
                        right: Box::new(right),
                    })
                }
                "idiom_drift" | "IdiomDrift" | "习语" => {
                    self.expect(&TokKind::LBracket)?;
                    let coord = self.expect_ident()?;
                    self.expect(&TokKind::RBracket)?;
                    self.expect(&TokKind::LParen)?;
                    let word = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::IdiomDrift { word, coord })
                }
                "unsplit_dang" | "UnsplitDang" => {
                    self.expect(&TokKind::LParen)?;
                    let token = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::UnsplitDangClaim { token })
                }
                "unsplit_chang" | "UnsplitChang" => {
                    self.expect(&TokKind::LParen)?;
                    let token = self.expect_ident()?;
                    self.expect(&TokKind::RParen)?;
                    Ok(CGGExpr::UnsplitChangClaim { token })
                }
                _ => {
                    if *self.peek() == TokKind::At {
                        return self.parse_sense_after_at(&kw, depth);
                    }
                    let taint_opt = if *self.peek() == TokKind::LBracket {
                        Some(self.parse_taint_bracket()?)
                    } else {
                        None
                    };
                    if let Some(taint) = taint_opt {
                        if self.lang == SurfaceLang::Zh && kw == "生生" {
                            return Ok(CGGExpr::Redup {
                                mode: RedupMode::GfpRenewal,
                                inner: Box::new(CGGExpr::Root {
                                    name: String::from("生"),
                                    taint,
                                }),
                            });
                        }
                        return Ok(CGGExpr::Root { name: kw, taint });
                    }
                    let base = if self.lang == SurfaceLang::Zh {
                        self.expand_zh_morphology(&kw).unwrap_or_else(|| CGGExpr::Root {
                            name: kw,
                            taint: Taint::clean_s1(),
                        })
                    } else {
                        CGGExpr::Root {
                            name: kw,
                            taint: Taint::clean_s1(),
                        }
                    };
                    if *self.peek() == TokKind::LParen {
                        let arg = self.parse_paren1(depth)?;
                        Ok(CGGExpr::RoleApp {
                            role: RoleSlot::Subject,
                            fn_expr: Box::new(base),
                            arg: Box::new(arg),
                        })
                    } else {
                        Ok(base)
                    }
                }
            },
            other => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Unexpected token {other:?}"),
            )),
        }
    }
}

pub fn parse(lang: SurfaceLang, input: &str) -> Result<CGGExpr, Diagnostic> {
    let toks = tokenize(input)?;
    let mut p = Parser { toks, pos: 0, lang };
    let expr = p.parse_expr(0)?;
    if *p.peek() != TokKind::Eof {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("Trailing token {:?}", p.peek()),
        ));
    }
    Ok(expr)
}

fn format_taint_bracket(t: &Taint) -> String {
    if let Some(&o) = t.offers.iter().next() {
        format!("[{}:{}]", t.stratum.as_str(), o)
    } else {
        format!("[{}]", t.stratum.as_str())
    }
}

fn is_atomic(e: &CGGExpr) -> bool {
    !matches!(
        e,
        CGGExpr::Seq(..)
            | CGGExpr::Meet(..)
            | CGGExpr::Prod(..)
            | CGGExpr::Implies(..)
            | CGGExpr::Forall { .. }
            | CGGExpr::Exists { .. }
    )
}

fn paren_if(lang: SurfaceLang, e: &CGGExpr) -> String {
    let s = print(lang, e);
    if is_atomic(e) {
        s
    } else {
        format!("({s})")
    }
}

pub fn print(lang: SurfaceLang, expr: &CGGExpr) -> String {
    match (lang, expr) {
        (_, CGGExpr::Var(v)) => match lang {
            SurfaceLang::Zh => format!("元({v})"),
            SurfaceLang::Math | SurfaceLang::Ascii => format!("var({v})"),
        },
        (_, CGGExpr::Root { name, taint }) => {
            if taint.is_clean_s1() {
                name.clone()
            } else {
                let tb = format_taint_bracket(taint);
                match lang {
                    SurfaceLang::Zh => format!("根{tb}({name})"),
                    SurfaceLang::Math | SurfaceLang::Ascii => format!("root{tb}({name})"),
                }
            }
        }
        (SurfaceLang::Ascii, CGGExpr::Seq(a, b)) => {
            format!("seq({}, {})", print(lang, a), print(lang, b))
        }
        (SurfaceLang::Math, CGGExpr::Seq(a, b)) => {
            format!("{} ; {}", paren_if(lang, a), paren_if(lang, b))
        }
        (SurfaceLang::Zh, CGGExpr::Seq(a, b)) => {
            format!("{} 而 {}", paren_if(lang, a), paren_if(lang, b))
        }
        (SurfaceLang::Ascii, CGGExpr::Meet(a, b)) => {
            format!("meet({}, {})", print(lang, a), print(lang, b))
        }
        (SurfaceLang::Math, CGGExpr::Meet(a, b)) => {
            format!("{} ⊓ {}", paren_if(lang, a), paren_if(lang, b))
        }
        (SurfaceLang::Zh, CGGExpr::Meet(a, b)) => {
            format!("{} 且 {}", paren_if(lang, a), paren_if(lang, b))
        }
        (SurfaceLang::Ascii, CGGExpr::Prod(a, b)) => {
            format!("prod({}, {})", print(lang, a), print(lang, b))
        }
        (SurfaceLang::Math, CGGExpr::Prod(a, b)) => {
            format!("{} × {}", paren_if(lang, a), paren_if(lang, b))
        }
        (SurfaceLang::Zh, CGGExpr::Prod(a, b)) => {
            format!("{} 与 {}", paren_if(lang, a), paren_if(lang, b))
        }
        (SurfaceLang::Ascii, CGGExpr::Converse(e)) => format!("converse({})", print(lang, e)),
        (SurfaceLang::Math, CGGExpr::Converse(e)) => format!("{}˘", paren_if(lang, e)),
        (SurfaceLang::Zh, CGGExpr::Converse(e)) => format!("{} 逆", paren_if(lang, e)),
        (SurfaceLang::Ascii, CGGExpr::Mutual(e)) => format!("mutual({})", print(lang, e)),
        (SurfaceLang::Math, CGGExpr::Mutual(e)) => format!("Mutual({})", print(lang, e)),
        (SurfaceLang::Zh, CGGExpr::Mutual(e)) => format!("相({})", print(lang, e)),
        (SurfaceLang::Ascii, CGGExpr::Guard { pred, base }) => {
            format!("guard({}, {})", print(lang, pred), print(lang, base))
        }
        (SurfaceLang::Math, CGGExpr::Guard { pred, base }) => {
            format!("Guard({}, {})", print(lang, pred), print(lang, base))
        }
        (SurfaceLang::Zh, CGGExpr::Guard { pred, base }) => {
            format!("护({}, {})", print(lang, pred), print(lang, base))
        }
        (SurfaceLang::Ascii, CGGExpr::Restrict { domain, body }) => {
            format!("restrict({}, {})", print(lang, domain), print(lang, body))
        }
        (SurfaceLang::Math, CGGExpr::Restrict { domain, body }) => {
            format!("Restrict({}, {})", print(lang, domain), print(lang, body))
        }
        (SurfaceLang::Zh, CGGExpr::Restrict { domain, body }) => {
            format!("限({}, {})", print(lang, domain), print(lang, body))
        }
        (SurfaceLang::Ascii, CGGExpr::DomProj(r)) => format!("dom({})", print(lang, r)),
        (SurfaceLang::Math, CGGExpr::DomProj(r)) => format!("Dom({})", print(lang, r)),
        (SurfaceLang::Zh, CGGExpr::DomProj(r)) => format!("能({})", print(lang, r)),
        (SurfaceLang::Ascii, CGGExpr::CodProj(r)) => format!("cod({})", print(lang, r)),
        (SurfaceLang::Math, CGGExpr::CodProj(r)) => format!("Cod({})", print(lang, r)),
        (SurfaceLang::Zh, CGGExpr::CodProj(r)) => format!("所({})", print(lang, r)),
        (SurfaceLang::Ascii, CGGExpr::Bearer(p)) => format!("bearer({})", print(lang, p)),
        (SurfaceLang::Math, CGGExpr::Bearer(p)) => format!("Bearer({})", print(lang, p)),
        (SurfaceLang::Zh, CGGExpr::Bearer(p)) => format!("者({})", print(lang, p)),
        (SurfaceLang::Ascii, CGGExpr::RoleApp { role, fn_expr, arg }) => {
            format!("app[{}]({}, {})", role.as_str(), print(lang, fn_expr), print(lang, arg))
        }
        (SurfaceLang::Math, CGGExpr::RoleApp { role, fn_expr, arg }) => {
            format!("Role[{}]({}, {})", role.as_str(), print(lang, fn_expr), print(lang, arg))
        }
        (SurfaceLang::Zh, CGGExpr::RoleApp { role, fn_expr, arg }) => {
            format!("施[{}]({}, {})", role.as_str(), print(lang, fn_expr), print(lang, arg))
        }
        (SurfaceLang::Ascii, CGGExpr::ClassPack(e)) => format!("class({})", print(lang, e)),
        (SurfaceLang::Math, CGGExpr::ClassPack(e)) => format!("Class({})", print(lang, e)),
        (SurfaceLang::Zh, CGGExpr::ClassPack(e)) => format!("类({})", print(lang, e)),
        (SurfaceLang::Ascii, CGGExpr::ContPack { rel, class }) => {
            format!("cont({}, {})", print(lang, rel), print(lang, class))
        }
        (SurfaceLang::Math, CGGExpr::ContPack { rel, class }) => {
            format!("Cont({}, {})", print(lang, rel), print(lang, class))
        }
        (SurfaceLang::Zh, CGGExpr::ContPack { rel, class }) => {
            format!("续({}, {})", print(lang, rel), print(lang, class))
        }
        (SurfaceLang::Ascii, CGGExpr::ClosedPack { rel, pred }) => {
            format!("closed({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Math, CGGExpr::ClosedPack { rel, pred }) => {
            format!("Closed({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Zh, CGGExpr::ClosedPack { rel, pred }) => {
            format!("闭({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Ascii, CGGExpr::QuotPack { proj, inner }) => {
            format!("quot[{proj}]({})", print(lang, inner))
        }
        (SurfaceLang::Math, CGGExpr::QuotPack { proj, inner }) => {
            format!("Quot[{proj}]({})", print(lang, inner))
        }
        (SurfaceLang::Zh, CGGExpr::QuotPack { proj, inner }) => {
            format!("凝化[{proj}]({})", print(lang, inner))
        }
        (SurfaceLang::Ascii, CGGExpr::Reify(e)) => format!("reify({})", print(lang, e)),
        (SurfaceLang::Math, CGGExpr::Reify(e)) => format!("Reify({})", print(lang, e)),
        (SurfaceLang::Zh, CGGExpr::Reify(e)) => format!("物化({})", print(lang, e)),
        (SurfaceLang::Ascii, CGGExpr::Unfold(e)) => format!("unfold({})", print(lang, e)),
        (SurfaceLang::Math, CGGExpr::Unfold(e)) => format!("Unfold({})", print(lang, e)),
        (SurfaceLang::Zh, CGGExpr::Unfold(e)) => format!("展开({})", print(lang, e)),
        (SurfaceLang::Ascii, CGGExpr::MetaLift { transform, body }) => {
            format!("lift({}, {})", print(lang, transform), print(lang, body))
        }
        (SurfaceLang::Math, CGGExpr::MetaLift { transform, body }) => {
            format!("Lift({}, {})", print(lang, transform), print(lang, body))
        }
        (SurfaceLang::Zh, CGGExpr::MetaLift { transform, body }) => {
            format!("递升({}, {})", print(lang, transform), print(lang, body))
        }
        (SurfaceLang::Ascii, CGGExpr::Reach(r)) => format!("reach({})", print(lang, r)),
        (SurfaceLang::Math, CGGExpr::Reach(r)) => format!("Reach({})", print(lang, r)),
        (SurfaceLang::Zh, CGGExpr::Reach(r)) => format!("及({})", print(lang, r)),
        (SurfaceLang::Ascii, CGGExpr::BoxModal { rel, pred }) => {
            format!("box({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Math, CGGExpr::BoxModal { rel, pred }) => {
            format!("Box[{}]({})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Zh, CGGExpr::BoxModal { rel, pred }) => {
            format!("必({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Ascii, CGGExpr::DiaModal { rel, pred }) => {
            format!("dia({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Math, CGGExpr::DiaModal { rel, pred }) => {
            format!("Dia[{}]({})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Zh, CGGExpr::DiaModal { rel, pred }) => {
            format!("可({}, {})", print(lang, rel), print(lang, pred))
        }
        (SurfaceLang::Ascii, CGGExpr::Lfp(f)) => format!("lfp({})", print(lang, f)),
        (SurfaceLang::Math, CGGExpr::Lfp(f)) => format!("Lfp({})", print(lang, f)),
        (SurfaceLang::Zh, CGGExpr::Lfp(f)) => format!("始({})", print(lang, f)),
        (SurfaceLang::Ascii, CGGExpr::Gfp(f)) => format!("gfp({})", print(lang, f)),
        (SurfaceLang::Math, CGGExpr::Gfp(f)) => format!("Gfp({})", print(lang, f)),
        (SurfaceLang::Zh, CGGExpr::Gfp(f)) => format!("核({})", print(lang, f)),
        (SurfaceLang::Ascii, CGGExpr::Redup { mode, inner }) => {
            format!("redup[{}]({})", mode.as_str(), print(lang, inner))
        }
        (SurfaceLang::Math, CGGExpr::Redup { mode, inner }) => {
            format!("Redup[{}]({})", mode.as_str(), print(lang, inner))
        }
        (SurfaceLang::Zh, CGGExpr::Redup { mode, inner }) => {
            format!("叠[{}]({})", mode.as_str(), print(lang, inner))
        }
        (SurfaceLang::Ascii, CGGExpr::AtCtx { ctx, inner }) => {
            format!("at[{ctx}]({})", print(lang, inner))
        }
        (SurfaceLang::Math, CGGExpr::AtCtx { ctx, inner }) => {
            format!("At[{ctx}]({})", print(lang, inner))
        }
        (SurfaceLang::Zh, CGGExpr::AtCtx { ctx, inner }) => {
            format!("位[{ctx}]({})", print(lang, inner))
        }
        (SurfaceLang::Ascii, CGGExpr::Monitor { mon, horizon, inner }) => {
            format!("monitor[{mon}, {horizon}]({})", print(lang, inner))
        }
        (SurfaceLang::Math, CGGExpr::Monitor { mon, horizon, inner }) => {
            format!("Monitor[{mon}, {horizon}]({})", print(lang, inner))
        }
        (SurfaceLang::Zh, CGGExpr::Monitor { mon, horizon, inner }) => {
            format!("验[{mon}, {horizon}]({})", print(lang, inner))
        }
        (_, CGGExpr::OfferNode { id, label, has_body, has_lean_anchors }) => {
            let head = match lang {
                SurfaceLang::Ascii => "offer",
                SurfaceLang::Math => "Offer",
                SurfaceLang::Zh => "愿",
            };
            if *has_body {
                format!("{head}[{id}, {label}, body]")
            } else if *has_lean_anchors {
                format!("{head}[{id}, {label}, anchors]")
            } else {
                format!("{head}[{id}, {label}]")
            }
        }
        (SurfaceLang::Ascii, CGGExpr::Forall { var, dom, body }) => {
            format!("forall({var}, {}, {})", print(lang, dom), print(lang, body))
        }
        (SurfaceLang::Math, CGGExpr::Forall { var, dom, body }) => {
            format!("∀ {var} : {}, {}", paren_if(lang, dom), print(lang, body))
        }
        (SurfaceLang::Zh, CGGExpr::Forall { var, dom, body }) => {
            format!("凡 {var} : {}, {}", paren_if(lang, dom), print(lang, body))
        }
        (SurfaceLang::Ascii, CGGExpr::Exists { var, dom, body }) => {
            format!("exists({var}, {}, {})", print(lang, dom), print(lang, body))
        }
        (SurfaceLang::Math, CGGExpr::Exists { var, dom, body }) => {
            format!("∃ {var} : {}, {}", paren_if(lang, dom), print(lang, body))
        }
        (SurfaceLang::Zh, CGGExpr::Exists { var, dom, body }) => {
            format!("有 {var} : {}, {}", paren_if(lang, dom), print(lang, body))
        }
        (SurfaceLang::Ascii, CGGExpr::Implies(a, b)) => {
            format!("imp({}, {})", print(lang, a), print(lang, b))
        }
        (SurfaceLang::Math, CGGExpr::Implies(a, b)) => {
            format!("{} → {}", paren_if(lang, a), print(lang, b))
        }
        (SurfaceLang::Zh, CGGExpr::Implies(a, b)) => {
            format!("若 {} 则 {}", paren_if(lang, a), print(lang, b))
        }
        (SurfaceLang::Ascii, CGGExpr::Not(a)) => format!("not({})", print(lang, a)),
        (SurfaceLang::Math, CGGExpr::Not(a)) => format!("¬{}", paren_if(lang, a)),
        (SurfaceLang::Zh, CGGExpr::Not(a)) => format!("非 {}", paren_if(lang, a)),
        (SurfaceLang::Ascii, CGGExpr::SelfCompleteClaim { target }) => {
            format!("self_complete({target})")
        }
        (SurfaceLang::Math, CGGExpr::SelfCompleteClaim { target }) => {
            format!("SelfComplete({target})")
        }
        (SurfaceLang::Zh, CGGExpr::SelfCompleteClaim { target }) => {
            format!("自全({target})")
        }
        (SurfaceLang::Ascii, CGGExpr::EternalCertClaim { mon, horizon }) => {
            format!("eternal_cert[{mon}, {horizon}]")
        }
        (SurfaceLang::Math, CGGExpr::EternalCertClaim { mon, horizon }) => {
            format!("EternalCert[{mon}, {horizon}]")
        }
        (SurfaceLang::Zh, CGGExpr::EternalCertClaim { mon, horizon }) => {
            format!("永证[{mon}, {horizon}]")
        }
        (_, CGGExpr::ClockGate { obs, switch, fail }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "clock_gate",
                SurfaceLang::Math => "ClockGate",
                SurfaceLang::Zh => "几",
            };
            format!("{kw}({}, {}, {})", print(lang, obs), print(lang, switch), print(lang, fail))
        }
        (_, CGGExpr::InfOften(inner)) => {
            let kw = match lang {
                SurfaceLang::Ascii => "inf_often",
                SurfaceLang::Math => "InfOften",
                SurfaceLang::Zh => "屡",
            };
            format!("{kw}({})", print(lang, inner))
        }
        (_, CGGExpr::CatalyticStride { stride, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "catalytic_stride",
                SurfaceLang::Math => "CatalyticStride",
                SurfaceLang::Zh => "步步",
            };
            format!("{kw}[{stride}]({})", print(lang, inner))
        }
        (_, CGGExpr::FreshRead { ctx, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "fresh_read",
                SurfaceLang::Math => "FreshRead",
                SurfaceLang::Zh => "序读",
            };
            format!("{kw}[{ctx}]({})", print(lang, inner))
        }
        (_, CGGExpr::StaleRead { ctx, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "stale_read",
                SurfaceLang::Math => "StaleRead",
                SurfaceLang::Zh => "陈读",
            };
            format!("{kw}[{ctx}]({})", print(lang, inner))
        }
        (_, CGGExpr::WitnessTag { tag, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "witness",
                SurfaceLang::Math => "Witness",
                SurfaceLang::Zh => "见证",
            };
            format!("{kw}[{tag}]({})", print(lang, inner))
        }
        (_, CGGExpr::TelescopePack { var, dom, body }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "telescope",
                SurfaceLang::Math => "Telescope",
                SurfaceLang::Zh => "显束",
            };
            format!("{kw}[{var} : {}]({})", print(lang, dom), print(lang, body))
        }
        (_, CGGExpr::MetaBundle { label, left, right }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "meta_bundle",
                SurfaceLang::Math => "MetaBundle",
                SurfaceLang::Zh => "合包",
            };
            format!("{kw}[{label}]({}, {})", print(lang, left), print(lang, right))
        }
        (_, CGGExpr::LiveHandle { ctx, write_access, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "live_handle",
                SurfaceLang::Math => "LiveHandle",
                SurfaceLang::Zh => "活柄",
            };
            let flag = if *write_access { "true" } else { "false" };
            format!("{kw}[{ctx}, {flag}]({})", print(lang, inner))
        }
        (_, CGGExpr::FrozenSymbol { label, write_access, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "frozen_symbol",
                SurfaceLang::Math => "FrozenSymbol",
                SurfaceLang::Zh => "冻符",
            };
            let flag = if *write_access { "true" } else { "false" };
            format!("{kw}[{label}, {flag}]({})", print(lang, inner))
        }
        (_, CGGExpr::FiberCast { fiber, inner }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "fiber",
                SurfaceLang::Math => "Fiber",
                SurfaceLang::Zh => "纤",
            };
            format!("{kw}[{}]({})", fiber.as_str(), print(lang, inner))
        }
        (_, CGGExpr::SenseApp { sense, args }) => {
            let head = match lang {
                SurfaceLang::Zh => sense.as_zh(),
                SurfaceLang::Math => sense.as_math(),
                SurfaceLang::Ascii => sense.as_ascii(),
            };
            if args.is_empty() {
                String::from(head)
            } else {
                let rendered: Vec<String> = args.iter().map(|a| print(lang, a)).collect();
                format!("{head}({})", rendered.join(", "))
            }
        }
        (_, CGGExpr::RolePred { role }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "role_pred",
                SurfaceLang::Math => "RolePred",
                SurfaceLang::Zh => "名动",
            };
            format!("{kw}({})", print(lang, role))
        }
        (_, CGGExpr::ValenceAct { mode, verb, target }) => {
            let kw = match (lang, mode) {
                (SurfaceLang::Ascii, AttitudeMode::Putative) => "putative",
                (SurfaceLang::Math, AttitudeMode::Putative) => "Putative",
                (SurfaceLang::Zh, AttitudeMode::Putative) => "意动",
                (SurfaceLang::Ascii, AttitudeMode::Causative) => "causative",
                (SurfaceLang::Math, AttitudeMode::Causative) => "Causative",
                (SurfaceLang::Zh, AttitudeMode::Causative) => "使动",
            };
            format!("{kw}({}, {})", print(lang, verb), print(lang, target))
        }
        (_, CGGExpr::DistCross { subjects, predicates }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "dist_cross",
                SurfaceLang::Math => "DistCross",
                SurfaceLang::Zh => "互文",
            };
            let subs: Vec<String> = subjects.iter().map(|s| print(lang, s)).collect();
            let preds: Vec<String> = predicates.iter().map(|p| print(lang, p)).collect();
            format!("{kw}([{}], [{}])", subs.join(", "), preds.join(", "))
        }
        (
            SurfaceLang::Zh,
            CGGExpr::QuoteGate {
                src_level,
                tgt_level,
                body,
            },
        ) => {
            format!("称[{src_level}](曰[{tgt_level}]({}))", print(lang, body))
        }
        (
            SurfaceLang::Math,
            CGGExpr::QuoteGate {
                src_level,
                tgt_level,
                body,
            },
        ) => {
            format!("Quote[{src_level}, {tgt_level}]({})", print(lang, body))
        }
        (
            SurfaceLang::Ascii,
            CGGExpr::QuoteGate {
                src_level,
                tgt_level,
                body,
            },
        ) => {
            format!("quote[{src_level}, {tgt_level}]({})", print(lang, body))
        }
        (SurfaceLang::Zh, CGGExpr::UnmappedYet { glyph }) => {
            if glyph == "如" {
                glyph.clone()
            } else {
                format!("未映射({glyph})")
            }
        }
        (SurfaceLang::Math, CGGExpr::UnmappedYet { glyph }) => format!("UnmappedYet({glyph})"),
        (SurfaceLang::Ascii, CGGExpr::UnmappedYet { glyph }) => format!("unmapped_yet({glyph})"),
        (_, CGGExpr::UnmappedFrame { left, right }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "unmapped_frame",
                SurfaceLang::Math => "UnmappedFrame",
                SurfaceLang::Zh => "未映构",
            };
            format!("{kw}({}, {})", print(lang, left), print(lang, right))
        }
        (_, CGGExpr::IdiomDrift { word, coord }) => {
            let kw = match lang {
                SurfaceLang::Ascii => "idiom_drift",
                SurfaceLang::Math => "IdiomDrift",
                SurfaceLang::Zh => "习语",
            };
            format!("{kw}[{coord}]({word})")
        }
        (SurfaceLang::Zh, CGGExpr::UnsplitDangClaim { token }) => token.clone(),
        (SurfaceLang::Math, CGGExpr::UnsplitDangClaim { token }) => {
            format!("UnsplitDang({token})")
        }
        (SurfaceLang::Ascii, CGGExpr::UnsplitDangClaim { token }) => {
            format!("unsplit_dang({token})")
        }
        (SurfaceLang::Zh, CGGExpr::TimeMark { atom, marker, inner }) => {
            format!("时[{}, {}]({})", atom.as_zh(), marker, print(lang, inner))
        }
        (SurfaceLang::Math, CGGExpr::TimeMark { atom, marker, inner }) => {
            format!("Time[{}, {}]({})", atom.as_math(), marker, print(lang, inner))
        }
        (SurfaceLang::Ascii, CGGExpr::TimeMark { atom, marker, inner }) => {
            format!("time[{}, {}]({})", atom.as_str(), marker, print(lang, inner))
        }
        (SurfaceLang::Zh, CGGExpr::UnsplitChangClaim { token }) => token.clone(),
        (SurfaceLang::Math, CGGExpr::UnsplitChangClaim { token }) => {
            format!("UnsplitChang({token})")
        }
        (SurfaceLang::Ascii, CGGExpr::UnsplitChangClaim { token }) => {
            format!("unsplit_chang({token})")
        }
    }
}
