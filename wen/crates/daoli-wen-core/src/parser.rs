//! Skin-aware parser from `Wen-Core` tokens into representation-agnostic `Module` AST.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use daoli_kernel_v2::PrecondExpr;

use crate::ast::{
    Binder, CoalesceDecl, CtorAst, Decl, DualName, LevelExpr, MatchArm, Module, PrecondAst, Skin,
    TermExpr, WallTag,
};
use crate::error::WenCoreError;
use crate::lexer::{tokenize, Token, TokenKind};
use crate::skin::{kw, SkinMap};

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
    skin: Skin,
    skin_map: Option<&'a SkinMap>,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token], skin: Skin, skin_map: Option<&'a SkinMap>) -> Self {
        Self {
            tokens,
            pos: 0,
            skin,
            skin_map,
        }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn cur_pos(&self) -> usize {
        self.peek()
            .map(|t| t.pos)
            .unwrap_or_else(|| self.tokens.last().map(|t| t.pos).unwrap_or(0))
    }

    fn err(&self, msg: impl Into<String>) -> WenCoreError {
        WenCoreError::Parse {
            pos: self.cur_pos(),
            msg: msg.into(),
        }
    }

    fn next(&mut self) -> Result<&Token, WenCoreError> {
        let t = self
            .tokens
            .get(self.pos)
            .ok_or_else(|| self.err("unexpected end of input"))?;
        self.pos += 1;
        Ok(t)
    }

    fn expect_kind(&mut self, expected: &TokenKind, label: &str) -> Result<(), WenCoreError> {
        let t = self.next()?;
        if &t.kind == expected {
            Ok(())
        } else {
            Err(WenCoreError::Parse {
                pos: t.pos,
                msg: format!("expected {}, got {:?}", label, t.kind),
            })
        }
    }

    fn expect_atom(&mut self) -> Result<String, WenCoreError> {
        let t = self.next()?;
        match &t.kind {
            TokenKind::Atom(s) => Ok(s.clone()),
            other => Err(WenCoreError::Parse {
                pos: t.pos,
                msg: format!("expected identifier/atom, got {:?}", other),
            }),
        }
    }

    fn expect_str(&mut self) -> Result<String, WenCoreError> {
        let t = self.next()?;
        match &t.kind {
            TokenKind::Str(s) => Ok(s.clone()),
            other => Err(WenCoreError::Parse {
                pos: t.pos,
                msg: format!("expected string literal, got {:?}", other),
            }),
        }
    }

    fn expect_u32(&mut self) -> Result<u32, WenCoreError> {
        let p = self.cur_pos();
        let s = self.expect_atom()?;
        s.parse::<u32>().map_err(|_| WenCoreError::Parse {
            pos: p,
            msg: format!("expected u32 integer, got `{}`", s),
        })
    }

    fn is_kw(&self, s: &str, en_key: &str) -> bool {
        s == kw(en_key, self.skin)
    }

    fn peek_atom_is_kw(&self, en_key: &str) -> bool {
        matches!(self.peek(), Some(Token { kind: TokenKind::Atom(s), .. }) if self.is_kw(s, en_key))
    }

    fn peek_lparen_kw(&self, en_key: &str) -> bool {
        matches!(
            (self.tokens.get(self.pos), self.tokens.get(self.pos + 1)),
            (
                Some(Token { kind: TokenKind::LParen, .. }),
                Some(Token { kind: TokenKind::Atom(s), .. })
            ) if self.is_kw(s, en_key)
        )
    }

    fn parse_dual_name(&mut self) -> Result<DualName, WenCoreError> {
        let p = self.cur_pos();
        let first = self.expect_atom()?;
        if matches!(self.peek(), Some(Token { kind: TokenKind::Bar, .. })) {
            // Inline `zh|en` authoring syntax (SSOT `.wenc` files).
            self.next()?;
            let second = self.expect_atom()?;
            let dual = match self.skin {
                Skin::Zh => DualName::new(first, second),
                Skin::En => DualName::new(second, first),
            };
            if let Some(map) = self.skin_map {
                if let Some(mapped) = map.dual_name(dual.for_skin(self.skin), self.skin) {
                    if mapped != dual {
                        return Err(WenCoreError::Parse {
                            pos: p,
                            msg: format!(
                                "inline dual name `{}|{}` disagrees with external SkinMap `{}|{}`",
                                dual.zh, dual.en, mapped.zh, mapped.en
                            ),
                        });
                    }
                }
            }
            Ok(dual)
        } else if let Some(mapped) = self.skin_map.and_then(|m| m.dual_name(&first, self.skin)) {
            // Pure single-skin name: the other side comes only from the external SkinMap.
            Ok(mapped)
        } else {
            Ok(DualName::same(first))
        }
    }

    fn parse_opt_level_params(&mut self) -> Result<Vec<String>, WenCoreError> {
        if !matches!(self.peek(), Some(Token { kind: TokenKind::LBracket, .. })) {
            return Ok(Vec::new());
        }
        self.next()?;
        let mut params = Vec::new();
        while !matches!(self.peek(), Some(Token { kind: TokenKind::RBracket, .. })) {
            params.push(self.expect_atom()?);
        }
        self.expect_kind(&TokenKind::RBracket, "`]`")?;
        Ok(params)
    }

    fn parse_walls(&mut self) -> Result<Vec<WallTag>, WenCoreError> {
        self.expect_kind(&TokenKind::LParen, "`(` for walls")?;
        let mut walls = Vec::new();
        while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
            let p = self.cur_pos();
            let w = self.expect_atom()?;
            let tag = if self.is_kw(&w, "S1") {
                WallTag::S1
            } else if self.is_kw(&w, "S2") {
                WallTag::S2
            } else if self.is_kw(&w, "S3") {
                WallTag::S3
            } else if self.is_kw(&w, "U") {
                WallTag::U
            } else if self.is_kw(&w, "Eff") {
                WallTag::Eff
            } else {
                return Err(WenCoreError::Parse {
                    pos: p,
                    msg: format!("unknown wall tag `{}`", w),
                });
            };
            walls.push(tag);
        }
        self.expect_kind(&TokenKind::RParen, "`)` after walls")?;
        Ok(walls)
    }

    fn parse_opt_stratum(&mut self) -> Result<Option<u32>, WenCoreError> {
        if !self.peek_lparen_kw("stratum") {
            return Ok(None);
        }
        self.next()?;
        self.next()?;
        let n = self.expect_u32()?;
        self.expect_kind(&TokenKind::RParen, "`)` after stratum")?;
        Ok(Some(n))
    }

    fn parse_opt_precond(&mut self) -> Result<PrecondAst, WenCoreError> {
        if !self.peek_lparen_kw("pre") {
            return Ok(PrecondAst::default());
        }
        self.next()?;
        self.next()?;
        let refines = if matches!(self.peek(), Some(Token { kind: TokenKind::LBracket, .. })) {
            self.next()?;
            let p = self.cur_pos();
            let k = self.expect_atom()?;
            if !self.is_kw(&k, "refines") {
                return Err(WenCoreError::Parse {
                    pos: p,
                    msg: format!("expected `{}` inside pre refine tag", kw("refines", self.skin)),
                });
            }
            let parent = self.expect_atom()?;
            self.expect_kind(&TokenKind::RBracket, "`]`")?;
            Some(parent)
        } else {
            None
        };
        let expr = self.parse_precond_expr()?;
        self.expect_kind(&TokenKind::RParen, "`)` after precondition")?;
        Ok(PrecondAst { refines, expr })
    }

    fn parse_precond_expr(&mut self) -> Result<PrecondExpr, WenCoreError> {
        if self.peek_atom_is_kw("top") {
            self.next()?;
            return Ok(PrecondExpr::Top);
        }
        self.expect_kind(&TokenKind::LParen, "`(` for precondition expr")?;
        let p = self.cur_pos();
        let head = self.expect_atom()?;
        let res = if self.is_kw(&head, "dom_sub") {
            let sub = self.expect_str()?;
            let sup = self.expect_str()?;
            PrecondExpr::DomainSub { sub, sup }
        } else if self.is_kw(&head, "horizon_closed") {
            let window = self.expect_str()?;
            let claim = self.expect_str()?;
            PrecondExpr::HorizonClosed { window, claim }
        } else if self.is_kw(&head, "scale_leq") {
            let lhs = self.expect_str()?;
            let rhs = self.expect_str()?;
            PrecondExpr::ScaleLeq { lhs, rhs }
        } else if self.is_kw(&head, "surgical_iso") {
            let channel = self.expect_str()?;
            let scope = self.expect_str()?;
            PrecondExpr::SurgicalIso { channel, scope }
        } else if self.is_kw(&head, "cover_glued") {
            let atlas = self.expect_str()?;
            PrecondExpr::CoverGlued { atlas }
        } else if self.is_kw(&head, "yuan_permitted") {
            let stance = self.expect_str()?;
            PrecondExpr::YuanPermitted { stance }
        } else if self.is_kw(&head, "p_and") {
            let mut items = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                items.push(self.parse_precond_expr()?);
            }
            PrecondExpr::And(items)
        } else if self.is_kw(&head, "p_or") {
            let mut items = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                items.push(self.parse_precond_expr()?);
            }
            PrecondExpr::Or(items)
        } else if self.is_kw(&head, "refines") {
            let base = self.parse_precond_expr()?;
            let extra = self.parse_precond_expr()?;
            PrecondExpr::Refines {
                base: Box::new(base),
                extra: Box::new(extra),
            }
        } else if self.is_kw(&head, "yu_ledger") {
            let yu_name = self.expect_str()?;
            self.expect_kind(&TokenKind::LBracket, "`[`")?;
            let mut preserved = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RBracket, .. })) {
                preserved.push(self.expect_str()?);
            }
            self.expect_kind(&TokenKind::RBracket, "`]`")?;
            self.expect_kind(&TokenKind::LBracket, "`[`")?;
            let mut discarded = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RBracket, .. })) {
                discarded.push(self.expect_str()?);
            }
            self.expect_kind(&TokenKind::RBracket, "`]`")?;
            PrecondExpr::YuDualLedger {
                yu_name,
                preserved,
                discarded,
            }
        } else {
            return Err(WenCoreError::Parse {
                pos: p,
                msg: format!("unknown precondition operator `{}`", head),
            });
        };
        self.expect_kind(&TokenKind::RParen, "`)`")?;
        Ok(res)
    }

    fn parse_level(&mut self) -> Result<LevelExpr, WenCoreError> {
        let t = self.next()?.clone();
        match t.kind {
            TokenKind::Atom(ref s) => {
                if self.is_kw(s, "L0") {
                    Ok(LevelExpr::Zero)
                } else if let Ok(n) = s.parse::<u32>() {
                    Ok(LevelExpr::Lit(n))
                } else {
                    Ok(LevelExpr::Param(s.clone()))
                }
            }
            TokenKind::LParen => {
                let p = self.cur_pos();
                let op = self.expect_atom()?;
                let lvl = if self.is_kw(&op, "LS") {
                    let inner = self.parse_level()?;
                    LevelExpr::Succ(Box::new(inner))
                } else if self.is_kw(&op, "LMax") {
                    let a = self.parse_level()?;
                    let b = self.parse_level()?;
                    LevelExpr::Max(Box::new(a), Box::new(b))
                } else if self.is_kw(&op, "LIMax") {
                    let a = self.parse_level()?;
                    let b = self.parse_level()?;
                    LevelExpr::IMax(Box::new(a), Box::new(b))
                } else {
                    return Err(WenCoreError::Parse {
                        pos: p,
                        msg: format!("unknown level operator `{}`", op),
                    });
                };
                self.expect_kind(&TokenKind::RParen, "`)` after level")?;
                Ok(lvl)
            }
            other => Err(WenCoreError::Parse {
                pos: t.pos,
                msg: format!("expected universe level, got {:?}", other),
            }),
        }
    }

    fn parse_binder(&mut self) -> Result<Binder, WenCoreError> {
        self.expect_kind(&TokenKind::LBracket, "`[` for binder")?;
        let name = self.expect_atom()?;
        self.expect_kind(&TokenKind::Colon, "`:` in binder")?;
        let ty = self.parse_term()?;
        self.expect_kind(&TokenKind::RBracket, "`]` after binder")?;
        Ok(Binder { name, ty })
    }

    fn parse_binder_list(&mut self) -> Result<Vec<Binder>, WenCoreError> {
        self.expect_kind(&TokenKind::LParen, "`(` for binder list")?;
        let mut binders = Vec::new();
        while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
            binders.push(self.parse_binder()?);
        }
        self.expect_kind(&TokenKind::RParen, "`)` after binder list")?;
        Ok(binders)
    }

    fn parse_term(&mut self) -> Result<TermExpr, WenCoreError> {
        let t = self.next()?.clone();
        match t.kind {
            TokenKind::Atom(ref s) => {
                if self.is_kw(s, "Prop") {
                    Ok(TermExpr::Prop)
                } else {
                    Ok(TermExpr::Ident(s.clone()))
                }
            }
            TokenKind::LParen => {
                let res = self.parse_paren_term()?;
                self.expect_kind(&TokenKind::RParen, "`)`")?;
                Ok(res)
            }
            other => Err(WenCoreError::Parse {
                pos: t.pos,
                msg: format!("expected term, got {:?}", other),
            }),
        }
    }

    fn parse_paren_term(&mut self) -> Result<TermExpr, WenCoreError> {
        if matches!(self.peek(), Some(Token { kind: TokenKind::At, .. })) {
            self.next()?;
            let name = self.expect_atom()?;
            let mut levels = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                levels.push(self.parse_level()?);
            }
            return Ok(TermExpr::ConstInst { name, levels });
        }

        if let Some(Token {
            kind: TokenKind::Atom(s),
            ..
        }) = self.peek().cloned()
        {
            if self.is_kw(&s, "Type") {
                self.next()?;
                let l = self.parse_level()?;
                return Ok(TermExpr::Type(l));
            }
            if self.is_kw(&s, "Sort") {
                self.next()?;
                let l = self.parse_level()?;
                return Ok(TermExpr::Sort(l));
            }
            if self.is_kw(&s, "->") {
                self.next()?;
                let mut items = Vec::new();
                while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                    items.push(self.parse_term()?);
                }
                if items.len() < 2 {
                    return Err(self.err("arrow `->` requires at least 2 terms"));
                }
                let cod = items.pop().unwrap();
                return Ok(TermExpr::Arrow {
                    doms: items,
                    cod: Box::new(cod),
                });
            }
            if self.is_kw(&s, "forall") {
                self.next()?;
                let binders = self.parse_binder_list()?;
                let body = self.parse_term()?;
                return Ok(TermExpr::Forall {
                    binders,
                    body: Box::new(body),
                });
            }
            if self.is_kw(&s, "fun") {
                self.next()?;
                let binders = self.parse_binder_list()?;
                let body = self.parse_term()?;
                return Ok(TermExpr::Fun {
                    binders,
                    body: Box::new(body),
                });
            }
            if self.is_kw(&s, "let") {
                self.next()?;
                self.expect_kind(&TokenKind::LBracket, "`[` in let")?;
                let name = self.expect_atom()?;
                self.expect_kind(&TokenKind::Colon, "`:` in let")?;
                let ty = self.parse_term()?;
                self.expect_kind(&TokenKind::Assign, "`:=` in let")?;
                let val = self.parse_term()?;
                self.expect_kind(&TokenKind::RBracket, "`]` in let")?;
                let body = self.parse_term()?;
                return Ok(TermExpr::Let {
                    name,
                    ty: Box::new(ty),
                    val: Box::new(val),
                    body: Box::new(body),
                });
            }
            if self.is_kw(&s, "match") {
                self.next()?;
                let scrutinee = self.parse_term()?;
                self.expect_kind(&TokenKind::Colon, "`:` before match motive")?;
                let motive = self.parse_term()?;
                let mut arms = Vec::new();
                while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                    self.expect_kind(&TokenKind::LBracket, "`[` for match arm")?;
                    let ctor = self.expect_atom()?;
                    self.expect_kind(&TokenKind::LParen, "`(` for arm binders")?;
                    let mut binders = Vec::new();
                    while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                        binders.push(self.expect_atom()?);
                    }
                    self.expect_kind(&TokenKind::RParen, "`)` after arm binders")?;
                    self.expect_kind(&TokenKind::FatArrow, "`=>` in match arm")?;
                    let body = self.parse_term()?;
                    self.expect_kind(&TokenKind::RBracket, "`]` after match arm")?;
                    arms.push(MatchArm {
                        ctor,
                        binders,
                        body,
                    });
                }
                return Ok(TermExpr::Match {
                    scrutinee: Box::new(scrutinee),
                    motive: Box::new(motive),
                    arms,
                });
            }
            if self.is_kw(&s, "quote") {
                self.next()?;
                let meta_stratum = self.expect_u32()?;
                let target_stratum = self.expect_u32()?;
                let inner = self.parse_term()?;
                return Ok(TermExpr::Quote {
                    meta_stratum,
                    target_stratum,
                    inner: Box::new(inner),
                });
            }
        }

        // Otherwise application `(head arg1 arg2 ...)`
        let head = self.parse_term()?;
        let mut args = Vec::new();
        while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
            args.push(self.parse_term()?);
        }
        if args.is_empty() {
            Ok(head)
        } else {
            Ok(TermExpr::App {
                head: Box::new(head),
                args,
            })
        }
    }

    fn parse_decl(&mut self) -> Result<Decl, WenCoreError> {
        self.expect_kind(&TokenKind::LParen, "`(` for top-level declaration")?;
        let p = self.cur_pos();
        let tag = self.expect_atom()?;

        let decl = if self.is_kw(&tag, "ind") {
            let name = self.parse_dual_name()?;
            let rec_name = self.parse_dual_name()?;
            let level_params = self.parse_opt_level_params()?;
            let walls = self.parse_walls()?;
            let stratum = self.parse_opt_stratum()?;
            let precond = self.parse_opt_precond()?;
            let params = self.parse_binder_list()?;
            self.expect_kind(&TokenKind::Colon, "`:` before inductive sort")?;
            let ty = self.parse_term()?;

            let mut ctors = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                self.expect_kind(&TokenKind::LParen, "`(` for ctor")?;
                let cp = self.cur_pos();
                let ckw = self.expect_atom()?;
                if !self.is_kw(&ckw, "ctor") {
                    return Err(WenCoreError::Parse {
                        pos: cp,
                        msg: format!("expected `{}`, got `{}`", kw("ctor", self.skin), ckw),
                    });
                }
                let cname = self.parse_dual_name()?;
                let fields = self.parse_binder_list()?;
                self.expect_kind(&TokenKind::Colon, "`:` before ctor return type")?;
                let ret_ty = self.parse_term()?;
                self.expect_kind(&TokenKind::RParen, "`)` after ctor")?;
                ctors.push(CtorAst {
                    name: cname,
                    fields,
                    ret_ty,
                });
            }
            Decl::Inductive {
                name,
                rec_name,
                level_params,
                walls,
                stratum,
                precond,
                params,
                ty,
                ctors,
            }
        } else if self.is_kw(&tag, "def") || self.is_kw(&tag, "opaque") {
            let transparent = self.is_kw(&tag, "def");
            let name = self.parse_dual_name()?;
            let level_params = self.parse_opt_level_params()?;
            let walls = self.parse_walls()?;
            let stratum = self.parse_opt_stratum()?;
            let precond = self.parse_opt_precond()?;
            let binders = self.parse_binder_list()?;
            self.expect_kind(&TokenKind::Colon, "`:` before def type")?;
            let ty = self.parse_term()?;
            self.expect_kind(&TokenKind::Assign, "`:=` before def body")?;
            let val = self.parse_term()?;
            Decl::Def {
                name,
                level_params,
                walls,
                stratum,
                precond,
                transparent,
                binders,
                ty,
                val,
            }
        } else if self.is_kw(&tag, "thm") {
            let name = self.parse_dual_name()?;
            let level_params = self.parse_opt_level_params()?;
            let walls = self.parse_walls()?;
            let stratum = self.parse_opt_stratum()?;
            let precond = self.parse_opt_precond()?;
            let binders = self.parse_binder_list()?;
            self.expect_kind(&TokenKind::Colon, "`:` before thm type")?;
            let ty = self.parse_term()?;
            self.expect_kind(&TokenKind::Assign, "`:=` before thm proof")?;
            let proof = self.parse_term()?;
            Decl::Thm {
                name,
                level_params,
                walls,
                stratum,
                precond,
                binders,
                ty,
                proof,
            }
        } else if self.is_kw(&tag, "coalesce") {
            self.expect_kind(&TokenKind::LBracket, "`[` in coalesce")?;
            let (node_id, zh_handle, en_handle) =
                if matches!(self.peek(), Some(Token { kind: TokenKind::Str(_), .. })) {
                    // Pure single-skin handle `[ "handle" ]`, resolved through the SkinMap.
                    let hp = self.cur_pos();
                    let handle = self.expect_str()?;
                    self.expect_kind(&TokenKind::RBracket, "`]` in coalesce")?;
                    let map = self.skin_map.ok_or_else(|| WenCoreError::Parse {
                        pos: hp,
                        msg: format!("pure coalesce handle `{}` requires an external SkinMap", handle),
                    })?;
                    let h = map.coalesce_by_handle(&handle, self.skin).ok_or_else(|| {
                        WenCoreError::Parse {
                            pos: hp,
                            msg: format!("coalesce handle `{}` is not in the external SkinMap", handle),
                        }
                    })?;
                    (h.node_id.clone(), h.zh.clone(), h.en.clone())
                } else {
                    let node_id = self.expect_atom()?;
                    self.expect_kind(&TokenKind::Colon, "`:` in coalesce")?;
                    let h1 = self.expect_str()?;
                    self.expect_kind(&TokenKind::Bar, "`|` in coalesce")?;
                    let h2 = self.expect_str()?;
                    self.expect_kind(&TokenKind::RBracket, "`]` in coalesce")?;
                    match self.skin {
                        Skin::Zh => (node_id, h1, h2),
                        Skin::En => (node_id, h2, h1),
                    }
                };

            self.expect_kind(&TokenKind::LParen, "`(` for owns")?;
            let op = self.cur_pos();
            let okw = self.expect_atom()?;
            if !self.is_kw(&okw, "owns") {
                return Err(WenCoreError::Parse {
                    pos: op,
                    msg: format!("expected `{}`", kw("owns", self.skin)),
                });
            }
            let mut owns = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                owns.push(self.expect_atom()?);
            }
            self.expect_kind(&TokenKind::RParen, "`)` after owns")?;

            self.expect_kind(&TokenKind::LParen, "`(` for laws")?;
            let lp = self.cur_pos();
            let lkw = self.expect_atom()?;
            if !self.is_kw(&lkw, "laws") {
                return Err(WenCoreError::Parse {
                    pos: lp,
                    msg: format!("expected `{}`", kw("laws", self.skin)),
                });
            }
            let mut laws = Vec::new();
            while !matches!(self.peek(), Some(Token { kind: TokenKind::RParen, .. })) {
                laws.push(self.expect_atom()?);
            }
            self.expect_kind(&TokenKind::RParen, "`)` after laws")?;

            Decl::Coalesce(CoalesceDecl {
                node_id,
                zh_handle,
                en_handle,
                owns,
                laws,
            })
        } else {
            return Err(WenCoreError::Parse {
                pos: p,
                msg: format!("unknown top-level declaration `{}`", tag),
            });
        };

        self.expect_kind(&TokenKind::RParen, "`)` closing declaration")?;
        Ok(decl)
    }
}

/// Parse a `Wen-Core` module written in the specified skin (`Skin::Zh` or `Skin::En`).
pub fn parse_module(input: &str, skin: Skin) -> Result<Module, WenCoreError> {
    parse_inner(input, skin, None)
}

/// Parse a standalone pure-skin module (`Skin::Zh` or `Skin::En`, single names, single
/// coalescence handles), recovering the opposite skin only through the external `SkinMap`.
/// Inline `zh|en` dual names remain accepted and are cross-checked against the map.
pub fn parse_module_with_skin_map(
    input: &str,
    skin: Skin,
    skin_map: &SkinMap,
) -> Result<Module, WenCoreError> {
    parse_inner(input, skin, Some(skin_map))
}

fn parse_inner(input: &str, skin: Skin, skin_map: Option<&SkinMap>) -> Result<Module, WenCoreError> {
    let tokens = tokenize(input)?;
    let mut parser = Parser::new(&tokens, skin, skin_map);
    let mut decls = Vec::new();
    while parser.peek().is_some() {
        decls.push(parser.parse_decl()?);
    }
    Ok(Module { decls })
}
