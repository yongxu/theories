use alloc::{
    boxed::Box,
    collections::BTreeSet,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel::{
    infer_type_with_ctx, whnf_with_ctx, ConstId, DeclKind, KernelError, Level, RoleSlot, Stratum,
    TaintEffect, Term,
};

use crate::lex::{syn, Sym, Tok};
use crate::resolver::{align_lam, match_pat};
use crate::types::{Binder, Ctx, Dec, DomEntry, GoalError, SelfInd};

impl Dec {
    pub(crate) fn parse_eff(&mut self, eps: &[String]) -> Result<TaintEffect, GoalError> {
        let s = match self.bump() {
            Tok::Id(h) => match h.as_str() {
                "S1" | "理" => Stratum::S1,
                "S2" | "用" => Stratum::S2,
                "S3" | "愿" | "应" => Stratum::S3,
                "U" | "读" => Stratum::U,
                _ => return Err(syn(self.pos, "bad stratum")),
            },
            _ => return Err(syn(self.pos, "expected stratum")),
        };
        let (mut offers, mut evs) = (BTreeSet::new(), BTreeSet::new());
        let mut add = |t: Tok, p: usize| match t {
            Tok::Num(n) => {
                offers.insert(n);
                Ok(())
            }
            Tok::Id(v) => {
                evs.insert(
                    eps.iter()
                        .position(|x| x == &v)
                        .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", v))?
                        as u32,
                );
                Ok(())
            }
            _ => Err(syn(p, "bad @")),
        };
        if self.eat_s(Sym::At) {
            let (p, t) = (self.pos, self.bump());
            add(t, p)?;
        } else if let Some(ts) = self.list(Sym::AtLB, |s| Ok((s.pos, s.bump())))? {
            for (p, t) in ts {
                add(t, p)?;
            }
        }
        if s == Stratum::U && (!offers.is_empty() || !evs.is_empty()) {
            return Err(GoalError::new("E-READ-IMPORT", "[U] offers"));
        }
        if s == Stratum::S1 && !offers.is_empty() {
            return Err(GoalError::new("E-FW2-TAINT-DROP", "[S1] offers"));
        }
        if self.eat_s(Sym::Times) {
            let _ = self.exp_id()?;
        }
        Ok(TaintEffect {
            stratum: s,
            offers,
            eff_vars: evs,
        })
    }

    pub(crate) fn opt_at_eff(&mut self, eps: &[String]) -> Result<(bool, TaintEffect), GoalError> {
        if !self.eat_s(Sym::At) {
            return Ok((false, TaintEffect::clean_s1()));
        }
        Ok((
            true,
            if self.eat_s(Sym::LS) {
                let e = self.parse_eff(eps)?;
                self.exp_s(Sym::RS)?;
                e
            } else {
                self.parse_eff(eps)?
            },
        ))
    }

    pub(crate) fn is_goal_name_tok(t: &Tok) -> bool {
        Self::is_name_tok(t) && !matches!(t, Tok::Id(w) if matches!(w.as_str(), "而" | "不"))
    }

    pub(crate) fn looks_domain_decl_ideal(&self, idx: usize) -> bool {
        let kw = match self.toks.get(idx) {
            Some(Tok::Id(w)) if w == "域" || w == "境" => w.as_str(),
            _ => return false,
        };
        let at_decl_start = idx == 0
            || matches!(
                self.toks.get(idx - 1),
                Some(Tok::S(Sym::Period | Sym::Semi))
            );
        match self.toks.get(idx + 1) {
            Some(t) if Self::is_goal_name_tok(t) => kw == "域" || at_decl_start,
            Some(Tok::S(Sym::DotLB)) => true,
            Some(Tok::S(Sym::LP)) => self.looks_binder_at(idx + 1, false),
            Some(Tok::S(Sym::LB)) => self.looks_binder_at(idx + 1, true),
            _ => false,
        }
    }

    pub(crate) fn is_decl_head_ideal(&self, idx: usize) -> bool {
        self.is_decl_head_at(idx) || self.looks_domain_decl_ideal(idx)
    }

    pub(crate) fn looks_binder(&self, brace: bool) -> bool {
        self.looks_binder_at(self.pos, brace)
    }

    pub(crate) fn looks_binder_at(&self, start: usize, brace: bool) -> bool {
        let (close, mut i, mut seen) = (if brace { Sym::RB } else { Sym::RP }, 1, false);
        while let Some(t) = self.toks.get(start + i) {
            if !self.is_decl_head_at(start + i) && Self::is_goal_name_tok(t) {
                seen = true;
                i += 1;
            } else if Self::is_type_sep(t) {
                return seen;
            } else if matches!(t, Tok::S(s) if *s == close) {
                return brace && seen;
            } else {
                return false;
            }
        }
        false
    }

    pub(crate) fn looks_pi(&self, allow_then_arrow: bool) -> bool {
        let brace = *self.peek() == Tok::S(Sym::LB);
        let (open, close) = if brace {
            (Sym::LB, Sym::RB)
        } else {
            (Sym::LP, Sym::RP)
        };
        if *self.peek() != Tok::S(open) || !self.looks_binder(brace) {
            return false;
        }
        let (mut d, mut i) = (0usize, 0usize);
        while let Some(t) = self.toks.get(self.pos + i) {
            if *t == Tok::S(open) {
                d += 1;
            } else if *t == Tok::S(close) {
                d -= 1;
                if d == 0 {
                    return match self.toks.get(self.pos + i + 1) {
                        Some(Tok::S(Sym::Arr)) => true,
                        Some(Tok::Id(w)) if allow_then_arrow && w == "则" => true,
                        _ => false,
                    };
                }
            }
            i += 1;
        }
        false
    }

    pub(crate) fn parse_binders(
        &mut self,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
    ) -> Result<Vec<Binder>, GoalError> {
        let mut out = Vec::new();
        while (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false))
            || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true))
        {
            let imp = self.bump() == Tok::S(Sym::LB);
            let mut names = Vec::new();
            while Self::is_goal_name_tok(self.peek()) {
                names.push(self.exp_id()?);
            }
            if names.is_empty() {
                return Err(syn(self.pos, "expected binder"));
            }
            self.exp_type_sep()?;
            let dt = self.expr(lps, eps, ctx, si)?;
            let (_, de) = self.opt_at_eff(eps)?;
            de.forbid_reading_u()?;
            self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
            for (ni, n) in names.into_iter().enumerate() {
                let dti = if ni == 0 {
                    dt.clone()
                } else {
                    dt.shift(ni as u32, 0, &mut self.budget)?
                };
                ctx.push((n.clone(), de.clone(), dti.clone(), None));
                out.push((n, imp, role, de.clone(), dti));
            }
        }
        Ok(out)
    }

    pub(crate) fn lvl_atom(&mut self, lps: &[String]) -> Result<Level, GoalError> {
        if self.eat_s(Sym::LP) {
            let l = self.lvl(lps)?;
            self.exp_s(Sym::RP)?;
            return Ok(l);
        }
        match self.bump() {
            Tok::Num(n) => {
                if n > 256 {
                    return Err(GoalError::from(KernelError::LimitMemoryBudget));
                }
                let mut l = Level::Zero;
                for _ in 0..n {
                    l = Level::succ(l);
                }
                Ok(l)
            }
            Tok::Id(s) => Ok(Level::Param(
                lps.iter()
                    .position(|x| x == &s)
                    .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", s))?
                    as u32,
            )),
            _ => Err(syn(self.pos, "expected level")),
        }
    }

    pub(crate) fn lvl(&mut self, lps: &[String]) -> Result<Level, GoalError> {
        let mut l = if self.eat_id(&["succ"]) {
            Level::succ(self.lvl_atom(lps)?)
        } else if self.eat_id(&["max"]) {
            let a = self.lvl_atom(lps)?;
            Level::max(a, self.lvl_atom(lps)?)
        } else if self.eat_id(&["imax"]) {
            let a = self.lvl_atom(lps)?;
            Level::imax(a, self.lvl_atom(lps)?)
        } else {
            self.lvl_atom(lps)?
        };
        while self.eat_s(Sym::Plus) {
            let Tok::Num(n) = self.bump() else {
                return Err(syn(self.pos, "expected int"));
            };
            if n > 256 {
                return Err(GoalError::from(KernelError::LimitMemoryBudget));
            }
            for _ in 0..n {
                l = Level::succ(l);
            }
        }
        Ok(l)
    }

    pub(crate) fn expr(
        &mut self,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
    ) -> Result<Term, GoalError> {
        self.expr_exp(lps, eps, ctx, si, None)
    }

    pub(crate) fn expr_exp(
        &mut self,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
        exp: Option<&Term>,
    ) -> Result<Term, GoalError> {
        self.expr_exp_mode(lps, eps, ctx, si, exp, true)
    }

    fn expr_exp_mode(
        &mut self,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
        exp: Option<&Term>,
        allow_then_arrow: bool,
    ) -> Result<Term, GoalError> {
        self.depth += 1;
        if self.depth > 256 {
            return Err(GoalError::new("E-LIMIT:DEPTH", "parse depth"));
        }
        let res = self.expr_inner(lps, eps, ctx, si, exp, allow_then_arrow);
        self.depth -= 1;
        res
    }

    fn expr_inner(
        &mut self,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
        exp: Option<&Term>,
        allow_then_arrow: bool,
    ) -> Result<Term, GoalError> {
        if self.eat_id(&["forall", "凡"]) {
            let saved = ctx.len();
            let mut bs = self.parse_binders(lps, eps, ctx, si)?;
            if bs.is_empty() {
                let mut names = Vec::new();
                while Self::is_goal_name_tok(self.peek()) {
                    names.push(self.exp_id()?);
                }
                if names.is_empty() {
                    return Err(syn(self.pos, "expected binder"));
                }
                self.exp_type_sep()?;
                let dt = self.expr(lps, eps, ctx, si)?;
                for (ni, n) in names.into_iter().enumerate() {
                    let dti = if ni == 0 {
                        dt.clone()
                    } else {
                        dt.shift(ni as u32, 0, &mut self.budget)?
                    };
                    ctx.push((n.clone(), TaintEffect::clean_s1(), dti.clone(), None));
                    bs.push((n, false, RoleSlot::Value, TaintEffect::clean_s1(), dti));
                }
            }
            self.exp_s(Sym::Com)?;
            let mut body = self.expr(lps, eps, ctx, si)?;
            ctx.truncate(saved);
            for (_, _, r, de, dt) in bs.into_iter().rev() {
                body = Term::Pi {
                    role: r,
                    dom_eff: de,
                    latent_eff: TaintEffect::clean_s1(),
                    dom: Box::new(dt),
                    cod: Box::new(body),
                };
            }
            return Ok(body);
        }
        if self.eat_id(&["fun", "lam", "函"]) {
            let saved = ctx.len();
            let mut bs = self.parse_binders(lps, eps, ctx, si)?;
            let mut next_exp = exp.cloned();
            if bs.is_empty() {
                let mut names = Vec::new();
                while Self::is_goal_name_tok(self.peek()) {
                    names.push(self.exp_id()?);
                }
                if names.is_empty() {
                    return Err(syn(self.pos, "expected typed fun"));
                }
                for n in names {
                    let Some(et) = next_exp.take() else {
                        return Err(syn(self.pos, "expected typed fun"));
                    };
                    let Term::Pi {
                        role,
                        dom_eff,
                        dom,
                        cod,
                        ..
                    } = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &et, &mut self.budget)?
                    else {
                        return Err(syn(self.pos, "expected typed fun"));
                    };
                    let dt = *dom;
                    ctx.push((n.clone(), dom_eff.clone(), dt.clone(), None));
                    bs.push((n, role == RoleSlot::Domain, role, dom_eff, dt));
                    next_exp = Some(*cod);
                }
            } else {
                for _ in &bs {
                    if let Some(et) = next_exp.take() {
                        if let Ok(Term::Pi { cod, .. }) =
                            whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &et, &mut self.budget)
                        {
                            next_exp = Some(*cod);
                        }
                    }
                }
            }
            let (has_cap, cap) = self.opt_at_eff(eps)?;
            cap.forbid_reading_u()?;
            self.exp_s(Sym::FatArr)?;
            let mut body = self.expr_exp(lps, eps, ctx, si, next_exp.as_ref())?;
            let ce = if !has_cap {
                self.cap(ctx, &body)?
            } else {
                cap
            };
            ctx.truncate(saved);
            for (i, (_, _, r, de, dt)) in bs.into_iter().enumerate().rev() {
                body = Term::Lam {
                    role: r,
                    dom_eff: de,
                    capture_eff: if i == 0 {
                        ce.clone()
                    } else {
                        TaintEffect::clean_s1()
                    },
                    dom: Box::new(dt),
                    body: Box::new(body),
                };
            }
            return Ok(body);
        }
        if self.eat_id(&["let", "令"]) {
            let n = self.exp_id()?;
            let ann = if self.eat_type_sep() {
                Some(self.expr(lps, eps, ctx, si)?)
            } else {
                None
            };
            self.exp_s(Sym::ColEq)?;
            let vt = self.expr_exp(lps, eps, ctx, si, ann.as_ref())?;
            let (vty, veff) =
                infer_type_with_ctx(&self.env, &mut Self::kctx(ctx), &vt, &mut self.budget)?;
            let dt = ann.unwrap_or(vty);
            if !self.eat_id(&["in"]) && !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) {
                return Err(syn(self.pos, "expected in/;/、"));
            }
            ctx.push((n, veff, dt.clone(), Some(vt.clone())));
            let bt = self.expr_exp(lps, eps, ctx, si, exp);
            ctx.pop();
            return Ok(Term::Let {
                dom: Box::new(dt),
                val: Box::new(vt),
                body: Box::new(bt?),
            });
        }
        if self.eat_id(&["若", "前", "pre"]) {
            let is_pre = matches!(&self.toks[self.pos - 1], Tok::Id(w) if w != "若");
            let saved = ctx.len();
            let mut ps = Vec::new();
            if is_pre {
                self.exp_s(Sym::LS)?;
                if !self.eat_s(Sym::RS) {
                    loop {
                        ps.push(self.expr(lps, eps, ctx, si)?);
                        if !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) {
                            break;
                        }
                    }
                    self.exp_s(Sym::RS)?;
                }
                self.exp_s(Sym::Turn)?;
            } else {
                ps.push(self.expr_exp_mode(lps, eps, ctx, si, None, false)?);
                while self.eat_s(Sym::Com) || self.eat_s(Sym::And) || self.eat_id(&["而"]) {
                    ps.push(self.expr_exp_mode(lps, eps, ctx, si, None, false)?);
                }
                if !self.eat_id(&["则"]) {
                    return Err(syn(self.pos, "expected 则"));
                }
            }
            for p in &ps {
                ctx.push((String::new(), TaintEffect::clean_s1(), p.clone(), None));
            }
            let mut cod = self.expr_exp_mode(lps, eps, ctx, si, None, allow_then_arrow)?;
            ctx.truncate(saved);
            for p in ps.into_iter().rev() {
                cod = Term::pi_clean(RoleSlot::Premise, p, cod);
            }
            return Ok(cod);
        }
        if self.eat_id(&["由"]) {
            let dom = self.expr(lps, eps, ctx, si)?;
            if !self.eat_id(&["至"]) {
                return Err(syn(self.pos, "expected 至"));
            }
            ctx.push((String::new(), TaintEffect::clean_s1(), dom.clone(), None));
            let cod = self.expr_exp_mode(lps, eps, ctx, si, None, allow_then_arrow);
            ctx.pop();
            return Ok(Term::pi_clean(RoleSlot::Value, dom, cod?));
        }
        if self.looks_pi(allow_then_arrow) {
            let saved = ctx.len();
            let bs = self.parse_binders(lps, eps, ctx, si)?;
            let (_, lat) = self.opt_at_eff(eps)?;
            lat.forbid_reading_u()?;
            if !self.eat_s(Sym::Arr) && !(allow_then_arrow && self.eat_id(&["则"])) {
                return Err(syn(self.pos, "expected '->' or '则'"));
            }
            let mut cod = self.expr_exp_mode(lps, eps, ctx, si, None, allow_then_arrow)?;
            ctx.truncate(saved);
            let last = bs.len().saturating_sub(1);
            for (i, (_, _, r, de, dt)) in bs.into_iter().enumerate().rev() {
                cod = Term::Pi {
                    role: r,
                    dom_eff: de,
                    latent_eff: if i == last {
                        lat.clone()
                    } else {
                        TaintEffect::clean_s1()
                    },
                    dom: Box::new(dt),
                    cod: Box::new(cod),
                };
            }
            return Ok(cod);
        }
        let lhs = self.bin(0, lps, eps, ctx, si, exp)?;
        if self.eat_s(Sym::Arr) || (allow_then_arrow && self.eat_id(&["则"])) {
            ctx.push((String::new(), TaintEffect::clean_s1(), lhs.clone(), None));
            let c = self.expr_exp_mode(lps, eps, ctx, si, None, allow_then_arrow);
            ctx.pop();
            Ok(Term::pi_clean(RoleSlot::Value, lhs, c?))
        } else if self.eat_s(Sym::Iff) {
            let rhs = self.bin(0, lps, eps, ctx, si, None)?;
            let (r1, l1) = (
                rhs.shift(1, 0, &mut self.budget)?,
                lhs.shift(1, 0, &mut self.budget)?,
            );
            Ok(Term::app(
                Term::app(
                    Term::const_simple(28),
                    Term::pi_clean(RoleSlot::Premise, lhs, r1),
                ),
                Term::pi_clean(RoleSlot::Premise, rhs, l1),
            ))
        } else {
            Ok(lhs)
        }
    }

    fn combine_and_or_prod(&mut self, ctx: &Ctx, l: Term, r: Term) -> Result<Term, GoalError> {
        let mut kc = Self::kctx(ctx);
        if let (Ok((lty, _)), Ok((rty, _))) = (
            infer_type_with_ctx(&self.env, &mut kc, &l, &mut self.budget),
            infer_type_with_ctx(&self.env, &mut kc, &r, &mut self.budget),
        ) {
            if let (Ok(Term::Sort(Level::Succ(u))), Ok(Term::Sort(Level::Succ(v)))) = (
                whnf_with_ctx(&self.env, &mut kc, &lty, &mut self.budget),
                whnf_with_ctx(&self.env, &mut kc, &rty, &mut self.budget),
            ) {
                for pname in ["Prod", "积"] {
                    if let Some(&pid) = self.names.get(pname) {
                        if let Some(d) = self.env.get(pid) {
                            if matches!(&d.kind, DeclKind::Inductive(info) if info.num_params == 2 && info.ctor_ids.len() == 1)
                            {
                                let lvls = if d.level_params == 2 {
                                    vec![*u, *v]
                                } else {
                                    vec![]
                                };
                                return Ok(Term::mk_apps(
                                    Term::const_with(pid, lvls, vec![]),
                                    vec![l, r],
                                    &mut self.budget,
                                )?);
                            }
                        }
                    }
                }
            }
        }
        Ok(Term::app(Term::app(Term::const_simple(28), l), r))
    }

    fn bin(
        &mut self,
        prec: u8,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
        exp: Option<&Term>,
    ) -> Result<Term, GoalError> {
        if prec == 2 {
            let lt = if self.eat_s(Sym::Not) || self.eat_id(&["不"]) {
                Term::pi_clean(
                    RoleSlot::Premise,
                    self.bin(2, lps, eps, ctx, si, None)?,
                    Term::const_simple(
                        *self
                            .names
                            .get("DFalse")
                            .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?,
                    ),
                )
            } else {
                self.atom(lps, eps, ctx, si, true, exp)?
            };
            let is_neq = self.eat_s(Sym::Neq);
            if !is_neq && !self.eat_s(Sym::Eq) {
                return Ok(lt);
            }
            let rt = self.bin(2, lps, eps, ctx, si, None)?;
            let eq_id = *self
                .names
                .get("DEq")
                .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DEq"))?;
            let mut kc = Self::kctx(ctx);
            let (lty, _) = infer_type_with_ctx(&self.env, &mut kc, &lt, &mut self.budget)?;
            let (st, _) = infer_type_with_ctx(&self.env, &mut kc, &lty, &mut self.budget)?;
            let Term::Sort(u) = whnf_with_ctx(&self.env, &mut kc, &st, &mut self.budget)? else {
                return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Eq not sort"));
            };
            let eq_t = Term::mk_apps(
                Term::const_with(eq_id, vec![u], vec![]),
                vec![lty, lt, rt],
                &mut self.budget,
            )?;
            if is_neq {
                let fid = *self
                    .names
                    .get("DFalse")
                    .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                return Ok(Term::pi_clean(
                    RoleSlot::Premise,
                    eq_t,
                    Term::const_simple(fid),
                ));
            }
            return Ok(eq_t);
        }
        if prec == 0 {
            let mut l = self.bin(1, lps, eps, ctx, si, exp)?;
            while self.eat_s(Sym::Or) {
                l = Term::app(
                    Term::app(Term::const_simple(31), l),
                    self.bin(1, lps, eps, ctx, si, None)?,
                );
            }
            return Ok(l);
        }
        let mut l = self.bin(2, lps, eps, ctx, si, exp)?;
        while self.eat_s(Sym::And) || self.eat_id(&["而"]) {
            let r = self.bin(2, lps, eps, ctx, si, None)?;
            l = self.combine_and_or_prod(ctx, l, r)?;
        }
        Ok(l)
    }

    fn can_atom(&self) -> bool {
        match self.peek() {
            Tok::Id(w) => {
                !matches!(
                    w.as_str(),
                    "in" | "则"
                        | "而"
                        | "不"
                        | "with"
                        | "与"
                        | "where"
                        | "曰"
                        | "by"
                        | "证"
                        | "以证"
                        | "为"
                        | "至"
                        | "止"
                        | "出域"
                        | "end_domain"
                        | "prelude"
                        | "序"
                        | "引入序"
                        | "inductive"
                        | "归纳"
                        | "def"
                        | "fn"
                        | "定义"
                        | "定"
                        | "名"
                        | "术"
                        | "函"
                        | "theorem"
                        | "定理"
                        | "律"
                        | "partial"
                        | "偏"
                        | "transparent"
                        | "透明"
                        | "opaque"
                        | "不透明"
                        | "offer"
                        | "愿"
                        | "reading"
                        | "读"
                        | "归图"
                        | "构"
                        | "类"
                ) && !self.looks_ind_decl_at(self.pos)
                    && !self.looks_domain_decl_ideal(self.pos)
            }
            Tok::Num(_) | Tok::S(Sym::LP | Sym::LAngle | Sym::At | Sym::Und) => true,
            _ => false,
        }
    }

    fn parse_anon_ctor_spans(&mut self) -> Result<Vec<(usize, usize)>, GoalError> {
        let mut spans = Vec::new();
        if !self.eat_s(Sym::RAngle) {
            loop {
                let s = self.pos;
                let (mut pd, mut bd, mut sd, mut ad) = (0usize, 0usize, 0usize, 0usize);
                while *self.peek() != Tok::Eof {
                    if pd == 0
                        && bd == 0
                        && sd == 0
                        && ad == 0
                        && matches!(
                            self.peek(),
                            Tok::S(Sym::Com | Sym::Dunhao | Sym::RAngle)
                        )
                    {
                        break;
                    }
                    match self.bump() {
                        Tok::S(Sym::LP) => pd += 1,
                        Tok::S(Sym::RP) => {
                            if pd == 0 {
                                return Err(syn(self.pos, "unmatched )"));
                            }
                            pd -= 1;
                        }
                        Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => bd += 1,
                        Tok::S(Sym::RB) => {
                            if bd == 0 {
                                return Err(syn(self.pos, "unmatched }"));
                            }
                            bd -= 1;
                        }
                        Tok::S(Sym::LS) => sd += 1,
                        Tok::S(Sym::RS) => {
                            if sd == 0 {
                                return Err(syn(self.pos, "unmatched ]"));
                            }
                            sd -= 1;
                        }
                        Tok::S(Sym::LAngle) => ad += 1,
                        Tok::S(Sym::RAngle) => {
                            if ad == 0 {
                                return Err(syn(self.pos, "unmatched ⟩"));
                            }
                            ad -= 1;
                        }
                        _ => {}
                    }
                }
                spans.push((s, self.pos));
                if !self.eat_s(Sym::Com) && !self.eat_s(Sym::Dunhao) {
                    break;
                }
            }
            self.exp_s(Sym::RAngle)?;
        }
        Ok(spans)
    }

    fn elab_anon_ctor(
        &mut self,
        spans: &[(usize, usize)],
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
        exp: Option<&Term>,
    ) -> Result<Term, GoalError> {
        if let Some(et) = exp {
            let norm = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), et, &mut self.budget)?;
            let mut h = &norm;
            let mut ty_args = Vec::new();
            while let Term::App(f, a) = h {
                ty_args.push(a.as_ref().clone());
                h = f.as_ref();
            }
            ty_args.reverse();
            if let Term::Const(ind_id, lvls, effs) = h {
                if let Some(DeclKind::Inductive(info)) =
                    self.env.get(*ind_id).map(|d| d.kind.clone())
                {
                    if info.ctor_ids.len() == 1 && ty_args.len() >= info.num_params as usize {
                        let cid = info.ctor_ids[0];
                        let cdecl = self.env.get(cid).unwrap().clone();
                        let DeclKind::Ctor(ci) = &cdecl.kind else {
                            return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "not ctor"));
                        };
                        let np = info.num_params as usize;
                        let nf = ci.num_fields as usize;
                        let mut cur_ty =
                            cdecl
                                .ty
                                .inst_levels_and_effs(lvls, effs, &mut self.budget)?;
                        let mut cur_term =
                            Term::const_with(cid, lvls.to_vec(), effs.to_vec());
                        for pa in &ty_args[..np] {
                            cur_ty = whnf_with_ctx(
                                &self.env,
                                &mut Self::kctx(ctx),
                                &cur_ty,
                                &mut self.budget,
                            )?;
                            let Term::Pi { cod, .. } = cur_ty else {
                                return Err(GoalError::new(
                                    "E-ELAB-TYPE-MISMATCH",
                                    "ctor param mismatch",
                                ));
                            };
                            cur_term = Term::app(cur_term, pa.clone());
                            cur_ty = cod.subst_top(pa, &mut self.budget)?;
                        }
                        if spans.len() == nf {
                            for &(st, en) in spans {
                                cur_ty = whnf_with_ctx(
                                    &self.env,
                                    &mut Self::kctx(ctx),
                                    &cur_ty,
                                    &mut self.budget,
                                )?;
                                let Term::Pi { dom, cod, .. } = cur_ty else {
                                    return Err(GoalError::new(
                                        "E-ELAB-TYPE-MISMATCH",
                                        "ctor field mismatch",
                                    ));
                                };
                                self.pos = st;
                                let it = self.expr_exp(lps, eps, ctx, si, Some(&dom))?;
                                if self.pos != en {
                                    return Err(syn(self.pos, "unexpected token inside ⟨...⟩"));
                                }
                                cur_term = Term::app(cur_term, it.clone());
                                cur_ty = cod.subst_top(&it, &mut self.budget)?;
                            }
                            return Ok(cur_term);
                        } else if spans.len() > nf && nf == 2 {
                            cur_ty = whnf_with_ctx(
                                &self.env,
                                &mut Self::kctx(ctx),
                                &cur_ty,
                                &mut self.budget,
                            )?;
                            let Term::Pi {
                                dom: dom0,
                                cod: cod0,
                                ..
                            } = cur_ty
                            else {
                                return Err(GoalError::new(
                                    "E-ELAB-TYPE-MISMATCH",
                                    "ctor field mismatch",
                                ));
                            };
                            self.pos = spans[0].0;
                            let first = self.expr_exp(lps, eps, ctx, si, Some(&dom0))?;
                            if self.pos != spans[0].1 {
                                return Err(syn(self.pos, "unexpected token inside ⟨...⟩"));
                            }
                            let rest_pi = whnf_with_ctx(
                                &self.env,
                                &mut Self::kctx(ctx),
                                &cod0.subst_top(&first, &mut self.budget)?,
                                &mut self.budget,
                            )?;
                            let Term::Pi { dom: dom1, .. } = rest_pi else {
                                return Err(GoalError::new(
                                    "E-ELAB-TYPE-MISMATCH",
                                    "ctor field 1 mismatch",
                                ));
                            };
                            let rest = self.elab_anon_ctor(
                                &spans[1..],
                                lps,
                                eps,
                                ctx,
                                si,
                                Some(&dom1),
                            )?;
                            return Ok(Term::app(Term::app(cur_term, first), rest));
                        }
                        return Err(GoalError::new(
                            "E-ELAB-TYPE-MISMATCH",
                            "⟨...⟩ arity mismatch",
                        ));
                    }
                }
            }
        }
        if spans.len() < 2 {
            return Err(GoalError::new(
                "E-ELAB-TYPE-MISMATCH",
                "⟨...⟩ requires expected type",
            ));
        }
        self.pos = spans[0].0;
        let a = self.expr(lps, eps, ctx, si)?;
        if self.pos != spans[0].1 {
            return Err(syn(self.pos, "unexpected token inside ⟨...⟩"));
        }
        let b = if spans.len() == 2 {
            self.pos = spans[1].0;
            let t = self.expr(lps, eps, ctx, si)?;
            if self.pos != spans[1].1 {
                return Err(syn(self.pos, "unexpected token inside ⟨...⟩"));
            }
            t
        } else {
            self.elab_anon_ctor(&spans[1..], lps, eps, ctx, si, None)?
        };
        let mut kc = Self::kctx(ctx);
        let (a_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &a, &mut self.budget)?;
        let (b_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &b, &mut self.budget)?;
        let (sa_raw, _) = infer_type_with_ctx(&self.env, &mut kc, &a_ty, &mut self.budget)?;
        let (sb_raw, _) = infer_type_with_ctx(&self.env, &mut kc, &b_ty, &mut self.budget)?;
        let sa = whnf_with_ctx(&self.env, &mut kc, &sa_raw, &mut self.budget)?;
        let sb = whnf_with_ctx(&self.env, &mut kc, &sb_raw, &mut self.budget)?;
        if matches!(sa, Term::Sort(Level::Zero)) && matches!(sb, Term::Sort(Level::Zero)) {
            if self.env.get(29).is_some() {
                return Ok(Term::mk_apps(
                    Term::const_simple(29),
                    vec![a_ty, b_ty, a, b],
                    &mut self.budget,
                )?);
            }
        }
        if let (Term::Sort(Level::Succ(u)), Term::Sort(Level::Succ(v))) = (sa, sb) {
            for pname in ["Prod", "积"] {
                if let Some(&pid) = self.names.get(pname) {
                    if let Some(DeclKind::Inductive(info)) = self.env.get(pid).map(|d| &d.kind) {
                        if info.num_params == 2 && info.ctor_ids.len() == 1 {
                            let mk_id = info.ctor_ids[0];
                            let lvls = if self.env.get(pid).unwrap().level_params == 2 {
                                vec![*u, *v]
                            } else {
                                vec![]
                            };
                            return Ok(Term::mk_apps(
                                Term::const_with(mk_id, lvls, vec![]),
                                vec![a_ty, b_ty, a, b],
                                &mut self.budget,
                            )?);
                        }
                    }
                }
            }
        }
        Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "cannot infer ⟨a, b⟩"))
    }

    fn proj_field(&mut self, ctx: &Ctx, base: Term, field: &str) -> Result<Term, GoalError> {
        let mut kc = Self::kctx(ctx);
        let (base_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &base, &mut self.budget)?;
        let wn_ty = whnf_with_ctx(&self.env, &mut kc, &base_ty, &mut self.budget)?;
        let mut cur = &wn_ty;
        let mut rev_args = Vec::new();
        while let Term::App(f, a) = cur {
            rev_args.push((**a).clone());
            cur = f.as_ref();
        }
        rev_args.reverse();
        let Term::Const(ind_id, lvls, effs) = cur else {
            return Err(GoalError::new(
                "E-ELAB-TYPE-MISMATCH",
                format!("cannot project '.{}' from non-structure type", field),
            ));
        };
        let Some(ind_decl) = self.env.get(*ind_id) else {
            return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", field));
        };
        let is_struct = matches!(
            &ind_decl.kind,
            DeclKind::Inductive(info) if info.ctor_ids.len() == 1 && info.num_indices == 0
        );
        if !is_struct {
            return Err(GoalError::new(
                "E-ELAB-TYPE-MISMATCH",
                format!("type '{}' is not a structure for '.{}'", ind_decl.name, field),
            ));
        }
        let proj_name = format!("{}.{}", ind_decl.name, field);
        let Some(&proj_id) = self.names.get(&proj_name) else {
            return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", proj_name));
        };
        rev_args.push(base);
        Ok(Term::mk_apps(
            Term::const_with(proj_id, lvls.to_vec(), effs.to_vec()),
            rev_args,
            &mut self.budget,
        )?)
    }

    fn apply_postfix_dots(
        &mut self,
        ctx: &Ctx,
        mut base: Term,
    ) -> Result<Term, GoalError> {
        while *self.peek() == Tok::S(Sym::Dot) {
            let next_ok = matches!(self.toks.get(self.pos + 1), Some(Tok::Id(_)));
            if !next_ok {
                break;
            }
            self.bump();
            let field = self.exp_id()?;
            for seg in field.split('.') {
                base = self.proj_field(ctx, base, seg)?;
            }
        }
        Ok(base)
    }

    fn atom(
        &mut self,
        lps: &[String],
        eps: &[String],
        ctx: &mut Ctx,
        si: Option<SelfInd<'_>>,
        with_args: bool,
        exp: Option<&Term>,
    ) -> Result<Term, GoalError> {
        let non_id = if self.eat_id(&["Prop", "命"]) {
            Some(Term::Sort(Level::Zero))
        } else if self.eat_id(&["Type"]) {
            let l = if matches!(self.peek(), Tok::Num(_) | Tok::S(Sym::LP))
                || (matches!(self.peek(), Tok::Id(w) if !matches!(w.as_str(), "in"|"则"|"而"|"不"|"with"|"与"|"where"|"曰"|"by"|"证"|"以证"|"为"|"至"))
                    && !self.is_decl_head_ideal(self.pos))
            {
                self.lvl_atom(lps)?
            } else {
                Level::Zero
            };
            Some(Term::Sort(Level::succ(l)))
        } else if self.eat_id(&["型"]) {
            let l = if let Tok::Num(n) = self.peek().clone() {
                self.bump();
                if n > 256 {
                    return Err(GoalError::from(KernelError::LimitMemoryBudget));
                }
                let mut lv = Level::Zero;
                for _ in 0..n {
                    lv = Level::succ(lv);
                }
                lv
            } else {
                Level::Zero
            };
            Some(Term::Sort(Level::succ(l)))
        } else if self.eat_id(&["Sort"]) {
            Some(Term::Sort(self.lvl_atom(lps)?))
        } else if self.eat_s(Sym::LP) {
            let e = self.expr_exp(lps, eps, ctx, si, exp)?;
            if self.eat_type_sep() {
                let _ = self.expr(lps, eps, ctx, si)?;
            }
            self.exp_s(Sym::RP)?;
            Some(e)
        } else if self.eat_s(Sym::LAngle) {
            let spans = self.parse_anon_ctor_spans()?;
            let after = self.pos;
            let t = self.elab_anon_ctor(&spans, lps, eps, ctx, si, exp)?;
            self.pos = after;
            Some(t)
        } else if let Tok::Num(n) = self.peek().clone() {
            self.bump();
            if self.env.get(11).is_none() {
                return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", "DNat"));
            }
            if n > 512 {
                return Err(GoalError::from(KernelError::LimitMemoryBudget));
            }
            let mut t = Term::const_simple(11);
            for _ in 0..n {
                self.budget.charge_alloc(64)?;
                t = Term::app(Term::const_simple(12), t);
            }
            Some(t)
        } else {
            None
        };
        let mut arg_ts = Vec::new();
        if let Some(h) = non_id {
            let h = self.apply_postfix_dots(ctx, h)?;
            if with_args {
                while self.can_atom() {
                    arg_ts.push(self.atom(lps, eps, ctx, si, false, None)?);
                }
            }
            return Ok(Term::mk_apps(h, arg_ts, &mut self.budget)?);
        }
        let explicit = self.eat_s(Sym::At);
        let name = self.exp_id()?;
        if self.readings.contains(&name) {
            return Err(GoalError::new("E-READ-IMPORT", name));
        }
        if self.offers.contains(&name) {
            return Err(GoalError::new("E-FW2-OFFER-LOGICAL", name));
        }
        let (lvls, effs) = (
            self.list(Sym::DotLB, |s| s.lvl(lps))?,
            self.list(Sym::AtLB, |s| s.parse_eff(eps))?,
        );
        // Handle local/global dotted field projections (`s.sub`, `s.sub.val`) before eating app args.
        let direct_local = ctx.iter().rposition(|b| b.0 == name);
        let direct_global = if direct_local.is_none() {
            self.resolve_name(&name)
        } else {
            None
        };
        let si_hit = si.is_some_and(|(sn, _, _, _)| sn == name);
        if direct_local.is_none()
            && direct_global.is_none()
            && !si_hit
            && !explicit
            && lvls.is_none()
            && effs.is_none()
            && name.contains('.')
        {
            let parts: Vec<&str> = name.split('.').collect();
            for split_at in (1..parts.len()).rev() {
                let prefix = parts[..split_at].join(".");
                let base_opt = if let Some(pos) = ctx.iter().rposition(|b| b.0 == prefix) {
                    if ctx[pos].1.is_reading_u() {
                        return Err(GoalError::new("E-READ-IMPORT", prefix));
                    }
                    Some(Term::Var((ctx.len() - 1 - pos) as u32))
                } else if let Some(cid) = self.resolve_name(&prefix) {
                    let decl = self
                        .env
                        .get(cid)
                        .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", prefix.clone()))?;
                    if decl.level_params == 0 && decl.eff_params == 0 {
                        Some(Term::const_simple(cid))
                    } else {
                        Some(Term::const_with(
                            cid,
                            vec![Level::Zero; decl.level_params as usize],
                            vec![TaintEffect::clean_s1(); decl.eff_params as usize],
                        ))
                    }
                } else {
                    None
                };
                if let Some(mut head_term) = base_opt {
                    for field in &parts[split_at..] {
                        head_term = self.proj_field(ctx, head_term, field)?;
                    }
                    head_term = self.apply_postfix_dots(ctx, head_term)?;
                    if with_args {
                        while self.can_atom() {
                            arg_ts.push(self.atom(lps, eps, ctx, si, false, None)?);
                        }
                    }
                    return Ok(Term::mk_apps(head_term, arg_ts, &mut self.budget)?);
                }
            }
        }
        // Check immediate `.field` postfix after local/simple ident when base is not taking args yet
        if !with_args || *self.peek() == Tok::S(Sym::Dot) {
            if let Some(pos) = direct_local {
                if ctx[pos].1.is_reading_u() {
                    return Err(GoalError::new("E-READ-IMPORT", name));
                }
                let head_term = self.apply_postfix_dots(
                    ctx,
                    Term::Var((ctx.len() - 1 - pos) as u32),
                )?;
                if with_args {
                    while self.can_atom() {
                        arg_ts.push(self.atom(lps, eps, ctx, si, false, None)?);
                    }
                }
                return Ok(Term::mk_apps(head_term, arg_ts, &mut self.budget)?);
            }
        }
        if with_args {
            while self.can_atom() {
                arg_ts.push(self.atom(lps, eps, ctx, si, false, None)?);
            }
        }
        if let Some(pos) = ctx.iter().rposition(|b| b.0 == name) {
            if ctx[pos].1.is_reading_u() {
                return Err(GoalError::new("E-READ-IMPORT", name));
            }
            return Ok(Term::mk_apps(
                Term::Var((ctx.len() - 1 - pos) as u32),
                arg_ts,
                &mut self.budget,
            )?);
        }
        if let Some((sn, sid, slp, sep)) = si {
            if name == sn {
                return Ok(Term::mk_apps(
                    Term::const_with(
                        sid,
                        lvls.unwrap_or_else(|| (0..slp).map(Level::Param).collect()),
                        effs.unwrap_or_else(|| {
                            (0..sep)
                                .map(|i| TaintEffect::eff_var(Stratum::S1, i))
                                .collect()
                        }),
                    ),
                    arg_ts,
                    &mut self.budget,
                )?);
            }
        }
        let Some(cid) = self.resolve_name(&name) else {
            if !explicit && lvls.is_none() && effs.is_none() {
                if let Some(m) = self.try_macro(&name, &arg_ts, ctx)? {
                    return Ok(m);
                }
            }
            return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", name));
        };
        let decl = self
            .env
            .get(cid)
            .ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", name.clone()))?
            .clone();
        let es = match effs {
            Some(v) => {
                if v.len() != decl.eff_params as usize {
                    return Err(GoalError::from(KernelError::EffArityMismatch {
                        expected: decl.eff_params as usize,
                        got: v.len(),
                    }));
                }
                for e in &v {
                    e.forbid_reading_u()?;
                }
                v
            }
            None => vec![TaintEffect::clean_s1(); decl.eff_params as usize],
        };
        let mut lv_slots: Vec<Option<Level>> = match lvls {
            Some(v) => {
                if v.len() != decl.level_params as usize {
                    return Err(GoalError::from(KernelError::LevelArityMismatch {
                        expected: decl.level_params as usize,
                        got: v.len(),
                    }));
                }
                v.into_iter().map(Some).collect()
            }
            None => vec![None; decl.level_params as usize],
        };
        let k = if explicit || !with_args {
            0
        } else {
            self.imps.get(&cid).copied().unwrap_or(0)
        };
        let mut all_args = Vec::new();
        if !arg_ts.is_empty()
            && (k > 0 || (lv_slots.iter().any(Option::is_none) && decl.level_params > 0))
        {
            let mut cur_ty = decl.ty.inst_levels_and_effs(
                &(0..decl.level_params).map(Level::Param).collect::<Vec<_>>(),
                &es,
                &mut self.budget,
            )?;
            let (mut doms, mut kc) = (Vec::new(), Self::kctx(ctx));
            for _ in 0..(k + arg_ts.len()) {
                cur_ty = whnf_with_ctx(&self.env, &[], &cur_ty, &mut self.budget)?;
                let Term::Pi { dom, cod, .. } = cur_ty else {
                    break;
                };
                doms.push(*dom);
                cur_ty = *cod;
            }
            let mut imps = vec![None; k];
            for (i, at) in arg_ts.iter().enumerate() {
                if let Some(d) = doms.get(k + i) {
                    let (aty, _) =
                        infer_type_with_ctx(&self.env, &mut kc, at, &mut self.budget)?;
                    match_pat(d, &aty, k + i, &mut imps, &mut lv_slots);
                }
            }
            for (j, imp) in imps.into_iter().enumerate() {
                let t = imp.ok_or_else(|| {
                    GoalError::new("E-ELAB-UNSOLVED-META", format!("implicit on {}", name))
                })?;
                if let Some(d) = doms.get(j) {
                    if let Ok((ity, _)) =
                        infer_type_with_ctx(&self.env, &mut kc, &t, &mut self.budget)
                    {
                        match_pat(d, &ity, j, &mut [], &mut lv_slots);
                    }
                }
                all_args.push(t);
            }
        }
        all_args.extend(arg_ts);
        if lv_slots.iter().any(Option::is_none) && decl.level_params > 0 {
            if let Some(et) = exp {
                let mut cur_ty = decl.ty.inst_levels_and_effs(
                    &(0..decl.level_params).map(Level::Param).collect::<Vec<_>>(),
                    &es,
                    &mut self.budget,
                )?;
                let mut ok = true;
                for arg in &all_args {
                    cur_ty = whnf_with_ctx(&self.env, &[], &cur_ty, &mut self.budget)?;
                    let Term::Pi { cod, .. } = cur_ty else {
                        ok = false;
                        break;
                    };
                    cur_ty = cod.subst_top(arg, &mut self.budget)?;
                }
                if ok {
                    let norm_et = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), et, &mut self.budget)
                        .unwrap_or_else(|_| et.clone());
                    let norm_ct = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &cur_ty, &mut self.budget)
                        .unwrap_or(cur_ty);
                    match_pat(&norm_ct, &norm_et, 0, &mut [], &mut lv_slots);
                }
            }
        }
        let final_lvls: Vec<Level> = lv_slots
            .into_iter()
            .map(|o| o.unwrap_or(Level::Zero))
            .collect();
        if all_args.iter().any(|t| matches!(t, Term::Lam { .. })) {
            let mut cur_ty =
                decl.ty
                    .inst_levels_and_effs(&final_lvls, &es, &mut self.budget)?;
            for arg in &mut all_args {
                cur_ty = whnf_with_ctx(&self.env, &[], &cur_ty, &mut self.budget)?;
                let Term::Pi { dom, cod, .. } = cur_ty else {
                    break;
                };
                align_lam(arg, &dom);
                cur_ty = cod.subst_top(arg, &mut self.budget)?;
            }
        }
        Ok(Term::mk_apps(
            Term::const_with(cid, final_lvls, es),
            all_args,
            &mut self.budget,
        )?)
    }

    pub(crate) fn sig_head(
        &mut self,
    ) -> Result<(String, Vec<String>, Vec<String>, TaintEffect), GoalError> {
        let name = self.exp_id()?;
        let lps = self.list(Sym::DotLB, |s| s.exp_id())?.unwrap_or_default();
        let eps = self.list(Sym::AtLB, |s| s.exp_id())?.unwrap_or_default();
        let eff = if self.eat_s(Sym::LS) {
            let e = self.parse_eff(&eps)?;
            self.exp_s(Sym::RS)?;
            e
        } else {
            TaintEffect::clean_s1()
        };
        eff.forbid_reading_u()?;
        Ok((name, lps, eps, eff))
    }

    pub(crate) fn peek_binder_names(&self) -> Vec<String> {
        let (mut out, mut p) = (Vec::new(), self.pos);
        while let Some(t) = self.toks.get(p) {
            let brace = match t {
                Tok::S(Sym::LP) if self.looks_binder_at(p, false) => false,
                Tok::S(Sym::LB) if self.looks_binder_at(p, true) => true,
                _ => break,
            };
            let (open, close) = if brace {
                (Sym::LB, Sym::RB)
            } else {
                (Sym::LP, Sym::RP)
            };
            p += 1;
            while let Some(nt) = self.toks.get(p) {
                if Self::is_goal_name_tok(nt) {
                    if let Tok::Id(s) = nt {
                        out.push(s.clone());
                    }
                    p += 1;
                } else {
                    break;
                }
            }
            let mut d = 1usize;
            while d > 0 {
                match self.toks.get(p) {
                    Some(Tok::S(s)) if *s == open => d += 1,
                    Some(Tok::S(s)) if *s == close => d -= 1,
                    None => break,
                    _ => {}
                }
                p += 1;
            }
        }
        out
    }

    pub(crate) fn parse_dom_entries(&mut self, lps: &[String]) -> Result<Vec<DomEntry>, GoalError> {
        let mut entries = Vec::new();
        let mut dctx: Ctx = self
            .domains
            .iter()
            .map(|d| (d.name.clone(), d.eff.clone(), d.ty.clone(), None))
            .collect();
        let mut pushed_any_parens = false;
        while (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false))
            || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true))
        {
            pushed_any_parens = true;
            let imp = self.bump() == Tok::S(Sym::LB);
            let mut names = Vec::new();
            while Self::is_goal_name_tok(self.peek()) {
                names.push(self.exp_id()?);
            }
            if names.is_empty() {
                return Err(syn(self.pos, "expected domain binder"));
            }
            self.exp_type_sep()?;
            let ts = self.pos;
            let dt = self.expr(lps, &[], &mut dctx, None)?;
            let te = self.pos;
            let (_, de) = self.opt_at_eff(&[])?;
            de.forbid_reading_u()?;
            self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
            for (ni, n) in names.into_iter().enumerate() {
                let dti = if ni == 0 {
                    dt.clone()
                } else {
                    dt.shift(ni as u32, 0, &mut self.budget)?
                };
                dctx.push((n.clone(), de.clone(), dti.clone(), None));
                entries.push(DomEntry {
                    name: n,
                    imp,
                    role,
                    eff: de.clone(),
                    ty: dti,
                    span: Some((ts, te)),
                });
            }
        }
        if !pushed_any_parens {
            loop {
                let mut dnames = Vec::new();
                while !self.is_decl_head_ideal(self.pos) && Self::is_goal_name_tok(self.peek()) {
                    dnames.push(self.exp_id()?);
                }
                if dnames.is_empty() {
                    return Err(syn(self.pos, "expected domain name after '域'"));
                }
                let (dty, span) = if self.eat_type_sep() {
                    let ts = self.pos;
                    let t = self.expr(lps, &[], &mut dctx, None)?;
                    (t, Some((ts, self.pos)))
                } else {
                    (Term::type0(), None)
                };
                for (ni, dn) in dnames.into_iter().enumerate() {
                    let dtyi = if ni == 0 {
                        dty.clone()
                    } else {
                        dty.shift(ni as u32, 0, &mut self.budget)?
                    };
                    dctx.push((dn.clone(), TaintEffect::clean_s1(), dtyi.clone(), None));
                    entries.push(DomEntry {
                        name: dn,
                        imp: false,
                        role: RoleSlot::Value,
                        eff: TaintEffect::clean_s1(),
                        ty: dtyi,
                        span,
                    });
                }
                if self.eat_s(Sym::Dunhao) || self.eat_s(Sym::Com) {
                    if (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false))
                        || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true))
                    {
                        while (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false))
                            || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true))
                        {
                            let imp = self.bump() == Tok::S(Sym::LB);
                            let mut names = Vec::new();
                            while Self::is_goal_name_tok(self.peek()) {
                                names.push(self.exp_id()?);
                            }
                            self.exp_type_sep()?;
                            let ts = self.pos;
                            let dt = self.expr(lps, &[], &mut dctx, None)?;
                            let te = self.pos;
                            let (_, de) = self.opt_at_eff(&[])?;
                            de.forbid_reading_u()?;
                            self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
                            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
                            for (ni, n) in names.into_iter().enumerate() {
                                let dti = if ni == 0 {
                                    dt.clone()
                                } else {
                                    dt.shift(ni as u32, 0, &mut self.budget)?
                                };
                                dctx.push((n.clone(), de.clone(), dti.clone(), None));
                                entries.push(DomEntry {
                                    name: n,
                                    imp,
                                    role,
                                    eff: de.clone(),
                                    ty: dti,
                                    span: Some((ts, te)),
                                });
                            }
                        }
                        if !self.eat_s(Sym::Dunhao) && !self.eat_s(Sym::Com) {
                            break;
                        }
                    }
                    continue;
                }
                break;
            }
        }
        Ok(entries)
    }

    pub(crate) fn parse_name_list(&mut self) -> Result<Vec<String>, GoalError> {
        let mut names = Vec::new();
        while Self::is_goal_name_tok(self.peek()) {
            names.push(self.exp_id()?);
        }
        if names.is_empty() {
            return Err(syn(self.pos, "expected field name"));
        }
        Ok(names)
    }

    pub(crate) fn skip_body(&mut self) -> Result<(usize, usize), GoalError> {
        let start = self.pos;
        let _unbraced =
            self.eat_id(&["by", "证", "以证"]) && *self.peek() != Tok::S(Sym::LB);
        let mut d = 0usize;
        while *self.peek() != Tok::Eof {
            if d == 0
                && (*self.peek() == Tok::S(Sym::Semi)
                    || *self.peek() == Tok::S(Sym::Period)
                    || self.is_decl_head_ideal(self.pos)
                    || (!self.domain_scopes.is_empty()
                        && (*self.peek() == Tok::S(Sym::RB)
                            || matches!(self.peek(), Tok::Id(w) if w == "止"))))
            {
                break;
            }
            match self.bump() {
                Tok::S(Sym::LP | Sym::LB | Sym::LS | Sym::DotLB | Sym::AtLB | Sym::LAngle) => {
                    d += 1
                }
                Tok::S(Sym::RP | Sym::RB | Sym::RS | Sym::RAngle) => {
                    if d == 0 {
                        return Err(syn(self.pos, "unmatched bracket"));
                    }
                    d -= 1;
                }
                _ => {}
            }
        }
        if d != 0 {
            return Err(syn(self.pos, "unclosed bracket"));
        }
        Ok((start, self.pos))
    }

    pub(crate) fn has_more_vals(&self) -> bool {
        let mut paren_d = 0usize;
        let mut brace_stack: Vec<bool> =
            vec![true; self.domain_scopes.iter().filter(|(_, _, br)| *br).count()];
        let mut in_dom_head = false;
        for (off, t) in self.toks[self.pos..].iter().enumerate() {
            match t {
                Tok::S(Sym::LP | Sym::LS) => {
                    paren_d += 1;
                }
                Tok::S(Sym::RP | Sym::RS) => {
                    paren_d = paren_d.saturating_sub(1);
                }
                Tok::S(Sym::DotLB | Sym::AtLB) => {
                    brace_stack.push(false);
                }
                Tok::S(Sym::LB) => {
                    let is_dom = paren_d == 0
                        && in_dom_head
                        && brace_stack.iter().all(|&b| b)
                        && !self.looks_binder_at(self.pos + off, true);
                    brace_stack.push(is_dom);
                    if is_dom {
                        in_dom_head = false;
                    }
                }
                Tok::S(Sym::RB) => {
                    brace_stack.pop();
                }
                Tok::S(Sym::Semi | Sym::Period) => {
                    if paren_d == 0 {
                        in_dom_head = false;
                    }
                }
                Tok::Id(w) if paren_d == 0 && brace_stack.iter().all(|&b| b) => {
                    if w == "域" || w == "境" {
                        in_dom_head = true;
                    } else if matches!(
                        w.as_str(),
                        "def"
                            | "fn"
                            | "定义"
                            | "定"
                            | "名"
                            | "术"
                            | "函"
                            | "theorem"
                            | "定理"
                            | "律"
                            | "归图"
                    ) {
                        return true;
                    } else if matches!(
                        w.as_str(),
                        "prelude"
                            | "序"
                            | "引入序"
                            | "inductive"
                            | "归纳"
                            | "型"
                            | "构"
                            | "类"
                            | "offer"
                            | "愿"
                            | "reading"
                            | "读"
                            | "止"
                            | "出域"
                            | "end_domain"
                    ) {
                        in_dom_head = false;
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub(crate) fn parse_ind_body(
        &mut self,
        name: &str,
        lps: &[String],
        eps: &[String],
        is_struct: bool,
        cand: &[(DomEntry, bool)],
    ) -> Result<(ConstId, Ctx, Vec<Binder>, Term, Vec<(String, Vec<Binder>, Option<Term>)>), GoalError>
    {
        let mut p_ctx: Ctx = cand
            .iter()
            .map(|(d, _)| (d.name.clone(), d.eff.clone(), d.ty.clone(), None))
            .collect();
        let exp_terms = self.parse_binders(lps, eps, &mut p_ctx, None)?;
        let mut p_terms: Vec<Binder> = cand
            .iter()
            .map(|(d, _)| (d.name.clone(), d.imp, d.role, d.eff.clone(), d.ty.clone()))
            .collect();
        p_terms.extend(exp_terms);
        let mut ind_ty = if self.eat_type_sep() {
            self.expr(lps, eps, &mut p_ctx, None)?
        } else {
            Term::type0()
        };
        for b in p_terms.iter().rev() {
            ind_ty = Term::Pi {
                role: b.2,
                dom_eff: b.3.clone(),
                latent_eff: TaintEffect::clean_s1(),
                dom: Box::new(b.4.clone()),
                cod: Box::new(ind_ty),
            };
        }
        let braced = if is_struct && self.eat_s(Sym::ColEq) {
            false
        } else if self.eat_id(&["where", "曰"]) {
            self.eat_s(Sym::LB)
        } else {
            self.exp_s(Sym::LB)?;
            true
        };
        let ind_id = self.alloc_id();
        let si: SelfInd<'_> = (name, ind_id, lps.len() as u32, eps.len() as u32);
        let mut raw = Vec::new();
        if is_struct && *self.peek() != Tok::S(Sym::Pipe) {
            let mut fs = Vec::new();
            if braced {
                let mut cc = p_ctx.clone();
                fs.extend(self.parse_binders(lps, eps, &mut cc, Some(si))?);
                while self.eat_s(Sym::Semi) {}
                self.exp_s(Sym::RB)?;
            } else {
                loop {
                    while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                    if *self.peek() == Tok::S(Sym::Period)
                        || *self.peek() == Tok::Eof
                        || self.is_decl_head_ideal(self.pos)
                    {
                        break;
                    }
                    if (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false))
                        || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true))
                    {
                        let mut cc = p_ctx.clone();
                        fs.extend(self.parse_binders(lps, eps, &mut cc, Some(si))?);
                        continue;
                    }
                    if Self::is_goal_name_tok(self.peek()) {
                        let fns = self.parse_name_list()?;
                        self.exp_type_sep()?;
                        let mut cc = p_ctx.clone();
                        let ft = self.expr(lps, eps, &mut cc, Some(si))?;
                        for fnm in fns {
                            fs.push((fnm, false, RoleSlot::Value, TaintEffect::clean_s1(), ft.clone()));
                        }
                        if !self.eat_s(Sym::Semi)
                            && !self.eat_s(Sym::Dunhao)
                            && !((*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false))
                                || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true)))
                        {
                            break;
                        }
                        continue;
                    }
                    break;
                }
            }
            if fs.is_empty() && !braced {
                return Err(syn(self.pos, "structure declares no fields"));
            }
            raw.push((String::from("mk"), fs, None));
        } else if is_struct && braced {
            let mut fs = Vec::new();
            loop {
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                if self.eat_s(Sym::RB) {
                    break;
                }
                self.exp_s(Sym::Pipe)?;
                let fns = self.parse_name_list()?;
                self.exp_type_sep()?;
                let mut cc = p_ctx.clone();
                let ft = self.expr(lps, eps, &mut cc, Some(si))?;
                for fnm in fns {
                    fs.push((fnm, false, RoleSlot::Value, TaintEffect::clean_s1(), ft.clone()));
                }
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
            }
            raw.push((String::from("mk"), fs, None));
        } else if braced {
            loop {
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                if self.eat_s(Sym::RB) {
                    break;
                }
                let _ = self.eat_s(Sym::Pipe);
                let cn = self.exp_id()?;
                let mut cc = p_ctx.clone();
                let fs = self.parse_binders(lps, eps, &mut cc, Some(si))?;
                let r = if self.eat_type_sep() {
                    Some(self.expr(lps, eps, &mut cc, Some(si))?)
                } else {
                    None
                };
                raw.push((cn, fs, r));
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
            }
        } else {
            loop {
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                if *self.peek() == Tok::S(Sym::Period)
                    || *self.peek() == Tok::Eof
                    || self.is_decl_head_ideal(self.pos)
                {
                    break;
                }
                let has_pipe = self.eat_s(Sym::Pipe);
                if !has_pipe && !matches!(self.peek(), Tok::Id(_)) {
                    break;
                }
                let cn = self.exp_id()?;
                let mut cc = p_ctx.clone();
                let fs = self.parse_binders(lps, eps, &mut cc, Some(si))?;
                let r = if self.eat_type_sep() {
                    Some(self.expr(lps, eps, &mut cc, Some(si))?)
                } else {
                    None
                };
                raw.push((cn, fs, r));
                let sep = self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao);
                if !sep && *self.peek() != Tok::S(Sym::Pipe) {
                    break;
                }
            }
        }
        Ok((ind_id, p_ctx, p_terms, ind_ty, raw))
    }

    pub(crate) fn parse_val_body(
        &mut self,
        name: &str,
        lps: &[String],
        eps: &[String],
        is_thm: bool,
        is_entry: bool,
        cand: &[(DomEntry, bool)],
    ) -> Result<(Ctx, Vec<Binder>, Term, bool, Option<Term>, Option<(usize, usize)>), GoalError>
    {
        let mut p_ctx: Ctx = cand
            .iter()
            .map(|(d, _)| (d.name.clone(), d.eff.clone(), d.ty.clone(), None))
            .collect();
        let exp_terms = self.parse_binders(lps, eps, &mut p_ctx, None)?;
        let mut p_terms: Vec<Binder> = cand
            .iter()
            .map(|(d, _)| (d.name.clone(), d.imp, d.role, d.eff.clone(), d.ty.clone()))
            .collect();
        p_terms.extend(exp_terms);
        if is_thm {
            if !self.eat_type_sep() && !self.eat_id(&["where", "曰"]) {
                return Err(syn(self.pos, "expected ':', '为', or '曰'"));
            }
        } else {
            self.exp_type_sep()?;
        }
        let fty = self.expr(lps, eps, &mut p_ctx, None)?;
        if !self.eat_s(Sym::ColEq)
            && !self.eat_id(&["where", "曰"])
            && !matches!(self.peek(), Tok::Id(w) if matches!(w.as_str(), "by" | "证" | "以证"))
        {
            return Err(syn(self.pos, "expected ':=', '曰', or '证'/'by'"));
        }
        let (is_root, fval, skip_span) = if is_thm {
            let sp = self.skip_body()?;
            (is_entry && !self.has_more_vals(), None, Some(sp))
        } else {
            let save = self.pos;
            let sp = self.skip_body()?;
            if is_entry && !self.has_more_vals() {
                (true, None, Some(sp))
            } else {
                self.pos = save;
                (
                    false,
                    Some(if self.eat_id(&["by", "证", "以证"]) {
                        let b = self.eat_s(Sym::LB);
                        if !self.eat_id(&["exact", "确", "确证"]) {
                            return Err(GoalError::new("E-GOAL-NONROOT-TACTIC-DEF", name));
                        }
                        let e = self.expr_exp(lps, eps, &mut p_ctx, None, Some(&fty))?;
                        self.eat_s(Sym::Semi);
                        if b {
                            if *self.peek() != Tok::S(Sym::RB) {
                                return Err(GoalError::new("E-GOAL-NONROOT-TACTIC-DEF", name));
                            }
                            self.bump();
                        }
                        e
                    } else {
                        self.expr_exp(lps, eps, &mut p_ctx, None, Some(&fty))?
                    }),
                    None,
                )
            }
        };
        Ok((p_ctx, p_terms, fty, is_root, fval, skip_span))
    }
}
