#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;
mod lex; mod prelude;

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::String, vec, vec::Vec};
use daoli_kernel::{check::LocalEntry, encode_dcert, infer_type_with_ctx, whnf_with_ctx, CertBundle, ConstId, CtorInput, DeclInput, DeclKind, Env, InductiveInput, KernelBudget, KernelError, Level, RoleSlot, Stratum, TaintEffect, Term, Totality};
use lex::{syn, tokenize, Sym, Tok};
pub use prelude::PRELUDE_DCERT;

#[derive(Clone, Debug, Eq, PartialEq)] pub struct GoalError { pub code: &'static str, pub detail: String }
impl GoalError { pub fn new(code: &'static str, detail: impl Into<String>) -> Self { Self { code, detail: detail.into() } } }
impl From<KernelError> for GoalError { fn from(e: KernelError) -> Self { let mut d = String::new(); e.push_detail(&mut d); Self { code: e.code(), detail: d } } }
#[derive(Clone, Copy, Debug, Eq, PartialEq)] pub enum GuituKind { CompositionalDef, DomainStub }
#[derive(Clone, Debug, Eq, PartialEq)] pub struct GuituEntry { pub symbol: String, pub kind: GuituKind, pub register: String, pub role: String, pub dep_tier: String, pub expr: String, pub host_lean_only: bool }
type Ctx = Vec<(String, TaintEffect, Term, Option<Term>)>; type SelfInd<'a> = (&'a str, ConstId, u32, u32); type Binder = (String, bool, RoleSlot, TaintEffect, Term);
#[derive(Clone)] struct DomEntry { name: String, imp: bool, role: RoleSlot, eff: TaintEffect, ty: Term, span: Option<(usize, usize)> }

struct Dec { toks: Vec<Tok>, pos: usize, depth: usize, env: Env, names: BTreeMap<String, ConstId>, imps: BTreeMap<ConstId, usize>, offers: BTreeSet<String>, readings: BTreeSet<String>, domains: Vec<DomEntry>, domain_lps: Vec<String>, domain_scopes: Vec<(Vec<DomEntry>, Vec<String>, bool)>, decls: Vec<DeclInput>, next_id: ConstId, budget: KernelBudget }
impl Dec {
    fn peek(&self) -> &Tok { &self.toks[self.pos] }
    fn bump(&mut self) -> Tok { let t = self.toks[self.pos].clone(); if self.pos + 1 < self.toks.len() { self.pos += 1; } t }
    fn eat_s(&mut self, s: Sym) -> bool { if *self.peek() == Tok::S(s) { self.bump(); true } else { false } }
    fn eat_id(&mut self, ks: &[&str]) -> bool { if matches!(self.peek(), Tok::Id(w) if ks.contains(&w.as_str())) { self.bump(); true } else { false } }
    fn is_type_sep(t: &Tok) -> bool { matches!(t, Tok::S(Sym::Col)) || matches!(t, Tok::Id(w) if w == "为") }
    fn is_name_tok(t: &Tok) -> bool { matches!(t, Tok::Id(w) if !matches!(w.as_str(), "forall"|"凡"|"fun"|"lam"|"函"|"let"|"令"|"in"|"若"|"则"|"pre"|"前"|"by"|"证"|"以证"|"Prop"|"命"|"Type"|"型"|"Sort"|"为"|"至"|"曰"|"where"|"止"|"出域"|"end_domain"|"with"|"与")) || *t == Tok::S(Sym::Und) }
    fn eat_type_sep(&mut self) -> bool { self.eat_s(Sym::Col) || self.eat_id(&["为"]) }
    fn exp_type_sep(&mut self) -> Result<(), GoalError> { if self.eat_type_sep() { Ok(()) } else { Err(syn(self.pos, "expected ':' or '为'")) } }
    fn exp_s(&mut self, s: Sym) -> Result<(), GoalError> { if self.eat_s(s) { Ok(()) } else { Err(syn(self.pos, format!("expected {:?}", s))) } }
    fn exp_id(&mut self) -> Result<String, GoalError> { match self.bump() { Tok::Id(s) => Ok(s), Tok::S(Sym::Und) => Ok(String::from("_")), o => Err(syn(self.pos, format!("expected ident, got {:?}", o))) } }
    fn alloc_id(&mut self) -> ConstId { while self.env.get(self.next_id).is_some() { self.next_id += 1; } let id = self.next_id; self.next_id += 1; id }
    fn resolve_name(&self, name: &str) -> Option<ConstId> {
        if let Some(&cid) = self.names.get(name) { return Some(cid); }
        if let Some((lhs, rhs)) = name.split_once('之') {
            if !lhs.is_empty() && !rhs.is_empty() { return self.names.get(&format!("{}.{}", lhs, rhs)).copied(); }
        }
        None
    }
    fn shadow_domain(&mut self, name: &str) { self.domains.retain(|d| d.name != name); }
    fn looks_domain_decl_at(&self, idx: usize) -> bool {
        matches!(self.toks.get(idx), Some(Tok::Id(w)) if w == "域")
            && self.toks.get(idx + 1).is_some_and(|t| Self::is_name_tok(t) || matches!(t, Tok::S(Sym::LP | Sym::LB | Sym::DotLB)))
    }
    fn looks_ind_decl_at(&self, idx: usize) -> bool {
        if !matches!(self.toks.get(idx), Some(Tok::Id(w)) if w == "型") || !matches!(self.toks.get(idx + 1), Some(Tok::Id(_))) { return false; }
        match self.toks.get(idx + 2) {
            Some(Tok::Id(w)) if matches!(w.as_str(), "where"|"曰"|"为") => true,
            Some(Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB | Sym::Col)) => true,
            Some(Tok::S(Sym::LS)) => matches!(self.toks.get(idx + 3), Some(Tok::Id(s)) if matches!(s.as_str(), "S1"|"理"|"S2"|"用"|"S3"|"愿"|"应"|"U"|"读")),
            Some(Tok::S(Sym::LP)) => self.looks_binder_at(idx + 2, false),
            _ => false,
        }
    }
    fn is_decl_head_at(&self, idx: usize) -> bool {
        match self.toks.get(idx) {
            Some(Tok::Id(w)) => matches!(w.as_str(), "prelude"|"序"|"引入序"|"inductive"|"归纳"|"def"|"fn"|"定义"|"定"|"名"|"术"|"函"|"theorem"|"定理"|"律"|"partial"|"偏"|"transparent"|"透明"|"opaque"|"不透明"|"offer"|"愿"|"reading"|"读"|"归图"|"构"|"类"|"出域"|"end_domain") || self.looks_ind_decl_at(idx) || self.looks_domain_decl_at(idx),
            _ => false,
        }
    }
    fn kctx(ctx: &Ctx) -> Vec<LocalEntry> { ctx.iter().map(|(_, e, ty, val)| LocalEntry { ty: ty.clone(), eff: e.clone(), val: val.clone() }).collect() }
    fn list<T>(&mut self, open: Sym, mut f: impl FnMut(&mut Self) -> Result<T, GoalError>) -> Result<Option<Vec<T>>, GoalError> {
        if !self.eat_s(open) { return Ok(None); } let mut v = Vec::new();
        if !self.eat_s(Sym::RB) { loop { v.push(f(self)?); if !self.eat_s(Sym::Com) { break; } } self.exp_s(Sym::RB)?; } Ok(Some(v))
    }
    fn cap(&mut self, ctx: &Ctx, b: &Term) -> Result<TaintEffect, GoalError> {
        let (_, mut acc) = infer_type_with_ctx(&self.env, &mut Self::kctx(ctx), b, &mut self.budget)?;
        for fv in b.collect_free_vars(&mut self.budget)? { if fv >= 1 && (fv as usize) < ctx.len() { acc = acc.join(&ctx[ctx.len() - 1 - fv as usize].1)?; } } Ok(acc)
    }
    fn parse_eff(&mut self, eps: &[String]) -> Result<TaintEffect, GoalError> {
        let s = match self.bump() { Tok::Id(h) => match h.as_str() { "S1"|"理"=>Stratum::S1, "S2"|"用"=>Stratum::S2, "S3"|"愿"|"应"=>Stratum::S3, "U"|"读"=>Stratum::U, _=>return Err(syn(self.pos,"bad stratum")) }, _=>return Err(syn(self.pos,"expected stratum")) };
        let (mut offers, mut evs) = (BTreeSet::new(), BTreeSet::new());
        let mut add = |t: Tok, p: usize| match t { Tok::Num(n) => { offers.insert(n); Ok(()) } Tok::Id(v) => { evs.insert(eps.iter().position(|x| x == &v).ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", v))? as u32); Ok(()) } _ => Err(syn(p, "bad @")) };
        if self.eat_s(Sym::At) { let (p, t) = (self.pos, self.bump()); add(t, p)?; } else if let Some(ts) = self.list(Sym::AtLB, |s| Ok((s.pos, s.bump())))? { for (p, t) in ts { add(t, p)?; } }
        if s == Stratum::U && (!offers.is_empty() || !evs.is_empty()) { return Err(GoalError::new("E-READ-IMPORT", "[U] offers")); }
        if s == Stratum::S1 && !offers.is_empty() { return Err(GoalError::new("E-FW2-TAINT-DROP", "[S1] offers")); }
        if self.eat_s(Sym::Times) { let _ = self.exp_id()?; }
        Ok(TaintEffect { stratum: s, offers, eff_vars: evs })
    }
    fn opt_at_eff(&mut self, eps: &[String]) -> Result<(bool, TaintEffect), GoalError> {
        if !self.eat_s(Sym::At) { return Ok((false, TaintEffect::clean_s1())); }
        Ok((true, if self.eat_s(Sym::LS) { let e = self.parse_eff(eps)?; self.exp_s(Sym::RS)?; e } else { self.parse_eff(eps)? }))
    }
    fn looks_binder(&self, brace: bool) -> bool { self.looks_binder_at(self.pos, brace) }
    fn looks_binder_at(&self, start: usize, brace: bool) -> bool {
        let (close, mut i, mut seen) = (if brace { Sym::RB } else { Sym::RP }, 1, false);
        while let Some(t) = self.toks.get(start + i) { if Self::is_name_tok(t) { seen = true; i += 1; } else if Self::is_type_sep(t) { return seen; } else if matches!(t, Tok::S(s) if *s == close) { return brace && seen; } else { return false; } } false
    }
    fn looks_pi(&self) -> bool {
        let brace = *self.peek() == Tok::S(Sym::LB); let (open, close) = if brace { (Sym::LB, Sym::RB) } else { (Sym::LP, Sym::RP) };
        if *self.peek() != Tok::S(open) || !self.looks_binder(brace) { return false; }
        let (mut d, mut i) = (0usize, 0usize);
        while let Some(t) = self.toks.get(self.pos + i) { if *t == Tok::S(open) { d += 1; } else if *t == Tok::S(close) { d -= 1; if d == 0 { return matches!(self.toks.get(self.pos + i + 1), Some(Tok::S(Sym::Arr))); } } i += 1; } false
    }
    fn parse_binders(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>) -> Result<Vec<Binder>, GoalError> {
        let mut out = Vec::new();
        while (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false)) || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true)) {
            let imp = self.bump() == Tok::S(Sym::LB); let mut names = Vec::new();
            while Self::is_name_tok(self.peek()) { names.push(self.exp_id()?); }
            if names.is_empty() { return Err(syn(self.pos, "expected binder")); }
            self.exp_type_sep()?; let dt = self.expr(lps, eps, ctx, si)?; let (_, de) = self.opt_at_eff(eps)?; de.forbid_reading_u()?; self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
            for (ni, n) in names.into_iter().enumerate() {
                let dti = if ni == 0 { dt.clone() } else { dt.shift(ni as u32, 0, &mut self.budget)? };
                ctx.push((n.clone(), de.clone(), dti.clone(), None));
                out.push((n, imp, role, de.clone(), dti));
            }
        }
        Ok(out)
    }
    fn lvl_atom(&mut self, lps: &[String]) -> Result<Level, GoalError> {
        if self.eat_s(Sym::LP) { let l = self.lvl(lps)?; self.exp_s(Sym::RP)?; return Ok(l); }
        match self.bump() {
            Tok::Num(n) => { if n > 256 { return Err(GoalError::from(KernelError::LimitMemoryBudget)); } let mut l = Level::Zero; for _ in 0..n { l = Level::succ(l); } Ok(l) }
            Tok::Id(s) => Ok(Level::Param(lps.iter().position(|x| x == &s).ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", s))? as u32)),
            _ => Err(syn(self.pos, "expected level")),
        }
    }
    fn lvl(&mut self, lps: &[String]) -> Result<Level, GoalError> {
        let mut l = if self.eat_id(&["succ"]) { Level::succ(self.lvl_atom(lps)?) } else if self.eat_id(&["max"]) { let a = self.lvl_atom(lps)?; Level::max(a, self.lvl_atom(lps)?) } else if self.eat_id(&["imax"]) { let a = self.lvl_atom(lps)?; Level::imax(a, self.lvl_atom(lps)?) } else { self.lvl_atom(lps)? };
        while self.eat_s(Sym::Plus) { let Tok::Num(n) = self.bump() else { return Err(syn(self.pos, "expected int")); }; if n > 256 { return Err(GoalError::from(KernelError::LimitMemoryBudget)); } for _ in 0..n { l = Level::succ(l); } } Ok(l)
    }
    fn expr(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>) -> Result<Term, GoalError> {
        self.expr_exp(lps, eps, ctx, si, None)
    }
    fn expr_exp(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>, exp: Option<&Term>) -> Result<Term, GoalError> {
        self.depth += 1; if self.depth > 256 { return Err(GoalError::new("E-LIMIT:DEPTH", "parse depth")); }
        let res = self.expr_inner(lps, eps, ctx, si, exp); self.depth -= 1; res
    }
    fn expr_inner(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>, exp: Option<&Term>) -> Result<Term, GoalError> {
        if self.eat_id(&["forall", "凡"]) {
            let saved = ctx.len(); let mut bs = self.parse_binders(lps, eps, ctx, si)?;
            if bs.is_empty() {
                let mut names = Vec::new();
                while Self::is_name_tok(self.peek()) { names.push(self.exp_id()?); }
                if names.is_empty() { return Err(syn(self.pos, "expected binder")); }
                self.exp_type_sep()?; let dt = self.expr(lps, eps, ctx, si)?;
                for (ni, n) in names.into_iter().enumerate() {
                    let dti = if ni == 0 { dt.clone() } else { dt.shift(ni as u32, 0, &mut self.budget)? };
                    ctx.push((n.clone(), TaintEffect::clean_s1(), dti.clone(), None));
                    bs.push((n, false, RoleSlot::Value, TaintEffect::clean_s1(), dti));
                }
            }
            self.exp_s(Sym::Com)?; let mut body = self.expr(lps, eps, ctx, si)?; ctx.truncate(saved);
            for (_, _, r, de, dt) in bs.into_iter().rev() { body = Term::Pi { role: r, dom_eff: de, latent_eff: TaintEffect::clean_s1(), dom: Box::new(dt), cod: Box::new(body) }; } return Ok(body);
        }
        if self.eat_id(&["fun", "lam", "函"]) {
            let saved = ctx.len(); let mut bs = self.parse_binders(lps, eps, ctx, si)?;
            let mut next_exp = exp.cloned();
            if bs.is_empty() {
                let mut names = Vec::new();
                while Self::is_name_tok(self.peek()) { names.push(self.exp_id()?); }
                if names.is_empty() { return Err(syn(self.pos, "expected typed fun")); }
                for n in names {
                    let Some(et) = next_exp.take() else { return Err(syn(self.pos, "expected typed fun")); };
                    let Term::Pi { role, dom_eff, dom, cod, .. } = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &et, &mut self.budget)? else { return Err(syn(self.pos, "expected typed fun")); };
                    let dt = *dom; ctx.push((n.clone(), dom_eff.clone(), dt.clone(), None));
                    bs.push((n, role == RoleSlot::Domain, role, dom_eff, dt)); next_exp = Some(*cod);
                }
            } else {
                for _ in &bs {
                    if let Some(et) = next_exp.take() {
                        if let Ok(Term::Pi { cod, .. }) = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &et, &mut self.budget) { next_exp = Some(*cod); }
                    }
                }
            }
            let (has_cap, cap) = self.opt_at_eff(eps)?; cap.forbid_reading_u()?; self.exp_s(Sym::FatArr)?;
            let mut body = self.expr_exp(lps, eps, ctx, si, next_exp.as_ref())?;
            let ce = if !has_cap { self.cap(ctx, &body)? } else { cap }; ctx.truncate(saved);
            for (i, (_, _, r, de, dt)) in bs.into_iter().enumerate().rev() { body = Term::Lam { role: r, dom_eff: de, capture_eff: if i == 0 { ce.clone() } else { TaintEffect::clean_s1() }, dom: Box::new(dt), body: Box::new(body) }; } return Ok(body);
        }
        if self.eat_id(&["let", "令"]) {
            let n = self.exp_id()?; let ann = if self.eat_type_sep() { Some(self.expr(lps, eps, ctx, si)?) } else { None }; self.exp_s(Sym::ColEq)?; let vt = self.expr_exp(lps, eps, ctx, si, ann.as_ref())?;
            let (vty, veff) = infer_type_with_ctx(&self.env, &mut Self::kctx(ctx), &vt, &mut self.budget)?; let dt = ann.unwrap_or(vty);
            if !self.eat_id(&["in"]) && !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) { return Err(syn(self.pos, "expected in/;/、")); }
            ctx.push((n, veff, dt.clone(), Some(vt.clone()))); let bt = self.expr_exp(lps, eps, ctx, si, exp); ctx.pop();
            return Ok(Term::Let { dom: Box::new(dt), val: Box::new(vt), body: Box::new(bt?) });
        }
        if self.eat_id(&["若", "前", "pre"]) {
            let is_pre = matches!(&self.toks[self.pos - 1], Tok::Id(w) if w != "若"); let saved = ctx.len(); let mut ps = Vec::new();
            if is_pre { self.exp_s(Sym::LS)?; if !self.eat_s(Sym::RS) { loop { ps.push(self.expr(lps, eps, ctx, si)?); if !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) { break; } } self.exp_s(Sym::RS)?; } self.exp_s(Sym::Turn)?; }
            else { ps.push(self.expr(lps, eps, ctx, si)?); while self.eat_s(Sym::Com) || self.eat_s(Sym::And) { ps.push(self.expr(lps, eps, ctx, si)?); } if !self.eat_id(&["则"]) { return Err(syn(self.pos, "expected 则")); } }
            for p in &ps { ctx.push((String::new(), TaintEffect::clean_s1(), p.clone(), None)); } let mut cod = self.expr(lps, eps, ctx, si)?; ctx.truncate(saved);
            for p in ps.into_iter().rev() { cod = Term::pi_clean(RoleSlot::Premise, p, cod); } return Ok(cod);
        }
        if self.eat_id(&["由"]) {
            let dom = self.expr(lps, eps, ctx, si)?; if !self.eat_id(&["至"]) { return Err(syn(self.pos, "expected 至")); }
            ctx.push((String::new(), TaintEffect::clean_s1(), dom.clone(), None)); let cod = self.expr(lps, eps, ctx, si); ctx.pop();
            return Ok(Term::pi_clean(RoleSlot::Value, dom, cod?));
        }
        if self.looks_pi() {
            let saved = ctx.len(); let bs = self.parse_binders(lps, eps, ctx, si)?; let (_, lat) = self.opt_at_eff(eps)?; lat.forbid_reading_u()?; self.exp_s(Sym::Arr)?;
            let mut cod = self.expr(lps, eps, ctx, si)?; ctx.truncate(saved); let last = bs.len().saturating_sub(1);
            for (i, (_, _, r, de, dt)) in bs.into_iter().enumerate().rev() { cod = Term::Pi { role: r, dom_eff: de, latent_eff: if i == last { lat.clone() } else { TaintEffect::clean_s1() }, dom: Box::new(dt), cod: Box::new(cod) }; } return Ok(cod);
        }
        let lhs = self.bin(0, lps, eps, ctx, si, exp)?;
        if self.eat_s(Sym::Arr) { ctx.push((String::new(), TaintEffect::clean_s1(), lhs.clone(), None)); let c = self.expr(lps, eps, ctx, si); ctx.pop(); Ok(Term::pi_clean(RoleSlot::Value, lhs, c?)) }
        else if self.eat_s(Sym::Iff) { let rhs = self.bin(0, lps, eps, ctx, si, None)?; let (r1, l1) = (rhs.shift(1, 0, &mut self.budget)?, lhs.shift(1, 0, &mut self.budget)?); Ok(Term::app(Term::app(Term::const_simple(28), Term::pi_clean(RoleSlot::Premise, lhs, r1)), Term::pi_clean(RoleSlot::Premise, rhs, l1))) }
        else { Ok(lhs) }
    }
    fn bin(&mut self, prec: u8, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>, exp: Option<&Term>) -> Result<Term, GoalError> {
        if prec == 2 {
            let lt = if self.eat_s(Sym::Not) { Term::pi_clean(RoleSlot::Premise, self.bin(2, lps, eps, ctx, si, None)?, Term::const_simple(*self.names.get("DFalse").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?)) } else { self.atom(lps, eps, ctx, si, true, exp)? };
            let is_neq = self.eat_s(Sym::Neq);
            if !is_neq && !self.eat_s(Sym::Eq) { return Ok(lt); }
            let rt = self.bin(2, lps, eps, ctx, si, None)?; let eq_id = *self.names.get("DEq").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DEq"))?;
            let mut kc = Self::kctx(ctx); let (lty, _) = infer_type_with_ctx(&self.env, &mut kc, &lt, &mut self.budget)?; let (st, _) = infer_type_with_ctx(&self.env, &mut kc, &lty, &mut self.budget)?;
            let Term::Sort(u) = whnf_with_ctx(&self.env, &mut kc, &st, &mut self.budget)? else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Eq not sort")); };
            let eq_t = Term::mk_apps(Term::const_with(eq_id, vec![u], vec![]), vec![lty, lt, rt], &mut self.budget)?;
            if is_neq {
                let fid = *self.names.get("DFalse").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                return Ok(Term::pi_clean(RoleSlot::Premise, eq_t, Term::const_simple(fid)));
            }
            return Ok(eq_t);
        }
        let (sym, cid) = if prec == 0 { (Sym::Or, 31) } else { (Sym::And, 28) };
        let mut l = self.bin(prec + 1, lps, eps, ctx, si, exp)?; while self.eat_s(sym) { l = Term::app(Term::app(Term::const_simple(cid), l), self.bin(prec + 1, lps, eps, ctx, si, None)?); } Ok(l)
    }
    fn can_atom(&self) -> bool {
        match self.peek() {
            Tok::Id(w) => !matches!(w.as_str(), "in"|"则"|"with"|"与"|"where"|"曰"|"by"|"证"|"以证"|"为"|"至"|"止"|"出域"|"end_domain"|"prelude"|"序"|"引入序"|"inductive"|"归纳"|"def"|"fn"|"定义"|"定"|"名"|"术"|"函"|"theorem"|"定理"|"律"|"partial"|"偏"|"transparent"|"透明"|"opaque"|"不透明"|"offer"|"愿"|"reading"|"读"|"归图"|"构"|"类") && !self.looks_ind_decl_at(self.pos) && !self.looks_domain_decl_at(self.pos),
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
                    if pd == 0 && bd == 0 && sd == 0 && ad == 0 && matches!(self.peek(), Tok::S(Sym::Com | Sym::Dunhao | Sym::RAngle)) { break; }
                    match self.bump() {
                        Tok::S(Sym::LP) => pd += 1,
                        Tok::S(Sym::RP) => { if pd == 0 { return Err(syn(self.pos, "unmatched )")); } pd -= 1; }
                        Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => bd += 1,
                        Tok::S(Sym::RB) => { if bd == 0 { return Err(syn(self.pos, "unmatched }")); } bd -= 1; }
                        Tok::S(Sym::LS) => sd += 1,
                        Tok::S(Sym::RS) => { if sd == 0 { return Err(syn(self.pos, "unmatched ]")); } sd -= 1; }
                        Tok::S(Sym::LAngle) => ad += 1,
                        Tok::S(Sym::RAngle) => { if ad == 0 { return Err(syn(self.pos, "unmatched ⟩")); } ad -= 1; }
                        _ => {}
                    }
                }
                spans.push((s, self.pos));
                if !self.eat_s(Sym::Com) && !self.eat_s(Sym::Dunhao) { break; }
            }
            self.exp_s(Sym::RAngle)?;
        }
        Ok(spans)
    }
    fn elab_anon_ctor(&mut self, spans: &[(usize, usize)], lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>, exp: Option<&Term>) -> Result<Term, GoalError> {
        if let Some(et) = exp {
            let norm = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), et, &mut self.budget)?;
            let mut h = &norm;
            let mut ty_args = Vec::new();
            while let Term::App(f, a) = h { ty_args.push(a.as_ref().clone()); h = f.as_ref(); }
            ty_args.reverse();
            if let Term::Const(ind_id, lvls, effs) = h {
                if let Some(DeclKind::Inductive(info)) = self.env.get(*ind_id).map(|d| d.kind.clone()) {
                    if info.ctor_ids.len() == 1 && ty_args.len() >= info.num_params as usize {
                        let cid = info.ctor_ids[0];
                        let cdecl = self.env.get(cid).unwrap().clone();
                        let DeclKind::Ctor(ci) = &cdecl.kind else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "not ctor")); };
                        let np = info.num_params as usize;
                        let nf = ci.num_fields as usize;
                        let mut cur_ty = cdecl.ty.inst_levels_and_effs(lvls, effs, &mut self.budget)?;
                        let mut cur_term = Term::const_with(cid, lvls.to_vec(), effs.to_vec());
                        for pa in &ty_args[..np] {
                            cur_ty = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &cur_ty, &mut self.budget)?;
                            let Term::Pi { cod, .. } = cur_ty else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "ctor param mismatch")); };
                            cur_term = Term::app(cur_term, pa.clone());
                            cur_ty = cod.subst_top(pa, &mut self.budget)?;
                        }
                        if spans.len() == nf {
                            for &(st, en) in spans {
                                cur_ty = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &cur_ty, &mut self.budget)?;
                                let Term::Pi { dom, cod, .. } = cur_ty else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "ctor field mismatch")); };
                                self.pos = st;
                                let it = self.expr_exp(lps, eps, ctx, si, Some(&dom))?;
                                if self.pos != en { return Err(syn(self.pos, "unexpected token inside ⟨...⟩")); }
                                cur_term = Term::app(cur_term, it.clone());
                                cur_ty = cod.subst_top(&it, &mut self.budget)?;
                            }
                            return Ok(cur_term);
                        } else if spans.len() > nf && nf == 2 {
                            cur_ty = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &cur_ty, &mut self.budget)?;
                            let Term::Pi { dom: dom0, cod: cod0, .. } = cur_ty else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "ctor field mismatch")); };
                            self.pos = spans[0].0;
                            let first = self.expr_exp(lps, eps, ctx, si, Some(&dom0))?;
                            if self.pos != spans[0].1 { return Err(syn(self.pos, "unexpected token inside ⟨...⟩")); }
                            let rest_pi = whnf_with_ctx(&self.env, &mut Self::kctx(ctx), &cod0.subst_top(&first, &mut self.budget)?, &mut self.budget)?;
                            let Term::Pi { dom: dom1, .. } = rest_pi else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "ctor field 1 mismatch")); };
                            let rest = self.elab_anon_ctor(&spans[1..], lps, eps, ctx, si, Some(&dom1))?;
                            return Ok(Term::app(Term::app(cur_term, first), rest));
                        }
                        return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "⟨...⟩ arity mismatch"));
                    }
                }
            }
        }
        if spans.len() < 2 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "⟨...⟩ requires expected type")); }
        self.pos = spans[0].0;
        let a = self.expr(lps, eps, ctx, si)?;
        if self.pos != spans[0].1 { return Err(syn(self.pos, "unexpected token inside ⟨...⟩")); }
        let b = if spans.len() == 2 {
            self.pos = spans[1].0;
            let t = self.expr(lps, eps, ctx, si)?;
            if self.pos != spans[1].1 { return Err(syn(self.pos, "unexpected token inside ⟨...⟩")); }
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
                return Ok(Term::mk_apps(Term::const_simple(29), vec![a_ty, b_ty, a, b], &mut self.budget)?);
            }
        }
        if let (Term::Sort(Level::Succ(u)), Term::Sort(Level::Succ(v))) = (sa, sb) {
            for pname in ["Prod", "积"] {
                if let Some(&pid) = self.names.get(pname) {
                    if let Some(DeclKind::Inductive(info)) = self.env.get(pid).map(|d| &d.kind) {
                        if info.num_params == 2 && info.ctor_ids.len() == 1 {
                            let mk_id = info.ctor_ids[0];
                            let lvls = if self.env.get(pid).unwrap().level_params == 2 { vec![*u, *v] } else { vec![] };
                            return Ok(Term::mk_apps(Term::const_with(mk_id, lvls, vec![]), vec![a_ty, b_ty, a, b], &mut self.budget)?);
                        }
                    }
                }
            }
        }
        Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "cannot infer ⟨a, b⟩"))
    }
    fn atom(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>, with_args: bool, exp: Option<&Term>) -> Result<Term, GoalError> {
        let non_id = if self.eat_id(&["Prop", "命"]) { Some(Term::Sort(Level::Zero)) }
            else if self.eat_id(&["Type"]) { let l = if matches!(self.peek(), Tok::Num(_) | Tok::S(Sym::LP)) || (matches!(self.peek(), Tok::Id(w) if !matches!(w.as_str(), "in"|"则"|"with"|"与"|"where"|"曰"|"by"|"证"|"以证"|"为"|"至")) && !self.is_decl_head_at(self.pos)) { self.lvl_atom(lps)? } else { Level::Zero }; Some(Term::Sort(Level::succ(l))) }
            else if self.eat_id(&["型"]) { let l = if let Tok::Num(n) = self.peek().clone() { self.bump(); if n > 256 { return Err(GoalError::from(KernelError::LimitMemoryBudget)); } let mut lv = Level::Zero; for _ in 0..n { lv = Level::succ(lv); } lv } else { Level::Zero }; Some(Term::Sort(Level::succ(l))) }
            else if self.eat_id(&["Sort"]) { Some(Term::Sort(self.lvl_atom(lps)?)) }
            else if self.eat_s(Sym::LP) { let e = self.expr_exp(lps, eps, ctx, si, exp)?; if self.eat_type_sep() { let _ = self.expr(lps, eps, ctx, si)?; } self.exp_s(Sym::RP)?; Some(e) }
            else if self.eat_s(Sym::LAngle) { let spans = self.parse_anon_ctor_spans()?; let after = self.pos; let t = self.elab_anon_ctor(&spans, lps, eps, ctx, si, exp)?; self.pos = after; Some(t) }
            else if let Tok::Num(n) = self.peek().clone() { self.bump(); if self.env.get(11).is_none() { return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", "DNat")); } if n > 512 { return Err(GoalError::from(KernelError::LimitMemoryBudget)); } let mut t = Term::const_simple(11); for _ in 0..n { self.budget.charge_alloc(64)?; t = Term::app(Term::const_simple(12), t); } Some(t) } else { None };
        let mut arg_ts = Vec::new();
        if let Some(h) = non_id { if with_args { while self.can_atom() { arg_ts.push(self.atom(lps, eps, ctx, si, false, None)?); } } return Ok(Term::mk_apps(h, arg_ts, &mut self.budget)?); }
        let explicit = self.eat_s(Sym::At); let name = self.exp_id()?;
        if self.readings.contains(&name) { return Err(GoalError::new("E-READ-IMPORT", name)); } if self.offers.contains(&name) { return Err(GoalError::new("E-FW2-OFFER-LOGICAL", name)); }
        let (lvls, effs) = (self.list(Sym::DotLB, |s| s.lvl(lps))?, self.list(Sym::AtLB, |s| s.parse_eff(eps))?);
        if with_args { while self.can_atom() { arg_ts.push(self.atom(lps, eps, ctx, si, false, None)?); } }
        if let Some(pos) = ctx.iter().rposition(|b| b.0 == name) { if ctx[pos].1.is_reading_u() { return Err(GoalError::new("E-READ-IMPORT", name)); } return Ok(Term::mk_apps(Term::Var((ctx.len() - 1 - pos) as u32), arg_ts, &mut self.budget)?); }
        if let Some((sn, sid, slp, sep)) = si { if name == sn { return Ok(Term::mk_apps(Term::const_with(sid, lvls.unwrap_or_else(|| (0..slp).map(Level::Param).collect()), effs.unwrap_or_else(|| (0..sep).map(|i| TaintEffect::eff_var(Stratum::S1, i)).collect())), arg_ts, &mut self.budget)?); } }
        let Some(cid) = self.resolve_name(&name) else {
            if !explicit && lvls.is_none() && effs.is_none() {
                if let Some(m) = self.try_macro(&name, &arg_ts, ctx)? { return Ok(m); }
            }
            return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", name));
        };
        let decl = self.env.get(cid).ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", name.clone()))?.clone();
        let es = match effs { Some(v) => { if v.len() != decl.eff_params as usize { return Err(GoalError::from(KernelError::EffArityMismatch { expected: decl.eff_params as usize, got: v.len() })); } for e in &v { e.forbid_reading_u()?; } v } None => vec![TaintEffect::clean_s1(); decl.eff_params as usize] };
        let mut lv_slots: Vec<Option<Level>> = match lvls { Some(v) => { if v.len() != decl.level_params as usize { return Err(GoalError::from(KernelError::LevelArityMismatch { expected: decl.level_params as usize, got: v.len() })); } v.into_iter().map(Some).collect() } None => vec![None; decl.level_params as usize] };
        let k = if explicit || !with_args { 0 } else { self.imps.get(&cid).copied().unwrap_or(0) };
        let mut all_args = Vec::new();
        if !arg_ts.is_empty() && (k > 0 || (lv_slots.iter().any(Option::is_none) && decl.level_params > 0)) {
            let mut cur_ty = decl.ty.inst_levels_and_effs(&(0..decl.level_params).map(Level::Param).collect::<Vec<_>>(), &es, &mut self.budget)?;
            let (mut doms, mut kc) = (Vec::new(), Self::kctx(ctx));
            for _ in 0..(k + arg_ts.len()) { cur_ty = whnf_with_ctx(&self.env, &[], &cur_ty, &mut self.budget)?; let Term::Pi { dom, cod, .. } = cur_ty else { break; }; doms.push(*dom); cur_ty = *cod; }
            let mut imps = vec![None; k];
            for (i, at) in arg_ts.iter().enumerate() { if let Some(d) = doms.get(k + i) { let (aty, _) = infer_type_with_ctx(&self.env, &mut kc, at, &mut self.budget)?; match_pat(d, &aty, k + i, &mut imps, &mut lv_slots); } }
            for (j, imp) in imps.into_iter().enumerate() { let t = imp.ok_or_else(|| GoalError::new("E-ELAB-UNSOLVED-META", format!("implicit on {}", name)))?; if let Some(d) = doms.get(j) { if let Ok((ity, _)) = infer_type_with_ctx(&self.env, &mut kc, &t, &mut self.budget) { match_pat(d, &ity, j, &mut [], &mut lv_slots); } } all_args.push(t); }
        }
        all_args.extend(arg_ts); let final_lvls: Vec<Level> = lv_slots.into_iter().map(|o| o.unwrap_or(Level::Zero)).collect();
        if all_args.iter().any(|t| matches!(t, Term::Lam { .. })) {
            let mut cur_ty = decl.ty.inst_levels_and_effs(&final_lvls, &es, &mut self.budget)?;
            for i in 0..all_args.len() { cur_ty = whnf_with_ctx(&self.env, &[], &cur_ty, &mut self.budget)?; let Term::Pi { dom, cod, .. } = cur_ty else { break; }; align_lam(&mut all_args[i], &dom); cur_ty = cod.subst_top(&all_args[i], &mut self.budget)?; }
        }
        Ok(Term::mk_apps(Term::const_with(cid, final_lvls, es), all_args, &mut self.budget)?)
    }
    fn macro_arrow(&mut self, dom: Term, cod: Term) -> Result<Term, GoalError> {
        Ok(Term::pi_clean(RoleSlot::Value, dom, cod.shift(1, 0, &mut self.budget)?))
    }
    fn macro_not(false_id: ConstId, pred: Term) -> Term {
        Term::pi_clean(RoleSlot::Premise, pred, Term::const_simple(false_id))
    }
    fn macro_and(and_id: ConstId, lhs: Term, rhs: Term) -> Term {
        Term::app(Term::app(Term::const_simple(and_id), lhs), rhs)
    }
    fn classify_rel_or_proj(&mut self, ctx: &mut Ctx, rq_ty: &Term) -> Result<(Term, Option<Term>), GoalError> {
        let mut kc = Self::kctx(ctx);
        let Term::Pi { dom, cod, .. } = whnf_with_ctx(&self.env, &mut kc, rq_ty, &mut self.budget)? else {
            return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "macro expects relation or projection"));
        };
        let alpha = *dom;
        ctx.push((String::from("_m_x"), TaintEffect::clean_s1(), alpha.clone(), None));
        let mut kc1 = Self::kctx(ctx);
        let is_rel = match whnf_with_ctx(&self.env, &mut kc1, &cod, &mut self.budget) {
            Ok(Term::Pi { dom: dom2, cod: cod2, .. }) => {
                ctx.push((String::from("_m_y"), TaintEffect::clean_s1(), *dom2, None));
                let mut kc2 = Self::kctx(ctx);
                let ok = matches!(whnf_with_ctx(&self.env, &mut kc2, &cod2, &mut self.budget), Ok(Term::Sort(Level::Zero)));
                ctx.pop();
                ok
            }
            _ => false,
        };
        ctx.pop();
        Ok((alpha, if is_rel { None } else { Some(*cod) }))
    }
    fn macro_rel_app(&mut self, ctx: &Ctx, rq: &Term, proj_cod: Option<&Term>, u1: &Term, u2: &Term) -> Result<Term, GoalError> {
        let Some(cod1) = proj_cod else { return Ok(Term::app(Term::app(rq.clone(), u1.clone()), u2.clone())); };
        let eq_id = *self.names.get("DEq").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DEq"))?;
        let beta = cod1.subst_top(u1, &mut self.budget)?;
        let mut kc = Self::kctx(ctx);
        let (st, _) = infer_type_with_ctx(&self.env, &mut kc, &beta, &mut self.budget)?;
        let Term::Sort(u) = whnf_with_ctx(&self.env, &mut kc, &st, &mut self.budget)? else {
            return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "projection codomain not sort"));
        };
        Ok(Term::mk_apps(Term::const_with(eq_id, vec![u], vec![]), vec![beta, Term::app(rq.clone(), u1.clone()), Term::app(rq.clone(), u2.clone())], &mut self.budget)?)
    }
    fn build_macro_box(&mut self, r: &Term, p: &Term, alpha: &Term, x: &Term) -> Result<Term, GoalError> {
        let (r1, p1, x1) = (r.shift(1, 0, &mut self.budget)?, p.shift(1, 0, &mut self.budget)?, x.shift(1, 0, &mut self.budget)?);
        let rel = Term::app(Term::app(r1, x1), Term::Var(0));
        let imp = self.macro_arrow(rel, Term::app(p1, Term::Var(0)))?;
        Ok(Term::pi_clean(RoleSlot::Value, alpha.clone(), imp))
    }
    fn build_macro_closed(&mut self, ctx: &mut Ctx, rq: &Term, proj_cod: Option<&Term>, c: &Term, alpha: &Term) -> Result<Term, GoalError> {
        let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
        ctx.push((String::from("_x"), TaintEffect::clean_s1(), alpha.clone(), None));
        ctx.push((String::from("_y"), TaintEffect::clean_s1(), alpha1.clone(), None));
        let rq2 = rq.shift(2, 0, &mut self.budget)?;
        let proj2 = match proj_cod { Some(pc) => Some(pc.shift(2, 1, &mut self.budget)?), None => None };
        let rel = self.macro_rel_app(ctx, &rq2, proj2.as_ref(), &Term::Var(1), &Term::Var(0));
        ctx.pop(); ctx.pop();
        let rel = rel?;
        let c2 = c.shift(2, 0, &mut self.budget)?;
        let (cx, cy) = (Term::app(c2.clone(), Term::Var(1)), Term::app(c2, Term::Var(0)));
        let imp2 = self.macro_arrow(rel, cy)?;
        let imp1 = self.macro_arrow(cx, imp2)?;
        Ok(Term::pi_clean(RoleSlot::Value, alpha.clone(), Term::pi_clean(RoleSlot::Value, alpha1, imp1)))
    }
    fn build_macro_split4(&mut self, ctx: &Ctx, and_id: ConstId, false_id: ConstId, rq: &Term, proj_cod: Option<&Term>, p: &Term, u1: &Term, u2: &Term) -> Result<Term, GoalError> {
        let rel = self.macro_rel_app(ctx, rq, proj_cod, u1, u2)?;
        let pu1 = Term::app(p.clone(), u1.clone());
        let not_pu2 = Self::macro_not(false_id, Term::app(p.clone(), u2.clone()));
        Ok(Self::macro_and(and_id, rel, Self::macro_and(and_id, pu1, not_pu2)))
    }
    fn build_macro_obs5(&mut self, ctx: &mut Ctx, and_id: ConstId, false_id: ConstId, rq: &Term, proj_cod: Option<&Term>, alpha: &Term, p: &Term, c: &Term, u1: &Term, u2: &Term) -> Result<Term, GoalError> {
        let rel = self.macro_rel_app(ctx, rq, proj_cod, u1, u2)?;
        let pu1 = Term::app(p.clone(), u1.clone());
        let not_pu2 = Self::macro_not(false_id, Term::app(p.clone(), u2.clone()));
        let closed_c = self.build_macro_closed(ctx, rq, proj_cod, c, alpha)?;
        let (p1, c1) = (p.shift(1, 0, &mut self.budget)?, c.shift(1, 0, &mut self.budget)?);
        let af_body = self.macro_arrow(Term::app(p1.clone(), Term::Var(0)), Term::app(c1.clone(), Term::Var(0)))?;
        let ab_body = self.macro_arrow(Term::app(c1, Term::Var(0)), Term::app(p1, Term::Var(0)))?;
        let agree_fwd = Term::pi_clean(RoleSlot::Value, alpha.clone(), af_body);
        let agree_bwd = Term::pi_clean(RoleSlot::Value, alpha.clone(), ab_body);
        let not_agree = Self::macro_not(false_id, Self::macro_and(and_id, agree_fwd, agree_bwd));
        let t = self.macro_arrow(closed_c, not_agree)?;
        let t = self.macro_arrow(not_pu2, t)?;
        let t = self.macro_arrow(pu1, t)?;
        self.macro_arrow(rel, t)
    }
    fn build_macro_gfp2(&mut self, f: &Term, alpha: &Term, x: &Term) -> Result<Term, GoalError> {
        let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
        let pred1 = Term::pi_clean(RoleSlot::Value, alpha1, Term::prop());
        let alpha2 = alpha.shift(2, 0, &mut self.budget)?;
        let f3 = f.shift(3, 0, &mut self.budget)?;
        let pf_imp = self.macro_arrow(Term::app(Term::Var(1), Term::Var(0)), Term::app(Term::app(f3, Term::Var(1)), Term::Var(0)))?;
        let post_fixed = Term::pi_clean(RoleSlot::Value, alpha2, pf_imp);
        let kx = Term::app(Term::Var(0), x.shift(2, 0, &mut self.budget)?);
        let kx_z = self.macro_arrow(kx, Term::Var(1))?;
        let inner = self.macro_arrow(post_fixed, kx_z)?;
        let branch = Term::pi_clean(RoleSlot::Value, pred1, inner);
        let outer = self.macro_arrow(branch, Term::Var(0))?;
        Ok(Term::pi_clean(RoleSlot::Value, Term::prop(), outer))
    }
    fn try_macro(&mut self, name: &str, args: &[Term], ctx: &mut Ctx) -> Result<Option<Term>, GoalError> {
        let kind = match name {
            "必" | "Box" | "必然" => 0u8,
            "闭证" | "Closed" | "ModalClosed" => 1,
            "商裂" | "FiberSplit" => 2,
            "观盲" | "ObsBlind" => 3,
            "极核" | "Gfp" | "ViabilityKernel" => 4,
            "不蕴" | "NotEntails" => 5,
            _ => return Ok(None),
        };
        if args.is_empty() { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", format!("macro '{}' requires args", name))); }
        let mut kc = Self::kctx(ctx);
        match kind {
            0 => {
                if args.len() != 2 && args.len() != 3 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Box arity")); }
                let (r_ty, r_eff) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (p_ty, p_eff) = infer_type_with_ctx(&self.env, &mut kc, &args[1], &mut self.budget)?;
                let _ = p_ty;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &r_ty)?;
                if proj.is_some() { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Box expects relation")); }
                if args.len() == 3 {
                    return Ok(Some(self.build_macro_box(&args[0], &args[1], &alpha, &args[2])?));
                }
                let (r1, p1, a1) = (args[0].shift(1, 0, &mut self.budget)?, args[1].shift(1, 0, &mut self.budget)?, alpha.shift(1, 0, &mut self.budget)?);
                let body = self.build_macro_box(&r1, &p1, &a1, &Term::Var(0))?;
                let cap = r_eff.join(&p_eff)?;
                Ok(Some(Term::Lam { role: RoleSlot::Value, dom_eff: TaintEffect::clean_s1(), capture_eff: cap, dom: Box::new(alpha), body: Box::new(body) }))
            }
            1 => {
                if args.len() != 2 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Closed arity")); }
                let (r_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &r_ty)?;
                Ok(Some(self.build_macro_closed(ctx, &args[0], proj.as_ref(), &args[1], &alpha)?))
            }
            2 => {
                if args.len() != 2 && args.len() != 4 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "FiberSplit arity")); }
                let false_id = *self.names.get("DFalse").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                let (rq_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &rq_ty)?;
                if args.len() == 4 {
                    return Ok(Some(self.build_macro_split4(ctx, 28, false_id, &args[0], proj.as_ref(), &args[1], &args[2], &args[3])?));
                }
                ctx.push((String::from("_Z"), TaintEffect::clean_s1(), Term::prop(), None));
                let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
                ctx.push((String::from("_u1"), TaintEffect::clean_s1(), alpha1.clone(), None));
                let alpha2 = alpha.shift(2, 0, &mut self.budget)?;
                ctx.push((String::from("_u2"), TaintEffect::clean_s1(), alpha2.clone(), None));
                let rq3 = args[0].shift(3, 0, &mut self.budget)?;
                let proj3 = match &proj { Some(pc) => Some(pc.shift(3, 1, &mut self.budget)?), None => None };
                let p3 = args[1].shift(3, 0, &mut self.budget)?;
                let body4 = self.build_macro_split4(ctx, 28, false_id, &rq3, proj3.as_ref(), &p3, &Term::Var(1), &Term::Var(0));
                ctx.pop(); ctx.pop(); ctx.pop();
                let inner_imp = self.macro_arrow(body4?, Term::Var(2))?;
                let branch = Term::pi_clean(RoleSlot::Value, alpha1, Term::pi_clean(RoleSlot::Value, alpha2, inner_imp));
                let outer = self.macro_arrow(branch, Term::Var(0))?;
                Ok(Some(Term::pi_clean(RoleSlot::Value, Term::prop(), outer)))
            }
            3 => {
                if args.len() != 3 && args.len() != 5 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "ObsBlind arity")); }
                let false_id = *self.names.get("DFalse").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                let (rq_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &rq_ty)?;
                if args.len() == 5 {
                    return Ok(Some(self.build_macro_obs5(ctx, 28, false_id, &args[0], proj.as_ref(), &alpha, &args[1], &args[2], &args[3], &args[4])?));
                }
                let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
                ctx.push((String::from("_u1"), TaintEffect::clean_s1(), alpha.clone(), None));
                ctx.push((String::from("_u2"), TaintEffect::clean_s1(), alpha1.clone(), None));
                let rq2 = args[0].shift(2, 0, &mut self.budget)?;
                let proj2 = match &proj { Some(pc) => Some(pc.shift(2, 1, &mut self.budget)?), None => None };
                let (a2, p2, c2) = (alpha.shift(2, 0, &mut self.budget)?, args[1].shift(2, 0, &mut self.budget)?, args[2].shift(2, 0, &mut self.budget)?);
                let body5 = self.build_macro_obs5(ctx, 28, false_id, &rq2, proj2.as_ref(), &a2, &p2, &c2, &Term::Var(1), &Term::Var(0));
                ctx.pop(); ctx.pop();
                Ok(Some(Term::pi_clean(RoleSlot::Value, alpha, Term::pi_clean(RoleSlot::Value, alpha1, body5?))))
            }
            4 => {
                if args.len() != 2 && args.len() != 3 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Gfp arity")); }
                if args.len() == 2 {
                    let (f_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                    let Term::Pi { dom: pred_ty, .. } = whnf_with_ctx(&self.env, &mut kc, &f_ty, &mut self.budget)? else {
                        return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Gfp expects operator"));
                    };
                    let Term::Pi { dom: alpha, .. } = whnf_with_ctx(&self.env, &mut kc, &pred_ty, &mut self.budget)? else {
                        return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Gfp expects predicate"));
                    };
                    return Ok(Some(self.build_macro_gfp2(&args[0], &alpha, &args[1])?));
                }
                let (r_ty, r_eff) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let (_, g_eff) = infer_type_with_ctx(&self.env, &mut kc, &args[1], &mut self.budget)?;
                let (alpha, proj) = self.classify_rel_or_proj(ctx, &r_ty)?;
                if proj.is_some() { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Gfp expects relation")); }
                let pred_ty = Term::pi_clean(RoleSlot::Value, alpha.clone(), Term::prop());
                let alpha1 = alpha.shift(1, 0, &mut self.budget)?;
                let gu = Term::app(args[1].shift(2, 0, &mut self.budget)?, Term::Var(0));
                let r2 = args[0].shift(2, 0, &mut self.budget)?;
                let a2 = alpha.shift(2, 0, &mut self.budget)?;
                let box_rku = self.build_macro_box(&r2, &Term::Var(1), &a2, &Term::Var(0))?;
                let body = Self::macro_and(28, gu, box_rku);
                let inner_lam = Term::Lam { role: RoleSlot::Value, dom_eff: TaintEffect::clean_s1(), capture_eff: TaintEffect::clean_s1(), dom: Box::new(alpha1), body: Box::new(body) };
                let f_guard = Term::Lam { role: RoleSlot::Value, dom_eff: TaintEffect::clean_s1(), capture_eff: r_eff.join(&g_eff)?, dom: Box::new(pred_ty), body: Box::new(inner_lam) };
                Ok(Some(self.build_macro_gfp2(&f_guard, &alpha, &args[2])?))
            }
            _ => {
                if args.len() != 2 { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "NotEntails arity")); }
                let false_id = *self.names.get("DFalse").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?;
                let (p_ty, _) = infer_type_with_ctx(&self.env, &mut kc, &args[0], &mut self.budget)?;
                let norm_pty = whnf_with_ctx(&self.env, &mut kc, &p_ty, &mut self.budget)?;
                let entails = match norm_pty {
                    Term::Sort(Level::Zero) => self.macro_arrow(args[0].clone(), args[1].clone())?,
                    Term::Pi { dom: alpha, cod: cod1, .. } => {
                        ctx.push((String::from("_x"), TaintEffect::clean_s1(), (*alpha).clone(), None));
                        let mut kc1 = Self::kctx(ctx);
                        let norm1 = whnf_with_ctx(&self.env, &mut kc1, &cod1, &mut self.budget)?;
                        let ent = match norm1 {
                            Term::Sort(Level::Zero) => {
                                let (p1, q1) = (args[0].shift(1, 0, &mut self.budget)?, args[1].shift(1, 0, &mut self.budget)?);
                                let imp = self.macro_arrow(Term::app(p1, Term::Var(0)), Term::app(q1, Term::Var(0)))?;
                                Term::pi_clean(RoleSlot::Value, *alpha, imp)
                            }
                            Term::Pi { dom: beta, .. } => {
                                let pxy = Term::app(Term::app(args[0].shift(2, 0, &mut self.budget)?, Term::Var(1)), Term::Var(0));
                                let qxy = Term::app(Term::app(args[1].shift(2, 0, &mut self.budget)?, Term::Var(1)), Term::Var(0));
                                let imp = self.macro_arrow(pxy, qxy)?;
                                Term::pi_clean(RoleSlot::Value, *alpha, Term::pi_clean(RoleSlot::Value, *beta, imp))
                            }
                            _ => { ctx.pop(); return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "NotEntails cod")); }
                        };
                        ctx.pop();
                        ent
                    }
                    _ => return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "NotEntails type")),
                };
                Ok(Some(Self::macro_not(false_id, entails)))
            }
        }
    }
    fn sig_head(&mut self) -> Result<(String, Vec<String>, Vec<String>, TaintEffect), GoalError> {
        let name = self.exp_id()?; let lps = self.list(Sym::DotLB, |s| s.exp_id())?.unwrap_or_default(); let eps = self.list(Sym::AtLB, |s| s.exp_id())?.unwrap_or_default();
        let eff = if self.eat_s(Sym::LS) { let e = self.parse_eff(&eps)?; self.exp_s(Sym::RS)?; e } else { TaintEffect::clean_s1() }; eff.forbid_reading_u()?;
        Ok((name, lps, eps, eff))
    }
    fn peek_binder_names(&self) -> Vec<String> {
        let (mut out, mut p) = (Vec::new(), self.pos);
        while let Some(t) = self.toks.get(p) {
            let brace = match t { Tok::S(Sym::LP) if self.looks_binder_at(p, false) => false, Tok::S(Sym::LB) if self.looks_binder_at(p, true) => true, _ => break };
            let (open, close) = if brace { (Sym::LB, Sym::RB) } else { (Sym::LP, Sym::RP) }; p += 1;
            while let Some(nt) = self.toks.get(p) { if Self::is_name_tok(nt) { if let Tok::Id(s) = nt { out.push(s.clone()); } p += 1; } else { break; } }
            let mut d = 1usize;
            while d > 0 { match self.toks.get(p) { Some(Tok::S(s)) if *s == open => d += 1, Some(Tok::S(s)) if *s == close => d -= 1, None => break, _ => {} } p += 1; }
        }
        out
    }
    fn build_cand(&self, decl_name: &str, allow_self: bool, is_struct: bool, exp_names: &[String]) -> Vec<(DomEntry, bool)> {
        let mut cand = Vec::new();
        let can_qi = is_struct && !exp_names.iter().any(|n| n == "其") && !self.domains.iter().any(|d| d.name == "其") && !self.names.contains_key("其") && decl_name != "其";
        if can_qi { cand.push((DomEntry { name: String::from("其"), imp: false, role: RoleSlot::Value, eff: TaintEffect::clean_s1(), ty: Term::type0(), span: None }, true)); }
        for d in &self.domains {
            if !exp_names.contains(&d.name) && (!allow_self || d.name != decl_name) { cand.push((d.clone(), false)); }
        }
        cand
    }
    fn rebuild_kept_cand(&mut self, kept: Vec<(DomEntry, bool)>, lps: &[String]) -> Result<Vec<(DomEntry, bool)>, GoalError> {
        let save_pos = self.pos;
        let mut out: Vec<(DomEntry, bool)> = Vec::with_capacity(kept.len());
        let mut tmp_ctx: Ctx = Vec::new();
        for (mut entry, is_qi) in kept {
            if !is_qi {
                if let Some((ts, _te)) = entry.span {
                    self.pos = ts;
                    entry.ty = self.expr(lps, &[], &mut tmp_ctx, None)?;
                }
            }
            tmp_ctx.push((entry.name.clone(), entry.eff.clone(), entry.ty.clone(), None));
            out.push((entry, is_qi));
        }
        self.pos = save_pos;
        Ok(out)
    }
    fn parse_dom_entries(&mut self, lps: &[String]) -> Result<Vec<DomEntry>, GoalError> {
        let mut entries = Vec::new();
        let mut dctx: Ctx = self.domains.iter().map(|d| (d.name.clone(), d.eff.clone(), d.ty.clone(), None)).collect();
        let mut pushed_any_parens = false;
        while (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false)) || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true)) {
            pushed_any_parens = true;
            let imp = self.bump() == Tok::S(Sym::LB);
            let mut names = Vec::new();
            while Self::is_name_tok(self.peek()) { names.push(self.exp_id()?); }
            if names.is_empty() { return Err(syn(self.pos, "expected domain binder")); }
            self.exp_type_sep()?;
            let ts = self.pos;
            let dt = self.expr(lps, &[], &mut dctx, None)?;
            let te = self.pos;
            let (_, de) = self.opt_at_eff(&[])?;
            de.forbid_reading_u()?;
            self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
            for (ni, n) in names.into_iter().enumerate() {
                let dti = if ni == 0 { dt.clone() } else { dt.shift(ni as u32, 0, &mut self.budget)? };
                dctx.push((n.clone(), de.clone(), dti.clone(), None));
                entries.push(DomEntry { name: n, imp, role, eff: de.clone(), ty: dti, span: Some((ts, te)) });
            }
        }
        if !pushed_any_parens {
            loop {
                let mut dnames = Vec::new();
                while !self.is_decl_head_at(self.pos) && Self::is_name_tok(self.peek()) { dnames.push(self.exp_id()?); }
                if dnames.is_empty() { return Err(syn(self.pos, "expected domain name after '域'")); }
                let (dty, span) = if self.eat_type_sep() {
                    let ts = self.pos;
                    let t = self.expr(lps, &[], &mut dctx, None)?;
                    (t, Some((ts, self.pos)))
                } else { (Term::type0(), None) };
                for (ni, dn) in dnames.into_iter().enumerate() {
                    let dtyi = if ni == 0 { dty.clone() } else { dty.shift(ni as u32, 0, &mut self.budget)? };
                    dctx.push((dn.clone(), TaintEffect::clean_s1(), dtyi.clone(), None));
                    entries.push(DomEntry { name: dn, imp: false, role: RoleSlot::Value, eff: TaintEffect::clean_s1(), ty: dtyi, span });
                }
                if self.eat_s(Sym::Dunhao) || self.eat_s(Sym::Com) {
                    if (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false)) || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true)) {
                        while (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false)) || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true)) {
                            let imp = self.bump() == Tok::S(Sym::LB);
                            let mut names = Vec::new();
                            while Self::is_name_tok(self.peek()) { names.push(self.exp_id()?); }
                            self.exp_type_sep()?;
                            let ts = self.pos;
                            let dt = self.expr(lps, &[], &mut dctx, None)?;
                            let te = self.pos;
                            let (_, de) = self.opt_at_eff(&[])?;
                            de.forbid_reading_u()?;
                            self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
                            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
                            for (ni, n) in names.into_iter().enumerate() {
                                let dti = if ni == 0 { dt.clone() } else { dt.shift(ni as u32, 0, &mut self.budget)? };
                                dctx.push((n.clone(), de.clone(), dti.clone(), None));
                                entries.push(DomEntry { name: n, imp, role, eff: de.clone(), ty: dti, span: Some((ts, te)) });
                            }
                        }
                        if !self.eat_s(Sym::Dunhao) && !self.eat_s(Sym::Com) { break; }
                    }
                    continue;
                }
                break;
            }
        }
        Ok(entries)
    }
    fn mark_cand_fvs(&mut self, t: &Term, cand_len: usize, extra_len: usize, used: &mut [bool]) -> Result<(), GoalError> {
        for fv in t.collect_free_vars(&mut self.budget)? {
            if let Some(pos) = (cand_len + extra_len).checked_sub(1 + fv as usize) { if pos < cand_len { used[pos] = true; } }
        }
        Ok(())
    }
    fn close_cand_deps(&mut self, cand: &[(DomEntry, bool)], used: &mut [bool]) -> Result<(), GoalError> {
        for i in (0..cand.len()).rev() {
            if !used[i] || cand[i].1 { continue; }
            let Some(dom_idx) = self.domains.iter().position(|d| d.name == cand[i].0.name) else { continue; };
            for fv in cand[i].0.ty.collect_free_vars(&mut self.budget)? {
                if let Some(src_idx) = dom_idx.checked_sub(1 + fv as usize) {
                    if let Some(src_dom) = self.domains.get(src_idx) {
                        if let Some(ci) = cand.iter().position(|(c, is_q)| !*is_q && c.name == src_dom.name) { used[ci] = true; }
                    }
                }
            }
        }
        Ok(())
    }
    fn parse_name_list(&mut self) -> Result<Vec<String>, GoalError> {
        let mut names = Vec::new();
        while Self::is_name_tok(self.peek()) { names.push(self.exp_id()?); }
        if names.is_empty() { return Err(syn(self.pos, "expected field name")); }
        Ok(names)
    }
    fn skip_body(&mut self) -> Result<(usize, usize), GoalError> {
        let start = self.pos; let _unbraced = self.eat_id(&["by", "证", "以证"]) && *self.peek() != Tok::S(Sym::LB); let mut d = 0usize;
        while *self.peek() != Tok::Eof {
            if d == 0 && (*self.peek() == Tok::S(Sym::Semi) || *self.peek() == Tok::S(Sym::Period) || self.is_decl_head_at(self.pos) || (!self.domain_scopes.is_empty() && (*self.peek() == Tok::S(Sym::RB) || matches!(self.peek(), Tok::Id(w) if w == "止")))) { break; }
            match self.bump() { Tok::S(Sym::LP | Sym::LB | Sym::LS | Sym::DotLB | Sym::AtLB | Sym::LAngle) => d += 1, Tok::S(Sym::RP | Sym::RB | Sym::RS | Sym::RAngle) => { if d == 0 { return Err(syn(self.pos, "unmatched bracket")); } d -= 1; } _ => {} }
        }
        if d != 0 { return Err(syn(self.pos, "unclosed bracket")); } Ok((start, self.pos))
    }
    fn has_more_vals(&self) -> bool {
        let mut paren_d = 0usize;
        let mut brace_stack: Vec<bool> = vec![true; self.domain_scopes.iter().filter(|(_, _, br)| *br).count()];
        let mut in_dom_head = false;
        for (off, t) in self.toks[self.pos..].iter().enumerate() {
            match t {
                Tok::S(Sym::LP | Sym::LS) => { paren_d += 1; }
                Tok::S(Sym::RP | Sym::RS) => { paren_d = paren_d.saturating_sub(1); }
                Tok::S(Sym::DotLB | Sym::AtLB) => { brace_stack.push(false); }
                Tok::S(Sym::LB) => {
                    let is_dom = paren_d == 0 && in_dom_head && brace_stack.iter().all(|&b| b) && !self.looks_binder_at(self.pos + off, true);
                    brace_stack.push(is_dom);
                    if is_dom { in_dom_head = false; }
                }
                Tok::S(Sym::RB) => { brace_stack.pop(); }
                Tok::S(Sym::Semi | Sym::Period) => { if paren_d == 0 { in_dom_head = false; } }
                Tok::Id(w) if paren_d == 0 && brace_stack.iter().all(|&b| b) => {
                    if w == "域" { in_dom_head = true; }
                    else if matches!(w.as_str(), "def"|"fn"|"定义"|"定"|"名"|"术"|"函"|"theorem"|"定理"|"律"|"归图") { return true; }
                    else if matches!(w.as_str(), "prelude"|"序"|"引入序"|"inductive"|"归纳"|"型"|"构"|"类"|"offer"|"愿"|"reading"|"读"|"止"|"出域"|"end_domain") { in_dom_head = false; }
                }
                _ => {}
            }
        }
        false
    }
    fn compile(&mut self, guitu: &[GuituEntry]) -> Result<Vec<u8>, GoalError> {
        let mut st = Vec::new(); for (i, t) in self.toks.iter().enumerate() { match t { Tok::S(Sym::LP) => st.push(Sym::RP), Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => st.push(Sym::RB), Tok::S(Sym::LS) => st.push(Sym::RS), Tok::S(s @ (Sym::RP | Sym::RB | Sym::RS)) => if st.pop() != Some(*s) { return Err(syn(i, "unmatched bracket")); }, _ => {} } } if !st.is_empty() { return Err(syn(self.toks.len(), "unclosed bracket")); }
        let mut root_id = None;
        while *self.peek() != Tok::Eof {
            while self.eat_s(Sym::Semi) || self.eat_s(Sym::Period) {} if *self.peek() == Tok::Eof { break; }
            if self.domain_scopes.last().is_some_and(|(_, _, br)| *br) && self.eat_s(Sym::RB) {
                let (mut restored, restored_lps, _) = self.domain_scopes.pop().unwrap();
                restored.retain(|d| !self.names.contains_key(&d.name));
                self.domains = restored;
                self.domain_lps = restored_lps;
                continue;
            }
            if self.domain_scopes.last().is_some_and(|(_, _, br)| !*br) && self.eat_id(&["止", "出域", "end_domain"]) {
                let (mut restored, restored_lps, _) = self.domain_scopes.pop().unwrap();
                restored.retain(|d| !self.names.contains_key(&d.name));
                self.domains = restored;
                self.domain_lps = restored_lps;
                continue;
            }
            if self.eat_id(&["出域", "end_domain"]) {
                self.domains.clear();
                self.domain_lps.clear();
                continue;
            }
            if self.eat_id(&["prelude", "序", "引入序"]) {
                prelude::install_prelude(&mut self.env, &mut self.names, &mut self.imps, &mut self.decls, &mut self.next_id, &mut self.budget)?;
                let pnames: Vec<String> = self.names.keys().cloned().collect(); for pn in pnames { self.shadow_domain(&pn); }
                for g in guitu { if g.kind == GuituKind::DomainStub && !self.names.contains_key(&g.symbol) && !self.toks.windows(2).any(|w| matches!(&w[0], Tok::Id(k) if k == "归图") && matches!(&w[1], Tok::Id(s) if s == &g.symbol)) { let id = self.alloc_id(); let d = DeclInput::Def { id, name: g.symbol.clone(), level_params: 0, eff_params: 0, declared_eff: stub_eff(g)?, totality: Totality::Total, ty: Term::type0(), val: Term::prop(), transparent: false, level_constraints: vec![] }; self.env.add_decl(d.clone(), &mut self.budget)?; self.decls.push(d); self.names.insert(g.symbol.clone(), id); self.shadow_domain(&g.symbol); } }
            } else if self.eat_id(&["域"]) {
                let dlps = self.list(Sym::DotLB, |s| s.exp_id())?.unwrap_or_default();
                let cand_dom_lps = self.make_cand_lps(&dlps);
                let entries = self.parse_dom_entries(&cand_dom_lps)?;
                let scoped = if self.eat_id(&["where", "曰"]) { Some(self.eat_s(Sym::LB)) } else if self.eat_s(Sym::LB) { Some(true) } else { None };
                if let Some(braced) = scoped { self.domain_scopes.push((self.domains.clone(), self.domain_lps.clone(), braced)); }
                self.domain_lps = cand_dom_lps;
                for entry in entries {
                    if self.names.contains_key(&entry.name) { continue; }
                    if let Some(e) = self.domains.iter_mut().find(|d| d.name == entry.name) { *e = entry; } else { self.domains.push(entry); }
                }
            } else if self.eat_id(&["offer", "愿", "reading", "读"]) {
                let is_o = matches!(&self.toks[self.pos - 1], Tok::Id(w) if matches!(w.as_str(), "offer"|"愿")); let n = if *self.peek() == Tok::S(Sym::Col) || matches!(self.peek(), Tok::Id(w) if w == "曰") { format!("_auto_{}", self.pos) } else { self.exp_id()? };
                if self.eat_s(Sym::LP) { let mut pd = 1usize; while pd > 0 { match self.bump() { Tok::S(Sym::LP) => pd += 1, Tok::S(Sym::RP) => pd -= 1, Tok::Eof => return Err(syn(self.pos, "unclosed (")), _ => {} } } }
                if is_o && if self.eat_s(Sym::LS) { let a = self.eat_id(&["lean_anchor", "锚"]); self.exp_s(Sym::RS)?; a } else { self.eat_id(&["lean_anchor", "锚"]) } { return Err(GoalError::new("E-FW2-OFFER-LEAN-ANCHOR", n)); }
                if self.eat_type_sep() || self.eat_id(&["where", "曰"]) { self.bump(); } self.shadow_domain(&n); if is_o { self.offers.insert(n); } else { self.readings.insert(n); }
            } else if self.eat_id(&["归图"]) {
                let (name, lps, eps, decl_eff) = self.sig_head()?; if !is_guitu_sym(&name) { return Err(GoalError::new("E-GUITU-MISSING", name)); } if self.names.contains_key(&name) { return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name)); }
                if let Some(g) = guitu.iter().find(|g| g.symbol == name) { if !stub_eff(g)?.le_taint(&decl_eff) { return Err(GoalError::new("E-FW2-TAINT-DROP", name)); } }
                let mut p_ctx = Vec::new(); let p_terms = self.parse_binders(&lps, &eps, &mut p_ctx, None)?;
                let fty0 = if self.eat_type_sep() { self.expr(&lps, &eps, &mut p_ctx, None)? } else { Term::type0() }; if !self.eat_s(Sym::ColEq) && !self.eat_id(&["where", "曰"]) { return Err(syn(self.pos, "expected ':=' or '曰'")); }
                let (is_stub, fval0) = if self.eat_id(&["域桩"]) { self.exp_s(Sym::LP)?; let Tok::Str(s) = self.bump() else { return Err(GoalError::new("E-GUITU-UNANCHORED", "stub")); }; self.exp_s(Sym::RP)?; if s.is_empty() { return Err(GoalError::new("E-GUITU-UNANCHORED", name)); } (true, if let Term::Sort(Level::Succ(u)) = &fty0 { Term::Sort((**u).clone()) } else { Term::prop() }) } else { (false, self.expr(&lps, &eps, &mut p_ctx, None)?) };
                let (fty, fval) = wrap_clean(&p_terms, fty0, fval0); let id = self.alloc_id();
                let d = DeclInput::Def { id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff, totality: Totality::Total, ty: fty, val: fval, transparent: !is_stub, level_constraints: vec![] };
                self.env.add_decl(d.clone(), &mut self.budget)?; self.decls.push(d); self.names.insert(name.clone(), id); self.shadow_domain(&name);
                if !self.has_more_vals() { root_id = Some(id); }
            } else {
                let (mut tot, mut trans) = (Totality::Total, true);
                loop { if self.eat_id(&["partial", "偏"]) { tot = Totality::Partial; } else if self.eat_id(&["transparent", "透明"]) { trans = true; } else if self.eat_id(&["opaque", "不透明"]) { trans = false; } else { break; } }
                let is_struct = self.eat_id(&["构", "类"]);
                if is_struct || self.eat_id(&["inductive", "归纳", "型"]) { if tot == Totality::Partial { return Err(GoalError::new("E-KERNEL-PARTIAL-LOGICAL", "partial ind")); } self.compile_ind(is_struct)?; }
                else { let is_thm = if self.eat_id(&["theorem", "定理", "律"]) { true } else if self.eat_id(&["def", "fn", "定义", "定", "名", "术", "函"]) { false } else { return Err(syn(self.pos, format!("expected decl, got {:?}", self.peek()))); }; if tot == Totality::Partial { return Err(GoalError::new("E-KERNEL-PARTIAL-LOGICAL", "partial decl")); } if let Some(id) = self.compile_val(is_thm, trans)? { root_id = Some(id); } }
            }
            while self.eat_s(Sym::Semi) || self.eat_s(Sym::Period) {}
        }
        let root_id = root_id.ok_or_else(|| GoalError::new("E-CERT-ROOT-MISMATCH", "missing root declaration"))?;
        Ok(encode_dcert(&CertBundle { root_id, decls: core::mem::take(&mut self.decls) }, &mut self.budget)?)
    }
    fn parse_ind_body(&mut self, name: &str, lps: &[String], eps: &[String], is_struct: bool, cand: &[(DomEntry, bool)]) -> Result<(ConstId, Ctx, Vec<Binder>, Term, Vec<(String, Vec<Binder>, Option<Term>)>), GoalError> {
        let mut p_ctx: Ctx = cand.iter().map(|(d, _)| (d.name.clone(), d.eff.clone(), d.ty.clone(), None)).collect();
        let exp_terms = self.parse_binders(lps, eps, &mut p_ctx, None)?;
        let mut p_terms: Vec<Binder> = cand.iter().map(|(d, _)| (d.name.clone(), d.imp, d.role, d.eff.clone(), d.ty.clone())).collect();
        p_terms.extend(exp_terms);
        let mut ind_ty = if self.eat_type_sep() { self.expr(lps, eps, &mut p_ctx, None)? } else { Term::type0() };
        for b in p_terms.iter().rev() { ind_ty = Term::Pi { role: b.2, dom_eff: b.3.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(b.4.clone()), cod: Box::new(ind_ty) }; }
        let braced = if is_struct && self.eat_s(Sym::ColEq) { false } else if self.eat_id(&["where", "曰"]) { self.eat_s(Sym::LB) } else { self.exp_s(Sym::LB)?; true };
        let ind_id = self.alloc_id(); let si: SelfInd<'_> = (name, ind_id, lps.len() as u32, eps.len() as u32); let mut raw = Vec::new();
        if is_struct && *self.peek() != Tok::S(Sym::Pipe) {
            let mut fs = Vec::new();
            if braced {
                let mut cc = p_ctx.clone();
                fs.extend(self.parse_binders(lps, eps, &mut cc, Some(si))?);
                while self.eat_s(Sym::Semi) {} self.exp_s(Sym::RB)?;
            } else {
                loop {
                    while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                    if *self.peek() == Tok::S(Sym::Period) || *self.peek() == Tok::Eof || self.is_decl_head_at(self.pos) { break; }
                    if (*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false)) || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true)) {
                        let mut cc = p_ctx.clone();
                        fs.extend(self.parse_binders(lps, eps, &mut cc, Some(si))?);
                        continue;
                    }
                    if Self::is_name_tok(self.peek()) {
                        let fns = self.parse_name_list()?; self.exp_type_sep()?;
                        let mut cc = p_ctx.clone();
                        let ft = self.expr(lps, eps, &mut cc, Some(si))?;
                        for fnm in fns { fs.push((fnm, false, RoleSlot::Value, TaintEffect::clean_s1(), ft.clone())); }
                        if !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) && !((*self.peek() == Tok::S(Sym::LP) && self.looks_binder(false)) || (*self.peek() == Tok::S(Sym::LB) && self.looks_binder(true))) { break; }
                        continue;
                    }
                    break;
                }
            }
            if fs.is_empty() && !braced { return Err(syn(self.pos, "structure declares no fields")); }
            raw.push((String::from("mk"), fs, None));
        } else if is_struct && braced {
            let mut fs = Vec::new();
            loop {
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                if self.eat_s(Sym::RB) { break; }
                self.exp_s(Sym::Pipe)?;
                let fns = self.parse_name_list()?; self.exp_type_sep()?;
                let mut cc = p_ctx.clone();
                let ft = self.expr(lps, eps, &mut cc, Some(si))?;
                for fnm in fns { fs.push((fnm, false, RoleSlot::Value, TaintEffect::clean_s1(), ft.clone())); }
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
            }
            raw.push((String::from("mk"), fs, None));
        } else if braced {
            loop {
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                if self.eat_s(Sym::RB) { break; }
                let _ = self.eat_s(Sym::Pipe);
                let cn = self.exp_id()?; let mut cc = p_ctx.clone(); let fs = self.parse_binders(lps, eps, &mut cc, Some(si))?;
                let r = if self.eat_type_sep() { Some(self.expr(lps, eps, &mut cc, Some(si))?) } else { None };
                raw.push((cn, fs, r));
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
            }
        } else {
            loop {
                while self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao) {}
                if *self.peek() == Tok::S(Sym::Period) || *self.peek() == Tok::Eof || self.is_decl_head_at(self.pos) { break; }
                let has_pipe = self.eat_s(Sym::Pipe);
                if !has_pipe && !matches!(self.peek(), Tok::Id(_)) { break; }
                let cn = self.exp_id()?; let mut cc = p_ctx.clone(); let fs = self.parse_binders(lps, eps, &mut cc, Some(si))?;
                let r = if self.eat_type_sep() { Some(self.expr(lps, eps, &mut cc, Some(si))?) } else { None };
                raw.push((cn, fs, r));
                let sep = self.eat_s(Sym::Semi) || self.eat_s(Sym::Dunhao);
                if !sep && *self.peek() != Tok::S(Sym::Pipe) { break; }
            }
        }
        Ok((ind_id, p_ctx, p_terms, ind_ty, raw))
    }
    fn make_cand_lps(&self, own_lps: &[String]) -> Vec<String> {
        let mut out = self.domain_lps.clone();
        for lp in own_lps { if !out.contains(lp) { out.push(lp.clone()); } }
        out
    }
    fn finish_lps(&self, cand_lps: &[String], own_lps: &[String], lp_used: &[bool]) -> Vec<String> {
        let mut out = Vec::new();
        for (i, lp) in cand_lps.iter().enumerate() {
            if i < self.domain_lps.len() && (lp_used[i] || own_lps.contains(lp)) { out.push(lp.clone()); }
        }
        for lp in own_lps { if !out.contains(lp) { out.push(lp.clone()); } }
        out
    }
    fn compile_ind(&mut self, is_struct: bool) -> Result<(), GoalError> {
        let (name, own_lps, eps, decl_eff) = self.sig_head()?; if self.names.contains_key(&name) { return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name)); }
        let exp_names = self.peek_binder_names();
        let cand = self.build_cand(&name, true, is_struct, &exp_names);
        let cand_lps = self.make_cand_lps(&own_lps);
        let (save_pos, save_id) = (self.pos, self.next_id);
        let (mut ind_id, mut p_ctx, mut p_terms, mut ind_ty, mut raw) = self.parse_ind_body(&name, &cand_lps, &eps, is_struct, &cand)?;
        let mut lps = cand_lps.clone();
        if !cand.is_empty() || !self.domain_lps.is_empty() {
            let mut used = vec![false; cand.len()];
            for (j, pb) in p_terms.iter().enumerate().skip(cand.len()) { self.mark_cand_fvs(&pb.4, cand.len(), j - cand.len(), &mut used)?; }
            let exp_len = p_terms.len() - cand.len();
            let mut inner_ty = &ind_ty;
            for _ in 0..p_terms.len() { if let Term::Pi { cod, .. } = inner_ty { inner_ty = cod; } }
            self.mark_cand_fvs(inner_ty, cand.len(), exp_len, &mut used)?;
            for (_, fs, ret_opt) in &raw {
                for (fi, fb) in fs.iter().enumerate() { self.mark_cand_fvs(&fb.4, cand.len(), if is_struct { exp_len } else { exp_len + fi }, &mut used)?; }
                if let Some(rt) = ret_opt { self.mark_cand_fvs(rt, cand.len(), exp_len + fs.len(), &mut used)?; }
            }
            self.close_cand_deps(&cand, &mut used)?;
            let mut lp_used = vec![false; cand_lps.len()];
            for (i, u) in used.iter().enumerate() { if *u { mark_term_lps(&cand[i].0.ty, &mut lp_used); } }
            for pb in p_terms.iter().skip(cand.len()) { mark_term_lps(&pb.4, &mut lp_used); }
            mark_term_lps(inner_ty, &mut lp_used);
            for (_, fs, ret_opt) in &raw {
                for fb in fs { mark_term_lps(&fb.4, &mut lp_used); }
                if let Some(rt) = ret_opt { mark_term_lps(rt, &mut lp_used); }
            }
            lps = self.finish_lps(&cand_lps, &own_lps, &lp_used);
            if used.iter().any(|u| !*u) || lps != cand_lps {
                let kept_raw: Vec<_> = cand.into_iter().zip(used).filter(|(_, u)| *u).map(|(c, _)| c).collect();
                let kept = self.rebuild_kept_cand(kept_raw, &lps)?;
                self.pos = save_pos; self.next_id = save_id;
                (ind_id, p_ctx, p_terms, ind_ty, raw) = self.parse_ind_body(&name, &lps, &eps, is_struct, &kept)?;
            }
        }
        let cids: Vec<ConstId> = (0..raw.len()).map(|_| self.alloc_id()).collect(); let rec_id = self.alloc_id(); let (mut ctor_inputs, mut ctor_imps) = (Vec::new(), Vec::new());
        for (ci, (cn, fs, ret_opt)) in raw.iter().enumerate() {
            let mut cty = if let Some(rt) = ret_opt { rt.clone() } else { Term::mk_apps(Term::const_with(ind_id, (0..lps.len() as u32).map(Level::Param).collect(), (0..eps.len() as u32).map(|i| TaintEffect::eff_var(Stratum::S1, i)).collect()), (0..p_terms.len()).map(|p| Term::Var((fs.len() + p_terms.len() - 1 - p) as u32)).collect(), &mut self.budget)? };
            for (fi, b) in fs.iter().enumerate().rev() {
                let dom = if is_struct && fi > 0 { b.4.shift(fi as u32, 0, &mut self.budget)? } else { b.4.clone() };
                cty = Term::Pi { role: b.2, dom_eff: b.3.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(dom), cod: Box::new(cty) };
            }
            for b in p_terms.iter().rev() { cty = Term::Pi { role: b.2, dom_eff: b.3.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(b.4.clone()), cod: Box::new(cty) }; }
            let full = if cn.contains('.') { cn.clone() } else { format!("{}.{}", name, cn) };
            let imp_cnt = if is_struct { p_terms.len() + fs.iter().take_while(|b| b.1).count() } else { p_terms.iter().chain(fs.iter()).take_while(|b| b.1).count() };
            ctor_imps.push((cids[ci], full.clone(), cn.clone(), imp_cnt)); ctor_inputs.push(CtorInput { id: cids[ci], name: full, ty: cty });
        }
        let ind_in = DeclInput::Inductive(InductiveInput { id: ind_id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff.clone(), num_params: p_terms.len() as u32, mutual_count: 1, ty: ind_ty, ctors: ctor_inputs, rec_id, rec_name: format!("{}.rec", name), level_constraints: vec![] });
        self.env.add_decl(ind_in.clone(), &mut self.budget)?; self.decls.push(ind_in); self.names.insert(name.clone(), ind_id); self.shadow_domain(&name); self.imps.insert(ind_id, p_terms.iter().take_while(|b| b.1).count());
        for (cid, full, short, imp) in ctor_imps { self.shadow_domain(&full); self.shadow_domain(&short); self.names.insert(full, cid); self.names.entry(short).or_insert(cid); self.imps.insert(cid, imp); }
        self.names.insert(format!("{}.rec", name), rec_id);
        if is_struct && raw.len() == 1 {
            let fs = &raw[0].1; let extra = self.env.get(rec_id).map(|d| d.level_params > lps.len() as u32).unwrap_or(false); let mut fctx = Self::kctx(&p_ctx);
            for (fi, (fnm, _, _, _, fty)) in fs.iter().enumerate() {
                if fnm == "_" { continue; }
                let (pid, pname) = (self.alloc_id(), format!("{}.{}", name, fnm));
                let ind_app = Term::mk_apps(Term::const_with(ind_id, (0..lps.len() as u32).map(Level::Param).collect(), (0..eps.len() as u32).map(|i| TaintEffect::eff_var(Stratum::S1, i)).collect()), (0..p_terms.len()).map(|p| Term::Var((p_terms.len() - 1 - p) as u32)).collect(), &mut self.budget)?;
                let mut rls: Vec<Level> = (0..lps.len() as u32).map(Level::Param).collect(); if extra { let um = match infer_type_with_ctx(&self.env, &mut fctx, fty, &mut self.budget).and_then(|(st, _)| whnf_with_ctx(&self.env, &mut fctx, &st, &mut self.budget)) { Ok(Term::Sort(u)) => u, _ => Level::one() }; rls.push(um); }
                let mut minor = Term::Var((fs.len() - 1 - fi) as u32);
                for (j, b) in fs.iter().enumerate().rev() { minor = Term::Lam { role: RoleSlot::Value, dom_eff: b.3.clone(), capture_eff: TaintEffect::clean_s1(), dom: Box::new(b.4.shift((1 + j) as u32, 0, &mut self.budget)?), body: Box::new(minor) }; }
                let mut rec_args: Vec<Term> = (0..p_terms.len()).map(|j| Term::Var((p_terms.len() - j) as u32)).collect();
                rec_args.push(Term::lam_clean(RoleSlot::Value, ind_app.shift(1, 0, &mut self.budget)?, fty.shift(2, 0, &mut self.budget)?));
                rec_args.push(minor);
                rec_args.push(Term::Var(0));
                let pval0 = Term::lam_clean(RoleSlot::Value, ind_app.clone(), Term::mk_apps(Term::const_with(rec_id, rls, vec![]), rec_args, &mut self.budget)?);
                let (mut pty, mut pval) = (Term::pi_clean(RoleSlot::Value, ind_app, fty.shift(1, 0, &mut self.budget)?), pval0);
                for (_, _, _, de, dt) in p_terms.iter().rev() {
                    pty = Term::Pi { role: RoleSlot::Domain, dom_eff: de.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(dt.clone()), cod: Box::new(pty) };
                    pval = Term::Lam { role: RoleSlot::Domain, dom_eff: de.clone(), capture_eff: TaintEffect::clean_s1(), dom: Box::new(dt.clone()), body: Box::new(pval) };
                }
                let pd = DeclInput::Def { id: pid, name: pname.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff.clone(), totality: Totality::Total, ty: pty, val: pval, transparent: true, level_constraints: vec![] };
                self.env.add_decl(pd.clone(), &mut self.budget)?; self.decls.push(pd); self.names.insert(pname.clone(), pid); self.shadow_domain(&pname); self.imps.insert(pid, p_terms.len());
            }
        }
        Ok(())
    }
    fn parse_val_body(&mut self, name: &str, lps: &[String], eps: &[String], is_thm: bool, cand: &[(DomEntry, bool)]) -> Result<(Ctx, Vec<Binder>, Term, bool, Option<Term>, Option<(usize, usize)>), GoalError> {
        let mut p_ctx: Ctx = cand.iter().map(|(d, _)| (d.name.clone(), d.eff.clone(), d.ty.clone(), None)).collect();
        let exp_terms = self.parse_binders(lps, eps, &mut p_ctx, None)?;
        let mut p_terms: Vec<Binder> = cand.iter().map(|(d, _)| (d.name.clone(), d.imp, d.role, d.eff.clone(), d.ty.clone())).collect();
        p_terms.extend(exp_terms);
        if is_thm { if !self.eat_type_sep() && !self.eat_id(&["where", "曰"]) { return Err(syn(self.pos, "expected ':', '为', or '曰'")); } } else { self.exp_type_sep()?; }
        let fty = self.expr(lps, eps, &mut p_ctx, None)?;
        if !self.eat_s(Sym::ColEq) && !self.eat_id(&["where", "曰"]) && !matches!(self.peek(), Tok::Id(w) if matches!(w.as_str(), "by" | "证" | "以证")) { return Err(syn(self.pos, "expected ':=', '曰', or '证'/'by'")); }
        let (is_root, fval, skip_span) = if is_thm { let sp = self.skip_body()?; (!self.has_more_vals(), None, Some(sp)) } else {
            let save = self.pos; let sp = self.skip_body()?;
            if !self.has_more_vals() { (true, None, Some(sp)) } else { self.pos = save; (false, Some(if self.eat_id(&["by", "证", "以证"]) { let b = self.eat_s(Sym::LB); if !self.eat_id(&["exact", "确", "确证"]) { return Err(GoalError::new("E-GOAL-NONROOT-TACTIC-DEF", name)); } let e = self.expr_exp(lps, eps, &mut p_ctx, None, Some(&fty))?; self.eat_s(Sym::Semi); if b { if *self.peek() != Tok::S(Sym::RB) { return Err(GoalError::new("E-GOAL-NONROOT-TACTIC-DEF", name)); } self.bump(); } e } else { self.expr_exp(lps, eps, &mut p_ctx, None, Some(&fty))? }), None) }
        };
        Ok((p_ctx, p_terms, fty, is_root, fval, skip_span))
    }
    fn compile_val(&mut self, is_thm: bool, transparent: bool) -> Result<Option<ConstId>, GoalError> {
        let (name, own_lps, eps, decl_eff) = self.sig_head()?; if self.names.contains_key(&name) { return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name)); }
        let exp_names = self.peek_binder_names();
        let cand = self.build_cand(&name, false, false, &exp_names);
        let cand_lps = self.make_cand_lps(&own_lps);
        let id = self.alloc_id();
        let save_pos = self.pos;
        let (mut p_ctx, mut p_terms, mut fty, mut is_root, mut fval, skip_span) = self.parse_val_body(&name, &cand_lps, &eps, is_thm, &cand)?;
        let mut lps = cand_lps.clone();
        if !cand.is_empty() || !self.domain_lps.is_empty() {
            let mut used = vec![false; cand.len()];
            let exp_len = p_terms.len() - cand.len();
            for (j, pb) in p_terms.iter().enumerate().skip(cand.len()) { self.mark_cand_fvs(&pb.4, cand.len(), j - cand.len(), &mut used)?; }
            self.mark_cand_fvs(&fty, cand.len(), exp_len, &mut used)?;
            if let Some(fv) = &fval { self.mark_cand_fvs(fv, cand.len(), exp_len, &mut used)?; }
            if let Some((bs, be)) = skip_span {
                for (i, (cd, _)) in cand.iter().enumerate() {
                    if !used[i] && self.toks[bs..be].iter().any(|t| matches!(t, Tok::Id(w) if w == &cd.name)) { used[i] = true; }
                }
            }
            self.close_cand_deps(&cand, &mut used)?;
            let mut lp_used = vec![false; cand_lps.len()];
            for (i, u) in used.iter().enumerate() { if *u { mark_term_lps(&cand[i].0.ty, &mut lp_used); } }
            for pb in p_terms.iter().skip(cand.len()) { mark_term_lps(&pb.4, &mut lp_used); }
            mark_term_lps(&fty, &mut lp_used);
            if let Some(fv) = &fval { mark_term_lps(fv, &mut lp_used); }
            if let Some((bs, be)) = skip_span { mark_toks_lps(&self.toks[bs..be], &cand_lps, &mut lp_used); }
            lps = self.finish_lps(&cand_lps, &own_lps, &lp_used);
            if used.iter().any(|u| !*u) || lps != cand_lps {
                let kept_raw: Vec<_> = cand.into_iter().zip(used).filter(|(_, u)| *u).map(|(c, _)| c).collect();
                let kept = self.rebuild_kept_cand(kept_raw, &lps)?;
                self.pos = save_pos;
                (p_ctx, p_terms, fty, is_root, fval, _) = self.parse_val_body(&name, &lps, &eps, is_thm, &kept)?;
            }
        }
        let mut fval_w = fval.clone().unwrap_or_else(Term::prop);
        for idx in (0..p_terms.len()).rev() {
            let (_, _, r, de, dt) = &p_terms[idx]; let mut cap = if fval.is_some() { self.cap(&p_ctx[..=idx].to_vec(), &fval_w)? } else { TaintEffect::clean_s1() }; cap = cap.join(&decl_eff)?;
            fty = Term::Pi { role: *r, dom_eff: de.clone(), latent_eff: cap.clone(), dom: Box::new(dt.clone()), cod: Box::new(fty) }; fval_w = Term::Lam { role: *r, dom_eff: de.clone(), capture_eff: cap, dom: Box::new(dt.clone()), body: Box::new(fval_w) };
        }
        let d = if is_thm { DeclInput::Thm { id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff, totality: Totality::Total, ty: fty, proof: Term::prop(), level_constraints: vec![] } }
            else { DeclInput::Def { id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff, totality: Totality::Total, ty: fty, val: if is_root { Term::prop() } else { fval_w }, transparent, level_constraints: vec![] } };
        self.shadow_domain(&name);
        if is_root { self.decls.push(d); return Ok(Some(id)); }
        if !is_thm { self.env.add_decl(d.clone(), &mut self.budget)?; self.decls.push(d); self.names.insert(name, id); self.imps.insert(id, p_terms.iter().take_while(|b| b.1).count()); }
        Ok(None)
    }
}
fn mark_lvl_lps(l: &Level, used: &mut [bool]) {
    match l {
        Level::Zero => {}
        Level::Succ(inner) => mark_lvl_lps(inner, used),
        Level::Max(a, b) | Level::IMax(a, b) => { mark_lvl_lps(a, used); mark_lvl_lps(b, used); }
        Level::Param(p) => { if let Some(u) = used.get_mut(*p as usize) { *u = true; } }
    }
}
fn mark_term_lps(t: &Term, used: &mut [bool]) {
    match t {
        Term::Sort(l) => mark_lvl_lps(l, used),
        Term::Var(_) => {}
        Term::Const(_, lvls, _) => { for l in lvls { mark_lvl_lps(l, used); } }
        Term::Pi { dom, cod, .. } => { mark_term_lps(dom, used); mark_term_lps(cod, used); }
        Term::Lam { dom, body, .. } => { mark_term_lps(dom, used); mark_term_lps(body, used); }
        Term::App(f, a) => { mark_term_lps(f, used); mark_term_lps(a, used); }
        Term::Let { dom, val, body } => { mark_term_lps(dom, used); mark_term_lps(val, used); mark_term_lps(body, used); }
    }
}
fn mark_toks_lps(toks: &[Tok], cand_lps: &[String], used: &mut [bool]) {
    let mut mark_id = |w: &str| {
        if let Some(i) = cand_lps.iter().position(|lp| lp == w) { used[i] = true; }
    };
    let mut i = 0usize;
    while i < toks.len() {
        match &toks[i] {
            Tok::S(Sym::DotLB) => {
                let mut d = 1usize; i += 1;
                while i < toks.len() && d > 0 {
                    match &toks[i] {
                        Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => d += 1,
                        Tok::S(Sym::RB) => d -= 1,
                        Tok::Id(w) if !matches!(w.as_str(), "succ"|"max"|"imax") => mark_id(w),
                        _ => {}
                    }
                    i += 1;
                }
            }
            Tok::Id(w) if w == "Type" || w == "Sort" => {
                i += 1;
                match toks.get(i) {
                    Some(Tok::Id(p)) => { mark_id(p); i += 1; }
                    Some(Tok::S(Sym::LP)) => {
                        let mut d = 1usize; i += 1;
                        while i < toks.len() && d > 0 {
                            match &toks[i] {
                                Tok::S(Sym::LP) => d += 1,
                                Tok::S(Sym::RP) => d -= 1,
                                Tok::Id(p) if !matches!(p.as_str(), "succ"|"max"|"imax") => mark_id(p),
                                _ => {}
                            }
                            i += 1;
                        }
                    }
                    _ => {}
                }
            }
            _ => { i += 1; }
        }
    }
}
fn wrap_clean(ps: &[Binder], mut ty: Term, mut val: Term) -> (Term, Term) {
    for (_, _, r, de, dt) in ps.iter().rev() { ty = Term::Pi { role: *r, dom_eff: de.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(dt.clone()), cod: Box::new(ty) }; val = Term::Lam { role: *r, dom_eff: de.clone(), capture_eff: TaintEffect::clean_s1(), dom: Box::new(dt.clone()), body: Box::new(val) }; } (ty, val)
}
fn align_lam(t: &mut Term, exp: &Term) { if let (Term::Lam { role, dom, body, .. }, Term::Pi { role: er, dom: ed, cod, .. }) = (t, exp) { *role = *er; *dom = ed.clone(); align_lam(body, cod); } }
fn match_lvl(pat: &Level, tgt: &Level, slots: &mut [Option<Level>]) { match (pat, tgt) { (Level::Param(p), t) => if let Some(s) = slots.get_mut(*p as usize) { if s.is_none() { *s = Some(t.clone()); } }, (Level::Succ(a), Level::Succ(b)) => match_lvl(a, b, slots), (Level::Max(a1, a2), Level::Max(b1, b2)) | (Level::IMax(a1, a2), Level::IMax(b1, b2)) => { match_lvl(a1, b1, slots); match_lvl(a2, b2, slots); } _ => {} } }
fn match_pat(pat: &Term, tgt: &Term, depth: usize, imps: &mut [Option<Term>], lvls: &mut [Option<Level>]) {
    match (pat, tgt) {
        (Term::Var(v), t) if (*v as usize) < depth => { let i = depth - 1 - (*v as usize); if i < imps.len() && imps[i].is_none() { imps[i] = Some(t.clone()); } }
        (Term::Sort(pl), Term::Sort(tl)) => match_lvl(pl, tl, lvls), (Term::App(pf, pa), Term::App(tf, ta)) => { match_pat(pf, tf, depth, imps, lvls); match_pat(pa, ta, depth, imps, lvls); }
        (Term::Const(_, pls, _), Term::Const(_, tls, _)) => { for (a, b) in pls.iter().zip(tls.iter()) { match_lvl(a, b, lvls); } }
        (Term::Pi { dom: pd, cod: pc, .. }, Term::Pi { dom: td, cod: tc, .. }) => { match_pat(pd, td, depth, imps, lvls); match_pat(pc, tc, depth + 1, imps, lvls); } _ => {}
    }
}
fn is_guitu_sym(s: &str) -> bool { !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ω')) }
fn stub_eff(g: &GuituEntry) -> Result<TaintEffect, GoalError> { if g.dep_tier == "U" || g.register == "公" { Err(GoalError::new("E-READ-IMPORT", g.symbol.clone())) } else if matches!(g.dep_tier.as_str(), "S3" | "S3_EmptyDyn") || g.register == "向" { Ok(TaintEffect::s3(BTreeSet::new())) } else if g.dep_tier == "S2" || g.register == "用" { Ok(TaintEffect::s2(BTreeSet::new())) } else { Ok(TaintEffect::clean_s1()) } }
pub fn encode_goal_bundle(source: &str) -> Result<Vec<u8>, GoalError> { encode_goal_bundle_with_guitu(source, &[]) }
pub fn encode_goal_bundle_with_guitu(source: &str, guitu: &[GuituEntry]) -> Result<Vec<u8>, GoalError> {
    for g in guitu { if !is_guitu_sym(&g.symbol) || g.register.is_empty() || g.role.is_empty() || g.dep_tier.is_empty() { return Err(GoalError::new("E-GUITU-MISSING", g.symbol.clone())); } if g.expr.is_empty() { return Err(GoalError::new("E-GUITU-UNANCHORED", g.symbol.clone())); } stub_eff(g)?; }
    Dec { toks: tokenize(source)?, pos: 0, depth: 0, env: Env::new(), names: BTreeMap::new(), imps: BTreeMap::new(), offers: BTreeSet::new(), readings: BTreeSet::new(), domains: Vec::new(), domain_lps: Vec::new(), domain_scopes: Vec::new(), decls: Vec::new(), next_id: 1, budget: KernelBudget::default() }.compile(guitu)
}
