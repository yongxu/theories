#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;
mod lex; mod prelude;

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::String, vec, vec::Vec};
use daoli_kernel::{check::LocalEntry, encode_dcert, infer_type_with_ctx, whnf_with_ctx, CertBundle, ConstId, CtorInput, DeclInput, Env, InductiveInput, KernelBudget, KernelError, Level, RoleSlot, Stratum, TaintEffect, Term, Totality};
use lex::{syn, tokenize, Sym, Tok};
pub use prelude::PRELUDE_DCERT;

#[derive(Clone, Debug, Eq, PartialEq)] pub struct GoalError { pub code: &'static str, pub detail: String }
impl GoalError { pub fn new(code: &'static str, detail: impl Into<String>) -> Self { Self { code, detail: detail.into() } } }
impl From<KernelError> for GoalError { fn from(e: KernelError) -> Self { let mut d = String::new(); e.push_detail(&mut d); Self { code: e.code(), detail: d } } }
#[derive(Clone, Copy, Debug, Eq, PartialEq)] pub enum GuituKind { CompositionalDef, DomainStub }
#[derive(Clone, Debug, Eq, PartialEq)] pub struct GuituEntry { pub symbol: String, pub kind: GuituKind, pub register: String, pub role: String, pub dep_tier: String, pub expr: String, pub host_lean_only: bool }
type Ctx = Vec<(String, TaintEffect, Term, Option<Term>)>; type SelfInd<'a> = (&'a str, ConstId, u32, u32); type Binder = (String, bool, RoleSlot, TaintEffect, Term);

struct Dec { toks: Vec<Tok>, pos: usize, depth: usize, env: Env, names: BTreeMap<String, ConstId>, imps: BTreeMap<ConstId, usize>, offers: BTreeSet<String>, readings: BTreeSet<String>, decls: Vec<DeclInput>, next_id: ConstId, budget: KernelBudget }
impl Dec {
    fn peek(&self) -> &Tok { &self.toks[self.pos] }
    fn bump(&mut self) -> Tok { let t = self.toks[self.pos].clone(); if self.pos + 1 < self.toks.len() { self.pos += 1; } t }
    fn eat_s(&mut self, s: Sym) -> bool { if *self.peek() == Tok::S(s) { self.bump(); true } else { false } }
    fn eat_id(&mut self, ks: &[&str]) -> bool { if matches!(self.peek(), Tok::Id(w) if ks.contains(&w.as_str())) { self.bump(); true } else { false } }
    fn exp_s(&mut self, s: Sym) -> Result<(), GoalError> { if self.eat_s(s) { Ok(()) } else { Err(syn(self.pos, format!("expected {:?}", s))) } }
    fn exp_id(&mut self) -> Result<String, GoalError> { match self.bump() { Tok::Id(s) => Ok(s), Tok::S(Sym::Und) => Ok(String::from("_")), o => Err(syn(self.pos, format!("expected ident, got {:?}", o))) } }
    fn alloc_id(&mut self) -> ConstId { while self.env.get(self.next_id).is_some() { self.next_id += 1; } let id = self.next_id; self.next_id += 1; id }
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
        Ok(TaintEffect { stratum: s, offers, eff_vars: evs })
    }
    fn opt_at_eff(&mut self, eps: &[String]) -> Result<(bool, TaintEffect), GoalError> {
        if !self.eat_s(Sym::At) { return Ok((false, TaintEffect::clean_s1())); }
        Ok((true, if self.eat_s(Sym::LS) { let e = self.parse_eff(eps)?; self.exp_s(Sym::RS)?; e } else { self.parse_eff(eps)? }))
    }
    fn looks_binder(&self, brace: bool) -> bool {
        let (close, mut i, mut seen) = (if brace { Sym::RB } else { Sym::RP }, 1, false);
        while let Some(t) = self.toks.get(self.pos + i) { match t { Tok::Id(_) | Tok::S(Sym::Und) => { seen = true; i += 1; } Tok::S(Sym::Col) => return seen, Tok::S(s) if *s == close => return brace && seen, _ => return false } } false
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
            while matches!(self.peek(), Tok::Id(_) | Tok::S(Sym::Und)) { names.push(self.exp_id()?); }
            if names.is_empty() { return Err(syn(self.pos, "expected binder")); }
            self.exp_s(Sym::Col)?; let dt = self.expr(lps, eps, ctx, si)?; let (_, de) = self.opt_at_eff(eps)?; de.forbid_reading_u()?; self.exp_s(if imp { Sym::RB } else { Sym::RP })?;
            let role = if imp { RoleSlot::Domain } else { RoleSlot::Value };
            for n in names { ctx.push((n.clone(), de.clone(), dt.clone(), None)); out.push((n, imp, role, de.clone(), dt.clone())); }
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
        self.depth += 1; if self.depth > 256 { return Err(GoalError::new("E-LIMIT:DEPTH", "parse depth")); }
        let res = self.expr_inner(lps, eps, ctx, si); self.depth -= 1; res
    }
    fn expr_inner(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>) -> Result<Term, GoalError> {
        if self.eat_id(&["forall", "凡"]) {
            let saved = ctx.len(); let mut bs = self.parse_binders(lps, eps, ctx, si)?;
            if bs.is_empty() { let n = self.exp_id()?; self.exp_s(Sym::Col)?; let dt = self.expr(lps, eps, ctx, si)?; ctx.push((n.clone(), TaintEffect::clean_s1(), dt.clone(), None)); bs.push((n, false, RoleSlot::Value, TaintEffect::clean_s1(), dt)); }
            self.exp_s(Sym::Com)?; let mut body = self.expr(lps, eps, ctx, si)?; ctx.truncate(saved);
            for (_, _, r, de, dt) in bs.into_iter().rev() { body = Term::Pi { role: r, dom_eff: de, latent_eff: TaintEffect::clean_s1(), dom: Box::new(dt), cod: Box::new(body) }; } return Ok(body);
        }
        if self.eat_id(&["fun", "lam", "函"]) {
            let saved = ctx.len(); let bs = self.parse_binders(lps, eps, ctx, si)?; if bs.is_empty() { return Err(syn(self.pos, "expected typed fun")); }
            let (has_cap, cap) = self.opt_at_eff(eps)?; cap.forbid_reading_u()?; self.exp_s(Sym::FatArr)?;
            let mut body = self.expr(lps, eps, ctx, si)?;
            let ce = if !has_cap { self.cap(ctx, &body)? } else { cap }; ctx.truncate(saved);
            for (i, (_, _, r, de, dt)) in bs.into_iter().enumerate().rev() { body = Term::Lam { role: r, dom_eff: de, capture_eff: if i == 0 { ce.clone() } else { TaintEffect::clean_s1() }, dom: Box::new(dt), body: Box::new(body) }; } return Ok(body);
        }
        if self.eat_id(&["let", "令"]) {
            let n = self.exp_id()?; let ann = if self.eat_s(Sym::Col) { Some(self.expr(lps, eps, ctx, si)?) } else { None }; self.exp_s(Sym::ColEq)?; let vt = self.expr(lps, eps, ctx, si)?;
            let (vty, veff) = infer_type_with_ctx(&self.env, &mut Self::kctx(ctx), &vt, &mut self.budget)?; let dt = ann.unwrap_or(vty);
            if !self.eat_id(&["in"]) && !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) { return Err(syn(self.pos, "expected in/;/、")); }
            ctx.push((n, veff, dt.clone(), Some(vt.clone()))); let bt = self.expr(lps, eps, ctx, si); ctx.pop();
            return Ok(Term::Let { dom: Box::new(dt), val: Box::new(vt), body: Box::new(bt?) });
        }
        if self.eat_id(&["若", "前", "pre"]) {
            let is_pre = matches!(&self.toks[self.pos - 1], Tok::Id(w) if w != "若"); let saved = ctx.len(); let mut ps = Vec::new();
            if is_pre { self.exp_s(Sym::LS)?; if !self.eat_s(Sym::RS) { loop { ps.push(self.expr(lps, eps, ctx, si)?); if !self.eat_s(Sym::Semi) && !self.eat_s(Sym::Dunhao) { break; } } self.exp_s(Sym::RS)?; } self.exp_s(Sym::Turn)?; }
            else { ps.push(self.expr(lps, eps, ctx, si)?); while self.eat_s(Sym::Com) || self.eat_s(Sym::And) { ps.push(self.expr(lps, eps, ctx, si)?); } if !self.eat_id(&["则"]) { return Err(syn(self.pos, "expected 则")); } }
            for p in &ps { ctx.push((String::new(), TaintEffect::clean_s1(), p.clone(), None)); } let mut cod = self.expr(lps, eps, ctx, si)?; ctx.truncate(saved);
            for p in ps.into_iter().rev() { cod = Term::pi_clean(RoleSlot::Premise, p, cod); } return Ok(cod);
        }
        if self.looks_pi() {
            let saved = ctx.len(); let bs = self.parse_binders(lps, eps, ctx, si)?; let (_, lat) = self.opt_at_eff(eps)?; lat.forbid_reading_u()?; self.exp_s(Sym::Arr)?;
            let mut cod = self.expr(lps, eps, ctx, si)?; ctx.truncate(saved); let last = bs.len().saturating_sub(1);
            for (i, (_, _, r, de, dt)) in bs.into_iter().enumerate().rev() { cod = Term::Pi { role: r, dom_eff: de, latent_eff: if i == last { lat.clone() } else { TaintEffect::clean_s1() }, dom: Box::new(dt), cod: Box::new(cod) }; } return Ok(cod);
        }
        let lhs = self.bin(0, lps, eps, ctx, si)?;
        if self.eat_s(Sym::Arr) { ctx.push((String::new(), TaintEffect::clean_s1(), lhs.clone(), None)); let c = self.expr(lps, eps, ctx, si); ctx.pop(); Ok(Term::pi_clean(RoleSlot::Value, lhs, c?)) }
        else if self.eat_s(Sym::Iff) { let rhs = self.bin(0, lps, eps, ctx, si)?; let (r1, l1) = (rhs.shift(1, 0, &mut self.budget)?, lhs.shift(1, 0, &mut self.budget)?); Ok(Term::app(Term::app(Term::const_simple(28), Term::pi_clean(RoleSlot::Premise, lhs, r1)), Term::pi_clean(RoleSlot::Premise, rhs, l1))) }
        else { Ok(lhs) }
    }
    fn bin(&mut self, prec: u8, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>) -> Result<Term, GoalError> {
        if prec == 2 {
            let lt = if self.eat_s(Sym::Not) { Term::pi_clean(RoleSlot::Premise, self.bin(2, lps, eps, ctx, si)?, Term::const_simple(*self.names.get("DFalse").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DFalse"))?)) } else { self.atom(lps, eps, ctx, si, true)? };
            if !self.eat_s(Sym::Eq) { return Ok(lt); }
            let rt = self.bin(2, lps, eps, ctx, si)?; let eq_id = *self.names.get("DEq").ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", "DEq"))?;
            let mut kc = Self::kctx(ctx); let (lty, _) = infer_type_with_ctx(&self.env, &mut kc, &lt, &mut self.budget)?; let (st, _) = infer_type_with_ctx(&self.env, &mut kc, &lty, &mut self.budget)?;
            let Term::Sort(u) = whnf_with_ctx(&self.env, &mut kc, &st, &mut self.budget)? else { return Err(GoalError::new("E-ELAB-TYPE-MISMATCH", "Eq not sort")); };
            return Ok(Term::mk_apps(Term::const_with(eq_id, vec![u], vec![]), vec![lty, lt, rt], &mut self.budget)?);
        }
        let (sym, cid) = if prec == 0 { (Sym::Or, 31) } else { (Sym::And, 28) };
        let mut l = self.bin(prec + 1, lps, eps, ctx, si)?; while self.eat_s(sym) { l = Term::app(Term::app(Term::const_simple(cid), l), self.bin(prec + 1, lps, eps, ctx, si)?); } Ok(l)
    }
    fn can_atom(&self) -> bool { matches!(self.peek(), Tok::Id(w) if !matches!(w.as_str(), "in"|"则"|"with"|"与"|"where"|"曰"|"by"|"证"|"以证"|"prelude"|"序"|"引入序"|"inductive"|"归纳"|"型"|"def"|"fn"|"定义"|"定"|"名"|"术"|"函"|"theorem"|"定理"|"律"|"partial"|"偏"|"transparent"|"透明"|"opaque"|"不透明"|"offer"|"愿"|"reading"|"读"|"归图"|"构"|"类")) || matches!(self.peek(), Tok::Num(_) | Tok::S(Sym::LP | Sym::At | Sym::Und)) }
    fn atom(&mut self, lps: &[String], eps: &[String], ctx: &mut Ctx, si: Option<SelfInd<'_>>, with_args: bool) -> Result<Term, GoalError> {
        let non_id = if self.eat_id(&["Prop", "命"]) { Some(Term::Sort(Level::Zero)) }
            else if self.eat_id(&["Type"]) { let l = if matches!(self.peek(), Tok::Num(_) | Tok::S(Sym::LP)) || matches!(self.peek(), Tok::Id(w) if !matches!(w.as_str(), "in"|"则"|"with"|"与"|"where"|"曰"|"by"|"证"|"以证")) { self.lvl_atom(lps)? } else { Level::Zero }; Some(Term::Sort(Level::succ(l))) }
            else if self.eat_id(&["Sort"]) { Some(Term::Sort(self.lvl_atom(lps)?)) }
            else if self.eat_s(Sym::LP) { let e = self.expr(lps, eps, ctx, si)?; if self.eat_s(Sym::Col) { let _ = self.expr(lps, eps, ctx, si)?; } self.exp_s(Sym::RP)?; Some(e) }
            else if let Tok::Num(n) = self.peek().clone() { self.bump(); if self.env.get(11).is_none() { return Err(GoalError::new("E-ELAB-UNKNOWN-IDENT", "DNat")); } if n > 512 { return Err(GoalError::from(KernelError::LimitMemoryBudget)); } let mut t = Term::const_simple(11); for _ in 0..n { self.budget.charge_alloc(64)?; t = Term::app(Term::const_simple(12), t); } Some(t) } else { None };
        let mut arg_ts = Vec::new();
        if let Some(h) = non_id { if with_args { while self.can_atom() { arg_ts.push(self.atom(lps, eps, ctx, si, false)?); } } return Ok(Term::mk_apps(h, arg_ts, &mut self.budget)?); }
        let explicit = self.eat_s(Sym::At); let name = self.exp_id()?;
        if self.readings.contains(&name) { return Err(GoalError::new("E-READ-IMPORT", name)); } if self.offers.contains(&name) { return Err(GoalError::new("E-FW2-OFFER-LOGICAL", name)); }
        let (lvls, effs) = (self.list(Sym::DotLB, |s| s.lvl(lps))?, self.list(Sym::AtLB, |s| s.parse_eff(eps))?);
        if with_args { while self.can_atom() { arg_ts.push(self.atom(lps, eps, ctx, si, false)?); } }
        if let Some(pos) = ctx.iter().rposition(|b| b.0 == name) { if ctx[pos].1.is_reading_u() { return Err(GoalError::new("E-READ-IMPORT", name)); } return Ok(Term::mk_apps(Term::Var((ctx.len() - 1 - pos) as u32), arg_ts, &mut self.budget)?); }
        if let Some((sn, sid, slp, sep)) = si { if name == sn { return Ok(Term::mk_apps(Term::const_with(sid, lvls.unwrap_or_else(|| (0..slp).map(Level::Param).collect()), effs.unwrap_or_else(|| (0..sep).map(|i| TaintEffect::eff_var(Stratum::S1, i)).collect())), arg_ts, &mut self.budget)?); } }
        let cid = *self.names.get(&name).ok_or_else(|| GoalError::new("E-ELAB-UNKNOWN-IDENT", name.clone()))?;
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
    fn sig(&mut self) -> Result<(String, Vec<String>, Vec<String>, TaintEffect, Ctx, Vec<Binder>), GoalError> {
        let name = self.exp_id()?; let lps = self.list(Sym::DotLB, |s| s.exp_id())?.unwrap_or_default(); let eps = self.list(Sym::AtLB, |s| s.exp_id())?.unwrap_or_default();
        let eff = if self.eat_s(Sym::LS) { let e = self.parse_eff(&eps)?; self.exp_s(Sym::RS)?; e } else { TaintEffect::clean_s1() }; eff.forbid_reading_u()?;
        let mut p_ctx = Vec::new(); let p_terms = self.parse_binders(&lps, &eps, &mut p_ctx, None)?; Ok((name, lps, eps, eff, p_ctx, p_terms))
    }
    fn skip_body(&mut self) -> Result<(), GoalError> {
        let _unbraced = self.eat_id(&["by", "证", "以证"]) && *self.peek() != Tok::S(Sym::LB); let mut d = 0usize;
        while *self.peek() != Tok::Eof {
            if d == 0 && (*self.peek() == Tok::S(Sym::Semi) || matches!(self.peek(), Tok::Id(w) if matches!(w.as_str(), "prelude"|"序"|"引入序"|"inductive"|"归纳"|"型"|"def"|"fn"|"定义"|"定"|"名"|"术"|"函"|"theorem"|"定理"|"律"|"partial"|"偏"|"transparent"|"透明"|"opaque"|"不透明"|"offer"|"愿"|"reading"|"读"|"归图"|"构"|"类"))) { break; }
            match self.bump() { Tok::S(Sym::LP | Sym::LB | Sym::LS | Sym::DotLB | Sym::AtLB) => d += 1, Tok::S(Sym::RP | Sym::RB | Sym::RS) => { if d == 0 { return Err(syn(self.pos, "unmatched )")); } d -= 1; } _ => {} }
        }
        if d != 0 { return Err(syn(self.pos, "unclosed bracket")); } Ok(())
    }
    fn has_more_vals(&self) -> bool { let mut d = 0usize; self.toks[self.pos..].iter().any(|t| match t { Tok::S(Sym::LP | Sym::LB | Sym::LS | Sym::DotLB | Sym::AtLB) => { d += 1; false } Tok::S(Sym::RP | Sym::RB | Sym::RS) => { d = d.saturating_sub(1); false } Tok::Id(w) => d == 0 && matches!(w.as_str(), "def"|"fn"|"定义"|"定"|"名"|"术"|"函"|"theorem"|"定理"|"律"|"归图"), _ => false }) }
    fn compile(&mut self, guitu: &[GuituEntry]) -> Result<Vec<u8>, GoalError> {
        let mut st = Vec::new(); for (i, t) in self.toks.iter().enumerate() { match t { Tok::S(Sym::LP) => st.push(Sym::RP), Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB) => st.push(Sym::RB), Tok::S(Sym::LS) => st.push(Sym::RS), Tok::S(s @ (Sym::RP | Sym::RB | Sym::RS)) => if st.pop() != Some(*s) { return Err(syn(i, "unmatched bracket")); }, _ => {} } } if !st.is_empty() { return Err(syn(self.toks.len(), "unclosed bracket")); }
        let mut root_id = None;
        while *self.peek() != Tok::Eof {
            while self.eat_s(Sym::Semi) {} if *self.peek() == Tok::Eof { break; }
            if self.eat_id(&["prelude", "序", "引入序"]) {
                prelude::install_prelude(&mut self.env, &mut self.names, &mut self.imps, &mut self.decls, &mut self.next_id, &mut self.budget)?;
                for g in guitu { if g.kind == GuituKind::DomainStub && !self.names.contains_key(&g.symbol) && !self.toks.windows(2).any(|w| matches!(&w[0], Tok::Id(k) if k == "归图") && matches!(&w[1], Tok::Id(s) if s == &g.symbol)) { let id = self.alloc_id(); let d = DeclInput::Def { id, name: g.symbol.clone(), level_params: 0, eff_params: 0, declared_eff: stub_eff(g)?, totality: Totality::Total, ty: Term::type0(), val: Term::prop(), transparent: false, level_constraints: vec![] }; self.env.add_decl(d.clone(), &mut self.budget)?; self.decls.push(d); self.names.insert(g.symbol.clone(), id); } }
            } else if self.eat_id(&["offer", "愿", "reading", "读"]) {
                let is_o = matches!(&self.toks[self.pos - 1], Tok::Id(w) if matches!(w.as_str(), "offer"|"愿")); let n = if *self.peek() == Tok::S(Sym::Col) { format!("_auto_{}", self.pos) } else { self.exp_id()? };
                if self.eat_s(Sym::LP) { let mut pd = 1usize; while pd > 0 { match self.bump() { Tok::S(Sym::LP) => pd += 1, Tok::S(Sym::RP) => pd -= 1, Tok::Eof => return Err(syn(self.pos, "unclosed (")), _ => {} } } }
                if is_o && if self.eat_s(Sym::LS) { let a = self.eat_id(&["lean_anchor", "锚"]); self.exp_s(Sym::RS)?; a } else { self.eat_id(&["lean_anchor", "锚"]) } { return Err(GoalError::new("E-FW2-OFFER-LEAN-ANCHOR", n)); }
                if self.eat_s(Sym::Col) { self.bump(); } if is_o { self.offers.insert(n); } else { self.readings.insert(n); }
            } else if self.eat_id(&["归图"]) {
                let (name, lps, eps, decl_eff, mut p_ctx, p_terms) = self.sig()?; if !is_guitu_sym(&name) { return Err(GoalError::new("E-GUITU-MISSING", name)); } if self.names.contains_key(&name) { return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name)); }
                if let Some(g) = guitu.iter().find(|g| g.symbol == name) { if !stub_eff(g)?.le_taint(&decl_eff) { return Err(GoalError::new("E-FW2-TAINT-DROP", name)); } }
                let fty0 = if self.eat_s(Sym::Col) { self.expr(&lps, &eps, &mut p_ctx, None)? } else { Term::type0() }; self.exp_s(Sym::ColEq)?;
                let (is_stub, fval0) = if self.eat_id(&["域桩"]) { self.exp_s(Sym::LP)?; let Tok::Str(s) = self.bump() else { return Err(GoalError::new("E-GUITU-UNANCHORED", "stub")); }; self.exp_s(Sym::RP)?; if s.is_empty() { return Err(GoalError::new("E-GUITU-UNANCHORED", name)); } (true, if let Term::Sort(Level::Succ(u)) = &fty0 { Term::Sort((**u).clone()) } else { Term::prop() }) } else { (false, self.expr(&lps, &eps, &mut p_ctx, None)?) };
                let (fty, fval) = wrap_clean(&p_terms, fty0, fval0); let id = self.alloc_id();
                let d = DeclInput::Def { id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff, totality: Totality::Total, ty: fty, val: fval, transparent: !is_stub, level_constraints: vec![] };
                self.env.add_decl(d.clone(), &mut self.budget)?; self.decls.push(d); self.names.insert(name, id);
                if !self.has_more_vals() { root_id = Some(id); }
            } else {
                let (mut tot, mut trans) = (Totality::Total, true);
                loop { if self.eat_id(&["partial", "偏"]) { tot = Totality::Partial; } else if self.eat_id(&["transparent", "透明"]) { trans = true; } else if self.eat_id(&["opaque", "不透明"]) { trans = false; } else { break; } }
                let is_struct = self.eat_id(&["构", "类"]);
                if is_struct || self.eat_id(&["inductive", "归纳", "型"]) { if tot == Totality::Partial { return Err(GoalError::new("E-KERNEL-PARTIAL-LOGICAL", "partial ind")); } self.compile_ind(is_struct)?; }
                else { let is_thm = if self.eat_id(&["theorem", "定理", "律"]) { true } else if self.eat_id(&["def", "fn", "定义", "定", "名", "术", "函"]) { false } else { return Err(syn(self.pos, format!("expected decl, got {:?}", self.peek()))); }; if tot == Totality::Partial { return Err(GoalError::new("E-KERNEL-PARTIAL-LOGICAL", "partial decl")); } if let Some(id) = self.compile_val(is_thm, trans)? { root_id = Some(id); } }
            }
            while self.eat_s(Sym::Semi) {}
        }
        let root_id = root_id.ok_or_else(|| GoalError::new("E-CERT-ROOT-MISMATCH", "missing root declaration"))?;
        Ok(encode_dcert(&CertBundle { root_id, decls: core::mem::take(&mut self.decls) }, &mut self.budget)?)
    }
    fn compile_ind(&mut self, is_struct: bool) -> Result<(), GoalError> {
        let (name, lps, eps, decl_eff, mut p_ctx, p_terms) = self.sig()?; if self.names.contains_key(&name) { return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name)); }
        let mut ind_ty = if self.eat_s(Sym::Col) { self.expr(&lps, &eps, &mut p_ctx, None)? } else { Term::type0() };
        for b in p_terms.iter().rev() { ind_ty = Term::Pi { role: RoleSlot::Value, dom_eff: b.3.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(b.4.clone()), cod: Box::new(ind_ty) }; }
        let braced = if is_struct && self.eat_s(Sym::ColEq) { false } else if self.eat_id(&["where", "曰"]) { false } else { self.exp_s(Sym::LB)?; true };
        let ind_id = self.alloc_id(); let si: SelfInd<'_> = (&name, ind_id, lps.len() as u32, eps.len() as u32); let mut raw = Vec::new();
        if is_struct && *self.peek() != Tok::S(Sym::Pipe) { let mut cc = p_ctx.clone(); let fs = self.parse_binders(&lps, &eps, &mut cc, Some(si))?; if braced { while self.eat_s(Sym::Semi) {} self.exp_s(Sym::RB)?; } raw.push((String::from("mk"), fs, None)); }
        else { while self.eat_s(Sym::Pipe) { let cn = self.exp_id()?; let mut cc = p_ctx.clone(); let fs = self.parse_binders(&lps, &eps, &mut cc, Some(si))?; let r = if self.eat_s(Sym::Col) { Some(self.expr(&lps, &eps, &mut cc, Some(si))?) } else { None }; raw.push((cn, fs, r)); if braced { self.eat_s(Sym::Semi); } else { while self.eat_s(Sym::Dunhao) {} } } if braced { self.exp_s(Sym::RB)?; } }
        let cids: Vec<ConstId> = (0..raw.len()).map(|_| self.alloc_id()).collect(); let rec_id = self.alloc_id(); let (mut ctor_inputs, mut ctor_imps) = (Vec::new(), Vec::new());
        for (ci, (cn, fs, ret_opt)) in raw.iter().enumerate() {
            let mut cty = if let Some(rt) = ret_opt { rt.clone() } else { Term::mk_apps(Term::const_with(ind_id, (0..lps.len() as u32).map(Level::Param).collect(), (0..eps.len() as u32).map(|i| TaintEffect::eff_var(Stratum::S1, i)).collect()), (0..p_terms.len()).map(|p| Term::Var((fs.len() + p_terms.len() - 1 - p) as u32)).collect(), &mut self.budget)? };
            for b in fs.iter().rev().chain(p_terms.iter().rev()) { cty = Term::Pi { role: b.2, dom_eff: b.3.clone(), latent_eff: TaintEffect::clean_s1(), dom: Box::new(b.4.clone()), cod: Box::new(cty) }; }
            let full = if cn.contains('.') { cn.clone() } else { format!("{}.{}", name, cn) };
            ctor_imps.push((cids[ci], full.clone(), cn.clone(), p_terms.iter().chain(fs.iter()).take_while(|b| b.1).count())); ctor_inputs.push(CtorInput { id: cids[ci], name: full, ty: cty });
        }
        let ind_in = DeclInput::Inductive(InductiveInput { id: ind_id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff.clone(), num_params: p_terms.len() as u32, mutual_count: 1, ty: ind_ty, ctors: ctor_inputs, rec_id, rec_name: format!("{}.rec", name), level_constraints: vec![] });
        self.env.add_decl(ind_in.clone(), &mut self.budget)?; self.decls.push(ind_in); self.names.insert(name.clone(), ind_id); self.imps.insert(ind_id, p_terms.iter().take_while(|b| b.1).count());
        for (cid, full, short, imp) in ctor_imps { self.names.insert(full, cid); self.names.entry(short).or_insert(cid); self.imps.insert(cid, imp); }
        self.names.insert(format!("{}.rec", name), rec_id);
        if is_struct && raw.len() == 1 {
            let fs = &raw[0].1; let extra = self.env.get(rec_id).map(|d| d.level_params > lps.len() as u32).unwrap_or(false); let mut fctx = Self::kctx(&p_ctx);
            for (fi, (fnm, _, _, fde, fty)) in fs.iter().enumerate() {
                if fnm == "_" { fctx.push(LocalEntry { ty: fty.clone(), eff: fde.clone(), val: None }); continue; }
                let (pid, pname) = (self.alloc_id(), format!("{}.{}", name, fnm));
                let ind_app = Term::mk_apps(Term::const_with(ind_id, (0..lps.len() as u32).map(Level::Param).collect(), (0..eps.len() as u32).map(|i| TaintEffect::eff_var(Stratum::S1, i)).collect()), (0..p_terms.len()).map(|p| Term::Var((p_terms.len() - 1 - p) as u32)).collect(), &mut self.budget)?;
                let mut rls: Vec<Level> = (0..lps.len() as u32).map(Level::Param).collect(); if extra { let um = match infer_type_with_ctx(&self.env, &mut fctx, fty, &mut self.budget).and_then(|(st, _)| whnf_with_ctx(&self.env, &mut fctx, &st, &mut self.budget)) { Ok(Term::Sort(u)) => u, _ => Level::one() }; rls.push(um); }
                let mut minor = Term::Var((fs.len() - 1 - fi) as u32); for b in fs.iter().rev() { minor = Term::Lam { role: RoleSlot::Value, dom_eff: b.3.clone(), capture_eff: TaintEffect::clean_s1(), dom: Box::new(b.4.clone()), body: Box::new(minor) }; }
                let pval0 = Term::lam_clean(RoleSlot::Value, ind_app.clone(), Term::mk_apps(Term::const_with(rec_id, rls, vec![]), vec![Term::lam_clean(RoleSlot::Value, ind_app.clone(), fty.shift(1, 0, &mut self.budget)?), minor, Term::Var(0)], &mut self.budget)?);
                let (pty, pval) = wrap_clean(&p_terms, Term::pi_clean(RoleSlot::Value, ind_app, fty.shift(1, 0, &mut self.budget)?), pval0);
                let pd = DeclInput::Def { id: pid, name: pname.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff.clone(), totality: Totality::Total, ty: pty, val: pval, transparent: true, level_constraints: vec![] };
                self.env.add_decl(pd.clone(), &mut self.budget)?; self.decls.push(pd); self.names.insert(pname, pid); fctx.push(LocalEntry { ty: fty.clone(), eff: fde.clone(), val: None });
            }
        }
        Ok(())
    }
    fn compile_val(&mut self, is_thm: bool, transparent: bool) -> Result<Option<ConstId>, GoalError> {
        let (name, lps, eps, decl_eff, mut p_ctx, p_terms) = self.sig()?; if self.names.contains_key(&name) { return Err(GoalError::new("E-ELAB-DUPLICATE-DECL", name)); }
        let id = self.alloc_id(); self.exp_s(Sym::Col)?; let mut fty = self.expr(&lps, &eps, &mut p_ctx, None)?;
        if !self.eat_s(Sym::ColEq) && !matches!(self.peek(), Tok::Id(w) if matches!(w.as_str(), "by" | "证" | "以证")) { return Err(syn(self.pos, "expected ':=' or '证'/'by'")); }
        let (is_root, fval) = if is_thm { self.skip_body()?; (!self.has_more_vals(), None) } else {
            let save = self.pos; self.skip_body()?;
            if !self.has_more_vals() { (true, None) } else { self.pos = save; (false, Some(if self.eat_id(&["by", "证", "以证"]) { let b = self.eat_s(Sym::LB); if !self.eat_id(&["exact", "确", "确证"]) { return Err(GoalError::new("E-GOAL-NONROOT-TACTIC-DEF", name)); } let e = self.expr(&lps, &eps, &mut p_ctx, None)?; self.eat_s(Sym::Semi); if b { if *self.peek() != Tok::S(Sym::RB) { return Err(GoalError::new("E-GOAL-NONROOT-TACTIC-DEF", name)); } self.bump(); } e } else { self.expr(&lps, &eps, &mut p_ctx, None)? })) }
        };
        let mut fval_w = fval.clone().unwrap_or_else(Term::prop);
        for idx in (0..p_terms.len()).rev() {
            let (_, _, r, de, dt) = &p_terms[idx]; let mut cap = if fval.is_some() { self.cap(&p_ctx[..=idx].to_vec(), &fval_w)? } else { TaintEffect::clean_s1() }; cap = cap.join(&decl_eff)?;
            fty = Term::Pi { role: *r, dom_eff: de.clone(), latent_eff: cap.clone(), dom: Box::new(dt.clone()), cod: Box::new(fty) }; fval_w = Term::Lam { role: *r, dom_eff: de.clone(), capture_eff: cap, dom: Box::new(dt.clone()), body: Box::new(fval_w) };
        }
        let d = if is_thm { DeclInput::Thm { id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff, totality: Totality::Total, ty: fty, proof: Term::prop(), level_constraints: vec![] } }
            else { DeclInput::Def { id, name: name.clone(), level_params: lps.len() as u32, eff_params: eps.len() as u32, declared_eff: decl_eff, totality: Totality::Total, ty: fty, val: if is_root { Term::prop() } else { fval_w }, transparent, level_constraints: vec![] } };
        if is_root { self.decls.push(d); return Ok(Some(id)); }
        if !is_thm { self.env.add_decl(d.clone(), &mut self.budget)?; self.decls.push(d); self.names.insert(name, id); self.imps.insert(id, p_terms.iter().take_while(|b| b.1).count()); }
        Ok(None)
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
    Dec { toks: tokenize(source)?, pos: 0, depth: 0, env: Env::new(), names: BTreeMap::new(), imps: BTreeMap::new(), offers: BTreeSet::new(), readings: BTreeSet::new(), decls: Vec::new(), next_id: 1, budget: KernelBudget::default() }.compile(guitu)
}
