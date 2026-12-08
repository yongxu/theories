use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};
use daoli_kernel::{
    check::LocalEntry, infer_type_with_ctx, ConstId, DeclInput, Env, KernelBudget, KernelError,
    RoleSlot, TaintEffect, Term,
};

use crate::lex::{syn, Sym, Tok};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GoalError {
    pub code: &'static str,
    pub detail: String,
}

impl GoalError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl From<KernelError> for GoalError {
    fn from(e: KernelError) -> Self {
        let mut d = String::new();
        e.push_detail(&mut d);
        Self {
            code: e.code(),
            detail: d,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GuituKind {
    CompositionalDef,
    DomainStub,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GuituEntry {
    pub symbol: String,
    pub kind: GuituKind,
    pub register: String,
    pub role: String,
    pub dep_tier: String,
    pub expr: String,
    pub host_lean_only: bool,
}

pub(crate) type Ctx = Vec<(String, TaintEffect, Term, Option<Term>)>;
pub(crate) type SelfInd<'a> = (&'a str, ConstId, u32, u32);
pub(crate) type Binder = (String, bool, RoleSlot, TaintEffect, Term);

#[derive(Clone)]
pub(crate) struct DomEntry {
    pub name: String,
    pub imp: bool,
    pub role: RoleSlot,
    pub eff: TaintEffect,
    pub ty: Term,
    pub span: Option<(usize, usize)>,
}

pub(crate) struct Dec {
    pub toks: Vec<Tok>,
    pub pos: usize,
    pub depth: usize,
    pub env: Env,
    pub names: BTreeMap<String, ConstId>,
    pub imps: BTreeMap<ConstId, usize>,
    pub offers: BTreeSet<String>,
    pub readings: BTreeSet<String>,
    pub domains: Vec<DomEntry>,
    pub domain_lps: Vec<String>,
    pub domain_scopes: Vec<(Vec<DomEntry>, Vec<String>, bool)>,
    pub decls: Vec<DeclInput>,
    pub next_id: ConstId,
    pub own_taint: TaintEffect,
    pub budget: KernelBudget,
}

impl Dec {
    pub(crate) fn peek(&self) -> &Tok {
        &self.toks[self.pos]
    }

    pub(crate) fn bump(&mut self) -> Tok {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    pub(crate) fn eat_s(&mut self, s: Sym) -> bool {
        if *self.peek() == Tok::S(s) {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(crate) fn eat_id(&mut self, ks: &[&str]) -> bool {
        if matches!(self.peek(), Tok::Id(w) if ks.contains(&w.as_str())) {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(crate) fn is_type_sep(t: &Tok) -> bool {
        matches!(t, Tok::S(Sym::Col)) || matches!(t, Tok::Id(w) if w == "为")
    }

    pub(crate) fn is_name_tok(t: &Tok) -> bool {
        matches!(t, Tok::Id(w) if !matches!(w.as_str(), "forall"|"凡"|"fun"|"lam"|"函"|"let"|"令"|"in"|"若"|"则"|"pre"|"前"|"by"|"证"|"以证"|"Prop"|"命"|"Type"|"型"|"Sort"|"为"|"至"|"曰"|"where"|"止"|"出域"|"end_domain"|"with"|"与"))
            || *t == Tok::S(Sym::Und)
    }

    pub(crate) fn eat_type_sep(&mut self) -> bool {
        self.eat_s(Sym::Col) || self.eat_id(&["为"])
    }

    pub(crate) fn exp_type_sep(&mut self) -> Result<(), GoalError> {
        if self.eat_type_sep() {
            Ok(())
        } else {
            Err(syn(self.pos, "expected ':' or '为'"))
        }
    }

    pub(crate) fn exp_s(&mut self, s: Sym) -> Result<(), GoalError> {
        if self.eat_s(s) {
            Ok(())
        } else {
            Err(syn(self.pos, format!("expected {:?}", s)))
        }
    }

    pub(crate) fn exp_id(&mut self) -> Result<String, GoalError> {
        match self.bump() {
            Tok::Id(s) => Ok(s),
            Tok::S(Sym::Und) => Ok(String::from("_")),
            o => Err(syn(self.pos, format!("expected ident, got {:?}", o))),
        }
    }

    pub(crate) fn alloc_id(&mut self) -> ConstId {
        while self.env.get(self.next_id).is_some() {
            self.next_id += 1;
        }
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    pub(crate) fn resolve_name(&self, name: &str) -> Option<ConstId> {
        if let Some(&cid) = self.names.get(name) {
            return Some(cid);
        }
        if let Some((lhs, rhs)) = name.split_once('之') {
            if !lhs.is_empty() && !rhs.is_empty() {
                return self.names.get(&format!("{}.{}", lhs, rhs)).copied();
            }
        }
        None
    }

    pub(crate) fn shadow_domain(&mut self, name: &str) {
        self.domains.retain(|d| d.name != name);
    }

    pub(crate) fn looks_domain_decl_at(&self, idx: usize) -> bool {
        matches!(self.toks.get(idx), Some(Tok::Id(w)) if w == "域")
            && self
                .toks
                .get(idx + 1)
                .is_some_and(|t| Self::is_name_tok(t) || matches!(t, Tok::S(Sym::LP | Sym::LB | Sym::DotLB)))
    }

    pub(crate) fn looks_ind_decl_at(&self, idx: usize) -> bool {
        if !matches!(self.toks.get(idx), Some(Tok::Id(w)) if w == "型")
            || !matches!(self.toks.get(idx + 1), Some(Tok::Id(_)))
        {
            return false;
        }
        match self.toks.get(idx + 2) {
            Some(Tok::Id(w)) if matches!(w.as_str(), "where" | "曰" | "为") => true,
            Some(Tok::S(Sym::LB | Sym::DotLB | Sym::AtLB | Sym::Col)) => true,
            Some(Tok::S(Sym::LS)) => matches!(
                self.toks.get(idx + 3),
                Some(Tok::Id(s)) if matches!(s.as_str(), "S1" | "理" | "S2" | "用" | "S3" | "愿" | "应" | "U" | "读")
            ),
            Some(Tok::S(Sym::LP)) => self.looks_binder_at(idx + 2, false),
            _ => false,
        }
    }

    pub(crate) fn is_decl_head_at(&self, idx: usize) -> bool {
        match self.toks.get(idx) {
            Some(Tok::Id(w)) => {
                matches!(
                    w.as_str(),
                    "prelude"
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
                        | "import"
                        | "导入"
                        | "归图"
                        | "构"
                        | "类"
                        | "例"
                        | "instance"
                        | "出域"
                        | "end_domain"
                ) || self.looks_ind_decl_at(idx)
                    || self.looks_domain_decl_at(idx)
            }
            _ => false,
        }
    }

    pub(crate) fn kctx(ctx: &Ctx) -> Vec<LocalEntry> {
        ctx.iter()
            .map(|(_, e, ty, val)| LocalEntry {
                ty: ty.clone(),
                eff: e.clone(),
                val: val.clone(),
            })
            .collect()
    }

    pub(crate) fn list<T>(
        &mut self,
        open: Sym,
        mut f: impl FnMut(&mut Self) -> Result<T, GoalError>,
    ) -> Result<Option<Vec<T>>, GoalError> {
        if !self.eat_s(open) {
            return Ok(None);
        }
        let mut v = Vec::new();
        if !self.eat_s(Sym::RB) {
            loop {
                v.push(f(self)?);
                if !self.eat_s(Sym::Com) {
                    break;
                }
            }
            self.exp_s(Sym::RB)?;
        }
        Ok(Some(v))
    }

    pub(crate) fn cap(&mut self, ctx: &Ctx, b: &Term) -> Result<TaintEffect, GoalError> {
        let (_, mut acc) =
            infer_type_with_ctx(&self.env, &mut Self::kctx(ctx), b, &mut self.budget)?;
        for fv in b.collect_free_vars(&mut self.budget)? {
            if fv >= 1 && (fv as usize) < ctx.len() {
                acc = acc.join(&ctx[ctx.len() - 1 - fv as usize].1)?;
            }
        }
        Ok(acc)
    }
}

pub(crate) fn is_guitu_sym(s: &str) -> bool {
    !s.is_empty()
        && s.chars().all(|c| {
            c.is_ascii_alphanumeric()
                || c == '_'
                || c == '.'
                || matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ω')
        })
}

pub(crate) fn stub_eff(g: &GuituEntry) -> Result<TaintEffect, GoalError> {
    if g.dep_tier == "U" || g.register == "公" {
        Err(GoalError::new("E-READ-IMPORT", g.symbol.clone()))
    } else if matches!(g.dep_tier.as_str(), "S3" | "S3_EmptyDyn") || g.register == "向" {
        Ok(TaintEffect::s3(BTreeSet::new()))
    } else if g.dep_tier == "S2" || g.register == "用" {
        Ok(TaintEffect::s2(BTreeSet::new()))
    } else {
        Ok(TaintEffect::clean_s1())
    }
}
