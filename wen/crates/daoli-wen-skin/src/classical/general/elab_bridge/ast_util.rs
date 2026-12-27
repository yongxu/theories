//! Shared AST / `Tm` / `UTm` utilities: free-reference collection, unit word
//! extraction, formatting, de Bruijn shifting/abstraction, template usage
//! checking, and elaboration bridge unit tests.

use super::*;
use crate::classical::general::notation::GenTacticStep;

/// A `改` that no `设` stands behind.
pub(super) fn not_stated(what: &[(String, GenTerm)], pos: usize) -> GeneralError {
    let names: Vec<&str> = what.iter().map(|(n, _)| n.as_str()).collect();
    GeneralError::new(
        "E-GEN-CARRY",
        pos,
        format!("「改」只能改指立着的所设，此处没有立着「{}」；请先写「设 …」", names.join("、")),
    )
}

/// A variable the compiler itself binds under `names`, as it is written. (What
/// it declares for a check of its own likewise starts with `@`.)
pub(super) fn own_var(names: &[String]) -> String {
    written("", names.len())
}

pub(crate) fn hex_32(bytes: &[u8; 32]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

pub(crate) fn fmt_ast_term(t: &Term) -> String {
    match t {
        Term::Prop => String::from("Prop"),
        Term::Type(l) => format!("(Type {:?})", l),
        Term::Sort(l) => format!("(Sort {:?})", l),
        Term::Ident(s) => said(s),
        Term::Inst { name, levels } => format!("(@ {} {:?})", name, levels),
        Term::Arrow { doms, cod } => {
            let mut ps: Vec<String> = doms.iter().map(fmt_ast_term).collect();
            ps.push(fmt_ast_term(cod));
            format!("({})", ps.join(" → "))
        }
        Term::Forall { binders, body } => {
            let bs: Vec<String> = binders.iter().map(|b| format!("({}:{})", said(&b.name), fmt_ast_term(&b.ty))).collect();
            format!("(∀ {}, {})", bs.join(" "), fmt_ast_term(body))
        }
        Term::Fun { binders, body } => {
            let bs: Vec<String> = binders.iter().map(|b| format!("({}:{})", said(&b.name), fmt_ast_term(&b.ty))).collect();
            format!("(λ {} => {})", bs.join(" "), fmt_ast_term(body))
        }
        Term::App { head, args } => {
            let mut ps = vec![fmt_ast_term(head)];
            ps.extend(args.iter().map(fmt_ast_term));
            format!("({})", ps.join(" "))
        }
        Term::Let { name, ty, val, body } => {
            format!("(let {}:{} := {} in {})", said(name), fmt_ast_term(ty), fmt_ast_term(val), fmt_ast_term(body))
        }
        Term::Match { scrutinee, .. } => format!("(match {} ...)", fmt_ast_term(scrutinee)),
        Term::Fix { name, .. } => format!("(fix {} ...)", name),
    }
}

pub(super) fn unshift(t: &T, by: u32, cutoff: u32, d: u32, steps: &mut u64) -> Result<T, String> {
    let d = deeper(d)?;
    tick(steps)?;
    Ok(match &**t {
        Tm::Var(i) if *i >= cutoff => {
            if *i < cutoff + by {
                return Err(format!("unshift underflow: var {} < cutoff {} + by {}", i, cutoff, by));
            }
            mk(Tm::Var(i - by))
        }
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => t.clone(),
        Tm::App(f, a) => mk(Tm::App(
            unshift(f, by, cutoff, d, steps)?,
            unshift(a, by, cutoff, d, steps)?,
        )),
        Tm::Pi(a, b) => mk(Tm::Pi(
            unshift(a, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
        Tm::Lam(a, b) => mk(Tm::Lam(
            unshift(a, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
        Tm::Let(a, v, b) => mk(Tm::Let(
            unshift(a, by, cutoff, d, steps)?,
            unshift(v, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
        Tm::Fix(a, b) => mk(Tm::Fix(
            unshift(a, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
    })
}


pub(super) fn record_unit_words(words: &mut BTreeSet<String>, unit: &UnitAst) {
    words.extend(unit_words(unit).map(String::from));
}

/// Every name a unit declares, both editions, recursors and constructors included.
pub(crate) fn unit_words(unit: &UnitAst) -> impl Iterator<Item = &str> {
    unit.decls.iter().flat_map(|d| {
        core::iter::once(&d.name)
            .chain(d.rec_name.iter())
            .chain(d.ctors.iter().map(|c| &c.name))
            .flat_map(|n| [n.zh.as_str(), n.en.as_str()])
    })
}


pub(super) fn find_prior_decl_idx(prior_decls: &[DeclAst], name: &str) -> Option<usize> {
    prior_decls.iter().position(|d| {
        d.name.is(name)
            || d.rec_name.as_ref().is_some_and(|r| r.is(name))
            || d.ctors.iter().any(|c| c.name.is(name))
    })
}

pub(crate) fn collect_decl_free_refs(d: &DeclAst, out: &mut BTreeSet<String>) {
    let mut bound = BTreeSet::new();
    for p in &d.params {
        collect_term_free_ast_refs(&p.ty, &bound, out);
        bound.insert(p.name.clone());
    }
    collect_term_free_ast_refs(&d.ty, &bound, out);
    for c in &d.ctors {
        let mut cbound = bound.clone();
        for f in &c.fields {
            collect_term_free_ast_refs(&f.ty, &cbound, out);
            cbound.insert(f.name.clone());
        }
        collect_term_free_ast_refs(&c.ret, &cbound, out);
    }
    if let Some(v) = &d.value {
        collect_term_free_ast_refs(v, &bound, out);
    }
}

pub(crate) fn collect_term_free_ast_refs(t: &Term, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) => {}
        Term::Ident(s) | Term::Inst { name: s, .. } => {
            if !bound.contains(s) {
                out.insert(s.clone());
            }
        }
        Term::Arrow { doms, cod } => {
            for dm in doms {
                collect_term_free_ast_refs(dm, bound, out);
            }
            collect_term_free_ast_refs(cod, bound, out);
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            let mut b2 = bound.clone();
            for b in binders {
                collect_term_free_ast_refs(&b.ty, &b2, out);
                b2.insert(b.name.clone());
            }
            collect_term_free_ast_refs(body, &b2, out);
        }
        Term::App { head, args } => {
            collect_term_free_ast_refs(head, bound, out);
            for a in args {
                collect_term_free_ast_refs(a, bound, out);
            }
        }
        Term::Let { name, ty, val, body } => {
            collect_term_free_ast_refs(ty, bound, out);
            collect_term_free_ast_refs(val, bound, out);
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            collect_term_free_ast_refs(body, &b2, out);
        }
        Term::Fix { name, ty, body } => {
            collect_term_free_ast_refs(ty, bound, out);
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            collect_term_free_ast_refs(body, &b2, out);
        }
        Term::Match { scrutinee, motive, arms } => {
            collect_term_free_ast_refs(scrutinee, bound, out);
            collect_term_free_ast_refs(motive, bound, out);
            for arm in arms {
                if !bound.contains(&arm.ctor) {
                    out.insert(arm.ctor.clone());
                }
                let mut b2 = bound.clone();
                for bn in &arm.binders {
                    b2.insert(bn.clone());
                }
                collect_term_free_ast_refs(&arm.body, &b2, out);
            }
        }
    }
}

/// Slots have no types until a call. For a registration-time *use* check only,
/// give the declared theorem and each slot distinct free variables. Preserve
/// lambda/let binding and visible helper applications so the proof walker can
/// eliminate dead arguments. Other surface constructs are neutral containers;
/// this projection is never submitted to the kernel or used as an expansion.
pub(super) struct TemplateUsage<'a, 'v> {
    pub(super) lowerer: &'a mut Lowerer<'v>,
    pub(super) theorem: &'a DualName,
    pub(super) params: &'a [String],
    pub(super) bound: Vec<String>,
}

impl TemplateUsage<'_, '_> {
    pub(super) fn check(&mut self, template: &GenTerm) -> Result<Vec<bool>, String> {
        let term = self.project(template, 0)?;
        let mut used = vec![false; self.params.len() + 1];
        let mut ctx = vec![Entry { ty: mk(Tm::Sort(Level::Zero)), val: None }; used.len()];
        mark_rule_uses(&mut self.lowerer.sem, &mut ctx, &term, &mut used, 0)?;
        Ok(used)
    }

    fn under(&mut self, names: &[String], body: &GenTerm, depth: u32) -> Result<T, String> {
        let outer = self.bound.len();
        self.bound.extend_from_slice(names);
        let mut term = self.project(body, depth)?;
        self.bound.truncate(outer);
        for _ in names {
            term = mk(Tm::Lam(mk(Tm::Sort(Level::Zero)), term));
        }
        Ok(term)
    }

    fn project(&mut self, t: &GenTerm, depth: u32) -> Result<T, String> {
        self.lowerer.sem.tick()?;
        let d = deeper(depth)?;
        if let GenTerm::InBlank { said, .. } | GenTerm::Blank { said, .. } | GenTerm::Phrase { body: said, .. } | GenTerm::Bracketed(said) = t {
            return self.project(said, d);
        }
        let neutral = || mk(Tm::Sort(Level::Zero));
        let mut result = neutral();
        match t {
            GenTerm::Slot(s) => {
                let i = self.params.iter().rev().position(|p| p == s)
                    .ok_or_else(|| format!("undeclared slot {s}"))?;
                result = mk(Tm::Var((self.bound.len() + i) as u32));
            }
            GenTerm::Ident(name) | GenTerm::Word(name) | GenTerm::Inst { name, .. } => {
                let own = self.bound.iter().rev().position(|n| n == name);
                if let (GenTerm::Ident(_), Some(i)) = (t, own) {
                    result = mk(Tm::Var(i as u32));
                } else if self.theorem.is(name) {
                    result = mk(Tm::Var((self.bound.len() + self.params.len()) as u32));
                } else if let Some(LocalTarget::Item(g)) = self.lowerer.resolve(name) {
                    let n = self.lowerer.sem.item(g)?.univ;
                    let levels = (0..n).map(|i| Level::Param(i as u16)).collect();
                    result = mk(Tm::Const(g, levels));
                }
            }
            GenTerm::Let { name, val, body, .. } => {
                let val = self.project(val, d)?;
                result = app(self.under(core::slice::from_ref(name), body, d)?, val);
            }
            GenTerm::Fun { binders, body } => {
                let names: Vec<_> = binders.iter().map(|b| b.name.clone()).collect();
                result = self.under(&names, body, d)?;
            }
            GenTerm::App { head, args } => {
                result = self.project(head, d)?;
                let mut mask = match &**head {
                    GenTerm::Ident(n) if !self.bound.contains(n) => self.lowerer.implicits.get(n).cloned(),
                    GenTerm::Word(n) => self.lowerer.implicits.get(n).cloned(),
                    _ => None,
                }.unwrap_or_default().into_iter().peekable();
                for arg in args {
                    while mask.next_if_eq(&true).is_some() {
                        result = app(result, neutral());
                    }
                    mask.next();
                    result = app(result, self.project(arg, d)?);
                }
            }
            GenTerm::Forall { binders, body } => {
                let outer = self.bound.len();
                let mut doms = Vec::new();
                for b in binders {
                    doms.push(self.project(&b.ty, d)?);
                    self.bound.push(b.name.clone());
                }
                result = wrap_pi(&doms, self.project(body, d)?);
                self.bound.truncate(outer);
            }
            GenTerm::Arrow { doms, cod } => {
                for a in doms { result = app(result, self.project(a, d)?); }
                result = app(result, self.project(cod, d)?);
            }
            GenTerm::Match { scrutinee, arms, .. } => {
                result = app(result, self.project(scrutinee, d)?);
                for arm in arms { result = app(result, self.under(&arm.binders, &arm.body, d)?); }
            }
            GenTerm::Fix { name, body, .. } => {
                result = app(result, self.under(core::slice::from_ref(name), body, d)?);
            }
            GenTerm::EqChain { start, steps } => {
                result = app(result, self.project(start, d)?);
                for step in steps {
                    result = app(result, self.project(&step.rhs, d)?);
                    match &step.justification {
                        EqJustification::DefEq => {}
                        EqJustification::Proof(p) | EqJustification::SymProof(p) => {
                            result = app(result, self.project(p, d)?);
                        }
                        EqJustification::Rewrite { eq, ctx, .. } => {
                            result = app(result, self.project(eq, d)?);
                            if let Some(c) = ctx {
                                result = app(result, self.project(c, d)?);
                            }
                        }
                        EqJustification::RewriteChain(items) => {
                            for item in items {
                                result = app(result, self.project(&item.eq, d)?);
                                if let Some(c) = &item.ctx {
                                    result = app(result, self.project(c, d)?);
                                }
                            }
                        }
                    }
                }
            }
            GenTerm::RuleCall { args, .. } | GenTerm::Construct(args) => {
                for a in args { result = app(result, self.project(a, d)?); }
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                result = app(result, self.project(scrutinee, d)?);
                result = app(result, self.under(binders, body, d)?);
            }
            GenTerm::Rewrite { eq, ctx, body, .. } => {
                result = app(result, self.project(eq, d)?);
                if let Some(c) = ctx {
                    result = app(result, self.project(c, d)?);
                }
                result = app(result, self.project(body, d)?);
            }
            GenTerm::RewriteChain { steps, body } => {
                for item in steps {
                    result = app(result, self.project(&item.eq, d)?);
                    if let Some(c) = &item.ctx {
                        result = app(result, self.project(c, d)?);
                    }
                }
                result = app(result, self.project(body, d)?);
            }
            GenTerm::Simp { lemmas, .. } => {
                for item in lemmas {
                    result = app(result, self.project(&item.eq, d)?);
                    if let Some(c) = &item.ctx {
                        result = app(result, self.project(c, d)?);
                    }
                }
            }
            GenTerm::Omega { hints } => {
                if let Some(hs) = hints {
                    for h in hs {
                        result = app(result, self.project(h, d)?);
                    }
                }
            }
            GenTerm::By(steps) => {
                result = self.project_tactic_steps(result, steps, d)?;
            }
            GenTerm::Prop | GenTerm::Type(_) | GenTerm::Sort(_) | GenTerm::InferType(_)
            | GenTerm::InferCtx(_) | GenTerm::InBlank { .. } | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl
            | GenTerm::Rfl | GenTerm::Phrase { .. } | GenTerm::Bracketed(_) | GenTerm::Blank { .. } | GenTerm::Change { .. } => {}
        }
        Ok(result)
    }

    fn project_tactic_steps(&mut self, mut result: T, steps: &[GenTacticStep], d: u32) -> Result<T, String> {
        for s in steps {
            match s {
                GenTacticStep::Intros(_) | GenTacticStep::Assumption | GenTacticStep::Rfl => {}
                GenTacticStep::Exact(e) => result = app(result, self.project(e, d)?),
                GenTacticStep::Simp { lemmas, .. } => {
                    for it in lemmas {
                        result = app(result, self.project(&it.eq, d)?);
                        if let Some(c) = &it.ctx {
                            result = app(result, self.project(c, d)?);
                        }
                    }
                }
                GenTacticStep::Omega { hints } => {
                    if let Some(hs) = hints {
                        for h in hs {
                            result = app(result, self.project(h, d)?);
                        }
                    }
                }
                GenTacticStep::SplitCtor { subgoals } => {
                    for sub in subgoals {
                        result = self.project_tactic_steps(result, sub, d)?;
                    }
                }
                GenTacticStep::Induction { arms, .. } => {
                    for arm in arms {
                        result = self.project_tactic_steps(result, &arm.body, d)?;
                    }
                }
            }
        }
        Ok(result)
    }
}

pub(super) fn zonked_ctx(mctx: &MetaCtx, sc: &LowerScope) -> Vec<Entry> {
    let mut out = Vec::with_capacity(sc.ctx.len());
    for (i, entry) in sc.ctx.iter().enumerate() {
        let ty = mctx
            .zonk_tm_at(&sc.utys[i], i)
            .unwrap_or_else(|_| entry.ty.clone());
        out.push(Entry { ty, val: entry.val.clone() });
    }
    out
}

pub(super) fn subst_univ_self_utm(
    t: &UTm,
    ls: &[ULevel],
    self_ref: Option<GRef>,
    d: u32,
    steps: &mut u64,
) -> Result<UTm, super::unify::UnifyError> {
    let d = deeper(d).map_err(super::unify::UnifyError::unify)?;
    let map_ls = |v: &[ULevel], steps: &mut u64| -> Result<Vec<ULevel>, super::unify::UnifyError> {
        v.iter().map(|l| l.inst_params(ls, 0, steps)).collect()
    };
    Ok(match t {
        UTm::Sort(l) => UTm::Sort(l.inst_params(ls, 0, steps)?),
        UTm::Const(g, v) => UTm::Const(*g, map_ls(v, steps)?),
        UTm::Ctor(g, c, v) => UTm::Ctor(*g, *c, map_ls(v, steps)?),
        UTm::Rec(g, v) => UTm::Rec(*g, map_ls(v, steps)?),
        UTm::SelfInd => match self_ref {
            Some(g) => {
                let own = ls.iter().map(|l| l.copied(0, steps)).collect::<Result<Vec<_>, _>>()?;
                UTm::Const(g, own)
            }
            None => t.clone(),
        },
        UTm::Var(_) => t.clone(),
        UTm::Pi(a, b) => UTm::Pi(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::Lam(a, b) => UTm::Lam(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::Fix(a, b) => UTm::Fix(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::App(f, a) => UTm::App(
            Box::new(subst_univ_self_utm(f, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
        ),
        UTm::Let(a, v, b) => UTm::Let(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(v, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::Meta(m, args) => UTm::Meta(
            *m,
            args.iter()
                .map(|a| subst_univ_self_utm(a, ls, self_ref, d, steps))
                .collect::<Result<Vec<_>, _>>()?,
        ),
    })
}

pub(super) fn abstract_all_tm(
    t: &T,
    target: &T,
    depth: u32,
    rec_d: u32,
    steps: &mut u64,
) -> Result<(T, usize), String> {
    let rec_d = deeper(rec_d)?;
    tick(steps)?;
    let lifted = shift(target, depth, 0, rec_d, steps)?;
    if **t == *lifted {
        return Ok((mk(Tm::Var(depth)), 1));
    }
    Ok(match &**t {
        Tm::Var(i) if *i >= depth => (mk(Tm::Var(*i + 1)), 0),
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
            (t.clone(), 0)
        }
        Tm::App(f, a) => {
            let (f2, c1) = abstract_all_tm(f, target, depth, rec_d, steps)?;
            let (a2, c2) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            (mk(Tm::App(f2, a2)), c1 + c2)
        }
        Tm::Lam(a, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Lam(a2, b2)), c1 + c2)
        }
        Tm::Pi(a, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Pi(a2, b2)), c1 + c2)
        }
        Tm::Fix(a, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Fix(a2, b2)), c1 + c2)
        }
        Tm::Let(a, v, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (v2, c2) = abstract_all_tm(v, target, depth, rec_d, steps)?;
            let (b2, c3) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Let(a2, v2, b2)), c1 + c2 + c3)
        }
    })
}

/// Silence unused import lint when `inst_univ`/`DNode` are used only via sibling modules.
const _: fn() = || {
    let _ = (inst_univ, core::mem::size_of::<DNode>());
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_term;

    #[test]
    fn a_kernel_probe_that_ran_out_does_not_say_different() {
        let mut doc = String::from("篇 LEVELS 「阶链」 「Levels」。\n定义 甲0|A0 设阶 u : 界 (升 (升 u)) := 界 (升 u)。\n");
        for i in 1..=20 {
            let sig = (0..i + 2).fold(String::from("u"), |l, _| format!("(升 {l})"));
            doc += &format!("定义 甲{i}|A{i} 设阶 u : 界 {sig} := (@ 甲{} (大 u (升 u)))。\n", i - 1);
        }
        let mut session = GeneralSession::with_bootstrap().unwrap();
        session.compile(&doc).unwrap();
        let term = |s: &str| parse_term(s, Skin::Zh).unwrap();
        let param = |ty: &str| [Binder { name: String::from("x"), ty: term(ty) }];
        let probe = |ty: &str, a: &Term, b: &Term| {
            session.kernel_def_eq_probe(&[], &[], &param(ty), &LevelAst::Succ(Box::new(LevelAst::Zero)), &term("数"), a, b)
        };
        assert_eq!(probe("数", &term("x"), &term("x")), Ok(true));
        assert_eq!(probe("数", &term("x"), &term("数零")), Ok(false));
        let costly = term("(析 x : (函 ([_ : (@ 甲20 0)]) 数))");
        assert!(probe("(@ 甲20 0)", &costly, &costly).unwrap_err().contains(STEPS_SPENT));
    }
}
