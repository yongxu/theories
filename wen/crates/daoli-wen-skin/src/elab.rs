//! Elaboration: one [`UnitAst`] → one sealed [`CandidateZi`] of [`Xing`] nodes,
//! and admission into a `Store<Xing, WenLiLaw>`.
//!
//! * One item per declaration, in source order. Parameters become a Π prefix
//!   of the signature and the same λ prefix of the body.
//! * An inductive is one item whose signature is its arity and whose body is its
//!   `Ind` node (never under λ): its constructor types are closed
//!   `Π params, Π fields, SelfInd params indices`, where every mention of the
//!   inductive inside a constructor (`I …` or `((@ I u…) …)`) lowers to
//!   `SelfInd`. Its `tag` is a deterministic 64-bit hash derived from
//!   `(unit_id, name.zh, name.en, local_ind_idx)` so equal shapes stay distinct
//!   across independent units without any global ordinal coupling.
//! * A name resolves to a binder, then to an earlier item of the unit, then to
//!   an `Out` item of an admitted unit (which becomes an import). An `In` item
//!   of another unit cannot be named; nothing can be named before it is declared.
//! * `析` compiles to the recursor applied to parameters, motive, one minor per
//!   constructor (λ fields, λ inductive hypotheses), indices and the scrutinee.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::{Level, Rejection, WenLiLaw, Xing};
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::{
    Body, CandidateZi, CommitError, Delta, FaceId, Fuel, ImportIdx, ItemIdx, ItemMeta, Law, Local, Reach,
    Receipt, Store, StoreView, Wall, Yun,
};

/// Domain-separated 64-bit inductive identity tag derived solely from the
/// unit id, the inductive's canonical dual name, and its ordinal *within that
/// unit*. Independent of global load order and library imports, identical
/// across `Skin::Zh` / `Skin::En` editions, and collision-resistant across
/// independent authors defining structurally isomorphic types.
pub fn inductive_tag(unit_id: &str, zh_name: &str, en_name: &str, local_ind_idx: u32) -> u64 {
    let mut h = Sha256::new();
    h.update(b"WEN_IND_TAG_V2");
    for s in [unit_id, zh_name, en_name] {
        let b = s.as_bytes();
        h.update(&(b.len() as u32).to_le_bytes());
        h.update(b);
    }
    h.update(&local_ind_idx.to_le_bytes());
    let d = h.finalize();
    u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]])
}

use crate::ast::{BodyKind, DeclAst, DualName, LevelAst, Term, UnitAst, said};
use crate::engine::{Entry, ItemSem, SemBody, Sem};
use crate::error::SkinError;
use crate::keywords::Skin;
use crate::parser::parse_wenz;
use crate::table::{CtorNames, ItemNames, NameRef, SkinSideTable, UnitNames};
use crate::tm::{app, apps, deeper, level_literal, mk, shift, spine, GRef, IndNode, Tm, R, T};

/// The `format_version` every unit is sealed with.
pub const FORMAT_VERSION: u32 = 1;

/// A sealed unit and the names that go with it.
#[derive(Clone, Debug)]
pub struct Elaborated {
    pub candidate: CandidateZi<Xing>,
    pub names: UnitNames,
}

#[derive(Clone, Copy, Debug)]
enum Target {
    Item(GRef),
    Ctor(GRef, u16),
    Rec(GRef),
}

#[derive(Clone, Default)]
struct Scope {
    names: Vec<String>,
    ctx: Vec<Entry>,
}

impl Scope {
    fn push(&mut self, name: &str, ty: T) {
        self.names.push(String::from(name));
        self.ctx.push(Entry { ty, val: None });
    }

    fn push_let(&mut self, name: &str, ty: T, val: T) {
        self.names.push(String::from(name));
        self.ctx.push(Entry { ty, val: Some(val) });
    }

    fn pop(&mut self, n: usize) {
        let k = self.names.len().saturating_sub(n);
        self.names.truncate(k);
        self.ctx.truncate(k);
    }

    fn lookup(&self, name: &str) -> Option<u32> {
        self.names.iter().rev().position(|n| n == name).map(|i| i as u32)
    }
}

struct DeclCx<'a> {
    univs: &'a [String],
    /// Inside a constructor type: the inductive being declared.
    self_ind: Option<&'a DualName>,
}

struct UnitElab<'v, 't> {
    unit_id: &'v str,
    sem: Sem<'v>,
    view: StoreView<'v, Xing>,
    table: &'t SkinSideTable,
    yun: Yun<Xing>,
    imports: BTreeMap<(FaceId, u16), ImportIdx>,
    /// Lowered terms by address; each entry keeps its term alive, so an address
    /// cannot be reused while it is a key.
    memo: BTreeMap<usize, (Local, T)>,
    local_names: BTreeMap<String, Target>,
    items: Vec<ItemNames>,
    inductives: u32,
}

fn wrap_pi(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Pi(d.clone(), acc)))
}

fn wrap_lam(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Lam(d.clone(), acc)))
}

impl<'v, 't> UnitElab<'v, 't> {
    // ------------------------------------------------------------ names

    fn resolve(&self, name: &str) -> R<Option<Target>> {
        if let Some(t) = self.local_names.get(name) {
            return Ok(Some(*t));
        }
        let Some(r) = self.table.lookup(name) else {
            return Ok(None);
        };
        let (face, item, t) = match r {
            NameRef::Item { face, item } => (face, item, Target::Item(GRef::Ext(face, item.0))),
            NameRef::Ctor { face, item, ctor } => (face, item, Target::Ctor(GRef::Ext(face, item.0), ctor)),
            NameRef::Rec { face, item } => (face, item, Target::Rec(GRef::Ext(face, item.0))),
        };
        match self.view.item_meta(face, item) {
            None => Err(format!("`{}` names a unit that is not in the store", name)),
            Some(m) if m.reach != Reach::Out => {
                Err(format!("`{}` is an `In` item of another unit and cannot be cited here", name))
            }
            Some(_) => Ok(Some(t)),
        }
    }

    fn level(&self, dc: &DeclCx, l: &LevelAst, d: u32) -> R<Level> {
        let d = deeper(d)?;
        Ok(match l {
            LevelAst::Zero => Level::Zero,
            LevelAst::Lit(n) => level_literal(*n)?,
            LevelAst::Succ(a) => Level::succ(self.level(dc, a, d)?),
            LevelAst::Max(a, b) => Level::max(self.level(dc, a, d)?, self.level(dc, b, d)?),
            LevelAst::IMax(a, b) => Level::imax(self.level(dc, a, d)?, self.level(dc, b, d)?),
            LevelAst::Param(p) => match dc.univs.iter().position(|u| u == p) {
                Some(i) => Level::Param(i as u16),
                None => return Err(format!("unknown universe parameter `{}`", p)),
            },
        })
    }

    fn build(&mut self, name: &str, t: Target, levels: Option<Vec<Level>>) -> R<T> {
        let want = match t {
            Target::Item(g) => self.sem.item(g)?.univ,
            Target::Ctor(g, _) => self.sem.ind(g).map_err(|e| format!("`{}`: {}", name, e))?.univ,
            Target::Rec(g) => self.sem.ind(g).map_err(|e| format!("`{}`: {}", name, e))?.rec_levels(),
        };
        let ls: Rc<[Level]> = match levels {
            None if want == 0 => Rc::from(Vec::new()),
            None => {
                return Err(format!("`{}` takes {} universe level(s): write `(@ {} …)`", name, want, name));
            }
            Some(v) if v.len() == want => v.into(),
            Some(v) => return Err(format!("`{}` takes {} universe level(s), given {}", name, want, v.len())),
        };
        Ok(mk(match t {
            Target::Item(g) => Tm::Const(g, ls),
            Target::Ctor(g, c) => Tm::Ctor(g, c, ls),
            Target::Rec(g) => Tm::Rec(g, ls),
        }))
    }

    // ------------------------------------------------------------ terms

    fn term(&mut self, dc: &DeclCx, sc: &mut Scope, t: &Term, d: u32) -> R<T> {
        let d = deeper(d)?;
        match t {
            Term::Prop => Ok(mk(Tm::Sort(Level::Zero))),
            Term::Type(l) => Ok(mk(Tm::Sort(Level::succ(self.level(dc, l, 0)?)))),
            Term::Sort(l) => Ok(mk(Tm::Sort(self.level(dc, l, 0)?))),
            Term::Ident(name) => {
                if let Some(i) = sc.lookup(name) {
                    return Ok(mk(Tm::Var(i)));
                }
                if dc.self_ind.map_or(false, |s| s.is(name)) {
                    return Ok(mk(Tm::SelfInd));
                }
                match self.resolve(name)? {
                    Some(tg) => self.build(name, tg, None),
                    None => Err(format!("unbound name `{}`", name)),
                }
            }
            Term::Inst { name, levels } => {
                if dc.self_ind.map_or(false, |s| s.is(name)) {
                    // `SelfInd` always stands at the inductive's own parameters,
                    // so `(@ I u…)` must name exactly those, in order.
                    let own = levels.len() == dc.univs.len()
                        && levels.iter().zip(dc.univs).all(|(l, u)| matches!(l, LevelAst::Param(p) if p == u));
                    if !own {
                        return Err(format!(
                            "`{}` inside its own constructors takes exactly its universe parameters `(@ {} {})`",
                            name,
                            name,
                            dc.univs.join(" ")
                        ));
                    }
                    return Ok(mk(Tm::SelfInd));
                }
                let ls = levels.iter().map(|l| self.level(dc, l, 0)).collect::<R<Vec<_>>>()?;
                match self.resolve(name)? {
                    Some(tg) => self.build(name, tg, Some(ls)),
                    None => Err(format!("unbound name `{}`", name)),
                }
            }
            Term::Arrow { doms, cod } => {
                let mut ds = Vec::with_capacity(doms.len());
                for dm in doms {
                    let x = self.term(dc, sc, dm, d)?;
                    sc.push("", x.clone());
                    ds.push(x);
                }
                let c = self.term(dc, sc, cod, d);
                sc.pop(ds.len());
                Ok(wrap_pi(&ds, c?))
            }
            Term::Forall { binders, body } | Term::Fun { binders, body } => {
                let mut ds = Vec::with_capacity(binders.len());
                let mut r = Ok(());
                for b in binders {
                    match self.term(dc, sc, &b.ty, d) {
                        Ok(x) => {
                            sc.push(&b.name, x.clone());
                            ds.push(x);
                        }
                        Err(e) => {
                            r = Err(e);
                            break;
                        }
                    }
                }
                let out = r.and_then(|_| self.term(dc, sc, body, d));
                sc.pop(ds.len());
                let body = out?;
                Ok(if matches!(t, Term::Forall { .. }) { wrap_pi(&ds, body) } else { wrap_lam(&ds, body) })
            }
            Term::App { head, args } => {
                let mut f = self.term(dc, sc, head, d)?;
                for a in args {
                    let x = self.term(dc, sc, a, d)?;
                    f = app(f, x);
                }
                Ok(f)
            }
            Term::Let { name, ty, val, body } => {
                let ty = self.term(dc, sc, ty, d)?;
                let val = self.term(dc, sc, val, d)?;
                sc.push_let(name, ty.clone(), val.clone());
                let b = self.term(dc, sc, body, d);
                sc.pop(1);
                Ok(mk(Tm::Let(ty, val, b?)))
            }
            Term::Fix { name, ty, body } => {
                let ty = self.term(dc, sc, ty, d)?;
                sc.push(name, ty.clone());
                let b = self.term(dc, sc, body, d);
                sc.pop(1);
                Ok(mk(Tm::Fix(ty, b?)))
            }
            Term::Match { scrutinee, motive, arms } => self.matcher(dc, sc, scrutinee, motive, arms, d),
        }
    }

    /// `(析 s : M [c (x… ih…) => b] …)` ↦ `rec params M minors indices s`.
    fn matcher(
        &mut self,
        dc: &DeclCx,
        sc: &mut Scope,
        scrutinee: &Term,
        motive: &Term,
        arms: &[crate::ast::Arm],
        d: u32,
    ) -> R<T> {
        let s = self.term(dc, sc, scrutinee, d)?;
        let sty = self.sem.infer(&mut sc.ctx, &s, 0)?;
        let w = self.sem.whnf(&sc.ctx, &sty)?;
        let (h, args) = spine(&w);
        let Tm::Const(g, ls) = &*h else {
            return Err(String::from("`析`: the scrutinee's type is not an inductive type"));
        };
        let (g, ls) = (*g, ls.clone());
        let info = self.sem.ind(g).map_err(|e| format!("`析`: {}", e))?;
        let (p, m, nc) = (info.params, info.indices, info.ctors.len());
        if args.len() != p + m {
            return Err(String::from("`析`: the scrutinee's type is not fully applied"));
        }
        let (params, idx) = (args[..p].to_vec(), args[p..].to_vec());
        let mo = self.term(dc, sc, motive, d)?;

        // The motive's level: `Π indices, Π major, Sort l`.
        let mty = self.sem.infer(&mut sc.ctx, &mo, 0)?;
        let base = sc.ctx.len();
        let mut t = mty;
        let mut ok = true;
        for _ in 0..=m {
            let w = self.sem.whnf(&sc.ctx, &t)?;
            match &*w {
                Tm::Pi(a, b) => {
                    sc.ctx.push(Entry { ty: a.clone(), val: None });
                    t = b.clone();
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        let lvl = if ok { self.sem.whnf(&sc.ctx, &t) } else { Ok(t) };
        sc.ctx.truncate(base);
        let lvl = match (ok, &*lvl?) {
            (true, Tm::Sort(l)) => l.clone(),
            _ => return Err(String::from("`析`: the motive must be `函` over the indices and the scrutinee into a sort")),
        };
        let rec_ls: Rc<[Level]> = if info.large {
            let mut v = vec![lvl];
            v.extend(ls.iter().cloned());
            v.into()
        } else {
            ls.clone()
        };

        // Arms, by constructor.
        let mut by_ctor: Vec<Option<&crate::ast::Arm>> = vec![None; nc];
        for arm in arms {
            let c = match self.resolve(&arm.ctor)? {
                Some(Target::Ctor(g2, c)) if g2 == g => c as usize,
                _ => return Err(format!("`析`: `{}` is not a constructor of the scrutinee's type", arm.ctor)),
            };
            if by_ctor[c].replace(arm).is_some() {
                return Err(format!("`析`: two arms for `{}`", arm.ctor));
            }
        }
        let mut minors = Vec::with_capacity(nc);
        for (c, arm) in by_ctor.iter().enumerate() {
            let arm = arm.ok_or_else(|| format!("`析`: no arm for constructor {}", c))?;
            let cs = &info.ctors[c];
            let (nf, nr) = (cs.fields, cs.rec.len());
            if arm.binders.len() != nf + nr {
                return Err(format!(
                    "`析`: arm `{}` binds {} name(s); it needs {} field(s) and {} hypothesis(es)",
                    arm.ctor,
                    arm.binders.len(),
                    nf,
                    nr
                ));
            }
            let ct = self.sem.ctor_type(g, c as u16, &ls)?;
            let mut cur = ct;
            for a in &params {
                let w = self.sem.whnf(&sc.ctx, &cur)?;
                let Tm::Pi(_, b) = &*w else {
                    return Err(String::from("`析`: constructor lost a parameter"));
                };
                cur = crate::tm::inst(b, a, self.sem.steps())?;
            }
            let mut doms: Vec<T> = Vec::with_capacity(nf + nr);
            let r = self.arm(dc, sc, arm, cur, &mo, cs, p, &mut doms, d);
            sc.pop(doms.len());
            let body = r?;
            minors.push(wrap_lam(&doms, body));
        }
        let mut all = params;
        all.push(mo);
        all.extend(minors);
        all.extend(idx);
        all.push(s);
        Ok(apps(mk(Tm::Rec(g, rec_ls)), &all))
    }

    /// Bind an arm's fields and hypotheses (recording their domains) and
    /// elaborate its body.
    #[allow(clippy::too_many_arguments)]
    fn arm(
        &mut self,
        dc: &DeclCx,
        sc: &mut Scope,
        arm: &crate::ast::Arm,
        mut cur: T,
        mo: &T,
        cs: &crate::engine::CtorSem,
        p: usize,
        doms: &mut Vec<T>,
        d: u32,
    ) -> R<T> {
        let nf = cs.fields;
        for f in 0..nf {
            let w = self.sem.whnf(&sc.ctx, &cur)?;
            let Tm::Pi(a, b) = &*w else {
                return Err(String::from("`析`: constructor lost a field"));
            };
            doms.push(a.clone());
            sc.push(&arm.binders[f], a.clone());
            cur = b.clone();
        }
        for (r, &(j, k)) in cs.rec.iter().enumerate() {
            // Context: Γ + fields + r hypotheses; field j's type lives in Γ + j.
            let lift = (nf - j + r) as u32;
            let fty = shift(&doms[j], lift, 0, 0, self.sem.steps())?;
            let (bdoms, idx) = self.sem.field_telescope(&mut sc.ctx, &fty, k, p)?;
            let k32 = k as u32;
            let mut target = shift(mo, (nf + r) as u32 + k32, 0, 0, self.sem.steps())?;
            target = apps(target, &idx);
            let mut fb = mk(Tm::Var((nf - 1 - j + r) as u32 + k32));
            for b in 0..k32 {
                fb = app(fb, mk(Tm::Var(k32 - 1 - b)));
            }
            let ih = wrap_pi(&bdoms, app(target, fb));
            doms.push(ih.clone());
            sc.push(&arm.binders[nf + r], ih);
        }
        self.term(dc, sc, &arm.body, d)
    }

    // ------------------------------------------------------------ lowering

    fn import(&mut self, face: FaceId, item: u16) -> ImportIdx {
        if let Some(k) = self.imports.get(&(face, item)) {
            return *k;
        }
        let k = self.yun.add_import(face, ItemIdx(item));
        self.imports.insert((face, item), k);
        k
    }

    fn lower(&mut self, t: &T, d: u32) -> R<Local> {
        let key = Rc::as_ptr(t) as usize;
        if let Some((l, _)) = self.memo.get(&key) {
            return Ok(*l);
        }
        let d = deeper(d)?;
        let lv = |ls: &Rc<[Level]>| -> Box<[Level]> { ls.to_vec().into_boxed_slice() };
        let x = match &**t {
            Tm::Sort(l) => Xing::Sort(l.clone()),
            Tm::Var(i) => Xing::Var(u16::try_from(*i).map_err(|_| String::from("too many binders"))?),
            Tm::Const(GRef::Local(i), ls) => Xing::ItemRef { item: ItemIdx(*i), levels: lv(ls) },
            Tm::Const(GRef::Ext(f, i), ls) => Xing::Ext { import: self.import(*f, *i), levels: lv(ls) },
            Tm::Ctor(GRef::Local(i), c, ls) => Xing::ItemCtor { item: ItemIdx(*i), ctor_idx: *c, levels: lv(ls) },
            Tm::Ctor(GRef::Ext(f, i), c, ls) => {
                Xing::ExtCtor { import: self.import(*f, *i), ctor_idx: *c, levels: lv(ls) }
            }
            Tm::Rec(GRef::Local(i), ls) => Xing::ItemRec { item: ItemIdx(*i), levels: lv(ls) },
            Tm::Rec(GRef::Ext(f, i), ls) => Xing::ExtRec { import: self.import(*f, *i), levels: lv(ls) },
            Tm::Pi(a, b) => Xing::Pi { dom: self.lower(a, d)?, cod: self.lower(b, d)? },
            Tm::Lam(a, b) => Xing::Lam { dom: self.lower(a, d)?, body: self.lower(b, d)? },
            Tm::App(f, a) => Xing::App { fun: self.lower(f, d)?, arg: self.lower(a, d)? },
            Tm::Let(a, v, b) => Xing::Let { ty: self.lower(a, d)?, val: self.lower(v, d)?, body: self.lower(b, d)? },
            Tm::SelfInd => Xing::SelfInd,
            Tm::Fix(a, b) => Xing::Fix { ty: self.lower(a, d)?, body: self.lower(b, d)? },
        };
        let l = self.yun.push_node(x);
        self.memo.insert(key, (l, t.clone()));
        Ok(l)
    }

    // ------------------------------------------------------------ declarations

    fn register_local(&mut self, name: &str, t: Target) -> R<()> {
        if self.table.lookup(name).is_some() {
            return Err(format!("name `{}` is already taken by an admitted unit", name));
        }
        if self.local_names.contains_key(name) {
            return Err(format!("name `{}` declared twice in this unit", name));
        }
        self.local_names.insert(String::from(name), t);
        Ok(())
    }

    fn register_dual(&mut self, n: &DualName, t: Target) -> R<()> {
        self.register_local(&n.zh, t)?;
        if n.en != n.zh {
            self.register_local(&n.en, t)?;
        }
        Ok(())
    }

    fn decl(&mut self, decl: &DeclAst, stratum: u16) -> R<()> {
        let idx = self.items.len();
        let item = u16::try_from(idx).map_err(|_| String::from("too many items in one unit"))?;
        let univ = decl.univs.len();
        let univ_params = u8::try_from(univ).map_err(|_| String::from("too many universe parameters"))?;
        for (i, u) in decl.univs.iter().enumerate() {
            if decl.univs[..i].contains(u) {
                return Err(format!("universe parameter `{}` declared twice", u));
            }
        }
        let wall = decl.walls.iter().fold(Wall::LI, |w, t| w.join(t.wall()));
        let dc = DeclCx { univs: &decl.univs, self_ind: None };
        let mut sc = Scope::default();
        let mut ptys = Vec::with_capacity(decl.params.len());
        for b in &decl.params {
            let x = self.term(&dc, &mut sc, &b.ty, 0)?;
            sc.push(&b.name, x.clone());
            ptys.push(x);
        }
        let g = GRef::Local(item);
        let meta = |sig: Local, body: Body| ItemMeta {
            sig,
            body,
            role: decl.role,
            reach: decl.reach,
            wall,
            stratum,
            univ_params,
        };
        let mut names = ItemNames {
            name: decl.name.clone(),
            rec: decl.rec_name.clone(),
            ctors: Vec::new(),
            univs: decl.univs.clone(),
            params: decl.params.iter().map(|b| said(&b.name)).collect(),
        };
        if let Some(rec) = &decl.rec_name {
            if decl.body == BodyKind::Posited {
                return Err(String::from("an inductive cannot be posited"));
            }
            let rest = self.term(&dc, &mut sc, &decl.ty, 0)?;
            let arity = wrap_pi(&ptys, rest);
            self.sem.locals.push(Rc::new(ItemSem { univ, sig: arity.clone(), body: SemBody::Opaque }));
            let dci = DeclCx { univs: &decl.univs, self_ind: Some(&decl.name) };
            let mut ctor_tys = Vec::with_capacity(decl.ctors.len());
            for c in &decl.ctors {
                let mut sc2 = sc.clone();
                let mut ftys = Vec::with_capacity(c.fields.len());
                for f in &c.fields {
                    let x = self.term(&dci, &mut sc2, &f.ty, 0)?;
                    sc2.push(&f.name, x.clone());
                    ftys.push(x);
                }
                let ret = self.term(&dci, &mut sc2, &c.ret, 0)?;
                ctor_tys.push(wrap_pi(&ptys, wrap_pi(&ftys, ret)));
                names.ctors.push(CtorNames { name: c.name.clone(), fields: c.fields.iter().map(|f| said(&f.name)).collect() });
            }
            let tag = inductive_tag(self.unit_id, &decl.name.zh, &decl.name.en, self.inductives);
            self.inductives += 1;
            let num_params = u16::try_from(ptys.len()).map_err(|_| String::from("too many parameters"))?;
            let node = IndNode { tag, num_params, arity: arity.clone(), ctor_tys };
            // The law decides admission; an inductive the skin cannot analyse just
            // stays opaque to later `析`. A spent step budget is not such a shape:
            // it fails closed here.
            if decl.body == BodyKind::Shown {
                match self.sem.ind_sem(g, univ, &node) {
                    Ok(is) => {
                        self.sem.locals[idx] = Rc::new(ItemSem { univ, sig: arity.clone(), body: SemBody::Ind(Rc::new(is)) });
                    }
                    Err(e) if self.sem.exhausted() => return Err(e),
                    Err(_) => {}
                }
            }
            let sig = self.lower(&arity, 0)?;
            let mut cts = Vec::with_capacity(node.ctor_tys.len());
            for c in &node.ctor_tys {
                cts.push(self.lower(c, 0)?);
            }
            let ind = self.yun.push_node(Xing::Ind {
                tag: node.tag,
                num_params: node.num_params,
                arity: sig,
                ctor_tys: cts.into_boxed_slice(),
            });
            let body = if decl.body == BodyKind::Hidden { Body::Hidden(ind) } else { Body::Shown(ind) };
            self.yun.add_item(meta(sig, body));
            self.register_dual(&decl.name, Target::Item(g))?;
            self.register_dual(rec, Target::Rec(g))?;
            for (c, cn) in decl.ctors.iter().enumerate() {
                self.register_dual(&cn.name, Target::Ctor(g, c as u16))?;
            }
        } else {
            if !decl.ctors.is_empty() {
                return Err(String::from("constructors need a recursor name"));
            }
            let ty = self.term(&dc, &mut sc, &decl.ty, 0)?;
            let sig_t = wrap_pi(&ptys, ty);
            let body_t = match (&decl.value, decl.body) {
                (Some(v), BodyKind::Shown | BodyKind::Hidden) => Some(wrap_lam(&ptys, self.term(&dc, &mut sc, v, 0)?)),
                (None, BodyKind::Posited) => None,
                (Some(_), BodyKind::Posited) => return Err(String::from("a posited declaration has no body")),
                (None, _) => return Err(String::from("missing `:=` body")),
            };
            let sem_body = match (&body_t, decl.body) {
                (Some(b), BodyKind::Shown) => SemBody::Def(b.clone()),
                _ => SemBody::Opaque,
            };
            self.sem.locals.push(Rc::new(ItemSem { univ, sig: sig_t.clone(), body: sem_body }));
            let sig = self.lower(&sig_t, 0)?;
            let body = match (body_t, decl.body) {
                (Some(b), BodyKind::Shown) => Body::Shown(self.lower(&b, 0)?),
                (Some(b), _) => Body::Hidden(self.lower(&b, 0)?),
                (None, _) => Body::Posited,
            };
            self.yun.add_item(meta(sig, body));
            self.register_dual(&decl.name, Target::Item(g))?;
        }
        self.items.push(names);
        Ok(())
    }
}

/// Elaborate one unit against the units already admitted (`view`, `table`) and
/// seal it. Nothing is committed.
pub fn elaborate_unit(
    view: StoreView<'_, Xing>,
    table: &SkinSideTable,
    unit: &UnitAst,
) -> Result<Elaborated, SkinError> {
    let mut el = UnitElab {
        unit_id: &unit.id,
        sem: Sem::new(view),
        view,
        table,
        yun: Yun::new(),
        imports: BTreeMap::new(),
        memo: BTreeMap::new(),
        local_names: BTreeMap::new(),
        items: Vec::new(),
        inductives: 0,
    };
    let stratum = unit.stratum.unwrap_or(0);
    for decl in &unit.decls {
        el.decl(decl, stratum).map_err(|msg| SkinError::Elab {
            unit: unit.id.clone(),
            decl: decl.name.en.clone(),
            msg,
        })?;
    }
    let UnitElab { yun, items, .. } = el;
    let candidate = yun
        .close(FORMAT_VERSION, <WenLiLaw as Law<Xing>>::LAW_ID)
        .map_err(|error| SkinError::Close { unit: unit.id.clone(), error })?;
    let names = UnitNames {
        id: unit.id.clone(),
        zh_label: unit.zh_label.clone(),
        en_label: unit.en_label.clone(),
        stratum: unit.stratum,
        face: candidate.face_hash(),
        root: candidate.root(),
        items,
    };
    Ok(Elaborated { candidate, names })
}

fn rejected_item(e: &CommitError<Rejection>) -> Option<ItemIdx> {
    match e {
        CommitError::Law(Rejection { item, .. }) => *item,
        CommitError::StratumViolation { item, .. }
        | CommitError::SameUnitDepOutOfRange { item, .. }
        | CommitError::TaintDropped { item, .. }
        | CommitError::PositedUnderLi { item }
        | CommitError::WenNotPosited { item }
        | CommitError::YunHiddenLv { item } => Some(*item),
        _ => None,
    }
}

/// Elaborate `unit`, commit it to `store` (the law decides) and register its
/// names. On any refusal neither the store nor the table changes.
pub fn admit_unit(
    store: &mut Store<Xing, WenLiLaw>,
    table: &mut SkinSideTable,
    unit: &UnitAst,
    fuel: &mut Fuel,
) -> Result<Receipt, SkinError> {
    let Elaborated { candidate, names } = elaborate_unit(store.view(), table, unit)?;
    table.check(&names)?;
    match store.commit(Delta::Ning(candidate), fuel) {
        Ok(r) => {
            table.register(names)?;
            Ok(r)
        }
        Err(error) => {
            let decl = rejected_item(&error)
                .and_then(|i| names.items.get(i.0 as usize))
                .map(|n| n.name.en.clone());
            Err(SkinError::Commit { unit: unit.id.clone(), decl, error })
        }
    }
}

/// Parse `src` in `skin` and admit every unit in order.
pub fn admit_source(
    store: &mut Store<Xing, WenLiLaw>,
    table: &mut SkinSideTable,
    src: &str,
    skin: Skin,
    fuel: &mut Fuel,
) -> Result<Vec<Receipt>, SkinError> {
    let units = parse_wenz(src, skin)?;
    let mut out = Vec::with_capacity(units.len());
    for u in &units {
        out.push(admit_unit(store, table, u, fuel)?);
    }
    Ok(out)
}
