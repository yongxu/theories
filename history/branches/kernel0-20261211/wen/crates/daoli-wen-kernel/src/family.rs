//! Families admitted from their descriptions (SPEC-0 §3).
//!
//! Everything the checker derives from a description (rule 3.3) is built here
//! as syntax in one arena per family: the family's type, each recursive
//! field's type `F_t`, each constructor's type, the recursor's type (rules 3.7,
//! 3.8) and, per constructor, the ι reduct as a template over the scope
//! `ā, M, m̄, f̄` (rule 3.9). The family, its levels and its parameters are
//! inserted by the checker at every recursive field; the description has no
//! place for them (rule 3.5). The derived terms name the family's generated
//! constants by its face `F` (rule 3.13): they are resolved in the private
//! environment `E⁺`, never in the environment the record's own references are
//! resolved in.
//!
//! Description terms are copied into the arena with a renaming of their free
//! variables (the recursor's telescope puts the motive and the minor premises
//! between the parameters and the fields) and, for a large-eliminating
//! family's recursor, with every level parameter renumbered `param i ↦
//! param (i+1)` (rule 3.7). The copy is iterative and keeps sharing.
//!
//! What is derived can be larger than the description (each constructor's
//! type repeats the `p` parameter binders, so `c` constructors give `c · p`
//! binders from `c + p` slots). So every node the builder adds is charged one
//! step of fuel before it is added, and one more per level argument it
//! carries; a budget too small for the derivation ends it as
//! `exhausted.fuel`, an arena without ids left as `unsupported.limit`. What
//! can be shared is built once: each variable node, each reference head, and
//! the applications `I ā` and `rec ā M m̄` at a given depth.
//!
//! All derived arithmetic is done in `u64` and checked (rule 8.20 item 2).

use std::collections::HashMap;
use std::rc::Rc;

use crate::budget::{Fuel, MAX_DERIVED};
use crate::check::Ctx;
use crate::item::{Family, Field};
use crate::law::Digest;
use crate::level::{level_can_be_zero, level_is_always_zero, level_leq, Level};
use crate::nbe::{Const, CtorInfo, FamInfo, Machine, RecInfo, Scope, R};
use crate::reason::Reason;
use crate::term::{Node, Selector, TermId, Terms};

fn add(a: u64, b: u64) -> R<u64> {
    let s = a.checked_add(b).ok_or(Reason::Limit)?;
    if s > MAX_DERIVED {
        Err(Reason::Limit)
    } else {
        Ok(s)
    }
}

/// A renaming of the free variables of a description term: a source binder
/// at level `L` (of `src` binders) goes to level `map(L)` of `dst` binders.
struct Ren<'m> {
    src: u64,
    dst: u64,
    map: &'m dyn Fn(u64) -> u64,
}

/// Shared applications, by what they apply and the depth they are built at.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Prefix {
    /// `I ā` with the family's levels renumbered by the shift.
    Family(u32),
    /// `rec ā M m̄` with the recursor's levels.
    Rec,
}

struct Builder<'a, 'f> {
    src: &'a Terms,
    out: Terms,
    universes: u32,
    fuel: &'f mut Fuel,
    face: Digest,
    vars: HashMap<u32, TermId>,
    heads: HashMap<(Selector, u32), TermId>,
    prefixes: HashMap<(Prefix, u64), TermId>,
}

impl<'a, 'f> Builder<'a, 'f> {
    fn new(src: &'a Terms, out: Terms, universes: u32, face: Digest, fuel: &'f mut Fuel) -> Self {
        Builder {
            src,
            out,
            universes,
            fuel,
            face,
            vars: HashMap::new(),
            heads: HashMap::new(),
            prefixes: HashMap::new(),
        }
    }

    /// Add a node: one step, and one per level argument, charged first.
    fn node(&mut self, n: Node) -> R<TermId> {
        let levels = match &n {
            Node::Ref { levels, .. } => levels.len() as u64,
            _ => 0,
        };
        self.fuel.charge(add(1, levels)?)?;
        self.out.try_push(n)
    }

    /// `Var i`, built once (one step per use).
    fn var(&mut self, i: u32) -> R<TermId> {
        if let Some(&id) = self.vars.get(&i) {
            self.fuel.charge(1)?;
            return Ok(id);
        }
        let id = self.node(Node::Var(i))?;
        self.vars.insert(i, id);
        Ok(id)
    }

    /// `Var` for the binder at de Bruijn level `lvl` seen from depth `depth`.
    fn var_at(&mut self, depth: u64, lvl: u64) -> R<TermId> {
        let i = depth.checked_sub(lvl + 1).ok_or(Reason::Limit)?;
        self.var(u32::try_from(i).map_err(|_| Reason::Limit)?)
    }

    /// Copy `id` from the description's table, renaming free variables by
    /// `ren` and shifting level parameters by `shift`.
    fn copy(&mut self, id: TermId, ren: &Ren, shift: u32) -> R<TermId> {
        let mut done: HashMap<(u32, u64), TermId> = HashMap::new();
        let mut stack: Vec<(TermId, u64, bool)> = vec![(id, 0, false)];
        let lv = |l: &Level| if shift == 0 { Ok(l.clone()) } else { l.shift_params(shift) };
        let src = self.src;
        while let Some((n, k, expanded)) = stack.pop() {
            if done.contains_key(&(n.0, k)) {
                continue;
            }
            let node = src.get(n);
            if !expanded {
                stack.push((n, k, true));
                for (c, extra) in node.children() {
                    let kc = add(k, u64::from(extra))?;
                    if !done.contains_key(&(c.0, kc)) {
                        stack.push((c, kc, false));
                    }
                }
                continue;
            }
            let get = |c: TermId, kk: u64| done[&(c.0, kk)];
            let new = match node {
                Node::Sort(l) => self.node(Node::Sort(lv(l)?))?,
                Node::Var(i) => {
                    let i = u64::from(*i);
                    if i < k {
                        self.var(i as u32)?
                    } else {
                        // Free: source level L, target level map(L).
                        let l = ren.src.checked_sub(1 + (i - k)).ok_or(Reason::Limit)?;
                        let dl = (ren.map)(l);
                        self.var_at(add(ren.dst, k)?, dl)?
                    }
                }
                Node::Ref {
                    face,
                    selector,
                    levels,
                } => {
                    let ls = levels.iter().map(lv).collect::<R<Vec<_>>>()?;
                    self.node(Node::Ref {
                        face: *face,
                        selector: *selector,
                        levels: ls,
                    })?
                }
                Node::Pi(a, b) => self.node(Node::Pi(get(*a, k), get(*b, k + 1)))?,
                Node::Lam(a, b) => self.node(Node::Lam(get(*a, k), get(*b, k + 1)))?,
                Node::App(a, b) => self.node(Node::App(get(*a, k), get(*b, k)))?,
                Node::Let(a, b, c) => self.node(Node::Let(get(*a, k), get(*b, k), get(*c, k + 1)))?,
            };
            done.insert((n.0, k), new);
        }
        Ok(done[&(id.0, 0)])
    }

    /// The identity renaming at depth `d`.
    fn same(&mut self, id: TermId, d: u64, shift: u32) -> R<TermId> {
        self.copy(id, &Ren { src: d, dst: d, map: &|l| l }, shift)
    }

    fn apps(&mut self, mut f: TermId, args: &[TermId]) -> R<TermId> {
        for a in args {
            f = self.node(Node::App(f, *a))?;
        }
        Ok(f)
    }

    fn pis(&mut self, doms: &[TermId], mut body: TermId) -> R<TermId> {
        for d in doms.iter().rev() {
            body = self.node(Node::Pi(*d, body))?;
        }
        Ok(body)
    }

    fn lams(&mut self, doms: &[TermId], mut body: TermId) -> R<TermId> {
        for d in doms.iter().rev() {
            body = self.node(Node::Lam(*d, body))?;
        }
        Ok(body)
    }

    /// `Var`s for the binders at levels `0 … n−1`, seen from `depth`.
    fn first_vars(&mut self, n: u64, depth: u64) -> R<Vec<TermId>> {
        (0..n).map(|q| self.var_at(depth, q)).collect()
    }

    /// A generated constant of the family: `F.sel` with the family's level
    /// parameters, renumbered by `shift` (the recursor's are all
    /// `universes + shift` of them). Built once per selector and shift.
    fn head(&mut self, sel: Selector, shift: u32) -> R<TermId> {
        if let Some(&id) = self.heads.get(&(sel, shift)) {
            self.fuel.charge(1)?;
            return Ok(id);
        }
        let count = if sel == Selector::Rec { self.universes + shift } else { self.universes };
        let from = if sel == Selector::Rec { 0 } else { shift };
        let ls = (0..count).map(|i| Level::Param(i + from)).collect();
        let id = self.node(Node::Ref {
            face: self.face,
            selector: sel,
            levels: ls,
        })?;
        self.heads.insert((sel, shift), id);
        Ok(id)
    }

    /// `I a₁ … a_p` at `depth` (the parameters are the binders at levels
    /// `0 … p−1`), with the family's levels renumbered by `shift`.
    fn family_app(&mut self, p: u64, depth: u64, shift: u32) -> R<TermId> {
        self.prefix(Prefix::Family(shift), Selector::Item, shift, p, depth)
    }

    /// `rec a₁ … a_p M m₁ … m_c` at `depth` (binders at levels `0 … p+c`).
    fn rec_app(&mut self, n: u64, depth: u64, shift: u32) -> R<TermId> {
        self.prefix(Prefix::Rec, Selector::Rec, shift, n, depth)
    }

    fn prefix(&mut self, key: Prefix, sel: Selector, shift: u32, n: u64, depth: u64) -> R<TermId> {
        if let Some(&id) = self.prefixes.get(&(key, depth)) {
            self.fuel.charge(1)?;
            return Ok(id);
        }
        let h = self.head(sel, shift)?;
        let args = self.first_vars(n, depth)?;
        let id = self.apps(h, &args)?;
        self.prefixes.insert((key, depth), id);
        Ok(id)
    }
}

/// What the derivation produces, with the ids the admission checks need.
pub(crate) struct Derived {
    pub arena: Terms,
    pub ty: TermId,
    pub ctor_tys: Vec<TermId>,
    /// Per constructor, per field: the field's type `T_t` as a derived term
    /// (`A` copied, or `F_t`), at depth `p + t − 1`.
    pub field_tys: Vec<Vec<TermId>>,
    /// Per constructor: `I ā ē` at depth `p + n`.
    pub concl: Vec<TermId>,
}

/// Rule 3.3 items 1–3: the family's type, the fields' types and the
/// constructors' types, in the family's own level parameters.
pub(crate) fn derive_types(src: &Terms, fam: &Family, face: Digest, universes: u32, fuel: &mut Fuel) -> R<Derived> {
    let mut b = Builder::new(src, Terms::new(), universes, face, fuel);
    let p = fam.params.len() as u64;
    let mut tele = Vec::new();
    for (j, &t) in fam.params.iter().enumerate() {
        tele.push(b.same(t, j as u64, 0)?);
    }
    let params_only = tele.clone();
    for (j, &t) in fam.indices.iter().enumerate() {
        tele.push(b.same(t, add(p, j as u64)?, 0)?);
    }
    let sort = b.node(Node::Sort(fam.sort.clone()))?;
    let ty = b.pis(&tele, sort)?;

    let mut ctor_tys = Vec::new();
    let mut field_tys = Vec::new();
    let mut concl = Vec::new();
    for c in &fam.constructors {
        let mut doms = Vec::with_capacity(params_only.len() + c.fields.len());
        doms.extend_from_slice(&params_only);
        let mut fts = Vec::new();
        for (t0, f) in c.fields.iter().enumerate() {
            let base = add(p, t0 as u64)?;
            let ft = match f {
                Field::Ordinary(a) => b.same(*a, base, 0)?,
                Field::Recursive { binders, indices } => {
                    let k = binders.len() as u64;
                    let mut bs = Vec::new();
                    for (l0, bt) in binders.iter().enumerate() {
                        bs.push(b.same(*bt, add(base, l0 as u64)?, 0)?);
                    }
                    let dd = add(base, k)?;
                    let mut args = Vec::new();
                    for j in indices {
                        args.push(b.same(*j, dd, 0)?);
                    }
                    let ia = b.family_app(p, dd, 0)?;
                    let body = b.apps(ia, &args)?;
                    b.pis(&bs, body)?
                }
            };
            fts.push(ft);
            doms.push(ft);
        }
        let n = c.fields.len() as u64;
        let dd = add(p, n)?;
        let mut args = Vec::new();
        for e in &c.indices {
            args.push(b.same(*e, dd, 0)?);
        }
        let ia = b.family_app(p, dd, 0)?;
        let cl = b.apps(ia, &args)?;
        concl.push(cl);
        ctor_tys.push(b.pis(&doms, cl)?);
        field_tys.push(fts);
    }
    Ok(Derived {
        arena: b.out,
        ty,
        ctor_tys,
        field_tys,
        concl,
    })
}

/// Rules 3.7–3.9: the recursor's type and the ι templates, appended to the
/// arena. `large` decides the level renumbering.
pub(crate) fn derive_recursor(
    arena: Terms,
    src: &Terms,
    fam: &Family,
    face: Digest,
    universes: u32,
    large: bool,
    fuel: &mut Fuel,
) -> R<(Terms, TermId, Vec<TermId>)> {
    let s = large as u32;
    let mut b = Builder::new(src, arena, universes, face, fuel);
    let p = fam.params.len() as u64;
    let m = fam.indices.len() as u64;
    let nc = fam.constructors.len() as u64;
    let gap_from_p = |g: u64| move |l: u64| if l < p { l } else { l + g };

    // Parameters.
    let mut doms = Vec::new();
    for (j, &t) in fam.params.iter().enumerate() {
        doms.push(b.same(t, j as u64, s)?);
    }
    // Motive: Π (i₁:D₁) … (i_m:D_m) (x : I ā ī), Sort ℓ — at depth p.
    let mut mdoms = Vec::new();
    for (j, &t) in fam.indices.iter().enumerate() {
        mdoms.push(b.same(t, add(p, j as u64)?, s)?);
    }
    let dpm = add(p, m)?;
    let mut args = Vec::new();
    for q in 0..m {
        args.push(b.var_at(dpm, p + q)?);
    }
    let ia = b.family_app(p, dpm, s)?;
    mdoms.push(b.apps(ia, &args)?);
    let ell = if large { Level::Param(0) } else { Level::Zero };
    let msort = b.node(Node::Sort(ell))?;
    let motive = b.pis(&mdoms, msort)?;
    doms.push(motive);

    // Minor premises (rule 3.8).
    for (ci, c) in fam.constructors.iter().enumerate() {
        let ci = ci as u64;
        let base = add(add(p, 1)?, ci)?; // binders a, M, m_1 … m_ci
        let g = add(1, ci)?;
        let n = c.fields.len() as u64;
        let mut mds = Vec::new();
        // Fields, renamed past M and the earlier minors.
        for (t0, f) in c.fields.iter().enumerate() {
            let t0 = t0 as u64;
            let src_d = add(p, t0)?;
            let dst_d = add(base, t0)?;
            let map = gap_from_p(g);
            let ft = match f {
                Field::Ordinary(a) => b.copy(*a, &Ren { src: src_d, dst: dst_d, map: &map }, s)?,
                Field::Recursive { binders, indices } => {
                    let k = binders.len() as u64;
                    let mut bs = Vec::new();
                    for (l0, bt) in binders.iter().enumerate() {
                        let l0 = l0 as u64;
                        let r = Ren { src: add(src_d, l0)?, dst: add(dst_d, l0)?, map: &map };
                        bs.push(b.copy(*bt, &r, s)?);
                    }
                    let dd = add(dst_d, k)?;
                    let r = Ren { src: add(src_d, k)?, dst: dd, map: &map };
                    let mut args = Vec::new();
                    for j in indices {
                        args.push(b.copy(*j, &r, s)?);
                    }
                    let ia = b.family_app(p, dd, s)?;
                    let body = b.apps(ia, &args)?;
                    b.pis(&bs, body)?
                }
            };
            mds.push(ft);
        }
        // Inductive hypotheses, one per recursive field, in field order.
        let mut sidx = 0u64;
        for (r0, f) in c.fields.iter().enumerate() {
            let Field::Recursive { binders, indices } = f else { continue };
            let r0 = r0 as u64; // field r = r0 + 1 is at source level p + r0
            let hb = add(add(base, n)?, sidx)?; // the IH's own depth
            let k = binders.len() as u64;
            let src_fr = add(p, r0)?; // source depth before b₁
            let map = move |l: u64| {
                if l < p {
                    l
                } else if l < src_fr {
                    l + g
                } else {
                    hb + (l - src_fr)
                }
            };
            let mut bs = Vec::new();
            for (l0, bt) in binders.iter().enumerate() {
                let l0 = l0 as u64;
                let rn = Ren { src: add(src_fr, l0)?, dst: add(hb, l0)?, map: &map };
                bs.push(b.copy(*bt, &rn, s)?);
            }
            let dd = add(hb, k)?;
            let mut args = Vec::new();
            let rn = Ren { src: add(src_fr, k)?, dst: dd, map: &map };
            for j in indices {
                args.push(b.copy(*j, &rn, s)?);
            }
            // f_r b₁ … b_k
            let fr = b.var_at(dd, add(base, r0)?)?;
            let mut bv = Vec::new();
            for v in 0..k {
                bv.push(b.var_at(dd, add(hb, v)?)?);
            }
            let fapp = b.apps(fr, &bv)?;
            args.push(fapp);
            let mv = b.var_at(dd, p)?;
            let body = b.apps(mv, &args)?;
            mds.push(b.pis(&bs, body)?);
            sidx += 1;
        }
        // Conclusion: M ē (c ā f̄).
        let dd = add(add(base, n)?, sidx)?;
        let map = gap_from_p(g);
        let rn = Ren { src: add(p, n)?, dst: dd, map: &map };
        let mut args = Vec::new();
        for e in &c.indices {
            args.push(b.copy(*e, &rn, s)?);
        }
        let ch = b.head(Selector::Ctor(ci as u32), s)?;
        let mut cargs = b.first_vars(p, dd)?;
        for u in 0..n {
            cargs.push(b.var_at(dd, add(base, u)?)?);
        }
        let capp = b.apps(ch, &cargs)?;
        args.push(capp);
        let mv = b.var_at(dd, p)?;
        let concl = b.apps(mv, &args)?;
        doms.push(b.pis(&mds, concl)?);
    }

    // Indices, renamed past the motive and the minors.
    let gi = add(1, nc)?;
    for (j, &t) in fam.indices.iter().enumerate() {
        let j = j as u64;
        let map = gap_from_p(gi);
        let rn = Ren { src: add(p, j)?, dst: add(add(p, gi)?, j)?, map: &map };
        doms.push(b.copy(t, &rn, s)?);
    }
    // Major premise: I ā ī.
    let z = add(add(p, gi)?, m)?;
    let mut args = Vec::new();
    for q in 0..m {
        args.push(b.var_at(z, add(add(p, gi)?, q)?)?);
    }
    let ia = b.family_app(p, z, s)?;
    doms.push(b.apps(ia, &args)?);
    // M ī x
    let z1 = add(z, 1)?;
    let mut args = Vec::new();
    for q in 0..m {
        args.push(b.var_at(z1, add(add(p, gi)?, q)?)?);
    }
    args.push(b.var_at(z1, z)?);
    let mv = b.var_at(z1, p)?;
    let concl = b.apps(mv, &args)?;
    let rec_ty = b.pis(&doms, concl)?;

    // ι templates (rule 3.9), scope ā, M, m̄, f̄; levels are the recursor's.
    let mut iotas = Vec::new();
    for (ci, c) in fam.constructors.iter().enumerate() {
        let ci = ci as u64;
        let n = c.fields.len() as u64;
        let zf = add(add(p, gi)?, n)?; // depth of the template
        let fields0 = add(p, gi)?; // level of f₁
        let mut args = Vec::new();
        for u in 0..n {
            args.push(b.var_at(zf, add(fields0, u)?)?);
        }
        for (r0, f) in c.fields.iter().enumerate() {
            let Field::Recursive { binders, indices } = f else { continue };
            let r0 = r0 as u64;
            let k = binders.len() as u64;
            let src_fr = add(p, r0)?;
            let map = move |l: u64| {
                if l < p {
                    l
                } else if l < src_fr {
                    l + gi
                } else {
                    zf + (l - src_fr)
                }
            };
            let mut bs = Vec::new();
            for (l0, bt) in binders.iter().enumerate() {
                let l0 = l0 as u64;
                let rn = Ren { src: add(src_fr, l0)?, dst: add(zf, l0)?, map: &map };
                bs.push(b.copy(*bt, &rn, s)?);
            }
            let dd = add(zf, k)?;
            // rec.{params of the recursor} ā M m̄ j̄′ (t_r b̄)
            let rn = Ren { src: add(src_fr, k)?, dst: dd, map: &map };
            let mut rargs = Vec::new();
            for j in indices {
                rargs.push(b.copy(*j, &rn, s)?);
            }
            let fr = b.var_at(dd, add(fields0, r0)?)?;
            let mut bv = Vec::new();
            for v in 0..k {
                bv.push(b.var_at(dd, add(zf, v)?)?);
            }
            let fapp = b.apps(fr, &bv)?;
            rargs.push(fapp);
            let ra = b.rec_app(add(p, gi)?, dd, s)?; // rec ā M m̄
            let body = b.apps(ra, &rargs)?;
            args.push(b.lams(&bs, body)?);
        }
        let mc = b.var_at(zf, add(add(p, 1)?, ci)?)?;
        iotas.push(b.apps(mc, &args)?);
    }
    Ok((b.out, rec_ty, iotas))
}

/// One synthesised recursor type checked in the private environment (rule
/// 12.13 item 1's instrumentation, in the checker's own tests).
#[cfg(test)]
#[derive(Clone, Debug)]
pub(crate) struct RecursorCheck {
    pub face: Digest,
    /// `E⁺` held the family's generated constructors when the check ran.
    pub constructors_in_private_environment: bool,
    pub is_a_type: bool,
}

#[cfg(test)]
thread_local! {
    static RECURSOR_CHECKS: std::cell::RefCell<Vec<RecursorCheck>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(test)]
fn record_recursor_check(face: Digest, mx: &Machine, is_a_type: bool) {
    let constructors_in_private_environment = matches!(
        &mx.private,
        Some((f, Const::Family(info))) if *f == face && info.ctors.is_some()
    );
    RECURSOR_CHECKS.with(|c| {
        c.borrow_mut().push(RecursorCheck {
            face,
            constructors_in_private_environment,
            is_a_type,
        })
    });
}

/// The recursor checks recorded on this thread since the last call.
#[cfg(test)]
pub(crate) fn take_recursor_checks() -> Vec<RecursorCheck> {
    RECURSOR_CHECKS.with(|c| std::mem::take(&mut *c.borrow_mut()))
}

/// The nodes of `terms` reachable from `root`, in a fresh arena (same order,
/// so children still come first): what a hidden family publishes (rule 4.4).
fn reachable(terms: &Terms, root: TermId) -> (Terms, TermId) {
    let mut keep = vec![false; root.0 as usize + 1];
    keep[root.0 as usize] = true;
    // Children have smaller ids: one pass downwards marks everything reached.
    for i in (0..=root.0).rev() {
        if keep[i as usize] {
            for (c, _) in terms.get(TermId(i)).children() {
                keep[c.0 as usize] = true;
            }
        }
    }
    let mut out = Terms::new();
    let mut new_id: Vec<Option<TermId>> = vec![None; keep.len()];
    for (i, k) in keep.iter().enumerate() {
        if !*k {
            continue;
        }
        let m = |c: &TermId| new_id[c.0 as usize].expect("children are kept first");
        let node = match terms.get(TermId(i as u32)) {
            Node::Pi(a, b) => Node::Pi(m(a), m(b)),
            Node::Lam(a, b) => Node::Lam(m(a), m(b)),
            Node::App(a, b) => Node::App(m(a), m(b)),
            Node::Let(a, b, c) => Node::Let(m(a), m(b), m(c)),
            leaf => leaf.clone(),
        };
        new_id[i] = Some(out.push(node));
    }
    (out, new_id[root.0 as usize].expect("the root is kept"))
}

/// Admit a family's description (rule 3.4, in the order of rule 3.13). On
/// success, returns the family as citers see it: for a shown family with its
/// constructors and recursor, for a hidden one its type only (rule 4.4), in
/// an arena that holds nothing else.
pub(crate) fn admit_family(
    mx: &mut Machine,
    terms: &Rc<Terms>,
    fam: &Family,
    face: Digest,
    universes: u32,
) -> R<Rc<FamInfo>> {
    // `universes` ≤ 255 (the decoder's format bound), so the recursor's
    // `universes + 1` level parameters fit a reference (rule 8.20 item 2).
    let d = derive_types(terms, fam, face, universes, mx.fuel)?;
    let p = fam.params.len();
    let own = Scope::new(terms.clone(), None);

    // Step 2: the two telescopes are types.
    let mut cx = Ctx::default();
    for &t in &fam.params {
        mx.sort_of(&own, &cx, t)?;
        let v = mx.eval_in(&own, &cx, t)?;
        cx = cx.bind(v);
    }
    let params_cx = cx.clone();
    for &t in &fam.indices {
        mx.sort_of(&own, &cx, t)?;
        let v = mx.eval_in(&own, &cx, t)?;
        cx = cx.bind(v);
    }

    // E⁺ with the family's type only.
    let arena = Rc::new(d.arena);
    let stage = |arena: &Rc<Terms>, ty: TermId, ctors: Option<Vec<CtorInfo>>, rec: Option<RecInfo>| {
        Rc::new(FamInfo {
            universes,
            params: p,
            indices: fam.indices.len(),
            arena: arena.clone(),
            ty,
            ctors,
            rec,
        })
    };
    mx.private = Some((face, Const::Family(stage(&arena, d.ty, None, None))));
    let derived = Scope::new(arena.clone(), None);

    // Steps 3–5: fields, result indices, universes.
    let r = &fam.sort;
    let r_is_prop = level_is_always_zero(r, mx.fuel)?;
    let mut all_prop = Vec::new();
    for (ci, c) in fam.constructors.iter().enumerate() {
        let mut cx = params_cx.clone();
        let mut props = true;
        for (t0, f) in c.fields.iter().enumerate() {
            // The field's type T_t: `A` itself, or F_t (whose typing checks
            // each B_l is a type and each j_s : D_s[ā, j₁ … j_{s−1}]).
            let ft = d.field_tys[ci][t0];
            let lvl = match f {
                Field::Ordinary(a) => mx.sort_of(&own, &cx, *a)?,
                Field::Recursive { .. } => mx.sort_of(&derived, &cx, ft)?,
            };
            if !r_is_prop && !level_leq(&lvl, r, mx.fuel)? {
                return Err(Reason::Universe);
            }
            props &= level_is_always_zero(&lvl, mx.fuel)?;
            let v = mx.eval_in(&derived, &cx, ft)?;
            cx = cx.bind(v);
        }
        // e_s : D_s[ā, e₁ … e_{s−1}]: the typing of `I ā ē`.
        mx.infer(&derived, &cx, d.concl[ci])?;
        all_prop.push(props);
    }
    let nctors = fam.constructors.len();
    let large = !level_can_be_zero(r, mx.fuel)? || nctors == 0 || (nctors == 1 && all_prop[0]);

    // The recursor and the ι templates; then the constructors in E⁺.
    mx.private = None;
    drop(derived);
    let arena_terms = Rc::try_unwrap(arena).unwrap_or_else(|a| (*a).clone());
    let (arena_terms, rec_ty, iotas) =
        derive_recursor(arena_terms, terms, fam, face, universes, large, mx.fuel)?;
    let arena = Rc::new(arena_terms);
    let ctors: Vec<CtorInfo> = fam
        .constructors
        .iter()
        .enumerate()
        .map(|(ci, c)| CtorInfo {
            ty: d.ctor_tys[ci],
            fields: c.fields.len(),
            iota: iotas[ci],
        })
        .collect();
    mx.private = Some((face, Const::Family(stage(&arena, d.ty, Some(ctors.clone()), None))));

    // Step 6: the synthesised recursor type is a type (shown and hidden alike).
    let derived = Scope::new(arena.clone(), None);
    let checked = mx.sort_of(&derived, &Ctx::default(), rec_ty);
    #[cfg(test)]
    record_recursor_check(face, mx, checked.is_ok());
    checked?;
    mx.private = None;

    let rec = RecInfo { ty: rec_ty, large };
    Ok(match fam.visibility {
        crate::item::Visibility::Shown => stage(&arena, d.ty, Some(ctors), Some(rec)),
        crate::item::Visibility::Hidden => {
            // Only the family's type, which the public part alone decides:
            // two descriptions under one face publish the same arena.
            let (public, ty) = reachable(&arena, d.ty);
            stage(&Rc::new(public), ty, None, None)
        }
    })
}
