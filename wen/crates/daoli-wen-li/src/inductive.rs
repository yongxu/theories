//! Inductive admission, recursor types and ι-reduction.
//!
//! The recursor type and the inductive hypotheses of ι are *telescopes*: a
//! closure ([`Tel`]) that, given the arguments bound so far, computes the next
//! binder's domain (or the final type) from the arity and constructor types
//! instantiated with those very arguments. Nothing is shifted.
//!
//! Recursor argument order (Lean 4):
//! `params · motive · minors (one per constructor) · indices · major`, then
//! `motive indices major`. A minor for constructor `c` is
//! `Π fields, Π (ih for each recursive field), motive ret_indices (c params fields)`.

use alloc::collections::BTreeSet;
use alloc::rc::Rc;
use alloc::vec::Vec;

use daoli_wen_ti::{Body, Local, Node};

use crate::check::Ctx;
use crate::level::{level_can_be_zero, level_is_always_zero, level_leq, Level};
use crate::nbe::{fresh, ident, Clo, Edge, Env, Head, Key, Li, Scope, Seg, Spine, Val, R};
use crate::xing::Xing;
use crate::LiError;

#[derive(Debug)]
pub(crate) struct IndInfo {
    pub key: Key,
    pub univ: usize,
    pub params: usize,
    pub indices: usize,
    pub arity: Local,
    pub ctor_tys: Vec<Local>,
    pub ctors: Vec<CtorInfo>,
    /// May eliminate into any `Sort u` (else only into `Prop`).
    pub large: bool,
}

#[derive(Debug)]
pub(crate) struct CtorInfo {
    pub fields: usize,
    /// Recursive fields: (field index, number of Π binders before `SelfInd`).
    pub rec: Vec<(usize, usize)>,
}

/// An inductive at concrete recursor levels.
#[derive(Debug)]
pub(crate) struct IndInst {
    pub info: Rc<IndInfo>,
    pub ind_lvls: Rc<[Level]>,
    pub rec_lvls: Rc<[Level]>,
    pub motive: Level,
}

#[derive(Debug)]
pub(crate) struct Tel {
    pub inst: Rc<IndInst>,
    pub kind: TelKind,
    pub args: Vec<Val>,
}

#[derive(Clone, Debug)]
pub(crate) enum TelKind {
    /// The recursor's type.
    Rec,
    /// `Π indices, I params indices → Sort motive`.
    Motive { params: Vec<Val> },
    /// The minor premise of constructor `ctor`.
    Minor { params: Vec<Val>, motive: Val, ctor: usize },
    /// The type of an inductive hypothesis for field `f : fty` (`k` inner binders).
    Ih { motive: Val, fty: Val, f: Val, k: usize },
    /// The value of that hypothesis in ι: `λ b, rec prefix t_indices (f b)`.
    IhFn { prefix: Vec<Val>, fty: Val, f: Val, k: usize },
}

impl<'a, 'f> Li<'a, 'f> {
    /// The admitted shape of a `Shown` inductive item (analysed once, then cached).
    pub fn ind_info(&mut self, key: Key) -> R<Rc<IndInfo>> {
        // A hidden body is never looked into, so it exposes no constructor or recursor.
        let b = match self.meta(key)?.body {
            Body::Shown(b) => b,
            Body::Hidden(_) => return Err(LiError::HiddenInductive),
            Body::Posited => return Err(LiError::NotAnInductive),
        };
        if !matches!(self.node_ref(key.seg, b)?, Xing::Ind { .. }) {
            return Err(LiError::NotAnInductive);
        }
        if let Some(i) = self.inds.get(&key) {
            return Ok(i.clone());
        }
        if key.seg == Seg::Cand {
            // Candidate inductives are admitted in item order, before any use.
            return Err(LiError::NotAnInductive);
        }
        Ok(self.admit_ind(key, b, false)?.0)
    }

    pub fn ind_inst(&self, info: Rc<IndInfo>, rec_lvls: Rc<[Level]>) -> R<Rc<IndInst>> {
        let want = info.univ + info.large as usize;
        if rec_lvls.len() != want {
            return Err(LiError::LevelArity { expected: want, found: rec_lvls.len() });
        }
        let (motive, ind_lvls) = if info.large {
            (rec_lvls[0].clone(), Rc::from(&rec_lvls[1..]))
        } else {
            (Level::Zero, rec_lvls.clone())
        };
        Ok(Rc::new(IndInst { info, ind_lvls, rec_lvls, motive }))
    }

    /// Admit the `Ind` node `node`, the body of item `key`. Returns its shape and
    /// arity. With `check_rec`, the synthesized recursor type is read back and
    /// checked to be a type.
    pub fn admit_ind(&mut self, key: Key, node: Local, check_rec: bool) -> R<(Rc<IndInfo>, Val)> {
        let Xing::Ind { num_params, arity, ctor_tys, .. } = self.node(key.seg, node)? else {
            return Err(LiError::NotAnInductive);
        };
        let univ = self.meta(key)?.univ_params as usize;
        let cx0 = Ctx::new(Scope::new(key.seg, None, None));
        self.sort_of(&cx0, arity)?;
        let av = self.eval_in(&cx0, arity)?;

        // Arity: Π params, Π indices, Sort rl.
        let (mut t, mut n) = (av.clone(), 0u32);
        let rl = loop {
            match self.whnf(t)? {
                Val::Pi(_, c) => {
                    t = self.inst(&c, fresh(n))?;
                    n += 1;
                }
                Val::Sort(l) => break l,
                _ => return Err(LiError::BadArity),
            }
        };
        let p = num_params as usize;
        let m = (n as usize).checked_sub(p).ok_or(LiError::BadArity)?;
        let always_prop = level_is_always_zero(&rl, self.fuel)?;
        let can_prop = level_can_be_zero(&rl, self.fuel)?;

        let mut cx1 = Ctx::new(Scope::new(key.seg, None, Some(key)));
        cx1.self_ty = Some(av.clone());
        let mut ctors = Vec::new();
        let mut all_prop_fields = Vec::new();
        for (ci, &ct) in ctor_tys.iter().enumerate() {
            self.sort_of(&cx1, ct)?;
            let (info, props) = self.admit_ctor(key, &cx1, ct, &av, (p, m), &rl, always_prop, ci)?;
            ctors.push(info);
            all_prop_fields.push(props);
        }
        let large = !can_prop || ctors.is_empty() || (ctors.len() == 1 && all_prop_fields[0]);
        let info = Rc::new(IndInfo {
            key,
            univ,
            params: p,
            indices: m,
            arity,
            ctor_tys: ctor_tys.to_vec(),
            ctors,
            large,
        });
        self.inds.insert(key, info.clone());

        if check_rec {
            let inst = self.ind_inst(info.clone(), ident(univ + large as usize))?;
            let rt = self.rec_type(inst)?;
            let q = self.quote(0, &rt)?;
            self.sort_of(&Ctx::new(Scope::new(Seg::Scratch, None, None)), q)?;
        }
        Ok((info, av))
    }

    /// One constructor: a literal Π-telescope over the declared parameters and
    /// the fields, ending in `SelfInd params indices`. Returns its shape and
    /// whether every field is a proposition.
    #[allow(clippy::too_many_arguments)]
    fn admit_ctor(
        &mut self,
        key: Key,
        cx: &Ctx,
        ct: Local,
        av: &Val,
        (p, m): (usize, usize),
        rl: &Level,
        always_prop: bool,
        ctor: usize,
    ) -> R<(CtorInfo, bool)> {
        let mut cx = cx.clone();
        let (mut node, mut at) = (ct, av.clone());
        let mut params = Vec::with_capacity(p);
        for param in 0..p {
            let Xing::Pi { dom, cod } = self.node(key.seg, node)? else {
                return Err(LiError::BadCtor { ctor });
            };
            // Read literally: a parameter's domain may not name the family, even
            // where evaluation would erase it.
            if self.mentions_self(key, dom)? {
                return Err(LiError::CtorParamMismatch { ctor, param });
            }
            let dv = self.eval_in(&cx, dom)?;
            let Val::Pi(ad, ac) = self.whnf(at)? else {
                return Err(LiError::BadArity);
            };
            if !self.conv(cx.depth, dv.clone(), (*ad).clone())? {
                return Err(LiError::CtorParamMismatch { ctor, param });
            }
            let x = fresh(cx.depth);
            at = self.inst(&ac, x.clone())?;
            params.push(x);
            cx = cx.bind(dv);
            node = cod;
        }
        let (mut fields, mut rec, mut non_prop_fields) = (0usize, Vec::new(), Vec::new());
        while let Xing::Pi { dom, cod } = self.node(key.seg, node)? {
            let fl = self.sort_of(&cx, dom)?;
            if !always_prop && !level_leq(&fl, rl, self.fuel)? {
                return Err(LiError::CtorUniverse { ctor, field: fields });
            }
            if !level_is_always_zero(&fl, self.fuel)? {
                non_prop_fields.push(fields);
            }
            let dv = self.eval_in(&cx, dom)?;
            let pos = (ctor, fields);
            if let Some(k) = self.positivity(key, &cx, dom, &params, p + m, pos)? {
                rec.push((fields, k));
            }
            cx = cx.bind(dv);
            node = cod;
            fields += 1;
        }
        // The final codomain, read literally: `SelfInd params indices`, the
        // family nowhere in the arguments.
        let Some(args) = self.self_app(key, node, p + m)? else {
            return Err(LiError::BadCtorReturn);
        };
        if !self.literal_params(key, &args[..p], cx.depth)? {
            return Err(LiError::BadCtorReturn);
        }
        // Lean-4-aligned subsingleton large elimination: a non-Prop field is
        // harmless when it appears literally as a return index variable (e.g.
        // `x` in `Acc.intro : (x : A) → ... → Acc r x`). Unindexed non-Prop
        // fields (e.g. `Exists.intro`'s witness) still block large elimination.
        let ret_indices = &args[p..];
        let mut subsingleton_ok = true;
        for f_idx in non_prop_fields {
            let want = (fields - 1 - f_idx) as u32;
            let mut determined = false;
            for &idx_arg in ret_indices {
                if matches!(self.node(key.seg, idx_arg)?, Xing::Var(v) if u32::from(v) == want) {
                    determined = true;
                    break;
                }
            }
            if !determined {
                subsingleton_ok = false;
                break;
            }
        }
        Ok((CtorInfo { fields, rec }, subsingleton_ok))
    }

    /// SPEC-0 rule 3.12 丁: at a self-reference, the parameter arguments are exactly the
    /// constructor's parameter variables in order, compared as written (not up to
    /// conversion). At binder depth `depth` (the parameters bound at depths `0 .. p`),
    /// parameter `i` is the de Bruijn index `depth - 1 - i`. `SelfInd` carries no level
    /// arguments, so its levels are the family's own by construction.
    fn literal_params(&mut self, key: Key, args: &[Local], depth: u32) -> R<bool> {
        for (i, &a) in args.iter().enumerate() {
            let want = depth.checked_sub(1 + i as u32);
            match self.node(key.seg, a)? {
                Xing::Var(j) if Some(u32::from(j)) == want => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Strict positivity of a field type, read as written (no reduction):
    /// `Some(k)` for a recursive field whose literal telescope is
    /// `Π (b₁ … b_k), SelfInd params indices` (the parameters literally the
    /// constructor's parameter variables, see [`Self::literal_params`]); `None` for a
    /// field in which `SelfInd` does not occur at all. Any other occurrence of the
    /// family — in a binder domain, in an argument, inside a redex or under a
    /// `let` that evaluation would erase — is a refusal.
    fn positivity(
        &mut self,
        key: Key,
        cx: &Ctx,
        mut node: Local,
        params: &[Val],
        n_args: usize,
        (ctor, field): (usize, usize),
    ) -> R<Option<usize>> {
        // A field that never names the family is not recursive; decide that
        // before evaluating any inner binder domain.
        if !self.mentions_self(key, node)? {
            return Ok(None);
        }
        let bad = LiError::NonPositive { ctor, field };
        let mut cx = cx.clone();
        let mut k = 0;
        // The family occurs somewhere; no domain may hold it, so it is in the
        // final codomain of the literal telescope.
        while let Xing::Pi { dom, cod } = self.node(key.seg, node)? {
            if self.mentions_self(key, dom)? {
                return Err(bad);
            }
            let dv = self.eval_in(&cx, dom)?;
            cx = cx.bind(dv);
            node = cod;
            k += 1;
        }
        let Some(args) = self.self_app(key, node, n_args)? else {
            return Err(bad);
        };
        if !self.literal_params(key, &args[..params.len()], cx.depth)? {
            return Err(bad);
        }
        Ok(Some(k))
    }

    /// `node` is literally `SelfInd a₁ … a_n` with `SelfInd` in no `aᵢ`: its arguments.
    fn self_app(&mut self, key: Key, mut node: Local, n: usize) -> R<Option<Vec<Local>>> {
        let mut args = Vec::new();
        while let Xing::App { fun, arg } = self.node(key.seg, node)? {
            args.push(arg);
            node = fun;
        }
        if !matches!(self.node(key.seg, node)?, Xing::SelfInd) || args.len() != n {
            return Ok(None);
        }
        args.reverse();
        for &a in &args {
            if self.mentions_self(key, a)? {
                return Ok(None);
            }
        }
        Ok(Some(args))
    }

    /// Does `SelfInd` occur in the syntax under `node` (of item `key`'s segment)?
    /// Nodes are shared, so each is visited once.
    fn mentions_self(&mut self, key: Key, node: Local) -> R<bool> {
        let mut seen = BTreeSet::new();
        let mut todo = alloc::vec![node];
        while let Some(l) = todo.pop() {
            if !seen.insert(l.0) {
                continue;
            }
            self.tick()?;
            let x = self.node(key.seg, l)?;
            if matches!(x, Xing::SelfInd) {
                return Ok(true);
            }
            x.visit_locals(&mut |c| todo.push(c));
        }
        Ok(false)
    }

    // ------------------------------------------------------------ telescopes

    /// The type of constructor `c` at the inductive's levels `lvls`.
    pub fn ctor_type(&mut self, info: &IndInfo, c: usize, lvls: Rc<[Level]>) -> R<Val> {
        let sc = Scope::new(info.key.seg, Some(lvls), Some(info.key));
        self.eval(&sc, &Env::default(), info.ctor_tys[c])
    }

    pub fn rec_type(&mut self, inst: Rc<IndInst>) -> R<Val> {
        self.tel(inst, TelKind::Rec, Vec::new())
    }

    fn peel(&mut self, mut t: Val, args: &[Val]) -> R<Val> {
        for a in args {
            let Val::Pi(_, c) = self.whnf(t)? else {
                return Err(LiError::NotAFunction);
            };
            t = self.inst(&c, a.clone())?;
        }
        Ok(t)
    }

    fn pi_dom(&mut self, t: Val) -> R<Val> {
        match self.whnf(t)? {
            Val::Pi(d, _) => Ok((*d).clone()),
            _ => Err(LiError::NotAFunction),
        }
    }

    /// Domain of the arity binder after `params` and `idx`.
    fn arity_dom(&mut self, inst: &IndInst, params: &[Val], idx: &[Val]) -> R<Val> {
        let sc = Scope::new(inst.info.key.seg, Some(inst.ind_lvls.clone()), None);
        let a = self.eval(&sc, &Env::default(), inst.info.arity)?;
        let a = self.peel(a, params)?;
        let a = self.peel(a, idx)?;
        self.pi_dom(a)
    }

    /// Constructor `c`'s type after `params` and `fields`.
    fn ctor_after(&mut self, inst: &IndInst, c: usize, params: &[Val], fields: &[Val]) -> R<Val> {
        let t = self.ctor_type(&inst.info, c, inst.ind_lvls.clone())?;
        let t = self.peel(t, params)?;
        self.peel(t, fields)
    }

    /// `t ≡ I params indices` ↦ `indices`.
    fn ret_indices(&mut self, inst: &IndInst, t: Val) -> R<Vec<Val>> {
        let info = &inst.info;
        match self.whnf(t)? {
            Val::Neu(Head::Const(k, _), a) if k == info.key && a.len() == info.params + info.indices => {
                Ok(a.to_vec().split_off(info.params))
            }
            _ => Err(LiError::BadCtorReturn),
        }
    }

    fn ind_app(inst: &IndInst, params: &[Val], idx: &[Val]) -> Val {
        let a = Spine::from_vals(params.iter().chain(idx).cloned());
        Val::Neu(Head::Const(inst.info.key, inst.ind_lvls.clone()), a)
    }

    /// The next binder of telescope `kind` after `args`, or its final type/value.
    pub fn tel(&mut self, inst: Rc<IndInst>, kind: TelKind, args: Vec<Val>) -> R<Val> {
        self.tick()?;
        let info = inst.info.clone();
        let (p, c, m, n) = (info.params, info.ctors.len(), info.indices, args.len());
        let dom = match &kind {
            TelKind::Rec => {
                let i0 = p + 1 + c;
                if n < p {
                    self.arity_dom(&inst, &args, &[])?
                } else if n == p {
                    self.tel(inst.clone(), TelKind::Motive { params: args.clone() }, Vec::new())?
                } else if n < i0 {
                    let kind = TelKind::Minor {
                        params: args[..p].to_vec(),
                        motive: args[p].clone(),
                        ctor: n - p - 1,
                    };
                    self.tel(inst.clone(), kind, Vec::new())?
                } else if n < i0 + m {
                    self.arity_dom(&inst, &args[..p], &args[i0..])?
                } else if n == i0 + m {
                    Self::ind_app(&inst, &args[..p], &args[i0..])
                } else {
                    return self.apply_all(args[p].clone(), &args[i0..]);
                }
            }
            TelKind::Motive { params } => {
                if n < m {
                    self.arity_dom(&inst, params, &args)?
                } else if n == m {
                    Self::ind_app(&inst, params, &args)
                } else {
                    return Ok(Val::Sort(inst.motive.clone()));
                }
            }
            TelKind::Minor { params, motive, ctor } => {
                let ci = &info.ctors[*ctor];
                let (f, r) = (ci.fields, ci.rec.len());
                if n < f {
                    let t = self.ctor_after(&inst, *ctor, params, &args)?;
                    self.pi_dom(t)?
                } else if n < f + r {
                    let (j, k) = ci.rec[n - f];
                    let t = self.ctor_after(&inst, *ctor, params, &args[..j])?;
                    let fty = self.pi_dom(t)?;
                    let ih = TelKind::Ih { motive: motive.clone(), fty, f: args[j].clone(), k };
                    self.tel(inst.clone(), ih, Vec::new())?
                } else {
                    let t = self.ctor_after(&inst, *ctor, params, &args[..f])?;
                    let idx = self.ret_indices(&inst, t)?;
                    let ca = Spine::from_vals(params.iter().chain(&args[..f]).cloned());
                    let target = Val::Neu(Head::Ctor(info.key, *ctor as u16, inst.ind_lvls.clone()), ca);
                    let r = self.apply_all(motive.clone(), &idx)?;
                    return self.apply(r, target);
                }
            }
            TelKind::Ih { fty, k, .. } | TelKind::IhFn { fty, k, .. } => {
                let t = self.peel(fty.clone(), &args)?;
                if n < *k {
                    self.pi_dom(t)?
                } else {
                    let idx = self.ret_indices(&inst, t)?;
                    return match &kind {
                        TelKind::Ih { motive, f, .. } => {
                            let fa = self.apply_all(f.clone(), &args)?;
                            let r = self.apply_all(motive.clone(), &idx)?;
                            self.apply(r, fa)
                        }
                        TelKind::IhFn { prefix, f, .. } => {
                            let fa = self.apply_all(f.clone(), &args)?;
                            let sp = Spine::from_vals(prefix.iter().cloned().chain(idx).chain([fa]));
                            Ok(Val::Neu(Head::Rec(info.key, inst.rec_lvls.clone()), sp))
                        }
                        _ => Err(LiError::NotAFunction),
                    };
                }
            }
        };
        let lam = matches!(kind, TelKind::IhFn { .. });
        let clo = Clo::Tel(Edge::new(Tel { inst, kind, args }));
        Ok(if lam { Val::Lam(Edge::new(dom), clo) } else { Val::Pi(Edge::new(dom), clo) })
    }

    /// ι: `rec params motive minors indices (c params fields) extra…` ↦
    /// `minor_c fields ihs extra…`.
    pub fn iota(&mut self, key: Key, rl: &Rc<[Level]>, sp: &[Val]) -> R<Option<Val>> {
        let info = self.ind_info(key)?;
        let (p, c, m) = (info.params, info.ctors.len(), info.indices);
        let major = p + 1 + c + m;
        if sp.len() <= major {
            return Ok(None);
        }
        let Val::Neu(Head::Ctor(k, ci, _), cargs) = self.whnf(sp[major].clone())? else {
            return Ok(None);
        };
        let cargs = cargs.to_vec();
        let Some(ct) = info.ctors.get(ci as usize) else {
            return Ok(None);
        };
        if k != key || cargs.len() != p + ct.fields {
            return Ok(None);
        }
        let inst = self.ind_inst(info.clone(), rl.clone())?;
        let (params, fields) = (&sp[..p], &cargs[p..]);
        let mut r = self.apply_all(sp[p + 1 + ci as usize].clone(), fields)?;
        for &(j, k) in &ct.rec {
            let t = self.ctor_after(&inst, ci as usize, params, &fields[..j])?;
            let fty = self.pi_dom(t)?;
            let kind = TelKind::IhFn { prefix: sp[..p + 1 + c].to_vec(), fty, f: fields[j].clone(), k };
            let ih = self.tel(inst.clone(), kind, Vec::new())?;
            r = self.apply(r, ih)?;
        }
        Ok(Some(self.apply_all(r, &sp[major + 1..])?))
    }
}
