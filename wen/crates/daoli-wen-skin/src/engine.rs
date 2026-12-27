//! A small *trusting* type inferencer over [`Tm`], used only where the surface
//! needs a type to be written down (`析` names no recursor, motive level,
//! parameters or minor-premise domains). It never decides admission: the law
//! re-checks everything the skin builds. Reduction is `β ζ δ ι` (δ only on
//! `Shown` non-inductive items, as in the law), with a step budget and a depth
//! bound so ill-typed input cannot loop or overflow the stack.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::level::{level_can_be_zero, level_is_always_zero};
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, FaceId, Fuel, Reach, StoreView};

use crate::tm::{
    app, apps, copy_level, decode, deeper, inst, inst_univ, mk, shift, spine, tick, DNode, GRef, IndNode, Nodes, Tm, R, T,
};
use crate::STEP_BUDGET;

/// What the skin knows about an item.
#[derive(Debug)]
pub(crate) struct ItemSem {
    pub univ: usize,
    pub sig: T,
    pub body: SemBody,
}

#[derive(Debug)]
pub(crate) enum SemBody {
    /// A `Shown` definition: δ unfolds it.
    Def(T),
    /// Hidden, posited, or an inductive whose shape is not (yet) known.
    Opaque,
    Ind(Rc<IndSem>),
}

#[derive(Debug)]
pub(crate) struct IndSem {
    pub univ: usize,
    pub params: usize,
    pub indices: usize,
    /// Closed `Π params, Π fields, SelfInd params indices`.
    pub ctor_tys: Vec<T>,
    pub ctors: Vec<CtorSem>,
    /// May eliminate into any sort (the recursor then takes a motive level first).
    pub large: bool,
}

#[derive(Debug)]
pub(crate) struct CtorSem {
    pub fields: usize,
    /// Recursive fields: (field index, binders before the inductive).
    pub rec: Vec<(usize, usize)>,
}

impl IndSem {
    pub fn rec_levels(&self) -> usize {
        self.univ + self.large as usize
    }
}

/// One variable in scope: its type and, for a `let`, its value (both relative
/// to the context before it).
#[derive(Clone, Debug)]
pub(crate) struct Entry {
    pub ty: T,
    pub val: Option<T>,
}

pub(crate) struct Sem<'v> {
    view: StoreView<'v, Xing>,
    pub locals: Vec<Rc<ItemSem>>,
    ext: BTreeMap<(FaceId, u16), Rc<ItemSem>>,
    decoded: BTreeMap<FaceId, Rc<Nodes>>,
    steps: u64,
}

fn big_fuel() -> Fuel {
    Fuel::new(1 << 24)
}

impl<'v> Sem<'v> {
    pub fn new(view: StoreView<'v, Xing>) -> Self {
        Sem { view, locals: Vec::new(), ext: BTreeMap::new(), decoded: BTreeMap::new(), steps: 0 }
    }

    pub fn tick(&mut self) -> R<()> {
        tick(&mut self.steps)
    }

    /// The step budget, for term walks (`shift`, `inst`, …) done outside `Sem`.
    pub fn steps(&mut self) -> &mut u64 {
        &mut self.steps
    }

    /// Whether the step budget is spent (every later step fails too).
    pub fn exhausted(&self) -> bool {
        self.steps > STEP_BUDGET
    }

    // ------------------------------------------------------------ items

    pub fn item(&mut self, g: GRef) -> R<Rc<ItemSem>> {
        match g {
            GRef::Local(i) => self
                .locals
                .get(i as usize)
                .cloned()
                .ok_or_else(|| format!("item {} is not declared before its use", i)),
            GRef::Ext(face, i) => {
                if let Some(s) = self.ext.get(&(face, i)) {
                    return Ok(s.clone());
                }
                self.load_ext(face, i)
            }
        }
    }

    fn load_ext(&mut self, face: FaceId, i: u16) -> R<Rc<ItemSem>> {
        let zi = self.view.get(face).ok_or_else(|| String::from("cited unit is not in the store"))?;
        let meta = *zi.items().get(i as usize).ok_or_else(|| String::from("cited item out of range"))?;
        if meta.reach != Reach::Out {
            return Err(String::from("an `In` item of another unit cannot be cited"));
        }
        let nodes = match self.decoded.get(&face) {
            Some(d) => d.clone(),
            None => {
                let d = Rc::new(decode(&zi.nodes()[..zi.face_len()], zi.imports(), Some(face))?);
                self.decoded.insert(face, d.clone());
                d
            }
        };
        let node = |l: daoli_wen_ti::Local| {
            nodes.0.get(l.0 as usize).cloned().ok_or_else(|| String::from("face node out of range"))
        };
        let univ = meta.univ_params as usize;
        let sig = node(meta.sig)?.term()?.clone();
        let g = GRef::Ext(face, i);
        let sem = match meta.body {
            Body::Shown(b) => match node(b)? {
                DNode::T(t) => Rc::new(ItemSem { univ, sig, body: SemBody::Def(t) }),
                DNode::Ind(ind) => {
                    self.ext.insert((face, i), Rc::new(ItemSem { univ, sig: sig.clone(), body: SemBody::Opaque }));
                    let is = self.ind_sem(g, univ, &ind)?;
                    Rc::new(ItemSem { univ, sig, body: SemBody::Ind(Rc::new(is)) })
                }
            },
            Body::Hidden(_) | Body::Posited => Rc::new(ItemSem { univ, sig, body: SemBody::Opaque }),
        };
        self.ext.insert((face, i), sem.clone());
        Ok(sem)
    }

    pub fn ind(&mut self, g: GRef) -> R<Rc<IndSem>> {
        match &self.item(g)?.body {
            SemBody::Ind(i) => Ok(i.clone()),
            _ => Err(String::from("not a visible inductive type")),
        }
    }

    /// Analyse an inductive the way the law admits it (shape, recursive fields,
    /// large elimination). The item must already resolve (opaquely) to its arity.
    pub fn ind_sem(&mut self, g: GRef, univ: usize, ind: &IndNode) -> R<IndSem> {
        let ident: Vec<Level> = (0..univ).map(|i| Level::Param(i as u16)).collect();
        let p = ind.num_params as usize;
        let mut ctx: Vec<Entry> = Vec::new();
        let mut t = ind.arity.clone();
        let rl = loop {
            let w = self.whnf(&ctx, &t)?;
            match &*w {
                Tm::Pi(a, b) => {
                    ctx.push(Entry { ty: a.clone(), val: None });
                    t = b.clone();
                }
                Tm::Sort(l) => break l.clone(),
                _ => return Err(String::from("an inductive's arity must end in a sort")),
            }
        };
        let indices = ctx.len().checked_sub(p).ok_or_else(|| String::from("more parameters than arity binders"))?;
        let mut fuel = big_fuel();
        let can_prop = level_can_be_zero(&rl, &mut fuel).map_err(|e| format!("{:?}", e))?;
        let mut ctors = Vec::new();
        let mut all_prop = Vec::new();
        for ct in &ind.ctor_tys {
            let mut ct = inst_univ(ct, &ident, Some(g), 0, &mut self.steps)?;
            let mut ctx: Vec<Entry> = Vec::new();
            for _ in 0..p {
                let Tm::Pi(a, b) = &*ct else {
                    return Err(String::from("a constructor must bind the declared parameters"));
                };
                ctx.push(Entry { ty: a.clone(), val: None });
                let b = b.clone();
                ct = b;
            }
            let (mut fields, mut rec, mut non_prop_fields) = (0usize, Vec::new(), Vec::new());
            while let Tm::Pi(a, b) = &*ct {
                let l = self.sort_of(&mut ctx, a)?;
                if !level_is_always_zero(&l, &mut fuel).map_err(|e| format!("{:?}", e))? {
                    non_prop_fields.push(fields);
                }
                if let Some(k) = self.recursive_field(&mut ctx, a, g)? {
                    rec.push((fields, k));
                }
                ctx.push(Entry { ty: a.clone(), val: None });
                fields += 1;
                let b = b.clone();
                ct = b;
            }
            let (_, ret_args) = spine(&ct);
            let ret_indices = if ret_args.len() >= p { &ret_args[p..] } else { &[] };
            let subsingleton_ok = non_prop_fields.iter().all(|&f_idx| {
                let want = (fields - 1 - f_idx) as u32;
                ret_indices.iter().any(|arg| matches!(&**arg, Tm::Var(v) if *v == want))
            });
            ctors.push(CtorSem { fields, rec });
            all_prop.push(subsingleton_ok);
        }
        let large = !can_prop || ctors.is_empty() || (ctors.len() == 1 && all_prop[0]);
        let ctor_tys = ind.ctor_tys.clone();
        Ok(IndSem { univ, params: p, indices, ctor_tys, ctors, large })
    }

    /// `Some(k)` when the field type is `Π (b₁ … b_k), I …`.
    fn recursive_field(&mut self, ctx: &mut Vec<Entry>, ty: &T, g: GRef) -> R<Option<usize>> {
        let base = ctx.len();
        let mut t = ty.clone();
        let mut k = 0;
        let r = loop {
            let w = self.whnf(ctx, &t)?;
            if let Tm::Pi(a, b) = &*w {
                ctx.push(Entry { ty: a.clone(), val: None });
                t = b.clone();
                k += 1;
                continue;
            }
            let (h, _) = spine(&w);
            break match &*h {
                Tm::Const(h, _) if *h == g => Some(k),
                _ => None,
            };
        };
        ctx.truncate(base);
        Ok(r)
    }

    // ------------------------------------------------------------ types of heads

    pub fn const_type(&mut self, g: GRef, ls: &[Level]) -> R<T> {
        let s = self.item(g)?;
        if ls.len() != s.univ {
            return Err(format!("expected {} universe level(s), found {}", s.univ, ls.len()));
        }
        inst_univ(&s.sig, ls, None, 0, &mut self.steps)
    }

    pub fn ctor_type(&mut self, g: GRef, c: u16, ls: &[Level]) -> R<T> {
        let ind = self.ind(g)?;
        if ls.len() != ind.univ {
            return Err(format!("expected {} universe level(s), found {}", ind.univ, ls.len()));
        }
        let ct = ind.ctor_tys.get(c as usize).ok_or_else(|| String::from("constructor out of range"))?;
        inst_univ(ct, ls, Some(g), 0, &mut self.steps)
    }

    fn unfold(&mut self, g: GRef, ls: &[Level]) -> R<Option<T>> {
        let s = self.item(g)?;
        match &s.body {
            SemBody::Def(b) => Ok(Some(inst_univ(b, ls, None, 0, &mut self.steps)?)),
            _ => Ok(None),
        }
    }

    // ------------------------------------------------------------ reduction

    /// Weak-head normal form under `ctx` (β, ζ, δ on shown items, ι).
    pub fn whnf(&mut self, ctx: &[Entry], t: &T) -> R<T> {
        let mut cur = t.clone();
        loop {
            self.tick()?;
            let (h, args) = spine(&cur);
            let next = match &*h {
                Tm::Lam(_, b) if !args.is_empty() => Some(apps(inst(b, &args[0], &mut self.steps)?, &args[1..])),
                Tm::Let(_, v, b) => Some(apps(inst(b, v, &mut self.steps)?, &args)),
                Tm::Var(i) => {
                    let i = *i as usize;
                    match ctx.len().checked_sub(i + 1).and_then(|k| ctx[k].val.clone()) {
                        Some(v) => Some(apps(shift(&v, i as u32 + 1, 0, 0, &mut self.steps)?, &args)),
                        None => None,
                    }
                }
                Tm::Const(g, ls) => self.unfold(*g, ls)?.map(|b| apps(b, &args)),
                Tm::Rec(g, ls) => self.iota(ctx, *g, ls, &args)?,
                _ => None,
            };
            match next {
                Some(n) => cur = n,
                None => return Ok(cur),
            }
        }
    }

    /// Instantiate the constructor type `ct` (already at the inductive's levels)
    /// with `args`, peeling one Π per argument.
    fn peel(&mut self, ctx: &[Entry], mut ct: T, args: &[T]) -> R<T> {
        for a in args {
            let w = self.whnf(ctx, &ct)?;
            let Tm::Pi(_, b) = &*w else {
                return Err(String::from("too many arguments for a telescope"));
            };
            ct = inst(b, a, &mut self.steps)?;
        }
        Ok(ct)
    }

    /// The domains of a recursive field's `Π b₁ … b_k` and the indices of its
    /// target `I params indices`; the indices live under the `k` binders.
    pub fn field_telescope(&mut self, ctx: &mut Vec<Entry>, fty: &T, k: usize, params: usize) -> R<(Vec<T>, Vec<T>)> {
        let base = ctx.len();
        let mut doms = Vec::with_capacity(k);
        let mut t = fty.clone();
        for _ in 0..k {
            let w = self.whnf(ctx, &t)?;
            let Tm::Pi(a, b) = &*w else {
                return Err(String::from("recursive field lost a binder"));
            };
            doms.push(a.clone());
            ctx.push(Entry { ty: a.clone(), val: None });
            t = b.clone();
        }
        let w = self.whnf(ctx, &t)?;
        ctx.truncate(base);
        let (_, args) = spine(&w);
        if args.len() < params {
            return Err(String::from("recursive field does not end in its inductive"));
        }
        Ok((doms, args[params..].to_vec()))
    }

    /// ι: `rec params motive minors indices (c params fields) extra…`.
    fn iota(&mut self, ctx: &[Entry], g: GRef, rls: &Rc<[Level]>, args: &[T]) -> R<Option<T>> {
        let info = match &self.item(g)?.body {
            SemBody::Ind(i) => i.clone(),
            _ => return Ok(None),
        };
        let (p, c, m) = (info.params, info.ctors.len(), info.indices);
        let major = p + 1 + c + m;
        if args.len() <= major {
            return Ok(None);
        }
        let w = self.whnf(ctx, &args[major])?;
        let (h, cargs) = spine(&w);
        let Tm::Ctor(cg, ci, _) = &*h else {
            return Ok(None);
        };
        let ci = *ci as usize;
        let Some(cs) = info.ctors.get(ci) else {
            return Ok(None);
        };
        if *cg != g || cargs.len() != p + cs.fields || rls.len() != info.rec_levels() {
            return Ok(None);
        }
        let ind_ls = if info.large { &rls[1..] } else { &rls[..] };
        let ct = inst_univ(&info.ctor_tys[ci], ind_ls, Some(g), 0, &mut self.steps)?;
        let (params, fields) = (&args[..p], &cargs[p..]);
        let mut r = apps(args[p + 1 + ci].clone(), fields);
        let prefix = &args[..p + 1 + c];
        for &(j, k) in &cs.rec {
            let mut pf: Vec<T> = params.to_vec();
            pf.extend_from_slice(&fields[..j]);
            let after = self.peel(ctx, ct.clone(), &pf)?;
            let w = self.whnf(ctx, &after)?;
            let Tm::Pi(fty, _) = &*w else {
                return Err(String::from("constructor lost a field"));
            };
            let mut cx = ctx.to_vec();
            let (doms, idx) = self.field_telescope(&mut cx, fty, k, p)?;
            // λ b₁…b_k. rec prefix idx (f b₁…b_k)
            let k32 = k as u32;
            let mut sp: Vec<T> = Vec::new();
            for a in prefix {
                sp.push(shift(a, k32, 0, 0, &mut self.steps)?);
            }
            sp.extend(idx);
            let mut fb = shift(&fields[j], k32, 0, 0, &mut self.steps)?;
            for b in 0..k32 {
                fb = app(fb, mk(Tm::Var(k32 - 1 - b)));
            }
            sp.push(fb);
            let mut ih = apps(mk(Tm::Rec(g, rls.clone())), &sp);
            for d in doms.iter().rev() {
                ih = mk(Tm::Lam(d.clone(), ih));
            }
            r = app(r, ih);
        }
        Ok(Some(apps(r, &args[major + 1..])))
    }

    // ------------------------------------------------------------ inference

    pub fn sort_of(&mut self, ctx: &mut Vec<Entry>, t: &T) -> R<Level> {
        let ty = self.infer(ctx, t, 0)?;
        match &*self.whnf(ctx, &ty)? {
            Tm::Sort(l) => copy_level(l, 0, &mut self.steps),
            _ => Err(String::from("expected a type")),
        }
    }

    /// The type of `t` (trusting: arguments are not checked against domains).
    pub fn infer(&mut self, ctx: &mut Vec<Entry>, t: &T, d: u32) -> R<T> {
        let d = deeper(d)?;
        self.tick()?;
        Ok(match &**t {
            Tm::Sort(l) => mk(Tm::Sort(Level::succ(copy_level(l, 0, &mut self.steps)?))),
            Tm::Var(i) => {
                let i = *i as usize;
                let k = ctx.len().checked_sub(i + 1).ok_or_else(|| String::from("unbound variable"))?;
                shift(&ctx[k].ty, i as u32 + 1, 0, 0, &mut self.steps)?
            }
            Tm::Const(g, ls) => self.const_type(*g, ls)?,
            Tm::Ctor(g, c, ls) => self.ctor_type(*g, *c, ls)?,
            Tm::Rec(..) => return Err(String::from("cannot infer an unapplied recursor")),
            Tm::Pi(a, b) => {
                let la = self.sort_of(ctx, a)?;
                ctx.push(Entry { ty: a.clone(), val: None });
                let lb = self.sort_of(ctx, b);
                ctx.pop();
                mk(Tm::Sort(copy_level(&Level::imax(la, lb?), 0, &mut self.steps)?.normalize()))
            }
            Tm::Lam(a, b) => {
                ctx.push(Entry { ty: a.clone(), val: None });
                let tb = self.infer(ctx, b, d);
                ctx.pop();
                mk(Tm::Pi(a.clone(), tb?))
            }
            Tm::Let(a, v, b) => {
                ctx.push(Entry { ty: a.clone(), val: Some(v.clone()) });
                let tb = self.infer(ctx, b, d);
                ctx.pop();
                inst(&tb?, v, &mut self.steps)?
            }
            Tm::Fix(a, _) => a.clone(),
            Tm::SelfInd => return Err(String::from("the inductive being declared has no type yet")),
            Tm::App(..) => {
                let (h, args) = spine(t);
                let (mut ty, rest) = match &*h {
                    Tm::Rec(g, _) => {
                        let info = self.ind(*g)?;
                        let (p, c, m) = (info.params, info.ctors.len(), info.indices);
                        let major = p + 1 + c + m;
                        if args.len() <= major {
                            return Err(String::from("cannot infer a partially applied recursor"));
                        }
                        // rec … motive … indices major : motive indices major
                        let r = apps(args[p].clone(), &args[p + 1 + c..=major]);
                        (r, &args[major + 1..])
                    }
                    _ => (self.infer(ctx, &h, d)?, &args[..]),
                };
                for a in rest {
                    let w = self.whnf(ctx, &ty)?;
                    let Tm::Pi(_, b) = &*w else {
                        return Err(String::from("applied a non-function"));
                    };
                    ty = inst(b, a, &mut self.steps)?;
                }
                ty
            }
        })
    }
}
