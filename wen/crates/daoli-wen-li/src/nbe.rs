//! Values, closures, evaluation, weak-head reduction, conversion and read-back.
//!
//! Syntax uses de Bruijn indices; values use de Bruijn levels. A closure keeps
//! the environment it was made in, so evaluation under binders needs neither
//! shifting nor substitution, and a `Shown` item of another unit is unfolded in
//! its own segment from an empty environment: its binders can never capture.

use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use alloc::vec::Vec;

use daoli_wen_ti::{
    Body, CandidateZi, FaceId, Fuel, Import, ImportIdx, ItemIdx, ItemMeta, Local, Reach, StoreView,
};

use crate::inductive::{IndInfo, Tel, TelKind};
use crate::level::{level_eq, Level};
use crate::xing::Xing;
use crate::LiError;

pub(crate) type R<T> = Result<T, LiError>;

/// Bound on nested evaluation/checking steps (safely below debug-thread and `wasm32` stack caps).
pub const MAX_DEPTH: u32 = 192;

/// Where nodes live: the candidate, a committed unit's face band, or the
/// checker's own scratch arena (read-back of synthesized types).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Seg {
    Cand,
    Face(FaceId),
    Scratch,
}

/// Global identity of an item (never in `Seg::Scratch`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Key {
    pub seg: Seg,
    pub item: ItemIdx,
}

/// How to read a node: its segment, the universe instantiation (`None` = the
/// levels are already final), and which item `SelfInd` stands for.
#[derive(Debug)]
pub(crate) struct Scope {
    pub seg: Seg,
    pub lvls: Option<Rc<[Level]>>,
    pub self_ind: Option<Key>,
}

impl Scope {
    pub fn new(seg: Seg, lvls: Option<Rc<[Level]>>, self_ind: Option<Key>) -> Rc<Scope> {
        Rc::new(Scope { seg, lvls, self_ind })
    }
}

/// A persistent environment (index 0 = innermost).
#[derive(Clone, Debug, Default)]
pub(crate) struct Env(Option<Rc<(Val, Env)>>);

impl Env {
    pub fn push(&self, v: Val) -> Env {
        Env(Some(Rc::new((v, self.clone()))))
    }
    pub fn get(&self, i: u16) -> Option<&Val> {
        let mut cur = self.0.as_ref()?;
        for _ in 0..i {
            cur = cur.1 .0.as_ref()?;
        }
        Some(&cur.0)
    }
}

/// The arguments of a neutral, as a persistent list (last argument outermost):
/// cloning and pushing are O(1) and share every earlier argument, so a value
/// built as a DAG stays a DAG.
#[derive(Clone, Debug, Default)]
pub(crate) struct Spine {
    len: usize,
    last: Option<Rc<(Spine, Val)>>,
}

impl Spine {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn push(self, v: Val) -> Spine {
        let len = self.len + 1;
        Spine { len, last: Some(Rc::new((self, v))) }
    }

    pub fn from_vals(vals: impl IntoIterator<Item = Val>) -> Spine {
        vals.into_iter().fold(Spine::default(), Spine::push)
    }

    /// The arguments, first to last (each an O(1) clone).
    pub fn to_vec(&self) -> Vec<Val> {
        let mut out = Vec::with_capacity(self.len);
        let mut cur = &self.last;
        while let Some(cell) = cur {
            out.push(cell.1.clone());
            cur = &cell.0.last;
        }
        out.reverse();
        out
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Val {
    Sort(Level),
    Pi(Edge<Val>, Clo),
    Lam(Edge<Val>, Clo),
    Neu(Head, Spine),
}

#[derive(Clone, Debug)]
pub(crate) enum Head {
    /// A bound variable, by de Bruijn level.
    Var(u32),
    /// An item: unfolds iff its body is `Shown` and not an inductive.
    Const(Key, Rc<[Level]>),
    Ctor(Key, u16, Rc<[Level]>),
    Rec(Key, Rc<[Level]>),
    Fix(Edge<(Val, Clo)>),
}

#[derive(Clone, Debug)]
pub(crate) enum Clo {
    Syn { sc: Rc<Scope>, env: Env, node: Local },
    /// A synthesized telescope (recursor types and inductive hypotheses).
    Tel(Edge<Tel>),
}

pub(crate) fn fresh(l: u32) -> Val {
    Val::Neu(Head::Var(l), Spine::default())
}

// ---------------------------------------------------------------- freeing
//
// Values form DAGs of any depth (a spine of 10⁵ arguments, a neutral nested
// 10⁵ deep, a Π whose domain is a Π …). The derived drop glue would recurse
// once per level and overflow the native stack. Instead every shared edge
// (`Edge`, `Spine`, `Env`) frees what it alone owns through one worklist:
// `cut` moves owned values out (leaving leaves behind), `reap` drains them.
// No step recurses, so dropping any value uses O(1) native stack.

/// A node of a value graph that can hand over the values it owns.
pub(crate) trait Cut {
    /// Move every value this node owns onto `stack`, leaving only leaves.
    fn cut(&mut self, stack: &mut Vec<Val>);
}

/// A shared, immutable edge of a value graph (an `Rc` with iterative drop).
#[derive(Debug)]
pub(crate) struct Edge<X: Cut> {
    rc: Rc<X>,
}

impl<X: Cut> Edge<X> {
    pub fn new(x: X) -> Self {
        Edge { rc: Rc::new(x) }
    }
}

impl<X: Cut> Clone for Edge<X> {
    fn clone(&self) -> Self {
        Edge { rc: Rc::clone(&self.rc) }
    }
}

impl<X: Cut> core::ops::Deref for Edge<X> {
    type Target = X;
    fn deref(&self) -> &X {
        &self.rc
    }
}

impl<X: Cut> Cut for Edge<X> {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        // Only the last handle owns the target; a shared one just loses a count.
        if let Some(x) = Rc::get_mut(&mut self.rc) {
            x.cut(stack);
        }
    }
}

impl<X: Cut> Drop for Edge<X> {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        self.cut(&mut stack);
        reap(stack);
    }
}

impl Drop for Spine {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        self.cut(&mut stack);
        reap(stack);
    }
}

impl Drop for Env {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        self.cut(&mut stack);
        reap(stack);
    }
}

impl Cut for Val {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        if !matches!(self, Val::Sort(_)) {
            stack.push(core::mem::replace(self, Val::Sort(Level::Zero)));
        }
    }
}

impl Cut for (Val, Clo) {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        self.0.cut(stack);
        self.1.cut(stack);
    }
}

impl Cut for Clo {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        match self {
            Clo::Syn { env, .. } => env.cut(stack),
            Clo::Tel(t) => t.cut(stack),
        }
    }
}

impl Cut for Head {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        if let Head::Fix(f) = self {
            f.cut(stack);
        }
    }
}

impl Cut for Spine {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        self.len = 0;
        let mut cur = self.last.take();
        while let Some(cell) = cur {
            cur = match Rc::try_unwrap(cell) {
                Ok((mut rest, v)) => {
                    stack.push(v);
                    rest.last.take()
                }
                Err(_shared) => None,
            };
        }
    }
}

impl Cut for Env {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        let mut cur = self.0.take();
        while let Some(cell) = cur {
            cur = match Rc::try_unwrap(cell) {
                Ok((v, mut rest)) => {
                    stack.push(v);
                    rest.0.take()
                }
                Err(_shared) => None,
            };
        }
    }
}

impl Cut for Tel {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        stack.append(&mut self.args);
        match core::mem::replace(&mut self.kind, TelKind::Rec) {
            TelKind::Rec => {}
            TelKind::Motive { params } => stack.extend(params),
            TelKind::Minor { params, motive, .. } => {
                stack.extend(params);
                stack.push(motive);
            }
            TelKind::Ih { motive, fty, f, .. } => stack.extend([motive, fty, f]),
            TelKind::IhFn { prefix, fty, f, .. } => {
                stack.extend(prefix);
                stack.extend([fty, f]);
            }
        }
    }
}

/// Drop every value on `stack`, and everything only they own, in a loop.
fn reap(mut stack: Vec<Val>) {
    while let Some(mut v) = stack.pop() {
        match &mut v {
            Val::Sort(_) => {}
            Val::Pi(d, c) | Val::Lam(d, c) => {
                d.cut(&mut stack);
                c.cut(&mut stack);
            }
            Val::Neu(h, sp) => {
                h.cut(&mut stack);
                sp.cut(&mut stack);
            }
        }
        // `v` is now a shell of leaves and shared handles: dropping it is shallow.
    }
}

pub(crate) fn ident(n: usize) -> Rc<[Level]> {
    (0..n).map(|i| Level::Param(i as u16)).collect::<Vec<_>>().into()
}

/// The checker for one candidate unit against a store view.
pub(crate) struct Li<'a, 'f> {
    pub view: StoreView<'a, Xing>,
    pub cand: &'a CandidateZi<Xing>,
    pub fuel: &'f mut Fuel,
    pub depth: u32,
    pub inds: BTreeMap<Key, Rc<IndInfo>>,
    pub scratch: Vec<Xing>,
    pub scratch_imports: Vec<Import>,
}

impl<'a, 'f> Li<'a, 'f> {
    pub fn new(view: StoreView<'a, Xing>, cand: &'a CandidateZi<Xing>, fuel: &'f mut Fuel) -> Self {
        Li {
            view,
            cand,
            fuel,
            depth: 0,
            inds: BTreeMap::new(),
            scratch: Vec::new(),
            scratch_imports: Vec::new(),
        }
    }

    pub fn tick(&mut self) -> R<()> {
        self.fuel.charge(1).map_err(LiError::Budget)
    }

    pub fn enter(&mut self) -> R<()> {
        self.tick()?;
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            Err(LiError::DepthExceeded)
        } else {
            Ok(())
        }
    }

    // ------------------------------------------------------------ resolution

    pub fn node_ref(&self, seg: Seg, l: Local) -> R<&Xing> {
        let i = l.0 as usize;
        match seg {
            Seg::Cand => self.cand.nodes().get(i),
            Seg::Face(f) => {
                let zi = self.view.get(f).ok_or(LiError::UnknownFace)?;
                if i >= zi.face_len() {
                    return Err(LiError::InteriorAccess);
                }
                zi.nodes().get(i)
            }
            Seg::Scratch => self.scratch.get(i),
        }
        .ok_or(LiError::NodeOutOfRange)
    }

    pub fn node(&self, seg: Seg, l: Local) -> R<Xing> {
        self.node_ref(seg, l).cloned()
    }

    pub fn meta(&self, key: Key) -> R<ItemMeta> {
        let i = key.item.0 as usize;
        match key.seg {
            Seg::Cand => self.cand.items().get(i).copied().ok_or(LiError::ItemOutOfRange),
            Seg::Face(f) => {
                let zi = self.view.get(f).ok_or(LiError::UnknownFace)?;
                let m = zi.items().get(i).copied().ok_or(LiError::ItemOutOfRange)?;
                if m.reach == Reach::Out {
                    Ok(m)
                } else {
                    Err(LiError::InteriorAccess)
                }
            }
            Seg::Scratch => Err(LiError::ItemOutOfRange),
        }
    }

    pub fn item_key(seg: Seg, item: ItemIdx) -> Key {
        let seg = if seg == Seg::Scratch { Seg::Cand } else { seg };
        Key { seg, item }
    }

    pub fn import_key(&self, seg: Seg, k: ImportIdx) -> R<Key> {
        let i = k.0 as usize;
        let imp = match seg {
            Seg::Cand => self.cand.imports().get(i).copied(),
            Seg::Face(f) => {
                let zi = self.view.get(f).ok_or(LiError::UnknownFace)?;
                if i >= zi.face_import_count() {
                    return Err(LiError::InteriorAccess);
                }
                zi.imports().get(i).copied()
            }
            Seg::Scratch => self.scratch_imports.get(i).copied(),
        }
        .ok_or(LiError::ImportOutOfRange)?;
        Ok(Key { seg: Seg::Face(imp.face), item: imp.item })
    }

    /// The body to δ-unfold, if any: `Shown` and not an inductive.
    pub fn unfold(&self, key: Key) -> R<Option<Local>> {
        match self.meta(key)?.body {
            Body::Shown(b) if !matches!(self.node_ref(key.seg, b)?, Xing::Ind { .. }) => Ok(Some(b)),
            _ => Ok(None),
        }
    }

    // ------------------------------------------------------------ levels

    fn inst_lvl(&mut self, sc: &Scope, l: &Level) -> R<Level> {
        match &sc.lvls {
            None => Ok(l.clone()),
            Some(s) => l.instantiate(s, self.fuel),
        }
    }

    fn inst_lvls(&mut self, sc: &Scope, ls: &[Level]) -> R<Rc<[Level]>> {
        let v = ls.iter().map(|l| self.inst_lvl(sc, l)).collect::<R<Vec<_>>>()?;
        Ok(v.into())
    }

    pub fn lvl_eq(&mut self, a: &Level, b: &Level) -> R<bool> {
        level_eq(a, b, self.fuel)
    }

    fn lvls_eq(&mut self, a: &[Level], b: &[Level]) -> R<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (x, y) in a.iter().zip(b) {
            if !self.lvl_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // ------------------------------------------------------------ evaluation

    pub fn eval(&mut self, sc: &Rc<Scope>, env: &Env, l: Local) -> R<Val> {
        nest!(self, self.eval_(sc, env, l))
    }

    fn eval_(&mut self, sc: &Rc<Scope>, env: &Env, l: Local) -> R<Val> {
        let neu = |h| Val::Neu(h, Spine::default());
        Ok(match self.node(sc.seg, l)? {
            Xing::Sort(lv) => Val::Sort(self.inst_lvl(sc, &lv)?),
            Xing::Var(i) => env.get(i).cloned().ok_or(LiError::UnboundVar(i))?,
            Xing::Ext { import, levels } => {
                neu(Head::Const(self.import_key(sc.seg, import)?, self.inst_lvls(sc, &levels)?))
            }
            Xing::ItemRef { item, levels } => {
                neu(Head::Const(Self::item_key(sc.seg, item), self.inst_lvls(sc, &levels)?))
            }
            Xing::Pi { dom, cod } => {
                let d = self.eval(sc, env, dom)?;
                Val::Pi(Edge::new(d), Clo::Syn { sc: sc.clone(), env: env.clone(), node: cod })
            }
            Xing::Lam { dom, body } => {
                let d = self.eval(sc, env, dom)?;
                Val::Lam(Edge::new(d), Clo::Syn { sc: sc.clone(), env: env.clone(), node: body })
            }
            Xing::App { fun, arg } => {
                let f = self.eval(sc, env, fun)?;
                let a = self.eval(sc, env, arg)?;
                self.apply(f, a)?
            }
            Xing::Let { val, body, .. } => {
                let v = self.eval(sc, env, val)?;
                self.eval(sc, &env.push(v), body)?
            }
            Xing::Ind { .. } => return Err(LiError::IndNotAtRoot),
            Xing::SelfInd => {
                let k = sc.self_ind.ok_or(LiError::SelfIndEscape)?;
                let ls = match &sc.lvls {
                    Some(s) => s.clone(),
                    None => ident(self.meta(k)?.univ_params as usize),
                };
                neu(Head::Const(k, ls))
            }
            Xing::ExtCtor { import, ctor_idx, levels } => {
                neu(Head::Ctor(self.import_key(sc.seg, import)?, ctor_idx, self.inst_lvls(sc, &levels)?))
            }
            Xing::ItemCtor { item, ctor_idx, levels } => {
                neu(Head::Ctor(Self::item_key(sc.seg, item), ctor_idx, self.inst_lvls(sc, &levels)?))
            }
            Xing::ExtRec { import, levels } => {
                neu(Head::Rec(self.import_key(sc.seg, import)?, self.inst_lvls(sc, &levels)?))
            }
            Xing::ItemRec { item, levels } => {
                neu(Head::Rec(Self::item_key(sc.seg, item), self.inst_lvls(sc, &levels)?))
            }
            Xing::Fix { ty, body } => {
                let t = self.eval(sc, env, ty)?;
                let c = Clo::Syn { sc: sc.clone(), env: env.clone(), node: body };
                neu(Head::Fix(Edge::new((t, c))))
            }
        })
    }

    /// β: apply a value (neutral spines grow in O(1); ι waits for [`Li::whnf`]).
    pub fn apply(&mut self, f: Val, a: Val) -> R<Val> {
        match f {
            Val::Lam(_, c) => self.inst(&c, a),
            Val::Neu(h, sp) => Ok(Val::Neu(h, sp.push(a))),
            _ => Err(LiError::NotAFunction),
        }
    }

    pub fn apply_all(&mut self, mut f: Val, args: &[Val]) -> R<Val> {
        for a in args {
            f = self.apply(f, a.clone())?;
        }
        Ok(f)
    }

    pub fn inst(&mut self, c: &Clo, x: Val) -> R<Val> {
        match c {
            Clo::Syn { sc, env, node } => self.eval(sc, &env.push(x), *node),
            Clo::Tel(t) => {
                let mut args = t.args.clone();
                args.push(x);
                self.tel(t.inst.clone(), t.kind.clone(), args)
            }
        }
    }

    /// Weak-head normal form: δ on `Shown` items, ι on recursors.
    pub fn whnf(&mut self, v: Val) -> R<Val> {
        nest!(self, self.whnf_(v))
    }

    fn whnf_(&mut self, mut v: Val) -> R<Val> {
        loop {
            self.tick()?;
            let next = match &v {
                Val::Neu(Head::Const(k, ls), sp) => match self.unfold(*k)? {
                    Some(b) => {
                        let sc = Scope::new(k.seg, Some(ls.clone()), None);
                        let f = self.eval(&sc, &Env::default(), b)?;
                        Some(self.apply_all(f, &sp.to_vec())?)
                    }
                    None => None,
                },
                Val::Neu(Head::Rec(k, ls), sp) => self.iota(*k, ls, &sp.to_vec())?,
                _ => None,
            };
            match next {
                Some(n) => v = n,
                None => return Ok(v),
            }
        }
    }

    // ------------------------------------------------------------ conversion

    /// Definitional equality at binder depth `d`: β ζ δ ι and Π-η.
    pub fn conv(&mut self, d: u32, a: Val, b: Val) -> R<bool> {
        nest!(self, self.conv_(d, a, b))
    }

    fn conv_(&mut self, d: u32, a: Val, b: Val) -> R<bool> {
        // Lazy δ: the same unfoldable head with convertible arguments.
        if let (Val::Neu(Head::Const(k1, l1), s1), Val::Neu(Head::Const(k2, l2), s2)) = (&a, &b) {
            if k1 == k2
                && s1.len() == s2.len()
                && self.unfold(*k1)?.is_some()
                && self.lvls_eq(l1, l2)?
                && self.spines_eq(d, s1, s2)?
            {
                return Ok(true);
            }
        }
        let a = self.whnf(a)?;
        let b = self.whnf(b)?;
        match (a, b) {
            (Val::Sort(x), Val::Sort(y)) => self.lvl_eq(&x, &y),
            (Val::Pi(d1, c1), Val::Pi(d2, c2)) => {
                if !self.conv(d, (*d1).clone(), (*d2).clone())? {
                    return Ok(false);
                }
                let p = self.inst(&c1, fresh(d))?;
                let q = self.inst(&c2, fresh(d))?;
                self.conv(d + 1, p, q)
            }
            (Val::Lam(_, c1), Val::Lam(_, c2)) => {
                // Match (Lam, Neu)/(Neu, Lam) symmetry (and Lean 4's `is_def_eq`):
                // typed `check_` still verifies binder domains against `Pi`, while
                // `conv` itself stays transitive under η.
                let p = self.inst(&c1, fresh(d))?;
                let q = self.inst(&c2, fresh(d))?;
                self.conv(d + 1, p, q)
            }
            (Val::Lam(_, c), o @ Val::Neu(..)) => {
                let p = self.inst(&c, fresh(d))?;
                let q = self.apply(o, fresh(d))?;
                self.conv(d + 1, p, q)
            }
            (o @ Val::Neu(..), Val::Lam(_, c)) => {
                let p = self.apply(o, fresh(d))?;
                let q = self.inst(&c, fresh(d))?;
                self.conv(d + 1, p, q)
            }
            (Val::Neu(h1, s1), Val::Neu(h2, s2)) => {
                Ok(s1.len() == s2.len() && self.head_eq(d, &h1, &h2)? && self.spines_eq(d, &s1, &s2)?)
            }
            _ => Ok(false),
        }
    }

    fn head_eq(&mut self, d: u32, h1: &Head, h2: &Head) -> R<bool> {
        match (h1, h2) {
            (Head::Var(a), Head::Var(b)) => Ok(a == b),
            (Head::Const(k1, l1), Head::Const(k2, l2)) | (Head::Rec(k1, l1), Head::Rec(k2, l2)) => {
                Ok(k1 == k2 && self.lvls_eq(l1, l2)?)
            }
            (Head::Ctor(k1, c1, l1), Head::Ctor(k2, c2, l2)) => {
                Ok(k1 == k2 && c1 == c2 && self.lvls_eq(l1, l2)?)
            }
            (Head::Fix(f), Head::Fix(g)) => {
                if !self.conv(d, f.0.clone(), g.0.clone())? {
                    return Ok(false);
                }
                let p = self.inst(&f.1, fresh(d))?;
                let q = self.inst(&g.1, fresh(d))?;
                self.conv(d + 1, p, q)
            }
            _ => Ok(false),
        }
    }

    fn spines_eq(&mut self, d: u32, s1: &Spine, s2: &Spine) -> R<bool> {
        for (x, y) in s1.to_vec().into_iter().zip(s2.to_vec()) {
            if !self.conv(d, x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // ------------------------------------------------------------ read-back

    /// Read a value back to syntax in the scratch arena (levels → indices).
    pub fn quote(&mut self, d: u32, v: &Val) -> R<Local> {
        nest!(self, self.quote_(d, v))
    }

    fn quote_(&mut self, d: u32, v: &Val) -> R<Local> {
        let x = match v {
            Val::Sort(l) => Xing::Sort(l.clone()),
            Val::Pi(a, c) | Val::Lam(a, c) => {
                let dom = self.quote(d, a)?;
                let b = self.inst(c, fresh(d))?;
                let inner = self.quote(d + 1, &b)?;
                match v {
                    Val::Pi(..) => Xing::Pi { dom, cod: inner },
                    _ => Xing::Lam { dom, body: inner },
                }
            }
            Val::Neu(h, sp) => {
                let mut f = self.quote_head(d, h)?;
                for a in &sp.to_vec() {
                    let arg = self.quote(d, a)?;
                    f = self.push_scratch(Xing::App { fun: f, arg })?;
                }
                return Ok(f);
            }
        };
        self.push_scratch(x)
    }

    fn quote_head(&mut self, d: u32, h: &Head) -> R<Local> {
        let x = match h {
            Head::Var(l) => {
                let i = d.checked_sub(l + 1).ok_or(LiError::UnboundVar(u16::MAX))?;
                Xing::Var(u16::try_from(i).map_err(|_| LiError::ScratchOverflow)?)
            }
            Head::Const(k, ls) => match self.scratch_ref(*k)? {
                Ok(item) => Xing::ItemRef { item, levels: ls.to_vec().into() },
                Err(import) => Xing::Ext { import, levels: ls.to_vec().into() },
            },
            Head::Ctor(k, c, ls) => match self.scratch_ref(*k)? {
                Ok(item) => Xing::ItemCtor { item, ctor_idx: *c, levels: ls.to_vec().into() },
                Err(import) => Xing::ExtCtor { import, ctor_idx: *c, levels: ls.to_vec().into() },
            },
            Head::Rec(k, ls) => match self.scratch_ref(*k)? {
                Ok(item) => Xing::ItemRec { item, levels: ls.to_vec().into() },
                Err(import) => Xing::ExtRec { import, levels: ls.to_vec().into() },
            },
            Head::Fix(fx) => {
                let ty = self.quote(d, &fx.0)?;
                let b = self.inst(&fx.1, fresh(d))?;
                let body = self.quote(d + 1, &b)?;
                Xing::Fix { ty, body }
            }
        };
        self.push_scratch(x)
    }

    /// A candidate item stays an item reference; a committed one becomes an import.
    fn scratch_ref(&mut self, k: Key) -> R<Result<ItemIdx, ImportIdx>> {
        let face = match k.seg {
            Seg::Cand => return Ok(Ok(k.item)),
            Seg::Face(f) => f,
            Seg::Scratch => return Err(LiError::ItemOutOfRange),
        };
        let imp = Import { face, item: k.item };
        let i = match self.scratch_imports.iter().position(|x| *x == imp) {
            Some(i) => i,
            None => {
                self.scratch_imports.push(imp);
                self.scratch_imports.len() - 1
            }
        };
        Ok(Err(ImportIdx(u16::try_from(i).map_err(|_| LiError::ScratchOverflow)?)))
    }

    fn push_scratch(&mut self, x: Xing) -> R<Local> {
        let i = u32::try_from(self.scratch.len()).map_err(|_| LiError::ScratchOverflow)?;
        self.scratch.push(x);
        Ok(Local(i))
    }
}
