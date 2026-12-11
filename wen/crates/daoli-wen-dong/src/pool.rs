//! 案 (the desk): a transient, hash-consed arena of term nodes.
//!
//! Analyses do not walk the store's units in place. They [`Pool::graft`] the
//! nodes they need onto one desk, where
//!
//! * every reference to an item is global ([`ItemAt`]): the same-unit forms
//!   (`ItemRef`, `ItemCtor`, `ItemRec`) of the grafted unit become references
//!   to that unit's items, so terms that came from different units can be
//!   compared and combined;
//! * equal terms are one node, so syntactic equality (up to bound names, which
//!   de Bruijn indices do not have) is equality of [`Tm`] handles;
//! * new terms are built by rebinding ([`Pool::rebind`]) and by the small
//!   constructors below, and leave the desk only through [`Pool::seal`], as a
//!   candidate unit the law must still admit.
//!
//! The desk is working memory, not a representation: it is rebuilt from the
//! store whenever an analysis runs, and nothing reads it back as authority.
//!
//! **Variables.** Terms use de Bruijn indices, as `Xing` does. A term "in the
//! context of `n` entries" sees entry `e` as index `n - 1 - e`, plus one for
//! every binder between the root of the term and the occurrence. All index
//! arithmetic of the crate goes through [`Pool::rebind`]: it is given, for each
//! *free* index of a term, what that index becomes, and it does the lifting
//! under binders itself.
//!
//! **Addresses.** A path is the list of child positions from a root, in the
//! order of [`Pool::children`]: `Π`/`λ`/`驻` are `[dom, body]`, an application
//! is `[fun, arg]`, a `let` is `[ty, val, body]`.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::probe::Readback;
use daoli_wen_li::{Level, WenLiLaw, Xing};
use daoli_wen_ti::{
    Body, CandidateZi, FaceId, Fuel, Import, ImportIdx, ItemMeta, Law, Local, Node, Reach, Role,
    RootId, Wall, Yun, Zi,
};

use crate::{DongError, ItemAt, View, FORMAT_VERSION, MAX_DEPTH};

/// A term on a [`Pool`]. Only meaningful for the pool that made it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Tm(u32);

impl Tm {
    /// Position in the pool (stable for the pool's lifetime).
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// One node of a pool term, with item references resolved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape<'a> {
    Sort(&'a Level),
    /// de Bruijn index (0 = innermost binder).
    Var(u16),
    Const { at: ItemAt, levels: &'a [Level] },
    Ctor { at: ItemAt, ctor: u16, levels: &'a [Level] },
    Rec { at: ItemAt, levels: &'a [Level] },
    Pi { dom: Tm, cod: Tm },
    Lam { dom: Tm, body: Tm },
    App { fun: Tm, arg: Tm },
    Let { ty: Tm, val: Tm, body: Tm },
    Fix { ty: Tm, body: Tm },
}

/// Where the same-unit references of a foreign node array point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    /// Nodes of this committed unit: `ItemRef { item }` is item `item` of it.
    Unit(FaceId),
    /// No home (a sealed candidate, a read-back): same-unit references are refused.
    Nowhere,
}

/// What a free variable becomes under [`Pool::rebind`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sub {
    /// Another free index of the new context.
    Var(u16),
    /// A term of the new context (lifted under the binders it lands below).
    Term(Tm),
}

/// The body of an item to seal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DraftBody {
    Shown(Tm),
    Hidden(Tm),
    Posited,
}

/// One item of a unit to seal from the pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Draft {
    pub sig: Tm,
    pub body: DraftBody,
    pub role: Role,
    pub reach: Reach,
    pub wall: Wall,
    pub stratum: u16,
    pub univ_params: u8,
}

/// The desk. See the module documentation.
#[derive(Clone, Debug, Default)]
pub struct Pool {
    nodes: Vec<Xing>,
    /// Per node: one more than its largest free index (0 = closed).
    free: Vec<u16>,
    imports: Vec<Import>,
    import_ix: BTreeMap<Import, u16>,
    table: BTreeMap<Vec<u8>, u32>,
    /// Grafts already made, per committed unit (by root: the whole unit).
    grafts: BTreeMap<RootId, BTreeMap<u32, Tm>>,
    overflow: bool,
}

type Memo2 = BTreeMap<(u32, u16), Tm>;
type Memo3 = BTreeMap<(u32, u16, u16), Tm>;

/// A rewriting of universe levels for [`Pool::map_levels`]; it draws on the
/// same budget as the term walk.
pub type LevelMap<'a> = dyn FnMut(&Level, &mut Fuel) -> Result<Level, DongError> + 'a;

fn deeper(depth: u32) -> Result<u32, DongError> {
    if depth >= MAX_DEPTH {
        Err(DongError::TooDeep)
    } else {
        Ok(depth + 1)
    }
}

fn up(i: u16) -> Result<u16, DongError> {
    i.checked_add(1).ok_or(DongError::Capacity)
}

impl Pool {
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of distinct nodes on the desk.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    // ------------------------------------------------------------ interning

    fn bound(&self, t: Local) -> u16 {
        self.free[t.0 as usize]
    }

    fn intern(&mut self, x: Xing) -> Tm {
        let mut key = Vec::new();
        x.encode_canonical(&mut key);
        if let Some(&i) = self.table.get(&key) {
            return Tm(i);
        }
        let i = self.nodes.len();
        if i >= u32::MAX as usize {
            self.overflow = true;
            return Tm(0);
        }
        let under = |b: u16| b.saturating_sub(1);
        let fb = match &x {
            Xing::Var(v) => v.saturating_add(1),
            Xing::Pi { dom: a, cod: b } | Xing::Lam { dom: a, body: b } | Xing::Fix { ty: a, body: b } => {
                self.bound(*a).max(under(self.bound(*b)))
            }
            Xing::App { fun, arg } => self.bound(*fun).max(self.bound(*arg)),
            Xing::Let { ty, val, body } => {
                self.bound(*ty).max(self.bound(*val)).max(under(self.bound(*body)))
            }
            _ => 0,
        };
        self.nodes.push(x);
        self.free.push(fb);
        self.table.insert(key, i as u32);
        Tm(i as u32)
    }

    fn import(&mut self, at: ItemAt) -> ImportIdx {
        let imp = Import { face: at.face, item: at.item };
        if let Some(&k) = self.import_ix.get(&imp) {
            return ImportIdx(k);
        }
        let k = self.imports.len();
        if k > u16::MAX as usize {
            self.overflow = true;
            return ImportIdx(0);
        }
        self.imports.push(imp);
        self.import_ix.insert(imp, k as u16);
        ImportIdx(k as u16)
    }

    fn at(&self, k: ImportIdx) -> ItemAt {
        let imp = self.imports[k.0 as usize];
        ItemAt { face: imp.face, item: imp.item }
    }

    // ------------------------------------------------------------ building

    pub fn sort(&mut self, l: Level) -> Tm {
        self.intern(Xing::Sort(l))
    }

    /// `Sort 0`.
    pub fn prop(&mut self) -> Tm {
        self.sort(Level::Zero)
    }

    pub fn var(&mut self, i: u16) -> Tm {
        self.intern(Xing::Var(i))
    }

    /// The item `at` at universe levels `levels`.
    pub fn cst(&mut self, at: ItemAt, levels: &[Level]) -> Tm {
        let import = self.import(at);
        self.intern(Xing::Ext { import, levels: levels.into() })
    }

    /// Constructor `ctor` of the inductive item `at`.
    pub fn ctor(&mut self, at: ItemAt, ctor: u16, levels: &[Level]) -> Tm {
        let import = self.import(at);
        self.intern(Xing::ExtCtor { import, ctor_idx: ctor, levels: levels.into() })
    }

    /// The recursor of the inductive item `at`.
    pub fn rec(&mut self, at: ItemAt, levels: &[Level]) -> Tm {
        let import = self.import(at);
        self.intern(Xing::ExtRec { import, levels: levels.into() })
    }

    pub fn pi(&mut self, dom: Tm, cod: Tm) -> Tm {
        self.intern(Xing::Pi { dom: Local(dom.0), cod: Local(cod.0) })
    }

    pub fn lam(&mut self, dom: Tm, body: Tm) -> Tm {
        self.intern(Xing::Lam { dom: Local(dom.0), body: Local(body.0) })
    }

    pub fn app(&mut self, fun: Tm, arg: Tm) -> Tm {
        self.intern(Xing::App { fun: Local(fun.0), arg: Local(arg.0) })
    }

    pub fn let_(&mut self, ty: Tm, val: Tm, body: Tm) -> Tm {
        self.intern(Xing::Let { ty: Local(ty.0), val: Local(val.0), body: Local(body.0) })
    }

    pub fn fix(&mut self, ty: Tm, body: Tm) -> Tm {
        self.intern(Xing::Fix { ty: Local(ty.0), body: Local(body.0) })
    }

    /// `f a₀ … aₙ`.
    pub fn apps(&mut self, f: Tm, args: &[Tm]) -> Tm {
        args.iter().fold(f, |acc, a| self.app(acc, *a))
    }

    /// `Π d₀, Π d₁, …, cod`: each domain is written in the context of the ones before it.
    pub fn pis(&mut self, doms: &[Tm], cod: Tm) -> Tm {
        doms.iter().rev().fold(cod, |acc, d| self.pi(*d, acc))
    }

    /// `λ d₀, λ d₁, …, body`.
    pub fn lams(&mut self, doms: &[Tm], body: Tm) -> Tm {
        doms.iter().rev().fold(body, |acc, d| self.lam(*d, acc))
    }

    // ------------------------------------------------------------ reading

    pub fn shape(&self, t: Tm) -> Shape<'_> {
        match &self.nodes[t.0 as usize] {
            Xing::Sort(l) => Shape::Sort(l),
            Xing::Var(i) => Shape::Var(*i),
            Xing::Ext { import, levels } => Shape::Const { at: self.at(*import), levels },
            Xing::ExtCtor { import, ctor_idx, levels } => {
                Shape::Ctor { at: self.at(*import), ctor: *ctor_idx, levels }
            }
            Xing::ExtRec { import, levels } => Shape::Rec { at: self.at(*import), levels },
            Xing::Pi { dom, cod } => Shape::Pi { dom: Tm(dom.0), cod: Tm(cod.0) },
            Xing::Lam { dom, body } => Shape::Lam { dom: Tm(dom.0), body: Tm(body.0) },
            Xing::App { fun, arg } => Shape::App { fun: Tm(fun.0), arg: Tm(arg.0) },
            Xing::Let { ty, val, body } => Shape::Let { ty: Tm(ty.0), val: Tm(val.0), body: Tm(body.0) },
            Xing::Fix { ty, body } => Shape::Fix { ty: Tm(ty.0), body: Tm(body.0) },
            Xing::ItemRef { .. }
            | Xing::ItemCtor { .. }
            | Xing::ItemRec { .. }
            | Xing::Ind { .. }
            | Xing::SelfInd => unreachable!("the pool never interns unit-relative nodes"),
        }
    }

    /// One more than the largest free index of `t` (0: `t` is closed).
    pub fn free_bound(&self, t: Tm) -> u16 {
        self.free[t.0 as usize]
    }

    /// The children of `t` in path order, each with whether it sits under a
    /// binder that `t` introduces.
    pub fn children(&self, t: Tm) -> Vec<(Tm, bool)> {
        match self.shape(t) {
            Shape::Pi { dom: a, cod: b } | Shape::Lam { dom: a, body: b } | Shape::Fix { ty: a, body: b } => {
                vec![(a, false), (b, true)]
            }
            Shape::App { fun, arg } => vec![(fun, false), (arg, false)],
            Shape::Let { ty, val, body } => vec![(ty, false), (val, false), (body, true)],
            _ => Vec::new(),
        }
    }

    /// The subterm of `root` at `path` and the number of binders crossed.
    pub fn at_path(&self, root: Tm, path: &[u8]) -> Option<(Tm, u16)> {
        let (mut t, mut d) = (root, 0u16);
        for step in path {
            let (c, binds) = *self.children(t).get(*step as usize)?;
            d = d.checked_add(binds as u16)?;
            t = c;
        }
        Some((t, d))
    }

    /// `f a₀ … aₙ` ↦ `(f, [a₀ … aₙ])`.
    pub fn spine(&self, t: Tm) -> (Tm, Vec<Tm>) {
        let mut args = Vec::new();
        let mut cur = t;
        while let Shape::App { fun, arg } = self.shape(cur) {
            args.push(arg);
            cur = fun;
        }
        args.reverse();
        (cur, args)
    }

    /// The first `n` Π domains of `t` and what is under them (`None`: fewer than `n`).
    pub fn strip_pis(&self, t: Tm, n: usize) -> Option<(Vec<Tm>, Tm)> {
        let mut doms = Vec::with_capacity(n);
        let mut cur = t;
        for _ in 0..n {
            let Shape::Pi { dom, cod } = self.shape(cur) else {
                return None;
            };
            doms.push(dom);
            cur = cod;
        }
        Some((doms, cur))
    }

    /// The first `n` λ domains of `t` and what is under them.
    pub fn strip_lams(&self, t: Tm, n: usize) -> Option<(Vec<Tm>, Tm)> {
        let mut doms = Vec::with_capacity(n);
        let mut cur = t;
        for _ in 0..n {
            let Shape::Lam { dom, body } = self.shape(cur) else {
                return None;
            };
            doms.push(dom);
            cur = body;
        }
        Some((doms, cur))
    }

    /// Does the free index `v` occur in `t`?
    pub fn occurs(&self, t: Tm, v: u16) -> Result<bool, DongError> {
        self.occurs_at(t, v, &mut BTreeMap::new(), 0)
    }

    fn occurs_at(&self, t: Tm, v: u16, memo: &mut BTreeMap<(u32, u16), bool>, depth: u32) -> Result<bool, DongError> {
        if self.free_bound(t) <= v {
            return Ok(false);
        }
        if let Some(&b) = memo.get(&(t.0, v)) {
            return Ok(b);
        }
        let depth = deeper(depth)?;
        let mut any = false;
        if let Shape::Var(j) = self.shape(t) {
            any = j == v;
        }
        for (c, binds) in self.children(t) {
            if any {
                break;
            }
            let Some(w) = v.checked_add(binds as u16) else {
                continue;
            };
            any = self.occurs_at(c, w, memo, depth)?;
        }
        memo.insert((t.0, v), any);
        Ok(any)
    }

    /// The free indices of `t`, ascending.
    pub fn free_vars(&self, t: Tm) -> Result<Vec<u16>, DongError> {
        let mut out = Vec::new();
        for v in 0..self.free_bound(t) {
            if self.occurs(t, v)? {
                out.push(v);
            }
        }
        Ok(out)
    }

    // ------------------------------------------------------------ grafting

    /// Copy the cone of `root` from a foreign, topologically ordered node
    /// array onto the desk.
    pub fn graft(&mut self, nodes: &[Xing], imports: &[Import], home: Home, root: Local) -> Result<Tm, DongError> {
        self.graft_with(nodes, imports, home, root, &mut BTreeMap::new())
    }

    /// Graft a node of a committed unit. Both bands are readable: a hidden
    /// body is reached as `zi.items()[i].body`.
    pub fn graft_zi(&mut self, zi: &Zi<Xing>, root: Local) -> Result<Tm, DongError> {
        let key = zi.root();
        let mut memo = self.grafts.remove(&key).unwrap_or_default();
        let r = self.graft_with(zi.nodes(), zi.imports(), Home::Unit(zi.face_hash()), root, &mut memo);
        self.grafts.insert(key, memo);
        r
    }

    /// Graft a node of a sealed candidate (same-unit references are refused).
    pub fn graft_candidate(&mut self, cand: &CandidateZi<Xing>, root: Local) -> Result<Tm, DongError> {
        self.graft(cand.nodes(), cand.imports(), Home::Nowhere, root)
    }

    /// Graft an answer of `daoli_wen_li::probe`.
    pub fn graft_readback(&mut self, rb: &Readback) -> Result<Tm, DongError> {
        self.graft(&rb.nodes, &rb.imports, Home::Nowhere, rb.root)
    }

    fn graft_with(
        &mut self,
        nodes: &[Xing],
        imports: &[Import],
        home: Home,
        root: Local,
        memo: &mut BTreeMap<u32, Tm>,
    ) -> Result<Tm, DongError> {
        let ext = |k: ImportIdx| -> Result<ItemAt, DongError> {
            let imp = imports.get(k.0 as usize).ok_or(DongError::NodeOutOfRange)?;
            Ok(ItemAt { face: imp.face, item: imp.item })
        };
        let own = |item| match home {
            Home::Unit(face) => Ok(ItemAt { face, item }),
            Home::Nowhere => Err(DongError::UnitRelative),
        };
        let mut stack = vec![root.0];
        while let Some(&top) = stack.last() {
            if memo.contains_key(&top) {
                stack.pop();
                continue;
            }
            let node = nodes.get(top as usize).ok_or(DongError::NodeOutOfRange)?;
            let (mut waiting, mut disordered) = (false, false);
            node.visit_locals(&mut |c| {
                if c.0 >= top {
                    disordered = true;
                } else if !memo.contains_key(&c.0) {
                    stack.push(c.0);
                    waiting = true;
                }
            });
            if disordered {
                return Err(DongError::NotTopological);
            }
            if waiting {
                continue;
            }
            let g = |l: &Local| memo[&l.0];
            let new = match node {
                Xing::Sort(l) => self.sort(l.clone()),
                Xing::Var(i) => self.var(*i),
                Xing::Ext { import, levels } => self.cst(ext(*import)?, levels),
                Xing::ItemRef { item, levels } => self.cst(own(*item)?, levels),
                Xing::ExtCtor { import, ctor_idx, levels } => self.ctor(ext(*import)?, *ctor_idx, levels),
                Xing::ItemCtor { item, ctor_idx, levels } => self.ctor(own(*item)?, *ctor_idx, levels),
                Xing::ExtRec { import, levels } => self.rec(ext(*import)?, levels),
                Xing::ItemRec { item, levels } => self.rec(own(*item)?, levels),
                Xing::Pi { dom, cod } => self.pi(g(dom), g(cod)),
                Xing::Lam { dom, body } => self.lam(g(dom), g(body)),
                Xing::App { fun, arg } => self.app(g(fun), g(arg)),
                Xing::Let { ty, val, body } => self.let_(g(ty), g(val), g(body)),
                Xing::Fix { ty, body } => self.fix(g(ty), g(body)),
                Xing::Ind { .. } | Xing::SelfInd => return Err(DongError::NotATerm),
            };
            memo.insert(top, new);
            stack.pop();
        }
        Ok(memo[&root.0])
    }

    // ------------------------------------------------------------ rebinding

    /// Rewrite the free variables of `t`: free index `v` becomes `f(v)`.
    /// `None` means `v` has no image; if it occurs, the result is
    /// [`DongError::Escapes`]. Bound variables are untouched and the images
    /// are lifted under the binders they land below.
    ///
    /// Shifting, strengthening (dropping a context entry), instantiation and
    /// simultaneous substitution are all instances.
    pub fn rebind(
        &mut self,
        t: Tm,
        f: &mut dyn FnMut(u16) -> Option<Sub>,
        fuel: &mut Fuel,
    ) -> Result<Tm, DongError> {
        self.rebind_at(t, 0, f, &mut BTreeMap::new(), &mut BTreeMap::new(), fuel, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn rebind_at(
        &mut self,
        t: Tm,
        d: u16,
        f: &mut dyn FnMut(u16) -> Option<Sub>,
        memo: &mut Memo2,
        lifts: &mut Memo3,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<Tm, DongError> {
        if self.free_bound(t) <= d {
            return Ok(t);
        }
        if let Some(r) = memo.get(&(t.0, d)) {
            return Ok(*r);
        }
        let depth = deeper(depth)?;
        fuel.charge(1)?;
        let r = match self.shape(t) {
            Shape::Var(j) => {
                // `free_bound > d` on a variable means `j ≥ d`: it is free here.
                let v = j - d;
                match f(v) {
                    None => return Err(DongError::Escapes { var: v }),
                    Some(Sub::Var(w)) => {
                        let i = w.checked_add(d).ok_or(DongError::Capacity)?;
                        self.var(i)
                    }
                    Some(Sub::Term(s)) => self.lift_at(s, d, 0, lifts, fuel, depth)?,
                }
            }
            Shape::Pi { dom, cod } => {
                let a = self.rebind_at(dom, d, f, memo, lifts, fuel, depth)?;
                let b = self.rebind_at(cod, up(d)?, f, memo, lifts, fuel, depth)?;
                self.pi(a, b)
            }
            Shape::Lam { dom, body } => {
                let a = self.rebind_at(dom, d, f, memo, lifts, fuel, depth)?;
                let b = self.rebind_at(body, up(d)?, f, memo, lifts, fuel, depth)?;
                self.lam(a, b)
            }
            Shape::Fix { ty, body } => {
                let a = self.rebind_at(ty, d, f, memo, lifts, fuel, depth)?;
                let b = self.rebind_at(body, up(d)?, f, memo, lifts, fuel, depth)?;
                self.fix(a, b)
            }
            Shape::App { fun, arg } => {
                let a = self.rebind_at(fun, d, f, memo, lifts, fuel, depth)?;
                let b = self.rebind_at(arg, d, f, memo, lifts, fuel, depth)?;
                self.app(a, b)
            }
            Shape::Let { ty, val, body } => {
                let a = self.rebind_at(ty, d, f, memo, lifts, fuel, depth)?;
                let v = self.rebind_at(val, d, f, memo, lifts, fuel, depth)?;
                let b = self.rebind_at(body, up(d)?, f, memo, lifts, fuel, depth)?;
                self.let_(a, v, b)
            }
            Shape::Sort(_) | Shape::Const { .. } | Shape::Ctor { .. } | Shape::Rec { .. } => t,
        };
        memo.insert((t.0, d), r);
        Ok(r)
    }

    /// Add `by` to every free index of `t`.
    pub fn lift(&mut self, t: Tm, by: u16, fuel: &mut Fuel) -> Result<Tm, DongError> {
        self.lift_at(t, by, 0, &mut BTreeMap::new(), fuel, 0)
    }

    fn lift_at(
        &mut self,
        t: Tm,
        by: u16,
        cutoff: u16,
        memo: &mut Memo3,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<Tm, DongError> {
        if by == 0 || self.free_bound(t) <= cutoff {
            return Ok(t);
        }
        if let Some(r) = memo.get(&(t.0, by, cutoff)) {
            return Ok(*r);
        }
        let depth = deeper(depth)?;
        fuel.charge(1)?;
        let r = match self.shape(t) {
            Shape::Var(j) => self.var(j.checked_add(by).ok_or(DongError::Capacity)?),
            Shape::Pi { dom, cod } => {
                let a = self.lift_at(dom, by, cutoff, memo, fuel, depth)?;
                let b = self.lift_at(cod, by, up(cutoff)?, memo, fuel, depth)?;
                self.pi(a, b)
            }
            Shape::Lam { dom, body } => {
                let a = self.lift_at(dom, by, cutoff, memo, fuel, depth)?;
                let b = self.lift_at(body, by, up(cutoff)?, memo, fuel, depth)?;
                self.lam(a, b)
            }
            Shape::Fix { ty, body } => {
                let a = self.lift_at(ty, by, cutoff, memo, fuel, depth)?;
                let b = self.lift_at(body, by, up(cutoff)?, memo, fuel, depth)?;
                self.fix(a, b)
            }
            Shape::App { fun, arg } => {
                let a = self.lift_at(fun, by, cutoff, memo, fuel, depth)?;
                let b = self.lift_at(arg, by, cutoff, memo, fuel, depth)?;
                self.app(a, b)
            }
            Shape::Let { ty, val, body } => {
                let a = self.lift_at(ty, by, cutoff, memo, fuel, depth)?;
                let v = self.lift_at(val, by, cutoff, memo, fuel, depth)?;
                let b = self.lift_at(body, by, up(cutoff)?, memo, fuel, depth)?;
                self.let_(a, v, b)
            }
            Shape::Sort(_) | Shape::Const { .. } | Shape::Ctor { .. } | Shape::Rec { .. } => t,
        };
        memo.insert((t.0, by, cutoff), r);
        Ok(r)
    }

    /// `body[arg/0]`: index 0 becomes `arg`, every other free index drops by one.
    pub fn inst(&mut self, body: Tm, arg: Tm, fuel: &mut Fuel) -> Result<Tm, DongError> {
        self.rebind(body, &mut |v| Some(if v == 0 { Sub::Term(arg) } else { Sub::Var(v - 1) }), fuel)
    }

    /// The β-normal form of `t` (no δ, ι or ζ). Terminates on what the law
    /// admits; on anything else `fuel` bounds it.
    pub fn beta_normal(&mut self, t: Tm, fuel: &mut Fuel) -> Result<Tm, DongError> {
        self.beta_at(t, &mut BTreeMap::new(), fuel, 0)
    }

    fn beta_at(&mut self, t: Tm, memo: &mut BTreeMap<u32, Tm>, fuel: &mut Fuel, depth: u32) -> Result<Tm, DongError> {
        if let Some(r) = memo.get(&t.0) {
            return Ok(*r);
        }
        let depth = deeper(depth)?;
        fuel.charge(1)?;
        let r = match self.shape(t) {
            Shape::App { fun, arg } => {
                let f = self.beta_at(fun, memo, fuel, depth)?;
                let a = self.beta_at(arg, memo, fuel, depth)?;
                match self.shape(f) {
                    Shape::Lam { body, .. } => {
                        let redex = self.inst(body, a, fuel)?;
                        self.beta_at(redex, memo, fuel, depth)?
                    }
                    _ => self.app(f, a),
                }
            }
            Shape::Pi { dom, cod } => {
                let a = self.beta_at(dom, memo, fuel, depth)?;
                let b = self.beta_at(cod, memo, fuel, depth)?;
                self.pi(a, b)
            }
            Shape::Lam { dom, body } => {
                let a = self.beta_at(dom, memo, fuel, depth)?;
                let b = self.beta_at(body, memo, fuel, depth)?;
                self.lam(a, b)
            }
            Shape::Fix { ty, body } => {
                let a = self.beta_at(ty, memo, fuel, depth)?;
                let b = self.beta_at(body, memo, fuel, depth)?;
                self.fix(a, b)
            }
            Shape::Let { ty, val, body } => {
                let a = self.beta_at(ty, memo, fuel, depth)?;
                let v = self.beta_at(val, memo, fuel, depth)?;
                let b = self.beta_at(body, memo, fuel, depth)?;
                self.let_(a, v, b)
            }
            Shape::Sort(_) | Shape::Var(_) | Shape::Const { .. } | Shape::Ctor { .. } | Shape::Rec { .. } => t,
        };
        memo.insert(t.0, r);
        Ok(r)
    }

    /// Rewrite every universe level of `t` (sorts and item references).
    pub fn map_levels(
        &mut self,
        t: Tm,
        f: &mut LevelMap<'_>,
        fuel: &mut Fuel,
    ) -> Result<Tm, DongError> {
        self.levels_at(t, f, &mut BTreeMap::new(), fuel, 0)
    }

    fn levels_at(
        &mut self,
        t: Tm,
        f: &mut LevelMap<'_>,
        memo: &mut BTreeMap<u32, Tm>,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<Tm, DongError> {
        if let Some(r) = memo.get(&t.0) {
            return Ok(*r);
        }
        let depth = deeper(depth)?;
        fuel.charge(1)?;
        let all = |ls: &[Level], f: &mut LevelMap<'_>, fuel: &mut Fuel| {
            ls.iter().map(|l| f(l, fuel)).collect::<Result<Vec<Level>, DongError>>()
        };
        let r = match self.shape(t) {
            Shape::Sort(l) => {
                let l = f(l, fuel)?;
                self.sort(l)
            }
            Shape::Var(_) => t,
            Shape::Const { at, levels } => {
                let ls = all(levels, f, fuel)?;
                self.cst(at, &ls)
            }
            Shape::Ctor { at, ctor, levels } => {
                let ls = all(levels, f, fuel)?;
                self.ctor(at, ctor, &ls)
            }
            Shape::Rec { at, levels } => {
                let ls = all(levels, f, fuel)?;
                self.rec(at, &ls)
            }
            Shape::Pi { dom, cod } => {
                let a = self.levels_at(dom, f, memo, fuel, depth)?;
                let b = self.levels_at(cod, f, memo, fuel, depth)?;
                self.pi(a, b)
            }
            Shape::Lam { dom, body } => {
                let a = self.levels_at(dom, f, memo, fuel, depth)?;
                let b = self.levels_at(body, f, memo, fuel, depth)?;
                self.lam(a, b)
            }
            Shape::Fix { ty, body } => {
                let a = self.levels_at(ty, f, memo, fuel, depth)?;
                let b = self.levels_at(body, f, memo, fuel, depth)?;
                self.fix(a, b)
            }
            Shape::App { fun, arg } => {
                let a = self.levels_at(fun, f, memo, fuel, depth)?;
                let b = self.levels_at(arg, f, memo, fuel, depth)?;
                self.app(a, b)
            }
            Shape::Let { ty, val, body } => {
                let a = self.levels_at(ty, f, memo, fuel, depth)?;
                let v = self.levels_at(val, f, memo, fuel, depth)?;
                let b = self.levels_at(body, f, memo, fuel, depth)?;
                self.let_(a, v, b)
            }
        };
        memo.insert(t.0, r);
        Ok(r)
    }

    /// Substitute `args[p]` for universe parameter `p` throughout `t`.
    pub fn inst_levels(&mut self, t: Tm, args: &[Level], fuel: &mut Fuel) -> Result<Tm, DongError> {
        self.map_levels(t, &mut |l, fuel| l.instantiate(args, fuel).map_err(DongError::from), fuel)
    }

    // ------------------------------------------------------------ leaving the desk

    fn cone(&self, roots: &[Tm]) -> Vec<bool> {
        let mut marked = vec![false; self.nodes.len()];
        let mut stack: Vec<u32> = roots.iter().map(|t| t.0).collect();
        while let Some(i) = stack.pop() {
            if core::mem::replace(&mut marked[i as usize], true) {
                continue;
            }
            self.nodes[i as usize].visit_locals(&mut |c| stack.push(c.0));
        }
        marked
    }

    /// Every item the terms `roots` name, in first-use order of the pool.
    pub fn cited(&self, roots: &[Tm]) -> Vec<ItemAt> {
        let marked = self.cone(roots);
        let mut seen = vec![false; self.imports.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            if marked[i] {
                node.visit_imports(&mut |k| seen[k.0 as usize] = true);
            }
        }
        (0..self.imports.len()).filter(|k| seen[*k]).map(|k| self.at(ImportIdx(k as u16))).collect()
    }

    /// The wall and stratum an item built from `roots` must declare: the join
    /// of the walls, and the highest stratum, of every item it names. An item
    /// that names an `In` item cannot be sealed into a derived unit.
    pub fn standing(&self, view: View<'_>, roots: &[Tm]) -> Result<(Wall, u16), DongError> {
        let (mut wall, mut stratum) = (Wall::LI, 0u16);
        for at in self.cited(roots) {
            let m = view.item_meta(at.face, at.item).ok_or(DongError::UnknownItem(at))?;
            if m.reach != Reach::Out {
                return Err(DongError::InteriorItem(at));
            }
            wall = wall.join(m.wall);
            stratum = stratum.max(m.stratum);
        }
        Ok((wall, stratum))
    }

    /// Seal `items` into a candidate unit for the law: only the nodes and
    /// imports they reach leave the desk.
    pub fn seal(&self, items: &[Draft]) -> Result<CandidateZi<Xing>, DongError> {
        if self.overflow {
            return Err(DongError::Capacity);
        }
        let mut roots = Vec::new();
        for it in items {
            roots.push(it.sig);
            if let DraftBody::Shown(b) | DraftBody::Hidden(b) = it.body {
                roots.push(b);
            }
        }
        let marked = self.cone(&roots);
        let mut yun: Yun<Xing> = Yun::new();
        let mut map = vec![Local(u32::MAX); self.nodes.len()];
        let mut imap: BTreeMap<u16, ImportIdx> = BTreeMap::new();
        for (i, node) in self.nodes.iter().enumerate() {
            if !marked[i] {
                continue;
            }
            let mut node = node.clone();
            node.remap_locals(&mut |l| map[l.0 as usize]);
            node.remap_imports(&mut |k| {
                *imap.entry(k.0).or_insert_with(|| {
                    let imp = self.imports[k.0 as usize];
                    yun.add_import(imp.face, imp.item)
                })
            });
            map[i] = yun.push_node(node);
        }
        let at = |t: Tm| map[t.0 as usize];
        for it in items {
            yun.add_item(ItemMeta {
                sig: at(it.sig),
                body: match it.body {
                    DraftBody::Shown(b) => Body::Shown(at(b)),
                    DraftBody::Hidden(b) => Body::Hidden(at(b)),
                    DraftBody::Posited => Body::Posited,
                },
                role: it.role,
                reach: it.reach,
                wall: it.wall,
                stratum: it.stratum,
                univ_params: it.univ_params,
            });
        }
        Ok(yun.close(FORMAT_VERSION, <WenLiLaw as Law<Xing>>::LAW_ID)?)
    }
}
