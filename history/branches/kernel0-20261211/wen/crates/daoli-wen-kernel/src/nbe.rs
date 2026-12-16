//! Values, closures, evaluation, weak-head reduction, conversion and read-back
//! (SPEC-0 §2.1, rules 2.1–2.3).
//!
//! Adapted from `daoli-wen-li/src/nbe.rs` (the sharing-preserving evaluator):
//! values use de Bruijn levels, a closure keeps the environment it was made in
//! (so nothing is ever shifted or substituted), a neutral's arguments are a
//! persistent list (`Spine`), and every shared edge frees what it alone owns
//! through one worklist, so dropping a value of any depth uses O(1) native
//! stack. What changed: the seven terms of law v1 (a reference is one head,
//! (face, selector, levels); no self node, no `Fix`), syntax lives in shared
//! arenas (`Rc<Terms>`: an item's own node table, or a family's derived
//! terms), and the outcomes are this crate's (`Reason`).
//!
//! Conversion is β ζ δ ι and Π-η with level equality, nothing more: no proof
//! irrelevance, no K, no Σ-η, no structural η, no cumulativity (rule 2.1). δ
//! unfolds only shown definitions (rule 4.1); ι fires only on a constructor of
//! the same family with all `p + n` arguments (rule 3.9).

use std::rc::Rc;

use crate::budget::{Fuel, MAX_NESTING};
use crate::law::Digest;
use crate::level::{level_eq, Level};
use crate::reason::Reason;
use crate::term::{Node, Selector, TermId, Terms};

pub(crate) type R<T> = Result<T, Reason>;

/// How to read a node: the arena it lives in, and the universe instantiation
/// (`None`: the levels are final as written).
#[derive(Debug)]
pub(crate) struct Scope {
    pub terms: Rc<Terms>,
    pub lvls: Option<Rc<[Level]>>,
}

impl Scope {
    pub fn new(terms: Rc<Terms>, lvls: Option<Rc<[Level]>>) -> Rc<Scope> {
        Rc::new(Scope { terms, lvls })
    }
}

/// A persistent environment (index 0 = innermost).
#[derive(Clone, Debug, Default)]
pub(crate) struct Env(Option<Rc<(Val, Env)>>);

impl Env {
    pub fn push(&self, v: Val) -> Env {
        Env(Some(Rc::new((v, self.clone()))))
    }
    pub fn get(&self, i: u32) -> Option<&Val> {
        let mut cur = self.0.as_ref()?;
        for _ in 0..i {
            cur = cur.1 .0.as_ref()?;
        }
        Some(&cur.0)
    }
}

/// The arguments of a neutral (last argument outermost): cloning and pushing
/// are O(1) and share every earlier argument.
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
        Spine {
            len,
            last: Some(Rc::new((self, v))),
        }
    }

    /// The arguments, first to last.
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

/// A reference head: (face, selector, levels), levels already instantiated.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct RefHead {
    pub face: Digest,
    pub sel: Selector,
    pub levels: Rc<[Level]>,
}

#[derive(Clone, Debug)]
pub(crate) enum Head {
    /// A bound variable, by de Bruijn level.
    Var(u32),
    Ref(Rc<RefHead>),
}

#[derive(Clone, Debug)]
pub(crate) struct Clo {
    pub sc: Rc<Scope>,
    pub env: Env,
    pub node: TermId,
}

pub(crate) fn fresh(l: u32) -> Val {
    Val::Neu(Head::Var(l), Spine::default())
}

// ---------------------------------------------------------------- freeing
// (copied from `daoli-wen-li/src/nbe.rs`, without the telescope and `Fix` cases)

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
        Edge {
            rc: Rc::clone(&self.rc),
        }
    }
}

impl<X: Cut> std::ops::Deref for Edge<X> {
    type Target = X;
    fn deref(&self) -> &X {
        &self.rc
    }
}

impl<X: Cut> Cut for Edge<X> {
    fn cut(&mut self, stack: &mut Vec<Val>) {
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
            stack.push(std::mem::replace(self, Val::Sort(Level::Zero)));
        }
    }
}

impl Cut for Clo {
    fn cut(&mut self, stack: &mut Vec<Val>) {
        self.env.cut(stack);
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

/// Drop every value on `stack`, and everything only they own, in a loop.
fn reap(mut stack: Vec<Val>) {
    while let Some(mut v) = stack.pop() {
        match &mut v {
            Val::Sort(_) => {}
            Val::Pi(d, c) | Val::Lam(d, c) => {
                d.cut(&mut stack);
                c.cut(&mut stack);
            }
            Val::Neu(_, sp) => sp.cut(&mut stack),
        }
    }
}

// ---------------------------------------------------------------- globals

/// What the checker knows about a constant, as a citer may see it (rule 4.3).
#[derive(Clone, Debug)]
pub(crate) enum Const {
    /// A definition: its signature, and its body only when shown.
    Def {
        universes: u32,
        terms: Rc<Terms>,
        sig: TermId,
        body: Option<TermId>,
    },
    Posit {
        universes: u32,
        terms: Rc<Terms>,
        sig: TermId,
    },
    Family(Rc<FamInfo>),
}

/// A family's derived constants (rule 3.3), as terms in one arena. The family
/// type is always there; the constructors and the recursor only where they
/// may be named: a shown family in the environment, or any family in the
/// private environment of its own admission (rule 3.13).
#[derive(Debug)]
pub(crate) struct FamInfo {
    pub universes: u32,
    pub params: usize,
    pub indices: usize,
    pub arena: Rc<Terms>,
    pub ty: TermId,
    pub ctors: Option<Vec<CtorInfo>>,
    pub rec: Option<RecInfo>,
}

#[derive(Clone, Debug)]
pub(crate) struct CtorInfo {
    pub ty: TermId,
    pub fields: usize,
    /// The ι reduct `m_c f̄ ḡ` over the scope `ā, M, m̄, f̄`, in the recursor's
    /// level parameters (rule 3.9).
    pub iota: TermId,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RecInfo {
    pub ty: TermId,
    pub large: bool,
}

impl FamInfo {
    pub fn rec_universes(&self) -> Option<u64> {
        self.rec.map(|r| u64::from(self.universes) + r.large as u64)
    }
}

/// Resolves a face to what a citer may see of it.
pub(crate) trait Lookup {
    fn konst(&self, face: &Digest) -> Option<&Const>;
}

// ---------------------------------------------------------------- the machine

/// Run `$e` one nesting level deeper (charges one step, bounds native recursion).
macro_rules! nest {
    ($s:ident, $e:expr) => {{
        $s.enter()?;
        let r = $e;
        $s.depth -= 1;
        r
    }};
}
pub(crate) use nest;

pub(crate) struct Machine<'a, 'f> {
    pub look: &'a dyn Lookup,
    /// The generated constants of the family under admission (rule 3.13's
    /// `E⁺`), named by its face; they shadow the environment's entry for it.
    pub private: Option<(Digest, Const)>,
    pub fuel: &'f mut Fuel,
    pub depth: u32,
}

impl<'a, 'f> Machine<'a, 'f> {
    pub fn new(look: &'a dyn Lookup, fuel: &'f mut Fuel) -> Self {
        Machine {
            look,
            private: None,
            fuel,
            depth: 0,
        }
    }

    pub fn tick(&mut self) -> R<()> {
        self.fuel.charge(1)
    }

    pub fn enter(&mut self) -> R<()> {
        self.tick()?;
        self.depth += 1;
        if self.depth > MAX_NESTING {
            self.depth -= 1;
            Err(Reason::Limit)
        } else {
            Ok(())
        }
    }

    pub fn konst(&self, face: &Digest) -> Option<&Const> {
        match &self.private {
            Some((f, c)) if f == face => Some(c),
            _ => self.look.konst(face),
        }
    }

    fn family(&self, face: &Digest) -> Option<Rc<FamInfo>> {
        match self.konst(face)? {
            Const::Family(f) => Some(f.clone()),
            _ => None,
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

    pub fn eval(&mut self, sc: &Rc<Scope>, env: &Env, t: TermId) -> R<Val> {
        nest!(self, self.eval_(sc, env, t))
    }

    fn eval_(&mut self, sc: &Rc<Scope>, env: &Env, t: TermId) -> R<Val> {
        Ok(match sc.terms.get(t) {
            Node::Sort(l) => Val::Sort(self.inst_lvl(sc, l)?),
            // Scopes are checked when bytes are decoded, and derived terms are
            // built in scope; an unbound variable is an internal fault.
            Node::Var(i) => env.get(*i).cloned().ok_or(Reason::Limit)?,
            Node::Ref {
                face,
                selector,
                levels,
            } => {
                let levels = self.inst_lvls(sc, levels)?;
                Val::Neu(
                    Head::Ref(Rc::new(RefHead {
                        face: *face,
                        sel: *selector,
                        levels,
                    })),
                    Spine::default(),
                )
            }
            Node::Pi(dom, cod) => {
                let d = self.eval(sc, env, *dom)?;
                Val::Pi(
                    Edge::new(d),
                    Clo {
                        sc: sc.clone(),
                        env: env.clone(),
                        node: *cod,
                    },
                )
            }
            Node::Lam(dom, body) => {
                let d = self.eval(sc, env, *dom)?;
                Val::Lam(
                    Edge::new(d),
                    Clo {
                        sc: sc.clone(),
                        env: env.clone(),
                        node: *body,
                    },
                )
            }
            Node::App(..) => {
                // A spine is evaluated iteratively: head first, then arguments.
                let mut args = Vec::new();
                let mut h = t;
                while let Node::App(f, a) = sc.terms.get(h) {
                    args.push(*a);
                    h = *f;
                }
                let mut f = self.eval(sc, env, h)?;
                for a in args.into_iter().rev() {
                    let av = self.eval(sc, env, a)?;
                    f = self.apply(f, av)?;
                }
                f
            }
            Node::Let(_, val, body) => {
                let v = self.eval(sc, env, *val)?;
                self.eval(sc, &env.push(v), *body)?
            }
        })
    }

    /// β: apply a value (neutral spines grow in O(1); ι waits for `whnf`).
    pub fn apply(&mut self, f: Val, a: Val) -> R<Val> {
        match f {
            Val::Lam(_, c) => self.inst(&c, a),
            Val::Neu(h, sp) => Ok(Val::Neu(h, sp.push(a))),
            // Only on ill-typed input (rule 2.1 leaves the answer open).
            _ => Err(Reason::Type),
        }
    }

    pub fn apply_all(&mut self, mut f: Val, args: &[Val]) -> R<Val> {
        for a in args {
            f = self.apply(f, a.clone())?;
        }
        Ok(f)
    }

    pub fn inst(&mut self, c: &Clo, x: Val) -> R<Val> {
        self.eval(&c.sc, &c.env.push(x), c.node)
    }

    /// Weak-head normal form: δ on shown definitions, ι on recursors.
    pub fn whnf(&mut self, v: Val) -> R<Val> {
        nest!(self, self.whnf_(v))
    }

    fn whnf_(&mut self, mut v: Val) -> R<Val> {
        loop {
            self.tick()?;
            let next = match &v {
                Val::Neu(Head::Ref(r), sp) => match r.sel {
                    Selector::Item => match self.unfold(&r.face) {
                        Some((terms, body)) => {
                            let sc = Scope::new(terms, Some(r.levels.clone()));
                            let f = self.eval(&sc, &Env::default(), body)?;
                            Some(self.apply_all(f, &sp.to_vec())?)
                        }
                        None => None,
                    },
                    Selector::Rec => self.iota(r, &sp.to_vec())?,
                    Selector::Ctor(_) => None,
                },
                _ => None,
            };
            match next {
                Some(n) => v = n,
                None => return Ok(v),
            }
        }
    }

    /// The body δ unfolds to: shown definitions only (rule 4.1).
    fn unfold(&self, face: &Digest) -> Option<(Rc<Terms>, TermId)> {
        match self.konst(face)? {
            Const::Def {
                terms,
                body: Some(b),
                ..
            } => Some((terms.clone(), *b)),
            _ => None,
        }
    }

    /// ι (rule 3.9): `rec ā M m̄ ī (c ā′ t̄) ē ⇝ m_c t̄ ḡ ē`, only when the major
    /// premise's weak-head normal form is a constructor of the same family
    /// with all `p + n` arguments.
    pub fn iota(&mut self, r: &RefHead, sp: &[Val]) -> R<Option<Val>> {
        let Some(info) = self.family(&r.face) else {
            return Ok(None);
        };
        let (Some(ctors), Some(_)) = (&info.ctors, &info.rec) else {
            return Ok(None);
        };
        let (p, c, m) = (info.params, ctors.len(), info.indices);
        let major = p + 1 + c + m;
        if sp.len() <= major {
            return Ok(None);
        }
        let Val::Neu(Head::Ref(h), cargs) = self.whnf(sp[major].clone())? else {
            return Ok(None);
        };
        let Selector::Ctor(k) = h.sel else {
            return Ok(None);
        };
        let Some(ct) = ctors.get(k as usize) else {
            return Ok(None);
        };
        if h.face != r.face || cargs.len() != p + ct.fields {
            return Ok(None);
        }
        // The template's scope: ā, M, m̄ (the recursor's own), then the
        // constructor's fields t̄ (its ā′ are not looked at).
        let mut env = Env::default();
        for v in &sp[..p + 1 + c] {
            env = env.push(v.clone());
        }
        for v in cargs.to_vec().into_iter().skip(p) {
            env = env.push(v);
        }
        let sc = Scope::new(info.arena.clone(), Some(r.levels.clone()));
        let reduct = self.eval(&sc, &env, ct.iota)?;
        Ok(Some(self.apply_all(reduct, &sp[major + 1..])?))
    }

    // ------------------------------------------------------------ conversion

    /// Definitional equality at binder depth `d` (rules 2.1, 2.2).
    pub fn conv(&mut self, d: u32, a: Val, b: Val) -> R<bool> {
        nest!(self, self.conv_(d, a, b))
    }

    fn conv_(&mut self, d: u32, a: Val, b: Val) -> R<bool> {
        // Lazy δ: the same unfoldable head with convertible arguments.
        if let (Val::Neu(Head::Ref(r1), s1), Val::Neu(Head::Ref(r2), s2)) = (&a, &b) {
            if r1.face == r2.face
                && r1.sel == Selector::Item
                && r2.sel == Selector::Item
                && s1.len() == s2.len()
                && self.unfold(&r1.face).is_some()
                && self.lvls_eq(&r1.levels, &r2.levels)?
                && self.spines_eq(d, s1, s2)?
            {
                return Ok(true);
            }
        }
        let a = self.whnf(a)?;
        let b = self.whnf(b)?;
        match (a, b) {
            (Val::Sort(x), Val::Sort(y)) => self.lvl_eq(&x, &y),
            (Val::Pi(d1, c1), Val::Pi(d2, c2)) | (Val::Lam(d1, c1), Val::Lam(d2, c2)) => {
                if !self.conv(d, (*d1).clone(), (*d2).clone())? {
                    return Ok(false);
                }
                let p = self.inst(&c1, fresh(d))?;
                let q = self.inst(&c2, fresh(d))?;
                self.conv(d + 1, p, q)
            }
            // Π-η: a λ against anything that is not a λ.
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
            (Val::Neu(h1, s1), Val::Neu(h2, s2)) => Ok(s1.len() == s2.len()
                && self.head_eq(&h1, &h2)?
                && self.spines_eq(d, &s1, &s2)?),
            _ => Ok(false),
        }
    }

    /// Heads compare by face only (rule 2.2): same variable; or same face,
    /// same selector, levels equal one by one.
    fn head_eq(&mut self, h1: &Head, h2: &Head) -> R<bool> {
        match (h1, h2) {
            (Head::Var(a), Head::Var(b)) => Ok(a == b),
            (Head::Ref(r1), Head::Ref(r2)) => {
                Ok(r1.face == r2.face && r1.sel == r2.sel && self.lvls_eq(&r1.levels, &r2.levels)?)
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

    /// Read a value back to syntax in `out` at binder depth `d` (β-normal at
    /// the head; δ and ι are not forced).
    pub fn quote(&mut self, out: &mut Terms, d: u32, v: &Val) -> R<TermId> {
        nest!(self, self.quote_(out, d, v))
    }

    fn quote_(&mut self, out: &mut Terms, d: u32, v: &Val) -> R<TermId> {
        // `try_push`: a read-back too large for the arena's ids is
        // `unsupported.limit`, not a panic.
        Ok(match v {
            Val::Sort(l) => out.try_push(Node::Sort(l.clone()))?,
            Val::Pi(a, c) | Val::Lam(a, c) => {
                let dom = self.quote(out, d, a)?;
                let b = self.inst(c, fresh(d))?;
                let inner = self.quote(out, d + 1, &b)?;
                match v {
                    Val::Pi(..) => out.try_push(Node::Pi(dom, inner))?,
                    _ => out.try_push(Node::Lam(dom, inner))?,
                }
            }
            Val::Neu(h, sp) => {
                let mut f = match h {
                    Head::Var(l) => out.try_push(Node::Var(d.checked_sub(l + 1).ok_or(Reason::Limit)?))?,
                    Head::Ref(r) => out.try_push(Node::Ref {
                        face: r.face,
                        selector: r.sel,
                        levels: r.levels.to_vec(),
                    })?,
                };
                for a in &sp.to_vec() {
                    let arg = self.quote(out, d, a)?;
                    f = out.try_push(Node::App(f, arg))?;
                }
                f
            }
        })
    }
}
