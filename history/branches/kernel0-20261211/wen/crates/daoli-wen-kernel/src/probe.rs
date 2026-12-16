//! The two read-only probes (SPEC-0 rules 2.1, 12.11, §12.3): `infer_closed`
//! and `conv_closed`, against a snapshot, changing nothing.
//!
//! A probe record is decoded (`codec`), its terms are type-checked by the
//! checker (`check`, `nbe`), and then:
//!
//! - `infer_closed` answers the value of the function `ty` of §12.3, not a
//!   form of the checker's choosing: the typing table of rule 1.8 read
//!   literally as a function, with a weak-head normaliser that takes the one
//!   head step there is (β, ζ, a let-bound variable, δ on a shown definition,
//!   ι on a recursor with every argument up to its major premise), with
//!   substitution and shifting that only renumber variables, and levels as
//!   built, never normalised. The value is written as a canonical probe
//!   record; when it cannot be written (a level deeper than 256, …) the
//!   answer is "accepted, unrepresentable".
//! - `conv_closed` asks the three questions of rule 2.1 in order, each about
//!   two terms of one type: are the two types' sorts' levels equal; are the
//!   two types convertible in that sort; are the two terms convertible.
//!
//! Before any fuel is spent, every face the record names is resolved in the
//! snapshot: a probe naming an absent face is `refused.unresolved` whatever
//! its budget (the ruling of the two keys' comparison).
//!
//! `ty` is computed in its own arena by an iterative engine (`Ty`): every node
//! it builds is charged one step of fuel (and one per level argument), every
//! head step one more; nesting (a major premise's normal form, a Π's domain)
//! is bounded by [`MAX_NESTING`]; levels it builds deeper than
//! [`MAX_COMPUTED_LEVEL_DEPTH`] are `unsupported.limit`, this implementation's
//! limit (such a value could not be written anyway). The levels it builds
//! share subtrees, so the written answer can be exponentially longer than the
//! value held: it is sized over distinct nodes before it is written, and an
//! answer longer than the probe-record limit is `unsupported.limit`.

use std::collections::HashMap;
use std::rc::Rc;

use crate::budget::{Fuel, MAX_COMPUTED_LEVEL_DEPTH, MAX_NESTING};
use crate::bytes::{put_string, put_u64, Reader};
use crate::check::Ctx;
use crate::codec::{decode_probe_record, encode_probe_record_within};
use crate::env::Environment;
use crate::frame::Op;
use crate::law::Digest;
use crate::level::{level_eq, Level};
use crate::nbe::{Const, Env, Lookup, Machine, Scope, R};
use crate::receipt::{check_reason, ReceiptOutcome};
use crate::reason::Reason;
use crate::store::OpLimits;
use crate::term::{Node, Selector, TermId, Terms};

pub use crate::codec::encode_probe_record as encode_record;

/// The answer of `conv_closed` (§12.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConvAnswer {
    /// `0x00`: of one type, not convertible.
    NotConvertible,
    /// `0x01`: of one type, convertible.
    Convertible,
    /// `0x02`: the types differ.
    TypesDiffer,
}

impl ConvAnswer {
    pub fn byte(self) -> u8 {
        match self {
            ConvAnswer::NotConvertible => 0x00,
            ConvAnswer::Convertible => 0x01,
            ConvAnswer::TypesDiffer => 0x02,
        }
    }
}

/// An accepted probe's payload (§12.3).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ProbePayload {
    /// `infer_closed`: `0x00` and the canonical record (`q = 1`) of `ty`.
    Type(Vec<u8>),
    /// `infer_closed`: `0x01`, the type cannot be written.
    Unrepresentable,
    /// `conv_closed`: one byte.
    Conv(ConvAnswer),
    /// As read from a reply whose operation is not known: the payload's bytes
    /// (`0x01` alone is "unrepresentable" for `infer_closed` and "convertible"
    /// for `conv_closed`).
    Raw(Vec<u8>),
}

/// A probe answer (§12.3): `u8 outcome ‖ reason ‖ u64 used ‖ payload`, the
/// payload only on acceptance. `used` is recorded, not checked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProbeAnswer {
    pub outcome: ReceiptOutcome,
    pub reason: String,
    pub used: u64,
    pub payload: Option<ProbePayload>,
}

impl ProbeAnswer {
    /// The answer's bytes (§12.3). Refuses, with the decoder's reason, every
    /// answer that [`ProbeAnswer::decode`] would refuse (read as the
    /// operation its payload belongs to): a reason the outcome does not
    /// allow, a payload on anything but acceptance, none on acceptance, a
    /// type record that is not a canonical record of one closed term.
    pub fn encode(&self) -> Result<Vec<u8>, Reason> {
        if u32::try_from(self.reason.len()).is_err() {
            return Err(Reason::Bound);
        }
        let mut out = vec![self.outcome.byte()];
        put_string(&mut out, &self.reason);
        put_u64(&mut out, self.used);
        let op = match &self.payload {
            None => None,
            Some(ProbePayload::Type(record)) => {
                out.push(0x00);
                out.extend_from_slice(record);
                Some(Op::InferClosed)
            }
            Some(ProbePayload::Unrepresentable) => {
                out.push(0x01);
                Some(Op::InferClosed)
            }
            Some(ProbePayload::Conv(a)) => {
                out.push(a.byte());
                Some(Op::ConvClosed)
            }
            Some(ProbePayload::Raw(b)) => {
                out.extend_from_slice(b);
                None
            }
        };
        ProbeAnswer::decode(&out, op)?;
        Ok(out)
    }

    /// Read an answer; with `op`, the payload is read as that operation's
    /// (a type record is decoded and checked), without it kept as bytes. In
    /// the order of the fields: the outcome byte outside its list is
    /// `malformed.tag`; the reason above 4 096 bytes `malformed.bound`, not
    /// ASCII `malformed.utf8`, not a reason the outcome allows (an item-level
    /// code of that outcome, empty on acceptance) `malformed.tag`; then a
    /// payload on anything but acceptance is `malformed.trailing`, a missing
    /// one on acceptance `malformed.truncated`.
    pub fn decode(bytes: &[u8], op: Option<Op>) -> Result<ProbeAnswer, Reason> {
        let mut r = Reader::new(bytes);
        let outcome = ReceiptOutcome::from_byte(r.u8()?).ok_or(Reason::Tag)?;
        let reason = r.string()?;
        if !reason.is_ascii() {
            return Err(Reason::Utf8);
        }
        check_reason(outcome, &reason)?;
        let used = r.u64()?;
        let rest = r.take(r.remaining())?;
        let payload = if outcome != ReceiptOutcome::Accept {
            if !rest.is_empty() {
                return Err(Reason::Trailing);
            }
            None
        } else {
            Some(match op {
                None if rest.is_empty() => return Err(Reason::Truncated),
                None => ProbePayload::Raw(rest.to_vec()),
                Some(Op::ConvClosed) => match rest {
                    [0x00] => ProbePayload::Conv(ConvAnswer::NotConvertible),
                    [0x01] => ProbePayload::Conv(ConvAnswer::Convertible),
                    [0x02] => ProbePayload::Conv(ConvAnswer::TypesDiffer),
                    [] => return Err(Reason::Truncated),
                    [_] => return Err(Reason::Tag),
                    _ => return Err(Reason::Trailing),
                },
                Some(_) => match rest.split_first() {
                    Some((0x00, record)) => {
                        decode_probe_record(record, 1)?;
                        ProbePayload::Type(record.to_vec())
                    }
                    Some((0x01, [])) => ProbePayload::Unrepresentable,
                    Some((0x01, _)) => return Err(Reason::Trailing),
                    Some(_) => return Err(Reason::Tag),
                    None => return Err(Reason::Truncated),
                },
            })
        };
        Ok(ProbeAnswer {
            outcome,
            reason,
            used,
            payload,
        })
    }

    fn not_accepted(reason: Reason, used: u64) -> ProbeAnswer {
        ProbeAnswer {
            outcome: ReceiptOutcome::of(Err(reason)),
            reason: reason.code().to_string(),
            used,
            payload: None,
        }
    }
}

/// Answer a probe on the snapshot `env` with `budget`, in this order: the
/// record's length against the probe limit, before it is decoded
/// (`unsupported.size`, rule 8.20 item 3); the record decoded to the end
/// (`malformed.*`); every face the record names resolved in the snapshot,
/// before any fuel is spent (`refused.unresolved` even with a zero budget:
/// the ruling of the two keys' comparison); then typing and the question,
/// with fuel.
pub(crate) fn answer(env: &Environment, op: Op, record: &[u8], limits: &OpLimits, budget: u64) -> ProbeAnswer {
    if record.len() > limits.probe {
        return ProbeAnswer::not_accepted(Reason::Size, 0);
    }
    let arity = if op == Op::ConvClosed { 2 } else { 1 };
    let (terms, roots) = match decode_probe_record(record, arity) {
        Ok(x) => x,
        Err(r) => return ProbeAnswer::not_accepted(r, 0),
    };
    let unresolved = terms.nodes().iter().any(|n| match n {
        Node::Ref { face, .. } => !env.contains(face),
        _ => false,
    });
    if unresolved {
        return ProbeAnswer::not_accepted(Reason::Unresolved, 0);
    }
    let mut fuel = Fuel::new(budget);
    let result = match op {
        Op::ConvClosed => conv_closed(env, terms, roots[0], roots[1], &mut fuel).map(ProbePayload::Conv),
        _ => infer_closed(env, terms, roots[0], &mut fuel, limits.probe),
    };
    match result {
        Ok(p) => ProbeAnswer {
            outcome: ReceiptOutcome::Accept,
            reason: String::new(),
            used: fuel.used(),
            payload: Some(p),
        },
        Err(r) => ProbeAnswer::not_accepted(r, fuel.used()),
    }
}

/// `ty` of the closed term `t`, written as a record of at most `room` bytes.
///
/// A computed type shares its subterms and its levels: a level of depth at
/// most 256 can have exponentially many paths, and its written form is the
/// tree (levels are written as built, never normalised). The record is
/// therefore sized over distinct nodes before anything is expanded, and an
/// answer longer than this implementation's probe-record limit (the longest
/// record it reads, rule 8.20) is `unsupported.limit`: a limit of this
/// implementation, stated in its version, not a format bound (a value over a
/// format bound is "accepted, unrepresentable", §12.3).
fn infer_closed(env: &Environment, terms: Terms, t: TermId, fuel: &mut Fuel, room: usize) -> R<ProbePayload> {
    let terms = Rc::new(terms);
    {
        // Typing first: an ill-typed term or an unresolved reference is refused.
        let mut mx = Machine::new(env, fuel);
        let sc = Scope::new(terms.clone(), None);
        mx.infer(&sc, &Ctx::default(), t)?;
    }
    let mut ty = Ty::new(env, fuel);
    let t = ty.import(&terms, t, None)?;
    let a = ty.ty(&mut Vec::new(), t)?;
    Ok(match encode_probe_record_within(&ty.out, &[a], room) {
        Ok(record) => ProbePayload::Type(record),
        // A value the format cannot write (rule 8.20 item 1).
        Err(Reason::LevelDepth | Reason::Bound | Reason::Noncanonical) => ProbePayload::Unrepresentable,
        Err(r) => return Err(if r.outcome() == crate::reason::Outcome::Malformed { Reason::Limit } else { r }),
    })
}

fn conv_closed(env: &Environment, terms: Terms, t1: TermId, t2: TermId, fuel: &mut Fuel) -> R<ConvAnswer> {
    let terms = Rc::new(terms);
    let mut mx = Machine::new(env, fuel);
    let sc = Scope::new(terms, None);
    let cx = Ctx::default();
    let a = mx.infer(&sc, &cx, t1)?;
    let b = mx.infer(&sc, &cx, t2)?;
    // The sorts of the two types: read the types back and take their sorts.
    let mut q = Terms::new();
    let qa = mx.quote(&mut q, 0, &a)?;
    let qb = mx.quote(&mut q, 0, &b)?;
    let qs = Scope::new(Rc::new(q), None);
    let la = mx.sort_of(&qs, &cx, qa)?;
    let lb = mx.sort_of(&qs, &cx, qb)?;
    // 1. The levels of the two sorts (rule 1.5).
    if !level_eq(&la, &lb, mx.fuel)? {
        return Ok(ConvAnswer::TypesDiffer);
    }
    // 2. The two types, as two terms of `Sort a`.
    if !mx.conv(0, a, b)? {
        return Ok(ConvAnswer::TypesDiffer);
    }
    // 3. The two terms, as two terms of `A`.
    let v1 = mx.eval(&sc, &Env::default(), t1)?;
    let v2 = mx.eval(&sc, &Env::default(), t2)?;
    Ok(if mx.conv(0, v1, v2)? {
        ConvAnswer::Convertible
    } else {
        ConvAnswer::NotConvertible
    })
}

// ------------------------------------------------------------------ the function ty

/// A binder of the context: its type (valid in the context before it) and,
/// for a `let`, its value.
type Binder = (TermId, Option<TermId>);

/// The engine of `ty` and its `whnf` (§12.3), over one arena of its own.
pub(crate) struct Ty<'a, 'f> {
    look: &'a dyn Lookup,
    pub out: Terms,
    /// Loose bound of every node of `out` (as in `codec::loose_bounds`):
    /// subterms with no free variable at or above a cutoff are shared, not
    /// copied, by shifting and substitution.
    lb: Vec<u64>,
    fuel: &'f mut Fuel,
    depth: u32,
}

impl<'a, 'f> Ty<'a, 'f> {
    pub fn new(look: &'a dyn Lookup, fuel: &'f mut Fuel) -> Self {
        Ty {
            look,
            out: Terms::new(),
            lb: Vec::new(),
            fuel,
            depth: 0,
        }
    }

    fn node(&mut self, n: Node) -> R<TermId> {
        let levels = match &n {
            Node::Ref { levels, .. } => levels.len() as u64,
            _ => 0,
        };
        self.fuel.charge(1 + levels)?;
        let at = |t: &TermId| self.lb[t.0 as usize];
        let lb = match &n {
            Node::Sort(_) | Node::Ref { .. } => 0,
            Node::Var(i) => u64::from(*i) + 1,
            Node::App(a, b) => at(a).max(at(b)),
            Node::Pi(a, b) | Node::Lam(a, b) => at(a).max(at(b).saturating_sub(1)),
            Node::Let(a, b, c) => at(a).max(at(b)).max(at(c).saturating_sub(1)),
        };
        let id = self.out.try_push(n)?;
        self.lb.push(lb);
        Ok(id)
    }

    fn level(&mut self, l: Level) -> R<Level> {
        if l.depth_capped(MAX_COMPUTED_LEVEL_DEPTH) > MAX_COMPUTED_LEVEL_DEPTH {
            return Err(Reason::Limit);
        }
        Ok(l)
    }

    fn enter(&mut self) -> R<()> {
        self.fuel.charge(1)?;
        self.depth += 1;
        if self.depth > MAX_NESTING {
            self.depth -= 1;
            return Err(Reason::Limit);
        }
        Ok(())
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    /// Copy `id` of `src` into the arena, with every level parameter
    /// replaced by `levels` (when given), simultaneously.
    pub fn import(&mut self, src: &Terms, id: TermId, levels: Option<&[Level]>) -> R<TermId> {
        let mut done: HashMap<u32, TermId> = HashMap::new();
        let mut stack = vec![(id, false)];
        while let Some((n, expanded)) = stack.pop() {
            if done.contains_key(&n.0) {
                continue;
            }
            let node = src.get(n);
            if !expanded {
                stack.push((n, true));
                for (c, _) in node.children() {
                    if !done.contains_key(&c.0) {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let lv = |l: &Level, fuel: &mut Fuel| -> R<Level> {
                match levels {
                    None => Ok(l.clone()),
                    Some(ls) => l.instantiate(ls, fuel),
                }
            };
            let g = |c: &TermId| done[&c.0];
            let new = match node {
                Node::Sort(l) => {
                    let l = lv(l, self.fuel)?;
                    Node::Sort(l)
                }
                Node::Var(i) => Node::Var(*i),
                Node::Ref {
                    face,
                    selector,
                    levels: ls,
                } => {
                    let mut out = Vec::with_capacity(ls.len());
                    for l in ls {
                        out.push(lv(l, self.fuel)?);
                    }
                    Node::Ref {
                        face: *face,
                        selector: *selector,
                        levels: out,
                    }
                }
                Node::Pi(a, b) => Node::Pi(g(a), g(b)),
                Node::Lam(a, b) => Node::Lam(g(a), g(b)),
                Node::App(a, b) => Node::App(g(a), g(b)),
                Node::Let(a, b, c) => Node::Let(g(a), g(b), g(c)),
            };
            let id2 = self.node(new)?;
            done.insert(n.0, id2);
        }
        Ok(done[&id.0])
    }

    /// Simultaneous substitution: in `t`, `Var (k + j)` under `k` binders
    /// becomes `vals[j]` shifted by `k` (for `j < vals.len()`, `vals[0]` the
    /// innermost), and `Var (k + j)` for larger `j` becomes `Var (k + j −
    /// vals.len())`; with `vals` empty and `up > 0`, free variables are
    /// shifted up by `up` instead. Only variables are renumbered; nothing
    /// is reduced.
    fn rewrite(&mut self, t: TermId, vals: &[TermId], up: u32) -> R<TermId> {
        let mut done: HashMap<(u32, u64), TermId> = HashMap::new();
        let mut shifted: HashMap<(usize, u64), TermId> = HashMap::new();
        let mut stack: Vec<(TermId, u64, bool)> = vec![(t, 0, false)];
        while let Some((n, k, expanded)) = stack.pop() {
            if done.contains_key(&(n.0, k)) {
                continue;
            }
            // No free variable at or above the cutoff: unchanged.
            if self.lb[n.0 as usize] <= k {
                done.insert((n.0, k), n);
                continue;
            }
            let node = self.out.get(n).clone();
            if !expanded {
                stack.push((n, k, true));
                for (c, extra) in node.children() {
                    let kc = k + u64::from(extra);
                    if !done.contains_key(&(c.0, kc)) {
                        stack.push((c, kc, false));
                    }
                }
                continue;
            }
            let g = |c: &TermId, extra: u64| done[&(c.0, k + extra)];
            let new = match node {
                Node::Var(i) => {
                    let i = u64::from(i);
                    let j = i - k; // i ≥ k: the loose bound says it is free
                    if (j as usize) < vals.len() {
                        let key = (j as usize, k);
                        let v = match shifted.get(&key) {
                            Some(v) => *v,
                            None => {
                                let k32 = u32::try_from(k).map_err(|_| Reason::Limit)?;
                                let v = self.rewrite(vals[j as usize], &[], k32)?;
                                shifted.insert(key, v);
                                v
                            }
                        };
                        done.insert((n.0, k), v);
                        continue;
                    }
                    let to = if vals.is_empty() {
                        i.checked_add(u64::from(up)).ok_or(Reason::Limit)?
                    } else {
                        i - vals.len() as u64
                    };
                    self.node(Node::Var(u32::try_from(to).map_err(|_| Reason::Limit)?))?
                }
                Node::Pi(a, b) => self.node(Node::Pi(g(&a, 0), g(&b, 1)))?,
                Node::Lam(a, b) => self.node(Node::Lam(g(&a, 0), g(&b, 1)))?,
                Node::App(a, b) => self.node(Node::App(g(&a, 0), g(&b, 0)))?,
                Node::Let(a, b, c) => self.node(Node::Let(g(&a, 0), g(&b, 0), g(&c, 1)))?,
                Node::Sort(_) | Node::Ref { .. } => n,
            };
            done.insert((n.0, k), new);
        }
        Ok(done[&(t.0, 0)])
    }

    fn shift(&mut self, t: TermId, by: u32) -> R<TermId> {
        if by == 0 {
            return Ok(t);
        }
        self.rewrite(t, &[], by)
    }

    /// `body[v/x]`, `x` the innermost binder of `body`.
    fn subst1(&mut self, body: TermId, v: TermId) -> R<TermId> {
        self.rewrite(body, &[v], 0)
    }

    fn apps(&mut self, mut f: TermId, args: &[TermId]) -> R<TermId> {
        for a in args {
            f = self.node(Node::App(f, *a))?;
        }
        Ok(f)
    }

    /// The head of `t` and its arguments, first to last.
    fn spine(&self, t: TermId) -> (TermId, Vec<TermId>) {
        let mut args = Vec::new();
        let mut h = t;
        while let Node::App(f, a) = self.out.get(h) {
            args.push(*a);
            h = *f;
        }
        args.reverse();
        (h, args)
    }

    fn konst(&self, face: &Digest) -> R<&'a Const> {
        let look: &'a dyn Lookup = self.look;
        look.konst(face).ok_or(Reason::Unresolved)
    }

    /// The type of the binder `i` (from the inside), read in the full context.
    fn var_type(&mut self, cx: &[Binder], i: u32) -> R<TermId> {
        let at = cx.len().checked_sub(i as usize + 1).ok_or(Reason::Limit)?;
        let t = cx[at].0;
        self.shift(t, i + 1)
    }

    /// Weak-head reduction to the end (§12.3): one head step at a time.
    pub fn whnf(&mut self, cx: &[Binder], t: TermId) -> R<TermId> {
        self.enter()?;
        let r = self.whnf_(cx, t);
        self.leave();
        r
    }

    fn whnf_(&mut self, cx: &[Binder], mut t: TermId) -> R<TermId> {
        loop {
            self.fuel.charge(1)?;
            let (h, args) = self.spine(t);
            let next = match self.out.get(h).clone() {
                Node::Lam(_, body) if !args.is_empty() => {
                    let r = self.subst1(body, args[0])?;
                    Some(self.apps(r, &args[1..])?)
                }
                Node::Let(_, v, body) => {
                    let r = self.subst1(body, v)?;
                    Some(self.apps(r, &args)?)
                }
                Node::Var(i) => {
                    let at = cx.len().checked_sub(i as usize + 1).ok_or(Reason::Limit)?;
                    match cx[at].1 {
                        Some(v) => {
                            let v = self.shift(v, i + 1)?;
                            Some(self.apps(v, &args)?)
                        }
                        None => None,
                    }
                }
                Node::Ref {
                    face,
                    selector: Selector::Item,
                    levels,
                } => match self.konst(&face)? {
                    Const::Def {
                        terms, body: Some(b), ..
                    } => {
                        let body = self.import(terms, *b, Some(&levels))?;
                        Some(self.apps(body, &args)?)
                    }
                    _ => None,
                },
                Node::Ref {
                    face,
                    selector: Selector::Rec,
                    levels,
                } => self.iota(cx, &face, &levels, &args)?,
                _ => None,
            };
            match next {
                Some(n) => t = n,
                None => return Ok(t),
            }
        }
    }

    /// ι (rule 3.9) on `rec.{levels} args`, when every argument up to the
    /// major premise is there and the major premise's weak-head normal form is
    /// a constructor of the same family with all `p + n` arguments; else none
    /// (and the term is left as it was).
    fn iota(&mut self, cx: &[Binder], face: &Digest, levels: &[Level], args: &[TermId]) -> R<Option<TermId>> {
        let Const::Family(info) = self.konst(face)? else {
            return Ok(None);
        };
        let (Some(ctors), Some(_)) = (&info.ctors, &info.rec) else {
            return Ok(None);
        };
        let (p, c, m) = (info.params, ctors.len(), info.indices);
        let major = p + 1 + c + m;
        if args.len() <= major {
            return Ok(None);
        }
        let mv = self.whnf(cx, args[major])?;
        let (h, cargs) = self.spine(mv);
        let (f2, k) = match self.out.get(h) {
            Node::Ref {
                face,
                selector: Selector::Ctor(k),
                ..
            } => (*face, *k),
            _ => return Ok(None),
        };
        let Some(ct) = ctors.get(k as usize) else {
            return Ok(None);
        };
        if f2 != *face || cargs.len() != p + ct.fields {
            return Ok(None);
        }
        // The template's scope, outermost first: ā, M, m̄ (the recursor's
        // own arguments), then the constructor's fields t̄.
        let template = self.import(&info.arena, ct.iota, Some(levels))?;
        let mut scope: Vec<TermId> = args[..p + 1 + c].to_vec();
        scope.extend_from_slice(&cargs[p..]);
        scope.reverse();
        let reduct = self.rewrite(template, &scope, 0)?;
        Ok(Some(self.apps(reduct, &args[major + 1..])?))
    }

    fn sort_level(&mut self, cx: &[Binder], ty: TermId) -> R<Level> {
        let w = self.whnf(cx, ty)?;
        match self.out.get(w) {
            Node::Sort(l) => Ok(l.clone()),
            // The term was type-checked first; anything else is an internal
            // disagreement, not a verdict on the input.
            _ => Err(Reason::Limit),
        }
    }

    /// The type `ty(Γ, t)` of §12.3. `cx` is Γ; it is extended while going
    /// under binders and given back as it came.
    pub fn ty(&mut self, cx: &mut Vec<Binder>, t: TermId) -> R<TermId> {
        self.enter()?;
        let base = cx.len();
        let r = self.ty_(cx, t);
        cx.truncate(base);
        self.leave();
        r
    }

    fn ty_(&mut self, cx: &mut Vec<Binder>, t: TermId) -> R<TermId> {
        match self.out.get(t).clone() {
            Node::Sort(u) => {
                let l = self.level(Level::succ(u))?;
                self.node(Node::Sort(l))
            }
            Node::Var(i) => self.var_type(cx, i),
            Node::Ref {
                face,
                selector,
                levels,
            } => {
                let (terms, ty) = match (self.konst(&face)?, selector) {
                    (Const::Def { terms, sig, .. } | Const::Posit { terms, sig, .. }, Selector::Item) => {
                        (terms.clone(), *sig)
                    }
                    (Const::Family(f), Selector::Item) => (f.arena.clone(), f.ty),
                    (Const::Family(f), Selector::Ctor(k)) => {
                        let c = f.ctors.as_ref().and_then(|cs| cs.get(k as usize)).ok_or(Reason::Selector)?;
                        (f.arena.clone(), c.ty)
                    }
                    (Const::Family(f), Selector::Rec) => (f.arena.clone(), f.rec.ok_or(Reason::Selector)?.ty),
                    _ => return Err(Reason::Selector),
                };
                self.import(&terms, ty, Some(&levels))
            }
            Node::Pi(..) => {
                // Π x₁:A₁ … Π xₖ:Aₖ. B : Sort (imax u₁ (… (imax uₖ v))).
                let mut us = Vec::new();
                let mut t = t;
                while let Node::Pi(a, b) = self.out.get(t).clone() {
                    let ta = self.ty(cx, a)?;
                    us.push(self.sort_level(cx, ta)?);
                    cx.push((a, None));
                    t = b;
                }
                let tb = self.ty(cx, t)?;
                let mut l = self.sort_level(cx, tb)?;
                for u in us.into_iter().rev() {
                    l = self.level(Level::imax(u, l))?;
                }
                self.node(Node::Sort(l))
            }
            Node::Lam(..) | Node::Let(..) => {
                // A chain of λ and let: ty of the innermost body, then Π for
                // each λ and [v/x] for each let, from the inside out.
                let mut binders = Vec::new();
                let mut t = t;
                loop {
                    match self.out.get(t).clone() {
                        Node::Lam(a, b) => {
                            binders.push((a, None));
                            cx.push((a, None));
                            t = b;
                        }
                        Node::Let(a, v, b) => {
                            binders.push((a, Some(v)));
                            cx.push((a, Some(v)));
                            t = b;
                        }
                        _ => break,
                    }
                }
                let mut r = self.ty(cx, t)?;
                for (a, v) in binders.into_iter().rev() {
                    r = match v {
                        None => self.node(Node::Pi(a, r))?,
                        Some(v) => self.subst1(r, v)?,
                    };
                }
                Ok(r)
            }
            Node::App(..) => {
                let (h, args) = self.spine(t);
                let mut r = self.ty(cx, h)?;
                for a in args {
                    let w = self.whnf(cx, r)?;
                    let Node::Pi(_, b) = self.out.get(w).clone() else {
                        return Err(Reason::Limit);
                    };
                    r = self.subst1(b, a)?;
                }
                Ok(r)
            }
        }
    }
}
