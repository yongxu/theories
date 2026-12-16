//! An environment of admitted items, keyed by face, in memory (SPEC-0 rules
//! 1.9, 3.13, 6.4, 6.6, 8.6, 8.15, 8.22).
//!
//! Admission is atomic: a refused, unsupported or exhausted item leaves the
//! environment exactly as it was, because nothing is written until every check
//! has passed. A batch (`admit_all`) does the byte step for all items first
//! (duplicates after every item is decoded), then checks them in order
//! against a working copy, each item's cone bound first, and keeps the copy
//! only if all are accepted. The byte step and the per-item library step are
//! the code a store runs (`byte_step_all`, `library_step`), so the public
//! admission paths and a store cannot disagree; an environment's limits are
//! held to the law's lower bounds.
//!
//! This is the item table of a store (`crate::store`), which adds frames,
//! operations, the head chain, the selection function, cones, receipts and
//! probes. A face may receive further roots (rule 8.6); every root is checked
//! in full, the dependency graph is the union over all roots (rule 8.22), and
//! citers see only the face. Each root keeps the faces its two parts cite, so
//! that a cone can be walked along a selection of roots (§12.2).

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

use crate::budget::Fuel;
use crate::check::Ctx;
use crate::codec::{decode, Limits};
use crate::family::admit_family;
use crate::item::{Item, ItemKind, Label, Visibility};
use crate::law::{self, Digest, LAW, MAX_CONE};
use crate::level::level_is_always_zero;
use crate::nbe::{fresh, Const, Env, Lookup, Machine, Scope};
use crate::reason::Reason;
use crate::term::{TermId, Terms};

/// The verdict on one item: its face and root (defined for any bytes), the
/// result, and the fuel this item used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    pub face: Digest,
    pub root: Digest,
    pub result: Result<(), Reason>,
    pub used: u64,
}

impl Verdict {
    /// `accept`, `malformed`, `rejected`, `unsupported` or `exhausted`: the
    /// words of the revision-3 vectors (README §2.4; revision 2 wrote
    /// `accepted`).
    pub fn outcome(&self) -> &'static str {
        match self.result {
            Ok(()) => "accept",
            Err(r) => r.outcome().word(),
        }
    }
}

/// A family's derived constants as terms, for inspection (rule 3.3): the
/// family's type, and, for a shown family, each constructor's type and the
/// recursor's type (with `rec_universes` level parameters).
#[derive(Clone, Debug)]
pub struct Derived {
    pub terms: Terms,
    pub family_type: TermId,
    pub ctor_types: Vec<TermId>,
    pub rec_type: Option<TermId>,
    pub large: bool,
    pub rec_universes: u32,
}

/// One accepted root of a face: its digest, its hidden bytes, and the faces
/// cited by the `Ref` nodes of its two parts (its dependency edges).
#[derive(Clone, Debug, PartialEq, Eq)]
struct RootEntry {
    root: Digest,
    hidden: Vec<u8>,
    refs: BTreeSet<Digest>,
}

#[derive(Clone, Debug)]
struct Entry {
    public: Vec<u8>,
    /// Every accepted root, in the order received.
    roots: Vec<RootEntry>,
    /// The stored posit set S(X), ascending.
    posits: Vec<Digest>,
    /// A posit's label.
    label: Option<Label>,
    konst: Const,
}

/// How faces and roots are computed from bytes: [`law::face`] and
/// [`law::root`], except in the checker's own collision test (rule 12.13
/// item 2), which injects functions that collide.
#[derive(Clone, Copy)]
pub(crate) struct Identity {
    pub face: fn(&Digest, &[u8]) -> Digest,
    pub root: fn(&Digest, &[u8]) -> Digest,
}

impl std::fmt::Debug for Identity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Identity")
    }
}

impl Identity {
    pub const LAW: Identity = Identity {
        face: law::face,
        root: law::root,
    };
}

/// The environment `E` of rule 3.13 (one law: [`LAW`]).
#[derive(Clone, Debug)]
pub struct Environment {
    limits: Limits,
    law_id: Digest,
    identity: Identity,
    entries: BTreeMap<Digest, Rc<Entry>>,
    /// Face → faces its roots reference (union over roots, rule 8.22).
    edges: BTreeMap<Digest, BTreeSet<Digest>>,
    /// Accepted (face, root) pairs in order.
    order: Vec<(Digest, Digest)>,
}

impl PartialEq for Environment {
    fn eq(&self, o: &Self) -> bool {
        self.law_id == o.law_id
            && self.edges == o.edges
            && self.order == o.order
            && self.entries.len() == o.entries.len()
            && self.entries.iter().zip(&o.entries).all(|((f1, e1), (f2, e2))| {
                f1 == f2 && e1.public == e2.public && e1.roots == e2.roots && e1.posits == e2.posits
            })
    }
}

impl Lookup for Environment {
    fn konst(&self, face: &Digest) -> Option<&Const> {
        self.entries.get(face).map(|e| &e.konst)
    }
}

impl Default for Environment {
    fn default() -> Self {
        Environment::new()
    }
}

/// An item after the byte step.
pub(crate) struct Decoded {
    pub face: Digest,
    pub root: Digest,
    pub public: Vec<u8>,
    pub hidden: Vec<u8>,
    pub item: Item,
}

impl Environment {
    pub fn new() -> Environment {
        Environment::with_limits(Limits::DEFAULT)
    }

    /// An empty environment with these length limits for an item's two
    /// parts. Panics if either is below the law's lower bound (rule 8.20 item
    /// 5: 65 536 bytes): a conforming checker cannot have it. (A part can be
    /// decoded under any limits with [`crate::codec::decode`], which admits
    /// nothing.)
    pub fn with_limits(limits: Limits) -> Environment {
        assert!(
            limits.max_public >= law::MIN_PART_LIMIT && limits.max_hidden >= law::MIN_PART_LIMIT,
            "item limits below the lower bound of rule 8.20 item 5: {limits:?}"
        );
        Environment {
            limits,
            law_id: LAW.id(),
            identity: Identity::LAW,
            entries: BTreeMap::new(),
            edges: BTreeMap::new(),
            order: Vec::new(),
        }
    }

    /// This environment's length limits for the two parts of an item.
    pub fn limits(&self) -> Limits {
        self.limits
    }

    #[cfg(test)]
    pub(crate) fn set_identity(&mut self, identity: Identity) {
        self.identity = identity;
    }

    /// Take `other`'s identity functions (a replay must hash as the store did).
    pub(crate) fn copy_identity(&mut self, other: &Environment) {
        self.identity = other.identity;
    }

    /// The number of accepted (face, root) pairs: every root of every face.
    pub fn root_count(&self) -> usize {
        self.entries.values().map(|e| e.roots.len()).sum()
    }

    /// Whether `root` is an accepted root of `face`.
    pub fn has_root(&self, face: &Digest, root: &Digest) -> bool {
        self.entries
            .get(face)
            .is_some_and(|e| e.roots.iter().any(|r| r.root == *root))
    }

    /// The stored bytes of an accepted (face, root): the public part and that
    /// root's hidden part.
    pub fn bytes_of(&self, face: &Digest, root: &Digest) -> Option<(Vec<u8>, Vec<u8>)> {
        let e = self.entries.get(face)?;
        let r = e.roots.iter().find(|r| r.root == *root)?;
        Some((e.public.clone(), r.hidden.clone()))
    }

    /// The faces cited by the two parts of an accepted (face, root): that
    /// root's dependency edges.
    pub fn cited_by(&self, face: &Digest, root: &Digest) -> Option<&BTreeSet<Digest>> {
        let e = self.entries.get(face)?;
        e.roots.iter().find(|r| r.root == *root).map(|r| &r.refs)
    }

    /// The dependency cone (§12.2) of an item citing the faces `cited`, under
    /// a selection of roots: the explicit choice where `explicit` has one,
    /// else the earliest accepted root of the face (rule 8.23 item 5; staged
    /// items of a frame come after the snapshot's roots in this working
    /// copy). The item's own face `own` is neither listed nor walked through;
    /// faces not in the environment do not count. `None` when it would list
    /// more than `bound` faces (counting stops at `bound + 1`). Not fuelled:
    /// a structural step (rule 8.20 item 4).
    pub(crate) fn cone(
        &self,
        cited: &BTreeSet<Digest>,
        own: &Digest,
        explicit: &BTreeMap<Digest, Digest>,
        bound: u32,
    ) -> Option<BTreeMap<Digest, Digest>> {
        let mut out: BTreeMap<Digest, Digest> = BTreeMap::new();
        let mut stack: Vec<Digest> = cited.iter().copied().collect();
        while let Some(g) = stack.pop() {
            if g == *own || out.contains_key(&g) {
                continue;
            }
            let Some(e) = self.entries.get(&g) else {
                continue;
            };
            if out.len() as u64 >= u64::from(bound) {
                return None;
            }
            let chosen = explicit.get(&g).copied().unwrap_or(e.roots[0].root);
            let refs = &e
                .roots
                .iter()
                .find(|r| r.root == chosen)
                .expect("an explicit selection names an accepted root")
                .refs;
            out.insert(g, chosen);
            stack.extend(refs.iter().filter(|f| !out.contains_key(f)).copied());
        }
        Some(out)
    }

    /// Number of admitted faces.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn contains(&self, face: &Digest) -> bool {
        self.entries.contains_key(face)
    }

    /// The stored posit set S(X) of an admitted face (rule 6.4).
    pub fn posit_set(&self, face: &Digest) -> Option<&[Digest]> {
        self.entries.get(face).map(|e| &e.posits[..])
    }

    /// The support reach(X): S(X), plus X itself if X is a posit (rule 6.4).
    pub fn support(&self, face: &Digest) -> Option<Vec<Digest>> {
        let e = self.entries.get(face)?;
        let mut s = e.posits.clone();
        if e.label.is_some() {
            s.push(*face);
            s.sort();
        }
        Some(s)
    }

    /// The accepted roots of a face, in the order received.
    pub fn roots(&self, face: &Digest) -> Option<Vec<Digest>> {
        self.entries.get(face).map(|e| e.roots.iter().map(|r| r.root).collect())
    }

    /// The derived constants of an admitted family, as citers see them.
    pub fn derived(&self, face: &Digest) -> Option<Derived> {
        let Const::Family(f) = &self.entries.get(face)?.konst else {
            return None;
        };
        Some(Derived {
            terms: (*f.arena).clone(),
            family_type: f.ty,
            ctor_types: f.ctors.iter().flatten().map(|c| c.ty).collect(),
            rec_type: f.rec.map(|r| r.ty),
            large: f.rec.is_some_and(|r| r.large),
            rec_universes: f.rec_universes().unwrap_or(0) as u32,
        })
    }

    // ------------------------------------------------------------ admission

    /// The face and root of two parts (defined for any bytes, §8.3.6).
    pub(crate) fn identify(&self, public: &[u8], hidden: &[u8]) -> (Digest, Digest) {
        let face = (self.identity.face)(&self.law_id, public);
        (face, (self.identity.root)(&face, hidden))
    }

    /// The byte step of one item: its face and root, its length limits, then
    /// its decoding to the end (rule 8.20 item 3).
    pub(crate) fn byte_step(&self, public: &[u8], hidden: &[u8]) -> Result<Decoded, Verdict> {
        let (face, root) = self.identify(public, hidden);
        match decode(public, hidden, &self.limits) {
            Ok(item) => Ok(Decoded {
                face,
                root,
                public: public.to_vec(),
                hidden: hidden.to_vec(),
                item,
            }),
            Err(r) => Err(Verdict {
                face,
                root,
                result: Err(r),
                used: 0,
            }),
        }
    }

    /// Admit one item (its public and hidden parts) with `fuel`: a frame of
    /// one item without an explicit selection, by the same steps as a store
    /// (as [`Environment::admit_all`]). On anything but acceptance the
    /// environment is unchanged.
    pub fn admit(&mut self, public: &[u8], hidden: &[u8], fuel: &mut Fuel) -> Verdict {
        match self.byte_step(public, hidden) {
            Err(v) => v,
            Ok(d) => self.library_step(d, &BTreeMap::new(), MAX_CONE, fuel).1,
        }
    }

    /// Admit a batch atomically, by the steps of rule 8.23 that do not need a
    /// frame (the same code as [`crate::store::Store`], with no explicit
    /// selection): the byte step over every item (lengths and decoding, then
    /// duplicates, `malformed.manifest-duplicate` on the later item; the
    /// first failure stops the batch and is the only verdict); then each
    /// item in order against the environment plus the earlier items of the
    /// batch, its cone's bound first (`unsupported.cone`); the first item not
    /// accepted stops the batch and nothing is kept. Returns one verdict per
    /// item checked.
    pub fn admit_all(&mut self, items: &[(Vec<u8>, Vec<u8>)], fuel: &mut Fuel) -> Vec<Verdict> {
        let decoded = match self.byte_step_all(items) {
            Ok(d) => d,
            Err((_, v)) => return vec![v],
        };
        let mut work = self.clone();
        let mut out = Vec::new();
        for d in decoded {
            let (_, v) = work.library_step(d, &BTreeMap::new(), MAX_CONE, fuel);
            let ok = v.result.is_ok();
            out.push(v);
            if !ok {
                return out;
            }
        }
        *self = work;
        out
    }

    /// The byte step of a batch (rule 8.23 item 3), in manifest order: each
    /// item's lengths and decoding to the end; only after every item,
    /// duplicates (both parts byte for byte the same as an earlier item's:
    /// `malformed.manifest-duplicate` on the later one of the first such
    /// pair). The first failure, with its ordinal, stops the step. Decoded
    /// items are collected as they decode (nothing is reserved ahead for
    /// items not yet read).
    pub(crate) fn byte_step_all(&self, items: &[(Vec<u8>, Vec<u8>)]) -> Result<Vec<Decoded>, (usize, Verdict)> {
        let mut decoded = Vec::new();
        for (j, (p, h)) in items.iter().enumerate() {
            decoded.push(self.byte_step(p, h).map_err(|v| (j, v))?);
        }
        let mut seen: HashSet<(&[u8], &[u8])> = HashSet::new();
        for (j, (p, h)) in items.iter().enumerate() {
            if !seen.insert((p, h)) {
                let (face, root) = (decoded[j].face, decoded[j].root);
                let result = Err(Reason::ManifestDuplicate);
                return Err((j, Verdict { face, root, result, used: 0 }));
            }
        }
        Ok(decoded)
    }

    /// One item of the library step (rule 8.23 item 4) against this
    /// environment (the snapshot plus the items staged earlier): (b) the
    /// cone under the selection (`explicit` choices, else the earliest
    /// root), more than `bound` faces being `unsupported.cone` before
    /// anything else; then (a), (c)–(f) ([`Environment::admit_decoded`]).
    /// Returns the cone (`None` when over the bound) and the verdict; the
    /// item is staged here only when accepted.
    pub(crate) fn library_step(
        &mut self,
        d: Decoded,
        explicit: &BTreeMap<Digest, Digest>,
        bound: u32,
        fuel: &mut Fuel,
    ) -> (Option<BTreeMap<Digest, Digest>>, Verdict) {
        let cited = d.item.referenced_faces();
        match self.cone(&cited, &d.face, explicit, bound) {
            None => {
                let v = Verdict {
                    face: d.face,
                    root: d.root,
                    result: Err(Reason::Cone),
                    used: 0,
                };
                (None, v)
            }
            Some(cone) => (Some(cone), self.admit_decoded(d, fuel)),
        }
    }

    /// The library step of one decoded item (rule 8.23 item 4, (c) to (f)):
    /// resolution, cycles, bytes, posit set, typing; written only on
    /// acceptance.
    pub(crate) fn admit_decoded(&mut self, d: Decoded, fuel: &mut Fuel) -> Verdict {
        let start = fuel.used();
        let r = self.check_decoded(&d, fuel);
        let used = fuel.used() - start;
        let result = match r {
            Ok(None) => Ok(()),
            Ok(Some(entry)) => {
                self.commit(&d, entry);
                Ok(())
            }
            Err(e) => Err(e),
        };
        Verdict {
            face: d.face,
            root: d.root,
            result,
            used,
        }
    }

    /// Everything but the write. `Ok(None)`: the same face and root with the
    /// same bytes is already here; the item was checked in full and changes
    /// no root (rule 8.6: idempotent on the item table).
    fn check_decoded(&self, d: &Decoded, fuel: &mut Fuel) -> Result<Option<Entry>, Reason> {
        let refs = d.item.referenced_faces();
        // 1. Resolution in E (rule 3.13).
        if refs.iter().any(|f| !self.entries.contains_key(f)) {
            return Err(Reason::Unresolved);
        }
        // 2. Cycles over the union of all roots' edges (rule 8.22).
        if refs.contains(&d.face) || self.reaches(&refs, &d.face) {
            return Err(Reason::Cycle);
        }
        // 3. Bytes, not digests (rule 8.6).
        let mut already = false;
        if let Some(e) = self.entries.get(&d.face) {
            if e.public != d.public {
                return Err(Reason::Collision);
            }
            if let Some(r) = e.roots.iter().find(|r| r.root == d.root) {
                if r.hidden != d.hidden {
                    return Err(Reason::Collision);
                }
                already = true;
            }
        }
        let entry = self.check_item(d, &refs, fuel)?;
        Ok((!already).then_some(entry))
    }

    /// Steps 4 and 5 of the library step: the posit set and 闻, then typing.
    fn check_item(&self, d: &Decoded, refs: &BTreeSet<Digest>, fuel: &mut Fuel) -> Result<Entry, Reason> {
        // 4. The posit set, exactly (rule 6.4), and 闻 (rule 6.6).
        let mut computed = BTreeSet::new();
        for f in refs {
            let e = &self.entries[f];
            computed.extend(e.posits.iter().copied());
            if e.label.is_some() {
                computed.insert(*f);
            }
        }
        // SPEC? A written posit set may list a face that is not in E (no `Ref`
        // names it). Rule 6.4 only says the written set must equal S(X); rule
        // 8.23 item 4 resolves references (`Ref` nodes), not the set's
        // entries. Read here as `refused.posit-set` (the set is not S(X)),
        // not `refused.unresolved`, and such a face adds no dependency edge.
        if !computed.iter().copied().eq(d.item.posits.iter().copied()) {
            return Err(Reason::PositSet);
        }
        if computed.iter().any(|f| self.entries[f].label == Some(Label::Wen)) {
            return Err(Reason::Wen);
        }
        // 5. Typing.
        let terms = Rc::new(d.item.terms.clone());
        let mut mx = Machine::new(self, fuel);
        let own = Scope::new(terms.clone(), None);
        let universes = d.item.universes;
        let (konst, label) = match &d.item.kind {
            ItemKind::Definition {
                visibility,
                discriminator,
                signature,
                body,
            } => {
                let cx = Ctx::default();
                let s = mx.sort_of(&own, &cx, *signature)?;
                if *visibility == Visibility::Hidden {
                    // Rule 8.15: a hidden definition carries a discriminator
                    // iff its signature is not always a proposition.
                    let prop = level_is_always_zero(&s, mx.fuel)?;
                    if prop == discriminator.is_some() {
                        return Err(Reason::RefusedDiscriminator);
                    }
                }
                let sv = mx.eval_in(&own, &cx, *signature)?;
                mx.check(&own, &cx, *body, sv)?;
                let body = (*visibility == Visibility::Shown).then_some(*body);
                (
                    Const::Def {
                        universes,
                        terms,
                        sig: *signature,
                        body,
                    },
                    None,
                )
            }
            ItemKind::Posit {
                label, signature, ..
            } => {
                mx.sort_of(&own, &Ctx::default(), *signature)?;
                (
                    Const::Posit {
                        universes,
                        terms,
                        sig: *signature,
                    },
                    Some(*label),
                )
            }
            ItemKind::Family(fam) => {
                let info = admit_family(&mut mx, &terms, fam, d.face, universes)?;
                (Const::Family(info), None)
            }
        };
        Ok(Entry {
            public: d.public.clone(),
            roots: vec![RootEntry {
                root: d.root,
                hidden: d.hidden.clone(),
                refs: refs.clone(),
            }],
            posits: d.item.posits.clone(),
            label,
            konst,
        })
    }

    /// Is `target` reachable from any of `from` along the dependency edges?
    fn reaches(&self, from: &BTreeSet<Digest>, target: &Digest) -> bool {
        if !self.entries.contains_key(target) {
            return false;
        }
        let mut seen: BTreeSet<Digest> = BTreeSet::new();
        let mut stack: Vec<Digest> = from.iter().copied().collect();
        while let Some(f) = stack.pop() {
            if f == *target {
                return true;
            }
            if !seen.insert(f) {
                continue;
            }
            if let Some(es) = self.edges.get(&f) {
                stack.extend(es.iter().copied());
            }
        }
        false
    }

    fn commit(&mut self, d: &Decoded, mut entry: Entry) {
        let root = entry.roots.pop().expect("a new entry carries its root");
        self.edges.entry(d.face).or_default().extend(root.refs.iter().copied());
        self.order.push((d.face, d.root));
        match self.entries.get_mut(&d.face) {
            // Another root of an admitted face: citers see only the face.
            Some(e) => Rc::make_mut(e).roots.push(root),
            None => {
                entry.roots.push(root);
                self.entries.insert(d.face, Rc::new(entry));
            }
        }
    }

    // ------------------------------------------------------------ questions
    //
    // Questions about caller-built terms. Before anything is copied or
    // evaluated, each handle must name a node of the arena and have no free
    // variable beyond the `depth` the caller gives (else `malformed.scope`,
    // and nothing is charged); then the context of `depth` variables is
    // charged one step per variable before it is built.

    fn context(terms: &Terms, roots: &[TermId], depth: u32, fuel: &mut Fuel) -> Result<Env, Reason> {
        if roots.iter().any(|r| !terms.contains(*r)) {
            return Err(Reason::Scope);
        }
        let lb = crate::codec::loose_bounds(terms);
        if roots.iter().any(|r| lb[r.0 as usize] > u64::from(depth)) {
            return Err(Reason::Scope);
        }
        fuel.charge(u64::from(depth))?;
        let mut env = Env::default();
        for l in 0..depth {
            env = env.push(fresh(l));
        }
        Ok(env)
    }

    /// One ι step at the head of `t` (a term of `terms` with `depth` free
    /// variables), read back; `None` when the head is not a recursor applied
    /// to a constructor. The term is not type-checked.
    pub fn iota_once(
        &self,
        terms: &Terms,
        t: TermId,
        depth: u32,
        fuel: &mut Fuel,
    ) -> Result<Option<(Terms, TermId)>, Reason> {
        let env = Self::context(terms, &[t], depth, fuel)?;
        let mut mx = Machine::new(self, fuel);
        let sc = Scope::new(Rc::new(terms.clone()), None);
        let v = mx.eval(&sc, &env, t)?;
        let crate::nbe::Val::Neu(crate::nbe::Head::Ref(r), sp) = &v else {
            return Ok(None);
        };
        if r.sel != crate::term::Selector::Rec {
            return Ok(None);
        }
        let r = r.clone();
        match mx.iota(&r, &sp.to_vec())? {
            None => Ok(None),
            Some(red) => {
                let mut out = Terms::new();
                let id = mx.quote(&mut out, depth, &red)?;
                Ok(Some((out, id)))
            }
        }
    }

    /// Whether two terms of `terms` (with `depth` free variables) are
    /// convertible. Not type-checked: on ill-typed input the answer is
    /// unspecified but bounded by `fuel` (rule 2.1).
    pub fn convertible(&self, terms: &Terms, a: TermId, b: TermId, depth: u32, fuel: &mut Fuel) -> Result<bool, Reason> {
        let env = Self::context(terms, &[a, b], depth, fuel)?;
        let mut mx = Machine::new(self, fuel);
        let sc = Scope::new(Rc::new(terms.clone()), None);
        let va = mx.eval(&sc, &env, a)?;
        let vb = mx.eval(&sc, &env, b)?;
        mx.conv(depth, va, vb)
    }

    /// The type of a closed term of `terms` (levels as written), read back.
    pub fn type_of_closed(&self, terms: &Terms, t: TermId, fuel: &mut Fuel) -> Result<(Terms, TermId), Reason> {
        Self::context(terms, &[t], 0, fuel)?;
        let mut mx = Machine::new(self, fuel);
        let sc = Scope::new(Rc::new(terms.clone()), None);
        let ty = mx.infer(&sc, &Ctx::default(), t)?;
        let mut out = Terms::new();
        let id = mx.quote(&mut out, 0, &ty)?;
        Ok((out, id))
    }
}

#[cfg(test)]
mod tests {
    //! Rule 8.6 (C22 of the vectors README, checker-local): equal digests with
    //! different bytes are `refused.collision`. SHA-256 collisions cannot be
    //! written as vectors, so the decoded items here are given the identity
    //! of another item by hand, past the byte step.
    use super::*;
    use crate::item::{ItemKind, Visibility};
    use crate::level::Level;
    use crate::term::Node;

    /// A hidden proof of `Π (P : Prop) (p : P), P`: `λ P p. p`, or (`twist`)
    /// `λ P p. (λ q. q) p`.
    fn proof(twist: bool) -> Item {
        let mut t = Terms::new();
        let s0 = t.sort(Level::Zero);
        let v0 = t.var(0);
        let v1 = t.var(1);
        let inner = t.pi(v0, v1);
        let sig = t.pi(s0, inner);
        let body = if twist {
            let id = t.lam(v1, v0);
            let ap = t.app(id, v0);
            t.lam(v0, ap)
        } else {
            t.lam(v0, v0)
        };
        let body = t.lam(s0, body);
        Item {
            universes: 0,
            posits: vec![],
            terms: t,
            kind: ItemKind::Definition {
                visibility: Visibility::Hidden,
                discriminator: None,
                signature: sig,
                body,
            },
        }
    }

    /// `Sort 0 : Sort 1`, shown.
    fn prop_item() -> Item {
        let mut t = Terms::new();
        let s1 = t.push(Node::Sort(Level::one()));
        let s0 = t.push(Node::Sort(Level::Zero));
        Item {
            universes: 0,
            posits: vec![],
            terms: t,
            kind: ItemKind::Definition {
                visibility: Visibility::Shown,
                discriminator: None,
                signature: s1,
                body: s0,
            },
        }
    }

    fn forged(item: &Item, face: Digest, root: Digest) -> Decoded {
        let (public, hidden) = item.encode().unwrap();
        let item = decode(&public, &hidden, &Limits::DEFAULT).unwrap();
        Decoded {
            face,
            root,
            public,
            hidden,
            item,
        }
    }

    #[test]
    fn equal_digests_with_different_bytes_are_a_collision() {
        let mut env = Environment::new();
        let (public, hidden) = proof(false).encode().unwrap();
        let v = env.admit(&public, &hidden, &mut Fuel::new(1_000_000));
        assert_eq!(v.result, Ok(()));
        let (face, root) = (v.face, v.root);
        let before = env.clone();

        // Different public bytes under the admitted face, with a root not yet
        // there (so only the public comparison can refuse: the item itself
        // would be accepted as another root).
        let fresh_root = law::root(&face, b"another hidden part");
        let d = forged(&prop_item(), face, fresh_root);
        assert_ne!(d.public, public);
        let w = env.admit_decoded(d, &mut Fuel::new(1_000_000));
        assert_eq!((w.face, w.result), (face, Err(Reason::Collision)));
        assert!(env == before);

        // The same public bytes, different hidden bytes, under the admitted
        // face and root.
        let d = forged(&proof(true), face, root);
        assert_eq!(d.public, public);
        assert_ne!(d.hidden, hidden);
        let w = env.admit_decoded(d, &mut Fuel::new(1_000_000));
        assert_eq!((w.face, w.root, w.result), (face, root, Err(Reason::Collision)));
        assert!(env == before);

        // The same bytes again: accepted, and nothing changes (rule 8.6).
        let d = forged(&proof(false), face, root);
        let w = env.admit_decoded(d, &mut Fuel::new(1_000_000));
        assert_eq!(w.result, Ok(()));
        assert!(env == before);
        assert_eq!(env.roots(&face), Some(vec![root]));

        // Control: the twisted proof under its own root is another root.
        let (p2, h2) = proof(true).encode().unwrap();
        let w = env.admit(&p2, &h2, &mut Fuel::new(1_000_000));
        assert_eq!((w.face, w.result), (face, Ok(())));
        assert_eq!(env.roots(&face).map(|r| r.len()), Some(2));
    }
}
