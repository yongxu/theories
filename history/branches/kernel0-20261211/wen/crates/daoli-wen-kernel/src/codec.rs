//! The canonical bytes of an item (SPEC-0 §8.3.2–8.3.5): decoder and encoder.
//!
//! The encoder is the canonical walk of §8.3.4 over an item's slots. The decoder
//! reads the bytes field by field (tags, flags, bounds, levels, posit order,
//! the byte-level discriminator rule, truncation, trailing bytes), then rebuilds
//! the node table by the same walk and requires the identical bytes, then checks
//! scopes. So it accepts exactly the canonical encoding, and the decoded item's
//! arena is the canonical node table (public segment, then hidden segment).
//!
//! Structural checks are not fuelled and run to the end (rule 8.20 item 3): every
//! loop here is bounded by the input length, nothing recurses on terms, and level
//! recursion stops at [`MAX_LEVEL_DEPTH`] + 1.

use std::collections::HashMap;

use crate::item::{
    Constructor, Family, Field, Item, ItemKind, Label, Visibility, KIND_DEFINITION, KIND_FAMILY,
    KIND_POSIT,
};
use crate::law::{Digest, MAX_LEVEL_DEPTH, MAX_REF_LEVELS, MAX_UNIVERSES};
use crate::level::{Level, LEVEL_IMAX, LEVEL_MAX, LEVEL_PARAM, LEVEL_SUCC, LEVEL_ZERO};
use crate::reason::Reason;
use crate::term::{
    Node, Selector, TermId, Terms, NODE_APP, NODE_LAM, NODE_LET, NODE_PI, NODE_REF, NODE_SORT,
    NODE_VAR, SEL_CTOR, SEL_ITEM, SEL_REC,
};

const VIS_SHOWN: u8 = 0x00;
const VIS_HIDDEN: u8 = 0x01;
const FIELD_ORDINARY: u8 = 0x00;
const FIELD_RECURSIVE: u8 = 0x01;

/// This implementation's length limits (rule 8.20: implementation limits, not
/// format bounds). A part longer than its limit is `unsupported.size` and is not
/// decoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub max_public: usize,
    pub max_hidden: usize,
}

impl Limits {
    pub const DEFAULT: Limits = Limits {
        max_public: 1 << 24,
        max_hidden: 1 << 24,
    };
    /// No length limit: used to check the encoder's own output.
    pub const NONE: Limits = Limits {
        max_public: usize::MAX,
        max_hidden: usize::MAX,
    };
}

impl Default for Limits {
    fn default() -> Limits {
        Limits::DEFAULT
    }
}

// ------------------------------------------------------------------ reading

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Reader { bytes, at: 0 }
    }
    fn remaining(&self) -> usize {
        self.bytes.len() - self.at
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], Reason> {
        if self.remaining() < n {
            return Err(Reason::Truncated);
        }
        let s = &self.bytes[self.at..self.at + n];
        self.at += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, Reason> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, Reason> {
        let s = self.take(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }
    fn digest(&mut self) -> Result<Digest, Reason> {
        let mut d = [0u8; 32];
        d.copy_from_slice(self.take(32)?);
        Ok(Digest(d))
    }
    /// A capacity for `count` elements of at least `min_size` bytes each that the
    /// remaining input can hold: never trust a count for an allocation.
    fn capacity(&self, count: u32, min_size: usize) -> usize {
        (count as usize).min(self.remaining() / min_size)
    }
    fn finish(&self) -> Result<(), Reason> {
        if self.remaining() == 0 {
            Ok(())
        } else {
            Err(Reason::Trailing)
        }
    }
}

/// A level at nesting depth `depth` (the root is 1); `universes` bounds `param i`.
fn read_level(r: &mut Reader, universes: u32, depth: u32) -> Result<Level, Reason> {
    if depth > MAX_LEVEL_DEPTH {
        return Err(Reason::LevelDepth);
    }
    match r.u8()? {
        LEVEL_ZERO => Ok(Level::Zero),
        LEVEL_SUCC => Ok(Level::succ(read_level(r, universes, depth + 1)?)),
        LEVEL_MAX => {
            let a = read_level(r, universes, depth + 1)?;
            Ok(Level::max(a, read_level(r, universes, depth + 1)?))
        }
        LEVEL_IMAX => {
            let a = read_level(r, universes, depth + 1)?;
            Ok(Level::imax(a, read_level(r, universes, depth + 1)?))
        }
        LEVEL_PARAM => {
            let i = r.u32()?;
            if i >= universes {
                return Err(Reason::LevelParam);
            }
            Ok(Level::Param(i))
        }
        _ => Err(Reason::Tag),
    }
}

/// A node at global index `own`; its children must come before it.
fn read_node(r: &mut Reader, universes: u32, own: u32) -> Result<Node, Reason> {
    let child = |r: &mut Reader| -> Result<TermId, Reason> {
        let c = r.u32()?;
        // §8.3.4: a child index not below its own is one of the encodings the
        // canonical walk never produces (also covers out-of-range indices).
        if c >= own {
            return Err(Reason::Noncanonical);
        }
        Ok(TermId(c))
    };
    Ok(match r.u8()? {
        NODE_SORT => Node::Sort(read_level(r, universes, 1)?),
        NODE_VAR => Node::Var(r.u32()?),
        NODE_REF => {
            let face = r.digest()?;
            let selector = match r.u8()? {
                SEL_ITEM => Selector::Item,
                SEL_CTOR => Selector::Ctor(r.u32()?),
                SEL_REC => Selector::Rec,
                _ => return Err(Reason::Tag),
            };
            let n = r.u32()?;
            // §8.3.3, rule 8.20 item 2: decided by the count, as it is read.
            if n > MAX_REF_LEVELS {
                return Err(Reason::Bound);
            }
            let mut levels = Vec::with_capacity(r.capacity(n, 1));
            for _ in 0..n {
                levels.push(read_level(r, universes, 1)?);
            }
            Node::Ref {
                face,
                selector,
                levels,
            }
        }
        NODE_PI => {
            let a = child(r)?;
            Node::Pi(a, child(r)?)
        }
        NODE_LAM => {
            let a = child(r)?;
            Node::Lam(a, child(r)?)
        }
        NODE_APP => {
            let a = child(r)?;
            Node::App(a, child(r)?)
        }
        NODE_LET => {
            let a = child(r)?;
            let b = child(r)?;
            Node::Let(a, b, child(r)?)
        }
        _ => return Err(Reason::Tag),
    })
}

/// The end (exclusive) of a segment of `count` nodes whose first node has
/// global index `first`. Node indices and slots are `u32`, so the last node's
/// index must be at most `2³² − 1`: the table may hold `2³²` nodes in all, not
/// more (a node beyond that has no index a slot could write, so the table is
/// not the canonical walk's result). Counted in `u64`, so nothing wraps.
fn segment_end(first: u64, count: u32) -> Result<u64, Reason> {
    let end = first + u64::from(count);
    if end > 1 << 32 {
        return Err(Reason::Noncanonical);
    }
    Ok(end)
}

/// `count` nodes, the first at global index `first`; returns the end of the
/// segment. (The bound is only reachable with parts of many gigabytes.)
fn read_nodes(r: &mut Reader, universes: u32, first: u64, terms: &mut Terms) -> Result<u64, Reason> {
    let count = r.u32()?;
    let end = segment_end(first, count)?;
    for j in first..end {
        // j < end ≤ 2³², so j is a u32.
        let node = read_node(r, universes, j as u32)?;
        terms.push_checked(node);
    }
    Ok(end)
}

/// Whether a slot value names a node below the exclusive limit `limit`.
fn slot_below(s: u32, limit: u64) -> bool {
    u64::from(s) < limit
}

/// A slot: a node index below `limit` (the public segment for the public part's
/// slots, both segments for the hidden part's).
fn read_slot(r: &mut Reader, limit: u64) -> Result<TermId, Reason> {
    let s = r.u32()?;
    if !slot_below(s, limit) {
        // SPEC? §8.3.4 says a public slot pointing into the hidden segment is
        // malformed; a slot beyond both segments is not named. Read as the same
        // defect: not the canonical walk's result.
        return Err(Reason::Noncanonical);
    }
    Ok(TermId(s))
}

fn read_slots(r: &mut Reader, n: u32, limit: u64) -> Result<Vec<TermId>, Reason> {
    let mut out = Vec::with_capacity(r.capacity(n, 4));
    for _ in 0..n {
        out.push(read_slot(r, limit)?);
    }
    Ok(out)
}

fn read_description(r: &mut Reader, m: u32, limit: u64) -> Result<Vec<Constructor>, Reason> {
    let c = r.u32()?;
    let mut constructors = Vec::with_capacity(r.capacity(c, 4));
    for _ in 0..c {
        let n = r.u32()?;
        let mut fields = Vec::with_capacity(r.capacity(n, 5));
        for _ in 0..n {
            fields.push(match r.u8()? {
                FIELD_ORDINARY => Field::Ordinary(read_slot(r, limit)?),
                FIELD_RECURSIVE => {
                    let k = r.u32()?;
                    let binders = read_slots(r, k, limit)?;
                    let indices = read_slots(r, m, limit)?;
                    Field::Recursive { binders, indices }
                }
                _ => return Err(Reason::Tag),
            });
        }
        let indices = read_slots(r, m, limit)?;
        constructors.push(Constructor { fields, indices });
    }
    Ok(constructors)
}

/// What the public part leaves for the hidden part to fill.
enum Pending {
    None,
    Body,
    Description,
}

/// Decode an item's public and hidden parts. Accepts exactly the canonical
/// encoding of §8.3; anything else is `malformed.*` with the reason codes of the
/// vectors README. A part longer than `limits` is `unsupported.size`, checked
/// before any decoding (rule 8.20 item 3), public part first.
pub fn decode(public: &[u8], hidden: &[u8], limits: &Limits) -> Result<Item, Reason> {
    if public.len() > limits.max_public || hidden.len() > limits.max_hidden {
        return Err(Reason::Size);
    }
    let mut terms = Terms::new();

    // ---- public part
    let mut r = Reader::new(public);
    let kind = r.u8()?;
    // SPEC? §8.3.5 lists the kind byte's values but not whether a bad one is a
    // "tag" or a "flag"; read as a tag (README: malformed.tag).
    if !matches!(kind, KIND_DEFINITION | KIND_FAMILY | KIND_POSIT) {
        return Err(Reason::Tag);
    }
    let universes = r.u32()?;
    if universes > MAX_UNIVERSES {
        return Err(Reason::Bound);
    }
    let mut label = Label::Yan;
    let mut identifier = Digest([0; 32]);
    let mut visibility = Visibility::Shown;
    let mut discriminator = None;
    if kind == KIND_POSIT {
        // SPEC? rule 6.11 says other label bytes are malformed without naming
        // the code; read as a tag (README: malformed.tag).
        label = Label::from_byte(r.u8()?).ok_or(Reason::Tag)?;
        identifier = r.digest()?;
    } else {
        visibility = match r.u8()? {
            VIS_SHOWN => Visibility::Shown,
            VIS_HIDDEN => Visibility::Hidden,
            _ => return Err(Reason::Flag),
        };
        discriminator = match r.u8()? {
            0x00 => None,
            0x01 => Some(r.digest()?),
            _ => return Err(Reason::Flag),
        };
        // Rule 8.15, the cases the bytes decide: a shown definition must not carry
        // one, a hidden family must. (Hidden definitions need typing.)
        let bad = match (kind, visibility, discriminator.is_some()) {
            (KIND_DEFINITION, Visibility::Shown, true) => true,
            (KIND_FAMILY, Visibility::Hidden, false) => true,
            _ => false,
        };
        if bad {
            return Err(Reason::Discriminator);
        }
    }
    let s = r.u32()?;
    let mut posits: Vec<Digest> = Vec::with_capacity(r.capacity(s, 32));
    for _ in 0..s {
        let f = r.digest()?;
        if posits.last().is_some_and(|last| *last >= f) {
            return Err(Reason::PositOrder);
        }
        posits.push(f);
    }
    let p_count = read_nodes(&mut r, universes, 0, &mut terms)?;
    let mut pending = Pending::None;
    let mut slot_a = TermId(0);
    let mut slot_b = TermId(0);
    let mut family = None;
    match kind {
        KIND_DEFINITION => {
            slot_a = read_slot(&mut r, p_count)?;
            if visibility == Visibility::Shown {
                slot_b = read_slot(&mut r, p_count)?;
            } else {
                pending = Pending::Body;
            }
        }
        KIND_POSIT => slot_a = read_slot(&mut r, p_count)?,
        _ => {
            let p = r.u32()?;
            let params = read_slots(&mut r, p, p_count)?;
            let m = r.u32()?;
            let indices = read_slots(&mut r, m, p_count)?;
            let sort = read_level(&mut r, universes, 1)?;
            let constructors = if visibility == Visibility::Shown {
                read_description(&mut r, m, p_count)?
            } else {
                pending = Pending::Description;
                Vec::new()
            };
            family = Some(Family {
                visibility,
                discriminator,
                params,
                indices,
                sort,
                constructors,
            });
        }
    }
    r.finish()?;

    // ---- hidden part
    // SPEC? §8.3.5: the hidden part of a shown definition, a shown family or a
    // posit "is exactly 00 00 00 00" — no reason code is named. Read generally:
    // a count of hidden nodes with no slot to reach them is noncanonical (the
    // canonical walk below), extra bytes are trailing, fewer are truncated.
    let mut r = Reader::new(hidden);
    let all = read_nodes(&mut r, universes, p_count, &mut terms)?; // ≤ 2³², checked by read_nodes
    match pending {
        Pending::None => {}
        Pending::Body => slot_b = read_slot(&mut r, all)?,
        Pending::Description => {
            let fam = family.as_mut().expect("a family has its fields");
            let m = fam.indices.len() as u32;
            fam.constructors = read_description(&mut r, m, all)?;
        }
    }
    r.finish()?;

    let kind = match kind {
        KIND_DEFINITION => ItemKind::Definition {
            visibility,
            discriminator,
            signature: slot_a,
            body: slot_b,
        },
        KIND_POSIT => ItemKind::Posit {
            label,
            identifier,
            signature: slot_a,
        },
        _ => ItemKind::Family(family.expect("a family has its fields")),
    };
    let item = Item {
        universes,
        posits,
        terms,
        kind,
    };

    // ---- the canonical walk must give back these very bytes (§8.3.4)
    let (p2, h2) = encode_unchecked(&item)?;
    if p2 != public || h2 != hidden {
        return Err(Reason::Noncanonical);
    }

    // ---- scopes (§8.3.4 "作用域")
    check_scopes(&item)?;
    Ok(item)
}

/// The loose bound of every node, in index order (children come first), as a
/// mathematical integer (rule 8.20 item 2): `Var (2³² − 1)` has bound `2³²`.
pub(crate) fn loose_bounds(terms: &Terms) -> Vec<u64> {
    let mut lb: Vec<u64> = Vec::with_capacity(terms.len());
    for node in terms.nodes() {
        let at = |t: &TermId| lb[t.0 as usize];
        let v = match node {
            Node::Sort(_) | Node::Ref { .. } => 0,
            Node::Var(i) => *i as u64 + 1,
            Node::App(a, b) => at(a).max(at(b)),
            Node::Pi(a, b) | Node::Lam(a, b) => at(a).max(at(b).saturating_sub(1)),
            Node::Let(a, b, c) => at(a).max(at(b)).max(at(c).saturating_sub(1)),
        };
        lb.push(v);
    }
    lb
}

fn check_scopes(item: &Item) -> Result<(), Reason> {
    let lb = loose_bounds(&item.terms);
    for s in item.slots() {
        if lb[s.term.0 as usize] > s.depth {
            return Err(Reason::Scope);
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ writing

/// The canonical walk of §8.3.4.
struct Walk<'a> {
    terms: &'a Terms,
    /// Arena id → index in the canonical table.
    memo: Vec<Option<u32>>,
    /// Node bytes → index: deduplication across both segments.
    index: HashMap<Vec<u8>, u32>,
    table: Vec<Vec<u8>>,
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// The longest level this encoder expands: a part, a record or a frame is
/// at most `u32::MAX` bytes (its length is a `u32`), so a longer level can
/// never be sent. A level built in memory with shared subtrees can be
/// exponentially longer than it is held; it is sized over distinct nodes
/// first and refused (`unsupported.limit`) rather than expanded.
const MAX_LEVEL_BYTES: usize = u32::MAX as usize;

fn put_level(out: &mut Vec<u8>, l: &Level) -> Result<(), Reason> {
    if l.depth_capped(MAX_LEVEL_DEPTH) > MAX_LEVEL_DEPTH {
        return Err(Reason::LevelDepth);
    }
    let n = l.encoded_len_capped(MAX_LEVEL_BYTES);
    if n > MAX_LEVEL_BYTES {
        return Err(Reason::Limit);
    }
    out.try_reserve(n).map_err(|_| Reason::Limit)?;
    l.encode(out);
    Ok(())
}

/// The canonical walk's nodes reachable from `roots`, each once, in the order
/// the walk writes them (post-order, children in field order). A root
/// outside the arena is `malformed.noncanonical`, as for the walk.
fn walk_order(terms: &Terms, roots: &[TermId]) -> Result<Vec<TermId>, Reason> {
    let mut seen = vec![false; terms.len()];
    let mut out = Vec::new();
    for root in roots {
        if !terms.contains(*root) {
            return Err(Reason::Noncanonical);
        }
        let mut stack = vec![(*root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if expanded {
                out.push(id);
                continue;
            }
            if seen[id.0 as usize] {
                continue;
            }
            seen[id.0 as usize] = true;
            stack.push((id, true));
            let kids: Vec<TermId> = terms.get(id).children().map(|(c, _)| c).collect();
            stack.extend(kids.into_iter().rev().filter(|c| !seen[c.0 as usize]).map(|c| (c, false)));
        }
    }
    Ok(out)
}

/// Before a probe record is written: in the walk's order, each level's
/// depth (`malformed.level-depth`) and each reference's level count
/// (`malformed.bound`), the format bounds the walk would meet first; then an
/// upper bound of the record's length, every level sized over its distinct
/// nodes, against `room` (`unsupported.limit`). Nothing is expanded.
fn preflight_record(terms: &Terms, roots: &[TermId], room: usize) -> Result<(), Reason> {
    let top = room.saturating_add(1);
    let mut total: usize = 4 + 4 + 4 * roots.len();
    let level = |l: &Level, total: &mut usize| -> Result<(), Reason> {
        if l.depth_capped(MAX_LEVEL_DEPTH) > MAX_LEVEL_DEPTH {
            return Err(Reason::LevelDepth);
        }
        *total = total.saturating_add(l.encoded_len_capped(room)).min(top);
        Ok(())
    };
    for id in walk_order(terms, roots)? {
        match terms.get(id) {
            Node::Sort(l) => {
                total = total.saturating_add(1);
                level(l, &mut total)?;
            }
            Node::Var(_) => total = total.saturating_add(5),
            Node::Ref { levels, .. } => {
                if levels.len() > MAX_REF_LEVELS as usize {
                    return Err(Reason::Bound);
                }
                total = total.saturating_add(1 + 32 + 5 + 4);
                for l in levels {
                    level(l, &mut total)?;
                }
            }
            Node::Pi(..) | Node::Lam(..) | Node::App(..) => total = total.saturating_add(9),
            Node::Let(..) => total = total.saturating_add(13),
        }
    }
    if total > room {
        return Err(Reason::Limit);
    }
    Ok(())
}

/// A list length as the `u32` the bytes write. Lists longer than that have no
/// encoding.
fn len32(n: usize) -> Result<u32, Reason> {
    u32::try_from(n).map_err(|_| Reason::Noncanonical)
}

impl Walk<'_> {
    fn node_bytes(&self, node: &Node) -> Result<Vec<u8>, Reason> {
        let idx = |t: &TermId| self.memo[t.0 as usize].expect("children are walked first");
        let mut out = Vec::new();
        match node {
            Node::Sort(l) => {
                out.push(NODE_SORT);
                put_level(&mut out, l)?;
            }
            Node::Var(i) => {
                out.push(NODE_VAR);
                put_u32(&mut out, *i);
            }
            Node::Ref {
                face,
                selector,
                levels,
            } => {
                out.push(NODE_REF);
                out.extend_from_slice(&face.0);
                match selector {
                    Selector::Item => out.push(SEL_ITEM),
                    Selector::Ctor(k) => {
                        out.push(SEL_CTOR);
                        put_u32(&mut out, *k);
                    }
                    Selector::Rec => out.push(SEL_REC),
                }
                put_u32(&mut out, len32(levels.len())?);
                for l in levels {
                    put_level(&mut out, l)?;
                }
            }
            Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => {
                out.push(match node {
                    Node::Pi(..) => NODE_PI,
                    Node::Lam(..) => NODE_LAM,
                    _ => NODE_APP,
                });
                put_u32(&mut out, idx(a));
                put_u32(&mut out, idx(b));
            }
            Node::Let(a, b, c) => {
                out.push(NODE_LET);
                put_u32(&mut out, idx(a));
                put_u32(&mut out, idx(b));
                put_u32(&mut out, idx(c));
            }
        }
        Ok(out)
    }

    /// Walk one slot: depth-first post-order, children in §8.3.3 order; a node
    /// whose bytes already have an index (in either segment) reuses it, else it
    /// is appended to the current segment (the end of the table).
    fn walk(&mut self, root: TermId) -> Result<u32, Reason> {
        if root.0 as usize >= self.terms.len() {
            return Err(Reason::Noncanonical);
        }
        let mut stack = vec![(root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if self.memo[id.0 as usize].is_some() {
                continue;
            }
            let node = self.terms.get(id);
            if !expanded {
                stack.push((id, true));
                let kids: Vec<TermId> = node.children().map(|(c, _)| c).collect();
                for c in kids.into_iter().rev() {
                    if self.memo[c.0 as usize].is_none() {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            let bytes = self.node_bytes(node)?;
            let i = match self.index.get(&bytes) {
                Some(i) => *i,
                None => {
                    let i = len32(self.table.len())?;
                    self.index.insert(bytes.clone(), i);
                    self.table.push(bytes);
                    i
                }
            };
            self.memo[id.0 as usize] = Some(i);
        }
        Ok(self.memo[root.0 as usize].expect("walked"))
    }

    fn slot(&self, out: &mut Vec<u8>, t: TermId) {
        put_u32(out, self.memo[t.0 as usize].expect("every slot is walked"));
    }

    fn slots(&self, out: &mut Vec<u8>, ts: &[TermId]) {
        for t in ts {
            self.slot(out, *t);
        }
    }

    fn description(&self, out: &mut Vec<u8>, fam: &Family) -> Result<(), Reason> {
        put_u32(out, len32(fam.constructors.len())?);
        for c in &fam.constructors {
            put_u32(out, len32(c.fields.len())?);
            for f in &c.fields {
                match f {
                    Field::Ordinary(a) => {
                        out.push(FIELD_ORDINARY);
                        self.slot(out, *a);
                    }
                    Field::Recursive { binders, indices } => {
                        out.push(FIELD_RECURSIVE);
                        put_u32(out, len32(binders.len())?);
                        self.slots(out, binders);
                        self.slots(out, indices);
                    }
                }
            }
            self.slots(out, &c.indices);
        }
        Ok(())
    }
}

/// The canonical bytes of `item`, written exactly as given (posits in the given
/// order, flags as given): the decoder judges the result.
fn encode_unchecked(item: &Item) -> Result<(Vec<u8>, Vec<u8>), Reason> {
    // Every result-index list must have the family's m entries: the bytes carry
    // no count for them, so a different length has no encoding of its own.
    if let ItemKind::Family(f) = &item.kind {
        let m = f.indices.len();
        for c in &f.constructors {
            let rec_ok = c.fields.iter().all(|fl| match fl {
                Field::Recursive { indices, .. } => indices.len() == m,
                Field::Ordinary(_) => true,
            });
            if c.indices.len() != m || !rec_ok {
                return Err(Reason::Noncanonical);
            }
        }
    }
    let mut w = Walk {
        terms: &item.terms,
        memo: vec![None; item.terms.len()],
        index: HashMap::new(),
        table: Vec::new(),
    };
    let slots = item.slots();
    for s in slots.iter().filter(|s| s.public) {
        w.walk(s.term)?;
    }
    let p_count = w.table.len();
    for s in slots.iter().filter(|s| !s.public) {
        w.walk(s.term)?;
    }

    let mut public = Vec::new();
    let mut hidden = Vec::new();
    let segment = |out: &mut Vec<u8>, nodes: &[Vec<u8>]| -> Result<(), Reason> {
        put_u32(out, len32(nodes.len())?);
        for n in nodes {
            out.extend_from_slice(n);
        }
        Ok(())
    };
    let header = |out: &mut Vec<u8>, kind: u8, vis: Visibility, disc: &Option<Digest>| {
        out.push(kind);
        put_u32(out, item.universes);
        out.push(match vis {
            Visibility::Shown => VIS_SHOWN,
            Visibility::Hidden => VIS_HIDDEN,
        });
        match disc {
            None => out.push(0x00),
            Some(d) => {
                out.push(0x01);
                out.extend_from_slice(&d.0);
            }
        }
    };
    let posits = |out: &mut Vec<u8>| -> Result<(), Reason> {
        put_u32(out, len32(item.posits.len())?);
        for f in &item.posits {
            out.extend_from_slice(&f.0);
        }
        Ok(())
    };
    match &item.kind {
        ItemKind::Definition {
            visibility,
            discriminator,
            signature,
            body,
        } => {
            header(&mut public, KIND_DEFINITION, *visibility, discriminator);
            posits(&mut public)?;
            segment(&mut public, &w.table[..p_count])?;
            w.slot(&mut public, *signature);
            segment(&mut hidden, &w.table[p_count..])?;
            match visibility {
                Visibility::Shown => w.slot(&mut public, *body),
                Visibility::Hidden => w.slot(&mut hidden, *body),
            }
        }
        ItemKind::Posit {
            label,
            identifier,
            signature,
        } => {
            public.push(KIND_POSIT);
            put_u32(&mut public, item.universes);
            public.push(label.byte());
            public.extend_from_slice(&identifier.0);
            posits(&mut public)?;
            segment(&mut public, &w.table[..p_count])?;
            w.slot(&mut public, *signature);
            segment(&mut hidden, &w.table[p_count..])?;
        }
        ItemKind::Family(f) => {
            header(&mut public, KIND_FAMILY, f.visibility, &f.discriminator);
            posits(&mut public)?;
            segment(&mut public, &w.table[..p_count])?;
            put_u32(&mut public, len32(f.params.len())?);
            w.slots(&mut public, &f.params);
            put_u32(&mut public, len32(f.indices.len())?);
            w.slots(&mut public, &f.indices);
            put_level(&mut public, &f.sort)?;
            segment(&mut hidden, &w.table[p_count..])?;
            match f.visibility {
                Visibility::Shown => w.description(&mut public, f)?,
                Visibility::Hidden => w.description(&mut hidden, f)?,
            }
        }
    }
    Ok((public, hidden))
}

impl Item {
    /// The canonical public and hidden parts of this item. The output is checked
    /// by [`decode`] (without length limits), so this never returns bytes the
    /// decoder refuses: an item with no canonical encoding (a scope error, a level
    /// parameter out of range, a bound, the byte-level discriminator rule, posits
    /// not strictly ascending, …) gets the decoder's reason code. An item whose
    /// shape the bytes cannot express (result-index lists of a length other than
    /// the family's m, a slot outside the arena) is `malformed.noncanonical`.
    pub fn encode(&self) -> Result<(Vec<u8>, Vec<u8>), Reason> {
        let (public, hidden) = encode_unchecked(self)?;
        decode(&public, &hidden, &Limits::NONE)?;
        Ok((public, hidden))
    }
}

// ------------------------------------------------------------------ probe records

/// Decode a probe record (§12.3): `u32 P`, `P` nodes (§8.3.3) with no level
/// parameter (any `param` is `malformed.level-param`), `u32 q` (not `arity`:
/// `malformed.probe-arity`, decided when `q` is read), `q` slots of scope
/// depth 0; read exactly; the node table the canonical walk from the slots
/// gives (§8.3.4). Returns the table and the slots' terms.
pub(crate) fn decode_probe_record(bytes: &[u8], arity: u32) -> Result<(Terms, Vec<TermId>), Reason> {
    let mut terms = Terms::new();
    let mut r = Reader::new(bytes);
    let p = read_nodes(&mut r, 0, 0, &mut terms)?;
    let q = r.u32()?;
    if q != arity {
        return Err(Reason::ProbeArity);
    }
    let slots = read_slots(&mut r, q, p)?;
    r.finish()?;
    if encode_record_unchecked(&terms, &slots)? != bytes {
        return Err(Reason::Noncanonical);
    }
    let lb = loose_bounds(&terms);
    if slots.iter().any(|s| lb[s.0 as usize] > 0) {
        return Err(Reason::Scope);
    }
    Ok((terms, slots))
}

fn encode_record_unchecked(terms: &Terms, roots: &[TermId]) -> Result<Vec<u8>, Reason> {
    let mut w = Walk {
        terms,
        memo: vec![None; terms.len()],
        index: HashMap::new(),
        table: Vec::new(),
    };
    for r in roots {
        w.walk(*r)?;
    }
    let mut out = Vec::new();
    put_u32(&mut out, len32(w.table.len())?);
    for n in &w.table {
        out.extend_from_slice(n);
    }
    put_u32(&mut out, len32(roots.len())?);
    w.slots(&mut out, roots);
    Ok(out)
}

/// The canonical probe record of closed terms of `terms` (§12.3): the probe
/// sent by a client, or the type `infer_closed` answers. An error is the
/// reason the bytes cannot be written: a level deeper than 256
/// (`malformed.level-depth`), a reference with more than 256 levels
/// (`malformed.bound`), a level parameter (`malformed.level-param`), a free
/// variable (`malformed.scope`), more nodes than a `u32` index
/// (`malformed.noncanonical`); or a record longer than `u32::MAX` bytes,
/// which no frame can carry (`unsupported.limit`, decided before anything is
/// expanded).
pub fn encode_probe_record(terms: &Terms, roots: &[TermId]) -> Result<Vec<u8>, Reason> {
    encode_probe_record_within(terms, roots, MAX_LEVEL_BYTES)
}

/// As [`encode_probe_record`], for a record of at most `room` bytes: longer
/// is `unsupported.limit`, decided over distinct nodes before anything is
/// expanded or allocated (the format bounds the walk would meet first are
/// reported before it).
pub(crate) fn encode_probe_record_within(terms: &Terms, roots: &[TermId], room: usize) -> Result<Vec<u8>, Reason> {
    preflight_record(terms, roots, room)?;
    let bytes = encode_record_unchecked(terms, roots)?;
    let arity = len32(roots.len())?;
    decode_probe_record(&bytes, arity)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The node-count arithmetic at the edge of `u32`, without allocating a
    /// table of that size: `P + H = 2³²` is a table whose last node is
    /// `0xFFFFFFFF`, which a slot can write; one node more is not.
    #[test]
    fn the_last_index_a_slot_can_write() {
        let two32 = 1u64 << 32;
        assert_eq!(segment_end(0, u32::MAX), Ok(two32 - 1));
        assert_eq!(segment_end(1, u32::MAX), Ok(two32));
        assert_eq!(segment_end(two32 - 1, 1), Ok(two32));
        assert_eq!(segment_end(two32, 0), Ok(two32));
        assert_eq!(segment_end(2, u32::MAX), Err(Reason::Noncanonical));
        assert_eq!(segment_end(two32, 1), Err(Reason::Noncanonical));
        assert!(slot_below(u32::MAX, two32));
        assert!(!slot_below(u32::MAX, two32 - 1));
        assert!(!slot_below(5, 5));
        assert!(slot_below(4, 5));
    }
}
