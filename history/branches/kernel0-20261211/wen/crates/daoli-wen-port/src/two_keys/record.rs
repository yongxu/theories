//! A third reader of item records (SPEC-0 §8.3.2–8.3.5, rule 3.2) and probe records (§12.3),
//! written here from the contract, independent of both keys' decoders.
//!
//! It does not stop at the first fault. It reads as far as the bytes allow and collects every
//! malformation it can establish, by its reason code (KV README §2.6): a fault found before the
//! bytes run out is a fault of the input whatever follows it. The set is the witness the
//! comparison asks for before it tolerates two keys naming two different byte-level faults of
//! one input (revision-4 queue: several genuine faults in one input). It also reads the type
//! record a probe answer carries (§12.3), which must be a canonical closed record.

use std::collections::{BTreeSet, HashMap};

pub type D = [u8; 32];

/// One node as read: its tag, the bytes after the tag of a leaf (`Sort`, `Var`, `Ref`), and the
/// children of the others.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RNode {
    pub tag: u8,
    pub leaf: Vec<u8>,
    pub kids: Vec<u32>,
}

impl RNode {
    /// The node's bytes with `kids` written as its children (§8.3.3).
    fn bytes_with(&self, kids: &[u32]) -> Vec<u8> {
        let mut out = vec![self.tag];
        out.extend_from_slice(&self.leaf);
        for k in kids {
            out.extend(k.to_le_bytes());
        }
        out
    }
    /// The face a `Ref` names.
    pub fn face(&self) -> Option<D> {
        (self.tag == 2).then(|| self.leaf[..32].try_into().unwrap())
    }
}

/// A slot (§8.3.5): the node it names, its scope depth, whether it is in the public part.
#[derive(Clone, Copy, Debug)]
pub struct RSlot {
    pub node: u32,
    pub depth: u64,
    pub public: bool,
}

/// What the reader established about one record.
#[derive(Clone, Debug, Default)]
pub struct Read {
    /// Every malformation found, as `malformed.*` codes.
    pub faults: BTreeSet<&'static str>,
    /// The bytes were read to the end of the structure (no truncation, no unknown tag).
    pub complete: bool,
    pub kind: Option<u8>,
    pub universes: u32,
    pub visibility: Option<u8>,
    /// Offset of the discriminator flag in the public part, and its value.
    pub disc_flag: Option<(usize, u8)>,
    pub posits: Vec<D>,
    pub public_nodes: Vec<RNode>,
    pub hidden_nodes: Vec<RNode>,
    pub slots: Vec<RSlot>,
    /// For a probe record: the number of slots `q`, and whether it was read.
    pub q: u32,
    pub q_read: bool,
}

impl Read {
    pub fn nodes(&self) -> impl Iterator<Item = &RNode> {
        self.public_nodes.iter().chain(&self.hidden_nodes)
    }
    /// Every face a `Ref` of the record names.
    pub fn faces(&self) -> BTreeSet<D> {
        self.nodes().filter_map(RNode::face).collect()
    }
}

struct Stop;

struct Reader<'a> {
    b: &'a [u8],
    at: usize,
    universes: u32,
    faults: BTreeSet<&'static str>,
}

impl<'a> Reader<'a> {
    fn fault(&mut self, code: &'static str) {
        self.faults.insert(code);
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], Stop> {
        if self.b.len() - self.at < n {
            self.fault("malformed.truncated");
            return Err(Stop);
        }
        let s = &self.b[self.at..self.at + n];
        self.at += n;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, Stop> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, Stop> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    /// One level (§8.3.2), read without recursion; its bytes are returned as written.
    fn level(&mut self) -> Result<Vec<u8>, Stop> {
        let start = self.at;
        // Children still to read for each open node.
        let mut open: Vec<u8> = Vec::new();
        let mut deepest = 0usize;
        loop {
            let tag = self.u8()?;
            deepest = deepest.max(open.len() + 1);
            if deepest > 256 {
                self.fault("malformed.level-depth");
            }
            match tag {
                0x00 => {}
                0x04 => {
                    let i = self.u32()?;
                    if i >= self.universes {
                        self.fault("malformed.level-param");
                    }
                }
                0x01 => {
                    open.push(1);
                    continue;
                }
                0x02 | 0x03 => {
                    open.push(2);
                    continue;
                }
                _ => {
                    self.fault("malformed.tag");
                    return Err(Stop);
                }
            }
            // A leaf is complete: close every node whose last child it completes.
            loop {
                match open.last_mut() {
                    None => return Ok(self.b[start..self.at].to_vec()),
                    Some(n) => {
                        *n -= 1;
                        if *n == 0 {
                            open.pop();
                        } else {
                            break;
                        }
                    }
                }
            }
        }
    }

    /// One node at index `index` (§8.3.3).
    fn node(&mut self, index: u32) -> Result<RNode, Stop> {
        let tag = self.u8()?;
        let start = self.at;
        let kids = match tag {
            0x00 => {
                self.level()?;
                0
            }
            0x01 => {
                self.u32()?;
                0
            }
            0x02 => {
                self.take(32)?;
                match self.u8()? {
                    0x00 | 0x02 => {}
                    0x01 => {
                        self.u32()?;
                    }
                    _ => {
                        self.fault("malformed.tag");
                        return Err(Stop);
                    }
                }
                let n = self.u32()?;
                if n > 256 {
                    self.fault("malformed.bound");
                }
                for _ in 0..n {
                    self.level()?;
                }
                0
            }
            0x03..=0x05 => 2,
            0x06 => 3,
            _ => {
                self.fault("malformed.tag");
                return Err(Stop);
            }
        };
        let leaf = self.b[start..self.at].to_vec();
        let mut v = Vec::with_capacity(kids);
        for _ in 0..kids {
            let k = self.u32()?;
            if k >= index {
                self.fault("malformed.noncanonical");
            }
            v.push(k);
        }
        Ok(RNode { tag, leaf, kids: v })
    }

    fn nodes(&mut self, first: u32, out: &mut Vec<RNode>) -> Result<(), Stop> {
        let n = self.u32()?;
        for i in 0..n {
            let node = self.node(first.saturating_add(i))?;
            out.push(node);
        }
        Ok(())
    }

    fn slot(&mut self, depth: u64, public: bool, bound: u32, slots: &mut Vec<RSlot>) -> Result<(), Stop> {
        let node = self.u32()?;
        if node >= bound {
            self.fault("malformed.noncanonical");
        }
        slots.push(RSlot { node, depth, public });
        Ok(())
    }

    /// A description (§8.3.5) of a family with `p` parameters and `m` indices; slot depths by
    /// rule 3.2.
    fn description(&mut self, p: u64, m: u32, public: bool, bound: u32, slots: &mut Vec<RSlot>) -> Result<(), Stop> {
        let c = self.u32()?;
        for _ in 0..c {
            let n = self.u32()?;
            for t in 1..=n as u64 {
                match self.u8()? {
                    0x00 => self.slot(p + t - 1, public, bound, slots)?,
                    0x01 => {
                        let k = self.u32()? as u64;
                        for l in 1..=k {
                            self.slot(p + t - 1 + l - 1, public, bound, slots)?;
                        }
                        for _ in 0..m {
                            self.slot(p + t - 1 + k, public, bound, slots)?;
                        }
                    }
                    _ => {
                        self.fault("malformed.tag");
                        return Err(Stop);
                    }
                }
            }
            for _ in 0..m {
                self.slot(p + n as u64, public, bound, slots)?;
            }
        }
        Ok(())
    }
}

/// The loose bound `lb` of every node (§8.3.4), children before parents.
fn loose_bounds(nodes: &[&RNode]) -> Vec<u64> {
    let mut lb: Vec<u64> = Vec::with_capacity(nodes.len());
    for n in nodes {
        let at = |k: u32| lb[k as usize];
        let v = match n.tag {
            0x01 => u32::from_le_bytes(n.leaf[..4].try_into().unwrap()) as u64 + 1,
            0x03 | 0x04 => at(n.kids[0]).max(at(n.kids[1]).saturating_sub(1)),
            0x05 => at(n.kids[0]).max(at(n.kids[1])),
            0x06 => at(n.kids[0]).max(at(n.kids[1])).max(at(n.kids[2]).saturating_sub(1)),
            _ => 0,
        };
        lb.push(v);
    }
    lb
}

/// The canonical traversal (§8.3.4) rebuilt from the slots: the two segments it writes and the
/// slot values, as node bytes.
fn rebuild(nodes: &[&RNode], slots: &[RSlot]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>, Vec<u32>) {
    let mut seg: [Vec<Vec<u8>>; 2] = [Vec::new(), Vec::new()];
    let mut index: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut new_of: Vec<Option<u32>> = vec![None; nodes.len()];
    let mut values = Vec::new();
    let mut sealed: Option<u32> = None;
    for s in slots {
        let current = if s.public { 0 } else { 1 };
        if !s.public && sealed.is_none() {
            sealed = Some(seg[0].len() as u32);
        }
        // Post-order, children in field order, without recursion.
        let mut stack = vec![(s.node, false)];
        while let Some((id, ready)) = stack.pop() {
            if new_of[id as usize].is_some() {
                continue;
            }
            let n = nodes[id as usize];
            if !ready {
                stack.push((id, true));
                for k in n.kids.iter().rev() {
                    if new_of[*k as usize].is_none() {
                        stack.push((*k, false));
                    }
                }
                continue;
            }
            let kids: Vec<u32> = n.kids.iter().map(|k| new_of[*k as usize].unwrap()).collect();
            let bytes = n.bytes_with(&kids);
            let at = match index.get(&bytes) {
                Some(i) => *i,
                None => {
                    let base = if current == 0 { 0 } else { sealed.unwrap() };
                    let i = base + seg[current].len() as u32;
                    seg[current].push(bytes.clone());
                    index.insert(bytes, i);
                    i
                }
            };
            new_of[id as usize] = Some(at);
        }
        values.push(new_of[s.node as usize].unwrap());
    }
    let [public, hidden] = seg;
    (public, hidden, values)
}

/// The checks that need the whole record: scope, duplicates, the canonical traversal.
fn finish(read: &mut Read, r_faults: &mut BTreeSet<&'static str>) {
    let all: Vec<&RNode> = read.public_nodes.iter().chain(&read.hidden_nodes).collect();
    // Two nodes with the same bytes are a fault whatever else holds.
    let mut seen = std::collections::HashSet::new();
    for n in &all {
        if !seen.insert(n.bytes_with(&n.kids)) {
            r_faults.insert("malformed.noncanonical");
        }
    }
    if !read.complete {
        return;
    }
    let indices_ok = all.iter().enumerate().all(|(i, n)| n.kids.iter().all(|k| (*k as usize) < i))
        && read.slots.iter().all(|s| (s.node as usize) < all.len());
    if !indices_ok {
        r_faults.insert("malformed.noncanonical");
        return;
    }
    let lb = loose_bounds(&all);
    for s in &read.slots {
        if lb[s.node as usize] > s.depth {
            r_faults.insert("malformed.scope");
        }
    }
    let (public, hidden, values) = rebuild(&all, &read.slots);
    let written = |v: &[RNode]| -> Vec<Vec<u8>> { v.iter().map(|n| n.bytes_with(&n.kids)).collect() };
    let slot_values: Vec<u32> = read.slots.iter().map(|s| s.node).collect();
    if public != written(&read.public_nodes) || hidden != written(&read.hidden_nodes) || values != slot_values {
        r_faults.insert("malformed.noncanonical");
    }
}

/// Read an item's two parts.
pub fn read_item(public: &[u8], hidden: &[u8]) -> Read {
    let mut out = Read::default();
    let mut r = Reader { b: public, at: 0, universes: 0, faults: BTreeSet::new() };
    let mut hidden_faults = BTreeSet::new();
    // A family's parameter and index counts, for a description in the hidden part.
    let mut pm: Option<(u64, u32)> = None;
    let ok = (|| -> Result<(), Stop> {
        let kind = r.u8()?;
        if kind > 2 {
            r.fault("malformed.tag");
            return Err(Stop);
        }
        out.kind = Some(kind);
        let n = r.u32()?;
        if n > 255 {
            r.fault("malformed.bound");
        }
        r.universes = n;
        out.universes = n;
        if kind == 0 || kind == 1 {
            let vis = r.u8()?;
            let at = r.at;
            let flag = r.u8()?;
            if vis > 1 || flag > 1 {
                r.fault("malformed.flag");
                return Err(Stop);
            }
            out.visibility = Some(vis);
            out.disc_flag = Some((at, flag));
            if flag == 1 {
                r.take(32)?;
            }
            if (kind == 0 && vis == 0 && flag == 1) || (kind == 1 && vis == 1 && flag == 0) {
                r.fault("malformed.discriminator");
            }
        } else {
            let label = r.u8()?;
            if !(1..=3).contains(&label) {
                r.fault("malformed.tag");
            }
            r.take(32)?;
        }
        let s = r.u32()?;
        for _ in 0..s {
            let f: D = r.take(32)?.try_into().unwrap();
            if out.posits.last().is_some_and(|last| *last >= f) {
                r.fault("malformed.posit-order");
            }
            out.posits.push(f);
        }
        r.nodes(0, &mut out.public_nodes)?;
        let p_count = out.public_nodes.len() as u32;
        let shown = out.visibility == Some(0);
        match kind {
            0 => {
                r.slot(0, true, p_count, &mut out.slots)?;
                if shown {
                    r.slot(0, true, p_count, &mut out.slots)?;
                }
            }
            2 => r.slot(0, true, p_count, &mut out.slots)?,
            _ => {
                let p = r.u32()?;
                for j in 1..=p as u64 {
                    r.slot(j - 1, true, p_count, &mut out.slots)?;
                }
                let m = r.u32()?;
                for j in 1..=m as u64 {
                    r.slot(p as u64 + j - 1, true, p_count, &mut out.slots)?;
                }
                r.level()?;
                pm = Some((p as u64, m));
                if shown {
                    r.description(p as u64, m, true, p_count, &mut out.slots)?;
                }
            }
        }
        if r.at < public.len() {
            r.fault("malformed.trailing");
        }
        Ok(())
    })()
    .is_ok();
    let mut public_faults = std::mem::take(&mut r.faults);
    let mut complete = ok;
    if ok {
        let p_count = out.public_nodes.len() as u32;
        let mut h = Reader { b: hidden, at: 0, universes: out.universes, faults: BTreeSet::new() };
        let shown = out.visibility == Some(0);
        let hok = (|| -> Result<(), Stop> {
            h.nodes(p_count, &mut out.hidden_nodes)?;
            let bound = p_count + out.hidden_nodes.len() as u32;
            match (out.kind, shown) {
                (Some(0), false) => h.slot(0, false, bound, &mut out.slots)?,
                (Some(1), false) => {
                    let (p, m) = pm.unwrap_or((0, 0));
                    h.description(p, m, false, bound, &mut out.slots)?;
                }
                _ => {}
            }
            if h.at < hidden.len() {
                h.fault("malformed.trailing");
            }
            Ok(())
        })()
        .is_ok();
        hidden_faults = h.faults;
        complete = hok;
    }
    public_faults.append(&mut hidden_faults);
    out.complete = complete;
    finish(&mut out, &mut public_faults);
    out.faults = public_faults;
    out
}

/// Read a probe record (§12.3): `u32 P`, P nodes, `u32 q`, q slots of depth 0; no level
/// parameter; read exactly.
pub fn read_probe(record: &[u8]) -> Read {
    let mut out = Read::default();
    let mut r = Reader { b: record, at: 0, universes: 0, faults: BTreeSet::new() };
    let ok = (|| -> Result<(), Stop> {
        r.nodes(0, &mut out.public_nodes)?;
        let p_count = out.public_nodes.len() as u32;
        let q = r.u32()?;
        out.q = q;
        out.q_read = true;
        for _ in 0..q {
            r.slot(0, true, p_count, &mut out.slots)?;
        }
        if r.at < record.len() {
            r.fault("malformed.trailing");
        }
        Ok(())
    })()
    .is_ok();
    let mut faults = std::mem::take(&mut r.faults);
    out.complete = ok;
    finish(&mut out, &mut faults);
    out.faults = faults;
    out
}

/// The value of a closed level (no parameter), written as §8.3.2 bytes; `None` if it is not one.
pub fn level_value(bytes: &[u8]) -> Option<u64> {
    fn go(b: &[u8], at: &mut usize, depth: u32) -> Option<u64> {
        if depth > 300 {
            return None;
        }
        let tag = *b.get(*at)?;
        *at += 1;
        Some(match tag {
            0 => 0,
            1 => go(b, at, depth + 1)? + 1,
            2 => {
                let x = go(b, at, depth + 1)?;
                x.max(go(b, at, depth + 1)?)
            }
            3 => {
                let x = go(b, at, depth + 1)?;
                let y = go(b, at, depth + 1)?;
                if y == 0 {
                    0
                } else {
                    x.max(y)
                }
            }
            _ => return None,
        })
    }
    let mut at = 0;
    let v = go(bytes, &mut at, 0)?;
    (at == bytes.len()).then_some(v)
}

/// The loose bound of every node of a record read whole (§8.3.4).
pub fn bounds(read: &Read) -> Vec<u64> {
    let all: Vec<&RNode> = read.nodes().collect();
    loose_bounds(&all)
}

/// The canonical probe record (§12.3) of the closed subterm at `node` of a record read whole:
/// one slot, the node table the canonical traversal from it writes.
pub fn subterm_record(read: &Read, node: u32) -> Vec<u8> {
    let all: Vec<&RNode> = read.nodes().collect();
    let (public, _, values) = rebuild(&all, &[RSlot { node, depth: 0, public: true }]);
    let mut out = (public.len() as u32).to_le_bytes().to_vec();
    for n in public {
        out.extend(n);
    }
    out.extend(1u32.to_le_bytes());
    out.extend(values[0].to_le_bytes());
    out
}

/// The type record of an accepted `infer_closed` answer must be a canonical closed probe record
/// with one slot (§12.3): its faults, empty when it is one.
pub fn type_record_faults(record: &[u8]) -> Vec<String> {
    let r = read_probe(record);
    let mut out: Vec<String> = r.faults.iter().map(|f| f.to_string()).collect();
    if r.q_read && r.q != 1 {
        out.push(format!("q = {} (one type)", r.q));
    }
    out
}
