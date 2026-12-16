//! Part 4: a seeded, deterministic generator of mutated frames over the frames of parts 1 and 2,
//! each submitted to both keys on the snapshot its base frame ran on, and of well-typed
//! variations of them.
//!
//! Bases: the cases `11r … 11r + 10` form round `r`; round `r` draws its bases from the 31
//! library frames when `r % LIBRARY_ROUND == 0` and from the vector frames otherwise (a library
//! frame costs the keys up to a whole unit of typing per case, a vector frame almost nothing).
//! A draw whose kind does not apply to its base (a swap in a frame of one item, a level edit in
//! a probe) is drawn again. Any case is reproduced by [`replay`].
//!
//! Kinds, taken in turn (case `c` has kind `KINDS[c % 11]`):
//!
//! * `flip`: one bit of one byte.
//! * `truncate`: the frame cut at a position, the outer length cut with it.
//! * `truncate-eof`: the frame cut at a position, the outer length kept (the stream ends early).
//! * `duplicate`: an admission's item copied to a later position (N grows by one).
//! * `swap`: two items of an admission exchanged.
//! * `count`: a count or length field changed (N, K, a part length, a probe record's length or
//!   its node count) by one of a few small or extreme edits.
//! * `level`: in one item of an admission, one level of a `Ref` (or of a `Sort`, when the item
//!   has no level arguments) changed: wrapped in `succ`, set to zero, its parameter index raised,
//!   or the `Ref`'s argument list shortened or lengthened; re-encoded canonically with the first
//!   key's public encoder (`Item::encode`); the frame rebuilt.
//! * `selection`: an admission's explicit selection changed: a pair added that the snapshot has,
//!   or one it lacks; a pair removed; two pairs out of order; a pair repeated.
//! * `level-rename` (well-typed): in a frame both keys committed, one item with level
//!   parameters gets them renamed consistently (rotated) or one unused parameter more; the frame
//!   cut after that item. Both keys must commit it.
//! * `family` (well-typed): in a frame both keys committed, one family's description loses its
//!   last constructor (only when the family names no posit), gains a copy of its first, or has
//!   its first two exchanged; the frame cut after that family. Both keys must commit it.
//! * `conv` (semantic): a `conv_closed` probe on the whole library of two references (or a
//!   reference and a definition's body) at random concrete levels.
//!
//! Every case is judged by [`super::judge`] on every field, reason codes included; a reason
//! difference is tolerated only with its witness. The ledger counts, per kind and origin, the
//! distinct inputs submitted, the reason codes compared, and the cases that reached typing in
//! both keys.

use super::keys::{admit_frame, probe_frame, read_admit, Keys};
use super::library::Library;
use super::reply::{Reply, D};
use super::{law_id, run_case, Tally};
use crate::util::J;
use daoli_wen_kernel::{self as ka, Level, Node, Selector};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub const PART: &str = "4_mutations";
pub const SEED: u64 = 0x2_3_2d_6b65_7973;
/// Of every `LIBRARY_ROUND` rounds of the eight kinds, one draws its bases from the library
/// frames of part 2 and the others from the vector frames of part 1.
pub const LIBRARY_ROUND: usize = 8;
pub const KINDS: [&str; 11] = [
    "flip",
    "truncate",
    "truncate-eof",
    "duplicate",
    "swap",
    "count",
    "level",
    "selection",
    "level-rename",
    "family",
    "conv",
];

/// A frame of part 1 or 2 with the snapshot it ran on.
pub struct Base {
    pub name: String,
    pub setup: String,
    pub keys: Rc<Keys>,
    pub declared: u32,
    pub frame: Vec<u8>,
    /// Both keys committed it, or both answered its probe with acceptance.
    pub clean: bool,
}

/// splitmix64.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

pub struct Mutant {
    pub declared: u32,
    pub bytes: Vec<u8>,
    pub what: String,
    /// A well-typed variation: both keys must commit it.
    pub expect_commit: bool,
    /// The keys it runs on, when not its base's (a `conv` probe runs on the whole library).
    pub keys: Option<Rc<Keys>>,
}

fn law_of(frame: &[u8]) -> D {
    frame[1..33].try_into().unwrap()
}

/// The positions of the count and length fields of a frame, with names.
fn count_fields(frame: &[u8]) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    if frame.len() < 45 {
        return out;
    }
    if frame[0] != 0 {
        out.push((41, "probe record length".to_string()));
        if frame.len() >= 49 {
            out.push((45, "probe node count P".to_string()));
        }
        return out;
    }
    out.push((41, "item count N".to_string()));
    if let Some((_, items, _)) = read_admit(frame) {
        let mut at = 45;
        for (i, (p, h)) in items.iter().enumerate() {
            out.push((at, format!("item {i} public length")));
            at += 4 + p.len();
            out.push((at, format!("item {i} hidden length")));
            at += 4 + h.len();
        }
        out.push((at, "selection count K".to_string()));
    }
    out
}

/// The level-bearing nodes of an item: (node index, whether it is a `Ref`).
fn level_nodes(item: &ka::Item) -> Vec<(usize, bool)> {
    let refs: Vec<(usize, bool)> = item
        .terms
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, n)| matches!(n, Node::Ref { levels, .. } if !levels.is_empty()))
        .map(|(i, _)| (i, true))
        .collect();
    if !refs.is_empty() {
        return refs;
    }
    item.terms
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, n)| matches!(n, Node::Sort(_)))
        .map(|(i, _)| (i, false))
        .collect()
}

fn edit_level(l: &Level, how: usize) -> Option<Level> {
    match how {
        0 => Some(Level::succ(l.clone())),
        1 => (l != &Level::Zero).then_some(Level::Zero),
        _ => match l {
            Level::Param(i) => Some(Level::Param(i + 1)),
            Level::Succ(inner) => Some((**inner).clone()),
            _ => None,
        },
    }
}

/// One level edit of item `item`, re-encoded; `None` when no edit of this node encodes.
fn mutate_level(item: &ka::Item, node: usize, is_ref: bool, rng: &mut Rng) -> Option<((Vec<u8>, Vec<u8>), String)> {
    let options = if is_ref { 5 } else { 3 };
    let first = rng.below(options);
    for o in 0..options {
        let how = (first + o) % options;
        let mut nodes: Vec<Node> = item.terms.nodes().to_vec();
        let what = match &mut nodes[node] {
            Node::Sort(l) => {
                let Some(new) = edit_level(l, how) else { continue };
                *l = new;
                format!("node {node}: Sort level edit {how}")
            }
            Node::Ref { levels, .. } => match how {
                3 => {
                    levels.pop();
                    format!("node {node}: Ref level list shortened")
                }
                4 => {
                    levels.push(Level::Zero);
                    format!("node {node}: Ref level list lengthened")
                }
                _ => {
                    let j = rng.below(levels.len());
                    let Some(l) = edit_level(&levels[j], how) else { continue };
                    levels[j] = l;
                    format!("node {node}: Ref level {j} edit {how}")
                }
            },
            _ => return None,
        };
        let mut terms = ka::Terms::new();
        for n in nodes {
            terms.push(n);
        }
        let mut changed = item.clone();
        changed.terms = terms;
        if let Ok(parts) = changed.encode() {
            return Some((parts, what));
        }
    }
    None
}

pub fn apply(kind: &str, base: &Base, rng: &mut Rng) -> Option<Mutant> {
    let frame = &base.frame;
    let len = frame.len();
    let extra = base.declared.saturating_sub(len as u32);
    let whole = |bytes: Vec<u8>, what: String| Mutant {
        declared: bytes.len() as u32 + extra,
        bytes,
        what,
        expect_commit: false,
        keys: None,
    };
    match kind {
        "flip" => {
            if len == 0 {
                return None;
            }
            let (pos, bit) = (rng.below(len), rng.below(8));
            let mut b = frame.clone();
            b[pos] ^= 1 << bit;
            Some(whole(b, format!("byte {pos} bit {bit} flipped")))
        }
        "truncate" | "truncate-eof" => {
            if len == 0 {
                return None;
            }
            let cut = rng.below(len);
            let bytes = frame[..cut].to_vec();
            if kind == "truncate" {
                Some(whole(bytes, format!("cut at {cut} of {len}")))
            } else {
                Some(Mutant {
                    declared: base.declared,
                    bytes,
                    what: format!("stream ends after {cut} of {} bytes", base.declared),
                    expect_commit: false,
                    keys: None,
                })
            }
        }
        "duplicate" | "swap" => {
            let (budget, mut items, sel) = read_admit(frame)?;
            let n = items.len();
            if n == 0 {
                return None;
            }
            let what = if kind == "duplicate" {
                let i = rng.below(n);
                let j = i + 1 + rng.below(n - i);
                let copy = items[i].clone();
                items.insert(j, copy);
                format!("item {i} copied to position {j}")
            } else {
                if n < 2 {
                    return None;
                }
                let i = rng.below(n);
                let j = (i + 1 + rng.below(n - 1)) % n;
                items.swap(i, j);
                format!("items {} and {} swapped", i.min(j), i.max(j))
            };
            Some(whole(admit_frame(&law_of(frame), budget, &items, &sel), what))
        }
        "count" => {
            let fields = count_fields(frame);
            if fields.is_empty() {
                return None;
            }
            let (at, name) = &fields[rng.below(fields.len())];
            let old = u32::from_le_bytes(frame[*at..*at + 4].try_into().unwrap());
            let (new, how) = match rng.below(8) {
                0 => (old.wrapping_add(1), "+1"),
                1 => (old.wrapping_sub(1), "-1"),
                2 => (old.wrapping_add(2), "+2"),
                3 => (old.wrapping_sub(2), "-2"),
                4 => (old.wrapping_mul(2), "*2"),
                5 => (0, "=0"),
                6 => (u32::MAX, "=0xFFFFFFFF"),
                _ => (old.wrapping_add(64), "+64"),
            };
            if new == old {
                return None;
            }
            let mut b = frame.clone();
            b[*at..*at + 4].copy_from_slice(&new.to_le_bytes());
            Some(whole(b, format!("{name} at byte {at}: {old} {how} = {new}")))
        }
        "level" => {
            let (budget, mut items, sel) = read_admit(frame)?;
            if items.is_empty() {
                return None;
            }
            let i = rng.below(items.len());
            let item = ka::decode(&items[i].0, &items[i].1, &ka::Limits::NONE).ok()?;
            let nodes = level_nodes(&item);
            if nodes.is_empty() {
                return None;
            }
            let (node, is_ref) = nodes[rng.below(nodes.len())];
            let (parts, what) = mutate_level(&item, node, is_ref, rng)?;
            items[i] = parts;
            Some(whole(admit_frame(&law_of(frame), budget, &items, &sel), format!("item {i}, {what}")))
        }
        "selection" => {
            let (budget, items, mut sel) = read_admit(frame)?;
            let env = base.keys.a.environment();
            let mut present: Vec<(D, D)> = Vec::new();
            for (p, h) in &items {
                if let Ok(it) = ka::decode(p, h, &ka::Limits::NONE) {
                    for f in it.referenced_faces() {
                        if let Some(r) = env.roots(&f).and_then(|v| v.first().copied()) {
                            present.push((f.0, r.0));
                        }
                    }
                }
            }
            present.sort();
            present.dedup();
            let random = |rng: &mut Rng| -> D {
                let mut d = [0u8; 32];
                for c in d.chunks_mut(8) {
                    c.copy_from_slice(&rng.next().to_le_bytes());
                }
                d
            };
            let put = |sel: &mut Vec<(D, D)>, pair: (D, D)| {
                sel.retain(|(f, _)| *f != pair.0);
                sel.push(pair);
                sel.sort();
            };
            let what = match rng.below(5) {
                0 if !present.is_empty() => {
                    let pair = present[rng.below(present.len())];
                    put(&mut sel, pair);
                    "a pair the snapshot has added".to_string()
                }
                0 | 1 => {
                    let face = if present.is_empty() { random(rng) } else { present[rng.below(present.len())].0 };
                    put(&mut sel, (face, random(rng)));
                    "a pair the snapshot lacks added".to_string()
                }
                2 if !sel.is_empty() => {
                    sel.remove(rng.below(sel.len()));
                    "a pair removed".to_string()
                }
                3 if sel.len() >= 2 => {
                    sel.reverse();
                    "the pairs written in descending order".to_string()
                }
                _ => {
                    if sel.is_empty() {
                        let pair = present.first().copied().unwrap_or_else(|| (random(rng), random(rng)));
                        sel.push(pair);
                    }
                    let j = rng.below(sel.len());
                    sel.insert(j + 1, sel[j]);
                    "a pair repeated".to_string()
                }
            };
            Some(whole(admit_frame(&law_of(frame), budget, &items, &sel), what))
        }
        "level-rename" => {
            if !base.clean {
                return None;
            }
            let (budget, mut items, sel) = read_admit(frame)?;
            let candidates: Vec<usize> = (0..items.len())
                .filter(|&i| ka::decode(&items[i].0, &items[i].1, &ka::Limits::NONE).is_ok_and(|it| it.universes >= 1 && it.universes < 255))
                .collect();
            if candidates.is_empty() {
                return None;
            }
            let i = candidates[rng.below(candidates.len())];
            let item = ka::decode(&items[i].0, &items[i].1, &ka::Limits::NONE).ok()?;
            let n = item.universes;
            let (args, universes, what): (Vec<Level>, u32, String) = if n >= 2 && rng.below(2) == 0 {
                (
                    (0..n).map(|j| Level::Param((j + 1) % n)).collect(),
                    n,
                    format!("item {i}: its {n} level parameters rotated (param j becomes param j+1 mod {n})"),
                )
            } else {
                ((0..n).map(Level::Param).collect(), n + 1, format!("item {i}: one unused level parameter added ({n} to {})", n + 1))
            };
            let renamed = rename_levels(&item, &args, universes)?;
            items.truncate(i);
            items.push(renamed);
            let mut m = whole(admit_frame(&law_of(frame), budget, &items, &sel), format!("{what}; the frame cut after it"));
            m.expect_commit = true;
            Some(m)
        }
        "family" => {
            if !base.clean {
                return None;
            }
            let (budget, mut items, sel) = read_admit(frame)?;
            let candidates: Vec<usize> = (0..items.len())
                .filter(|&i| {
                    matches!(ka::decode(&items[i].0, &items[i].1, &ka::Limits::NONE).map(|it| it.kind), Ok(ka::ItemKind::Family(f)) if !f.constructors.is_empty())
                })
                .collect();
            if candidates.is_empty() {
                return None;
            }
            let i = candidates[rng.below(candidates.len())];
            let mut item = ka::decode(&items[i].0, &items[i].1, &ka::Limits::NONE).ok()?;
            // Dropping a constructor can drop the only reference to a posit the family's posit
            // set names (rule 6.4: the set must equal the one computed), so only a family with
            // no posits loses one; exchanging and copying keep every reference.
            let no_posits = item.posits.is_empty();
            let ka::ItemKind::Family(fam) = &mut item.kind else { return None };
            let c = fam.constructors.len();
            let what = match rng.below(3) {
                0 if no_posits => {
                    fam.constructors.pop();
                    format!("item {i}: the family's last constructor dropped ({c} to {})", c - 1)
                }
                1 if c >= 2 => {
                    fam.constructors.swap(0, 1);
                    format!("item {i}: the family's first two constructors exchanged")
                }
                _ => {
                    let first = fam.constructors[0].clone();
                    fam.constructors.push(first);
                    format!("item {i}: a copy of the family's first constructor appended ({c} to {})", c + 1)
                }
            };
            let parts = item.encode().ok()?;
            items.truncate(i);
            items.push(parts);
            let mut m = whole(admit_frame(&law_of(frame), budget, &items, &sel), format!("{what}; the frame cut after it"));
            m.expect_commit = true;
            Some(m)
        }
        _ => None,
    }
}

/// An item with its level parameters replaced by `args` everywhere and `universes` of them.
fn rename_levels(item: &ka::Item, args: &[Level], universes: u32) -> Option<(Vec<u8>, Vec<u8>)> {
    let inst = |l: &Level| l.instantiate(args, &mut ka::Fuel::new(u64::MAX)).ok();
    let mut terms = ka::Terms::new();
    for n in item.terms.nodes() {
        let new = match n {
            Node::Sort(l) => Node::Sort(inst(l)?),
            Node::Ref { face, selector, levels } => Node::Ref {
                face: *face,
                selector: *selector,
                levels: levels.iter().map(inst).collect::<Option<Vec<_>>>()?,
            },
            other => other.clone(),
        };
        terms.push(new);
    }
    let mut changed = item.clone();
    changed.terms = terms;
    changed.universes = universes;
    if let ka::ItemKind::Family(f) = &mut changed.kind {
        f.sort = inst(&f.sort)?;
    }
    changed.encode().ok()
}

/// A `conv_closed` probe over the whole library: two references at random concrete levels, or a
/// reference and a definition's body.
fn conv_probe(lib: &Library, keys: &Rc<Keys>, rng: &mut Rng) -> Option<Mutant> {
    let law = law_id();
    let pick = |rng: &mut Rng| -> Option<(String, ka::Item, ka::Digest)> {
        let e = &lib.entries[rng.below(lib.entries.len())];
        let item = ka::decode(&e.public, &e.hidden, &ka::Limits::NONE).ok()?;
        Some((format!("{}[{}]", e.unit, e.index), item, ka::law::face(&ka::Digest(law), &e.public)))
    };
    let random_levels = |rng: &mut Rng, n: u32| -> Vec<u32> { (0..n).map(|_| rng.below(3) as u32).collect() };
    let lv = |v: &[u32]| -> Vec<Level> { v.iter().map(|i| super::probes::numeral(*i)).collect() };
    let (xa, x, fx) = pick(rng)?;
    let mut t = ka::Terms::new();
    let lx = random_levels(rng, x.universes);
    let rx = t.reference(fx, Selector::Item, lv(&lx));
    let (what, other) = match (rng.below(3), &x.kind) {
        (0, ka::ItemKind::Definition { body, .. }) => {
            let b = super::probes::instantiate(&x.terms, *body, &lv(&lx), &mut t).ok()?;
            (format!("{xa} at levels {lx:?} against its body"), b)
        }
        (1, _) => {
            let l2 = random_levels(rng, x.universes);
            let r2 = t.reference(fx, Selector::Item, lv(&l2));
            (format!("{xa} at levels {lx:?} against itself at {l2:?}"), r2)
        }
        _ => {
            let (ya, y, fy) = pick(rng)?;
            let ly = random_levels(rng, y.universes);
            let ry = t.reference(fy, Selector::Item, lv(&ly));
            (format!("{xa} at levels {lx:?} against {ya} at {ly:?}"), ry)
        }
    };
    let record = ka::probe::encode_record(&t, &[rx, other]).ok()?;
    let bytes = probe_frame(2, &law, u64::MAX, &record);
    Some(Mutant {
        declared: bytes.len() as u32,
        bytes,
        what: format!("conv_closed of {what}"),
        expect_commit: false,
        keys: Some(keys.clone()),
    })
}


/// One drawn case: its index, kind, origin (`library` or `vector`), base and mutant.
pub struct Draw<'a> {
    pub index: usize,
    pub kind: &'static str,
    pub origin: &'static str,
    pub base: &'a Base,
    pub mutant: Mutant,
}

impl Draw<'_> {
    /// The keys the case runs on.
    pub fn keys(&self) -> &Keys {
        self.mutant.keys.as_deref().unwrap_or(&self.base.keys)
    }
}

/// Draw `cases` cases in order and hand each to `each`; returns the draws that did not apply
/// to their base (redrawn).
fn draws<'a>(bases: &'a [Base], lib: &Library, cases: usize, seed: u64, mut each: impl FnMut(Draw<'a>)) -> u64 {
    let mut rng = Rng(seed);
    let library: Vec<&Base> = bases.iter().filter(|b| b.name.starts_with("library:")).collect();
    let vector: Vec<&Base> = bases.iter().filter(|b| !b.name.starts_with("library:")).collect();
    let whole = Rc::new(lib.keys.clone());
    let mut made = 0usize;
    let mut skipped = 0u64;
    while made < cases {
        let kind = KINDS[made % KINDS.len()];
        // One round of the kinds in `LIBRARY_ROUND` takes its bases from the library frames; a
        // `conv` probe always runs on the whole library.
        let (origin, pool) = if kind == "conv" || (made / KINDS.len()) % LIBRARY_ROUND == 0 { ("library", &library) } else { ("vector", &vector) };
        let base = pool[rng.below(pool.len())];
        let mutant = if kind == "conv" { conv_probe(lib, &whole, &mut rng) } else { apply(kind, base, &mut rng) };
        let Some(mutant) = mutant else {
            skipped += 1;
            continue;
        };
        each(Draw { index: made, kind, origin, base, mutant });
        made += 1;
    }
    skipped
}

/// Case `index` of the generator with this seed, without running it: what reproduces one row.
pub fn replay<'a>(bases: &'a [Base], lib: &Library, seed: u64, index: usize) -> Draw<'a> {
    let mut found = None;
    draws(bases, lib, index + 1, seed, |d| {
        if d.index == index {
            found = Some(d);
        }
    });
    found.expect("the generator reaches every index")
}

/// What the first key's reply ended on, as a word: the status, with the outcome of the stopping
/// receipt or of the probe.
fn ending(r: Option<&Reply>) -> String {
    let Some(r) = r else { return "unreadable".into() };
    let status = super::reply::status_word(r.status);
    match (r.status, r.receipts().last(), r.probe()) {
        (1, Some(x), _) => format!("{status}/{}", super::reply::outcome_word(x.outcome)),
        (5, _, Some(p)) => format!("{status}/{}", super::reply::outcome_word(p.outcome)),
        _ => status.to_string(),
    }
}

/// Reasons a check refuses an item or a probe for after it is read and its references resolve:
/// the typing step (rule 8.23 item 4f) and what it finds.
const TYPING: [&[u8]; 7] = [
    b"refused.type",
    b"refused.universe",
    b"refused.level-count",
    b"refused.selector",
    b"refused.posit-set",
    b"refused.discriminator",
    b"refused.wen",
];

/// Whether a reply shows that its key reached typing: some item accepted, exhausted, or refused
/// by a typing check, or a probe so answered.
fn reached_typing(r: &Reply) -> bool {
    let typed = |o: u8, reason: &[u8]| o == 0 || o == 4 || (o == 2 && TYPING.contains(&reason));
    r.receipts().iter().any(|x| typed(x.outcome, &x.reason)) || r.probe().is_some_and(|p| typed(p.outcome, &p.reason))
}

/// The reason codes a comparison of two replies reads: the envelope's on a frame-level status,
/// each receipt's and the probe's when not an acceptance (the larger of the two replies).
fn reasons_compared(a: &Reply, b: &Reply) -> u64 {
    let count = |r: &Reply| {
        (!r.reason.is_empty()) as u64 + r.receipts().iter().filter(|x| x.outcome != 0).count() as u64 + r.probe().is_some_and(|p| p.outcome != 0) as u64
    };
    count(a).max(count(b))
}

#[derive(Default)]
struct Coverage {
    cases: u64,
    inputs: BTreeSet<[u8; 32]>,
    reason_checks: u64,
    cases_with_reasons: u64,
    reached_typing: u64,
    committed: u64,
    expect_commit: u64,
}

fn coverage_json(c: &Coverage) -> J {
    let mut o = J::obj();
    o.set("cases", J::N(c.cases))
        .set("distinct_inputs", J::N(c.inputs.len() as u64))
        .set("reason_codes_compared", J::N(c.reason_checks))
        .set("cases_comparing_a_reason_code", J::N(c.cases_with_reasons))
        .set("reached_typing_in_both_keys", J::N(c.reached_typing))
        .set("committed_by_both_keys", J::N(c.committed))
        .set("well_typed_variations_that_must_commit", J::N(c.expect_commit));
    o
}

pub fn run(tally: &mut Tally, bases: &[Base], lib: &Library, cases: usize, seed: u64) {
    let mut endings: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
    let mut coverage: BTreeMap<String, Coverage> = BTreeMap::new();
    let skipped = draws(bases, lib, cases, seed, |d| {
        let m = &d.mutant;
        let keys = d.keys();
        let label = format!("{}@{}", d.kind, d.origin);
        let case = d.index.to_string();
        let (base_name, base_setup) = if m.keys.is_some() {
            ("the whole library".to_string(), "the whole migrated library committed in both keys as in part 2".to_string())
        } else {
            (d.base.name.clone(), d.base.setup.clone())
        };
        let setup = || format!("{base_setup}; mutation #{} of seed {seed:#x}, {} of {base_name}: {}", d.index, d.kind, m.what);
        let (_, _, replies) = run_case(tally, PART, &label, &case, keys, m.declared, &m.bytes, &setup, m.expect_commit);
        *endings.entry(label.clone()).or_default().entry(ending(replies.as_ref().map(|x| &x.0))).or_default() += 1;
        let c = coverage.entry(label).or_default();
        c.cases += 1;
        let mut src = keys.heads().0.to_vec();
        src.extend(m.declared.to_le_bytes());
        src.extend(&m.bytes);
        c.inputs.insert(super::request::frame_digest(&src));
        c.expect_commit += m.expect_commit as u64;
        if let Some((a, b)) = &replies {
            let n = reasons_compared(a, b);
            c.reason_checks += n;
            c.cases_with_reasons += (n > 0) as u64;
            c.reached_typing += (reached_typing(a) && reached_typing(b)) as u64;
            c.committed += (a.status == 0 && b.status == 0) as u64;
        }
    });
    let library = bases.iter().filter(|b| b.name.starts_with("library:")).count();
    let p = tally.part(PART);
    p.notes.insert("seed".into(), J::S(format!("{seed:#x}")));
    p.notes.insert("bases".into(), J::N(bases.len() as u64));
    p.notes.insert("library_bases".into(), J::N(library as u64));
    p.notes.insert("draws_not_applicable".into(), J::N(skipped));
    p.notes.insert(
        "first_key_endings".into(),
        J::Obj(
            endings
                .into_iter()
                .map(|(k, m)| (k, J::Obj(m.into_iter().map(|(w, n)| (w, J::N(n))).collect())))
                .collect(),
        ),
    );
    let mut total = Coverage::default();
    let mut rows = BTreeMap::new();
    for (k, c) in &coverage {
        total.cases += c.cases;
        total.inputs.extend(c.inputs.iter().copied());
        total.reason_checks += c.reason_checks;
        total.cases_with_reasons += c.cases_with_reasons;
        total.reached_typing += c.reached_typing;
        total.committed += c.committed;
        total.expect_commit += c.expect_commit;
        rows.insert(k.clone(), coverage_json(c));
    }
    rows.insert("all".into(), coverage_json(&total));
    p.notes.insert("coverage".into(), J::Obj(rows));
}
