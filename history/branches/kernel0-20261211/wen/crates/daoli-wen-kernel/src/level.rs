//! Universe levels (SPEC-0 rule 1.4, §8.3.2), kept as written: never normalised
//! before encoding (rule 8.12).
//!
//! The constructors and the byte layout follow `daoli-wen-li/src/level.rs`
//! (`Level`, `encode`), adapted: parameter indices are `u32` here (rule 1.4 and
//! §8.3.2), and subtrees are shared with `Rc`.
//!
//! Sharing. A level the checker computes shares subtrees: instantiating
//! `max u u` with a level `L` gives `max L L` with one `L`, so a chain of such
//! substitutions gives few distinct nodes and exponentially many paths. Every
//! walk over a computed level here therefore visits each distinct node (by
//! address) once, iteratively: depth, parameters, the branch evaluation of the
//! decision procedure, and the syntactic shortcut of a comparison. Only the
//! walks over written levels (encoding, instantiation of a written level,
//! the recursor's renumbering) follow the tree, which a written level is.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::budget::{Fuel, LEVEL_SHORTCUT_NODES, MAX_COMPUTED_LEVEL_DEPTH, MAX_IMAX_PARAMS};
use crate::reason::Reason;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(u32),
}

pub(crate) const LEVEL_ZERO: u8 = 0x00;
pub(crate) const LEVEL_SUCC: u8 = 0x01;
pub(crate) const LEVEL_MAX: u8 = 0x02;
pub(crate) const LEVEL_IMAX: u8 = 0x03;
pub(crate) const LEVEL_PARAM: u8 = 0x04;

/// A node's address: the key of every memo over a level's distinct nodes.
type Ptr = *const Level;

fn kids(l: &Level) -> [Option<&Level>; 2] {
    match l {
        Level::Zero | Level::Param(_) => [None, None],
        Level::Succ(a) => [Some(a), None],
        Level::Max(a, b) | Level::IMax(a, b) => [Some(a), Some(b)],
    }
}

impl Level {
    pub fn succ(l: Level) -> Level {
        Level::Succ(Rc::new(l))
    }
    pub fn max(a: Level, b: Level) -> Level {
        Level::Max(Rc::new(a), Rc::new(b))
    }
    pub fn imax(a: Level, b: Level) -> Level {
        Level::IMax(Rc::new(a), Rc::new(b))
    }
    pub fn one() -> Level {
        Level::succ(Level::Zero)
    }

    /// The distinct nodes of the level (by address), children before
    /// parents. Iterative; linear in the distinct nodes.
    fn post_order(&self) -> Vec<&Level> {
        let mut seen: HashSet<Ptr> = HashSet::new();
        let mut out = Vec::new();
        let mut stack: Vec<(&Level, bool)> = vec![(self, false)];
        while let Some((l, ready)) = stack.pop() {
            if ready {
                out.push(l);
                continue;
            }
            if !seen.insert(l as Ptr) {
                continue;
            }
            stack.push((l, true));
            // A level is acyclic, so a child already seen is already in `out`.
            for k in kids(l).into_iter().flatten() {
                if !seen.contains(&(k as Ptr)) {
                    stack.push((k, false));
                }
            }
        }
        out
    }

    /// Tree depth as §8.3.2 counts it (`zero` and `param` are 1), or `cap + 1`
    /// if it is above `cap`. Each distinct node is looked at once.
    pub fn depth_capped(&self, cap: u32) -> u32 {
        // Small levels (the usual case) without a memo.
        fn small(l: &Level, nodes: &mut u32) -> Option<u32> {
            *nodes = nodes.checked_sub(1)?;
            Some(match l {
                Level::Zero | Level::Param(_) => 1,
                Level::Succ(a) => small(a, nodes)? + 1,
                Level::Max(a, b) | Level::IMax(a, b) => small(a, nodes)?.max(small(b, nodes)?) + 1,
            })
        }
        let top = cap.saturating_add(1);
        if let Some(d) = small(self, &mut 64) {
            return d.min(top);
        }
        let mut memo: HashMap<Ptr, u32> = HashMap::new();
        for l in self.post_order() {
            let d = kids(l)
                .into_iter()
                .flatten()
                .map(|k| memo[&(k as Ptr)])
                .max()
                .map_or(1, |m| m.saturating_add(1).min(top));
            memo.insert(l as Ptr, d);
        }
        memo[&(self as Ptr)]
    }

    /// The length of the level's bytes (§8.3.2: one tag byte per node of the
    /// tree, four more for a `param`), or `cap + 1` if it is above `cap`.
    /// Sized over distinct nodes, so a computed level that shares subtrees
    /// is sized without being expanded: its bytes can be exponentially
    /// longer than the level held in memory.
    pub fn encoded_len_capped(&self, cap: usize) -> usize {
        // Small levels (the usual case) without a memo.
        fn small(l: &Level, nodes: &mut u32) -> Option<usize> {
            *nodes = nodes.checked_sub(1)?;
            Some(match l {
                Level::Zero => 1,
                Level::Param(_) => 5,
                Level::Succ(a) => small(a, nodes)? + 1,
                Level::Max(a, b) | Level::IMax(a, b) => small(a, nodes)? + small(b, nodes)? + 1,
            })
        }
        let top = cap.saturating_add(1);
        if let Some(n) = small(self, &mut 64) {
            return n.min(top);
        }
        let mut memo: HashMap<Ptr, usize> = HashMap::new();
        for l in self.post_order() {
            let own = if matches!(l, Level::Param(_)) { 5 } else { 1 };
            let n = kids(l)
                .into_iter()
                .flatten()
                .fold(own, |acc: usize, k| acc.saturating_add(memo[&(k as Ptr)]))
                .min(top);
            memo.insert(l as Ptr, n);
        }
        memo[&(self as Ptr)]
    }

    /// Highest parameter index occurring in the level.
    pub fn max_param(&self) -> Option<u32> {
        self.post_order()
            .into_iter()
            .filter_map(|l| match l {
                Level::Param(p) => Some(*p),
                _ => None,
            })
            .max()
    }

    /// Bytes of §8.3.2: a tag, then the children or the little-endian index.
    /// (A written level: a tree of depth at most 256.)
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Level::Zero => out.push(LEVEL_ZERO),
            Level::Succ(a) => {
                out.push(LEVEL_SUCC);
                a.encode(out);
            }
            Level::Max(a, b) => {
                out.push(LEVEL_MAX);
                a.encode(out);
                b.encode(out);
            }
            Level::IMax(a, b) => {
                out.push(LEVEL_IMAX);
                a.encode(out);
                b.encode(out);
            }
            Level::Param(i) => {
                out.push(LEVEL_PARAM);
                out.extend_from_slice(&i.to_le_bytes());
            }
        }
    }
}

// ------------------------------------------------------------------ semantics
//
// Adapted from `daoli-wen-li/src/level.rs` (`instantiate`, `Norm`,
// `level_leq`, `level_eq`, `level_is_always_zero`, `level_can_be_zero`): the
// same algebra and decision procedure (rule 1.5), with `u32` parameters, `Rc`
// subtrees, walks by distinct node, this crate's fuel, and the outcomes of
// rule 2.5 (a computed level too deep, or too many parameters on the right of
// an `imax`, is `unsupported.limit`, never a refusal). `daoli-wen-li`'s local
// `normalize` is replaced by [`pi_sort`], which builds the sort of a whole Π
// telescope in one pass.

impl Level {
    fn within_limit(&self) -> Result<(), Reason> {
        if self.depth_capped(MAX_COMPUTED_LEVEL_DEPTH) > MAX_COMPUTED_LEVEL_DEPTH {
            Err(Reason::Limit)
        } else {
            Ok(())
        }
    }

    /// Substitute `args[i]` for every `param i`, simultaneously (rule 1.6).
    /// One step of fuel per node visited. A parameter without an argument is
    /// `refused.level-count` (typing checks the count before this is reached).
    /// `self` is a written level (a tree); the arguments may share, and are
    /// shared, not copied.
    pub fn instantiate(&self, args: &[Level], fuel: &mut Fuel) -> Result<Level, Reason> {
        fn go(l: &Level, args: &[Level], fuel: &mut Fuel, depth: u32) -> Result<Level, Reason> {
            fuel.charge(1)?;
            if depth > MAX_COMPUTED_LEVEL_DEPTH {
                return Err(Reason::Limit);
            }
            Ok(match l {
                Level::Zero => Level::Zero,
                Level::Param(p) => args.get(*p as usize).cloned().ok_or(Reason::LevelCount)?,
                Level::Succ(a) => Level::succ(go(a, args, fuel, depth + 1)?),
                Level::Max(a, b) => {
                    Level::max(go(a, args, fuel, depth + 1)?, go(b, args, fuel, depth + 1)?)
                }
                Level::IMax(a, b) => {
                    Level::imax(go(a, args, fuel, depth + 1)?, go(b, args, fuel, depth + 1)?)
                }
            })
        }
        let r = go(self, args, fuel, 1)?;
        r.within_limit()?;
        Ok(r)
    }

    /// `param i` ↦ `param (i + by)` (the recursor's renumbering, rule 3.7).
    /// `self` is a written level (a tree).
    pub fn shift_params(&self, by: u32) -> Result<Level, Reason> {
        Ok(match self {
            Level::Zero => Level::Zero,
            Level::Param(p) => Level::Param(p.checked_add(by).ok_or(Reason::Limit)?),
            Level::Succ(a) => Level::succ(a.shift_params(by)?),
            Level::Max(a, b) => Level::max(a.shift_params(by)?, b.shift_params(by)?),
            Level::IMax(a, b) => Level::imax(a.shift_params(by)?, b.shift_params(by)?),
        })
    }
}

/// `succᵏ base`.
fn succs(mut base: Level, k: u32) -> Level {
    for _ in 0..k {
        base = Level::succ(base);
    }
    base
}

/// The sort of `Π x₁:A₁ … Π xₖ:Aₖ. B` from the sorts `u₁ … uₖ` of the domains
/// and the sort `v` of `B` (rule 1.8): `imax u₁ (imax u₂ … (imax uₖ v))`.
///
/// That level equals `imax (max u₁ … uₖ) v`, because `imax a (imax b c) =
/// imax (max a b) c` (both are `0` when `c = 0`, and `max a b c` otherwise).
/// So it is built in one pass, whatever the telescope's length: closed
/// domain sorts `succⁿ 0` fold to the largest `n`; sorts `succⁿ (param p)`
/// fold to the largest `n` for each `p`; any other sort is kept whole, and the
/// kept parts are joined by a balanced `max`. Then `imax M 0 = 0`,
/// `imax M (succ w) = max M (succ w)`, `imax 0 v = v`. One step of fuel per
/// domain and per `succ` looked through; the result's depth is checked
/// (`unsupported.limit` above [`MAX_COMPUTED_LEVEL_DEPTH`]).
pub fn pi_sort(doms: Vec<Level>, v: Level, fuel: &mut Fuel) -> Result<Level, Reason> {
    let mut closed: Option<u32> = None;
    let mut params: BTreeMap<u32, u32> = BTreeMap::new();
    let mut other: Vec<Level> = Vec::new();
    for u in doms {
        fuel.charge(1)?;
        let mut k = 0u32;
        let mut base = &u;
        while let Level::Succ(a) = base {
            fuel.charge(1)?;
            k = k.checked_add(1).ok_or(Reason::Limit)?;
            base = a;
        }
        match base {
            Level::Zero => closed = Some(closed.map_or(k, |c| c.max(k))),
            Level::Param(p) => {
                let e = params.entry(*p).or_insert(k);
                *e = (*e).max(k);
            }
            _ => other.push(u),
        }
    }
    let mut parts: Vec<Level> = Vec::new();
    if let Some(c) = closed.filter(|c| *c > 0) {
        parts.push(succs(Level::Zero, c));
    }
    for (p, k) in params {
        parts.push(succs(Level::Param(p), k));
    }
    parts.extend(other);
    // A balanced `max` of the parts.
    while parts.len() > 1 {
        let mut next = Vec::with_capacity(parts.len().div_ceil(2));
        let mut it = parts.into_iter();
        while let Some(a) = it.next() {
            next.push(match it.next() {
                Some(b) => Level::max(a, b),
                None => a,
            });
        }
        parts = next;
    }
    let r = match (parts.pop(), v) {
        (_, Level::Zero) => Level::Zero,
        (None, v) => v,
        (Some(m), v @ Level::Succ(_)) => Level::max(m, v),
        (Some(m), v) => Level::imax(m, v),
    };
    r.within_limit()?;
    Ok(r)
}

/// `max(c, max_p (v(p) + k_p))` inside one branch; `c ≥ every k_p`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Norm {
    c: u64,
    ps: BTreeMap<u32, u64>,
}

impl Norm {
    fn zero() -> Self {
        Norm { c: 0, ps: BTreeMap::new() }
    }
    fn param(p: u32, k: u64) -> Self {
        let mut ps = BTreeMap::new();
        ps.insert(p, k);
        Norm { c: k, ps }
    }
    fn is_zero(&self) -> bool {
        self.c == 0 && self.ps.is_empty()
    }
    fn succ(mut self) -> Self {
        self.c = self.c.saturating_add(1);
        for k in self.ps.values_mut() {
            *k = k.saturating_add(1);
        }
        self
    }
    fn max(mut self, o: &Self) -> Self {
        self.c = self.c.max(o.c);
        for (p, k) in &o.ps {
            let e = self.ps.entry(*p).or_insert(*k);
            *e = (*e).max(*k);
        }
        self
    }
    fn leq(&self, o: &Self) -> bool {
        self.c <= o.c && self.ps.iter().all(|(p, k)| o.ps.get(p).is_some_and(|ok| k <= ok))
    }
}

/// The parameters of a level, each distinct node looked at once.
fn collect_params(l: &Level, out: &mut BTreeSet<u32>) {
    for n in l.post_order() {
        if let Level::Param(p) = n {
            out.insert(*p);
        }
    }
}

/// The parameters occurring on the right of some `imax`.
fn imax_rhs_params(l: &Level, out: &mut BTreeSet<u32>) {
    let mut rights: HashSet<Ptr> = HashSet::new();
    for n in l.post_order() {
        if let Level::IMax(_, b) = n {
            if rights.insert(&**b as Ptr) {
                collect_params(b, out);
            }
        }
    }
}

/// `pos[p] = false` means `p = 0`; `true` means `p = p' + 1`; absent means
/// free. One step of fuel per distinct node.
fn eval_branch(l: &Level, pos: &BTreeMap<u32, bool>, fuel: &mut Fuel) -> Result<Norm, Reason> {
    let mut memo: HashMap<Ptr, Norm> = HashMap::new();
    for n in l.post_order() {
        fuel.charge(1)?;
        let get = |k: &Rc<Level>| &memo[&(&**k as Ptr)];
        let v = match n {
            Level::Zero => Norm::zero(),
            Level::Param(p) => match pos.get(p) {
                Some(false) => Norm::zero(),
                Some(true) => Norm::param(*p, 1),
                None => Norm::param(*p, 0),
            },
            Level::Succ(a) => get(a).clone().succ(),
            Level::Max(a, b) => get(a).clone().max(get(b)),
            Level::IMax(a, b) => {
                let vb = get(b);
                if vb.is_zero() {
                    Norm::zero()
                } else {
                    get(a).clone().max(vb)
                }
            }
        };
        memo.insert(n as Ptr, v);
    }
    Ok(memo.remove(&(l as Ptr)).expect("the root is in its own post-order"))
}

fn forall_branches(
    a: &Level,
    b: &Level,
    fuel: &mut Fuel,
    pred: impl Fn(&Norm, &Norm) -> bool,
) -> Result<bool, Reason> {
    a.within_limit()?;
    b.within_limit()?;
    let mut set = BTreeSet::new();
    imax_rhs_params(a, &mut set);
    imax_rhs_params(b, &mut set);
    let params: Vec<u32> = set.into_iter().collect();
    if params.len() > MAX_IMAX_PARAMS {
        return Err(Reason::Limit);
    }
    for mask in 0..(1u64 << params.len()) {
        let pos: BTreeMap<u32, bool> = params
            .iter()
            .enumerate()
            .map(|(i, p)| (*p, mask >> i & 1 == 1))
            .collect();
        let (na, nb) = (eval_branch(a, &pos, fuel)?, eval_branch(b, &pos, fuel)?);
        if !pred(&na, &nb) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `a` and `b` are the same syntax, looking at no more than
/// [`LEVEL_SHORTCUT_NODES`] pairs of nodes (each distinct pair once); `false`
/// also when that is not enough to tell. Only a shortcut: `false` decides
/// nothing.
fn same_shortcut(a: &Level, b: &Level) -> bool {
    let mut seen: HashSet<(Ptr, Ptr)> = HashSet::new();
    let mut stack = vec![(a, b)];
    while let Some((x, y)) = stack.pop() {
        if std::ptr::eq(x, y) || !seen.insert((x as Ptr, y as Ptr)) {
            continue;
        }
        if seen.len() > LEVEL_SHORTCUT_NODES {
            return false;
        }
        match (x, y) {
            (Level::Zero, Level::Zero) => {}
            (Level::Param(i), Level::Param(j)) if i == j => {}
            (Level::Succ(p), Level::Succ(q)) => stack.push((p, q)),
            (Level::Max(p1, p2), Level::Max(q1, q2)) | (Level::IMax(p1, p2), Level::IMax(q1, q2)) => {
                stack.push((p1, q1));
                stack.push((p2, q2));
            }
            _ => return false,
        }
    }
    true
}

/// `a ≤ b` under every assignment of the parameters (rule 1.5).
pub fn level_leq(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool, Reason> {
    forall_branches(a, b, fuel, |x, y| x.leq(y))
}

/// `a = b` under every assignment of the parameters (rule 1.5).
pub fn level_eq(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool, Reason> {
    if same_shortcut(a, b) {
        return Ok(true);
    }
    forall_branches(a, b, fuel, |x, y| x.leq(y) && y.leq(x))
}

/// `l = 0` under every assignment.
pub fn level_is_always_zero(l: &Level, fuel: &mut Fuel) -> Result<bool, Reason> {
    level_eq(l, &Level::Zero, fuel)
}

/// `l = 0` under some assignment. Levels are monotone in their parameters, so
/// all parameters zero is the witness to try.
pub fn level_can_be_zero(l: &Level, fuel: &mut Fuel) -> Result<bool, Reason> {
    l.within_limit()?;
    let mut set = BTreeSet::new();
    collect_params(l, &mut set);
    let pos = set.into_iter().map(|p| (p, false)).collect();
    Ok(eval_branch(l, &pos, fuel)?.is_zero())
}
