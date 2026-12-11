//! 重建境 (usage): which entries of its telescope a proof really cites, and where.
//!
//! Built at stage 1. The algorithm is `DESIGN.md` §5; its gates are
//! `tests/stage1_usage_shift.rs` (U1–U5) and `tests/dong_usage.rs`.
//!
//! Everything here is *read* from a checked term and stored nowhere: a
//! [`Site`] is an address into the body, a [`Frame`] is a label derived from
//! that address and the body, and both can be recomputed by anyone who holds
//! the store. Usage states no verdict. "This proof does not cite entry `k`"
//! is a fact about one proof; whether the *statement* needs `k` is settled by
//! [`crate::shift::drop_entry`] (定: the law re-checks the proof without `k`)
//! or by a counter-witness ([`crate::attest_bei`] on
//! [`crate::shift::dropped_claim`]).
//!
//! Hidden bodies are read here. The law never unfolds a hidden body, and the
//! membrane keeps it out of the face, but `Zi::nodes` and `Zi::items` expose
//! both bands to a reader, and reading is all this module does.

use alloc::vec::Vec;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, Role};

use crate::pool::{Home, Pool, Shape, Tm};
use crate::telescope::{Split, Telescope};
use crate::{DongError, ItemAt, View, MAX_DEPTH};

/// Child positions from the root of a body term, in [`Pool::children`] order.
pub type Path = Vec<u8>;

/// One place in a proof body.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Site {
    /// From the root of the *whole* body (its λ-prefix included), so that
    /// `pool.at_path(usage.body, &site.path)` is the subterm.
    pub path: Path,
    /// Binders in scope at the site beyond the telescope entries the body
    /// binds: the local context of the site has that many more variables.
    pub depth: u16,
}

/// One application the path to a site passes through, as an argument of it.
/// Outermost first. Derived by [`frames`], never stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame {
    /// Inside the motive of the recursor of `ind`.
    Motive { ind: ItemAt },
    /// Inside the minor premise for constructor `ctor` of `ind`: "which branch".
    Branch { ind: ItemAt, ctor: u16 },
    /// Inside the major premise (the scrutinee) of the recursor of `ind`.
    Major { ind: ItemAt },
    /// Inside a parameter or an index argument of the recursor of `ind`.
    RecArg { ind: ItemAt, arg: usize },
    /// Inside argument `arg` (0-based) of an application headed by item `of`.
    Arg { of: ItemAt, arg: usize },
}

/// How one entry is used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryUse {
    pub entry: usize,
    /// Its occurrences in the proof proper (below the body's λ-prefix), in
    /// path order. Occurrences inside the prefix's own domain annotations are
    /// not listed: they mirror `in_types`.
    pub sites: Vec<Site>,
    /// The later entries whose types mention it, ascending.
    pub in_types: Vec<usize>,
    /// Whether the conclusion mentions it.
    pub in_conclusion: bool,
}

impl EntryUse {
    /// Cited nowhere: not in the proof, not in a later type, not in the conclusion.
    pub fn is_unused(&self) -> bool {
        self.sites.is_empty() && self.in_types.is_empty() && !self.in_conclusion
    }

    /// Part of the statement itself (a later type or the conclusion mentions it).
    pub fn in_statement(&self) -> bool {
        !self.in_types.is_empty() || self.in_conclusion
    }
}

/// One application of a 律 item inside a body: the 境 it was used in, read
/// off the checked term. The first `n` arguments, `n` being the length of the
/// cited law's telescope, *are* an assignment σ for it
/// ([`crate::recognize::apply`] accepts it as given, with `levels` as its
/// levels); any further arguments apply the instantiated conclusion. The
/// arguments live in the item's 境 extended by the `site.depth` local binders
/// above the site: at depth 0 the context is `Context::of_telescope` of the
/// citing item's telescope (`tests/join_usage_recognize.rs`); at depth > 0
/// push those binders onto it first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Citation {
    pub of: ItemAt,
    /// The whole application `of a₀ … aₘ` (the top of its spine; the head
    /// stands `args.len()` steps of `0` below it).
    pub site: Site,
    pub levels: Vec<Level>,
    /// The arguments in order, each a term in the local context of the site.
    pub args: Vec<Tm>,
}

/// The usage of one item's body against its own telescope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Usage {
    pub telescope: Telescope,
    /// The body on the desk; `None` for a posited item (nothing to read).
    pub body: Option<Tm>,
    /// How many telescope entries the body binds with its own leading λ.
    /// Entries from `bound` on are not variables of the body (a body that is
    /// not η-long): their `sites` are empty because they cannot be told.
    pub bound: usize,
    /// The proof proper: what is under those `bound` leading λ, a term in the
    /// context of the first `bound` entries (`body` at path `[1; bound]`).
    pub proper: Option<Tm>,
    /// One per entry, in entry order.
    pub uses: Vec<EntryUse>,
    /// Every application of a 律 item in the proof proper, in path order.
    pub cites: Vec<Citation>,
}

impl Usage {
    /// Entries cited nowhere (candidates for [`crate::shift::drop_entry`] → 定).
    pub fn unused(&self) -> Vec<usize> {
        self.uses.iter().filter(|u| u.is_unused()).map(|u| u.entry).collect()
    }
}

/// Read the usage of item `at`.
///
/// Errors only when the item cannot be read at all (unknown item, budget).
/// A posited body gives `body: None` and empty sites.
pub fn usage(
    view: View<'_>,
    pool: &mut Pool,
    at: ItemAt,
    split: Split,
    fuel: &mut Fuel,
) -> Result<Usage, DongError> {
    let telescope = crate::telescope::telescope(view, pool, at, split, fuel)?;
    let zi = view.get(at.face).ok_or(DongError::UnknownItem(at))?;
    let body = match telescope.meta.body {
        Body::Shown(l) | Body::Hidden(l) => Some(pool.graft_zi(zi, l)?),
        Body::Posited => None,
    };
    read(view, pool, telescope, body, fuel)
}

/// Read the usage of item `item` of `unit`, a sealed unit whose face the store
/// holds: the store's own unit, or a *twin* with the same face (the same
/// public statements) and another root, that is, another proof
/// ([`crate::proofs::Proofs`]). The body read is `unit`'s own.
pub fn usage_in(
    view: View<'_>,
    pool: &mut Pool,
    unit: &CandidateZi<Xing>,
    item: ItemIdx,
    split: Split,
    fuel: &mut Fuel,
) -> Result<Usage, DongError> {
    let face = unit.face_hash();
    let at = ItemAt::new(face, item);
    if view.get(face).is_none() {
        return Err(DongError::UnknownItem(at));
    }
    let meta = *unit.items().get(item.0 as usize).ok_or(DongError::UnknownItem(at))?;
    let home = Home::Unit(face);
    let signature = pool.graft(unit.nodes(), unit.imports(), home, meta.sig)?;
    let telescope = Telescope::of_signature(view, pool, at, meta, signature, split, fuel)?;
    let body = match meta.body {
        Body::Shown(l) | Body::Hidden(l) => Some(pool.graft(unit.nodes(), unit.imports(), home, l)?),
        Body::Posited => None,
    };
    read(view, pool, telescope, body, fuel)
}

fn read(view: View<'_>, pool: &mut Pool, telescope: Telescope, body: Option<Tm>, fuel: &mut Fuel) -> Result<Usage, DongError> {
    let n = telescope.len();
    // Statement side, read whether or not there is a proof.
    let in_conclusion = telescope.in_conclusion(pool)?;
    let mut uses: Vec<EntryUse> = (0..n)
        .map(|e| EntryUse {
            entry: e,
            sites: Vec::new(),
            in_types: telescope.entries.iter().filter(|x| x.deps.contains(&e)).map(|x| x.index).collect(),
            in_conclusion: in_conclusion.contains(&e),
        })
        .collect();

    let (mut bound, mut proper, mut cites) = (0usize, None, Vec::new());
    if let Some(body) = body {
        // The leading λ, at most `n` of them; their domains mirror the entry
        // types and are not walked.
        let mut cur = body;
        while bound < n {
            match pool.shape(cur) {
                Shape::Lam { body, .. } => {
                    cur = body;
                    bound += 1;
                }
                _ => break,
            }
        }
        proper = Some(cur);
        let mut walk = Walk { view, pool, bound, uses: &mut uses, cites: &mut cites, fuel };
        let mut path: Path = alloc::vec![1u8; bound];
        walk.go(cur, &mut path, 0, false, 0)?;
    }
    Ok(Usage { telescope, body, bound, proper, uses, cites })
}

/// The depth-first walk over the proof proper: sites and citations at once,
/// by path (a node shared between places is visited once per place).
struct Walk<'v, 'p, 'u, 'f> {
    view: View<'v>,
    pool: &'p Pool,
    bound: usize,
    uses: &'u mut Vec<EntryUse>,
    cites: &'u mut Vec<Citation>,
    fuel: &'f mut Fuel,
}

impl Walk<'_, '_, '_, '_> {
    /// `t` stands at `path` under `d` local binders; `fun_child`: it is the
    /// function part of an application (so not the top of its spine).
    fn go(&mut self, t: Tm, path: &mut Path, d: u16, fun_child: bool, depth: u32) -> Result<(), DongError> {
        if depth >= MAX_DEPTH {
            return Err(DongError::TooDeep);
        }
        self.fuel.charge(1)?;
        if let Shape::Var(j) = self.pool.shape(t) {
            if j >= d && usize::from(j - d) < self.bound {
                let entry = self.bound - 1 - usize::from(j - d);
                self.uses[entry].sites.push(Site { path: path.clone(), depth: d });
            }
            return Ok(());
        }
        if !fun_child {
            let (head, args) = self.pool.spine(t);
            if let Shape::Const { at, levels } = self.pool.shape(head) {
                if self.view.item_meta(at.face, at.item).is_some_and(|m| m.role == Role::Lv) {
                    self.cites.push(Citation {
                        of: at,
                        site: Site { path: path.clone(), depth: d },
                        levels: levels.to_vec(),
                        args,
                    });
                }
            }
        }
        let is_app = matches!(self.pool.shape(t), Shape::App { .. });
        for (i, (c, binds)) in self.pool.children(t).into_iter().enumerate() {
            let cd = if binds { d.checked_add(1).ok_or(DongError::Capacity)? } else { d };
            path.push(i as u8);
            let r = self.go(c, path, cd, is_app && i == 0, depth + 1);
            path.pop();
            r?;
        }
        Ok(())
    }
}

/// The applications the path to `site` passes through as an argument,
/// outermost first, read from the body and the store (recursor shapes come
/// from the inductive's shown `Ind` node).
pub fn frames(view: View<'_>, pool: &Pool, usage: &Usage, site: &Site) -> Result<Vec<Frame>, DongError> {
    let proper = usage.proper.ok_or(DongError::Posited(usage.telescope.at))?;
    let rel = site.path.get(usage.bound..).ok_or(DongError::NodeOutOfRange)?;
    let mut out = Vec::new();
    let (mut t, mut i) = (proper, 0usize);
    while i < rel.len() {
        if let Shape::App { .. } = pool.shape(t) {
            let (head, args) = pool.spine(t);
            let k = args.len();
            // `z` steps of 0 down the spine, then a step of 1 into argument `k - 1 - z`.
            let mut z = 0usize;
            while z < k && i + z < rel.len() && rel[i + z] == 0 {
                z += 1;
            }
            if z == k {
                // Down to the head: this spine gives no frame.
                t = head;
                i += z;
                continue;
            }
            if i + z >= rel.len() {
                // The path ends at a partial application inside the spine.
                break;
            }
            if rel[i + z] != 1 {
                return Err(DongError::NodeOutOfRange);
            }
            let a = k - 1 - z;
            if let Some(f) = frame_of(view, pool, head, a)? {
                out.push(f);
            }
            t = args[a];
            i += z + 1;
            continue;
        }
        let (c, _) = *pool.children(t).get(rel[i] as usize).ok_or(DongError::NodeOutOfRange)?;
        t = c;
        i += 1;
    }
    Ok(out)
}

/// The frame of argument `i` (0-based) of an application headed by `head`.
///
/// A recursor of an inductive with `P` parameters, `C` constructors and `m`
/// indices takes, in order: the parameters, the motive, one minor premise per
/// constructor, the indices, the major premise.
fn frame_of(view: View<'_>, pool: &Pool, head: Tm, i: usize) -> Result<Option<Frame>, DongError> {
    match pool.shape(head) {
        Shape::Const { at, .. } => Ok(Some(Frame::Arg { of: at, arg: i })),
        Shape::Rec { at: ind, .. } => {
            let zi = view.get(ind.face).ok_or(DongError::UnknownItem(ind))?;
            let meta = zi.items().get(ind.item.0 as usize).ok_or(DongError::UnknownItem(ind))?;
            let Body::Shown(b) = meta.body else {
                return Err(DongError::UnknownItem(ind));
            };
            let nodes = zi.nodes();
            let Some(Xing::Ind { num_params, arity, ctor_tys, .. }) = nodes.get(b.0 as usize) else {
                return Err(DongError::UnknownItem(ind));
            };
            let (p, c) = (usize::from(*num_params), ctor_tys.len());
            // Leading Π of the arity, minus the parameters: the indices.
            let (mut pis, mut cur) = (0usize, *arity);
            while let Some(Xing::Pi { cod, .. }) = nodes.get(cur.0 as usize) {
                pis += 1;
                cur = *cod;
            }
            let m = pis.saturating_sub(p);
            Ok(Some(if i < p {
                Frame::RecArg { ind, arg: i }
            } else if i == p {
                Frame::Motive { ind }
            } else if i <= p + c {
                Frame::Branch { ind, ctor: (i - p - 1) as u16 }
            } else if i == p + c + m + 1 {
                Frame::Major { ind }
            } else {
                Frame::RecArg { ind, arg: i }
            }))
        }
        _ => Ok(None),
    }
}
