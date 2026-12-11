//! 境: an item's signature read as "required context ⊢ conclusion".
//!
//! A signature is stored as one term `Π x₀:A₀, …, Π xₙ₋₁:Aₙ₋₁, C`. The
//! telescope is its reading as an ordered list of entries, each typed in the
//! context of the ones before it, and a conclusion in the context of all of
//! them. It is derived on demand from the checked signature and holds nothing
//! the signature does not: [`Telescope::rebuild`] gives the very same term back.
//!
//! Where the entries stop and the conclusion starts is a choice of reading,
//! not a fact of the term (`Γ ⊢ Π x, C` and `Γ, x ⊢ C` are one statement):
//! [`Split::Maximal`] takes every leading Π, [`Split::At`] takes the first `n`
//! (the number of declared binders, when a side table knows it).
//!
//! Each entry is classified by the universe of its type, as the law's own
//! checker computes it ([`crate::ask::sort_in`]): a hypothesis when the type is
//! always a proposition, data when it never is, undecided when that depends on
//! a universe parameter. Display names are not part of any checked term; a
//! caller that has a side table attaches them with [`Telescope::set_names`].

use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::Level;
use daoli_wen_ti::{Fuel, ItemMeta};

use crate::ask;
use crate::pool::{Pool, Shape, Tm};
use crate::{DongError, ItemAt, View};

/// Where the entries end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Split {
    /// Every leading Π of the signature is an entry (no δ is unfolded to find more).
    Maximal,
    /// Exactly the first `n` leading Π are entries.
    At(usize),
}

/// What kind of thing an entry asks for, read from the universe of its type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntryKind {
    /// 物: its type is never a proposition (an object, a relation, a function).
    Data,
    /// 设: its type is always a proposition (a premise).
    Hypothesis,
    /// The universe can be `Prop` or not, depending on a universe parameter.
    Undecided,
}

/// One entry of a telescope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Position in the telescope (0 = outermost).
    pub index: usize,
    /// Its type, a pool term in the context of entries `0 .. index`.
    pub ty: Tm,
    /// The universe of `ty`.
    pub sort: Level,
    pub kind: EntryKind,
    /// The earlier entries `ty` mentions, ascending.
    pub deps: Vec<usize>,
    /// A display name, when the caller attached one. Never checked.
    pub name: Option<String>,
}

/// The telescope of one committed item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Telescope {
    pub at: ItemAt,
    /// The item's standing as the store holds it (role, reach, wall, stratum,
    /// universe parameters, body kind). `meta.sig` and the body local are
    /// unit-relative; use `signature` and the pool instead.
    pub meta: ItemMeta,
    /// The whole signature on the desk.
    pub signature: Tm,
    pub entries: Vec<Entry>,
    /// The conclusion, in the context of all entries.
    pub conclusion: Tm,
}

/// Read the telescope of item `at`.
pub fn telescope(
    view: View<'_>,
    pool: &mut Pool,
    at: ItemAt,
    split: Split,
    fuel: &mut Fuel,
) -> Result<Telescope, DongError> {
    let zi = view.get(at.face).ok_or(DongError::UnknownItem(at))?;
    let meta = *zi.items().get(at.item.0 as usize).ok_or(DongError::UnknownItem(at))?;
    let signature = pool.graft_zi(zi, meta.sig)?;
    Telescope::of_signature(view, pool, at, meta, signature, split, fuel)
}

impl Telescope {
    /// Split a signature already on the desk. `at` and `meta` are carried as given.
    pub fn of_signature(
        view: View<'_>,
        pool: &mut Pool,
        at: ItemAt,
        meta: ItemMeta,
        signature: Tm,
        split: Split,
        fuel: &mut Fuel,
    ) -> Result<Telescope, DongError> {
        let mut types: Vec<Tm> = Vec::new();
        let mut cur = signature;
        loop {
            if split == Split::At(types.len()) {
                break;
            }
            match pool.shape(cur) {
                Shape::Pi { dom, cod } => {
                    types.push(dom);
                    cur = cod;
                }
                _ => match split {
                    Split::Maximal => break,
                    Split::At(asked) => {
                        return Err(DongError::SplitBeyond { asked, available: types.len() });
                    }
                },
            }
        }
        let mut entries = Vec::with_capacity(types.len());
        for (index, ty) in types.iter().copied().enumerate() {
            let sort = ask::sort_in(view, pool, &types[..index], ty, fuel)?;
            let kind = ask::kind_of_sort(&sort, fuel)?;
            let deps = mentioned(pool, ty, index)?;
            entries.push(Entry { index, ty, sort, kind, deps, name: None });
        }
        Ok(Telescope { at, meta, signature, entries, conclusion: cur })
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The entry types in order: the local context the conclusion lives in.
    pub fn types(&self) -> Vec<Tm> {
        self.entries.iter().map(|e| e.ty).collect()
    }

    /// The entries the conclusion mentions, ascending.
    pub fn in_conclusion(&self, pool: &Pool) -> Result<Vec<usize>, DongError> {
        mentioned(pool, self.conclusion, self.len())
    }

    /// The de Bruijn index of entry `entry` as seen from a term in the context
    /// of the first `scope` entries, under `depth` further binders
    /// (`None`: the entry is not in scope).
    pub fn var(&self, entry: usize, scope: usize, depth: u16) -> Option<u16> {
        let back = scope.checked_sub(entry + 1)?;
        u16::try_from(back).ok()?.checked_add(depth)
    }

    /// `Π entries, conclusion`: the signature again (the same pool term).
    pub fn rebuild(&self, pool: &mut Pool) -> Tm {
        pool.pis(&self.types(), self.conclusion)
    }

    /// Attach display names in entry order (extra names are ignored, missing
    /// ones stay `None`). Names come from outside the checked terms.
    pub fn set_names<I, S>(&mut self, names: I)
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        for (e, n) in self.entries.iter_mut().zip(names) {
            e.name = Some(n.into());
        }
    }

    /// The entry with this display name.
    pub fn position(&self, name: &str) -> Option<usize> {
        self.entries.iter().position(|e| e.name.as_deref() == Some(name))
    }

    /// The kinds in entry order.
    pub fn kinds(&self) -> Vec<EntryKind> {
        self.entries.iter().map(|e| e.kind).collect()
    }
}

/// The entries a term in the context of the first `scope` entries mentions.
fn mentioned(pool: &Pool, t: Tm, scope: usize) -> Result<Vec<usize>, DongError> {
    let mut out: Vec<usize> = pool
        .free_vars(t)?
        .into_iter()
        .filter_map(|v| scope.checked_sub(v as usize + 1))
        .collect();
    out.sort_unstable();
    Ok(out)
}
