//! The three kinds of item of law v1 (SPEC-0 rule 1.9, §3.1–3.2, §6, §8.3.5).

use std::collections::BTreeSet;

use crate::law::Digest;
use crate::level::Level;
use crate::term::{Node, TermId, Terms};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Visibility {
    /// 透
    Shown,
    /// 藏
    Hidden,
}

/// A posit's label (rule 6.1, 6.11). The byte values are those of rule 6.11.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Label {
    /// 验, observed (`0x01`).
    Yan,
    /// 愿, a chosen stance (`0x02`).
    Yuan,
    /// 闻, heard, recorded but not used (`0x03`).
    Wen,
}

impl Label {
    pub fn byte(self) -> u8 {
        match self {
            Label::Yan => 0x01,
            Label::Yuan => 0x02,
            Label::Wen => 0x03,
        }
    }
    pub fn from_byte(b: u8) -> Option<Label> {
        match b {
            0x01 => Some(Label::Yan),
            0x02 => Some(Label::Yuan),
            0x03 => Some(Label::Wen),
            _ => None,
        }
    }
}

/// A constructor field (rule 3.2).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Field {
    /// An ordinary field: a type `A`; the family is not in its scope.
    Ordinary(TermId),
    /// A recursive field: `k` local binder domains and `m` result indices. The
    /// family, its levels and its parameters are not written (rule 3.3).
    Recursive {
        binders: Vec<TermId>,
        indices: Vec<TermId>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Constructor {
    pub fields: Vec<Field>,
    /// The `m` result indices.
    pub indices: Vec<TermId>,
}

/// An inductive family, given by its description (rule 3.1).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Family {
    pub visibility: Visibility,
    pub discriminator: Option<Digest>,
    pub params: Vec<TermId>,
    pub indices: Vec<TermId>,
    /// The result level `r`.
    pub sort: Level,
    /// The description: in the public part when shown, in the hidden part when hidden.
    pub constructors: Vec<Constructor>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ItemKind {
    Definition {
        visibility: Visibility,
        discriminator: Option<Digest>,
        signature: TermId,
        body: TermId,
    },
    Family(Family),
    /// A posit: no body; exactly one label and a 32-byte identifier (rule 6.2).
    Posit {
        label: Label,
        identifier: Digest,
        signature: TermId,
    },
}

/// An item of law v1. `posits` is the posit set written in the record (the stored
/// set of rule 6.4), in the order it is written: strictly ascending for a
/// canonical item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub universes: u32,
    pub posits: Vec<Digest>,
    pub terms: Terms,
    pub kind: ItemKind,
}

/// A place in the record that holds a node index (§8.3.4 "槽"), with its scope
/// depth (§8.3.5 and the table of rule 3.2) and the part it is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub term: TermId,
    /// Mathematical integer (rule 8.20 item 2): never wraps.
    pub depth: u64,
    pub public: bool,
}

pub(crate) const KIND_DEFINITION: u8 = 0x00;
pub(crate) const KIND_FAMILY: u8 = 0x01;
pub(crate) const KIND_POSIT: u8 = 0x02;

impl Item {
    /// Every slot, in the order the record writes them: the public part's slots,
    /// then the hidden part's.
    pub fn slots(&self) -> Vec<Slot> {
        let mut out = Vec::new();
        let at = |term: TermId, depth: u64, public: bool| Slot {
            term,
            depth,
            public,
        };
        match &self.kind {
            ItemKind::Definition {
                visibility,
                signature,
                body,
                ..
            } => {
                out.push(at(*signature, 0, true));
                out.push(at(*body, 0, *visibility == Visibility::Shown));
            }
            ItemKind::Posit { signature, .. } => out.push(at(*signature, 0, true)),
            ItemKind::Family(fam) => {
                let p = fam.params.len() as u64;
                for (j, t) in fam.params.iter().enumerate() {
                    out.push(at(*t, j as u64, true));
                }
                for (j, t) in fam.indices.iter().enumerate() {
                    out.push(at(*t, p + j as u64, true));
                }
                let public = fam.visibility == Visibility::Shown;
                for c in &fam.constructors {
                    // Field t (1-based) sees p + t − 1 binders.
                    for (t0, f) in c.fields.iter().enumerate() {
                        let base = p + t0 as u64;
                        match f {
                            Field::Ordinary(a) => out.push(at(*a, base, public)),
                            Field::Recursive { binders, indices } => {
                                let k = binders.len() as u64;
                                for (l0, b) in binders.iter().enumerate() {
                                    out.push(at(*b, base + l0 as u64, public));
                                }
                                for j in indices {
                                    out.push(at(*j, base + k, public));
                                }
                            }
                        }
                    }
                    let n = c.fields.len() as u64;
                    for e in &c.indices {
                        out.push(at(*e, p + n, public));
                    }
                }
            }
        }
        out
    }

    /// The faces referenced by the `Ref` nodes reachable from the item's slots,
    /// in both parts, whatever the selector (the syntactic part of rule 6.4; the
    /// dependency edges of rule 8.22). No resolution is done here.
    pub fn referenced_faces(&self) -> BTreeSet<Digest> {
        let mut seen = vec![false; self.terms.len()];
        let mut stack: Vec<TermId> = self.slots().iter().map(|s| s.term).collect();
        let mut out = BTreeSet::new();
        while let Some(id) = stack.pop() {
            let i = id.0 as usize;
            if seen[i] {
                continue;
            }
            seen[i] = true;
            let node = self.terms.get(id);
            if let Node::Ref { face, .. } = node {
                out.insert(*face);
            }
            stack.extend(node.children().map(|(c, _)| c));
        }
        out
    }

    /// The visibility of a definition or family; `None` for a posit.
    pub fn visibility(&self) -> Option<Visibility> {
        match &self.kind {
            ItemKind::Definition { visibility, .. } => Some(*visibility),
            ItemKind::Family(f) => Some(f.visibility),
            ItemKind::Posit { .. } => None,
        }
    }
}
