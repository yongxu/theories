//! Items (体·用·律) and the logic-blind node interface.

use alloc::vec::Vec;

use crate::types::{ImportIdx, ItemIdx, Local};
use crate::wall::Wall;

/// 体 · 用 · 律.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    Ti,
    Yong,
    Lv,
}

/// Whether an item belongs to the face (`Out`) or the interior (`In`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reach {
    Out,
    In,
}

/// 透 · 藏 · 立: a shown body, a hidden body, or none (posited).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Body {
    Shown(Local),
    Hidden(Local),
    Posited,
}

/// One item of a unit: a signature node plus its body and standing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ItemMeta {
    pub sig: Local,
    pub body: Body,
    pub role: Role,
    pub reach: Reach,
    pub wall: Wall,
    pub stratum: u16,
    pub univ_params: u8,
}

/// A node of some term language, seen only through its edges.
///
/// The membrane never interprets a node. It needs to walk and renumber its
/// local children and imports, to see which items of its own unit it names,
/// and a canonical byte encoding.
///
/// `encode_canonical` must be injective on nodes (equal bytes ⇒ equal nodes)
/// and must write the node's locals and imports by their numeric values;
/// [`crate::Yun::close`] fails closed if two unequal nodes collide.
/// `visit_locals` must visit children in an order fixed by the node's own
/// content, so that canonical numbering does not depend on insertion order.
/// `visit_items` must visit every item of the same unit the node names: the
/// store carries each named item's wall and stratum into the citing item, as
/// it does for imports.
pub trait Node: Clone + Eq {
    fn visit_locals(&self, f: &mut impl FnMut(Local));
    fn visit_imports(&self, f: &mut impl FnMut(ImportIdx));
    fn visit_items(&self, f: &mut impl FnMut(ItemIdx));
    fn remap_locals(&mut self, f: &mut impl FnMut(Local) -> Local);
    fn remap_imports(&mut self, f: &mut impl FnMut(ImportIdx) -> ImportIdx);
    fn encode_canonical(&self, out: &mut Vec<u8>);
}

impl ItemMeta {
    pub(crate) fn body_local(&self) -> Option<Local> {
        match self.body {
            Body::Shown(l) | Body::Hidden(l) => Some(l),
            Body::Posited => None,
        }
    }
}
