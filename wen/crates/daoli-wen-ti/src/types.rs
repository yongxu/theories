//! Identities, handles, fuel and close-time errors.

use core::fmt;

/// Hash of a unit's face band (its public interface).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FaceId(pub [u8; 32]);

/// Hash of the whole unit (face hash plus interior band).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RootId(pub [u8; 32]);

/// Identity of the law a unit was built for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LawId(pub [u8; 32]);

/// Index of a node inside one unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Local(pub u32);

/// Index into one unit's import table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImportIdx(pub u16);

/// Index of an item inside one unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemIdx(pub u16);

/// One import: an item of another unit, named by its face.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Import {
    pub face: FaceId,
    pub item: ItemIdx,
}

/// A read-only address of a face node in a committed unit.
///
/// Only [`crate::TanView`] hands these out. The fields are private: a caller
/// can neither build an `Addr` nor turn one back into a [`Local`] or
/// [`ImportIdx`] to splice into its own workspace (境/蕴 write isolation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Addr {
    face: FaceId,
    local: Local,
}

impl Addr {
    pub(crate) const fn new(face: FaceId, local: Local) -> Self {
        Self { face, local }
    }

    pub(crate) const fn local(self) -> Local {
        self.local
    }

    /// The unit this address lives in.
    pub const fn face(self) -> FaceId {
        self.face
    }
}

/// An explicit step budget (for `wasm32` hosts that cannot be interrupted).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fuel {
    left: u64,
}

/// A charge exceeded the remaining fuel; the fuel is left untouched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BudgetExhausted {
    pub needed: u64,
    pub left: u64,
}

impl Fuel {
    pub const fn new(steps: u64) -> Self {
        Self { left: steps }
    }

    pub const fn remaining(&self) -> u64 {
        self.left
    }

    pub fn charge(&mut self, steps: u64) -> Result<(), BudgetExhausted> {
        match self.left.checked_sub(steps) {
            Some(rest) => {
                self.left = rest;
                Ok(())
            }
            None => Err(BudgetExhausted {
                needed: steps,
                left: self.left,
            }),
        }
    }
}

/// Errors raised while building or closing a workspace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TiError {
    /// A raw wall byte had bits outside the four known walls (`0xF0`).
    WallUpperBits(u8),
    /// More nodes, imports or items than the index types can hold.
    CapacityExceeded,
    ItemSigOutOfRange { item: ItemIdx, local: Local },
    ItemBodyOutOfRange { item: ItemIdx, local: Local },
    NodeLocalOutOfRange { node: Local, local: Local },
    NodeImportOutOfRange { node: Local, import: ImportIdx },
    /// The node graph has a cycle through this node.
    Cycle { node: Local },
    /// A hidden body is reachable from the face (an `Out` signature or shown body).
    FaceClosureViolation { item: ItemIdx, local: Local },
    /// After renumbering, a face node points into the interior band.
    BandLeak { node: Local },
    /// Two different nodes produced the same canonical encoding.
    NonInjectiveEncoding { node: Local },
}

impl fmt::Display for TiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}
