//! The epistemic wall lattice: five orthogonal taint bits, join-only.

use crate::types::TiError;

/// A set of epistemic walls. `LI` (理, the empty set) is pure reason.
///
/// Walls only accumulate: there is a join and an order, and no meet,
/// complement or subtraction, so taint can never be dropped by arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Wall(u8);

impl Wall {
    /// 理: no wall.
    pub const LI: Wall = Wall(0);
    /// 验: rests on an empirical check.
    pub const YAN: Wall = Wall(1 << 0);
    /// 愿: rests on a stance or wish.
    pub const YUAN: Wall = Wall(1 << 1);
    /// 闻: hearsay, posited only; never imported into reason.
    pub const WEN: Wall = Wall(1 << 2);
    /// 运: general recursion / execution.
    pub const YUN: Wall = Wall(1 << 3);
    /// 归: rests on induction from cases.
    pub const GUI: Wall = Wall(1 << 4);

    const MASK: u8 = 0x1F;

    /// Parse a raw byte; any of the upper three bits fails closed.
    pub const fn from_raw(raw: u8) -> Result<Self, TiError> {
        if raw & !Self::MASK != 0 {
            Err(TiError::WallUpperBits(raw))
        } else {
            Ok(Wall(raw))
        }
    }

    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Least upper bound.
    pub const fn join(self, other: Self) -> Self {
        Wall(self.0 | other.0)
    }

    /// `self ⊆ other`.
    pub const fn le(self, other: Self) -> bool {
        self.0 & !other.0 == 0
    }

    /// Every bit of `bit` is in `self`.
    pub const fn contains(self, bit: Self) -> bool {
        self.0 & bit.0 == bit.0
    }

    pub const fn is_pure_li(self) -> bool {
        self.0 == 0
    }
}
