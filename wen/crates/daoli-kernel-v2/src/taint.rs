//! Native 4-dimensional orthogonal epistemic wall guard (`WallTaint`) and totality track.
//!
//! Aligned directly with `Dao.Core.Structure.CoveringAndGluing.WallTaint`:
//! four explicit orthogonal booleans (`has_s2`, `has_s3`, `has_u`, `has_eff`) forming a
//! join-semilattice with unique pure bottom `WallTaint::pure_s1()`.
//!
//! These four fields govern ONLY epistemic provenance & halting isolation (四壁外护栏).
//! Domain-specific applicability conditions live in the unbounded `PrecondHeader` tree.

/// Totality classification of a declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Totality {
    /// Total (`用` / `理`): terminating or guarded; permitted in pure `理 [S1]`.
    Total,
    /// General-recursive Turing execution (`运`): isolated in the `has_eff` track
    /// until lawfully promoted via a kernel-checked `RankProof`.
    PartialExec,
}

impl Totality {
    pub fn to_u8(self) -> u8 {
        match self {
            Self::Total => 0,
            Self::PartialExec => 1,
        }
    }

    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Total),
            1 => Some(Self::PartialExec),
            _ => None,
        }
    }
}

/// 4-dimensional orthogonal join-semilattice of epistemic & execution walls.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Ord, PartialOrd)]
pub struct WallTaint {
    /// `验 [S2]`: depends on finite empirical observation (bound by `验 ⊭ 常`).
    pub has_s2: bool,
    /// `愿 [S3]`: depends on an explicit normative stance (bound by `独 ⊭ 义`).
    pub has_s3: bool,
    /// `闻 [U]`: depends on unverified chronicle / external rumor (isolated from `理`/`验`).
    pub has_u: bool,
    /// `运 [Eff]`: depends on unproved general-recursive execution (isolated from `理 [S1]`).
    pub has_eff: bool,
}

impl WallTaint {
    /// Unique pure bottom element: `理 [S1]`.
    pub const fn pure_s1() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: false,
            has_eff: false,
        }
    }

    /// Empirical observation wall `验 [S2]`.
    pub const fn s2() -> Self {
        Self {
            has_s2: true,
            has_s3: false,
            has_u: false,
            has_eff: false,
        }
    }

    /// Normative stance wall `愿 [S3]`.
    pub const fn s3() -> Self {
        Self {
            has_s2: false,
            has_s3: true,
            has_u: false,
            has_eff: false,
        }
    }

    /// Unverified chronicle / rumor wall `闻 [U]`.
    pub const fn u() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: true,
            has_eff: false,
        }
    }

    /// Turing execution effect wall `运 [Eff]`.
    pub const fn eff() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: false,
            has_eff: true,
        }
    }

    /// True iff this taint is the unique pure bottom `理 [S1]`.
    pub const fn is_pure_s1(self) -> bool {
        !self.has_s2 && !self.has_s3 && !self.has_u && !self.has_eff
    }

    /// Lattice join (componentwise disjunction).
    pub const fn join(self, other: Self) -> Self {
        Self {
            has_s2: self.has_s2 || other.has_s2,
            has_s3: self.has_s3 || other.has_s3,
            has_u: self.has_u || other.has_u,
            has_eff: self.has_eff || other.has_eff,
        }
    }

    /// Lattice partial order `self <= other` (componentwise implication).
    pub const fn le(self, other: Self) -> bool {
        (!self.has_s2 || other.has_s2)
            && (!self.has_s3 || other.has_s3)
            && (!self.has_u || other.has_u)
            && (!self.has_eff || other.has_eff)
    }

    /// Discharge `has_eff` ONLY after the kernel verifies an explicit `RankProof`.
    pub const fn discharge_eff(self) -> Self {
        Self {
            has_s2: self.has_s2,
            has_s3: self.has_s3,
            has_u: self.has_u,
            has_eff: false,
        }
    }

    /// Human-readable canonical wall label.
    pub const fn wall_label(self) -> &'static str {
        if self.is_pure_s1() {
            "理[S1]"
        } else if self.has_eff {
            "运[Eff]"
        } else if self.has_u {
            "闻[U]"
        } else if self.has_s3 {
            "愿[S3]"
        } else {
            "验[S2]"
        }
    }
}
