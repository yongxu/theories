//! Firewall 2 Taint Lattice & Metadata Isolation (DESIGN.md §1.2, K-ATK-5..8).
//!
//! CRITICAL INVARIANTS:
//! - NEVER `#[derive(Ord, PartialOrd)]` on `Stratum` or `TaintEffect` (`BTreeSet`
//!   lexicographic order is NOT a subset security lattice!).
//! - `Stratum::U` (reading / `读`) is strictly isolated from `{S1, S2, S3}`.
//! - Bodyless `[S3]` offers (`愿`) and `[U]` readings (`读`) live strictly in
//!   `MetadataTable` and NEVER receive a logical `ConstId`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;

use crate::error::KernelError;

pub type OfferId = u32;
pub type EffVarId = u32;
pub type ReadingId = u32;

/// Epistemic stratum. Intentionally does NOT derive `Ord`/`PartialOrd`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stratum {
    S1,
    S2,
    S3,
    U,
}

impl Stratum {
    #[inline]
    pub fn to_u8(self) -> u8 {
        match self {
            Self::S1 => 1,
            Self::S2 => 2,
            Self::S3 => 3,
            Self::U => 4,
        }
    }

    #[inline]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::S1 => "S1",
            Self::S2 => "S2",
            Self::S3 => "S3",
            Self::U => "U",
        }
    }

    #[inline]
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::S1),
            2 => Some(Self::S2),
            3 => Some(Self::S3),
            4 => Some(Self::U),
            _ => None,
        }
    }
}

#[inline]
fn stratum_rank(s: Stratum) -> u8 {
    match s {
        Stratum::S1 => 1,
        Stratum::S2 => 2,
        Stratum::S3 => 3,
        Stratum::U => 255,
    }
}

/// Security-lattice taint effect. Intentionally does NOT derive `Ord`/`PartialOrd`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaintEffect {
    pub stratum: Stratum,
    pub offers: BTreeSet<OfferId>,
    pub eff_vars: BTreeSet<EffVarId>,
}

impl TaintEffect {
    pub fn clean_s1() -> Self {
        Self {
            stratum: Stratum::S1,
            offers: BTreeSet::new(),
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn s2(offers: BTreeSet<OfferId>) -> Self {
        Self {
            stratum: Stratum::S2,
            offers,
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn s3(offers: BTreeSet<OfferId>) -> Self {
        Self {
            stratum: Stratum::S3,
            offers,
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn reading_u() -> Self {
        Self {
            stratum: Stratum::U,
            offers: BTreeSet::new(),
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn eff_var(stratum: Stratum, var: EffVarId) -> Self {
        let mut eff_vars = BTreeSet::new();
        eff_vars.insert(var);
        Self {
            stratum,
            offers: BTreeSet::new(),
            eff_vars,
        }
    }

    pub fn is_clean_s1(&self) -> bool {
        self.stratum == Stratum::S1 && self.offers.is_empty() && self.eff_vars.is_empty()
    }

    pub fn is_reading_u(&self) -> bool {
        self.stratum == Stratum::U
    }

    /// Structural well-formedness check for a taint annotation:
    /// - `[S1]` cannot directly carry concrete `[S3]` offers (`E-FW2-TAINT-DROP`).
    /// - `[U]` cannot carry offers or eff_vars (`E-READ-IMPORT`).
    /// - All `eff_vars` must be within `eff_param_count`.
    pub fn validate(&self, eff_param_count: u32) -> Result<(), KernelError> {
        if self.stratum == Stratum::U {
            if !self.offers.is_empty() || !self.eff_vars.is_empty() {
                return Err(KernelError::ReadImport);
            }
            return Ok(());
        }
        if self.stratum == Stratum::S1 && !self.offers.is_empty() {
            return Err(KernelError::TaintDrop);
        }
        for &v in &self.eff_vars {
            if v >= eff_param_count {
                return Err(KernelError::EffVarOutOfScope {
                    var: v,
                    scope: eff_param_count,
                });
            }
        }
        Ok(())
    }

    /// Reject `[U]` entering any logical `[S1]/[S2]/[S3]` position.
    pub fn forbid_reading_u(&self) -> Result<(), KernelError> {
        if self.stratum == Stratum::U {
            Err(KernelError::ReadImport)
        } else {
            Ok(())
        }
    }

    /// Explicit subset security partial order (`self <= rhs`).
    /// `U` is strictly isolated from `{S1, S2, S3}`.
    /// Non-`U` requires BOTH stratum monotonicity AND subset inclusion on offers and eff_vars.
    pub fn le_taint(&self, rhs: &Self) -> bool {
        match (self.stratum, rhs.stratum) {
            (Stratum::U, Stratum::U) => true,
            (Stratum::U, _) | (_, Stratum::U) => false,
            (s1, s2) => {
                stratum_rank(s1) <= stratum_rank(s2)
                    && self.offers.is_subset(&rhs.offers)
                    && self.eff_vars.is_subset(&rhs.eff_vars)
            }
        }
    }

    /// Lattice join `self \/ rhs`. Mixing `U` with non-`U` fails with `E-READ-IMPORT`.
    pub fn join(&self, rhs: &Self) -> Result<Self, KernelError> {
        match (self.stratum, rhs.stratum) {
            (Stratum::U, Stratum::U) => Ok(Self::reading_u()),
            (Stratum::U, _) | (_, Stratum::U) => Err(KernelError::ReadImport),
            (s1, s2) => {
                let mut stratum = if stratum_rank(s1) >= stratum_rank(s2) {
                    s1
                } else {
                    s2
                };
                let mut offers = self.offers.clone();
                offers.extend(rhs.offers.iter().copied());
                let mut eff_vars = self.eff_vars.clone();
                eff_vars.extend(rhs.eff_vars.iter().copied());
                if stratum == Stratum::S1 && !offers.is_empty() {
                    stratum = Stratum::S2;
                }
                Ok(Self {
                    stratum,
                    offers,
                    eff_vars,
                })
            }
        }
    }

    /// Instantiate polymorphic effect variables `eff_vars` with concrete arguments `args`.
    pub fn subst_eff_vars(&self, args: &[TaintEffect]) -> Result<Self, KernelError> {
        if self.stratum == Stratum::U {
            return Err(KernelError::ReadImport);
        }
        let mut acc = Self {
            stratum: self.stratum,
            offers: self.offers.clone(),
            eff_vars: BTreeSet::new(),
        };
        for &v in &self.eff_vars {
            let arg = args.get(v as usize).ok_or(KernelError::EffVarOutOfScope {
                var: v,
                scope: args.len() as u32,
            })?;
            arg.forbid_reading_u()?;
            acc = acc.join(arg)?;
        }
        Ok(acc)
    }
}

/// Non-logical metadata entry for a bodyless `[S3]` normative offer (`愿`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OfferMeta {
    pub id: OfferId,
    pub name: String,
    pub summary: String,
}

/// Non-logical metadata entry for a `[U]` reading (`读`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadingMeta {
    pub id: ReadingId,
    pub name: String,
    pub summary: String,
}

/// Strictly isolated metadata table: holds `[S3]` offers and `[U]` readings completely
/// outside the logical `Env` so they NEVER receive a logical `ConstId` (K-ATK-8).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct MetadataTable {
    pub offers: BTreeMap<OfferId, OfferMeta>,
    pub readings: BTreeMap<ReadingId, ReadingMeta>,
}

impl MetadataTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a bodyless `[S3]` offer. Firewall 2 forbids any `lean_anchors` on `[S3]`.
    pub fn register_offer(
        &mut self,
        id: OfferId,
        name: String,
        summary: String,
        has_lean_anchors: bool,
    ) -> Result<(), KernelError> {
        if has_lean_anchors {
            return Err(KernelError::OfferLeanAnchor);
        }
        self.offers.insert(id, OfferMeta { id, name, summary });
        Ok(())
    }

    /// Register a `[U]` reading.
    pub fn register_reading(&mut self, id: ReadingId, name: String, summary: String) {
        self.readings
            .insert(id, ReadingMeta { id, name, summary });
    }
}
