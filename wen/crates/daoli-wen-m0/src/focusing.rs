//! Contract `(C3)`: Prior Handshake, 1D Bandwidth Lower Bound, High-d Focusing & Symmetry Gate.
//!
//! Mirrors `Dao.Core.Communication.OperatorGenesis` (§3) and `exp_e2_multiagent_focusing.py`:
//! - Prior handshake (`Prior₀` hash exchange) before any coordination token stream.
//! - Serial capacity lower bound (`serialTranscriptPigeonholeSplit`): refuses complete sync claims
//!   whenever `vocab_size ^ turns < required_classes` (`u128` exact checked math) or degenerate
//!   zero dimensions/classes (`P1-2` closed).
//! - Heterogeneous `CoordFocusAgent` axis tracking (`fullAnchorWordSynchronizesAllAxes` vs
//!   `omittedAxisPreservesOrthogonalSplit`) with fail-closed out-of-bounds error (`P1-3` closed).
//! - External joint-outcome symmetry breaking (`GroundingGate`) tied to explicit `vocab_size` and
//!   unforgeable [`CutPermit`] (private `permit_digest` field, `P1-2` closed).

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use daoli_wen_dong::ItemAt;
use daoli_wen_ti::sha256::Sha256;

/// Compute deterministic SHA-256 snapshot digest of an ordered `Prior₀` item slice.
pub fn prior_hash_of_items(items: &[ItemAt]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(&(items.len() as u64).to_le_bytes());
    for at in items {
        h.update(&at.face.0);
        h.update(&at.item.0.to_le_bytes());
    }
    h.finalize()
}

/// Symmetry assumption class determining how many distinct external clashes are required.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AlphabetSymmetry {
    /// Binary involution subgroup `S_2` on packed symbols: 1 clash breaks twisted complement.
    BijectiveS2,
    /// Unconstrained `Bool` map: requires both `true` and `false` external joint clashes (2 points).
    UnconstrainedBool,
    /// Arbitrary bijection in `S_B` (`B >= 2`): requires `B - 1` distinct calibration clashes.
    BijectiveSB(u64),
    /// Unconstrained `B`-ary decoder (`B >= 2`): requires checking all `B` distinct symbols.
    UnconstrainedB(u64),
}

impl AlphabetSymmetry {
    /// Required distinct external calibration clashes (`>= 1` for every valid alphabet).
    pub const fn required_clashes(self) -> Option<u64> {
        match self {
            AlphabetSymmetry::BijectiveS2 => Some(1),
            AlphabetSymmetry::UnconstrainedBool => Some(2),
            AlphabetSymmetry::BijectiveSB(b) if b >= 2 => Some(b - 1),
            AlphabetSymmetry::UnconstrainedB(b) if b >= 2 => Some(b),
            AlphabetSymmetry::BijectiveSB(_) | AlphabetSymmetry::UnconstrainedB(_) => None,
        }
    }

    /// Check consistency against declared token alphabet size `vocab_size`.
    pub const fn matches_vocab_size(self, vocab_size: u64) -> bool {
        match self {
            AlphabetSymmetry::BijectiveS2 | AlphabetSymmetry::UnconstrainedBool => {
                vocab_size >= 2 && vocab_size.is_power_of_two()
            }
            AlphabetSymmetry::BijectiveSB(b) | AlphabetSymmetry::UnconstrainedB(b) => {
                b >= 2 && b == vocab_size
            }
        }
    }
}

/// Verdict returned by pre-cut multi-agent synchronization and grounding gates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FocusVerdict {
    SynchronizedAndGrounded,
    PriorDivergence {
        hash_a: [u8; 32],
        hash_b: [u8; 32],
    },
    BandwidthInsufficient {
        vocab_size: u64,
        turns: u32,
        capacity: u128,
        required_classes: u64,
    },
    InvalidParameters {
        vocab_size: u64,
        dims: usize,
        required_classes: u64,
    },
    InvalidAxis {
        axis: usize,
        dims: usize,
    },
    InvalidCalibrationSymbol {
        symbol: u64,
        vocab_size: u64,
    },
    OmittedAxes {
        missing_axes: Vec<usize>,
    },
    SurfaceOnlyUngrounded {
        verified_clashes: usize,
        required_clashes: u64,
    },
    JointOutcomeConflict {
        failed_symbol: u64,
    },
}

/// Proof-carrying pre-cut authorization token minted exclusively by [`GroundingGate::authorize_cut`].
///
/// Private `permit_digest` prevents struct-literal forgery outside this module (`P1-2` closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CutPermit {
    pub prior_hash: [u8; 32],
    pub turns: u32,
    pub vocab_size: u64,
    pub dims: usize,
    permit_digest: [u8; 32],
}

impl CutPermit {
    pub const fn permit_digest(&self) -> [u8; 32] {
        self.permit_digest
    }
}

/// Verify both agents operate on identical `Prior₀` snapshot digests before syncing tokens.
pub fn check_prior_handshake(hash_a: [u8; 32], hash_b: [u8; 32]) -> Result<[u8; 32], FocusVerdict> {
    if hash_a != hash_b {
        return Err(FocusVerdict::PriorDivergence { hash_a, hash_b });
    }
    Ok(hash_a)
}

/// Compute `vocab_size ^ turns` with saturation at `u128::MAX` and enforce `vocab_size >= 2`,
/// `required_classes >= 2`, and `B^T >= required_classes`.
pub fn check_bandwidth_capacity(
    vocab_size: u64,
    turns: u32,
    required_classes: u64,
) -> Result<u128, FocusVerdict> {
    if vocab_size < 2 || required_classes < 2 {
        return Err(FocusVerdict::InvalidParameters {
            vocab_size,
            dims: 0,
            required_classes,
        });
    }
    let mut cap: u128 = 1;
    let base = u128::from(vocab_size);
    for _ in 0..turns {
        cap = cap.saturating_mul(base);
    }
    if cap < u128::from(required_classes) {
        return Err(FocusVerdict::BandwidthInsufficient {
            vocab_size,
            turns,
            capacity: cap,
            required_classes,
        });
    }
    Ok(cap)
}

/// Heterogeneous carrier holding `d` task bits and opaque internal `private_state`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoordFocusAgent {
    pub task_axes: Vec<bool>,
    pub private_state: Vec<u8>,
    covered_axes: BTreeSet<usize>,
}

impl CoordFocusAgent {
    pub fn new(task_axes: Vec<bool>, private_state: Vec<u8>) -> Self {
        Self {
            task_axes,
            private_state,
            covered_axes: BTreeSet::new(),
        }
    }

    /// Apply a coordinate update `(axis, value)` failing closed on out-of-bounds `axis` (`P1-3`).
    pub fn apply_anchor(&mut self, axis: usize, val: bool) -> Result<(), FocusVerdict> {
        let dims = self.task_axes.len();
        let slot = self
            .task_axes
            .get_mut(axis)
            .ok_or(FocusVerdict::InvalidAxis { axis, dims })?;
        *slot = val;
        self.covered_axes.insert(axis);
        Ok(())
    }

    pub fn apply_anchor_stream(&mut self, stream: &[(usize, bool)]) -> Result<(), FocusVerdict> {
        for &(axis, val) in stream {
            self.apply_anchor(axis, val)?;
        }
        Ok(())
    }

    pub fn check_axes_covered(&self) -> Result<(), FocusVerdict> {
        if self.task_axes.is_empty() {
            return Err(FocusVerdict::InvalidParameters {
                vocab_size: 0,
                dims: 0,
                required_classes: 0,
            });
        }
        let mut missing_axes = Vec::new();
        for axis in 0..self.task_axes.len() {
            if !self.covered_axes.contains(&axis) {
                missing_axes.push(axis);
            }
        }
        if !missing_axes.is_empty() {
            return Err(FocusVerdict::OmittedAxes { missing_axes });
        }
        Ok(())
    }

    pub fn dims(&self) -> usize {
        self.task_axes.len()
    }
}

/// Grounding tracker enforcing external joint-outcome symmetry breaking before `Cut`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroundingGate {
    symmetry: AlphabetSymmetry,
    vocab_size: u64,
    verified_symbols: BTreeSet<u64>,
    failed_symbol: Option<u64>,
}

impl GroundingGate {
    pub fn new(symmetry: AlphabetSymmetry, vocab_size: u64) -> Result<Self, FocusVerdict> {
        if symmetry.required_clashes().is_none() || !symmetry.matches_vocab_size(vocab_size) {
            return Err(FocusVerdict::InvalidParameters {
                vocab_size,
                dims: 0,
                required_classes: 0,
            });
        }
        Ok(Self {
            symmetry,
            vocab_size,
            verified_symbols: BTreeSet::new(),
            failed_symbol: None,
        })
    }

    /// Record result of an external joint action check at shared signal `symbol < vocab_size`.
    pub fn record_joint_clash(&mut self, symbol: u64, joint_ok: bool) -> Result<(), FocusVerdict> {
        if symbol >= self.vocab_size {
            return Err(FocusVerdict::InvalidCalibrationSymbol {
                symbol,
                vocab_size: self.vocab_size,
            });
        }
        if joint_ok {
            self.verified_symbols.insert(symbol);
        } else if self.failed_symbol.is_none() {
            self.failed_symbol = Some(symbol);
        }
        Ok(())
    }

    /// Authorize an irreversible `Cut` ONLY if all `(C3)` constraints hold strictly (`P1-2` closed).
    pub fn authorize_cut(
        &self,
        hash_a: [u8; 32],
        hash_b: [u8; 32],
        turns: u32,
        required_classes: u64,
        agent: &CoordFocusAgent,
    ) -> Result<CutPermit, FocusVerdict> {
        let dims = agent.dims();
        if dims == 0 || dims >= 64 {
            return Err(FocusVerdict::InvalidParameters {
                vocab_size: self.vocab_size,
                dims,
                required_classes,
            });
        }
        let min_task_classes = 1u64 << dims;
        if required_classes < min_task_classes {
            return Err(FocusVerdict::InvalidParameters {
                vocab_size: self.vocab_size,
                dims,
                required_classes,
            });
        }
        let prior_hash = check_prior_handshake(hash_a, hash_b)?;
        check_bandwidth_capacity(self.vocab_size, turns, required_classes)?;
        agent.check_axes_covered()?;
        if let Some(failed_symbol) = self.failed_symbol {
            return Err(FocusVerdict::JointOutcomeConflict { failed_symbol });
        }
        let Some(req) = self.symmetry.required_clashes() else {
            return Err(FocusVerdict::InvalidParameters {
                vocab_size: self.vocab_size,
                dims,
                required_classes,
            });
        };
        if (self.verified_symbols.len() as u64) < req {
            return Err(FocusVerdict::SurfaceOnlyUngrounded {
                verified_clashes: self.verified_symbols.len(),
                required_clashes: req,
            });
        }
        let mut h = Sha256::new();
        h.update(&prior_hash);
        h.update(&self.vocab_size.to_le_bytes());
        h.update(&turns.to_le_bytes());
        h.update(&(dims as u64).to_le_bytes());
        for s in &self.verified_symbols {
            h.update(&s.to_le_bytes());
        }
        Ok(CutPermit {
            prior_hash,
            turns,
            vocab_size: self.vocab_size,
            dims,
            permit_digest: h.finalize(),
        })
    }
}
