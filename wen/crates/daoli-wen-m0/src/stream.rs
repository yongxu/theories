//! Native serial context dynamics (`SerialStream` + `CoverSite` + `ScopedCharts` + `Cut`).
//!
//! Enforces `SerialStream.lean`:
//! - Quad-keyed intake `(Cover, w_t, Prior₀, Alt)`: missing any key or any empty `Alt` entry yields
//!   `Wei` listing missing fields (zero silent drop, zero template fallback).
//! - Dual-mode scopes:
//!   - `CoverSite`: non-tree overlapping span gluing (`[0,2) × [1,3)`) + `CoverTwistHolonomy` check
//!     scoped cleanly to overlapping spans; disjoint spans do not collide falsely.
//!   - `ScopedCharts`: push/pop epistemic frames (`pop_rollback` restores BOTH `assignments` and
//!     `sealed_dropped_keys` per `pushPopRollbackExact`; `pop_lossy_seal` preserves outer-scope
//!     unmodified keys from the parent frame while tainting `dropped` keys).
//! - Physical separation of epistemic rollback from irreversible `WorldCell::irrev_cut`, which
//!   requires a proof-carrying [`CutPermit`] from `focusing::GroundingGate`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::focusing::CutPermit;

/// Four-valued non-boolean verdict matching 「文」's native judgment semantics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamVerdict {
    /// 定: quad-keyed context complete and all cover patches glued consistently.
    Ding,
    /// 缺: genuine bifurcation or missing distinction (e.g. holonomy twist or lossy seal query).
    Que { reason: String },
    /// 悖: contradiction or invalid structural invariant encountered.
    Bei { reason: String },
    /// 未: incomplete explicit context tuple (`Cover`, `Prior₀`, or `Alt` missing).
    Wei { missing: Vec<String> },
}

/// Explicit quad-keyed intake tuple `(Cover, w_t, Prior₀, Alt)` for serial stream admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SerialTurn {
    pub token: String,
    pub cover: Option<String>,
    pub prior_hash: Option<[u8; 32]>,
    pub alt: Option<Vec<String>>,
}

impl SerialTurn {
    /// Validate that `Cover`, `Prior₀`, and non-empty `Alt(w_t)` (with non-empty entries) exist.
    pub fn admit(&self) -> StreamVerdict {
        let mut missing = Vec::new();
        if self.cover.as_ref().is_none_or(|c| c.is_empty()) {
            missing.push("Cover".to_string());
        }
        if self.prior_hash.is_none() {
            missing.push("Prior0".to_string());
        }
        match &self.alt {
            None => missing.push("Alt".to_string()),
            Some(alts) if alts.is_empty() || alts.iter().any(|a| a.is_empty()) => {
                missing.push("Alt(non-empty)".to_string());
            }
            Some(_) => {}
        }
        if self.token.is_empty() {
            missing.push("Token".to_string());
        }
        if !missing.is_empty() {
            return StreamVerdict::Wei { missing };
        }
        StreamVerdict::Ding
    }
}

/// One local patch in a non-tree covering site (`CoverSite`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverPatch {
    pub id: String,
    /// Half-open token spans `[start, end)` covered by this patch (`start < end`).
    pub spans: Vec<(usize, usize)>,
    /// Keyed coordinate bindings asserted on this patch.
    pub bindings: BTreeMap<String, String>,
}

fn spans_overlap(a: &[(usize, usize)], b: &[(usize, usize)]) -> bool {
    for &(a0, a1) in a {
        for &(b0, b1) in b {
            if a0 < b1 && b0 < a1 {
                return true;
            }
        }
    }
    false
}

/// Non-tree covering site supporting crossing spans and overlap-scoped holonomy checking.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoverSite {
    patches: Vec<CoverPatch>,
}

impl CoverSite {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn patches(&self) -> &[CoverPatch] {
        &self.patches
    }

    /// Add a local patch, validate non-empty well-formed spans (`start < end`), and verify overlap
    /// agreement (`CompatCocone`) against overlapping patches (`CoverTwistHolonomy` -> `Que`).
    pub fn add_patch(&mut self, patch: CoverPatch) -> StreamVerdict {
        if patch.spans.is_empty() || patch.spans.iter().any(|&(s, e)| s >= e) {
            return StreamVerdict::Bei {
                reason: alloc::format!("invalid span(s) in CoverPatch `{}`", patch.id),
            };
        }
        for existing in &self.patches {
            if !spans_overlap(&existing.spans, &patch.spans) {
                continue;
            }
            for (key, val) in &patch.bindings {
                if let Some(prev_val) = existing.bindings.get(key) {
                    if prev_val != val {
                        let msg = alloc::format!(
                            "CoverTwistHolonomy on `{}`: `{}` ({}) vs `{}` ({})",
                            key, existing.id, prev_val, patch.id, val
                        );
                        return StreamVerdict::Que { reason: msg };
                    }
                }
            }
        }
        self.patches.push(patch);
        StreamVerdict::Ding
    }

    /// Detect whether two patches have properly crossing spans `a.0 < b.0 < a.1 < b.1`
    /// (impossible to flatten into a single LIFO parenthesis stack without cross-binding).
    pub fn has_crossing_spans(&self) -> bool {
        for i in 0..self.patches.len() {
            for j in (i + 1)..self.patches.len() {
                for &(a0, a1) in &self.patches[i].spans {
                    for &(b0, b1) in &self.patches[j].spans {
                        if (a0 < b0 && b0 < a1 && a1 < b1) || (b0 < a0 && a0 < b1 && b1 < a1) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Return patches ordered deterministically by earliest span start `(min_start, min_end, idx)`.
    pub fn merged_bindings(&self) -> BTreeMap<String, String> {
        let mut order: Vec<(usize, usize, usize)> = self
            .patches
            .iter()
            .enumerate()
            .map(|(idx, p)| {
                let first = p.spans.iter().copied().min().unwrap_or((usize::MAX, usize::MAX));
                (first.0, first.1, idx)
            })
            .collect();
        order.sort_unstable();
        let mut merged = BTreeMap::new();
        for (_, _, idx) in order {
            for (k, v) in &self.patches[idx].bindings {
                merged.insert(k.clone(), v.clone());
            }
        }
        merged
    }
}

/// Errors returned by scoped chart stack operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeError {
    EmptyChartStack,
    DisjointRetainedDroppedClash(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ChartFrame {
    label: String,
    snapshot_assignments: BTreeMap<String, String>,
    snapshot_dropped: BTreeSet<String>,
}

/// Reversible epistemic lens/hypothesis stack (`ScopedCharts` from `SerialStream.lean`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScopedCharts {
    assignments: BTreeMap<String, String>,
    stack: Vec<ChartFrame>,
    /// Keys dropped during lossy sealing; downstream queries over these keys return `Que`.
    sealed_dropped_keys: BTreeSet<String>,
}

impl ScopedCharts {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push_chart(&mut self, label: impl Into<String>) {
        self.stack.push(ChartFrame {
            label: label.into(),
            snapshot_assignments: self.assignments.clone(),
            snapshot_dropped: self.sealed_dropped_keys.clone(),
        });
    }

    pub fn set_assumption(&mut self, key: impl Into<String>, value: impl Into<String>) {
        let k = key.into();
        self.sealed_dropped_keys.remove(&k);
        self.assignments.insert(k, value.into());
    }

    /// Exact epistemic rollback (`pushPopRollbackExact`): restores BOTH assignments and sealed drop
    /// taints to the exact state before `push_chart` (`P0-2` closed).
    pub fn pop_rollback(&mut self) -> Result<String, ScopeError> {
        let frame = self.stack.pop().ok_or(ScopeError::EmptyChartStack)?;
        self.assignments = frame.snapshot_assignments;
        self.sealed_dropped_keys = frame.snapshot_dropped;
        Ok(frame.label)
    }

    /// Seal the top scope down to outer parent bindings plus explicitly `retained` inner keys,
    /// explicitly recording `dropped` keys so queries on `dropped` keys report `Que` without
    /// erasing unrelated outer-scope keys (`P0-2` closed).
    pub fn pop_lossy_seal(
        &mut self,
        retained: &[&str],
        dropped: &[&str],
    ) -> Result<String, ScopeError> {
        let retained_set: BTreeSet<&str> = retained.iter().copied().collect();
        for &d in dropped {
            if retained_set.contains(d) {
                return Err(ScopeError::DisjointRetainedDroppedClash(d.to_string()));
            }
        }
        let frame = self.stack.pop().ok_or(ScopeError::EmptyChartStack)?;
        let dropped_set: BTreeSet<&str> = dropped.iter().copied().collect();

        // Preserve outer-scope keys (unless explicitly sealed/dropped in this operation).
        let mut next = BTreeMap::new();
        for (k, v) in frame.snapshot_assignments {
            if !dropped_set.contains(k.as_str()) {
                next.insert(k, v);
            }
        }
        for &r in &retained_set {
            if let Some(v) = self.assignments.get(r) {
                next.insert(r.to_string(), v.clone());
            }
        }
        for d in dropped {
            self.sealed_dropped_keys.insert((*d).to_string());
        }
        self.assignments = next;
        Ok(frame.label)
    }

    /// Query a coordinate key under current epistemic scope.
    pub fn query(&self, key: &str) -> StreamVerdict {
        if self.sealed_dropped_keys.contains(key) {
            return StreamVerdict::Que {
                reason: alloc::format!("lossy seal dropped distinction `{}`", key),
            };
        }
        if self.assignments.contains_key(key) {
            StreamVerdict::Ding
        } else {
            StreamVerdict::Wei {
                missing: alloc::vec![key.to_string()],
            }
        }
    }

    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    pub fn current_assignments(&self) -> &BTreeMap<String, String> {
        &self.assignments
    }

    pub fn dropped_keys(&self) -> &BTreeSet<String> {
        &self.sealed_dropped_keys
    }
}

/// Record of an irreversible real-world execution boundary (`Cut`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutRecord {
    pub seq: u64,
    pub action: String,
    pub permit_digest: [u8; 32],
}

/// Dual-layer execution unit separating epistemic `ScopedCharts` from physical `alive` state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldCell {
    pub alive: bool,
    pub cut_log: Vec<CutRecord>,
    pub charts: ScopedCharts,
}

impl WorldCell {
    pub fn new() -> Self {
        Self {
            alive: true,
            cut_log: Vec::new(),
            charts: ScopedCharts::new(),
        }
    }

    /// Execute an irreversible physical cut (`irrevCutEscapesRollback`).
    ///
    /// Requires an unforgeable [`CutPermit`] minted by `GroundingGate::authorize_cut` (`P1-2`
    /// closed). Returns `StreamVerdict::Bei` if the cell was already halted/terminated.
    pub fn irrev_cut(&mut self, action: impl Into<String>, permit: &CutPermit) -> StreamVerdict {
        if !self.alive {
            return StreamVerdict::Bei {
                reason: "world cell already terminated by prior irreversible cut".to_string(),
            };
        }
        let seq = (self.cut_log.len() as u64) + 1;
        self.alive = false;
        self.cut_log.push(CutRecord {
            seq,
            action: action.into(),
            permit_digest: permit.permit_digest(),
        });
        StreamVerdict::Ding
    }
}

impl Default for WorldCell {
    fn default() -> Self {
        Self::new()
    }
}
