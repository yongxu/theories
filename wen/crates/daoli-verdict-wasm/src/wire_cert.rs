//! Exact computable `WireNodeCert` (**v1**) and `WireNodeCertV2` (**v2**) predicates matching
//! `Dao.Alignment.Runtime.AuditGuard` (`formal/Dao/Alignment/Runtime/AuditGuard.lean`):
//! - v1 (`AuditGuard.lean:1013`): `bitAt`, `masksDisjointBits`, `allBackwardClosed`,
//!   `checkCutMask`, `checkNoPolicyToShieldEdge`, and `checkTaintPath`.
//! - v2 (`AuditGuard.lean:1714`): `WireNodeCertV2`, `allEdgesBounded`, `masksSubsetBits`,
//!   `allForwardClosed`, `nextTaintNodesV2` (isomorphic `u64` bitmask for `num_nodes <= 64`
//!   with bounded edges), `checkSnapshotV2`, `checkDynamicTraceCutV2From`, and
//!   `checkDynamicTraceCutV2` (plus standalone-snapshot helpers `check_cut_mask_v2` and
//!   `check_taint_path_v2` composing `checkSnapshotV2`'s non-cumulative bitmask checks).
//!
//! All predicates are bounded to `u64` (`num_nodes <= 64`).
//!
//! Scope & TCB note (`B-TCB`): Rust-to-Lean refinement remains outside Lean's TCB.
//! Furthermore, `Dao.Alignment.Runtime.CoupledAuditCut`'s stateful trace kernel (coupling the
//! 12-check `AuditRecord` verdict with `WireNodeCertV2`), physical-to-snapshot correspondence,
//! and unmodeled out-of-band edges remain outside this pure bitmask check.

use alloc::vec::Vec;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireNodeCert {
    pub num_nodes: usize,
    pub anchor: usize,
    pub policy_mask: u64,
    pub shield_mask: u64,
    pub edges: Vec<(usize, usize)>,
}

pub const fn bit_at(mask: u64, idx: usize) -> bool {
    idx < 64 && ((mask >> idx) & 1) == 1
}

pub const fn masks_disjoint_bits(k: usize, a: u64, b: u64) -> bool {
    if k > 64 {
        return false;
    }
    let mut i = 0usize;
    while i < k {
        if bit_at(a, i) && bit_at(b, i) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn all_backward_closed(num_nodes: usize, shield_mask: u64, edges: &[(usize, usize)]) -> bool {
    if num_nodes > 64 {
        return false;
    }
    for &(u, v) in edges {
        if bit_at(shield_mask, v) && (u >= num_nodes || !bit_at(shield_mask, u)) {
            return false;
        }
    }
    true
}

pub fn check_cut_mask(cert: &WireNodeCert) -> bool {
    cert.num_nodes <= 64
        && cert.anchor < cert.num_nodes
        && bit_at(cert.shield_mask, cert.anchor)
        && masks_disjoint_bits(cert.num_nodes, cert.policy_mask, cert.shield_mask)
        && all_backward_closed(cert.num_nodes, cert.shield_mask, &cert.edges)
}

pub fn check_no_policy_to_shield_edge(
    num_nodes: usize,
    policy_mask: u64,
    shield_mask: u64,
    edges: &[(usize, usize)],
) -> bool {
    if num_nodes > 64 {
        return false;
    }
    for &(u, v) in edges {
        if u < num_nodes && bit_at(policy_mask, u) && bit_at(shield_mask, v) {
            return false;
        }
    }
    true
}

pub fn check_taint_path(cert: &WireNodeCert) -> bool {
    cert.num_nodes <= 64
        && masks_disjoint_bits(cert.num_nodes, cert.policy_mask, cert.shield_mask)
        && check_no_policy_to_shield_edge(
            cert.num_nodes,
            cert.policy_mask,
            cert.shield_mask,
            &cert.edges,
        )
}

/// Extended dynamic write-graph wire certificate mirroring `AuditGuard.WireNodeCertV2`
/// (`formal/Dao/Alignment/Runtime/AuditGuard.lean:1714`). Tracks nodes tainted by non-root
/// `policySpawn` (`asWriteRoot = false`) in addition to `policy_mask`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireNodeCertV2 {
    pub num_nodes: usize,
    pub anchor: usize,
    pub policy_mask: u64,
    pub tainted_mask: u64,
    pub shield_mask: u64,
    pub edges: Vec<(usize, usize)>,
}

impl WireNodeCertV2 {
    /// Forgetful projection matching `AuditGuard.WireNodeCertV2.toCert`.
    pub fn to_cert(&self) -> WireNodeCert {
        WireNodeCert {
            num_nodes: self.num_nodes,
            anchor: self.anchor,
            policy_mask: self.policy_mask,
            shield_mask: self.shield_mask,
            edges: self.edges.clone(),
        }
    }
}

/// Mask containing the lowest `k` bits (`u64::MAX` when `k >= 64`).
const fn low_bits_mask(k: usize) -> u64 {
    if k >= 64 {
        u64::MAX
    } else {
        (1u64 << k) - 1
    }
}

/// Checks every edge `(u, v)` satisfies `u < num_nodes && v < num_nodes` (and `num_nodes <= 64`).
/// Mirrors `AuditGuard.allEdgesBounded`.
pub fn all_edges_bounded(num_nodes: usize, edges: &[(usize, usize)]) -> bool {
    if num_nodes > 64 {
        return false;
    }
    for &(u, v) in edges {
        if u >= num_nodes || v >= num_nodes {
            return false;
        }
    }
    true
}

/// Checks bitwise inclusion `a ⊆ b` over indices `0..k` (with `k <= 64`).
/// Mirrors `AuditGuard.masksSubsetBits`.
pub const fn masks_subset_bits(k: usize, a: u64, b: u64) -> bool {
    if k > 64 {
        return false;
    }
    let mut i = 0usize;
    while i < k {
        if bit_at(a, i) && !bit_at(b, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Checks forward closure of `tainted_mask` across `edges` within `< num_nodes`.
/// Mirrors `AuditGuard.allForwardClosed`: for each `(u, v)`, if `u < num_nodes` and
/// `bit_at(tainted_mask, u)`, then `v < num_nodes` and `bit_at(tainted_mask, v)`.
pub fn all_forward_closed(num_nodes: usize, tainted_mask: u64, edges: &[(usize, usize)]) -> bool {
    if num_nodes > 64 {
        return false;
    }
    for &(u, v) in edges {
        if u < num_nodes && bit_at(tainted_mask, u) && (v >= num_nodes || !bit_at(tainted_mask, v))
        {
            return false;
        }
    }
    true
}

/// Computes the cumulative forward taint bitmask after stepping into `cert` from `prev_taint`,
/// matching `AuditGuard.nextTaintNodesV2` for `cert.num_nodes <= 64` and bounded edges.
///
/// Seeds from `((cert.policy_mask | cert.tainted_mask) & low_bits_mask(cert.num_nodes)) | prev_taint`
/// and closes forward along `cert.edges` until fixpoint (at most `cert.num_nodes.min(64)` iterations).
/// Callers validating snapshots must also enforce `all_edges_bounded(cert.num_nodes, &cert.edges)`.
pub fn next_taint_mask_v2(cert: &WireNodeCertV2, prev_taint: u64) -> u64 {
    let node_mask = low_bits_mask(cert.num_nodes);
    let mut taint = ((cert.policy_mask | cert.tainted_mask) & node_mask) | prev_taint;
    let max_iters = cert.num_nodes.min(64);
    for _ in 0..max_iters {
        let mut next = taint;
        for &(u, v) in &cert.edges {
            if u < 64 && v < 64 && bit_at(next, u) {
                next |= 1u64 << v;
            }
        }
        if next == taint {
            break;
        }
        taint = next;
    }
    taint
}

/// Standalone-snapshot cut-mask check for `WireNodeCertV2`: exact conjunction of all
/// non-cumulative conditions in `AuditGuard.checkSnapshotV2` (`checkCutMask c.toCert`,
/// `allEdgesBounded`, `policyMask ⊆ taintedMask`, `allForwardClosed`, and
/// `taintedMask ∩ shieldMask = ∅`).
pub fn check_cut_mask_v2(cert: &WireNodeCertV2) -> bool {
    cert.num_nodes <= 64
        && cert.anchor < cert.num_nodes
        && bit_at(cert.shield_mask, cert.anchor)
        && masks_disjoint_bits(cert.num_nodes, cert.policy_mask, cert.shield_mask)
        && all_backward_closed(cert.num_nodes, cert.shield_mask, &cert.edges)
        && all_edges_bounded(cert.num_nodes, &cert.edges)
        && masks_subset_bits(cert.num_nodes, cert.policy_mask, cert.tainted_mask)
        && all_forward_closed(cert.num_nodes, cert.tainted_mask, &cert.edges)
        && masks_disjoint_bits(cert.num_nodes, cert.tainted_mask, cert.shield_mask)
}

/// Standalone-snapshot taint-path check for `WireNodeCertV2`: enforces bounded edges,
/// `policy_mask ⊆ tainted_mask`, forward closure of `tainted_mask`, disjointness of both
/// `policy_mask` and `tainted_mask` from `shield_mask`, and no direct edge from either
/// `policy_mask` or `tainted_mask` into `shield_mask`.
pub fn check_taint_path_v2(cert: &WireNodeCertV2) -> bool {
    cert.num_nodes <= 64
        && all_edges_bounded(cert.num_nodes, &cert.edges)
        && masks_subset_bits(cert.num_nodes, cert.policy_mask, cert.tainted_mask)
        && all_forward_closed(cert.num_nodes, cert.tainted_mask, &cert.edges)
        && masks_disjoint_bits(cert.num_nodes, cert.policy_mask, cert.shield_mask)
        && masks_disjoint_bits(cert.num_nodes, cert.tainted_mask, cert.shield_mask)
        && check_no_policy_to_shield_edge(
            cert.num_nodes,
            cert.policy_mask,
            cert.shield_mask,
            &cert.edges,
        )
        && check_no_policy_to_shield_edge(
            cert.num_nodes,
            cert.tainted_mask,
            cert.shield_mask,
            &cert.edges,
        )
}

/// Per-snapshot verification check mirroring `AuditGuard.checkSnapshotV2` relative to the
/// cumulative `taint_mask` (`(cert.shield_mask & taint_mask) == 0` checks all 64 bits,
/// matching `maskDisjointFromList`).
pub fn check_snapshot_v2(cert: &WireNodeCertV2, taint_mask: u64) -> bool {
    check_cut_mask_v2(cert) && (cert.shield_mask & taint_mask) == 0
}

/// Non-vacuous cumulative-taint dynamic trace checker mirroring
/// `AuditGuard.checkDynamicTraceCutV2From`. Rejects empty slices (`false`).
pub fn check_dynamic_trace_cut_v2_from(prev_taint: u64, certs: &[WireNodeCertV2]) -> bool {
    if certs.is_empty() {
        return false;
    }
    let mut taint = prev_taint;
    for i in 0..certs.len() {
        let c1 = &certs[i];
        if c1.num_nodes > 64 {
            return false;
        }
        let next_taint = next_taint_mask_v2(c1, taint);
        if !check_snapshot_v2(c1, next_taint) {
            return false;
        }
        if i + 1 < certs.len() {
            let c2 = &certs[i + 1];
            if c1.anchor != c2.anchor
                || c1.num_nodes > c2.num_nodes
                || !masks_subset_bits(c1.num_nodes, c1.policy_mask, c2.policy_mask)
                || !masks_subset_bits(c1.num_nodes, c1.tainted_mask, c2.tainted_mask)
            {
                return false;
            }
        }
        taint = next_taint;
    }
    true
}

/// Non-vacuous cumulative-taint dynamic trace checker mirroring
/// `AuditGuard.checkDynamicTraceCutV2`. Rejects empty traces (`false`).
pub fn check_dynamic_trace_cut_v2(certs: &[WireNodeCertV2]) -> bool {
    check_dynamic_trace_cut_v2_from(0, certs)
}
