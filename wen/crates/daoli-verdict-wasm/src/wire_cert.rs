//! Exact computable `WireNodeCert` **v1** predicates matching
//! `AuditGuard.WireNodeCert` (`formal/Dao/Alignment/Runtime/AuditGuard.lean:1013`):
//! `bitAt`, `masksDisjointBits`, `allBackwardClosed`, `checkCutMask`,
//! `checkNoPolicyToShieldEdge`, and `checkTaintPath`, bounded to `u64` (`num_nodes <= 64`).
//!
//! Scope & TCB note: this module mirrors `WireNodeCert` **v1** ONLY — it does NOT mirror
//! `WireNodeCertV2` (`formal/Dao/Alignment/Runtime/AuditGuard.lean:1714`) or
//! `Dao.Alignment.Runtime.CoupledAuditCut`. Rust-to-Lean refinement remains outside Lean's TCB.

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
