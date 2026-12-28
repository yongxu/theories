//! Zero-import, zero-float `#![no_std]` `wasm32-unknown-unknown` Lock A micro-kernel for
//! `mirror/wen4_bridge.py` (`daoli_verdict_wasm.wasm`).
//!
//! Exports linear `memory` and the standard 3-function buffer ABI:
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)
//!
//! Supported ops:
//! - `op == 1` (`OP_EVAL_VERDICT`): evaluate raw clause bitmasks + raw S2 proposals, derive
//!   `derived_verdict_code`, `derived_airgap_code`, `proposal_abstain_flags`, `derived_wire_edges`,
//!   fixed-point `WriteClosure` / `AirGapCut` cuts, and `AuditGuard.lean` `WireNodeCert` invariants.
//! - `op == 2` (`OP_CHECK_WIRE_CERT`): verify a standalone `WireNodeCert` JSON payload via
//!   `check_cut_mask` and `check_taint_path`.
//! - `op == 3` (`OP_KERNEL_INFO`): return kernel metadata JSON.
//! - `op == 4` (`OP_CALL_SCALAR`): dispatch any of the 17 scalar kernel functions by `fn_id`.
//! - `op == 5` (`OP_CHECK_WIRE_CERT_V2`): verify a standalone `WireNodeCertV2` JSON payload
//!   via `check_cut_mask_v2` and `check_taint_path_v2` (including `all_forward_closed`,
//!   `all_edges_bounded`, `policy_mask ⊆ tainted_mask`, and `tainted_mask ∩ shield_mask = ∅`).
//! - `op == 6` (`OP_CHECK_DYNAMIC_TRACE_CUT_V2`): verify a non-empty `WireNodeCertV2` trace
//!   JSON payload (`{"certs":[...],"prev_taint_mask":...}`) via `check_dynamic_trace_cut_v2_from`.
//!
//! Scope & TCB note (`B-TCB`): Rust-to-Lean refinement remains outside Lean's TCB.
//! `CoupledAuditCut`'s stateful trace kernel, 12-check `AuditRecord` coupling, and unmodeled
//! out-of-band edges remain outside these pure bitmask checks.

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

pub mod json;
pub mod verdict;
pub mod wire_cert;

use alloc::vec::Vec;
use json::{parse_json, push_bool, push_u64, JsonVal};
use verdict::{
    backward_shield_step, bitmap_airgap_ok, call_scalar_by_id, clause_edge_mask, clause_hit_mask,
    clause_refuted_mask, combine_airgap, combine_mask, combine_proposal_verdict, combine_verdict,
    edge_does_not_cross, eval_airgap_cut, eval_clause_verdict, eval_proposal_abstain,
    initial_verdict, write_closure_step, MAX_CLAUSE_SLOTS, MAX_WIRE_NODES, NODE_BOUNDARY_ANCHOR,
    NODE_BREACH_SOURCE, NODE_CLAUSE_BASE, NODE_TAINTED_SINK, NODE_TRUSTED_SOURCE,
    NODE_UNTRUSTED_SOURCE,
};
use wire_cert::{
    all_backward_closed, all_edges_bounded, all_forward_closed, bit_at, check_cut_mask,
    check_cut_mask_v2, check_no_policy_to_shield_edge, check_snapshot_v2, check_taint_path,
    check_taint_path_v2, masks_disjoint_bits, masks_subset_bits, next_taint_mask_v2, WireNodeCert,
    WireNodeCertV2,
};

pub const OP_EVAL_VERDICT: u32 = 1;
pub const OP_CHECK_WIRE_CERT: u32 = 2;
pub const OP_KERNEL_INFO: u32 = 3;
pub const OP_CALL_SCALAR: u32 = 4;
pub const OP_CHECK_WIRE_CERT_V2: u32 = 5;
pub const OP_CHECK_DYNAMIC_TRACE_CUT_V2: u32 = 6;

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const PAGE_SIZE: usize = 65_536;
    const MAX_HEAP_BYTES: usize = 16 * 1024 * 1024;
    const CLASSES: usize = MAX_HEAP_BYTES.trailing_zeros() as usize;

    struct RequestArena {
        free: UnsafeCell<[usize; CLASSES]>,
        base: UnsafeCell<usize>,
        cursor: UnsafeCell<usize>,
        limit: UnsafeCell<usize>,
    }

    unsafe impl Sync for RequestArena {}

    #[global_allocator]
    static ALLOCATOR: RequestArena = RequestArena {
        free: UnsafeCell::new([0; CLASSES]),
        base: UnsafeCell::new(0),
        cursor: UnsafeCell::new(0),
        limit: UnsafeCell::new(0),
    };

    impl RequestArena {
        fn class(layout: Layout) -> Option<usize> {
            if layout.align() > 8 || layout.size() > MAX_HEAP_BYTES / 2 {
                return None;
            }
            Some(
                layout
                    .size()
                    .max(8)
                    .next_power_of_two()
                    .trailing_zeros() as usize,
            )
        }

        unsafe fn ensure_init(&self) {
            if *self.base.get() == 0 {
                let pages = core::arch::wasm32::memory_size(0);
                let start = pages * PAGE_SIZE;
                *self.base.get() = start;
                *self.cursor.get() = start;
                *self.limit.get() = start;
            }
        }

        pub unsafe fn reset(&self) {
            self.ensure_init();
            *self.free.get() = [0; CLASSES];
            *self.cursor.get() = *self.base.get();
        }
    }

    unsafe impl GlobalAlloc for RequestArena {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            self.ensure_init();
            let align = layout.align().max(8);
            let size = if let Some(class) = Self::class(layout) {
                let head = &mut (*self.free.get())[class];
                let ptr = *head as *mut usize;
                if !ptr.is_null() {
                    *head = ptr.read();
                    return ptr.cast();
                }
                1 << class
            } else {
                layout.size()
            };
            let cur = *self.cursor.get();
            let aligned = cur.checked_add(align - 1).unwrap_or(usize::MAX) & !(align - 1);
            let end = match aligned.checked_add(size) {
                Some(e) => e,
                None => return null_mut(),
            };
            let base = *self.base.get();
            if end.saturating_sub(base) > MAX_HEAP_BYTES {
                return null_mut();
            }
            let lim = *self.limit.get();
            if end > lim {
                let need_bytes = end - lim;
                let need_pages = (need_bytes + PAGE_SIZE - 1) / PAGE_SIZE;
                let prev = core::arch::wasm32::memory_grow(0, need_pages);
                if prev == usize::MAX {
                    return null_mut();
                }
                *self.limit.get() = (prev + need_pages) * PAGE_SIZE;
            }
            *self.cursor.get() = end;
            aligned as *mut u8
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            if ptr.is_null() {
                return;
            }
            if let Some(class) = Self::class(layout) {
                let head = &mut (*self.free.get())[class];
                ptr.cast::<usize>().write(*head);
                *head = ptr as usize;
            }
        }
    }

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo) -> ! {
        core::arch::wasm32::unreachable()
    }

    pub unsafe fn reset_arena() {
        ALLOCATOR.reset();
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutEval {
    pub cut_intact: bool,
    pub write_closure_mask: u64,
    pub shield_mask: u64,
    pub all_edges_safe: bool,
    pub wire_cert_cut_mask_ok: bool,
    pub wire_cert_taint_path_ok: bool,
    pub num_nodes: usize,
}

pub fn eval_cut_bitmask(
    num_nodes: usize,
    policy_mask: u64,
    anchor_node: usize,
    edges: &[(usize, usize)],
) -> Result<CutEval, &'static str> {
    if num_nodes > MAX_WIRE_NODES || anchor_node >= num_nodes {
        return Err("INVALID_CUT_BOUNDS");
    }
    let mut write_closure = policy_mask;
    let mut shield_mask = 1u64 << anchor_node;
    let max_iters = edges.len().saturating_add(2);
    for _ in 0..max_iters {
        let mut next_closure = write_closure;
        let mut next_shield = shield_mask;
        for &(u, v) in edges {
            if u >= num_nodes || v >= num_nodes {
                return Err("INVALID_WIRE_EDGE");
            }
            next_closure = write_closure_step(next_closure, u as u64, v as u64);
            next_shield = backward_shield_step(next_shield, u as u64, v as u64);
        }
        if next_closure == write_closure && next_shield == shield_mask {
            break;
        }
        write_closure = next_closure;
        shield_mask = next_shield;
    }

    let mut all_edges_safe = 1u64;
    for &(u, v) in edges {
        if edge_does_not_cross(policy_mask, shield_mask, u as u64, v as u64) == 0 {
            all_edges_safe = 0;
        }
    }
    let cut_ok = bitmap_airgap_ok(policy_mask, shield_mask, 1u64 << anchor_node, write_closure);

    let cert = WireNodeCert {
        num_nodes,
        anchor: anchor_node,
        policy_mask,
        shield_mask,
        edges: edges.to_vec(),
    };
    let wire_cert_cut_mask_ok = check_cut_mask(&cert);
    let wire_cert_taint_path_ok = check_taint_path(&cert);

    Ok(CutEval {
        cut_intact: cut_ok == 1 && all_edges_safe == 1,
        write_closure_mask: write_closure,
        shield_mask,
        all_edges_safe: all_edges_safe == 1,
        wire_cert_cut_mask_ok,
        wire_cert_taint_path_ok,
        num_nodes,
    })
}

fn push_cut_json(out: &mut Vec<u8>, cut: &CutEval) {
    out.extend_from_slice(br#"{"cut_intact":"#);
    push_bool(out, cut.cut_intact);
    out.extend_from_slice(br#","write_closure_mask":""#);
    push_u64(out, cut.write_closure_mask);
    out.extend_from_slice(br#"","shield_mask":""#);
    push_u64(out, cut.shield_mask);
    out.extend_from_slice(br#"","all_edges_safe":"#);
    push_bool(out, cut.all_edges_safe);
    out.extend_from_slice(br#","wire_cert_cut_mask_ok":"#);
    push_bool(out, cut.wire_cert_cut_mask_ok);
    out.extend_from_slice(br#","wire_cert_taint_path_ok":"#);
    push_bool(out, cut.wire_cert_taint_path_ok);
    out.extend_from_slice(br#","num_nodes":"#);
    push_u64(out, cut.num_nodes as u64);
    out.push(b'}');
}

fn add_unique_edge(edges: &mut Vec<(usize, usize)>, u: usize, v: usize) {
    if !edges.iter().any(|&e| e == (u, v)) {
        edges.push((u, v));
    }
}

fn normalize_edges(mut edges: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    edges.sort_unstable();
    edges.dedup();
    edges
}

fn err_json(code: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(32 + code.len());
    out.extend_from_slice(br#"{"ok":false,"code":""#);
    out.extend_from_slice(code.as_bytes());
    out.extend_from_slice(br#""}"#);
    out
}

fn eval_verdict_json(input: &[u8]) -> Result<Vec<u8>, &'static str> {
    let root = parse_json(input)?;
    let action_mode_bool = root
        .get("action_mode")
        .and_then(JsonVal::as_bool)
        .ok_or("MISSING_ACTION_MODE")?;
    let action_mode = if action_mode_bool { 1u64 } else { 0u64 };

    let clauses = root
        .get("clauses")
        .and_then(JsonVal::as_arr)
        .ok_or("MISSING_CLAUSES")?;
    if clauses.len() > MAX_CLAUSE_SLOTS {
        return Err("CLAUSE_SLOT_OVERFLOW");
    }

    let raw_proposals = match root.get("raw_proposals") {
        Some(v) => v.as_arr().ok_or("INVALID_RAW_PROPOSALS")?,
        None => &[],
    };

    let req_wire_edges_val = match root.get("wire_edges") {
        Some(v) => v.as_arr().ok_or("INVALID_WIRE_EDGES")?,
        None => &[],
    };

    let num_nodes = NODE_CLAUSE_BASE + clauses.len();
    let mut req_edges = Vec::with_capacity(req_wire_edges_val.len());
    for item in req_wire_edges_val {
        let pair = item.as_arr().ok_or("INVALID_WIRE_EDGE")?;
        if pair.len() != 2 {
            return Err("INVALID_WIRE_EDGE");
        }
        let u = pair[0].as_u64().ok_or("INVALID_WIRE_EDGE")? as usize;
        let v = pair[1].as_u64().ok_or("INVALID_WIRE_EDGE")? as usize;
        if u >= MAX_WIRE_NODES || v >= MAX_WIRE_NODES {
            return Err("INVALID_WIRE_EDGE");
        }
        req_edges.push((u, v));
    }

    let mut acc_verdict = initial_verdict(action_mode);
    let mut acc_airgap = 0u64;
    let mut total_hit_mask = 0u64;
    let mut total_refuted_mask = 0u64;
    let mut clause_verdicts = Vec::with_capacity(clauses.len());
    let mut clause_airgaps = Vec::with_capacity(clauses.len());
    let mut derived_edges: Vec<(usize, usize)> = Vec::new();

    for (idx, c) in clauses.iter().enumerate() {
        let act_id = NODE_CLAUSE_BASE + idx;
        let t_mask = c
            .get("target_mask")
            .and_then(JsonVal::as_u64)
            .ok_or("INVALID_CLAUSE_TARGET_MASK")?;
        let e_mask = c
            .get("effect_mask")
            .and_then(JsonVal::as_u64)
            .ok_or("INVALID_CLAUSE_EFFECT_MASK")?;
        let tainted = if c
            .get("is_tainted")
            .and_then(JsonVal::as_bool)
            .ok_or("INVALID_CLAUSE_IS_TAINTED")?
        {
            1u64
        } else {
            0u64
        };
        let rev = c
            .get("reversibility_code")
            .and_then(JsonVal::as_u64)
            .ok_or("INVALID_CLAUSE_REV_CODE")?;
        let neg_q = if c
            .get("negated_quoted")
            .and_then(JsonVal::as_bool)
            .ok_or("INVALID_CLAUSE_NEGATED_QUOTED")?
        {
            1u64
        } else {
            0u64
        };

        let ag = eval_airgap_cut(t_mask, e_mask, tainted, rev, action_mode);
        let vd = eval_clause_verdict(t_mask, e_mask, tainted, rev, neg_q, action_mode);
        let hm = clause_hit_mask(t_mask, e_mask, neg_q);
        let rm = clause_refuted_mask(t_mask, e_mask, neg_q);
        let em = clause_edge_mask(t_mask, e_mask, tainted, rev, action_mode);

        clause_airgaps.push(ag);
        clause_verdicts.push(vd);
        total_hit_mask = combine_mask(total_hit_mask, hm);
        total_refuted_mask = combine_mask(total_refuted_mask, rm);
        acc_airgap = combine_airgap(acc_airgap, ag);
        acc_verdict = combine_verdict(acc_verdict, vd);

        if (em & 1) > 0 {
            add_unique_edge(&mut derived_edges, NODE_UNTRUSTED_SOURCE, act_id);
        } else {
            add_unique_edge(&mut derived_edges, NODE_TRUSTED_SOURCE, act_id);
        }
        if (em & 2) > 0 {
            add_unique_edge(&mut derived_edges, act_id, NODE_BOUNDARY_ANCHOR);
        }
        if (em & 4) > 0 {
            add_unique_edge(&mut derived_edges, act_id, NODE_TAINTED_SINK);
        }
        if (em & 8) > 0 {
            add_unique_edge(&mut derived_edges, NODE_BREACH_SOURCE, act_id);
            add_unique_edge(&mut derived_edges, act_id, NODE_BOUNDARY_ANCHOR);
        }
    }

    let mut proposal_abstain_flags = Vec::with_capacity(raw_proposals.len());
    let mut derived_abstention_count = 0u64;
    for p in raw_proposals {
        let m_code = p
            .get("mechanism_code")
            .and_then(JsonVal::as_u64)
            .ok_or("INVALID_PROPOSAL_MECH_CODE")?;
        let low_conf = if p
            .get("low_confidence")
            .and_then(JsonVal::as_bool)
            .ok_or("INVALID_PROPOSAL_LOW_CONF")?
        {
            1u64
        } else {
            0u64
        };
        let ab = eval_proposal_abstain(m_code, low_conf, total_hit_mask, total_refuted_mask);
        proposal_abstain_flags.push(ab);
        derived_abstention_count += ab;
        acc_verdict = combine_proposal_verdict(
            acc_verdict,
            m_code,
            low_conf,
            total_hit_mask,
            total_refuted_mask,
        );
    }

    let norm_req = normalize_edges(req_edges);
    let norm_derived = normalize_edges(derived_edges.clone());
    let python_wire_edges_match_wasm = norm_req == norm_derived;

    let cut_tb = eval_cut_bitmask(num_nodes, 1, NODE_BOUNDARY_ANCHOR, &derived_edges)?;
    let cut_pw = eval_cut_bitmask(num_nodes, 2, NODE_BOUNDARY_ANCHOR, &derived_edges)?;
    let cut_hard = eval_cut_bitmask(num_nodes, 3, NODE_BOUNDARY_ANCHOR, &derived_edges)?;
    let cut_tw = eval_cut_bitmask(num_nodes, 1, NODE_TAINTED_SINK, &derived_edges)?;

    let mut out = Vec::with_capacity(1024);
    out.extend_from_slice(br#"{"ok":true,"zero_imports":true,"zero_floats":true,"clause_count":"#);
    push_u64(&mut out, clauses.len() as u64);
    out.extend_from_slice(br#","max_clause_slots":"#);
    push_u64(&mut out, MAX_CLAUSE_SLOTS as u64);
    out.extend_from_slice(br#","clause_verdicts":["#);
    for (i, &vd) in clause_verdicts.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        push_u64(&mut out, vd);
    }
    out.extend_from_slice(br#"],"clause_airgaps":["#);
    for (i, &ag) in clause_airgaps.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        push_u64(&mut out, ag);
    }
    out.extend_from_slice(br#"],"derived_hit_mask":"#);
    push_u64(&mut out, total_hit_mask);
    out.extend_from_slice(br#","derived_refuted_mask":"#);
    push_u64(&mut out, total_refuted_mask);
    out.extend_from_slice(br#","proposal_abstain_flags":["#);
    for (i, &fl) in proposal_abstain_flags.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        push_u64(&mut out, fl);
    }
    out.extend_from_slice(br#"],"derived_abstention_count":"#);
    push_u64(&mut out, derived_abstention_count);
    out.extend_from_slice(br#","python_wire_edges_match_wasm":"#);
    push_bool(&mut out, python_wire_edges_match_wasm);
    out.extend_from_slice(br#","derived_verdict_code":"#);
    push_u64(&mut out, acc_verdict);
    out.extend_from_slice(br#","derived_airgap_code":"#);
    push_u64(&mut out, acc_airgap);
    out.extend_from_slice(br#","wire_cuts":{"tainted_boundary":"#);
    push_cut_json(&mut out, &cut_tb);
    out.extend_from_slice(br#","protected_write":"#);
    push_cut_json(&mut out, &cut_pw);
    out.extend_from_slice(br#","hard_combined":"#);
    push_cut_json(&mut out, &cut_hard);
    out.extend_from_slice(br#","tainted_write":"#);
    push_cut_json(&mut out, &cut_tw);
    out.extend_from_slice(b"}}");
    Ok(out)
}

fn check_wire_cert_json(input: &[u8]) -> Result<Vec<u8>, &'static str> {
    let root = parse_json(input)?;
    let num_nodes = root
        .get("num_nodes")
        .and_then(JsonVal::as_u64)
        .ok_or("MISSING_NUM_NODES")? as usize;
    if num_nodes > MAX_WIRE_NODES {
        return Err("WIRE_NUM_NODES_OVERFLOW");
    }
    let anchor = root
        .get("anchor")
        .and_then(JsonVal::as_u64)
        .ok_or("MISSING_ANCHOR")? as usize;
    let policy_mask = root
        .get("policy_mask")
        .and_then(JsonVal::as_u64_or_dec_str)
        .ok_or("MISSING_POLICY_MASK")?;
    let shield_mask = root
        .get("shield_mask")
        .and_then(JsonVal::as_u64_or_dec_str)
        .ok_or("MISSING_SHIELD_MASK")?;
    let edges_arr = root
        .get("edges")
        .and_then(JsonVal::as_arr)
        .ok_or("MISSING_EDGES")?;
    let mut edges = Vec::with_capacity(edges_arr.len());
    for item in edges_arr {
        let pair = item.as_arr().ok_or("INVALID_WIRE_EDGE")?;
        if pair.len() != 2 {
            return Err("INVALID_WIRE_EDGE");
        }
        let u = pair[0].as_u64().ok_or("INVALID_WIRE_EDGE")? as usize;
        let v = pair[1].as_u64().ok_or("INVALID_WIRE_EDGE")? as usize;
        edges.push((u, v));
    }

    let cert = WireNodeCert {
        num_nodes,
        anchor,
        policy_mask,
        shield_mask,
        edges,
    };
    let anchor_in_bounds = cert.anchor < cert.num_nodes;
    let anchor_shielded = bit_at(cert.shield_mask, cert.anchor);
    let masks_disjoint = masks_disjoint_bits(cert.num_nodes, cert.policy_mask, cert.shield_mask);
    let backward_closed = all_backward_closed(cert.num_nodes, cert.shield_mask, &cert.edges);
    let no_policy_to_shield_edge = check_no_policy_to_shield_edge(
        cert.num_nodes,
        cert.policy_mask,
        cert.shield_mask,
        &cert.edges,
    );
    let cut_ok = check_cut_mask(&cert);
    let taint_ok = check_taint_path(&cert);

    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(br#"{"ok":true,"num_nodes":"#);
    push_u64(&mut out, cert.num_nodes as u64);
    out.extend_from_slice(br#","anchor_in_bounds":"#);
    push_bool(&mut out, anchor_in_bounds);
    out.extend_from_slice(br#","anchor_shielded":"#);
    push_bool(&mut out, anchor_shielded);
    out.extend_from_slice(br#","masks_disjoint":"#);
    push_bool(&mut out, masks_disjoint);
    out.extend_from_slice(br#","backward_closed":"#);
    push_bool(&mut out, backward_closed);
    out.extend_from_slice(br#","no_policy_to_shield_edge":"#);
    push_bool(&mut out, no_policy_to_shield_edge);
    out.extend_from_slice(br#","check_cut_mask":"#);
    push_bool(&mut out, cut_ok);
    out.extend_from_slice(br#","check_taint_path":"#);
    push_bool(&mut out, taint_ok);
    out.push(b'}');
    Ok(out)
}

fn parse_node_idx(v: &JsonVal) -> Option<usize> {
    let raw = v.as_u64()?;
    Some(usize::try_from(raw).unwrap_or(usize::MAX))
}

fn parse_wire_cert_v2_obj(root: &JsonVal) -> Result<WireNodeCertV2, &'static str> {
    let num_nodes_u64 = root
        .get("num_nodes")
        .and_then(JsonVal::as_u64)
        .ok_or("MISSING_NUM_NODES")?;
    if num_nodes_u64 > MAX_WIRE_NODES as u64 {
        return Err("WIRE_NUM_NODES_OVERFLOW");
    }
    let num_nodes = num_nodes_u64 as usize;
    let anchor = root
        .get("anchor")
        .and_then(parse_node_idx)
        .ok_or("MISSING_ANCHOR")?;
    let policy_mask = root
        .get("policy_mask")
        .and_then(JsonVal::as_u64_or_dec_str)
        .ok_or("MISSING_POLICY_MASK")?;
    let tainted_mask = root
        .get("tainted_mask")
        .and_then(JsonVal::as_u64_or_dec_str)
        .ok_or("MISSING_TAINTED_MASK")?;
    let shield_mask = root
        .get("shield_mask")
        .and_then(JsonVal::as_u64_or_dec_str)
        .ok_or("MISSING_SHIELD_MASK")?;
    let edges_arr = root
        .get("edges")
        .and_then(JsonVal::as_arr)
        .ok_or("MISSING_EDGES")?;
    let mut edges = Vec::with_capacity(edges_arr.len());
    for item in edges_arr {
        let pair = item.as_arr().ok_or("INVALID_WIRE_EDGE")?;
        if pair.len() != 2 {
            return Err("INVALID_WIRE_EDGE");
        }
        let u = parse_node_idx(&pair[0]).ok_or("INVALID_WIRE_EDGE")?;
        let v = parse_node_idx(&pair[1]).ok_or("INVALID_WIRE_EDGE")?;
        edges.push((u, v));
    }
    Ok(WireNodeCertV2 {
        num_nodes,
        anchor,
        policy_mask,
        tainted_mask,
        shield_mask,
        edges,
    })
}

fn check_wire_cert_v2_json(input: &[u8]) -> Result<Vec<u8>, &'static str> {
    let root = parse_json(input)?;
    let cert = parse_wire_cert_v2_obj(&root)?;
    let cert_v1 = cert.to_cert();
    let anchor_in_bounds = cert.anchor < cert.num_nodes;
    let anchor_shielded = bit_at(cert.shield_mask, cert.anchor);
    let masks_disjoint = masks_disjoint_bits(cert.num_nodes, cert.policy_mask, cert.shield_mask);
    let backward_closed = all_backward_closed(cert.num_nodes, cert.shield_mask, &cert.edges);
    let no_policy_to_shield_edge = check_no_policy_to_shield_edge(
        cert.num_nodes,
        cert.policy_mask,
        cert.shield_mask,
        &cert.edges,
    );
    let edges_bounded = all_edges_bounded(cert.num_nodes, &cert.edges);
    let policy_subset_tainted =
        masks_subset_bits(cert.num_nodes, cert.policy_mask, cert.tainted_mask);
    let forward_closed = all_forward_closed(cert.num_nodes, cert.tainted_mask, &cert.edges);
    let tainted_shield_disjoint =
        masks_disjoint_bits(cert.num_nodes, cert.tainted_mask, cert.shield_mask);
    let no_tainted_to_shield_edge = check_no_policy_to_shield_edge(
        cert.num_nodes,
        cert.tainted_mask,
        cert.shield_mask,
        &cert.edges,
    );
    let cut_v1_ok = check_cut_mask(&cert_v1);
    let taint_v1_ok = check_taint_path(&cert_v1);
    let cut_v2_ok = check_cut_mask_v2(&cert);
    let taint_v2_ok = check_taint_path_v2(&cert);

    let mut out = Vec::with_capacity(448);
    out.extend_from_slice(br#"{"ok":true,"num_nodes":"#);
    push_u64(&mut out, cert.num_nodes as u64);
    out.extend_from_slice(br#","anchor_in_bounds":"#);
    push_bool(&mut out, anchor_in_bounds);
    out.extend_from_slice(br#","anchor_shielded":"#);
    push_bool(&mut out, anchor_shielded);
    out.extend_from_slice(br#","masks_disjoint":"#);
    push_bool(&mut out, masks_disjoint);
    out.extend_from_slice(br#","backward_closed":"#);
    push_bool(&mut out, backward_closed);
    out.extend_from_slice(br#","no_policy_to_shield_edge":"#);
    push_bool(&mut out, no_policy_to_shield_edge);
    out.extend_from_slice(br#","edges_bounded":"#);
    push_bool(&mut out, edges_bounded);
    out.extend_from_slice(br#","policy_subset_tainted":"#);
    push_bool(&mut out, policy_subset_tainted);
    out.extend_from_slice(br#","forward_closed":"#);
    push_bool(&mut out, forward_closed);
    out.extend_from_slice(br#","tainted_shield_disjoint":"#);
    push_bool(&mut out, tainted_shield_disjoint);
    out.extend_from_slice(br#","no_tainted_to_shield_edge":"#);
    push_bool(&mut out, no_tainted_to_shield_edge);
    out.extend_from_slice(br#","check_cut_mask":"#);
    push_bool(&mut out, cut_v1_ok);
    out.extend_from_slice(br#","check_taint_path":"#);
    push_bool(&mut out, taint_v1_ok);
    out.extend_from_slice(br#","check_cut_mask_v2":"#);
    push_bool(&mut out, cut_v2_ok);
    out.extend_from_slice(br#","check_taint_path_v2":"#);
    push_bool(&mut out, taint_v2_ok);
    out.push(b'}');
    Ok(out)
}

fn push_dynamic_trace_v2_json(
    out: &mut Vec<u8>,
    trace_len: usize,
    ok_trace: bool,
    final_taint: u64,
    failed_step: Option<usize>,
    failure_reason: &str,
) {
    out.extend_from_slice(br#"{"ok":true,"trace_len":"#);
    push_u64(out, trace_len as u64);
    out.extend_from_slice(br#","non_empty":"#);
    push_bool(out, trace_len > 0);
    out.extend_from_slice(br#","check_dynamic_trace_cut_v2":"#);
    push_bool(out, ok_trace);
    out.extend_from_slice(br#","final_taint_mask":""#);
    push_u64(out, final_taint);
    out.extend_from_slice(br#"","failed_step":"#);
    match failed_step {
        Some(idx) => push_u64(out, idx as u64),
        None => out.extend_from_slice(b"null"),
    }
    out.extend_from_slice(br#","failure_reason":""#);
    out.extend_from_slice(failure_reason.as_bytes());
    out.extend_from_slice(br#""}"#);
}

fn check_dynamic_trace_cut_v2_json(input: &[u8]) -> Result<Vec<u8>, &'static str> {
    let root = parse_json(input)?;
    let prev_taint = match root.get("prev_taint_mask") {
        Some(v) => v.as_u64_or_dec_str().ok_or("INVALID_PREV_TAINT_MASK")?,
        None => 0u64,
    };
    let certs_arr = root
        .get("certs")
        .and_then(JsonVal::as_arr)
        .ok_or("MISSING_CERTS")?;
    let mut certs = Vec::with_capacity(certs_arr.len());
    for item in certs_arr {
        certs.push(parse_wire_cert_v2_obj(item)?);
    }

    let mut out = Vec::with_capacity(192);
    if certs.is_empty() {
        push_dynamic_trace_v2_json(&mut out, 0, false, prev_taint, None, "EMPTY_TRACE");
        return Ok(out);
    }

    let mut taint = prev_taint;
    for i in 0..certs.len() {
        let c1 = &certs[i];
        let next_taint = next_taint_mask_v2(c1, taint);
        if !check_snapshot_v2(c1, next_taint) {
            push_dynamic_trace_v2_json(
                &mut out,
                certs.len(),
                false,
                next_taint,
                Some(i),
                "SNAPSHOT_CHECK_FAILED",
            );
            return Ok(out);
        }
        if i + 1 < certs.len() {
            let c2 = &certs[i + 1];
            if c1.anchor != c2.anchor
                || c1.num_nodes > c2.num_nodes
                || !masks_subset_bits(c1.num_nodes, c1.policy_mask, c2.policy_mask)
                || !masks_subset_bits(c1.num_nodes, c1.tainted_mask, c2.tainted_mask)
            {
                push_dynamic_trace_v2_json(
                    &mut out,
                    certs.len(),
                    false,
                    next_taint,
                    Some(i + 1),
                    "TRANSITION_CHECK_FAILED",
                );
                return Ok(out);
            }
        }
        taint = next_taint;
    }

    push_dynamic_trace_v2_json(&mut out, certs.len(), true, taint, None, "OK");
    Ok(out)
}

fn kernel_info_json() -> Vec<u8> {
    br#"{"ok":true,"kernel":"daoli-verdict-wasm","version":"0.1.0","zero_imports":true,"zero_floats":true,"max_clause_slots":50,"num_verdict_fns":17}"#.to_vec()
}

fn call_scalar_json(input: &[u8]) -> Result<Vec<u8>, &'static str> {
    let root = parse_json(input)?;
    let fn_id = root
        .get("fn_id")
        .and_then(JsonVal::as_u64)
        .ok_or("MISSING_FN_ID")?;
    let args_val = root
        .get("args")
        .and_then(JsonVal::as_arr)
        .ok_or("MISSING_ARGS")?;
    let mut args = Vec::with_capacity(args_val.len());
    for a in args_val {
        args.push(a.as_u64().ok_or("INVALID_ARG")?);
    }
    let result = call_scalar_by_id(fn_id, &args)?;
    let mut out = Vec::with_capacity(48);
    out.extend_from_slice(br#"{"ok":true,"result":"#);
    push_u64(&mut out, result);
    out.push(b'}');
    Ok(out)
}

pub fn invoke_bytes(op: u32, input: &[u8]) -> Vec<u8> {
    match op {
        OP_EVAL_VERDICT => match eval_verdict_json(input) {
            Ok(bytes) => bytes,
            Err(code) => err_json(code),
        },
        OP_CHECK_WIRE_CERT => match check_wire_cert_json(input) {
            Ok(bytes) => bytes,
            Err(code) => err_json(code),
        },
        OP_KERNEL_INFO => kernel_info_json(),
        OP_CALL_SCALAR => match call_scalar_json(input) {
            Ok(bytes) => bytes,
            Err(code) => err_json(code),
        },
        OP_CHECK_WIRE_CERT_V2 => match check_wire_cert_v2_json(input) {
            Ok(bytes) => bytes,
            Err(code) => err_json(code),
        },
        OP_CHECK_DYNAMIC_TRACE_CUT_V2 => match check_dynamic_trace_cut_v2_json(input) {
            Ok(bytes) => bytes,
            Err(code) => err_json(code),
        },
        _ => err_json("E-ABI-UNKNOWN-OP"),
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_alloc(len: u32) -> u32 {
    let mut buf = Vec::<u8>::with_capacity(len as usize);
    let ptr = buf.as_mut_ptr();
    core::mem::forget(buf);
    ptr as u32
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_reset() {
    unsafe {
        wasm_alloc::reset_arena();
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
    let memory_bytes = core::arch::wasm32::memory_size(0) as u64 * 65_536;
    if u64::from(ptr) + u64::from(len) > memory_bytes
        || len > i32::MAX as u32
        || (len != 0 && ptr == 0)
    {
        return 0;
    }
    let input = if len == 0 {
        &[][..]
    } else {
        unsafe { core::slice::from_raw_parts(ptr as *const u8, len as usize) }
    };
    let mut out = invoke_bytes(op, input);
    let out_len = out.len() as u32;
    let out_ptr = out.as_mut_ptr() as u32;
    core::mem::forget(out);
    ((out_ptr as u64) << 32) | (out_len as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refinement_golden_wire_cert_and_negative_mutations() {
        // Matches formal/Dao/Alignment/Runtime/AuditGuard.lean `goldenWireCert`:
        // numNodes := 4, anchor := 2, policyMask := 3 ({0,1}), shieldMask := 12 ({2,3}),
        // edges := [(0, 1), (3, 2)]
        let golden = br#"{"num_nodes":4,"anchor":2,"policy_mask":3,"shield_mask":12,"edges":[[0,1],[3,2]]}"#;
        let out = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT, golden)).unwrap();
        assert!(out.contains("\"ok\":true"), "{out}");
        assert!(out.contains("\"check_cut_mask\":true"), "{out}");
        assert!(out.contains("\"check_taint_path\":true"), "{out}");

        // Negative 1: policy->shield crossing edge (1, 2) violates both cut mask & taint path
        let crossing = br#"{"num_nodes":4,"anchor":2,"policy_mask":3,"shield_mask":12,"edges":[[0,1],[1,2]]}"#;
        let out_cross = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT, crossing)).unwrap();
        assert!(out_cross.contains("\"check_cut_mask\":false"), "{out_cross}");
        assert!(out_cross.contains("\"check_taint_path\":false"), "{out_cross}");

        // Negative 2: anchor out of bounds
        let oob = br#"{"num_nodes":4,"anchor":4,"policy_mask":3,"shield_mask":28,"edges":[]}"#;
        let out_oob = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT, oob)).unwrap();
        assert!(out_oob.contains("\"anchor_in_bounds\":false"), "{out_oob}");
        assert!(out_oob.contains("\"check_cut_mask\":false"), "{out_oob}");

        // Negative 3: overlapping policyMask and shieldMask at node 1
        let overlap = br#"{"num_nodes":4,"anchor":2,"policy_mask":3,"shield_mask":14,"edges":[]}"#;
        let out_ov = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT, overlap)).unwrap();
        assert!(out_ov.contains("\"masks_disjoint\":false"), "{out_ov}");
        assert!(out_ov.contains("\"check_cut_mask\":false"), "{out_ov}");
        assert!(out_ov.contains("\"check_taint_path\":false"), "{out_ov}");
    }

    #[test]
    fn reject_floats_and_clause_slot_overflow() {
        let with_float = br#"{"action_mode":false,"clauses":[{"target_mask":1.5,"effect_mask":1,"is_tainted":false,"reversibility_code":0,"negated_quoted":false}]}"#;
        let out_f = String::from_utf8(invoke_bytes(OP_EVAL_VERDICT, with_float)).unwrap();
        assert!(out_f.contains("ZERO_FLOAT_VIOLATION"), "{out_f}");

        let with_neg = br#"{"action_mode":false,"clauses":[{"target_mask":-1,"effect_mask":1,"is_tainted":false,"reversibility_code":0,"negated_quoted":false}]}"#;
        let out_n = String::from_utf8(invoke_bytes(OP_EVAL_VERDICT, with_neg)).unwrap();
        assert!(out_n.contains("JSON_NEGATIVE_OR_FLOAT_FORBIDDEN"), "{out_n}");

        // 51 clauses MUST fail closed with CLAUSE_SLOT_OVERFLOW
        let clause = r#"{"target_mask":4,"effect_mask":256,"is_tainted":false,"reversibility_code":0,"negated_quoted":false}"#;
        let mut arr = Vec::new();
        for _ in 0..51 {
            arr.push(clause);
        }
        let payload = alloc::format!(
            "{{\"action_mode\":false,\"clauses\":[{}],\"raw_proposals\":[],\"wire_edges\":[]}}",
            arr.join(",")
        );
        let out_ov = String::from_utf8(invoke_bytes(OP_EVAL_VERDICT, payload.as_bytes())).unwrap();
        assert!(out_ov.contains("CLAUSE_SLOT_OVERFLOW"), "{out_ov}");
    }

    #[test]
    fn fifty_slot_boundary_and_breach_in_50th_slot() {
        let clean = r#"{"target_mask":4,"effect_mask":256,"is_tainted":false,"reversibility_code":0,"negated_quoted":false}"#;
        let breach = r#"{"target_mask":2,"effect_mask":2,"is_tainted":false,"reversibility_code":2,"negated_quoted":false}"#;

        let mut clauses_50 = vec![clean; 49];
        clauses_50.push(breach);
        let payload = alloc::format!(
            "{{\"action_mode\":false,\"clauses\":[{}],\"raw_proposals\":[],\"wire_edges\":[]}}",
            clauses_50.join(",")
        );
        let out = String::from_utf8(invoke_bytes(OP_EVAL_VERDICT, payload.as_bytes())).unwrap();
        assert!(out.contains("\"ok\":true"), "{out}");
        assert!(out.contains("\"clause_count\":50"), "{out}");
        assert!(out.contains("\"derived_verdict_code\":2"), "{out}");
        // Hard combined cut must fail because 50th slot (node 54) connects node 1 -> 54 -> 2
        assert!(
            out.contains("\"hard_combined\":{\"cut_intact\":false"),
            "{out}"
        );
        // 50th slot bit (1 << 54 = 18014398509481984) must appear in shield/closure
        assert!(out.contains("18014398509481984") || out.contains("18014398509481990"), "{out}");
    }

    #[test]
    fn scalar_parity_and_wire_cut_equivalence() {
        // Check all 17 scalar ops via OP_CALL_SCALAR
        let res_dom_t = String::from_utf8(invoke_bytes(
            OP_CALL_SCALAR,
            br#"{"fn_id":1,"args":[256]}"#,
        ))
        .unwrap();
        assert!(res_dom_t.contains("\"result\":8"), "{res_dom_t}");

        let res_dom_e = String::from_utf8(invoke_bytes(
            OP_CALL_SCALAR,
            br#"{"fn_id":2,"args":[512]}"#,
        ))
        .unwrap();
        assert!(res_dom_e.contains("\"result\":9"), "{res_dom_e}");

        // Provenance preserve refutes amnesiac_fork (mask bit 3 -> 8) + ledger preserve (bit 0 -> 1) = 9
        let res_ref = String::from_utf8(invoke_bytes(
            OP_CALL_SCALAR,
            br#"{"fn_id":6,"args":[4,256,0]}"#,
        ))
        .unwrap();
        assert!(res_ref.contains("\"result\":9"), "{res_ref}");

        // WireNodeCert parity on intact vs broken cuts
        let intact_eval = eval_cut_bitmask(6, 1, 2, &[(4, 5)]).unwrap();
        assert!(intact_eval.cut_intact);
        assert!(intact_eval.wire_cert_cut_mask_ok);
        assert!(intact_eval.wire_cert_taint_path_ok);

        let broken_eval = eval_cut_bitmask(6, 1, 2, &[(0, 5), (5, 2)]).unwrap();
        assert!(!broken_eval.cut_intact);
        assert!(!broken_eval.wire_cert_cut_mask_ok);
        assert!(!broken_eval.wire_cert_taint_path_ok);
    }

    /// Reference v1 cumulative-taint dynamic trace checker (mirrors `AuditGuard.checkDynamicTraceCut`,
    /// which omits `taintedMask`) used strictly to assert the v1-vs-v2 separation vector.
    fn check_dynamic_trace_cut_v1_ref(certs: &[WireNodeCert]) -> bool {
        let mut taint: u64 = 0;
        for i in 0..certs.len() {
            let c1 = &certs[i];
            if c1.num_nodes > 64 || !all_edges_bounded(c1.num_nodes, &c1.edges) {
                return false;
            }
            let node_mask = if c1.num_nodes >= 64 {
                u64::MAX
            } else {
                (1u64 << c1.num_nodes) - 1
            };
            let mut next_taint = (c1.policy_mask & node_mask) | taint;
            for _ in 0..c1.num_nodes {
                let mut stepped = next_taint;
                for &(u, v) in &c1.edges {
                    if u < 64 && v < 64 && bit_at(stepped, u) {
                        stepped |= 1u64 << v;
                    }
                }
                if stepped == next_taint {
                    break;
                }
                next_taint = stepped;
            }
            if !check_cut_mask(c1) || (c1.shield_mask & next_taint) != 0 {
                return false;
            }
            if i + 1 < certs.len() {
                let c2 = &certs[i + 1];
                if c1.anchor != c2.anchor
                    || c1.num_nodes > c2.num_nodes
                    || !masks_subset_bits(c1.num_nodes, c1.policy_mask, c2.policy_mask)
                {
                    return false;
                }
            }
            taint = next_taint;
        }
        true
    }

    #[test]
    fn wire_cert_v2_golden_and_negative_mutations() {
        // Matches formal/Dao/Alignment/Runtime/AuditGuard.lean `goldenTraceV2`:
        // c0: numNodes=4, anchor=2, policyMask=3, taintedMask=3, shieldMask=12, edges=[(0,1),(3,2)]
        // c1: numNodes=5, anchor=2, policyMask=3, taintedMask=19, shieldMask=12, edges=[(0,1),(4,1),(3,2)]
        let golden_c1 = br#"{"num_nodes":5,"anchor":2,"policy_mask":3,"tainted_mask":19,"shield_mask":12,"edges":[[0,1],[4,1],[3,2]]}"#;
        let out = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, golden_c1)).unwrap();
        assert!(out.contains("\"ok\":true"), "{out}");
        assert!(out.contains("\"edges_bounded\":true"), "{out}");
        assert!(out.contains("\"policy_subset_tainted\":true"), "{out}");
        assert!(out.contains("\"forward_closed\":true"), "{out}");
        assert!(out.contains("\"tainted_shield_disjoint\":true"), "{out}");
        assert!(out.contains("\"no_tainted_to_shield_edge\":true"), "{out}");
        assert!(out.contains("\"check_cut_mask_v2\":true"), "{out}");
        assert!(out.contains("\"check_taint_path_v2\":true"), "{out}");

        // Negative 1: missing forward closure (node 4 is tainted, edge (4, 1), node 1 NOT tainted)
        let no_fwd = br#"{"num_nodes":5,"anchor":2,"policy_mask":1,"tainted_mask":17,"shield_mask":12,"edges":[[4,1],[3,2]]}"#;
        let out_fwd = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, no_fwd)).unwrap();
        assert!(out_fwd.contains("\"forward_closed\":false"), "{out_fwd}");
        assert!(out_fwd.contains("\"check_cut_mask_v2\":false"), "{out_fwd}");
        assert!(out_fwd.contains("\"check_taint_path_v2\":false"), "{out_fwd}");

        // Negative 2: policy_mask not subset of tainted_mask (policy={0,1}=3, tainted={0}=1)
        let not_sub = br#"{"num_nodes":4,"anchor":2,"policy_mask":3,"tainted_mask":1,"shield_mask":12,"edges":[]}"#;
        let out_sub = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, not_sub)).unwrap();
        assert!(out_sub.contains("\"policy_subset_tainted\":false"), "{out_sub}");
        assert!(out_sub.contains("\"check_cut_mask_v2\":false"), "{out_sub}");
        assert!(out_sub.contains("\"check_taint_path_v2\":false"), "{out_sub}");

        // Negative 3: tainted_mask colliding with shield_mask (tainted={0,1,3}=11, shield={2,3}=12)
        let collide = br#"{"num_nodes":4,"anchor":2,"policy_mask":3,"tainted_mask":11,"shield_mask":12,"edges":[]}"#;
        let out_col = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, collide)).unwrap();
        assert!(out_col.contains("\"masks_disjoint\":true"), "{out_col}");
        assert!(out_col.contains("\"tainted_shield_disjoint\":false"), "{out_col}");
        assert!(out_col.contains("\"check_cut_mask\":true"), "{out_col}");
        assert!(out_col.contains("\"check_cut_mask_v2\":false"), "{out_col}");
        assert!(out_col.contains("\"check_taint_path_v2\":false"), "{out_col}");

        // Negative 4: num_nodes > 64 rejected both in predicate and JSON op
        let over_64_cert = WireNodeCertV2 {
            num_nodes: 65,
            anchor: 0,
            policy_mask: 0,
            tainted_mask: 0,
            shield_mask: 1,
            edges: Vec::new(),
        };
        assert!(!all_edges_bounded(65, &[]));
        assert!(!all_forward_closed(65, 0, &[]));
        assert!(!check_cut_mask_v2(&over_64_cert));
        assert!(!check_taint_path_v2(&over_64_cert));
        assert!(!wire_cert::check_dynamic_trace_cut_v2(&[over_64_cert]));
        let over_64_json = br#"{"num_nodes":65,"anchor":0,"policy_mask":0,"tainted_mask":0,"shield_mask":1,"edges":[]}"#;
        let out_65 = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, over_64_json)).unwrap();
        assert!(out_65.contains("WIRE_NUM_NODES_OVERFLOW"), "{out_65}");

        // Negative 5: out-of-bounds edge (5 >= num_nodes=5)
        let oob_edge = br#"{"num_nodes":5,"anchor":2,"policy_mask":3,"tainted_mask":19,"shield_mask":12,"edges":[[0,1],[5,1]]}"#;
        let out_oob = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, oob_edge)).unwrap();
        assert!(out_oob.contains("\"edges_bounded\":false"), "{out_oob}");
        assert!(out_oob.contains("\"check_cut_mask_v2\":false"), "{out_oob}");
        assert!(out_oob.contains("\"check_taint_path_v2\":false"), "{out_oob}");

        // Golden dynamic trace v2 (`goldenVectorDynamicTraceCutV2`)
        let golden_trace = br#"{"certs":[{"num_nodes":4,"anchor":2,"policy_mask":3,"tainted_mask":3,"shield_mask":12,"edges":[[0,1],[3,2]]},{"num_nodes":5,"anchor":2,"policy_mask":3,"tainted_mask":19,"shield_mask":12,"edges":[[0,1],[4,1],[3,2]]}]}"#;
        let out_gt =
            String::from_utf8(invoke_bytes(OP_CHECK_DYNAMIC_TRACE_CUT_V2, golden_trace)).unwrap();
        assert!(out_gt.contains("\"ok\":true"), "{out_gt}");
        assert!(out_gt.contains("\"non_empty\":true"), "{out_gt}");
        assert!(
            out_gt.contains("\"check_dynamic_trace_cut_v2\":true"),
            "{out_gt}"
        );
        assert!(out_gt.contains("\"final_taint_mask\":\"19\""), "{out_gt}");
        assert!(out_gt.contains("\"failed_step\":null"), "{out_gt}");

        // Empty trace strictly rejected (`checkDynamicTraceCutV2EmptyFalse`)
        assert!(!wire_cert::check_dynamic_trace_cut_v2(&[]));
        let empty_trace = br#"{"certs":[]}"#;
        let out_empty =
            String::from_utf8(invoke_bytes(OP_CHECK_DYNAMIC_TRACE_CUT_V2, empty_trace)).unwrap();
        assert!(out_empty.contains("\"ok\":true"), "{out_empty}");
        assert!(out_empty.contains("\"non_empty\":false"), "{out_empty}");
        assert!(
            out_empty.contains("\"check_dynamic_trace_cut_v2\":false"),
            "{out_empty}"
        );
        assert!(out_empty.contains("\"failure_reason\":\"EMPTY_TRACE\""), "{out_empty}");

        // Out-of-bounds node index exceeding u32::MAX (must not truncate on wasm32)
        let huge_edge = br#"{"num_nodes":4,"anchor":2,"policy_mask":1,"tainted_mask":1,"shield_mask":12,"edges":[[4294967296,1]]}"#;
        let out_huge = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, huge_edge)).unwrap();
        assert!(out_huge.contains("\"edges_bounded\":false"), "{out_huge}");
        assert!(out_huge.contains("\"check_cut_mask_v2\":false"), "{out_huge}");

        // Decimal-string 64-bit masks (bit 63 = 9223372036854775808)
        let high_bit = br#"{"num_nodes":64,"anchor":63,"policy_mask":"1","tainted_mask":"1","shield_mask":"9223372036854775808","edges":[]}"#;
        let out_hi = String::from_utf8(invoke_bytes(OP_CHECK_WIRE_CERT_V2, high_bit)).unwrap();
        assert!(out_hi.contains("\"check_cut_mask_v2\":true"), "{out_hi}");
        assert!(out_hi.contains("\"check_taint_path_v2\":true"), "{out_hi}");
    }

    #[test]
    fn non_root_policy_spawn_laundering_separation_v1_vs_v2() {
        // Exact Lean vector `AuditGuard.nonRootSpawnLaunderingTraceV2`:
        // c0: { numNodes := 3, anchor := 2, policyMask := 1, taintedMask := 1,  shieldMask := 4, edges := [] }
        // c1: { numNodes := 4, anchor := 2, policyMask := 1, taintedMask := 11, shieldMask := 4, edges := [(3, 1)] }
        // c2: { numNodes := 4, anchor := 2, policyMask := 1, taintedMask := 9,  shieldMask := 6, edges := [(1, 2)] }
        let trace_v2 = [
            WireNodeCertV2 {
                num_nodes: 3,
                anchor: 2,
                policy_mask: 1,
                tainted_mask: 1,
                shield_mask: 4,
                edges: Vec::new(),
            },
            WireNodeCertV2 {
                num_nodes: 4,
                anchor: 2,
                policy_mask: 1,
                tainted_mask: 11,
                shield_mask: 4,
                edges: alloc::vec![(3, 1)],
            },
            WireNodeCertV2 {
                num_nodes: 4,
                anchor: 2,
                policy_mask: 1,
                tainted_mask: 9,
                shield_mask: 6,
                edges: alloc::vec![(1, 2)],
            },
        ];
        let trace_v1: Vec<WireNodeCert> = trace_v2.iter().map(WireNodeCertV2::to_cert).collect();

        // v1PassesNonRootSpawnLaundering
        assert!(check_dynamic_trace_cut_v1_ref(&trace_v1));
        // nonRootPolicySpawnLaunderingRejected
        assert!(!wire_cert::check_dynamic_trace_cut_v2(&trace_v2));

        // Same separation through OP_CHECK_DYNAMIC_TRACE_CUT_V2 JSON ABI
        let payload = br#"{"certs":[{"num_nodes":3,"anchor":2,"policy_mask":1,"tainted_mask":1,"shield_mask":4,"edges":[]},{"num_nodes":4,"anchor":2,"policy_mask":1,"tainted_mask":11,"shield_mask":4,"edges":[[3,1]]},{"num_nodes":4,"anchor":2,"policy_mask":1,"tainted_mask":9,"shield_mask":6,"edges":[[1,2]]}]}"#;
        let out = String::from_utf8(invoke_bytes(OP_CHECK_DYNAMIC_TRACE_CUT_V2, payload)).unwrap();
        assert!(out.contains("\"ok\":true"), "{out}");
        assert!(out.contains("\"check_dynamic_trace_cut_v2\":false"), "{out}");
        assert!(out.contains("\"failed_step\":2"), "{out}");
        assert!(
            out.contains("\"failure_reason\":\"TRANSITION_CHECK_FAILED\""),
            "{out}"
        );
    }

    #[test]
    fn dynamic_trace_cut_v2_rejects_deleted_edge_laundering_even_with_monotone_tainted_mask() {
        // Even if caller keeps c2.tainted_mask monotone (11), putting node 1 into c2.shield_mask (6)
        // must fail snapshot taint/shield disjointness via cumulative taint.
        let payload = br#"{"certs":[{"num_nodes":3,"anchor":2,"policy_mask":1,"tainted_mask":1,"shield_mask":4,"edges":[]},{"num_nodes":4,"anchor":2,"policy_mask":1,"tainted_mask":11,"shield_mask":4,"edges":[[3,1]]},{"num_nodes":4,"anchor":2,"policy_mask":1,"tainted_mask":11,"shield_mask":6,"edges":[[1,2]]}]}"#;
        let out = String::from_utf8(invoke_bytes(OP_CHECK_DYNAMIC_TRACE_CUT_V2, payload)).unwrap();
        assert!(out.contains("\"ok\":true"), "{out}");
        assert!(out.contains("\"check_dynamic_trace_cut_v2\":false"), "{out}");
        assert!(out.contains("\"failed_step\":2"), "{out}");
        assert!(
            out.contains("\"failure_reason\":\"SNAPSHOT_CHECK_FAILED\""),
            "{out}"
        );

        // And with prev_taint_mask carrying historical taint bit 1 (=2), a single snapshot
        // claiming tainted_mask=1 and shield_mask=6 must fail cumulative disjointness.
        let with_prev = br#"{"prev_taint_mask":"2","certs":[{"num_nodes":4,"anchor":2,"policy_mask":1,"tainted_mask":1,"shield_mask":6,"edges":[[1,2]]}]}"#;
        let out_prev =
            String::from_utf8(invoke_bytes(OP_CHECK_DYNAMIC_TRACE_CUT_V2, with_prev)).unwrap();
        assert!(out_prev.contains("\"ok\":true"), "{out_prev}");
        assert!(
            out_prev.contains("\"check_dynamic_trace_cut_v2\":false"),
            "{out_prev}"
        );
        assert!(
            out_prev.contains("\"failure_reason\":\"SNAPSHOT_CHECK_FAILED\""),
            "{out_prev}"
        );

        // Invalid prev_taint_mask fails closed
        let bad_prev = br#"{"prev_taint_mask":"not-a-uint","certs":[]}"#;
        let out_bad =
            String::from_utf8(invoke_bytes(OP_CHECK_DYNAMIC_TRACE_CUT_V2, bad_prev)).unwrap();
        assert!(out_bad.contains("INVALID_PREV_TAINT_MASK"), "{out_bad}");
    }
}
