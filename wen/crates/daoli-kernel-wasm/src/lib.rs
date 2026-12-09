//! Zero-WASI `wasm32-unknown-unknown` binary entry point for `Daoli-μCIC` micro-kernel.
//!
//! Exports linear `memory` and three functions:
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)
//!
//! Supported ops:
//! - `op == 1` (`OP_VERIFY_DCERT`):
//!   Input: `[budget: 4 * u32][dcert_len: u32][dcert_bytes][goal_len: u32][goal_bytes]`.
//!   Integers are little-endian. Budget fields are steps, branches, traversals, and depth.
//!   The required second DCERT carries the expected root's type and declared effect.
//!   Output: UTF-8 JSON `{"ok":true,"root_id":...,"sha256":"...","stratum":"...","steps":...}` or
//!           `{"ok":false,"code":"E-...","detail":"..."}`.
//! - `op == 2` (`OP_EXPORT_LEAN4`):
//!   Input: `[dcert_bytes]` (verifies full cert first, enforces FW2 clean-S1 gate, then exports `0`-axiom `Init`-only Lean 4 source!).
//!   Output: UTF-8 JSON `{"ok":true,"lean4":"...","sha256":"..."}` or `{"ok":false,"code":"..."}`.
//! - `op == 3` (`OP_SHA256`):
//!   Input: raw bytes. Output: 64-char lowercase hex SHA-256 string.
//! - `op == 4` (`OP_KERNEL_INFO`):
//!   Output: UTF-8 JSON metadata (`version`, `tcb`, `zero_wasi`, `max_heap_bytes`, `ceilings`, `defaults`).
//! - `op == 5` (`OP_VERIFY_DCERT_BUDGETED`):
//!   Input: `[budget: 5 * u32][dcert_len: u32][dcert_bytes][goal_len: u32][goal_bytes]`.
//!   5th budget field is `max_alloc_bytes` (0 = default, clamped to `MAX_HEAP_BYTES - input_len`).
//! - `op == 6` (`OP_EXPORT_LEAN4_BUDGETED`):
//!   Input: `[budget: 5 * u32][dcert_len: u32][dcert_bytes]`.

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::decimal::push_decimal;
use daoli_kernel::lean_export::export_env_to_lean4_with_budget;
use daoli_kernel::{
    decode_dcert, verify_dcert_against_goal_bundle, KernelBudget, KernelError, Sha256,
};

pub const MAX_HEAP_BYTES: usize = 128 * 1024 * 1024; // 128 MiB hard cap
pub const ARENA_RESERVE_BYTES: usize = 1024 * 1024; // 1 MiB unwind / error JSON reserve

pub const DEFAULT_MAX_STEPS: u64 = 200_000;
pub const DEFAULT_MAX_LEVEL_BRANCHES: u64 = 4_096;
pub const DEFAULT_MAX_TRAVERSALS: u64 = 2_000_000;
pub const DEFAULT_MAX_DEPTH: u32 = 1_024;
pub const DEFAULT_MAX_ALLOC_BYTES: u64 = 32 * 1024 * 1024;

pub const CEILING_MAX_STEPS: u64 = 200_000_000;
pub const CEILING_MAX_LEVEL_BRANCHES: u64 = 16_777_216;
pub const CEILING_MAX_TRAVERSALS: u64 = 2_000_000_000;
pub const CEILING_MAX_DEPTH: u32 = 2_048;
pub const CEILING_MAX_ALLOC_BYTES: u64 = 1024 * 1024 * 1024; // 1 GiB cumulative work-meter cap

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    use super::{ARENA_RESERVE_BYTES, MAX_HEAP_BYTES};
    const PAGE_SIZE: usize = 65_536;

    // Single-threaded ABI: every call starts with a reset. Common alignments
    // reuse power-of-two blocks within that request, including their padding.
    // The first word of each free block links to the next block of that size.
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
            Some(layout.size().max(8).next_power_of_two().trailing_zeros() as usize)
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
            let aligned = (cur.checked_add(align - 1).unwrap_or(usize::MAX)) & !(align - 1);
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

    pub fn arena_used_bytes() -> usize {
        unsafe {
            ALLOCATOR.ensure_init();
            (*ALLOCATOR.cursor.get()).saturating_sub(*ALLOCATOR.base.get())
        }
    }

    pub fn arena_headroom_bytes() -> u64 {
        let used = arena_used_bytes();
        // Power-of-two size classes up to MAX_HEAP_BYTES/2 may round a request up by <2x.
        MAX_HEAP_BYTES
            .saturating_sub(used)
            .saturating_sub(ARENA_RESERVE_BYTES) as u64
            / 2
    }
}

#[cfg(target_arch = "wasm32")]
fn current_arena_used() -> usize {
    wasm_alloc::arena_used_bytes()
}

#[cfg(not(target_arch = "wasm32"))]
fn current_arena_used() -> usize {
    0
}

#[cfg(target_arch = "wasm32")]
fn attach_probe(budget: &mut KernelBudget) {
    budget.alloc_probe = Some(wasm_alloc::arena_headroom_bytes);
}

#[cfg(not(target_arch = "wasm32"))]
fn attach_probe(_budget: &mut KernelBudget) {}

const HEX: &[u8; 16] = b"0123456789abcdef";

fn push_hex(s: &mut String, bytes: &[u8]) {
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
}

fn json_escaped_len(s: &str) -> Option<usize> {
    let mut len: usize = 0;
    for b in s.bytes() {
        let step = match b {
            b'"' | b'\\' | b'\n' | b'\r' | b'\t' => 2,
            0..32 => 6,
            _ => 1,
        };
        len = len.checked_add(step)?;
    }
    Some(len)
}

fn push_json_escaped(out: &mut Vec<u8>, s: &str) {
    for b in s.bytes() {
        match b {
            b'"' => out.extend_from_slice(br#"\""#),
            b'\\' => out.extend_from_slice(br"\\"),
            b'\n' => out.extend_from_slice(br"\n"),
            b'\r' => out.extend_from_slice(br"\r"),
            b'\t' => out.extend_from_slice(br"\t"),
            0..32 => {
                out.extend_from_slice(br"\u00");
                out.push(HEX[(b >> 4) as usize]);
                out.push(HEX[(b & 15) as usize]);
            }
            _ => out.push(b),
        }
    }
}

fn read_u32_le(data: &mut &[u8]) -> Result<u32, KernelError> {
    let (word, rest) = data.split_first_chunk::<4>().ok_or(KernelError::CertTruncated)?;
    *data = rest;
    Ok(u32::from_le_bytes(*word))
}

fn err_json(e: &KernelError) -> Vec<u8> {
    let mut out = String::from("{\"ok\":false,\"code\":\"");
    out.push_str(e.code());
    out.push_str("\",\"detail\":\"");
    e.push_detail(&mut out);
    out.push_str("\"}");
    out.into_bytes()
}

fn success(root_id: u32, sha: &[u8; 32]) -> String {
    let mut out = String::from("{\"ok\":true,\"root_id\":");
    push_decimal(&mut out, root_id.into());
    out.push_str(",\"sha256\":\"");
    push_hex(&mut out, sha);
    out.push('"');
    out
}

fn build_budget(
    max_steps: u64,
    max_branches: u64,
    max_traversals: u64,
    max_depth: u32,
    max_alloc: u64,
) -> KernelBudget {
    let mut budget = KernelBudget::tight(
        if max_steps == 0 {
            DEFAULT_MAX_STEPS
        } else {
            max_steps.min(CEILING_MAX_STEPS)
        },
        if max_branches == 0 {
            DEFAULT_MAX_LEVEL_BRANCHES
        } else {
            max_branches.min(CEILING_MAX_LEVEL_BRANCHES)
        },
        if max_traversals == 0 {
            DEFAULT_MAX_TRAVERSALS
        } else {
            max_traversals.min(CEILING_MAX_TRAVERSALS)
        },
        if max_depth == 0 {
            DEFAULT_MAX_DEPTH
        } else {
            max_depth.min(CEILING_MAX_DEPTH)
        },
    );
    budget.max_alloc_bytes = if max_alloc == 0 {
        DEFAULT_MAX_ALLOC_BYTES
    } else {
        max_alloc.min(CEILING_MAX_ALLOC_BYTES)
    };
    attach_probe(&mut budget);
    budget
}

fn verify_framed(input: &[u8], with_alloc_field: bool) -> Result<Vec<u8>, KernelError> {
    let mut data = input;
    let max_steps = read_u32_le(&mut data)? as u64;
    let max_branches = read_u32_le(&mut data)? as u64;
    let max_traversals = read_u32_le(&mut data)? as u64;
    let max_depth = read_u32_le(&mut data)?;
    let max_alloc = if with_alloc_field {
        read_u32_le(&mut data)? as u64
    } else {
        0
    };
    let dcert_len = read_u32_le(&mut data)? as usize;
    let (dcert_bytes, rest) = data
        .split_at_checked(dcert_len)
        .ok_or(KernelError::CertTruncated)?;
    data = rest;
    let goal_len = read_u32_le(&mut data)? as usize;
    if goal_len == 0 {
        return Err(KernelError::CertRootGoalMismatch);
    }
    let (goal_bytes, trailing) = data
        .split_at_checked(goal_len)
        .ok_or(KernelError::CertRootGoalMismatch)?;
    if !trailing.is_empty() {
        return Err(KernelError::CertTrailingBytes {
            extra: trailing.len(),
        });
    }

    let mut budget = build_budget(
        max_steps,
        max_branches,
        max_traversals,
        max_depth,
        max_alloc,
    );
    let (verified, _) = verify_dcert_against_goal_bundle(dcert_bytes, goal_bytes, &mut budget)?;
    let mut out = success(verified.root_id, &verified.sha256);
    out.push_str(",\"stratum\":\"");
    out.push_str(verified.root_eff.stratum.as_str());
    out.push_str("\",\"steps\":");
    push_decimal(&mut out, verified.steps_used);
    out.push_str(",\"level_branches\":");
    push_decimal(&mut out, budget.level_branches);
    out.push_str(",\"traversals\":");
    push_decimal(&mut out, budget.traversals);
    out.push_str(",\"alloc_bytes\":");
    push_decimal(&mut out, budget.alloc_bytes);
    out.push_str(",\"arena_used\":");
    push_decimal(&mut out, current_arena_used() as u64);
    out.push('}');
    Ok(out.into_bytes())
}

fn export_dcert(
    dcert_bytes: &[u8],
    budget: &mut KernelBudget,
    include_metrics: bool,
) -> Result<Vec<u8>, KernelError> {
    let (bundle, sha) = decode_dcert(dcert_bytes, budget)?;
    let mut env = daoli_kernel::Env::new();
    for decl in bundle.decls {
        env.add_decl(decl, budget)?;
    }
    let lean = export_env_to_lean4_with_budget(&env, bundle.root_id, budget)?;
    let mut out = success(bundle.root_id, &sha);
    if include_metrics {
        out.push_str(",\"stratum\":\"S1\",\"steps\":");
        push_decimal(&mut out, budget.steps);
        out.push_str(",\"level_branches\":");
        push_decimal(&mut out, budget.level_branches);
        out.push_str(",\"traversals\":");
        push_decimal(&mut out, budget.traversals);
        out.push_str(",\"alloc_bytes\":");
        push_decimal(&mut out, budget.alloc_bytes);
        out.push_str(",\"arena_used\":");
        push_decimal(&mut out, current_arena_used() as u64);
    }
    out.push_str(",\"lean4\":\"");
    let escaped_len = json_escaped_len(&lean).ok_or(KernelError::LimitMemoryBudget)?;
    let needed = out
        .len()
        .checked_add(escaped_len)
        .and_then(|n| n.checked_add(2))
        .ok_or(KernelError::LimitMemoryBudget)?;
    let mut bytes = out.into_bytes();
    if needed > bytes.capacity() {
        let alloc_sz = if needed <= MAX_HEAP_BYTES / 2 {
            needed.checked_next_power_of_two().unwrap_or(needed)
        } else {
            needed
        };
        budget.charge_alloc(alloc_sz as u64)?;
        bytes.reserve_exact(needed - bytes.len());
    }
    push_json_escaped(&mut bytes, &lean);
    bytes.extend_from_slice(b"\"}");
    Ok(bytes)
}

/// Core dispatch logic (also unit-testable natively).
pub fn invoke_bytes(op: u32, input: &[u8]) -> Vec<u8> {
    match op {
        1 => match verify_framed(input, false) {
            Ok(bytes) => bytes,
            Err(e) => err_json(&e),
        },
        2 => {
            // Export checks the full environment and traverses it again to print it.
            let mut budget = build_budget(0, 0, 0, 0, 0);
            match export_dcert(input, &mut budget, false) {
                Ok(bytes) => bytes,
                Err(e) => err_json(&e),
            }
        }
        3 => {
            let mut out = String::with_capacity(64);
            push_hex(&mut out, &Sha256::digest(input));
            out.into_bytes()
        }
        4 => {
            let mut out = String::from(
                "{\"ok\":true,\"kernel\":\"daoli-ucic\",\"version\":1,\"zero_wasi\":true,\"tcb\":\"independent-non-self-hosted\",\"max_heap_bytes\":",
            );
            push_decimal(&mut out, MAX_HEAP_BYTES as u64);
            out.push_str(",\"ceilings\":{\"max_steps\":");
            push_decimal(&mut out, CEILING_MAX_STEPS);
            out.push_str(",\"max_level_branches\":");
            push_decimal(&mut out, CEILING_MAX_LEVEL_BRANCHES);
            out.push_str(",\"max_traversals\":");
            push_decimal(&mut out, CEILING_MAX_TRAVERSALS);
            out.push_str(",\"max_depth\":");
            push_decimal(&mut out, CEILING_MAX_DEPTH as u64);
            out.push_str(",\"max_alloc_bytes\":");
            push_decimal(&mut out, CEILING_MAX_ALLOC_BYTES);
            out.push_str("},\"defaults\":{\"max_steps\":");
            push_decimal(&mut out, DEFAULT_MAX_STEPS);
            out.push_str(",\"max_level_branches\":");
            push_decimal(&mut out, DEFAULT_MAX_LEVEL_BRANCHES);
            out.push_str(",\"max_traversals\":");
            push_decimal(&mut out, DEFAULT_MAX_TRAVERSALS);
            out.push_str(",\"max_depth\":");
            push_decimal(&mut out, DEFAULT_MAX_DEPTH as u64);
            out.push_str(",\"max_alloc_bytes\":");
            push_decimal(&mut out, DEFAULT_MAX_ALLOC_BYTES);
            out.push_str("}}");
            out.into_bytes()
        }
        5 => match verify_framed(input, true) {
            Ok(bytes) => bytes,
            Err(e) => err_json(&e),
        },
        6 => {
            let mut data = input;
            let res = (|| -> Result<Vec<u8>, KernelError> {
                let max_steps = read_u32_le(&mut data)? as u64;
                let max_branches = read_u32_le(&mut data)? as u64;
                let max_traversals = read_u32_le(&mut data)? as u64;
                let max_depth = read_u32_le(&mut data)?;
                let max_alloc = read_u32_le(&mut data)? as u64;
                let dcert_len = read_u32_le(&mut data)? as usize;
                let (dcert_bytes, trailing) = data
                    .split_at_checked(dcert_len)
                    .ok_or(KernelError::CertTruncated)?;
                if !trailing.is_empty() {
                    return Err(KernelError::CertTrailingBytes {
                        extra: trailing.len(),
                    });
                }
                let mut budget = build_budget(
                    max_steps,
                    max_branches,
                    max_traversals,
                    max_depth,
                    max_alloc,
                );
                export_dcert(dcert_bytes, &mut budget, true)
            })();
            match res {
                Ok(bytes) => bytes,
                Err(e) => err_json(&e),
            }
        }
        _ => b"{\"ok\":false,\"code\":\"E-ABI-UNKNOWN-OP\"}".to_vec(),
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
    #[cfg(target_arch = "wasm32")]
    unsafe {
        wasm_alloc::reset_arena();
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
    let memory_bytes = core::arch::wasm32::memory_size(0) as u64 * 65_536;
    if u64::from(ptr) + u64::from(len) > memory_bytes || len > i32::MAX as u32 || (len != 0 && ptr == 0) {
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
    extern crate std;

    use super::*;
    use alloc::vec;
    use daoli_kernel::{
        encode_dcert, CertBundle, DeclInput, RoleSlot, Stratum, TaintEffect, Term, Totality,
    };

    fn make_cert(stratum: Stratum, offers: &[u32], eff_params: u32) -> Vec<u8> {
        let declared_eff = match stratum {
            Stratum::S1 => TaintEffect::clean_s1(),
            Stratum::S2 => TaintEffect::s2(offers.iter().copied().collect()),
            Stratum::S3 => TaintEffect::s3(offers.iter().copied().collect()),
            Stratum::U => TaintEffect::reading_u(),
        };
        let bundle = CertBundle {
            root_id: 1,
            decls: vec![DeclInput::Def {
                id: 1,
                name: "d".into(),
                level_params: 0,
                eff_params,
                declared_eff,
                totality: Totality::Total,
                ty: Term::pi_clean(RoleSlot::Domain, Term::prop(), Term::prop()),
                val: Term::lam_clean(RoleSlot::Domain, Term::prop(), Term::var(0)),
                transparent: false,
                level_constraints: vec![],
            }],
        };
        encode_dcert(&bundle, &mut KernelBudget::default()).unwrap()
    }

    #[test]
    fn op1_op4_op5_op6_and_fw2_export_gate() {
        let info = String::from_utf8(invoke_bytes(4, &[])).unwrap();
        assert!(info.contains("\"max_heap_bytes\":134217728"));
        assert!(info.contains("\"ceilings\":{"));
        assert!(info.contains("\"max_steps\":200000000"));

        let s1 = make_cert(Stratum::S1, &[], 0);
        let mut frame1 = Vec::new();
        frame1.extend_from_slice(&[0u8; 16]);
        frame1.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame1.extend_from_slice(&s1);
        frame1.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame1.extend_from_slice(&s1);
        let res1 = String::from_utf8(invoke_bytes(1, &frame1)).unwrap();
        assert!(res1.contains("\"ok\":true"), "{res1}");
        assert!(res1.contains("\"stratum\":\"S1\""), "{res1}");

        // op 5 with 5-word header (including max_alloc_bytes)
        let mut frame5 = Vec::new();
        for w in [0u32, 0, 0, 0, 64 * 1024 * 1024] {
            frame5.extend_from_slice(&w.to_le_bytes());
        }
        frame5.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame5.extend_from_slice(&s1);
        frame5.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame5.extend_from_slice(&s1);
        let res5 = String::from_utf8(invoke_bytes(5, &frame5)).unwrap();
        assert!(res5.contains("\"ok\":true"), "{res5}");
        assert!(res5.contains("\"stratum\":\"S1\""), "{res5}");

        // op 5 with tiny max_alloc_bytes triggers E-LIMIT:MEMORY_BUDGET
        let mut frame5_tiny = Vec::new();
        for w in [0u32, 0, 0, 0, 16] {
            frame5_tiny.extend_from_slice(&w.to_le_bytes());
        }
        frame5_tiny.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame5_tiny.extend_from_slice(&s1);
        frame5_tiny.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame5_tiny.extend_from_slice(&s1);
        let res5_tiny = String::from_utf8(invoke_bytes(5, &frame5_tiny)).unwrap();
        assert!(res5_tiny.contains("E-LIMIT:MEMORY_BUDGET"), "{res5_tiny}");

        // op 2 and op 6 reject S2 and S3
        let s2 = make_cert(Stratum::S2, &[7], 0);
        let s3 = make_cert(Stratum::S3, &[9], 0);
        assert!(String::from_utf8(invoke_bytes(2, &s2))
            .unwrap()
            .contains("E-FW2-TAINT-DROP"));
        assert!(String::from_utf8(invoke_bytes(2, &s3))
            .unwrap()
            .contains("E-FW2-OFFER-LEAN-ANCHOR"));

        let mut frame6_ok = Vec::new();
        frame6_ok.extend_from_slice(&[0u8; 20]);
        frame6_ok.extend_from_slice(&(s1.len() as u32).to_le_bytes());
        frame6_ok.extend_from_slice(&s1);
        let res6_ok = String::from_utf8(invoke_bytes(6, &frame6_ok)).unwrap();
        assert!(res6_ok.contains("\"ok\":true"), "{res6_ok}");
        assert!(res6_ok.contains("#print axioms d"), "{res6_ok}");

        let mut frame6_s3 = Vec::new();
        frame6_s3.extend_from_slice(&[0u8; 20]);
        frame6_s3.extend_from_slice(&(s3.len() as u32).to_le_bytes());
        frame6_s3.extend_from_slice(&s3);
        let res6_s3 = String::from_utf8(invoke_bytes(6, &frame6_s3)).unwrap();
        assert!(res6_s3.contains("E-FW2-OFFER-LEAN-ANCHOR"), "{res6_s3}");
    }
}
