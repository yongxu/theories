//! Zero-WASI `wasm32-unknown-unknown` binary entry point for `Daoli-μCIC` micro-kernel.
//!
//! Exports strictly the 5-function buffer ABI (DESIGN.md §2 / §4):
//! - `memory` (exported linear memory)
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)
//!
//! Supported ops:
//! - `op == 1` (`OP_VERIFY_DCERT`):
//!   Input binary layout:
//!     `[max_steps: u32][max_branches: u32][max_traversals: u32][max_depth: u32]`
//!     `[expected_root_type_len: u32][expected_root_type_bytes: ...]` (encoded via dcert single-decl bundle or standalone term)
//!     `[expected_root_eff_stratum: u8][offer_count: u32][offers...][eff_var_count: u32][eff_vars...]`
//!     `[dcert_len: u32][dcert_bytes: ...]`
//!   Actually even simpler & self-describing:
//!     `op == 1`: Verify `"DCERT\x01"` with caller-supplied expected goal envelope:
//!       `[budget: 4 * u32][dcert_len: u32][dcert_bytes][goal_cert_len: u32][goal_cert_bytes]`
//!       where `goal_cert_bytes` is a `"DCERT\x01"` containing a `Def`/`Thm` whose `ty` & `declared_eff`
//!       define the caller's expected goal, OR `goal_cert_len == 0` is REJECTED (forces explicit root goal!).
//!   Output: UTF-8 JSON `{"ok":true,"root_id":...,"sha256":"...","steps":...}` or
//!           `{"ok":false,"code":"E-...","detail":"..."}`.
//! - `op == 2` (`OP_EXPORT_LEAN4`):
//!   Input: `[dcert_bytes]` (verifies full cert first, then exports `0`-axiom `Init`-only Lean 4 source!).
//!   Output: UTF-8 JSON `{"ok":true,"lean4":"...","sha256":"..."}` or `{"ok":false,"code":"..."}`.
//! - `op == 3` (`OP_SHA256`):
//!   Input: raw bytes. Output: 64-char lowercase hex SHA-256 string.
//! - `op == 4` (`OP_KERNEL_INFO`):
//!   Output: UTF-8 JSON metadata (`version`, `tcb`, `zero_wasi`).

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::{
    decode_dcert, export_env_to_lean4, verify_dcert, DeclInput, KernelBudget, KernelError, Sha256,
};

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const MAX_HEAP_BYTES: usize = 16 * 1024 * 1024; // 16 MiB hard cap
    const PAGE_SIZE: usize = 65_536;

    struct BumpArena {
        base: UnsafeCell<usize>,
        cursor: UnsafeCell<usize>,
        limit: UnsafeCell<usize>,
    }

    unsafe impl Sync for BumpArena {}

    #[global_allocator]
    static ALLOCATOR: BumpArena = BumpArena {
        base: UnsafeCell::new(0),
        cursor: UnsafeCell::new(0),
        limit: UnsafeCell::new(0),
    };

    impl BumpArena {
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
            *self.cursor.get() = *self.base.get();
        }
    }

    unsafe impl GlobalAlloc for BumpArena {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            self.ensure_init();
            let align = layout.align().max(8);
            let size = layout.size();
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

        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {
            // Request-scoped bump arena reclaimed atomically by `daoli_reset()`.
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

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn read_u32_le(data: &[u8], off: &mut usize) -> Result<u32, KernelError> {
    if *off + 4 > data.len() {
        return Err(KernelError::CertTruncated);
    }
    let v = u32::from_le_bytes([data[*off], data[*off + 1], data[*off + 2], data[*off + 3]]);
    *off += 4;
    Ok(v)
}

fn err_json(e: &KernelError) -> Vec<u8> {
    format!(
        "{{\"ok\":false,\"code\":\"{}\",\"detail\":\"{}\"}}",
        e.code(),
        json_escape(&format!("{:?}", e))
    )
    .into_bytes()
}

/// Core dispatch logic (also unit-testable natively).
pub fn invoke_bytes(op: u32, input: &[u8]) -> Vec<u8> {
    match op {
        1 => {
            let mut off = 0usize;
            let res = (|| -> Result<Vec<u8>, KernelError> {
                let max_steps = read_u32_le(input, &mut off)? as u64;
                let max_branches = read_u32_le(input, &mut off)? as u64;
                let max_traversals = read_u32_le(input, &mut off)? as u64;
                let max_depth = read_u32_le(input, &mut off)?;
                let dcert_len = read_u32_le(input, &mut off)? as usize;
                if off.checked_add(dcert_len).map_or(true, |e| e > input.len()) {
                    return Err(KernelError::CertTruncated);
                }
                let dcert_bytes = &input[off..off + dcert_len];
                off += dcert_len;
                let goal_len = read_u32_le(input, &mut off)? as usize;
                if goal_len == 0 || off.checked_add(goal_len).map_or(true, |e| e > input.len()) {
                    return Err(KernelError::CertRootGoalMismatch);
                }
                let goal_bytes = &input[off..off + goal_len];
                off += goal_len;
                if off != input.len() {
                    return Err(KernelError::CertTrailingBytes {
                        extra: input.len() - off,
                    });
                }

                let mut budget = KernelBudget::tight(
                    if max_steps == 0 { 200_000 } else { max_steps },
                    if max_branches == 0 { 4_096 } else { max_branches },
                    if max_traversals == 0 { 2_000_000 } else { max_traversals },
                    if max_depth == 0 { 1024 } else { max_depth },
                );

                // Decode expected goal bundle (caller-supplied goal spec).
                let (goal_bundle, _) = decode_dcert(goal_bytes, &mut budget)?;
                let goal_decl = goal_bundle
                    .decls
                    .iter()
                    .find(|d| match d {
                        DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => {
                            *id == goal_bundle.root_id
                        }
                        _ => false,
                    })
                    .ok_or(KernelError::CertRootGoalMismatch)?;
                let (expected_ty, expected_eff) = match goal_decl {
                    DeclInput::Def {
                        ty, declared_eff, ..
                    }
                    | DeclInput::Thm {
                        ty, declared_eff, ..
                    } => (ty, declared_eff),
                    _ => return Err(KernelError::CertRootGoalMismatch),
                };

                let (verified, _env) =
                    verify_dcert(dcert_bytes, expected_ty, expected_eff, &mut budget)?;
                Ok(format!(
                    "{{\"ok\":true,\"root_id\":{},\"sha256\":\"{}\",\"steps\":{},\"level_branches\":{},\"traversals\":{}}}",
                    verified.root_id,
                    hex_encode(&verified.sha256),
                    verified.steps_used,
                    budget.level_branches,
                    budget.traversals
                )
                .into_bytes())
            })();
            match res {
                Ok(bytes) => bytes,
                Err(e) => err_json(&e),
            }
        }
        2 => {
            let mut budget = KernelBudget::default();
            let res = (|| -> Result<Vec<u8>, KernelError> {
                let (bundle, sha) = decode_dcert(input, &mut budget)?;
                let mut env = daoli_kernel::Env::new();
                for decl in bundle.decls {
                    env.add_decl(decl, &mut budget)?;
                }
                let lean = export_env_to_lean4(&env, bundle.root_id)?;
                Ok(format!(
                    "{{\"ok\":true,\"root_id\":{},\"sha256\":\"{}\",\"lean4\":\"{}\"}}",
                    bundle.root_id,
                    hex_encode(&sha),
                    json_escape(&lean)
                )
                .into_bytes())
            })();
            match res {
                Ok(bytes) => bytes,
                Err(e) => err_json(&e),
            }
        }
        3 => hex_encode(&Sha256::digest(input)).into_bytes(),
        4 => b"{\"ok\":true,\"kernel\":\"daoli-ucic\",\"version\":1,\"zero_wasi\":true,\"tcb\":\"independent-non-self-hosted\"}"
            .to_vec(),
        _ => b"{\"ok\":false,\"code\":\"E-ABI-UNKNOWN-OP\"}".to_vec(),
    }
}

#[no_mangle]
pub extern "C" fn daoli_alloc(len: u32) -> u32 {
    let mut buf = Vec::<u8>::with_capacity(len as usize);
    let ptr = buf.as_mut_ptr();
    core::mem::forget(buf);
    ptr as u32
}

#[no_mangle]
pub extern "C" fn daoli_reset() {
    #[cfg(target_arch = "wasm32")]
    unsafe {
        wasm_alloc::reset_arena();
    }
}

#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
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
