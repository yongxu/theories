//! Zero-WASI, zero-float `wasm32-unknown-unknown` wrapper for `daoli-smt`.
//!
//! Buffer ABI: exports `memory`, `daoli_alloc(len: u32) -> u32`, `daoli_reset()`,
//! `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (high 32 = out_ptr, low 32 = out_len).
//!
//! Ops:
//! - `op == 1`: Unbounded-carrier PRC3 Situationality & Turn-Seam Audit
//! - `op == 2`: Direct `QF_LRA + Bool/CDCL(T) + EUF` Solver
//! - `op == 3`: Solver Info
//! - `op == 4`: Untrusted SitOp `OracleHint` generator (`wenli-sitop-oracle-hint-v1`)
//! - `op == 5`: Independent Farkas & `DCERT\x01` verifier (rejects 1-bit tamper)

#![cfg_attr(target_arch = "wasm32", no_std)]
extern crate alloc;

use alloc::vec::Vec;
use daoli_core::json::{self, Value as V};

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const PAGE: usize = 65_536;
    const MAX_HEAP: usize = 64 * 1024 * 1024;
    const HEADER: usize = 16;

    // Single-threaded wasm instance. All unsafe operations are confined here.
    struct Arena {
        base: UnsafeCell<usize>,
        cursor: UnsafeCell<usize>,
        limit: UnsafeCell<usize>,
        free: UnsafeCell<[usize; 32]>,
    }

    unsafe impl Sync for Arena {}

    #[global_allocator]
    static HEAP: Arena = Arena {
        base: UnsafeCell::new(0),
        cursor: UnsafeCell::new(0),
        limit: UnsafeCell::new(0),
        free: UnsafeCell::new([0; 32]),
    };

    impl Arena {
        unsafe fn init(&self) {
            if *self.base.get() == 0 {
                let end = core::arch::wasm32::memory_size(0) * PAGE;
                *self.base.get() = end;
                *self.cursor.get() = end;
                *self.limit.get() = end;
            }
        }
    }

    unsafe impl GlobalAlloc for Arena {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            self.init();
            let size = match layout.size().max(16).checked_next_power_of_two() {
                Some(size) if size <= MAX_HEAP => size,
                _ => return null_mut(),
            };
            let class = size.trailing_zeros() as usize;
            if layout.align() <= 16 {
                let ptr = (*self.free.get())[class];
                if ptr != 0 {
                    (*self.free.get())[class] = *((ptr - HEADER) as *const usize);
                    return ptr as *mut u8;
                }
            }
            let align = layout.align().max(16);
            let ptr = match (*self.cursor.get()).checked_add(HEADER + align - 1) {
                Some(n) => n & !(align - 1),
                None => return null_mut(),
            };
            let end = match ptr.checked_add(size) {
                Some(n) => n,
                None => return null_mut(),
            };
            if end.saturating_sub(*self.base.get()) > MAX_HEAP {
                return null_mut();
            }
            if end > *self.limit.get() {
                let pages = (end - *self.limit.get() + PAGE - 1) / PAGE;
                let old = core::arch::wasm32::memory_grow(0, pages);
                if old == usize::MAX {
                    return null_mut();
                }
                *self.limit.get() = (old + pages) * PAGE;
            }
            *self.cursor.get() = end;
            *((ptr - HEADER + 4) as *mut u32) = class as u32;
            ptr as *mut u8
        }

        unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
            let address = ptr as usize;
            let class = *((address - HEADER + 4) as *const u32) as usize;
            *((address - HEADER) as *mut usize) = (*self.free.get())[class];
            (*self.free.get())[class] = address;
        }
    }

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo) -> ! {
        core::arch::wasm32::unreachable()
    }

    pub unsafe fn reset_arena() {
        HEAP.init();
        *HEAP.cursor.get() = *HEAP.base.get();
        *HEAP.free.get() = [0; 32];
    }
}

pub fn invoke_bytes(op: u32, input: &[u8]) -> Vec<u8> {
    if op == 3 {
        return br#"{"ok":true,"engine":"daoli-smt","version":1,"zero_wasi":true,"zero_float":true,"theories":["QF_LRA","Bool/CDCL(T)","EUF"],"ops":[1,2,3,4,5]}"#.to_vec();
    }
    let res: Result<V, &'static str> = (|| {
        let s = core::str::from_utf8(input).map_err(|_| "E-ENCODING")?;
        let v = match json::parse(s) {
            Ok(v) => v,
            Err("E-JSON:EXACT-NUMBER") => {
                return Ok(V::object(&[
                    ("verdict", V::from("COMPILE_ERROR:FLOAT_FORBIDDEN")),
                    ("exit_code", V::number(4)),
                ]))
            }
            Err(e) => return Err(e),
        };
        match op {
            1 => Ok(daoli_smt::audit::audit_unbounded(&v)),
            2 => Ok(daoli_smt::solve_json(&v)),
            4 => Ok(daoli_smt::sitop_hint::generate_oracle_hint(&v)),
            5 => Ok(daoli_smt::sitop_hint::verify_farkas_proof_json(&v)),
            _ => Err("E-ABI-UNKNOWN-OP"),
        }
    })();
    json::stringify(&match res {
        Ok(v) => v,
        Err(e) => V::object(&[("error", V::object(&[("code", V::from(e))]))]),
    })
    .into_bytes()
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

    fn call(op: u32, s: &str) -> V {
        json::parse(core::str::from_utf8(&invoke_bytes(op, s.as_bytes())).unwrap()).unwrap()
    }

    #[test]
    fn info_and_float_rejection() {
        let info = call(3, "");
        assert_eq!(info.get("ok"), Some(&V::Bool(true)));
        assert_eq!(info.get("zero_float"), Some(&V::Bool(true)));
        let fl = call(1, r#"{"value":0.5}"#);
        assert_eq!(fl.str("verdict"), Some("COMPILE_ERROR:FLOAT_FORBIDDEN"));
    }

    #[test]
    fn unknown_op_and_bad_utf8() {
        assert!(core::str::from_utf8(&invoke_bytes(1, &[255]))
            .unwrap()
            .contains("E-ENCODING"));
        assert_eq!(
            call(99, "{}").at("error").unwrap().str("code"),
            Some("E-ABI-UNKNOWN-OP")
        );
    }
}
