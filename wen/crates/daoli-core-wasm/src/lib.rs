//! Request-scoped buffer ABI. Packed result: pointer in high 32 bits, length in low 32.
#![cfg_attr(target_arch = "wasm32", no_std)]
extern crate alloc;
use alloc::vec::Vec;
use daoli_core::{
    json::{self, Value as V},
    rat::Rat,
};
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
    static HEAP: Arena =
        Arena {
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
            let size =
                match layout.size().max(16).checked_next_power_of_two() {
                    Some(size) if size <= MAX_HEAP => size,
                    _ => return null_mut(),
                };
            let class = size.trailing_zeros() as usize;
            // Reclaim transient AST / exact-arithmetic allocations within the request.
            // Every block in these bins is 16-byte aligned. Larger alignments use bump allocation.
            if layout.align() <= 16 {
                let ptr = (*self.free.get())[class];
                if ptr != 0 {
                    (*self.free.get())[class] =
                        *((ptr - HEADER) as *const usize);
                    return ptr as *mut u8;
                }
            }
            let align = layout.align().max(16);
            let ptr =
                match (*self.cursor.get()).checked_add(HEADER + align - 1) {
                    Some(n) => n & !(align - 1),
                    None => return null_mut(),
                };
            let end =
                match ptr.checked_add(size) {
                    Some(n) => n,
                    None => return null_mut(),
                };
            if end.saturating_sub(*self.base.get()) > MAX_HEAP {
                return null_mut();
            }
            if end > *self.limit.get() {
                let pages = (end - *self.limit.get() + PAGE - 1) / PAGE;
                let old = core::arch::wasm32::memory_grow(0, pages);
                if old == usize::MAX { return null_mut(); }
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
    let res =
        (|| -> daoli_core::Result<V>
                    {
                        let s =
                            core::str::from_utf8(input).map_err(|_| "E-ENCODING")?;
                        let v =
                            match json::parse(s) {
                                Ok(v) => v,
                                Err("E-JSON:EXACT-NUMBER") if op == 3 =>
                                    return Ok(daoli_core::target_b::verdict("COMPILE_ERROR:FLOAT_FORBIDDEN")),
                                Err(e) => return Err(e),
                            };
                        match op {
                            1 => Ok(daoli_core::tri_surface::execute(&v)),
                            2 => {
                                let r = daoli_core::schema_v4::roundtrip(&v)?;
                                let result =
                                    if v.get("query").is_some() {
                                        daoli_core::prc1::execute(&v)
                                    } else { V::Null };
                                Ok(V::object(&[("envelope", r), ("ok", V::Bool(true)),
                                                    ("result", result)]))
                            }
                            3 => Ok(daoli_core::target_b::audit(&v)),
                            4 => daoli_core::target_c::execute(&v),
                            5 => {
                                let mode = v.str("mode").unwrap_or("normalize");
                                let r =
                                    if mode == "strict" {
                                        Rat::strict(v.text("num")?, v.text("den")?)?
                                    } else if mode == "normalize" {
                                        Rat::from_strings_normalized(v.text("num")?,
                                                v.text("den")?)?
                                    } else {
                                        let a = Rat::from_value(v.at("a")?)?;
                                        let b = Rat::from_value(v.at("b")?)?;
                                        match mode {
                                            "add" => a.add(&b),
                                            "sub" => a.sub(&b),
                                            "mul" => a.mul(&b),
                                            "div" => a.div(&b)?,
                                            _ => return Err("E-ABI-UNKNOWN-OP"),
                                        }
                                    };
                                Ok(r.wire())
                            }
                            6 => daoli_core::certificate::execute(&v),
                            7 => Ok(daoli_core::stepper::execute(&v)),
                            _ => Err("E-ABI-UNKNOWN-OP"),
                        }
                    })();
    json::stringify(&match res {
                    Ok(v) => v,
                    Err(e) =>
                        V::object(&[("error", V::object(&[("code", V::from(e))]))]),
                }).into_bytes()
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
    unsafe { wasm_alloc::reset_arena(); }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
    let memory_bytes = core::arch::wasm32::memory_size(0) as u64 * 65_536;
    if u64::from(ptr) + u64::from(len) > memory_bytes || len > i32::MAX as u32 || (len != 0 && ptr == 0) {
        return 0;
    }
    let input =
        if len == 0 {
            &[][..]
        } else {
            unsafe {
                core::slice::from_raw_parts(ptr as *const u8, len as usize)
            }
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
        json::parse(core::str::from_utf8(&invoke_bytes(op,
                                s.as_bytes())).unwrap()).unwrap()
    }
    #[test]
    fn reject_undispatched_declarations() {
        assert_eq!(call(2,
        r#"{"decls":[]}"#).at("error").unwrap().str("code"),
        Some("E-SCHEMA-PRC1-DECLS-FORBIDDEN"));
    }
    #[test]
    fn exact_arithmetic_boundary() {
        assert_eq!(call(5, r#"{"mode":"normalize","num":"2","den":"-4"}"#),
        Rat::strict("-1", "2").unwrap().wire());
        assert_eq!(call(5,
        r#"{"mode":"strict","num":"2","den":"4"}"#).at("error").unwrap().str("code"),
        Some("E-RAT-UNREDUCED"));
    }
    #[test]
    fn projection_numeric_boundary() {
        assert_eq!(call(3, r#"{"value":0.5}"#).str("verdict"),
        Some("COMPILE_ERROR:FLOAT_FORBIDDEN"));
    }
    #[test]
    fn malformed_transport() {
        assert!(core::str::from_utf8(&invoke_bytes(1,
        &[255])).unwrap().contains("E-ENCODING"));
        assert_eq!(call(99, "{}").at("error").unwrap().str("code"),
        Some("E-ABI-UNKNOWN-OP"));
    }
    #[test]
    fn real_certificate() {
        let v =
            call(6, r#"{"n":2,"edges":[[0,1]],"predicate":[true,false]}"#);
        assert_eq!(v.str("verdict"), Some("REFUTED"));
        assert_eq!(v.list("certificate")[0], V::number(b'D' as usize));
    }
    #[test]
    fn stepper_op7() {
        let v = call(
            7,
            r#"{"declarations":[{"kind":"sys","id":"C","carrier":{"kind":"CompetingClocks"},"scale_sort":"natOrderedScale","clocks":[2,2,6,4,7]}],"query":{"kind":"competing_clocks","system_id":"C"}}"#,
        );
        assert_eq!(v.str("verdict"), Some("OBSTRUCTED"));
        assert_eq!(v.get("exit_code"), Some(&V::number(3)));
        assert_eq!(v.get("bound_strict"), Some(&V::Bool(true)));
        assert_eq!(
            v.str("overall_certification"),
            Some("NEVER_CERTIFIED_BY_FINITE_LOGS")
        );
    }
}
