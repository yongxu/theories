#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;
    use core::sync::atomic::{AtomicUsize, Ordering};

    const HEAP_BYTES: usize = 4 * 1024 * 1024;

    #[repr(align(16))]
    struct Arena(UnsafeCell<[u8; HEAP_BYTES]>);

    unsafe impl Sync for Arena {}

    static ARENA: Arena = Arena(UnsafeCell::new([0; HEAP_BYTES]));
    static OFFSET: AtomicUsize = AtomicUsize::new(0);

    pub struct BumpAlloc;

    unsafe impl GlobalAlloc for BumpAlloc {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let align = layout.align().max(1);
            let size = layout.size();
            let mut cur = OFFSET.load(Ordering::Relaxed);
            loop {
                let aligned = (cur + align - 1) & !(align - 1);
                let next = aligned.saturating_add(size);
                if next > HEAP_BYTES {
                    return null_mut();
                }
                match OFFSET.compare_exchange_weak(cur, next, Ordering::SeqCst, Ordering::Relaxed)
                {
                    Ok(_) => {
                        let base = ARENA.0.get() as *mut u8;
                        return base.add(aligned);
                    }
                    Err(actual) => cur = actual,
                }
            }
        }

        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }

    #[global_allocator]
    static GLOBAL_ALLOC: BumpAlloc = BumpAlloc;

    pub fn reset_arena() {
        OFFSET.store(0, Ordering::SeqCst);
    }

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo) -> ! {
        core::arch::wasm32::unreachable()
    }
}

use alloc::string::String;
use alloc::vec::Vec;
use core::slice;

static mut LAST_OUTPUT: Option<Vec<u8>> = None;

#[no_mangle]
pub extern "C" fn daoli_alloc(len: u32) -> u32 {
    if len == 0 {
        return 0;
    }
    let mut buf: Vec<u8> = Vec::with_capacity(len as usize);
    let ptr = buf.as_mut_ptr();
    core::mem::forget(buf);
    ptr as u32
}

#[no_mangle]
pub extern "C" fn daoli_reset() {
    #[allow(static_mut_refs)]
    unsafe {
        LAST_OUTPUT = None;
    }
    #[cfg(target_arch = "wasm32")]
    wasm_alloc::reset_arena();
}

#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
    let input_bytes = if len == 0 || ptr == 0 {
        &[][..]
    } else {
        unsafe { slice::from_raw_parts(ptr as *const u8, len as usize) }
    };
    let out_json: String = match core::str::from_utf8(input_bytes) {
        Ok(s) => daoli_lrt::dispatch_op(op, s),
        Err(_) => {
            String::from("{\"ok\":false,\"error\":\"ERR_UTF8\",\"message\":\"Invalid UTF-8\"}")
        }
    };
    let bytes = out_json.into_bytes();
    let out_len = bytes.len() as u32;
    let out_ptr = bytes.as_ptr() as u32;
    unsafe {
        LAST_OUTPUT = Some(bytes);
    }
    ((out_ptr as u64) << 32) | (out_len as u64)
}
