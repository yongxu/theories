//! Zero-WASI, zero-float `wasm32-unknown-unknown` binary entry point for `daoli-seed`.
//!
//! Exports linear `memory` and three functions:
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()`
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

use alloc::vec::Vec;
use daoli_seed::invoke_op;

#[cfg(target_arch = "wasm32")]
mod wasm_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;

    const MAX_HEAP_BYTES: usize = 16 * 1024 * 1024;
    const PAGE_SIZE: usize = 65_536;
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
    let mut out = invoke_op(op, input);
    let out_len = out.len() as u32;
    let out_ptr = out.as_mut_ptr() as u32;
    core::mem::forget(out);
    ((out_ptr as u64) << 32) | (out_len as u64)
}
