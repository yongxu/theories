//! Zero-WASI, zero-float `wasm32-unknown-unknown` binary entry point for `daoli-seed` (Wen 4.0).
//!
//! Exports linear `memory` and three functions:
//! - `daoli_alloc(len: u32) -> u32`
//! - `daoli_reset()` (clears per-request I/O scratch buffers ONLY; persistent `SessionSlab`s survive!)
//! - `daoli_invoke(op: u32, ptr: u32, len: u32) -> u64` (packed `(out_ptr << 32) | out_len`)
//!
//! Allocator design: segregated power-of-two freelist with elastic `memory_grow` (no artificial
//! 12 MiB / 16 MiB cap; persistent sessions remain completely immune to `daoli_reset()`).

#![cfg_attr(target_arch = "wasm32", no_std)]

extern crate alloc;

#[cfg(target_arch = "wasm32")]
mod wasm_runtime {
    use alloc::vec::Vec;
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr::null_mut;
    use daoli_seed::live_engine::SeedEngine;

    const PAGE_SIZE: usize = 65_536;
    /// Power-of-two size classes `2^3 (8 B)` up to `2^26 (64 MiB)` — elastic growth, no artificial cap.
    const CLASSES: usize = 27;

    struct SegregatedAllocator {
        free: UnsafeCell<[usize; CLASSES]>,
        cursor: UnsafeCell<usize>,
        limit: UnsafeCell<usize>,
    }

    unsafe impl Sync for SegregatedAllocator {}

    #[global_allocator]
    static ALLOCATOR: SegregatedAllocator = SegregatedAllocator {
        free: UnsafeCell::new([0; CLASSES]),
        cursor: UnsafeCell::new(0),
        limit: UnsafeCell::new(0),
    };

    impl SegregatedAllocator {
        fn class(layout: Layout) -> Option<usize> {
            if layout.align() > 8 {
                return None;
            }
            let sz = layout.size().max(8);
            let p2 = sz.checked_next_power_of_two()?;
            let cls = p2.trailing_zeros() as usize;
            if cls < CLASSES {
                Some(cls)
            } else {
                None
            }
        }

        unsafe fn ensure_init(&self) {
            if *self.cursor.get() == 0 {
                let pages = core::arch::wasm32::memory_size(0);
                let start = pages * PAGE_SIZE;
                *self.cursor.get() = start;
                *self.limit.get() = start;
            }
        }
    }

    unsafe impl GlobalAlloc for SegregatedAllocator {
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
                1usize << class
            } else {
                layout.size().max(8)
            };

            let cur = *self.cursor.get();
            let aligned = match cur.checked_add(align - 1) {
                Some(v) => v & !(align - 1),
                None => return null_mut(),
            };
            let end = match aligned.checked_add(size) {
                Some(e) => e,
                None => return null_mut(),
            };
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

    /// Module-level holder separating ephemeral I/O scratch buffers from persistent `SeedEngine`.
    struct HostBridgeState {
        scratch_inputs: UnsafeCell<Vec<Vec<u8>>>,
        scratch_output: UnsafeCell<Vec<u8>>,
        engine: UnsafeCell<Option<SeedEngine>>,
    }

    unsafe impl Sync for HostBridgeState {}

    static BRIDGE: HostBridgeState = HostBridgeState {
        scratch_inputs: UnsafeCell::new(Vec::new()),
        scratch_output: UnsafeCell::new(Vec::new()),
        engine: UnsafeCell::new(None),
    };

    pub unsafe fn alloc_input(len: u32) -> u32 {
        let mut buf = Vec::<u8>::with_capacity(len as usize);
        let ptr = buf.as_mut_ptr() as u32;
        (*BRIDGE.scratch_inputs.get()).push(buf);
        ptr
    }

    /// Frees only per-request I/O scratch buffers; `SeedEngine` sessions remain 100% intact.
    pub unsafe fn reset_scratch_only() {
        (*BRIDGE.scratch_inputs.get()).clear();
        (*BRIDGE.scratch_output.get()) = Vec::new();
    }

    pub unsafe fn invoke(op: u32, ptr: u32, len: u32) -> u64 {
        let memory_bytes = core::arch::wasm32::memory_size(0) as u64 * (PAGE_SIZE as u64);
        if u64::from(ptr) + u64::from(len) > memory_bytes
            || len > i32::MAX as u32
            || (len != 0 && ptr == 0)
        {
            return 0;
        }
        let input = if len == 0 {
            &[][..]
        } else {
            core::slice::from_raw_parts(ptr as *const u8, len as usize)
        };
        let eng_slot = &mut *BRIDGE.engine.get();
        if eng_slot.is_none() {
            *eng_slot = Some(SeedEngine::new());
        }
        let out = eng_slot.as_mut().unwrap().invoke_op(op, input);
        let out_len = out.len() as u32;
        *BRIDGE.scratch_output.get() = out;
        let out_ptr = (*BRIDGE.scratch_output.get()).as_ptr() as u32;
        ((out_ptr as u64) << 32) | (out_len as u64)
    }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_alloc(len: u32) -> u32 {
    unsafe { wasm_runtime::alloc_input(len) }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_reset() {
    unsafe { wasm_runtime::reset_scratch_only() }
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn daoli_invoke(op: u32, ptr: u32, len: u32) -> u64 {
    unsafe { wasm_runtime::invoke(op, ptr, len) }
}
