//! Speculative reservations (review of the third slice, finding 8): a reader
//! must not reserve memory for records it has not read. A counting allocator
//! records the largest single request while a malformed input is read; the
//! request must stay within a small multiple of the input's own length.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use daoli_wen_kernel::frame::encode_admit;
use daoli_wen_kernel::law::LAW;
use daoli_wen_kernel::store::{OpLimits, Reply, Status, Store};

struct Counting;

static WATCH: AtomicBool = AtomicBool::new(false);
static LARGEST: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if WATCH.load(Ordering::Relaxed) {
            LARGEST.fetch_max(layout.size(), Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if WATCH.load(Ordering::Relaxed) {
            LARGEST.fetch_max(new_size, Ordering::Relaxed);
        }
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static A: Counting = Counting;

/// The largest single allocation `f` makes.
fn largest<T>(f: impl FnOnce() -> T) -> (T, usize) {
    LARGEST.store(0, Ordering::Relaxed);
    WATCH.store(true, Ordering::Relaxed);
    let out = f();
    WATCH.store(false, Ordering::Relaxed);
    (out, LARGEST.load(Ordering::Relaxed))
}

// One test function: the allocator's counters are global.
#[test]
fn readers_reserve_only_for_what_they_have_read() {
    // A reply that says it holds 2²⁰ receipts and then has 4 MiB of zero
    // bytes: every receipt length is 0, so the first one is short.
    let mut body = vec![0x01];
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(&[0; 64]);
    body.extend_from_slice(&(1u32 << 20).to_le_bytes());
    body.resize(body.len() + (4 << 20), 0);
    let (r, big) = largest(|| Reply::decode_body(&body));
    assert!(r.is_err());
    let mut wrong = Vec::new();
    if big > 2 * body.len() {
        wrong.push(format!("a reply of {} bytes reserved {big} bytes at once", body.len()));
    }

    // An admission frame of 2¹⁶ items with two empty parts each: the first
    // item is malformed (an empty public part), so nothing is decoded.
    let items = vec![(Vec::new(), Vec::new()); 1 << 16];
    let f = encode_admit(&LAW.id(), u64::MAX, &items, &[]);
    let mut s = Store::new(OpLimits::DEFAULT);
    let (r, big) = largest(|| s.operate(f.len() as u32, &f));
    assert_eq!(r.status, Status::ItemStop);
    // The frame reader holds each item's two parts (48 bytes of vectors per
    // item) and its face and root (64 bytes); nothing more per item may be
    // reserved ahead.
    if big > 12 * f.len() {
        wrong.push(format!("a frame of {} bytes reserved {big} bytes at once", f.len()));
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}
