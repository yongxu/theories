//! Deterministic zero-dependency LZSS decoder (`WLZ1`) for the embedded
//! frozen native `.wenz` library. `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! strictly bounds-checked, zero floats.

use alloc::string::String;
use alloc::vec::Vec;

const MAGIC: &[u8; 4] = b"WLZ1";
const MIN_MATCH: usize = 3;

/// Decompress a `WLZ1` byte slice into UTF-8 text. Returns `None` on any
/// malformed header, truncated stream, invalid back-reference, or invalid UTF-8.
pub fn decompress_wlz1(src: &[u8]) -> Option<String> {
    if src.len() < 8 || &src[..4] != MAGIC {
        return None;
    }
    let expected = u32::from_le_bytes([src[4], src[5], src[6], src[7]]) as usize;
    let mut out = Vec::with_capacity(expected);
    let mut p = 8usize;
    while out.len() < expected {
        let flags = *src.get(p)?;
        p += 1;
        for bit in 0..8 {
            if out.len() >= expected {
                break;
            }
            if (flags >> bit) & 1 == 0 {
                let b = *src.get(p)?;
                p += 1;
                out.push(b);
            } else {
                let lo = *src.get(p)?;
                let hi = *src.get(p + 1)?;
                p += 2;
                let code = u16::from_le_bytes([lo, hi]);
                let dist = (code & 0x0FFF) as usize + 1;
                let len = (code >> 12) as usize + MIN_MATCH;
                if dist > out.len() || out.len() + len > expected {
                    return None;
                }
                let start = out.len() - dist;
                for k in 0..len {
                    let b = out[start + k];
                    out.push(b);
                }
            }
        }
    }
    if p != src.len() {
        return None;
    }
    String::from_utf8(out).ok()
}
