//! Deterministic zero-dependency LZSS decoder (`WLZ1`) for the embedded
//! frozen native `.wenz` library. `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! strictly bounds-checked, zero floats.

use alloc::string::String;
use alloc::vec::Vec;

const MAGIC: &[u8; 4] = b"WLZ1";
const MIN_MATCH: usize = 3;
/// Hard cap on decompressed `WLZ1` payload size (64 MiB) to prevent OOM from
/// crafted headers.
pub const MAX_WLZ1_DECOMPRESSED_BYTES: usize = 64 * 1024 * 1024;

/// Decompress a `WLZ1` byte slice into UTF-8 text. Returns `None` on any
/// malformed header, oversized length (> 64 MiB), truncated stream, invalid
/// back-reference, or invalid UTF-8.
pub fn decompress_wlz1(src: &[u8]) -> Option<String> {
    if src.len() < 8 || &src[..4] != MAGIC {
        return None;
    }
    let expected = u32::from_le_bytes([src[4], src[5], src[6], src[7]]) as usize;
    if expected > MAX_WLZ1_DECOMPRESSED_BYTES {
        return None;
    }
    // Bound initial reservation by input size so a tiny truncated header cannot
    // pre-allocate up to the full 64 MiB cap before hitting EOF.
    let initial_cap = expected.min(src.len().saturating_mul(16).max(64));
    let mut out = Vec::with_capacity(initial_cap);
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
                if dist > out.len() || out.len().checked_add(len).map_or(true, |n| n > expected) {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_oversized_wlz1_header() {
        let mut crafted = Vec::from(*MAGIC);
        let over = (MAX_WLZ1_DECOMPRESSED_BYTES + 1) as u32;
        crafted.extend_from_slice(&over.to_le_bytes());
        assert_eq!(decompress_wlz1(&crafted), None);

        let mut max_u32 = Vec::from(*MAGIC);
        max_u32.extend_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(decompress_wlz1(&max_u32), None);
    }

    #[test]
    fn rejects_truncated_near_cap_header_and_decodes_literals() {
        let mut truncated = Vec::from(*MAGIC);
        truncated.extend_from_slice(&(MAX_WLZ1_DECOMPRESSED_BYTES as u32).to_le_bytes());
        assert_eq!(decompress_wlz1(&truncated), None);

        let mut ok_src = Vec::from(*MAGIC);
        ok_src.extend_from_slice(&3u32.to_le_bytes());
        ok_src.push(0x00); // 3 literal bytes
        ok_src.extend_from_slice(b"abc");
        assert_eq!(decompress_wlz1(&ok_src).as_deref(), Some("abc"));
    }

    #[test]
    fn bootstrap_fingerprint_is_deterministic_and_nonzero() {
        let a = crate::bootstrap_fingerprint();
        let b = crate::bootstrap_fingerprint();
        assert_eq!(a, b);
        assert_ne!(a, [0u8; 32]);
    }
}
