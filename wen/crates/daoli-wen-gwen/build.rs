#![forbid(unsafe_code)]

//! Build-time slimmer and deterministic LZSS compressor (`WLZ1`) for the
//! frozen native library (`wen/wen-native/*.wenz`).
//!
//! Reads the five frozen `.wenz` files without modifying them on disk, strips
//! `;` line comments strictly outside `"..."` string literals, drops blank
//! lines, trims/collapses ASCII whitespace outside strings, and compresses each
//! slimmed blob with a simple byte-level LZSS codec (`WLZ1`):
//! - Header: magic `b"WLZ1"` (4 B) + uncompressed byte length (`u32` LE, 4 B)
//! - Blocks: 1 flag byte (8 items, LSB first):
//!   - bit `0`: 1 literal byte
//!   - bit `1`: 2-byte back-reference `((len - 3) << 12) | (dist - 1)` in LE
//!     with `dist ∈ 1..=4096` and `len ∈ 3..=18`.
//!
//! Every compressed artifact is round-trip decompressed and asserted bit-exact
//! at build time.

use std::env;
use std::fs;
use std::path::PathBuf;

const NATIVE_FILES: [&str; 5] = [
    "../../wen-native/00_c0_bootstrap.wenz",
    "../../wen-native/01_c1_four_laws.wenz",
    "../../wen-native/02_c2_emergence_and_genesis.wenz",
    "../../wen-native/03_c3_compression_and_iso.wenz",
    "../../wen-native/04_c4_complete_tree.wenz",
];

const MAGIC: &[u8; 4] = b"WLZ1";
const WINDOW: usize = 4096;
const MIN_MATCH: usize = 3;
const MAX_MATCH: usize = 18;
const HASH_BITS: usize = 15;
const HASH_SIZE: usize = 1 << HASH_BITS;

fn slim_wenz(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_str = false;
    let mut esc = false;
    let mut first_line = true;

    for raw_line in src.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let started_in_str = in_str;
        let mut buf = String::with_capacity(line.len());
        let mut pending_space = false;

        for ch in line.chars() {
            if in_str {
                buf.push(ch);
                if esc {
                    esc = false;
                } else if ch == '\\' {
                    esc = true;
                } else if ch == '"' {
                    in_str = false;
                }
                continue;
            }
            if ch == ';' {
                break;
            }
            if ch == '"' {
                if pending_space {
                    buf.push(' ');
                    pending_space = false;
                }
                in_str = true;
                buf.push(ch);
            } else if ch == ' ' || ch == '\t' {
                if !buf.is_empty() {
                    pending_space = true;
                }
            } else {
                if pending_space {
                    buf.push(' ');
                    pending_space = false;
                }
                buf.push(ch);
            }
        }

        if !started_in_str && !in_str && buf.is_empty() {
            continue;
        }
        if !first_line {
            out.push('\n');
        }
        first_line = false;
        out.push_str(&buf);
    }

    out
}

fn hash3(data: &[u8], i: usize) -> usize {
    let v = (u32::from(data[i]) << 16) | (u32::from(data[i + 1]) << 8) | u32::from(data[i + 2]);
    ((v.wrapping_mul(2_654_435_761)) >> (32 - HASH_BITS)) as usize
}

fn compress_wlz1(data: &[u8]) -> Vec<u8> {
    let len_u32 = u32::try_from(data.len()).expect("native .wenz fits in u32");
    let mut out = Vec::with_capacity(8 + data.len() / 2);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&len_u32.to_le_bytes());

    let mut head = vec![usize::MAX; HASH_SIZE];
    let mut prev = vec![usize::MAX; data.len()];

    let mut i = 0usize;
    while i < data.len() {
        let flag_pos = out.len();
        out.push(0);
        let mut flags = 0u8;

        for bit in 0..8 {
            if i >= data.len() {
                break;
            }
            let mut best_len = 0usize;
            let mut best_dist = 0usize;

            if i + MIN_MATCH <= data.len() {
                let h = hash3(data, i);
                let mut cand = head[h];
                let min_pos = i.saturating_sub(WINDOW);
                let max_len = (data.len() - i).min(MAX_MATCH);
                let mut steps = 0usize;
                while cand != usize::MAX && cand >= min_pos && steps < 64 {
                    steps += 1;
                    let mut m = 0usize;
                    while m < max_len && data[cand + m] == data[i + m] {
                        m += 1;
                    }
                    if m >= MIN_MATCH && m > best_len {
                        best_len = m;
                        best_dist = i - cand;
                        if m == MAX_MATCH {
                            break;
                        }
                    }
                    cand = prev[cand];
                }
            }

            if best_len >= MIN_MATCH {
                flags |= 1 << bit;
                let code = (((best_len - MIN_MATCH) as u16) << 12) | ((best_dist - 1) as u16);
                out.extend_from_slice(&code.to_le_bytes());
                for k in 0..best_len {
                    let pos = i + k;
                    if pos + MIN_MATCH <= data.len() {
                        let hk = hash3(data, pos);
                        prev[pos] = head[hk];
                        head[hk] = pos;
                    }
                }
                i += best_len;
            } else {
                if i + MIN_MATCH <= data.len() {
                    let h = hash3(data, i);
                    prev[i] = head[h];
                    head[h] = i;
                }
                out.push(data[i]);
                i += 1;
            }
        }
        out[flag_pos] = flags;
    }

    out
}

fn decompress_wlz1_check(src: &[u8]) -> Vec<u8> {
    assert!(src.len() >= 8 && &src[..4] == MAGIC, "bad WLZ1 header");
    let expected = u32::from_le_bytes([src[4], src[5], src[6], src[7]]) as usize;
    let mut out = Vec::with_capacity(expected);
    let mut p = 8usize;
    while out.len() < expected {
        let flags = src[p];
        p += 1;
        for bit in 0..8 {
            if out.len() >= expected {
                break;
            }
            if (flags >> bit) & 1 == 0 {
                out.push(src[p]);
                p += 1;
            } else {
                let code = u16::from_le_bytes([src[p], src[p + 1]]);
                p += 2;
                let dist = (code & 0x0FFF) as usize + 1;
                let len = (code >> 12) as usize + MIN_MATCH;
                let start = out.len() - dist;
                for k in 0..len {
                    let b = out[start + k];
                    out.push(b);
                }
            }
        }
    }
    assert_eq!(p, src.len(), "trailing bytes in WLZ1 stream");
    out
}

fn main() {
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR must be set by Cargo"));
    for (idx, rel_path) in NATIVE_FILES.iter().enumerate() {
        println!("cargo:rerun-if-changed={rel_path}");
        let raw = fs::read_to_string(rel_path)
            .unwrap_or_else(|e| panic!("failed to read {rel_path}: {e}"));
        let slim = slim_wenz(&raw);
        let compressed = compress_wlz1(slim.as_bytes());
        let check = decompress_wlz1_check(&compressed);
        assert_eq!(
            check.as_slice(),
            slim.as_bytes(),
            "WLZ1 round-trip mismatch on {rel_path}"
        );
        let dst = out_dir.join(format!("native_{idx}.wenz.wlz"));
        fs::write(&dst, &compressed)
            .unwrap_or_else(|e| panic!("failed to write {}: {e}", dst.display()));
    }
}
