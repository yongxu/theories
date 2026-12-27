#![forbid(unsafe_code)]

//! Build-time slimmer for the frozen native library (`wen/wen-native/*.wenz`).
//!
//! Reads the five frozen `.wenz` files without modifying them on disk, strips
//! `;` line comments (per `src/lexer.rs`, strictly outside `"..."` string
//! literals with backslash escapes), drops blank lines, trims leading/trailing
//! ASCII spaces/tabs per line, and collapses runs of consecutive ASCII
//! spaces/tabs outside string literals into a single space. Newlines and every
//! token and string literal are preserved verbatim.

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

fn main() {
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR must be set by Cargo"));
    for (idx, rel_path) in NATIVE_FILES.iter().enumerate() {
        println!("cargo:rerun-if-changed={rel_path}");
        let raw = fs::read_to_string(rel_path)
            .unwrap_or_else(|e| panic!("failed to read {rel_path}: {e}"));
        let slim = slim_wenz(&raw);
        let dst = out_dir.join(format!("native_{idx}.wenz"));
        fs::write(&dst, slim.as_bytes())
            .unwrap_or_else(|e| panic!("failed to write {}: {e}", dst.display()));
    }
}
