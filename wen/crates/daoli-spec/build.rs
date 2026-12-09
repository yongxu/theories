//! Build-time SHA-256 stamp verification between `spec/*.json` and `src/*_gen.rs`.
//! Zero external crate dependencies (pure stdlib SHA-256).

use std::env;
use std::fs;
use std::path::PathBuf;

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        let vals = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(vals[i]);
        }
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

fn extract_stamp(stamps_src: &str, const_name: &str) -> String {
    let needle = format!("pub const {const_name}: &str = \"");
    let start = stamps_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing {const_name} in src/stamps_gen.rs"))
        + needle.len();
    let end = stamps_src[start..]
        .find('"')
        .unwrap_or_else(|| panic!("unterminated {const_name} in src/stamps_gen.rs"))
        + start;
    stamps_src[start..end].to_string()
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let stamps_path = manifest_dir.join("src/stamps_gen.rs");
    println!("cargo:rerun-if-changed={}", stamps_path.display());

    let stamps_src = fs::read_to_string(&stamps_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", stamps_path.display()));

    let wen_spec_dir = manifest_dir.join("../../spec");
    let root_spec_dir = manifest_dir.join("../../../spec");
    let spec_dir = if wen_spec_dir.join("surface_keywords.json").is_file() {
        wen_spec_dir
    } else {
        root_spec_dir
    };
    println!("cargo:rerun-if-changed={}", spec_dir.display());
    let checks = [
        ("surface_keywords.json", "SPEC_SURFACE_KEYWORDS_SHA256"),
        ("daoli_lexicon.json", "SPEC_DAOLI_LEXICON_SHA256"),
        ("kernel_packages.json", "SPEC_KERNEL_PACKAGES_SHA256"),
        ("wen_atoms.json", "SPEC_WEN_ATOMS_SHA256"),
        ("compression_macros.json", "SPEC_COMPRESSION_MACROS_SHA256"),
    ];

    for (file_name, const_name) in checks {
        let p = spec_dir.join(file_name);
        println!("cargo:rerun-if-changed={}", p.display());
        let bytes = fs::read(&p).unwrap_or_else(|e| {
            panic!(
                "missing spec file {} (expected wen/spec/ or repo spec/ directory): {e}",
                p.display()
            )
        });
        let actual = sha256_hex(&bytes);
        let expected = extract_stamp(&stamps_src, const_name);
        if actual != expected {
            panic!(
                "daoli-spec drift detected for spec/{file_name}: actual sha256 {actual} != stamped {expected}. Run `python3 -B -O tools/daoli_spec_gen.py --write`."
            );
        }
    }
}
