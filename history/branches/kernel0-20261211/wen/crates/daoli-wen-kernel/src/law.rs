//! The one place where this crate names the law it implements and the format's
//! bounds (SPEC-0 §8.3.6, §8.3.7, rules 8.20, 8.21), the domain strings, and the
//! digests of law, face, root, manifest, store head and frame.
//!
//! The law is law 1, revision 3 (SPEC-0 §0.4's fourth table): its preimage is
//! (1, 3, 0) and its vectors are `wen/spec/kernel_vectors/law-1r3/`.

use crate::sha256::Sha256;
use std::fmt;

/// A SHA-256 output, as written in the bytes (32 bytes, no transformation).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    pub fn of(data: &[u8]) -> Digest {
        Digest(Sha256::digest(data))
    }

    pub fn hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for b in self.0 {
            s.push_str(&format!("{b:02x}"));
        }
        s
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest({})", self.hex())
    }
}

/// A law identifier's preimage fields (SPEC-0 §8.3.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Law {
    pub number: u32,
    pub revision: u32,
    pub frozen: bool,
}

/// The law this crate implements: law 1, revision 3, not frozen
/// (`wen/spec/kernel_vectors/law-1r3/LAW.json`; a test checks the two agree).
pub const LAW: Law = Law {
    number: 1,
    revision: 3,
    frozen: false,
};

/// The vector directory of [`LAW`], relative to `wen/spec/kernel_vectors/`.
pub const LAW_VECTOR_DIR: &str = "law-1r3";

/// Format bound on an item's number of universe parameters (rule 8.20 item 2,
/// §8.3.5): more is malformed (`malformed.bound`). So a recursor has at most
/// 256 level parameters, and every derived constant can be cited.
pub const MAX_UNIVERSES: u32 = 255;

/// Format bound on the number of level arguments a `Ref` writes (§8.3.3, rule
/// 8.20 item 2): more is malformed (`malformed.bound`), decided by the count.
pub const MAX_REF_LEVELS: u32 = 256;

/// Format bound on the depth of a level tree (§8.3.2): deeper is malformed.
pub const MAX_LEVEL_DEPTH: u32 = 256;

/// Format bound on the faces a receipt or a Lean evidence lists in its cone
/// (rule 8.20 item 4, §12.2): `2²⁰`. An item whose cone is larger is
/// `unsupported.cone`, and its receipt writes [`CONE_UNLISTED`].
pub const MAX_CONE: u32 = 1 << 20;

/// The cone field's marker "not listed" (rule 8.23 item 8, §12.2): written
/// for malformed, `unsupported.size` and `unsupported.cone`, never in Lean
/// evidence.
pub const CONE_UNLISTED: u32 = 0xFFFF_FFFF;

/// Format bound on a string of a receipt, a Lean evidence, a probe answer or
/// a reply, in UTF-8 bytes (§8.3.1, rule 8.20).
pub const MAX_STRING: u32 = 4096;

/// Lower bound on an implementation's length limit for a public part, a
/// hidden part and a probe record (rule 8.20 item 5).
pub const MIN_PART_LIMIT: usize = 65_536;

/// Lower bound on an implementation's length limit for a whole frame (rule
/// 8.20 item 5).
pub const MIN_FRAME_LIMIT: usize = 1 << 20;

/// Domain strings (§8.3.1): the ASCII bytes followed by one `0x00`.
pub const D_LAW: &[u8] = b"WEN-K0/law\0";
pub const D_FACE: &[u8] = b"WEN-K0/face\0";
pub const D_ROOT: &[u8] = b"WEN-K0/root\0";
pub const D_MANIFEST: &[u8] = b"WEN-K0/manifest\0";
pub const D_RECEIPT: &[u8] = b"WEN-K0/receipt\0";
pub const D_STORE: &[u8] = b"WEN-K0/store\0";
pub const D_LEAN: &[u8] = b"WEN-K0/lean\0";
pub const D_FRAME: &[u8] = b"WEN-K0/frame\0";
/// Not law: the convention the skin and the migration use to derive a
/// discriminator or a posit identifier from a text (rules 8.15, 8.18).
pub const D_DISC: &[u8] = b"WEN-K0/disc\0";

impl Law {
    /// `D_LAW ‖ u32 number ‖ u32 revision ‖ u8 frozen` (20 bytes).
    pub fn preimage(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(20);
        out.extend_from_slice(D_LAW);
        out.extend_from_slice(&self.number.to_le_bytes());
        out.extend_from_slice(&self.revision.to_le_bytes());
        out.push(self.frozen as u8);
        out
    }

    pub fn id(&self) -> Digest {
        Digest::of(&self.preimage())
    }
}

/// `face = SHA-256(D_FACE ‖ law_id ‖ public part)`. Defined for any bytes,
/// malformed ones included (§8.3.6).
pub fn face(law_id: &Digest, public: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(D_FACE);
    h.update(&law_id.0);
    h.update(public);
    Digest(h.finalize())
}

/// `root = SHA-256(D_ROOT ‖ face ‖ hidden part)`.
pub fn root(face: &Digest, hidden: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(D_ROOT);
    h.update(&face.0);
    h.update(hidden);
    Digest(h.finalize())
}

/// `manifest = SHA-256(D_MANIFEST ‖ law_id ‖ u32 count ‖ (face ‖ root)…)`, the
/// items in the frame's order, as written, not deduplicated (§8.3.6). A
/// frame's item count is a `u32`; a longer list has no manifest.
pub fn manifest(law_id: &Digest, items: &[(Digest, Digest)]) -> Digest {
    let mut h = Sha256::new();
    h.update(D_MANIFEST);
    h.update(&law_id.0);
    let n = u32::try_from(items.len()).expect("a manifest has at most 2³² − 1 items");
    h.update(&n.to_le_bytes());
    for (f, r) in items {
        h.update(&f.0);
        h.update(&r.0);
    }
    Digest(h.finalize())
}

/// The head of an empty store: `head₀ = SHA-256(D_STORE ‖ law_id)` (§8.3.6).
pub fn head0(law_id: &Digest) -> Digest {
    let mut h = Sha256::new();
    h.update(D_STORE);
    h.update(&law_id.0);
    Digest(h.finalize())
}

/// The head after committing a manifest: `SHA-256(D_STORE ‖ law_id ‖ head ‖
/// manifest)` (§8.3.6). It names the ordered admissions, not the evidence.
pub fn next_head(law_id: &Digest, head: &Digest, manifest: &Digest) -> Digest {
    let mut h = Sha256::new();
    h.update(D_STORE);
    h.update(&law_id.0);
    h.update(&head.0);
    h.update(&manifest.0);
    Digest(h.finalize())
}

/// `frame = SHA-256(D_FRAME ‖ frame bytes)`, without the outer length (§8.3.6,
/// rule 8.24). Defined for any bytes, malformed and truncated frames included.
pub fn frame_digest(frame: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(D_FRAME);
    h.update(frame);
    Digest(h.finalize())
}

/// `SHA-256("WEN-K0/disc" 0x00 ‖ UTF-8 text)`: the skin's convention, not law.
pub fn disc_from_text(text: &str) -> Digest {
    let mut h = Sha256::new();
    h.update(D_DISC);
    h.update(text.as_bytes());
    Digest(h.finalize())
}
