//! Exact preimages (§8.3.6). Hashing is defined even on malformed bytes.
use crate::sha256::{hash, Digest, Sha256};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Identity {
    pub face: Digest,
    pub root: Digest,
}

const FACE_DOMAIN: &[u8] = b"WEN-K0/face\0";
const ROOT_DOMAIN: &[u8] = b"WEN-K0/root\0";

fn hash_fields(fields: &[&[u8]]) -> Digest {
    let mut h = Sha256::default();
    for field in fields {
        h.update(field);
    }
    h.finish()
}

fn domain(prefix: &[u8], fields: &[&[u8]]) -> Vec<u8> {
    std::iter::once(prefix).chain(fields.iter().copied()).flatten().copied().collect()
}

pub fn law_preimage(number: u32, revision: u32, frozen: bool) -> Vec<u8> {
    domain(b"WEN-K0/law\0", &[&number.to_le_bytes(), &revision.to_le_bytes(), &[frozen.into()]])
}
pub fn law_id() -> Digest { hash(&law_preimage(1, 3, false)) }

pub fn face_preimage(law: &Digest, public: &[u8]) -> Vec<u8> {
    domain(FACE_DOMAIN, &[law, public])
}
pub fn root_preimage(face: &Digest, hidden: &[u8]) -> Vec<u8> {
    domain(ROOT_DOMAIN, &[face, hidden])
}

pub fn face(law: &Digest, public: &[u8]) -> Digest {
    hash_fields(&[FACE_DOMAIN, law, public])
}

impl Identity {
    pub fn from_parts(law: &Digest, public: &[u8], hidden: &[u8]) -> Self {
        let face = face(law, public);
        Self { face, root: hash_fields(&[ROOT_DOMAIN, &face, hidden]) }
    }
}
pub const FRAME_DOMAIN: &[u8] = b"WEN-K0/frame\0";
pub fn frame_digest(bytes: &[u8]) -> Digest {
    let mut h = Sha256::default();
    h.update(FRAME_DOMAIN);
    h.update(bytes);
    h.finish()
}
pub fn manifest_preimage(law: &Digest, items: &[Identity]) -> Result<Vec<u8>, std::num::TryFromIntError> {
    let count = u32::try_from(items.len())?;
    let mut bytes = domain(b"WEN-K0/manifest\0", &[law, &count.to_le_bytes()]);
    for item in items {
        bytes.extend(item.face);
        bytes.extend(item.root);
    }
    Ok(bytes)
}
pub fn manifest(law: &Digest, items: &[Identity]) -> Result<Digest, std::num::TryFromIntError> {
    Ok(hash(&manifest_preimage(law, items)?))
}
pub fn empty_head(law: &Digest) -> Digest { hash(&domain(b"WEN-K0/store\0", &[law])) }
pub fn next_head(law: &Digest, head: &Digest, manifest: &Digest) -> Digest {
    hash(&domain(b"WEN-K0/store\0", &[law, head, manifest]))
}
pub fn text_identifier(text: &str) -> Digest { hash(&domain(b"WEN-K0/disc\0", &[text.as_bytes()])) }
