use std::collections::HashSet;
use std::io::{self, Read, Write};

use crate::identity::{frame_digest, law_id, manifest, Identity, FRAME_DOMAIN};
use crate::item::{decode_item, decode_probe};
use crate::sha256::{Digest, Sha256};
use crate::syntax::{Item, Probe, ProbeOp};
use crate::wire::{count, Limits, Reader, Reason, Result};

/// Typed operation envelopes. Segment and probe bytes are kept verbatim,
/// allowing clients to submit an ill-typed or malformed subject for checking.
pub enum Operation<'a> {
    Admit { items: &'a [(&'a [u8], &'a [u8])], selection: &'a [Identity] },
    Probe { op: ProbeOp, record: &'a [u8] },
}

impl Operation<'_> {
    pub fn encode(&self, law: Digest, budget: u64) -> Result<Vec<u8>> {
        fn append(out: &mut Vec<u8>, segment: &[u8]) -> Result<()> {
            out.extend(count(segment.len())?.to_le_bytes());
            out.extend_from_slice(segment);
            Ok(())
        }
        let op = match self {
            Self::Admit { .. } => 0,
            Self::Probe { op: ProbeOp::Infer, .. } => 1,
            Self::Probe { op: ProbeOp::Convert, .. } => 2,
        };
        let mut out = vec![op];
        out.extend(law);
        out.extend(budget.to_le_bytes());
        match self {
            Self::Admit { items, selection } => {
                if items.is_empty() { return Err(Reason::FrameEmpty); }
                if selection.windows(2).any(|w| w[0].face >= w[1].face) { return Err(Reason::FrameSelection); }
                out.extend(count(items.len())?.to_le_bytes());
                for (public,hidden) in *items { append(&mut out, public)?; append(&mut out, hidden)?; }
                out.extend(count(selection.len())?.to_le_bytes());
                for pair in *selection { out.extend(pair.face); out.extend(pair.root); }
            }
            Self::Probe { record, .. } => append(&mut out, record)?,
        }
        count(out.len())?;
        Ok(out)
    }
}

/// Write one complete outer request. For a captured EOF use the log's
/// declared length and the received prefix separately.
pub fn write_request(stream: &mut impl Write, frame: &[u8]) -> io::Result<()> {
    let len = u32::try_from(frame.len()).map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "frame exceeds u32"))?;
    stream.write_all(&len.to_le_bytes())?;
    stream.write_all(frame)
}

#[derive(Debug)]
pub struct Record<'a> {
    pub public: &'a [u8],
    pub hidden: &'a [u8],
    pub id: Identity,
    pub item: Item,
}

#[derive(Debug)]
pub struct Admission<'a> {
    pub items: Vec<Record<'a>>,
    pub selection: Vec<Identity>,
}

impl Admission<'_> {
    /// The next check after *all* item decoding and the duplicate pass.
    pub fn check_selection(&self, mut in_snapshot: impl FnMut(&Identity) -> bool) -> Result<()> {
        if self.selection.iter().all(&mut in_snapshot) { Ok(()) } else { Err(Reason::Selection) }
    }
}

#[derive(Debug)]
pub enum Outcome<'a> {
    FrameError(Reason),
    ItemStop { ordinal: usize, subject: Identity, reason: Reason },
    Admission(Admission<'a>),
    Probe { op: ProbeOp, record: Result<Probe> },
}

#[derive(Debug)]
pub struct Inspection<'a> {
    pub digest: Digest,
    pub snapshot_head: Digest,
    pub manifest: Option<Digest>,
    pub budget: Option<u64>,
    pub outcome: Outcome<'a>,
}

enum Body<'a> {
    Admit { parts: Vec<(&'a [u8], &'a [u8])>, selection: Vec<Identity> },
    Probe(ProbeOp, &'a [u8]),
}

fn segment<'a>(r: &mut Reader<'a>) -> Result<&'a [u8]> {
    let n = r.word()?;
    r.take(n as usize)
}

fn read_body<'a>(op: u8, r: &mut Reader<'a>) -> Result<Body<'a>> {
    if op != 0 {
        let op = if op == 1 { ProbeOp::Infer } else { ProbeOp::Convert };
        return Ok(Body::Probe(op, segment(r)?));
    }
    let n = r.word()?;
    if n == 0 { return Err(Reason::FrameEmpty); }
    let mut parts = Vec::new();
    for _ in 0..n {
        parts.push((segment(r)?, segment(r)?));
    }
    let mut selection: Vec<Identity> = Vec::new();
    for _ in 0..r.word()? {
        let face = r.digest()?;
        if selection.last().is_some_and(|last| last.face >= face) {
            return Err(Reason::FrameSelection);
        }
        selection.push(Identity { face, root: r.digest()? });
    }
    Ok(Body::Admit { parts, selection })
}

fn admission<'a>(
    parts: Vec<(&'a [u8], &'a [u8])>,
    selection: Vec<Identity>,
    limits: Limits,
    identify: impl Fn(&Digest, &[u8], &[u8]) -> Identity,
) -> (Digest, Outcome<'a>) {
    let law = law_id();
    let ids: Vec<_> = parts.iter().map(|(p, h)| identify(&law, p, h)).collect();
    // The frame parser read the count from a u32.
    let manifest = manifest(&law, &ids).unwrap();
    let mut items = Vec::new();
    for (ordinal, ((public, hidden), id)) in parts.into_iter().zip(ids).enumerate() {
        match decode_item(public, hidden, limits) {
            Ok(item) => items.push(Record { public, hidden, id, item }),
            Err(reason) => return (manifest, Outcome::ItemStop { ordinal, subject: id, reason }),
        }
    }

    // HashSet compares both byte slices for equality even on a hash collision.
    let mut seen = HashSet::new();
    for (ordinal, record) in items.iter().enumerate() {
        if !seen.insert((record.public, record.hidden)) {
            return (manifest, Outcome::ItemStop {
                ordinal, subject: record.id, reason: Reason::ManifestDuplicate,
            });
        }
    }
    (manifest, Outcome::Admission(Admission { items, selection }))
}

/// Inspect one frame body from an available prefix of the stream. Only the first
/// `declared` bytes belong to this operation. A shorter prefix means EOF.
pub fn inspect_frame(bytes: &[u8], declared: u32, head: Digest, limits: Limits) -> Inspection<'_> {
    let bytes = &bytes[..bytes.len().min(declared as usize)];
    inspect(bytes, frame_digest(bytes), declared, head, limits, Identity::from_parts)
}

pub(crate) fn inspect(bytes: &[u8], digest: Digest, declared: u32, head: Digest, limits: Limits,
    identify: impl Fn(&Digest, &[u8], &[u8]) -> Identity) -> Inspection<'_> {
    let mut result = Inspection {
        digest, snapshot_head: [0; 32], manifest: None, budget: None,
        outcome: Outcome::FrameError(Reason::FrameTruncated),
    };
    if declared > limits.frame { result.outcome = Outcome::FrameError(Reason::Size); return result; }
    if bytes.len() < 41 { return result; }
    let op = bytes[0];
    if op > 2 { result.outcome = Outcome::FrameError(Reason::FrameOp); return result; }
    if bytes[1..33] != law_id() { result.outcome = Outcome::FrameError(Reason::Law); return result; }
    result.snapshot_head = head;
    result.budget = Some(u64::from_le_bytes(bytes[33..41].try_into().unwrap()));

    let mut r = Reader(&bytes[41..]);
    let body = match read_body(op, &mut r) {
        Ok(body) => body,
        Err(Reason::Truncated) => return result,
        Err(reason) => { result.outcome = Outcome::FrameError(reason); return result; }
    };
    if bytes.len() < declared as usize { return result; }
    if !r.0.is_empty() { result.outcome = Outcome::FrameError(Reason::FrameTrailing); return result; }
    result.outcome = match body {
        Body::Admit { parts, selection } => {
            let (manifest, outcome) = admission(parts, selection, limits, identify);
            result.manifest = Some(manifest);
            outcome
        }
        Body::Probe(op, bytes) => Outcome::Probe { op, record: decode_probe(bytes, op, limits) },
    };
    result
}

/// A single length-prefixed request. Over-limit bodies are hashed and discarded
/// as they arrive. Retained bytes and the declared length also cover early EOF.
pub struct Request {
    declared: u32,
    digest: Digest,
    bytes: Option<Vec<u8>>,
    limits: Limits,
}

impl Request {
    pub fn read_from(stream: &mut impl Read, limits: Limits) -> io::Result<Self> {
        let mut prefix = [0; 4];
        stream.read_exact(&mut prefix)?;
        let declared = u32::from_le_bytes(prefix);
        let mut body = stream.take(u64::from(declared));
        let mut h = Sha256::default();
        h.update(FRAME_DOMAIN);
        let mut bytes = (declared <= limits.frame).then(Vec::new);
        let mut buf = [0; 8192];
        loop {
            match body.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    h.update(&buf[..n]);
                    if let Some(saved) = &mut bytes { saved.extend_from_slice(&buf[..n]); }
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
        Ok(Self { declared, digest: h.finish(), bytes, limits })
    }

    pub fn limits(&self) -> Limits { self.limits }

    pub fn declared(&self) -> u32 { self.declared }

    pub fn bytes(&self) -> Option<&[u8]> { self.bytes.as_deref() }

    pub fn inspect(&self, head: Digest) -> Inspection<'_> {
        inspect(self.bytes().unwrap_or_default(), self.digest, self.declared, head, self.limits, Identity::from_parts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::item::encode_item;
    use crate::syntax::{Access, Kind, Level, Term, Visibility};

    #[test]
    fn a_digest_collision_is_not_a_byte_duplicate() {
        let mut family = Item {
            universes: 0, posits: vec![], nodes: vec![],
            kind: Kind::Family {
                access: Access { visibility: Visibility::Shown, discriminator: None },
                params: vec![], indices: vec![], sort: Level::Zero, constructors: vec![],
            },
        };
        let a = encode_item(&family).unwrap();
        family.universes = 1;
        let b = encode_item(&family).unwrap();

        let mut def = Item {
            universes: 0, posits: vec![],
            nodes: vec![Term::Sort(Level::Zero), Term::Sort(Level::Succ(Box::new(Level::Zero)))],
            kind: Kind::Definition {
                access: Access { visibility: Visibility::Hidden, discriminator: None },
                signature: 0, body: 0,
            },
        };
        let c = encode_item(&def).unwrap();
        let Kind::Definition { body, .. } = &mut def.kind else { unreachable!() };
        *body = 1;
        let d = encode_item(&def).unwrap();
        assert_ne!(a.public, b.public);
        assert_eq!(c.public, d.public);
        assert_ne!(c.hidden, d.hidden);

        let fake = |_: &Digest, _: &[u8], _: &[u8]| Identity { face: [0; 32], root: [0; 32] };
        let parts: Vec<_> = [&a, &b, &c, &d].iter().map(|s|
            (s.public.as_slice(), s.hidden.as_slice())).collect();
        let (_, outcome) = admission(parts, vec![], Limits::default(), fake);
        let Outcome::Admission(valid) = outcome else { panic!("false duplicate") };
        assert_eq!(valid.items.len(), 4);
    }
}
