//! Canonical receipt and Lean evidence bodies (§12.2).
use crate::{identity::Identity, sha256::{hash, Digest}, store::ItemOutcome,
            wire::{count, Reader, Reason, Result}};

pub const CONE_BOUND: usize = 1 << 20;
pub const RECEIPT_DOMAIN: &[u8] = b"WEN-K0/receipt\0";
pub const LEAN_DOMAIN: &[u8] = b"WEN-K0/lean\0";

pub(crate) fn string(out: &mut Vec<u8>, text: &str) -> Result<()> {
    if text.len() > 4096 { return Err(Reason::Bound); }
    out.extend(count(text.len())?.to_le_bytes());
    out.extend_from_slice(text.as_bytes());
    Ok(())
}

pub(crate) fn reason(r: &mut Reader<'_>) -> Result<Option<Reason>> {
    let s = r.string()?;
    if !s.is_ascii() { return Err(Reason::Utf8); }
    if s.is_empty() { Ok(None) } else { Reason::from_code(&s).map(Some).ok_or(Reason::Tag) }
}

pub(crate) fn frame_status(code: Reason) -> Option<u8> {
    use Reason::*;
    match code {
        FrameTruncated | FrameOp | FrameEmpty | FrameSelection | FrameTrailing => Some(2),
        Size | Law => Some(3),
        Selection => Some(4),
        _ => None,
    }
}

pub(crate) fn outcome_byte(code: Option<Reason>) -> Result<u8> {
    if code.is_some_and(|c| c != Reason::Size && frame_status(c).is_some()) { return Err(Reason::Tag); }
    Ok(match ItemOutcome::from_reason(code) {
        ItemOutcome::Accept => 0, ItemOutcome::Malformed => 1, ItemOutcome::Rejected => 2,
        ItemOutcome::Unsupported => 3, ItemOutcome::Exhausted => 4,
    })
}

pub(crate) fn write_outcome(out: &mut Vec<u8>, code: Option<Reason>) -> Result<()> {
    out.push(outcome_byte(code)?);
    string(out, code.map_or("", Reason::code))
}
pub(crate) fn read_outcome(r: &mut Reader<'_>) -> Result<Option<Reason>> {
    let tag = r.byte()?;
    if tag > 4 { return Err(Reason::Tag); }
    let code = reason(r)?;
    if outcome_byte(code)? != tag { return Err(Reason::Tag); }
    Ok(code)
}

fn read_cone(r: &mut Reader<'_>, marker: bool) -> Result<Option<Vec<Identity>>> {
    let n = r.word()?;
    if marker && n == u32::MAX { return Ok(None); }
    if n as usize > CONE_BOUND { return Err(Reason::Bound); }
    let mut cone: Vec<Identity> = Vec::new();
    for _ in 0..n {
        let face = r.digest()?;
        if cone.last().is_some_and(|id| id.face >= face) { return Err(Reason::Noncanonical); }
        cone.push(Identity { face, root: r.digest()? });
    }
    Ok(Some(cone))
}

fn write_cone(out: &mut Vec<u8>, cone: Option<&[Identity]>, subject: Digest) -> Result<()> {
    let Some(cone) = cone else { out.extend(u32::MAX.to_le_bytes()); return Ok(()) };
    if cone.len() > CONE_BOUND { return Err(Reason::Bound); }
    if cone.windows(2).any(|p| p[0].face >= p[1].face) || cone.iter().any(|i| i.face == subject) {
        return Err(Reason::Noncanonical);
    }
    out.extend(count(cone.len())?.to_le_bytes());
    for id in cone { out.extend(id.face); out.extend(id.root); }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub law: Digest,
    pub subject: Identity,
    pub cone: Option<Vec<Identity>>,
    pub checker: String,
    pub version: String,
    pub reason: Option<Reason>,
    pub given: u64,
    pub used: u64,
    pub snapshot: Digest,
    pub manifest: Digest,
    pub frame: Digest,
    pub ordinal: u32,
    pub committed: bool,
}

impl Receipt {
    fn validate(&self) -> Result<()> {
        let marker = outcome_byte(self.reason)? == 1 || matches!(self.reason, Some(Reason::Size | Reason::Cone));
        if self.cone.is_none() != marker { return Err(Reason::Bound); }
        if self.used > self.given || (self.reason == Some(Reason::Fuel) && self.used != self.given) {
            return Err(Reason::Bound);
        }
        if self.committed && self.reason.is_some() { return Err(Reason::Flag); }
        Ok(())
    }

    pub fn body(&self) -> Result<Vec<u8>> {
        self.validate()?;
        let mut out = [self.law, self.subject.face, self.subject.root].concat();
        write_cone(&mut out, self.cone.as_deref(), self.subject.face)?;
        string(&mut out, &self.checker)?;
        string(&mut out, &self.version)?;
        write_outcome(&mut out, self.reason)?;
        out.extend(self.given.to_le_bytes());
        out.extend(self.used.to_le_bytes());
        out.extend(self.snapshot);
        out.extend(self.manifest);
        out.extend(self.frame);
        out.extend(self.ordinal.to_le_bytes());
        out.push(self.committed.into());
        Ok(out)
    }
    pub fn digest(&self) -> Result<Digest> {
        Ok(hash(&[RECEIPT_DOMAIN, &self.body()?].concat()))
    }
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        let mut r = Reader(bytes);
        let law = r.digest()?;
        let subject = Identity { face: r.digest()?, root: r.digest()? };
        let cone = read_cone(&mut r, true)?;
        if cone.iter().flatten().any(|id| id.face == subject.face) { return Err(Reason::Noncanonical); }
        let receipt = Self {
            law, subject, cone, checker: r.string()?, version: r.string()?, reason: read_outcome(&mut r)?,
            given: r.wide()?, used: r.wide()?, snapshot: r.digest()?, manifest: r.digest()?,
            frame: r.digest()?, ordinal: r.word()?, committed: r.flag()?,
        };
        r.finish()?;
        receipt.validate()?;
        Ok(receipt)
    }

    /// Compare all recorded fields except the two implementation-dependent fuel measurements.
    pub fn replay_equal(&self, other: &Self) -> bool {
        let mut other = other.clone();
        other.given = self.given;
        other.used = self.used;
        self == &other
    }

    pub fn committed_acceptance(&self) -> bool {
        self.committed && self.reason.is_none() && self.cone.is_some()
    }
    /// Necessary subset test only. A forged, truncated inner cone can pass.
    /// Use on receipts already authenticated by replay, or use
    /// [`Store::fits_outer`](crate::store::Store::fits_outer) for the exact
    /// selected dependency walk. Neither method authenticates the issuer.
    pub fn fits_outer(&self, outer: &Receipt) -> bool {
        let (Some(inner), Some(all)) = (&self.cone, &outer.cone) else { return false };
        self.committed_acceptance() && outer.committed_acceptance() && self.law == outer.law &&
            std::iter::once(&self.subject).chain(inner).all(|id| all.binary_search(id).is_ok())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanResult { Accepted, Rejected, Unfinished }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanEvidence {
    pub law: Digest,
    pub subject: Identity,
    pub cone: Vec<Identity>,
    pub exporter: String,
    pub version: String,
    pub toolchain: String,
    pub export_digest: Digest,
    pub opaque: bool,
    pub result: LeanResult,
}

impl LeanEvidence {
    pub fn body(&self) -> Result<Vec<u8>> {
        let mut out = [self.law, self.subject.face, self.subject.root].concat();
        write_cone(&mut out, Some(&self.cone), self.subject.face)?;
        for s in [&self.exporter, &self.version, &self.toolchain] { string(&mut out, s)?; }
        out.extend(self.export_digest);
        out.push(self.opaque.into());
        out.push(match self.result { LeanResult::Accepted => 0, LeanResult::Rejected => 1, LeanResult::Unfinished => 2 });
        Ok(out)
    }
    pub fn digest(&self) -> Result<Digest> { Ok(hash(&[LEAN_DOMAIN, &self.body()?].concat())) }
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        let mut r = Reader(bytes);
        let law = r.digest()?;
        let subject = Identity { face: r.digest()?, root: r.digest()? };
        let cone = read_cone(&mut r, false)?.ok_or(Reason::Bound)?;
        if cone.iter().any(|id| id.face == subject.face) { return Err(Reason::Noncanonical); }
        let evidence = Self {
            law, subject, cone, exporter: r.string()?, version: r.string()?, toolchain: r.string()?,
            export_digest: r.digest()?, opaque: r.flag()?,
            result: match r.byte()? { 0 => LeanResult::Accepted, 1 => LeanResult::Rejected,
                2 => LeanResult::Unfinished, _ => return Err(Reason::Tag) },
        };
        r.finish()?;
        Ok(evidence)
    }
}
