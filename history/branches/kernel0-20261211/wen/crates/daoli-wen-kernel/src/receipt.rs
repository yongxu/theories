//! Receipts and Lean evidence (SPEC-0 §12.2, rules 12.3, 12.12): their bodies,
//! their digests, their decoders, and what replay compares.
//!
//! A receipt binds the law, the item's face and root (its subject: always the
//! submitted item's own, rule 8.23 item 5), and the dependency cone under the
//! selection (or the marker "not listed" for malformed, `unsupported.size` and
//! `unsupported.cone`, rule 8.23 item 8); then the checker's name and version,
//! the outcome and reason, the two budget fields (recorded, never checked),
//! the snapshot head, the manifest, the frame digest, the ordinal in the
//! manifest and whether it was committed.
//!
//! The decoders refuse every body that the field definitions of §12.2 make
//! impossible (the rulings of the two keys' comparison, to be written into
//! revision 4), and the encoders refuse to write what the decoders refuse:
//! `body` and `digest` are fallible, and every body they return reads back.

use crate::bytes::{put_string, put_u32, put_u64, Reader};
use crate::law::{Digest, CONE_UNLISTED, D_LEAN, D_RECEIPT, MAX_CONE};
use crate::reason::{Outcome, Reason};
use crate::sha256::Sha256;

/// A receipt's outcome byte (§12.2): acceptance or one of the four outcomes
/// of rule 2.5.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReceiptOutcome {
    Accept,
    Malformed,
    Refused,
    Unsupported,
    Exhausted,
}

impl ReceiptOutcome {
    pub fn byte(self) -> u8 {
        match self {
            ReceiptOutcome::Accept => 0x00,
            ReceiptOutcome::Malformed => 0x01,
            ReceiptOutcome::Refused => 0x02,
            ReceiptOutcome::Unsupported => 0x03,
            ReceiptOutcome::Exhausted => 0x04,
        }
    }

    pub fn from_byte(b: u8) -> Option<ReceiptOutcome> {
        Some(match b {
            0x00 => ReceiptOutcome::Accept,
            0x01 => ReceiptOutcome::Malformed,
            0x02 => ReceiptOutcome::Refused,
            0x03 => ReceiptOutcome::Unsupported,
            0x04 => ReceiptOutcome::Exhausted,
            _ => return None,
        })
    }

    /// The outcome of a check: acceptance, or the outcome of its reason.
    pub fn of(result: Result<(), Reason>) -> ReceiptOutcome {
        match result {
            Ok(()) => ReceiptOutcome::Accept,
            Err(r) => match r.outcome() {
                Outcome::Malformed => ReceiptOutcome::Malformed,
                Outcome::Refused => ReceiptOutcome::Refused,
                Outcome::Unsupported => ReceiptOutcome::Unsupported,
                Outcome::Exhausted => ReceiptOutcome::Exhausted,
            },
        }
    }

    /// As the vectors write it: `accept`, `malformed`, `rejected`,
    /// `unsupported`, `exhausted`.
    pub fn word(self) -> &'static str {
        match self {
            ReceiptOutcome::Accept => "accept",
            ReceiptOutcome::Malformed => "malformed",
            ReceiptOutcome::Refused => "rejected",
            ReceiptOutcome::Unsupported => "unsupported",
            ReceiptOutcome::Exhausted => "exhausted",
        }
    }
}

/// Whether `reason` may stand beside `outcome` (§12.2, and the ruling of the
/// two keys' comparison that revision 4 will write): acceptance has the empty
/// reason; every other outcome an item-level code of the vectors README §2.6
/// whose outcome is that one. Anything else (an unknown code, a frame-level
/// code, a reason on acceptance, none on another outcome, a reason of another
/// outcome) is `malformed.tag`. `unsupported.size` is a code of both tables
/// and is read as the item-level one. Used for receipts and probe answers.
pub(crate) fn check_reason(outcome: ReceiptOutcome, reason: &str) -> Result<(), Reason> {
    let fits = match outcome {
        ReceiptOutcome::Accept => reason.is_empty(),
        o => Reason::from_code(reason).is_some_and(|r| ReceiptOutcome::of(Err(r)) == o),
    };
    if fits {
        Ok(())
    } else {
        Err(Reason::Tag)
    }
}

/// The shortest receipt body: three digests, a cone count, two empty
/// strings, the outcome, an empty reason, two budgets, three digests, the
/// ordinal and the committed byte.
pub(crate) const MIN_RECEIPT_BODY: usize = 96 + 4 + 4 + 4 + 1 + 4 + 16 + 96 + 4 + 1;

/// How many records of at least `min_size` bytes each to reserve room for,
/// when a count read from the input says `count` and `remaining` bytes are
/// left: never more than those bytes could hold, so that a count reserves
/// nothing the input has not paid for (review of the third slice, finding 8).
pub(crate) fn reserve_for(count: u32, remaining: usize, min_size: usize) -> usize {
    (count as usize).min(remaining / min_size.max(1))
}

/// A string of at most `u32::MAX` bytes; a longer one has no encoding at all
/// (`malformed.bound`, as for any string above the bound). At most
/// [`crate::law::MAX_STRING`] is the decoder's check.
fn put_checked_string(out: &mut Vec<u8>, s: &str) -> Result<(), Reason> {
    if u32::try_from(s.len()).is_err() {
        return Err(Reason::Bound);
    }
    put_string(out, s);
    Ok(())
}

/// A listed cone, as written: its count (more than `2²⁰` is refused before
/// anything is written, as the decoder refuses the count first), then the
/// pairs as given.
fn put_cone(out: &mut Vec<u8>, pairs: &[(Digest, Digest)]) -> Result<(), Reason> {
    if pairs.len() > MAX_CONE as usize {
        return Err(Reason::Bound);
    }
    put_u32(out, pairs.len() as u32);
    for (f, r) in pairs {
        out.extend_from_slice(&f.0);
        out.extend_from_slice(&r.0);
    }
    Ok(())
}

/// A receipt's dependency cone (§12.2): the (face, root) pairs under the
/// selection, ascending by face; or the marker "not listed".
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Cone {
    Listed(Vec<(Digest, Digest)>),
    Unlisted,
}

impl Cone {
    /// Whether this outcome's receipt writes the marker (rule 8.23 item 8):
    /// malformed, `unsupported.size` and `unsupported.cone`.
    pub fn unlisted_for(outcome: ReceiptOutcome, reason: &str) -> bool {
        outcome == ReceiptOutcome::Malformed
            || (outcome == ReceiptOutcome::Unsupported
                && (reason == Reason::Size.code() || reason == Reason::Cone.code()))
    }

    fn encode(&self, out: &mut Vec<u8>) -> Result<(), Reason> {
        match self {
            Cone::Unlisted => {
                put_u32(out, CONE_UNLISTED);
                Ok(())
            }
            Cone::Listed(pairs) => put_cone(out, pairs),
        }
    }

    /// The cone field of a record whose subject's face is `own`; `marker`
    /// allows `0xFFFFFFFF` (receipts only). A count above `2²⁰` that is not
    /// an allowed marker is `malformed.bound`; a face not above the one
    /// before it, or the subject's own face (§12.2: "条目自己的面不列入"), is
    /// `malformed.noncanonical`, decided as each face is read.
    fn decode(r: &mut Reader, marker: bool, own: &Digest) -> Result<Cone, Reason> {
        let d = r.u32()?;
        if d == CONE_UNLISTED && marker {
            return Ok(Cone::Unlisted);
        }
        if d > MAX_CONE {
            return Err(Reason::Bound);
        }
        let mut pairs: Vec<(Digest, Digest)> = Vec::with_capacity(reserve_for(d, r.remaining(), 64));
        for _ in 0..d {
            let f = r.digest()?;
            if pairs.last().is_some_and(|(p, _)| *p >= f) || f == *own {
                return Err(Reason::Noncanonical);
            }
            let root = r.digest()?;
            pairs.push((f, root));
        }
        Ok(Cone::Listed(pairs))
    }
}

/// A receipt (§12.2). `reason` is empty on acceptance; otherwise an item-level
/// reason code (README §2.6) of the outcome.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Receipt {
    pub law_id: Digest,
    pub face: Digest,
    pub root: Digest,
    pub cone: Cone,
    pub checker: String,
    pub version: String,
    pub outcome: ReceiptOutcome,
    pub reason: String,
    /// The budget left when this item's check began: recorded, not checked.
    pub given: u64,
    /// The budget this item used: recorded, not checked; at most `given`,
    /// and equal to it when the outcome is `exhausted.fuel`.
    pub used: u64,
    pub snapshot_head: Digest,
    pub manifest: Digest,
    pub frame: Digest,
    pub ordinal: u32,
    pub committed: bool,
}

impl Receipt {
    /// The fields in order, unchecked but for what cannot be written at all.
    fn write(&self) -> Result<Vec<u8>, Reason> {
        let mut out = Vec::with_capacity(MIN_RECEIPT_BODY);
        out.extend_from_slice(&self.law_id.0);
        out.extend_from_slice(&self.face.0);
        out.extend_from_slice(&self.root.0);
        self.cone.encode(&mut out)?;
        put_checked_string(&mut out, &self.checker)?;
        put_checked_string(&mut out, &self.version)?;
        out.push(self.outcome.byte());
        put_checked_string(&mut out, &self.reason)?;
        put_u64(&mut out, self.given);
        put_u64(&mut out, self.used);
        out.extend_from_slice(&self.snapshot_head.0);
        out.extend_from_slice(&self.manifest.0);
        out.extend_from_slice(&self.frame.0);
        put_u32(&mut out, self.ordinal);
        out.push(self.committed as u8);
        Ok(out)
    }

    /// The receipt body (§12.2). Refuses, with the decoder's reason, every
    /// receipt that [`Receipt::decode`] would refuse: the encoder never
    /// writes a body that does not read back.
    pub fn body(&self) -> Result<Vec<u8>, Reason> {
        let out = self.write()?;
        Receipt::decode(&out)?;
        Ok(out)
    }

    /// Whether this receipt is one the format can carry: `Ok` exactly when
    /// [`Receipt::body`] writes it.
    pub fn validate(&self) -> Result<(), Reason> {
        self.body().map(drop)
    }

    /// `SHA-256(D_RECEIPT ‖ body)`; refused as [`Receipt::body`] is.
    pub fn digest(&self) -> Result<Digest, Reason> {
        let mut h = Sha256::new();
        h.update(D_RECEIPT);
        h.update(&self.body()?);
        Ok(Digest(h.finalize()))
    }

    /// Decode a receipt body (§12.2). Each check is made as soon as the
    /// fields it reads have been read, in the order of the fields, and the
    /// first that fails is the reason:
    ///
    /// 1. the cone count: above `2²⁰` and not the marker, `malformed.bound`;
    ///    a listed face not above the previous one, or the subject's own
    ///    face, `malformed.noncanonical`;
    /// 2. the checker's name and version: above 4 096 bytes
    ///    `malformed.bound`, not UTF-8 `malformed.utf8`;
    /// 3. the outcome byte outside its list: `malformed.tag`;
    /// 4. the reason: above 4 096 bytes `malformed.bound`, not ASCII
    ///    `malformed.utf8`, not a reason the outcome allows (see
    ///    `check_reason`) `malformed.tag`;
    /// 5. the marker on another outcome, or a listed cone on malformed,
    ///    `unsupported.size` or `unsupported.cone`: `malformed.bound`;
    /// 6. `used` above `given`, or `exhausted.fuel` with `used` other than
    ///    `given`: `malformed.bound`;
    /// 7. the committed byte outside `00`, `01`, or committed on anything
    ///    but acceptance: `malformed.flag`;
    ///
    /// and wherever the bytes end early `malformed.truncated`, after the last
    /// field `malformed.trailing`.
    pub fn decode(body: &[u8]) -> Result<Receipt, Reason> {
        let mut r = Reader::new(body);
        let law_id = r.digest()?;
        let face = r.digest()?;
        let root = r.digest()?;
        let cone = Cone::decode(&mut r, true, &face)?;
        let checker = r.string()?;
        let version = r.string()?;
        let outcome = ReceiptOutcome::from_byte(r.u8()?).ok_or(Reason::Tag)?;
        let reason = r.string()?;
        if !reason.is_ascii() {
            return Err(Reason::Utf8);
        }
        check_reason(outcome, &reason)?;
        if (cone == Cone::Unlisted) != Cone::unlisted_for(outcome, &reason) {
            return Err(Reason::Bound);
        }
        let given = r.u64()?;
        let used = r.u64()?;
        if used > given || (reason == Reason::Fuel.code() && used != given) {
            return Err(Reason::Bound);
        }
        let snapshot_head = r.digest()?;
        let manifest = r.digest()?;
        let frame = r.digest()?;
        let ordinal = r.u32()?;
        let committed = match r.u8()? {
            0x00 => false,
            0x01 => true,
            _ => return Err(Reason::Flag),
        };
        if committed && outcome != ReceiptOutcome::Accept {
            return Err(Reason::Flag);
        }
        r.finish()?;
        Ok(Receipt {
            law_id,
            face,
            root,
            cone,
            checker,
            version,
            outcome,
            reason,
            given,
            used,
            snapshot_head,
            manifest,
            frame,
            ordinal,
            committed,
        })
    }

    /// Whether replay would recognise `other` as this receipt: every field
    /// equal but the two budget fields, which are recorded and not checked
    /// (rule 12.3). Only for receipts that are each valid
    /// ([`Receipt::validate`]): replay checks the receipt it is given before
    /// it compares, so an impossible pair of budgets never replays.
    pub fn replay_equal(&self, other: &Receipt) -> bool {
        let mut a = self.clone();
        a.given = other.given;
        a.used = other.used;
        a == *other
    }

    /// Whether this receipt can be evidence at all (rule 12.3): an accepted,
    /// committed receipt with a listed cone. (Being evidence also needs its
    /// provenance: written by the store at commit, or replayed.)
    pub fn counts_as_evidence(&self) -> bool {
        self.outcome == ReceiptOutcome::Accept && self.committed && matches!(self.cone, Cone::Listed(_))
    }
}

/// The result byte of a Lean evidence (§12.2, rule 12.12).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LeanResult {
    /// `0x00`: Lean ran to the end and accepted.
    Accepted,
    /// `0x01`: Lean ran to the end and did not accept.
    NotAccepted,
    /// `0x02`: Lean did not finish; this proves nothing and is not evidence.
    Unfinished,
}

/// A Lean evidence (rule 12.12, §12.2's second table): another kind of record,
/// not a receipt.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LeanEvidence {
    pub law_id: Digest,
    pub face: Digest,
    pub root: Digest,
    /// Always listed: a Lean evidence has no marker.
    pub cone: Vec<(Digest, Digest)>,
    pub exporter: String,
    pub exporter_version: String,
    pub toolchain: String,
    /// SHA-256 of the export text's UTF-8 bytes.
    pub export_digest: Digest,
    pub opaque: bool,
    pub result: LeanResult,
}

impl LeanEvidence {
    fn write(&self) -> Result<Vec<u8>, Reason> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.law_id.0);
        out.extend_from_slice(&self.face.0);
        out.extend_from_slice(&self.root.0);
        put_cone(&mut out, &self.cone)?;
        put_checked_string(&mut out, &self.exporter)?;
        put_checked_string(&mut out, &self.exporter_version)?;
        put_checked_string(&mut out, &self.toolchain)?;
        out.extend_from_slice(&self.export_digest.0);
        out.push(self.opaque as u8);
        out.push(match self.result {
            LeanResult::Accepted => 0x00,
            LeanResult::NotAccepted => 0x01,
            LeanResult::Unfinished => 0x02,
        });
        Ok(out)
    }

    /// The evidence body (§12.2's second table). Refuses, with the decoder's
    /// reason, every evidence [`LeanEvidence::decode`] would refuse: a cone
    /// above `2²⁰` faces, not strictly ascending or listing the subject's own
    /// face, a string above 4 096 bytes.
    pub fn body(&self) -> Result<Vec<u8>, Reason> {
        let out = self.write()?;
        LeanEvidence::decode(&out)?;
        Ok(out)
    }

    /// `Ok` exactly when [`LeanEvidence::body`] writes it.
    pub fn validate(&self) -> Result<(), Reason> {
        self.body().map(drop)
    }

    /// `SHA-256(D_LEAN ‖ body)`; refused as [`LeanEvidence::body`] is.
    pub fn digest(&self) -> Result<Digest, Reason> {
        let mut h = Sha256::new();
        h.update(D_LEAN);
        h.update(&self.body()?);
        Ok(Digest(h.finalize()))
    }

    /// Decode a Lean evidence body, in the order of its fields: as a
    /// receipt's cone, but the marker is not allowed (`0xFFFFFFFF` is above
    /// `2²⁰`: `malformed.bound`), a listed face not above the previous one or
    /// the subject's own face `malformed.noncanonical`; the three strings as
    /// a receipt's; an opacity byte outside `00`, `01` `malformed.flag`; a
    /// result byte outside `00`–`02` `malformed.tag`.
    pub fn decode(body: &[u8]) -> Result<LeanEvidence, Reason> {
        let mut r = Reader::new(body);
        let law_id = r.digest()?;
        let face = r.digest()?;
        let root = r.digest()?;
        let Cone::Listed(cone) = Cone::decode(&mut r, false, &face)? else {
            unreachable!("no marker without permission")
        };
        let exporter = r.string()?;
        let exporter_version = r.string()?;
        let toolchain = r.string()?;
        let export_digest = r.digest()?;
        let opaque = match r.u8()? {
            0x00 => false,
            0x01 => true,
            _ => return Err(Reason::Flag),
        };
        let result = match r.u8()? {
            0x00 => LeanResult::Accepted,
            0x01 => LeanResult::NotAccepted,
            0x02 => LeanResult::Unfinished,
            _ => return Err(Reason::Tag),
        };
        r.finish()?;
        Ok(LeanEvidence {
            law_id,
            face,
            root,
            cone,
            exporter,
            exporter_version,
            toolchain,
            export_digest,
            opaque,
            result,
        })
    }

    /// Replay recomputes every field, the opacity bit included (rule 12.12).
    pub fn replay_equal(&self, other: &LeanEvidence) -> bool {
        self == other
    }

    /// Only a completed acceptance can stand in a badge's Lean column.
    pub fn counts_as_evidence(&self) -> bool {
        self.result == LeanResult::Accepted
    }
}
