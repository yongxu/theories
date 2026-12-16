//! A store for one law, and its operations (SPEC-0 rules 8.5, 8.6, 8.22–8.24,
//! 12.3, 12.11; §8.3.6, §8.3.8, §12.2, §12.3).
//!
//! One operation on the wire is one request, `u32 L ‖ frame`, and one reply,
//! `u64 M ‖ body` (rule 8.24). The store reads the frame (`frame::read`, rule
//! 8.24 items 1–5); an admission then takes
//!
//! 1. the byte step over every item, in manifest order: lengths against the
//!    limits (`unsupported.size`, nothing decoded), then decoding to the end;
//!    only after every item, duplicates (two items with both parts byte for
//!    byte the same: `malformed.manifest-duplicate` on the later one);
//! 2. the explicit selections: each (face, root) must be in the snapshot, or
//!    the operation is refused (`refused.selection`, a status, no receipt);
//! 3. the library step, item by item against the snapshot plus the items
//!    staged earlier in the frame: (b) the cone under the selection function
//!    and its bound (`unsupported.cone`), then (a) resolution, (c) unresolved
//!    references, (d) cycles over the union of all roots (rule 8.22), (e)
//!    bytes, not digests (`refused.collision`), (f) typing, posit set,
//!    discriminator;
//!
//! and either commits everything in one step (the items, the new head, the
//! frame and every receipt into the append-only log) or leaves the store
//! exactly as it was and writes the failure, with its frame and receipts,
//! into the attempt log outside the store, keyed by (snapshot head, frame
//! digest). A probe answers on the snapshot and changes nothing.
//!
//! The commit boundary: an operation is first decided on the snapshot
//! without changing anything (`decide`), giving the reply and its effect (a
//! commit, an attempt, or nothing), and the effect is then applied (`apply`).
//! A [`Store`] is the store held in memory; [`crate::journal::DurableStore`]
//! puts a durable journal between the two, so that `Committed` is answered
//! only after the complete record is on disk.
//!
//! The selection function (rule 8.23 item 5): for the item at ordinal j and
//! a face G on its cone, a valid explicit choice; otherwise the earliest root
//! of G in the snapshot; otherwise the earliest root of G staged earlier in
//! the frame. A receipt's subject is always the submitted item's own face and
//! root.
//!
//! The checker a store runs is this crate: every receipt names
//! [`CHECKER_NAME`] and a version computed from this crate's version, the law
//! and the limits the store enforces ([`Checker::this`]); no caller supplies
//! either string.

use std::collections::BTreeMap;

use crate::budget::Fuel;
use crate::bytes::{put_string, put_u32, put_u64, Reader};
use crate::codec::Limits;
use crate::env::{Decoded, Environment};
use crate::frame::{self, Body, FrameReason, Op};
use crate::law::{self, Digest, LAW, MAX_CONE, MIN_FRAME_LIMIT, MIN_PART_LIMIT};
use crate::probe::{self, ProbeAnswer};
use crate::reason::Reason;
use crate::receipt::{reserve_for, Cone, Receipt, ReceiptOutcome, MIN_RECEIPT_BODY};

/// This implementation's length limits for one operation (rule 8.20): the
/// two parts of an item, a probe record, and a whole frame. Each must be at
/// least the law's lower bound (rule 8.20 item 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpLimits {
    pub item: Limits,
    pub probe: usize,
    pub frame: usize,
}

impl OpLimits {
    pub const DEFAULT: OpLimits = OpLimits {
        item: Limits::DEFAULT,
        probe: 1 << 24,
        frame: 1 << 26,
    };

    /// Whether every limit is at least the law's lower bound.
    pub fn conforms(&self) -> bool {
        self.item.max_public >= MIN_PART_LIMIT
            && self.item.max_hidden >= MIN_PART_LIMIT
            && self.probe >= MIN_PART_LIMIT
            && self.frame >= MIN_FRAME_LIMIT
    }
}

impl Default for OpLimits {
    fn default() -> Self {
        OpLimits::DEFAULT
    }
}

/// The name every receipt of this checker writes (§12.2): a constant of this
/// crate.
pub const CHECKER_NAME: &str = "daoli-wen-kernel";

/// The checker's name and version, as every receipt writes them (§12.2).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Checker {
    pub name: String,
    pub version: String,
}

impl Checker {
    /// This crate as a checker with these limits: [`CHECKER_NAME`], and a
    /// version that states this crate's version, its law and its
    /// implementation limits (§12.2: "写明它的实现上限"). A function of this
    /// crate and of the limits the store actually enforces; two stores with
    /// different limits are two checker versions.
    pub fn this(limits: &OpLimits) -> Checker {
        Checker {
            name: CHECKER_NAME.into(),
            version: format!(
                "{} (law {}r{}{}; limits: public {}, hidden {}, probe {}, frame {} bytes; nesting {}; \
                 imax parameters {}; computed level depth {}; answer records within the probe limit)",
                env!("CARGO_PKG_VERSION"),
                LAW.number,
                LAW.revision,
                if LAW.frozen { " frozen" } else { "" },
                limits.item.max_public,
                limits.item.max_hidden,
                limits.probe,
                limits.frame,
                crate::budget::MAX_NESTING,
                crate::budget::MAX_IMAX_PARAMS,
                crate::budget::MAX_COMPUTED_LEVEL_DEPTH,
            ),
        }
    }
}

/// An operation's status (rule 8.24).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    /// `0x00`: every item accepted and the whole admission committed.
    Committed,
    /// `0x01`: an item was not accepted; the store is unchanged.
    ItemStop,
    /// `0x02`: the frame is malformed.
    FrameMalformed,
    /// `0x03`: the frame is longer than the limit, or of another law.
    FrameUnsupported,
    /// `0x04`: an explicit selection names a (face, root) not in the snapshot.
    FrameRefused,
    /// `0x05`: a probe answered.
    ProbeAnswered,
}

impl Status {
    pub fn byte(self) -> u8 {
        match self {
            Status::Committed => 0x00,
            Status::ItemStop => 0x01,
            Status::FrameMalformed => 0x02,
            Status::FrameUnsupported => 0x03,
            Status::FrameRefused => 0x04,
            Status::ProbeAnswered => 0x05,
        }
    }

    pub fn from_byte(b: u8) -> Option<Status> {
        Some(match b {
            0x00 => Status::Committed,
            0x01 => Status::ItemStop,
            0x02 => Status::FrameMalformed,
            0x03 => Status::FrameUnsupported,
            0x04 => Status::FrameRefused,
            0x05 => Status::ProbeAnswered,
            _ => return None,
        })
    }

    /// As the vectors write it.
    pub fn word(self) -> &'static str {
        match self {
            Status::Committed => "committed",
            Status::ItemStop => "item-stop",
            Status::FrameMalformed => "frame-malformed",
            Status::FrameUnsupported => "frame-unsupported",
            Status::FrameRefused => "frame-refused",
            Status::ProbeAnswered => "probe-answered",
        }
    }

    pub(crate) fn of(reason: FrameReason) -> Status {
        match reason {
            FrameReason::Size | FrameReason::Law => Status::FrameUnsupported,
            FrameReason::Refused => Status::FrameRefused,
            _ => Status::FrameMalformed,
        }
    }

    /// Whether `reason` is the reason this status carries (rule 8.24's
    /// table): empty for committed, an item stop and an answered probe; a
    /// frame-level code of this status otherwise.
    fn allows(self, reason: &str) -> bool {
        match self {
            Status::Committed | Status::ItemStop | Status::ProbeAnswered => reason.is_empty(),
            _ => FrameReason::from_code(reason).is_some_and(|r| Status::of(r) == self),
        }
    }
}

/// What a reply carries after its envelope (rule 8.24).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Payload {
    /// The frame-level statuses carry nothing.
    None,
    /// The new head and every item's receipt, in manifest order.
    Committed { new_head: Digest, receipts: Vec<Receipt> },
    /// The library step stopped: the staged items' receipts, then the
    /// stopping item's; the byte step stopped: that item's receipt only.
    Stopped(Vec<Receipt>),
    /// A probe's answer (§12.3).
    Probe(ProbeAnswer),
}

/// One operation's reply (rule 8.24): `u8 status ‖ reason ‖ frame digest ‖
/// snapshot head ‖ payload`. Not hashed (its receipts are).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    pub status: Status,
    /// A frame-level reason code; empty for `Committed`, `ItemStop` and
    /// `ProbeAnswered`.
    pub reason: String,
    pub frame_digest: Digest,
    /// The store's head when the operation began; 32 zero bytes when the law
    /// identifier was not read (rule 8.24 items 1–3) or is not this store's.
    pub snapshot_head: Digest,
    pub payload: Payload,
}

fn receipts_body(out: &mut Vec<u8>, rs: &[Receipt]) -> Result<(), Reason> {
    put_u32(out, u32::try_from(rs.len()).map_err(|_| Reason::Bound)?);
    for r in rs {
        let b = r.body()?;
        // A receipt body fits a u32 (rule 8.20 item 2).
        put_u32(out, b.len() as u32);
        out.extend_from_slice(&b);
    }
    Ok(())
}

/// The receipts of a reply with this status, checked as they are read: at
/// least one (`malformed.bound`); committed exactly in a committed reply
/// (`malformed.flag`); in an item stop, every receipt but the last an
/// acceptance and the last not (`malformed.tag`). Room is reserved only for
/// receipts the remaining bytes can hold.
fn read_receipts(r: &mut Reader, status: Status) -> Result<Vec<Receipt>, Reason> {
    let n = r.u32()?;
    if n == 0 {
        return Err(Reason::Bound);
    }
    let mut out = Vec::with_capacity(reserve_for(n, r.remaining(), 4 + MIN_RECEIPT_BODY));
    for i in 0..n {
        let len = r.u32()?;
        let receipt = Receipt::decode(r.take(len as usize)?)?;
        if receipt.committed != (status == Status::Committed) {
            return Err(Reason::Flag);
        }
        let last = i + 1 == n;
        if status == Status::ItemStop && (receipt.outcome == ReceiptOutcome::Accept) == last {
            return Err(Reason::Tag);
        }
        out.push(receipt);
    }
    Ok(out)
}

impl Reply {
    /// The reply body (rule 8.24). Refuses, with the decoder's reason, every
    /// reply that [`Reply::decode_body`] would refuse: a payload of another
    /// status (`malformed.tag`), a reason the status does not carry, an
    /// impossible receipt or list of receipts, an impossible probe answer.
    pub fn body(&self) -> Result<Vec<u8>, Reason> {
        if u32::try_from(self.reason.len()).is_err() {
            return Err(Reason::Bound);
        }
        let mut out = vec![self.status.byte()];
        put_string(&mut out, &self.reason);
        out.extend_from_slice(&self.frame_digest.0);
        out.extend_from_slice(&self.snapshot_head.0);
        match (self.status, &self.payload) {
            (Status::Committed, Payload::Committed { new_head, receipts }) => {
                out.extend_from_slice(&new_head.0);
                receipts_body(&mut out, receipts)?;
            }
            (Status::ItemStop, Payload::Stopped(receipts)) => receipts_body(&mut out, receipts)?,
            (Status::ProbeAnswered, Payload::Probe(a)) => out.extend_from_slice(&a.encode()?),
            (Status::FrameMalformed | Status::FrameUnsupported | Status::FrameRefused, Payload::None) => {}
            _ => return Err(Reason::Tag),
        }
        Reply::decode_body(&out)?;
        Ok(out)
    }

    /// `u64 M ‖ body` (rule 8.24); refused as [`Reply::body`] is.
    pub fn wire(&self) -> Result<Vec<u8>, Reason> {
        let body = self.body()?;
        let mut out = Vec::with_capacity(8 + body.len());
        put_u64(&mut out, body.len() as u64);
        out.extend_from_slice(&body);
        Ok(out)
    }

    /// Read a reply body. A probe answer's payload is kept as bytes
    /// ([`crate::probe::ProbePayload::Raw`]): its reading depends on the
    /// operation, which the reply does not carry.
    ///
    /// SPEC? Rule 8.24 names no reason code for a reply that is not well
    /// formed (a reply is read by clients, not by the checker); read as for
    /// receipts, and in the order of the fields: a status byte outside its
    /// list is `malformed.tag`; the reason above 4 096 bytes
    /// `malformed.bound`, not ASCII `malformed.utf8`, not the reason the
    /// status carries `malformed.tag`; the receipts as `read_receipts` says
    /// (none: `malformed.bound`; a committed flag that disagrees with the
    /// status: `malformed.flag`; an item stop whose receipts are not
    /// acceptances followed by one non-acceptance: `malformed.tag`), each by
    /// [`Receipt::decode`]; a probe answer by [`ProbeAnswer::decode`].
    pub fn decode_body(body: &[u8]) -> Result<Reply, Reason> {
        let mut r = Reader::new(body);
        let status = Status::from_byte(r.u8()?).ok_or(Reason::Tag)?;
        let reason = r.string()?;
        if !reason.is_ascii() {
            return Err(Reason::Utf8);
        }
        if !status.allows(&reason) {
            return Err(Reason::Tag);
        }
        let frame_digest = r.digest()?;
        let snapshot_head = r.digest()?;
        let payload = match status {
            Status::Committed => {
                let new_head = r.digest()?;
                Payload::Committed {
                    new_head,
                    receipts: read_receipts(&mut r, status)?,
                }
            }
            Status::ItemStop => Payload::Stopped(read_receipts(&mut r, status)?),
            Status::ProbeAnswered => {
                let rest = r.take(r.remaining())?;
                Payload::Probe(ProbeAnswer::decode(rest, None)?)
            }
            _ => Payload::None,
        };
        r.finish()?;
        Ok(Reply {
            status,
            reason,
            frame_digest,
            snapshot_head,
            payload,
        })
    }
}

/// The two preimages of a digest collision (rule 8.6): the stored bytes and
/// the new ones, each as (public part, hidden part).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Collision {
    pub stored: (Vec<u8>, Vec<u8>),
    pub new: (Vec<u8>, Vec<u8>),
}

/// A failed operation, kept outside the store only to reproduce it (rule
/// 8.23 item 7): keyed by (snapshot head, frame digest); several attempts
/// may share a key, each is kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attempt {
    pub snapshot_head: Digest,
    pub frame_digest: Digest,
    /// The received frame bytes; `None` for a frame over the frame limit,
    /// which is not read.
    pub frame: Option<Vec<u8>>,
    /// The outer length `L`, when the frame was over the limit or the stream
    /// ended before `L` bytes (without it the attempt cannot be reproduced).
    pub wire_length: Option<u32>,
    /// The manifest, when the frame got that far (rule 8.24, "清单何时存在").
    pub manifest: Option<Digest>,
    pub status: Status,
    /// The frame-level reason; empty for an item stop.
    pub reason: String,
    /// The receipts of the reply (committed `0x00`): none for frame-level
    /// failures.
    pub receipts: Vec<Receipt>,
    pub collision: Option<Collision>,
}

/// One committed admission in the store's append-only log (rule 8.23 item 6):
/// the frame's bytes (its selection and budget with it), the head before and
/// after, and every receipt (committed `0x01`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Commit {
    pub head_before: Digest,
    pub head_after: Digest,
    pub frame_digest: Digest,
    pub frame: Vec<u8>,
    pub manifest: Digest,
    pub receipts: Vec<Receipt>,
}

/// What an operation, once decided, does to the store.
#[derive(Clone, Debug)]
pub(crate) enum Effect {
    /// A probe: nothing.
    None,
    /// A failure: one more attempt in the attempt log.
    Attempt(Attempt),
    /// A commit: the log entry, and the item table after it.
    Commit(Box<(Commit, Environment)>),
}

/// Why a receipt does not replay (rule 12.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayError {
    /// The receipt is not one the format can carry ([`Receipt::validate`]);
    /// an impossible receipt never replays.
    Malformed(Reason),
    /// Named another checker or version than this store's.
    OtherChecker,
    /// Of another law.
    OtherLaw,
    /// The snapshot head is not `head₀` nor a head this store's log reached.
    NoSuchHead,
    /// No frame bytes were supplied, and none with this digest are in this
    /// store's log or attempt log.
    NoSuchFrame,
    /// The supplied frame bytes do not have the receipt's frame digest.
    FrameDigest,
    /// Replaying the log up to the snapshot head did not give that head.
    Diverged,
    /// The replayed operation has no receipt with this ordinal.
    NoSuchReceipt,
    /// The replayed receipt differs in a field replay checks.
    Differs(Box<Receipt>),
}

/// A store of law 1 revision 3 ([`LAW`]) held in memory: the item table, the
/// head chain, the log of committed admissions and the attempt log. It
/// lasts as long as the value; [`crate::journal::DurableStore`] is the same
/// store behind a durable journal.
#[derive(Clone, Debug)]
pub struct Store {
    checker: Checker,
    limits: OpLimits,
    law_id: Digest,
    env: Environment,
    head: Digest,
    log: Vec<Commit>,
    attempts: Vec<Attempt>,
    cone_bound: u32,
}

impl Store {
    /// An empty store held in memory, run by this crate's checker with
    /// these limits ([`Checker::this`]). Panics if a limit is below the
    /// law's lower bound (rule 8.20 item 5).
    pub fn new(limits: OpLimits) -> Store {
        assert!(limits.conforms(), "limits below the lower bounds of rule 8.20 item 5: {limits:?}");
        let law_id = LAW.id();
        Store {
            checker: Checker::this(&limits),
            limits,
            law_id,
            env: Environment::with_limits(limits.item),
            head: law::head0(&law_id),
            log: Vec::new(),
            attempts: Vec::new(),
            cone_bound: MAX_CONE,
        }
    }

    /// The store's head (§8.3.6): `head₀` when empty.
    pub fn head(&self) -> Digest {
        self.head
    }

    pub fn checker(&self) -> &Checker {
        &self.checker
    }

    pub fn limits(&self) -> OpLimits {
        self.limits
    }

    /// The item table.
    pub fn environment(&self) -> &Environment {
        &self.env
    }

    /// The committed admissions, oldest first.
    pub fn log(&self) -> &[Commit] {
        &self.log
    }

    /// The failed operations, oldest first.
    pub fn attempts(&self) -> &[Attempt] {
        &self.attempts
    }

    /// The cone of an accepted (face, root) under a selection σ (rule 12.3,
    /// a badge's step 3: "σ 限制到 G 的锥上"): walk from the root's two parts,
    /// taking σ's root for every face reached, ascending by face. `None` when
    /// σ gives no root, or no accepted root, for a face on the way, or the
    /// (face, root) is not accepted, or the cone has more faces than a
    /// receipt can list (`2²⁰`: no receipt fits it; the walk stops at the
    /// first face over the bound). A receipt fits a pinned selection exactly
    /// when its cone is this cone.
    pub fn cone_under(
        &self,
        face: &Digest,
        root: &Digest,
        sigma: &BTreeMap<Digest, Digest>,
    ) -> Option<Vec<(Digest, Digest)>> {
        let mut out: BTreeMap<Digest, Digest> = BTreeMap::new();
        let mut stack: Vec<Digest> = self.env.cited_by(face, root)?.iter().copied().collect();
        while let Some(g) = stack.pop() {
            if out.contains_key(&g) {
                continue;
            }
            if out.len() as u64 >= u64::from(self.cone_bound) {
                return None;
            }
            let r = *sigma.get(&g)?;
            let next = self.env.cited_by(&g, &r)?;
            out.insert(g, r);
            stack.extend(next.iter().filter(|f| !out.contains_key(f)).copied());
        }
        Some(out.into_iter().collect())
    }

    /// A committed receipt by its digest (§12.2).
    pub fn receipt(&self, digest: &Digest) -> Option<&Receipt> {
        self.log
            .iter()
            .flat_map(|c| c.receipts.iter())
            .find(|r| r.digest().ok() == Some(*digest))
    }

    #[cfg(test)]
    pub(crate) fn set_identity_for_test(
        &mut self,
        face: fn(&Digest, &[u8]) -> Digest,
        root: fn(&Digest, &[u8]) -> Digest,
    ) {
        self.env.set_identity(crate::env::Identity { face, root });
    }

    #[cfg(test)]
    pub(crate) fn set_cone_bound_for_test(&mut self, bound: u32) {
        self.cone_bound = bound;
    }

    /// Serve one request from a byte stream: `u32 L ‖ frame`. Returns the
    /// reply on the wire (`u64 M ‖ body`) and the bytes consumed: `4 + L`, or
    /// fewer when the stream ends before `L` bytes (the frame is then the
    /// bytes received, and truncated). `None` when fewer than four bytes are
    /// there: no request at all.
    pub fn serve(&mut self, stream: &[u8]) -> Option<(Vec<u8>, usize)> {
        let (declared, received) = request(stream)?;
        let reply = self.operate(declared, received);
        Some((reply.wire().expect("a store writes only replies that read back"), 4 + received.len()))
    }

    /// One operation: a frame whose outer length is `declared`, of which
    /// `received` came (all of it, or fewer bytes when the stream ended
    /// early; bytes past `declared` are not part of it).
    pub fn operate(&mut self, declared: u32, received: &[u8]) -> Reply {
        let (reply, effect) = self.decide(declared, received);
        self.apply(effect);
        reply
    }

    /// Decide one operation on the snapshot, changing nothing: its reply,
    /// and what it does to the store.
    pub(crate) fn decide(&self, declared: u32, received: &[u8]) -> (Reply, Effect) {
        let bytes = &received[..received.len().min(declared as usize)];
        let digest = law::frame_digest(bytes);
        let early_end = bytes.len() < declared as usize;
        let f = match frame::read(declared, bytes, &self.limits, &self.law_id) {
            Ok(f) => f,
            Err(fail) => {
                let snapshot_head = if fail.law_read { self.head } else { Digest([0; 32]) };
                let status = Status::of(fail.reason);
                let over = fail.reason == FrameReason::Size;
                let attempt = Attempt {
                    snapshot_head,
                    frame_digest: digest,
                    frame: (!over).then(|| bytes.to_vec()),
                    wire_length: (over || early_end).then_some(declared),
                    manifest: None,
                    status,
                    reason: fail.reason.code().into(),
                    receipts: Vec::new(),
                    collision: None,
                };
                let reply = Reply {
                    status,
                    reason: fail.reason.code().into(),
                    frame_digest: digest,
                    snapshot_head,
                    payload: Payload::None,
                };
                return (reply, Effect::Attempt(attempt));
            }
        };
        match f.body {
            // SPEC? §0.6 (19) keys "every attempt, frame-level failures
            // included" by (snapshot head, frame digest), while rule 8.23
            // item 7 logs failed admissions and frame-level failures. Read as:
            // a probe that passes the frame-level reading is answered, not
            // logged, whatever its outcome (it changes nothing and the same
            // frame on the same head gives the same answer); a probe frame
            // that fails at the frame level is logged like any frame.
            Body::Probe { ref record } => {
                let reply = Reply {
                    status: Status::ProbeAnswered,
                    reason: String::new(),
                    frame_digest: digest,
                    snapshot_head: self.head,
                    payload: Payload::Probe(probe::answer(&self.env, f.op, record, &self.limits, f.budget)),
                };
                (reply, Effect::None)
            }
            Body::Admit {
                ref items,
                ref selection,
            } => {
                debug_assert_eq!(f.op, Op::Admit);
                self.admit(bytes, digest, f.budget, items, selection)
            }
        }
    }

    /// Apply a decided operation's effect.
    pub(crate) fn apply(&mut self, effect: Effect) {
        match effect {
            Effect::None => {}
            Effect::Attempt(a) => self.attempts.push(a),
            Effect::Commit(c) => {
                let (commit, env) = *c;
                self.env = env;
                self.head = commit.head_after;
                self.log.push(commit);
            }
        }
    }

    fn admit(
        &self,
        frame_bytes: &[u8],
        frame_digest: Digest,
        budget: u64,
        items: &[(Vec<u8>, Vec<u8>)],
        selection: &[(Digest, Digest)],
    ) -> (Reply, Effect) {
        let snapshot = self.head;
        let ids: Vec<(Digest, Digest)> = items.iter().map(|(p, h)| self.env.identify(p, h)).collect();
        let manifest = law::manifest(&self.law_id, &ids);
        let mut fuel = Fuel::new(budget);
        let make = |j: usize, cone: Cone, result: Result<(), Reason>, given: u64, used: u64| Receipt {
            law_id: self.law_id,
            face: ids[j].0,
            root: ids[j].1,
            cone,
            checker: self.checker.name.clone(),
            version: self.checker.version.clone(),
            outcome: ReceiptOutcome::of(result),
            reason: result.err().map(|r| r.code().to_string()).unwrap_or_default(),
            given,
            used,
            snapshot_head: snapshot,
            manifest,
            frame: frame_digest,
            ordinal: j as u32,
            committed: false,
        };
        let stopped = |receipts: Vec<Receipt>, collision: Option<Collision>| {
            let attempt = Attempt {
                snapshot_head: snapshot,
                frame_digest,
                frame: Some(frame_bytes.to_vec()),
                wire_length: None,
                manifest: Some(manifest),
                status: Status::ItemStop,
                reason: String::new(),
                receipts: receipts.clone(),
                collision,
            };
            let reply = Reply {
                status: Status::ItemStop,
                reason: String::new(),
                frame_digest,
                snapshot_head: snapshot,
                payload: Payload::Stopped(receipts),
            };
            (reply, Effect::Attempt(attempt))
        };

        // 1. The byte step, over every item; then duplicates.
        let decoded: Vec<Decoded> = match self.env.byte_step_all(items) {
            Ok(d) => d,
            Err((j, v)) => return stopped(vec![make(j, Cone::Unlisted, v.result, fuel.left(), 0)], None),
        };

        // 2. The explicit selections name (face, root) pairs of the snapshot.
        if selection.iter().any(|(f, r)| !self.env.has_root(f, r)) {
            let reason = FrameReason::Refused;
            let attempt = Attempt {
                snapshot_head: snapshot,
                frame_digest,
                frame: Some(frame_bytes.to_vec()),
                wire_length: None,
                manifest: Some(manifest),
                status: Status::FrameRefused,
                reason: reason.code().into(),
                receipts: Vec::new(),
                collision: None,
            };
            let reply = Reply {
                status: Status::FrameRefused,
                reason: reason.code().into(),
                frame_digest,
                snapshot_head: snapshot,
                payload: Payload::None,
            };
            return (reply, Effect::Attempt(attempt));
        }
        let explicit: BTreeMap<Digest, Digest> = selection.iter().copied().collect();

        // 3. The library step, item by item, on a working copy. Receipts are
        // collected as items are checked (nothing reserved ahead).
        let mut work = self.env.clone();
        let mut receipts: Vec<Receipt> = Vec::new();
        for (j, d) in decoded.into_iter().enumerate() {
            let given = fuel.left();
            let (cone, v) = work.library_step(d, &explicit, self.cone_bound, &mut fuel);
            let cone = match cone {
                Some(c) => Cone::Listed(c.into_iter().collect()),
                None => Cone::Unlisted,
            };
            receipts.push(make(j, cone, v.result, given, v.used));
            if let Err(reason) = v.result {
                let collision = (reason == Reason::Collision).then(|| {
                    let (face, root) = ids[j];
                    // The same root with other hidden bytes, or the same face
                    // with another public part (then its first root's bytes).
                    let stored = work.bytes_of(&face, &root).unwrap_or_else(|| {
                        let first = work.roots(&face).expect("a collision is with a stored face")[0];
                        work.bytes_of(&face, &first).expect("a stored root")
                    });
                    Collision {
                        stored,
                        new: items[j].clone(),
                    }
                });
                return stopped(receipts, collision);
            }
        }

        // Commit: the items, the new head, the frame and the receipts, in one step.
        for r in &mut receipts {
            r.committed = true;
        }
        let new_head = law::next_head(&self.law_id, &snapshot, &manifest);
        let commit = Commit {
            head_before: snapshot,
            head_after: new_head,
            frame_digest,
            frame: frame_bytes.to_vec(),
            manifest,
            receipts: receipts.clone(),
        };
        let reply = Reply {
            status: Status::Committed,
            reason: String::new(),
            frame_digest,
            snapshot_head: snapshot,
            payload: Payload::Committed { new_head, receipts },
        };
        (reply, Effect::Commit(Box::new((commit, work))))
    }

    /// Replay a receipt (rule 12.3), in this order: the receipt must be one
    /// the format can carry ([`Receipt::validate`]), of this checker and
    /// version, and of this law; the frame is the bytes the holder supplies
    /// (their digest must be the receipt's frame digest), else the frame
    /// with that digest in this store's log or attempt log; the snapshot the
    /// receipt names is rebuilt by replaying this store's log from `head₀` up
    /// to that head (it need not be the head the frame was committed on
    /// here, nor need the frame have been committed here at all); the frame
    /// is run there with this checker, and the receipt with the same
    /// ordinal is compared in every field but the two budget fields.
    /// Returns the replayed receipt.
    pub fn replay(&self, receipt: &Receipt, frame: Option<&[u8]>) -> Result<Receipt, ReplayError> {
        receipt.validate().map_err(ReplayError::Malformed)?;
        if receipt.checker != self.checker.name || receipt.version != self.checker.version {
            return Err(ReplayError::OtherChecker);
        }
        if receipt.law_id != self.law_id {
            return Err(ReplayError::OtherLaw);
        }
        let bytes: &[u8] = match frame {
            Some(b) if b.len() <= u32::MAX as usize && law::frame_digest(b) == receipt.frame => b,
            Some(_) => return Err(ReplayError::FrameDigest),
            None => self.frame_bytes(&receipt.frame).ok_or(ReplayError::NoSuchFrame)?,
        };
        let k = if receipt.snapshot_head == law::head0(&self.law_id) {
            0
        } else {
            1 + self
                .log
                .iter()
                .position(|c| c.head_after == receipt.snapshot_head)
                .ok_or(ReplayError::NoSuchHead)?
        };
        let mut s = self.empty_like();
        for c in &self.log[..k] {
            let r = s.operate(c.frame.len() as u32, &c.frame);
            if r.status != Status::Committed {
                return Err(ReplayError::Diverged);
            }
        }
        if s.head != receipt.snapshot_head {
            return Err(ReplayError::Diverged);
        }
        let (reply, _) = s.decide(bytes.len() as u32, bytes);
        let got = match reply.payload {
            Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => receipts
                .into_iter()
                .find(|r| r.ordinal == receipt.ordinal)
                .ok_or(ReplayError::NoSuchReceipt)?,
            _ => return Err(ReplayError::NoSuchReceipt),
        };
        if got.replay_equal(receipt) {
            Ok(got)
        } else {
            Err(ReplayError::Differs(Box::new(got)))
        }
    }

    /// The bytes of a frame with this digest in the log or the attempt log.
    fn frame_bytes(&self, digest: &Digest) -> Option<&[u8]> {
        self.log
            .iter()
            .find(|c| c.frame_digest == *digest)
            .map(|c| &c.frame[..])
            .or_else(|| {
                self.attempts
                    .iter()
                    .filter(|a| a.frame_digest == *digest && a.wire_length.is_none())
                    .find_map(|a| a.frame.as_deref())
            })
    }

    /// An empty store with this one's checker, limits, cone bound and
    /// identity functions.
    fn empty_like(&self) -> Store {
        let mut env = Environment::with_limits(self.limits.item);
        env.copy_identity(&self.env);
        Store {
            checker: self.checker.clone(),
            limits: self.limits,
            law_id: self.law_id,
            env,
            head: law::head0(&self.law_id),
            log: Vec::new(),
            attempts: Vec::new(),
            cone_bound: self.cone_bound,
        }
    }
}

/// A request read from a byte stream (rule 8.24): its outer length `L` and
/// the frame bytes that came, at most `L` of them. `None` when fewer than
/// four bytes are there.
pub(crate) fn request(stream: &[u8]) -> Option<(u32, &[u8])> {
    // SPEC? Rule 8.24 frames a request as `u32 L ‖ frame` and says what a
    // stream ending before L bytes means, not one ending inside the four
    // bytes of L. Read as no request (nothing answered, nothing logged).
    let l = u32::from_le_bytes(stream.get(..4)?.try_into().ok()?);
    let rest = &stream[4..];
    let got = rest.len().min(l as usize);
    Some((l, &rest[..got]))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A count read from a reply reserves only what the remaining bytes can
    /// hold (finding 8): `4 + MIN_RECEIPT_BODY` bytes per receipt at least.
    #[test]
    fn a_receipt_count_reserves_only_what_the_bytes_hold() {
        let per = 4 + MIN_RECEIPT_BODY;
        assert_eq!(reserve_for(u32::MAX, 10 * per + 3, per), 10);
        assert_eq!(reserve_for(2, 10 * per, per), 2);
        assert_eq!(reserve_for(u32::MAX, 0, per), 0);
        assert_eq!(MIN_RECEIPT_BODY, 230);
    }
}
