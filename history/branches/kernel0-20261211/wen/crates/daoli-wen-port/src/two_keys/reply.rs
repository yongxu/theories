//! A third reader of the operation reply (SPEC-0 rule 8.24, §12.2, §12.3), written here from
//! the contract so that neither key's decoder decides what the other key said. It reads a
//! reply's wire bytes (`u64 M ‖ body`) into fields; [`validate`] checks one reply alone against
//! every field definition and against what the request binds to it, so that an invalid reply
//! is caught even when both keys write it; [`differences`] lists the fields in which two
//! replies differ, leaving out what the contract says is the checker's own: the checker's name
//! and version, the two budget fields of a receipt and the budget a probe answer used (their
//! relations, `used ≤ given` and the rest, are validated).

pub type D = [u8; 32];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub law: D,
    pub face: D,
    pub root: D,
    /// `None` is the marker `0xFFFFFFFF` ("unlisted").
    pub cone: Option<Vec<(D, D)>>,
    pub checker: Vec<u8>,
    pub version: Vec<u8>,
    pub outcome: u8,
    pub reason: Vec<u8>,
    pub given: u64,
    pub used: u64,
    pub snapshot: D,
    pub manifest: D,
    pub frame: D,
    pub ordinal: u32,
    pub committed: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Probe {
    pub outcome: u8,
    pub reason: Vec<u8>,
    pub used: u64,
    /// Everything after `used`: empty unless the outcome is acceptance.
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Payload {
    None,
    Committed { new_head: D, receipts: Vec<Receipt> },
    Stopped(Vec<Receipt>),
    Probe(Probe),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    pub status: u8,
    pub reason: Vec<u8>,
    pub frame: D,
    pub snapshot: D,
    pub payload: Payload,
}

/// The five outcome bytes of §12.2, as words.
pub fn outcome_word(b: u8) -> &'static str {
    match b {
        0 => "accept",
        1 => "malformed",
        2 => "rejected",
        3 => "unsupported",
        4 => "exhausted",
        _ => "invalid",
    }
}

/// The six statuses of rule 8.24, as the vectors write them.
pub fn status_word(b: u8) -> &'static str {
    match b {
        0 => "committed",
        1 => "item-stop",
        2 => "frame-malformed",
        3 => "frame-unsupported",
        4 => "frame-refused",
        5 => "probe-answered",
        _ => "invalid",
    }
}

struct R<'a>(&'a [u8]);

impl<'a> R<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.0.len() < n {
            return Err(format!("short read: {n} wanted, {} left", self.0.len()));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn d(&mut self) -> Result<D, String> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn string(&mut self) -> Result<Vec<u8>, String> {
        let n = self.u32()? as usize;
        Ok(self.take(n)?.to_vec())
    }
}

fn receipt(bytes: &[u8]) -> Result<Receipt, String> {
    let mut r = R(bytes);
    let (law, face, root) = (r.d()?, r.d()?, r.d()?);
    let d = r.u32()?;
    let cone = if d == u32::MAX {
        None
    } else {
        let mut v = Vec::new();
        for _ in 0..d {
            v.push((r.d()?, r.d()?));
        }
        Some(v)
    };
    let out = Receipt {
        law,
        face,
        root,
        cone,
        checker: r.string()?,
        version: r.string()?,
        outcome: r.u8()?,
        reason: r.string()?,
        given: r.u64()?,
        used: r.u64()?,
        snapshot: r.d()?,
        manifest: r.d()?,
        frame: r.d()?,
        ordinal: r.u32()?,
        committed: r.u8()?,
    };
    if !r.0.is_empty() {
        return Err("bytes after a receipt body".into());
    }
    Ok(out)
}

fn receipts(r: &mut R) -> Result<Vec<Receipt>, String> {
    let n = r.u32()?;
    let mut v = Vec::new();
    for _ in 0..n {
        let len = r.u32()? as usize;
        v.push(receipt(r.take(len)?)?);
    }
    Ok(v)
}

/// Read `u64 M ‖ body`.
pub fn decode(wire: &[u8]) -> Result<Reply, String> {
    let mut r = R(wire);
    let m = r.u64()?;
    if m != r.0.len() as u64 {
        return Err(format!("outer length {m} for a body of {}", r.0.len()));
    }
    let status = r.u8()?;
    let reason = r.string()?;
    let frame = r.d()?;
    let snapshot = r.d()?;
    let payload = match status {
        0 => {
            let new_head = r.d()?;
            Payload::Committed {
                new_head,
                receipts: receipts(&mut r)?,
            }
        }
        1 => Payload::Stopped(receipts(&mut r)?),
        2..=4 => Payload::None,
        5 => Payload::Probe(Probe {
            outcome: r.u8()?,
            reason: r.string()?,
            used: r.u64()?,
            payload: r.take(r.0.len())?.to_vec(),
        }),
        s => return Err(format!("status byte {s}")),
    };
    if !r.0.is_empty() {
        return Err("bytes after the reply body".into());
    }
    Ok(Reply {
        status,
        reason,
        frame,
        snapshot,
        payload,
    })
}

impl Reply {
    pub fn receipts(&self) -> &[Receipt] {
        match &self.payload {
            Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => receipts,
            _ => &[],
        }
    }
    pub fn probe(&self) -> Option<&Probe> {
        match &self.payload {
            Payload::Probe(p) => Some(p),
            _ => None,
        }
    }
    /// The decision this reply ends on: a frame-level status, the last receipt's outcome, or
    /// the probe's outcome (`unsupported` 3 and `exhausted` 4 are capacity, rule 12.6).
    pub fn capacity(&self) -> bool {
        self.status == 3
            || self.receipts().iter().any(|r| r.outcome >= 3)
            || self.probe().is_some_and(|p| p.outcome >= 3)
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// A short, stable rendering of one reply, for the ledger (budget fields included: they are
/// deterministic for a given checker build, and they are what a reader reproduces).
pub fn summary(r: &Reply) -> String {
    let mut s = format!(
        "{} reason={:?} frame={} snapshot={}",
        status_word(r.status),
        String::from_utf8_lossy(&r.reason),
        &hex(&r.frame)[..16],
        &hex(&r.snapshot)[..16]
    );
    match &r.payload {
        Payload::Committed { new_head, .. } => s.push_str(&format!(" new_head={}", &hex(new_head)[..16])),
        Payload::Probe(p) => s.push_str(&format!(
            " probe={} reason={:?} payload={}",
            outcome_word(p.outcome),
            String::from_utf8_lossy(&p.reason),
            hex(&p.payload)
        )),
        _ => {}
    }
    for x in r.receipts() {
        s.push_str(&format!(
            "; #{} {} {:?} face={} cone={}",
            x.ordinal,
            outcome_word(x.outcome),
            String::from_utf8_lossy(&x.reason),
            &hex(&x.face)[..16],
            x.cone.as_ref().map_or("unlisted".to_string(), |c| c.len().to_string())
        ));
    }
    s
}

fn put_string(out: &mut Vec<u8>, s: &[u8]) {
    out.extend((s.len() as u32).to_le_bytes());
    out.extend_from_slice(s);
}

/// A receipt body written back from its fields (§12.2), exactly as [`decode`] reads it.
pub fn receipt_body(x: &Receipt) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&x.law);
    out.extend_from_slice(&x.face);
    out.extend_from_slice(&x.root);
    match &x.cone {
        None => out.extend(u32::MAX.to_le_bytes()),
        Some(c) => {
            out.extend((c.len() as u32).to_le_bytes());
            for (f, r) in c {
                out.extend_from_slice(f);
                out.extend_from_slice(r);
            }
        }
    }
    put_string(&mut out, &x.checker);
    put_string(&mut out, &x.version);
    out.push(x.outcome);
    put_string(&mut out, &x.reason);
    out.extend(x.given.to_le_bytes());
    out.extend(x.used.to_le_bytes());
    out.extend_from_slice(&x.snapshot);
    out.extend_from_slice(&x.manifest);
    out.extend_from_slice(&x.frame);
    out.extend(x.ordinal.to_le_bytes());
    out.push(x.committed);
    out
}

/// A reply written back on the wire (`u64 M ‖ body`) from its fields, exactly as [`decode`]
/// reads it: what a test needs to plant a difference in one key's answer.
pub fn encode(r: &Reply) -> Vec<u8> {
    let mut body = vec![r.status];
    put_string(&mut body, &r.reason);
    body.extend_from_slice(&r.frame);
    body.extend_from_slice(&r.snapshot);
    let receipts = |body: &mut Vec<u8>, v: &[Receipt]| {
        body.extend((v.len() as u32).to_le_bytes());
        for x in v {
            let b = receipt_body(x);
            body.extend((b.len() as u32).to_le_bytes());
            body.extend(b);
        }
    };
    match &r.payload {
        Payload::None => {}
        Payload::Committed { new_head, receipts: v } => {
            body.extend_from_slice(new_head);
            receipts(&mut body, v);
        }
        Payload::Stopped(v) => receipts(&mut body, v),
        Payload::Probe(p) => {
            body.push(p.outcome);
            put_string(&mut body, &p.reason);
            body.extend(p.used.to_le_bytes());
            body.extend_from_slice(&p.payload);
        }
    }
    let mut out = (body.len() as u64).to_le_bytes().to_vec();
    out.extend(body);
    out
}

/// The fields of one receipt that differ, by name, without the checker's own (name, version,
/// given, used).
pub fn receipt_differences(i: usize, a: &Receipt, b: &Receipt, out: &mut Vec<String>) {
    let mut f = |name: &str, same: bool| {
        if !same {
            out.push(format!("receipts[{i}].{name}"));
        }
    };
    f("law", a.law == b.law);
    f("face", a.face == b.face);
    f("root", a.root == b.root);
    f("cone", a.cone == b.cone);
    f("outcome", a.outcome == b.outcome);
    f("reason", a.reason == b.reason);
    f("snapshot_head", a.snapshot == b.snapshot);
    f("manifest", a.manifest == b.manifest);
    f("frame_digest", a.frame == b.frame);
    f("ordinal", a.ordinal == b.ordinal);
    f("committed", a.committed == b.committed);
}

/// Every compared field in which two replies differ, in reply order. Receipts are compared
/// position by position, as far as both replies have them.
pub fn differences(a: &Reply, b: &Reply) -> Vec<String> {
    let mut out = Vec::new();
    let mut f = |name: &str, same: bool| {
        if !same {
            out.push(name.to_string());
        }
    };
    f("status", a.status == b.status);
    f("reason", a.reason == b.reason);
    f("frame_digest", a.frame == b.frame);
    f("snapshot_head", a.snapshot == b.snapshot);
    match (&a.payload, &b.payload) {
        (Payload::Committed { new_head: x, .. }, Payload::Committed { new_head: y, .. }) => {
            f("new_head", x == y)
        }
        (Payload::Probe(p), Payload::Probe(q)) => {
            f("probe.outcome", p.outcome == q.outcome);
            f("probe.reason", p.reason == q.reason);
            f("probe.payload", p.payload == q.payload);
        }
        (x, y) => f("payload", std::mem::discriminant(x) == std::mem::discriminant(y)),
    }
    let (ra, rb) = (a.receipts(), b.receipts());
    if ra.len() != rb.len() {
        out.push("receipts.count".into());
    }
    for (i, (x, y)) in ra.iter().zip(rb).enumerate() {
        receipt_differences(i, x, y, &mut out);
    }
    out
}

/// The index of the first receipt at which either key is unsupported or exhausted, if any:
/// past it the two keys' runs are no longer comparable (rule 12.6: `未`, not a defect).
pub fn capacity_point(a: &Reply, b: &Reply) -> Option<usize> {
    let (ra, rb) = (a.receipts(), b.receipts());
    (0..ra.len().max(rb.len())).find(|&i| {
        ra.get(i).is_some_and(|r| r.outcome >= 3) || rb.get(i).is_some_and(|r| r.outcome >= 3)
    })
}

/// The item-level and probe reason codes (KV README §2.6), each with the outcome byte it belongs
/// to (§12.2).
pub const ITEM_REASONS: [(&str, u8); 28] = [
    ("malformed.truncated", 1),
    ("malformed.trailing", 1),
    ("malformed.tag", 1),
    ("malformed.flag", 1),
    ("malformed.scope", 1),
    ("malformed.level-param", 1),
    ("malformed.level-depth", 1),
    ("malformed.bound", 1),
    ("malformed.noncanonical", 1),
    ("malformed.posit-order", 1),
    ("malformed.discriminator", 1),
    ("malformed.utf8", 1),
    ("malformed.manifest-duplicate", 1),
    ("malformed.probe-arity", 1),
    ("refused.unresolved", 2),
    ("refused.cycle", 2),
    ("refused.collision", 2),
    ("refused.level-count", 2),
    ("refused.selector", 2),
    ("refused.type", 2),
    ("refused.posit-set", 2),
    ("refused.discriminator", 2),
    ("refused.wen", 2),
    ("refused.universe", 2),
    ("unsupported.size", 3),
    ("unsupported.limit", 3),
    ("unsupported.cone", 3),
    ("exhausted.fuel", 4),
];

/// The frame-level reason codes of each frame-level status (rule 8.24).
pub fn frame_reasons(status: u8) -> &'static [&'static str] {
    match status {
        2 => &[
            "malformed.frame-truncated",
            "malformed.frame-op",
            "malformed.frame-empty",
            "malformed.frame-selection",
            "malformed.frame-trailing",
        ],
        3 => &["unsupported.size", "unsupported.law"],
        4 => &["refused.selection"],
        _ => &[],
    }
}

/// Whether an outcome and its reason code go together (§12.2; revision-4 queue, evidence
/// decoders: an empty reason exactly on acceptance, otherwise an item-level code of that
/// outcome).
fn reason_fits(outcome: u8, reason: &[u8]) -> bool {
    if outcome == 0 {
        return reason.is_empty();
    }
    ITEM_REASONS.iter().any(|(r, o)| r.as_bytes() == reason && *o == outcome)
}

/// A capacity stop that depends on the implementation (rule 12.6): exhaustion, or an
/// implementation limit other than the two every reader reports alike with equal length limits
/// (`unsupported.size` is decided by the shared profile, `unsupported.cone` by the format).
pub fn is_capacity(outcome: u8, reason: &[u8]) -> bool {
    outcome == 4 || (outcome == 3 && reason == b"unsupported.limit")
}

/// Every way one reply departs from what rule 8.24, §12.2, §12.3 and the revision-4 queue's
/// decoder rules allow for this request, read alone. Empty when it is a valid reply.
pub fn validate(r: &Reply, req: &super::request::Request) -> Vec<String> {
    use super::request::Verdict;
    let mut out = Vec::new();
    let mut bad = |s: String| out.push(s);
    if r.reason.len() > 4096 || !r.reason.is_ascii() {
        bad("reason: not an ASCII string of at most 4,096 bytes".into());
    }
    match r.status {
        0 | 1 | 5 if !r.reason.is_empty() => bad("reason: not empty on this status".into()),
        2..=4 if !frame_reasons(r.status).iter().any(|x| x.as_bytes() == r.reason.as_slice()) => {
            bad("reason: not a frame-level code of this status".into())
        }
        _ => {}
    }
    if r.frame != req.digest {
        bad("frame_digest: not the digest of the request's frame".into());
    }
    // The frame-level verdict and the snapshot head it implies.
    let reason = String::from_utf8_lossy(&r.reason).into_owned();
    let zero = [0u8; 32];
    match &req.verdict {
        Verdict::Frame { status, reason: want, zero_head } => {
            if r.status != *status || reason != *want {
                bad(format!("status: the frame reads {} {want}", status_word(*status)));
            }
            if r.snapshot != if *zero_head { zero } else { req.head } {
                bad("snapshot_head: not the one rule 8.24 gives this frame".into());
            }
        }
        Verdict::Either { unit, face_first } => {
            if r.status != 2 || (reason != *unit && reason != *face_first) {
                bad(format!("status: the frame reads frame-malformed {unit} or {face_first}"));
            }
            if r.snapshot != req.head {
                bad("snapshot_head: not the store's head".into());
            }
        }
        Verdict::Admit { .. } | Verdict::Probe { .. } => {
            let allowed: &[u8] = if req.op() == Some(0) { &[0, 1, 4] } else { &[5] };
            if !allowed.contains(&r.status) {
                bad(format!("status: {} after a frame that reads whole", status_word(r.status)));
            }
            if r.snapshot != req.head {
                bad("snapshot_head: not the store's head".into());
            }
        }
    }
    let budget = req.budget().unwrap_or(0);
    // Receipts.
    let n = req.subjects.len();
    let rs = r.receipts();
    match &r.payload {
        Payload::Committed { new_head, receipts } => {
            if Some(*new_head) != req.successor {
                bad("new_head: not the successor of the snapshot under this manifest".into());
            }
            if receipts.len() != n {
                bad(format!("receipts: {} on a committed frame of {n} items", receipts.len()));
            }
            if receipts.iter().enumerate().any(|(i, x)| x.ordinal as usize != i || x.outcome != 0) {
                bad("receipts: a committed frame's receipts are not acceptances at ordinals 0, 1, …".into());
            }
        }
        Payload::Stopped(receipts) => match receipts.last() {
            None => bad("receipts: none on an item stop".into()),
            Some(last) => {
                if last.outcome == 0 {
                    bad("receipts: the last receipt of an item stop accepts".into());
                }
                let byte_step = last.outcome == 1 || (last.outcome == 3 && last.reason == b"unsupported.size");
                if byte_step && receipts.len() != 1 {
                    bad("receipts: a byte-step stop with more than one receipt".into());
                }
                if !byte_step && receipts.iter().enumerate().any(|(i, x)| x.ordinal as usize != i) {
                    bad("receipts: the library step's receipts are not ordinals 0, 1, …".into());
                }
                if receipts.iter().rev().skip(1).any(|x| x.outcome != 0) {
                    bad("receipts: a receipt before the stopping one does not accept".into());
                }
            }
        },
        _ => {}
    }
    let mut given_next: Option<u64> = Some(budget);
    for (i, x) in rs.iter().enumerate() {
        let at = |s: &str| format!("receipts[{i}].{s}");
        if x.law != req.law {
            bad(at("law: not the frame's law"));
        }
        match req.subjects.get(x.ordinal as usize) {
            None => bad(at("ordinal: past the manifest")),
            Some((f, rt)) => {
                if x.face != *f || x.root != *rt {
                    bad(at("subject: not the face and root of the item at this ordinal"));
                }
            }
        }
        if Some(x.manifest) != req.manifest {
            bad(at("manifest: not the request's manifest"));
        }
        if x.frame != req.digest {
            bad(at("frame_digest: not the request's"));
        }
        if x.snapshot != req.head {
            bad(at("snapshot_head: not the store's head"));
        }
        let unlisted = x.outcome == 1 || (x.outcome == 3 && (x.reason == b"unsupported.size" || x.reason == b"unsupported.cone"));
        match &x.cone {
            None if !unlisted => bad(at("cone: the marker on an outcome that lists its cone")),
            Some(_) if unlisted => bad(at("cone: listed on an outcome that writes the marker")),
            Some(c) => {
                if c.len() > 1 << 20 {
                    bad(at("cone: more than 2^20 faces"));
                }
                if c.windows(2).any(|w| w[0].0 >= w[1].0) {
                    bad(at("cone: faces not strictly ascending"));
                }
                if c.iter().any(|(f, _)| *f == x.face) {
                    bad(at("cone: names the subject's own face"));
                }
            }
            None => {}
        }
        for (name, s) in [("checker", &x.checker), ("version", &x.version)] {
            if s.len() > 4096 || std::str::from_utf8(s).is_err() {
                bad(at(&format!("{name}: not a UTF-8 string of at most 4,096 bytes")));
            }
        }
        if x.outcome > 4 {
            bad(at("outcome: not one of the five"));
        } else if !reason_fits(x.outcome, &x.reason) {
            bad(at("reason: not an item-level code of this outcome"));
        }
        if x.used > x.given {
            bad(at("used: more than given"));
        }
        if x.outcome == 4 && x.used != x.given {
            bad(at("used: an exhaustion that did not use all it was given"));
        }
        let committed = r.status == 0;
        if x.committed > 1 {
            bad(at("committed: not 0 or 1"));
        } else if (x.committed == 1) != committed {
            bad(at("committed: not set exactly when the frame committed"));
        }
        // Rule 8.23 item 9: given is what remained when the item's check began; the byte step
        // and the cone spend nothing.
        let byte_step = x.outcome == 1 || (x.outcome == 3 && x.reason == b"unsupported.size");
        if byte_step {
            if x.given != budget || x.used != 0 {
                bad(at("budget: a byte-step receipt that was not given the whole budget or used some"));
            }
        } else {
            if Some(x.given) != given_next {
                bad(at("given: not what the earlier receipts left of the frame's budget"));
            }
            given_next = x.given.checked_sub(x.used);
        }
    }
    // A probe answer (§12.3).
    if let Payload::Probe(p) = &r.payload {
        if p.outcome > 4 {
            bad("probe.outcome: not one of the five".into());
        } else if !reason_fits(p.outcome, &p.reason) {
            bad("probe.reason: not an item-level code of this outcome".into());
        }
        if p.used > budget {
            bad("probe.used: more than the frame's budget".into());
        }
        if p.outcome == 4 && p.used != budget {
            bad("probe.used: an exhaustion that did not use the whole budget".into());
        }
        match (p.outcome, req.op()) {
            (0, Some(1)) => match p.payload.split_first() {
                Some((0, rec)) => {
                    let f = super::record::type_record_faults(rec);
                    if !f.is_empty() {
                        bad(format!("probe.payload: the type is not a canonical closed probe record ({})", f.join(", ")));
                    }
                }
                Some((1, rest)) if rest.is_empty() => {}
                _ => bad("probe.payload: not 00 and a type record, or 01".into()),
            },
            (0, Some(2)) => {
                if p.payload.len() != 1 || p.payload[0] > 2 {
                    bad("probe.payload: not one conversion answer byte".into());
                }
            }
            (0, _) => bad("probe.payload: an acceptance of no probe".into()),
            _ => {
                if !p.payload.is_empty() {
                    bad("probe.payload: a payload on an answer that does not accept".into());
                }
            }
        }
    }
    out
}
