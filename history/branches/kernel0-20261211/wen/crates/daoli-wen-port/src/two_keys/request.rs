//! The request as the harness reads it, from the contract and independent of both keys: the
//! digests of §8.3.6 (computed with `daoli-kernel-v2`'s SHA-256, neither key's), and the
//! frame-level reading of rule 8.24 items 1–5 and §8.3.8. What these decide is bound to the
//! input; both replies must carry it whatever else they say.

use super::keys::{Keys, Profile};
use super::reply::D;
use daoli_kernel_v2::sha256::Sha256;

fn h(domain: &str, parts: &[&[u8]]) -> D {
    let mut s = Sha256::new();
    s.update(domain.as_bytes());
    s.update(&[0]);
    for p in parts {
        s.update(p);
    }
    s.finalize()
}

/// `law_id` of law 1, revision 3, not frozen (§8.3.6).
pub fn law_id() -> D {
    h("WEN-K0/law", &[&1u32.to_le_bytes(), &3u32.to_le_bytes(), &[0]])
}
pub fn face(law: &D, public: &[u8]) -> D {
    h("WEN-K0/face", &[law, public])
}
pub fn root(face: &D, hidden: &[u8]) -> D {
    h("WEN-K0/root", &[face, hidden])
}
pub fn manifest(law: &D, items: &[(D, D)]) -> D {
    let mut b = (items.len() as u32).to_le_bytes().to_vec();
    for (f, r) in items {
        b.extend_from_slice(f);
        b.extend_from_slice(r);
    }
    h("WEN-K0/manifest", &[law, &b])
}
pub fn head0(law: &D) -> D {
    h("WEN-K0/store", &[law])
}
pub fn next_head(law: &D, head: &D, manifest: &D) -> D {
    h("WEN-K0/store", &[law, head, manifest])
}
pub fn frame_digest(frame: &[u8]) -> D {
    h("WEN-K0/frame", &[frame])
}

/// The frame-level verdict of rule 8.24 items 1–5.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// A frame-level failure: the status, the reason, whether the snapshot head is 32 zero bytes
    /// (items 1–4).
    Frame { status: u8, reason: &'static str, zero_head: bool },
    /// Revision 3 does not decide the first fault (revision-4 queue: frame-level order): a
    /// descending face before a short root reads `unit` when the pair is read as one 64-byte
    /// unit and `face_first` when the face is compared as soon as it is read.
    Either { unit: &'static str, face_first: &'static str },
    /// An admission past the frame level.
    Admit { budget: u64, items: Vec<(Vec<u8>, Vec<u8>)>, selection: Vec<(D, D)> },
    /// A probe past the frame level (`op` 1 `infer_closed`, 2 `conv_closed`).
    Probe { op: u8, budget: u64, record: Vec<u8> },
}

const TRUNCATED: &str = "malformed.frame-truncated";

struct Cur<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Cur<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.b.len() - self.at < n {
            return None;
        }
        let s = &self.b[self.at..self.at + n];
        self.at += n;
        Some(s)
    }
    fn u32(&mut self) -> Option<u32> {
        self.take(4).map(|s| u32::from_le_bytes(s.try_into().unwrap()))
    }
}

/// Read the operation body of an admission (§8.3.8), the selection pairs one way or the other.
fn admit_body(frame: &[u8], face_first: bool) -> Result<(Vec<(Vec<u8>, Vec<u8>)>, Vec<(D, D)>, usize), &'static str> {
    let mut c = Cur { b: frame, at: 41 };
    let n = c.u32().ok_or(TRUNCATED)?;
    if n == 0 {
        return Err("malformed.frame-empty");
    }
    let mut items = Vec::new();
    for _ in 0..n {
        let a = c.u32().ok_or(TRUNCATED)? as usize;
        let p = c.take(a).ok_or(TRUNCATED)?.to_vec();
        let b = c.u32().ok_or(TRUNCATED)? as usize;
        let q = c.take(b).ok_or(TRUNCATED)?.to_vec();
        items.push((p, q));
    }
    let k = c.u32().ok_or(TRUNCATED)?;
    let mut sel: Vec<(D, D)> = Vec::new();
    for _ in 0..k {
        let (f, r): (D, D) = if face_first {
            let f: D = c.take(32).ok_or(TRUNCATED)?.try_into().unwrap();
            if sel.last().is_some_and(|(g, _)| *g >= f) {
                return Err("malformed.frame-selection");
            }
            (f, c.take(32).ok_or(TRUNCATED)?.try_into().unwrap())
        } else {
            let pair = c.take(64).ok_or(TRUNCATED)?;
            let f: D = pair[..32].try_into().unwrap();
            if sel.last().is_some_and(|(g, _)| *g >= f) {
                return Err("malformed.frame-selection");
            }
            (f, pair[32..].try_into().unwrap())
        };
        sel.push((f, r));
    }
    Ok((items, sel, c.at))
}

/// Rule 8.24 items 1–5 on the received bytes of a request whose outer length is `declared`.
pub fn verdict(declared: u32, frame: &[u8], profile: &Profile, law: &D) -> Verdict {
    let fail = |status, reason, zero_head| Verdict::Frame { status, reason, zero_head };
    let early = frame.len() < declared as usize;
    if declared > profile.frame {
        return fail(3, "unsupported.size", true);
    }
    if frame.len() < 41 {
        return fail(2, TRUNCATED, true);
    }
    let op = frame[0];
    if op > 2 {
        return fail(2, "malformed.frame-op", true);
    }
    if frame[1..33] != law[..] {
        return fail(3, "unsupported.law", true);
    }
    let budget = u64::from_le_bytes(frame[33..41].try_into().unwrap());
    // After the body: an early end before the trailing check (rule 8.24 item 5).
    let end = |at: usize| -> Option<&'static str> {
        if early {
            Some(TRUNCATED)
        } else if at < frame.len() {
            Some("malformed.frame-trailing")
        } else {
            None
        }
    };
    if op == 0 {
        let read = |face_first| match admit_body(frame, face_first) {
            Err(r) => Err(r),
            Ok((items, sel, at)) => match end(at) {
                Some(r) => Err(r),
                None => Ok((items, sel)),
            },
        };
        return match (read(false), read(true)) {
            (Ok((items, selection)), Ok(_)) => Verdict::Admit { budget, items, selection },
            (Err(u), Err(f)) if u == f => fail(2, u, false),
            (Err(u), Err(f)) => Verdict::Either { unit: u, face_first: f },
            // The two readings differ only in which fault comes first, never in whether one
            // exists.
            (x, y) => unreachable!("one reading of the selection fails and the other does not: {x:?} {y:?}"),
        };
    }
    let mut c = Cur { b: frame, at: 41 };
    let Some(a) = c.u32() else { return fail(2, TRUNCATED, false) };
    let Some(record) = c.take(a as usize) else { return fail(2, TRUNCATED, false) };
    match end(c.at) {
        Some(r) => fail(2, r, false),
        None => Verdict::Probe { op, budget, record: record.to_vec() },
    }
}

/// One request and what the contract binds to it.
#[derive(Clone, Debug)]
pub struct Request {
    pub declared: u32,
    /// The bytes as submitted.
    pub bytes: Vec<u8>,
    /// The frame: the submitted bytes up to the outer length.
    pub frame: Vec<u8>,
    pub digest: D,
    pub law: D,
    pub verdict: Verdict,
    /// The snapshot's head, the same in both keys (checked: `heads_equal`).
    pub head: D,
    pub heads_equal: bool,
    /// For an admission: each item's (face, root) by ordinal, the manifest, the successor head.
    pub subjects: Vec<(D, D)>,
    pub manifest: Option<D>,
    pub successor: Option<D>,
}

impl Request {
    pub fn new(before: &Keys, declared: u32, bytes: &[u8]) -> Request {
        let law = law_id();
        let frame = bytes[..bytes.len().min(declared as usize)].to_vec();
        let verdict = verdict(declared, &frame, &before.profile, &law);
        let (ha, hb) = before.heads();
        let mut subjects = Vec::new();
        let (mut manifest_d, mut successor) = (None, None);
        if let Verdict::Admit { items, .. } = &verdict {
            subjects = items
                .iter()
                .map(|(p, q)| {
                    let f = face(&law, p);
                    (f, root(&f, q))
                })
                .collect();
            let m = manifest(&law, &subjects);
            successor = Some(next_head(&law, &ha, &m));
            manifest_d = Some(m);
        }
        Request {
            declared,
            bytes: bytes.to_vec(),
            digest: frame_digest(&frame),
            frame,
            law,
            verdict,
            head: ha,
            heads_equal: ha == hb,
            subjects,
            manifest: manifest_d,
            successor,
        }
    }

    pub fn op(&self) -> Option<u8> {
        match &self.verdict {
            Verdict::Admit { .. } => Some(0),
            Verdict::Probe { op, .. } => Some(*op),
            _ => None,
        }
    }

    pub fn budget(&self) -> Option<u64> {
        match &self.verdict {
            Verdict::Admit { budget, .. } | Verdict::Probe { budget, .. } => Some(*budget),
            _ => None,
        }
    }

    pub fn items(&self) -> &[(Vec<u8>, Vec<u8>)] {
        match &self.verdict {
            Verdict::Admit { items, .. } => items,
            _ => &[],
        }
    }

    /// The same request with the frame's budget raised to `2⁶⁴ − 1`, when it has one and it is
    /// lower: how an exhaustion is retried.
    pub fn with_full_budget(&self) -> Option<(u32, Vec<u8>)> {
        let b = self.budget()?;
        if b == u64::MAX {
            return None;
        }
        let mut bytes = self.bytes.clone();
        bytes[33..41].copy_from_slice(&u64::MAX.to_le_bytes());
        Some((self.declared, bytes))
    }
}
