//! Frames (SPEC-0 §8.3.8) and the frame-level reading of rule 8.24, items
//! 1–5: the outer length against the frame limit, the 41-byte header, the
//! operation byte, the law identifier, and the operation body, read only by
//! its length fields (items' contents are not decoded here). A failure here is
//! an operation's status, never an item's outcome.
//!
//! ```text
//! frame = u8 op ‖ law_id (32) ‖ u64 budget ‖ body
//! op 0x00, admit:        u32 N (N ≥ 1); N × (u32 a ‖ public ‖ u32 b ‖ hidden);
//!                        u32 K; K × (face ‖ root), strictly ascending by face
//! op 0x01, infer_closed;
//! op 0x02, conv_closed:  u32 a ‖ probe record
//! ```

use std::fmt;

use crate::bytes::{put_u32, put_u64};
use crate::law::{self, Digest};
use crate::store::OpLimits;

/// The operation byte (§8.3.8).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Admit,
    InferClosed,
    ConvClosed,
}

impl Op {
    pub fn byte(self) -> u8 {
        match self {
            Op::Admit => 0x00,
            Op::InferClosed => 0x01,
            Op::ConvClosed => 0x02,
        }
    }

    pub fn from_byte(b: u8) -> Option<Op> {
        Some(match b {
            0x00 => Op::Admit,
            0x01 => Op::InferClosed,
            0x02 => Op::ConvClosed,
            _ => return None,
        })
    }
}

/// The frame-level reason codes (rule 8.24; README §2.6's second table).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FrameReason {
    /// Shorter than the header, a length field or its bytes past the frame's
    /// end, or a stream that ended before the outer length.
    Truncated,
    /// The operation byte is not listed.
    Op,
    /// An admission with `N = 0`.
    Empty,
    /// The explicit selection is not strictly ascending by face.
    Selection,
    /// Bytes after the operation body.
    Trailing,
    /// The outer length is above this implementation's frame limit.
    Size,
    /// The law identifier is not one this implementation implements.
    Law,
    /// An explicit selection names a (face, root) not in the snapshot.
    Refused,
}

impl FrameReason {
    /// Every frame-level reason, in the order of the README's second table.
    pub const ALL: [FrameReason; 8] = [
        FrameReason::Truncated,
        FrameReason::Op,
        FrameReason::Empty,
        FrameReason::Selection,
        FrameReason::Trailing,
        FrameReason::Size,
        FrameReason::Law,
        FrameReason::Refused,
    ];

    /// The frame-level reason whose code is `code`.
    pub fn from_code(code: &str) -> Option<FrameReason> {
        FrameReason::ALL.into_iter().find(|r| r.code() == code)
    }

    pub fn code(self) -> &'static str {
        match self {
            FrameReason::Truncated => "malformed.frame-truncated",
            FrameReason::Op => "malformed.frame-op",
            FrameReason::Empty => "malformed.frame-empty",
            FrameReason::Selection => "malformed.frame-selection",
            FrameReason::Trailing => "malformed.frame-trailing",
            FrameReason::Size => "unsupported.size",
            FrameReason::Law => "unsupported.law",
            FrameReason::Refused => "refused.selection",
        }
    }
}

impl fmt::Display for FrameReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

/// An operation body, as read at the frame level.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// The items' two parts (not decoded) and the explicit selection.
    Admit {
        items: Vec<(Vec<u8>, Vec<u8>)>,
        selection: Vec<(Digest, Digest)>,
    },
    /// The probe record (not decoded).
    Probe { record: Vec<u8> },
}

/// A frame that passed the frame-level reading (rule 8.24 items 1–5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub op: Op,
    pub law_id: Digest,
    pub budget: u64,
    pub body: Body,
}

impl Frame {
    /// The manifest (§8.3.6) of an admission frame: the items' faces and
    /// roots, hashed from their bytes, in the frame's order; `None` for a
    /// probe.
    pub fn manifest(&self, law_id: &Digest) -> Option<Digest> {
        match &self.body {
            Body::Admit { items, .. } => {
                let ids: Vec<(Digest, Digest)> = items
                    .iter()
                    .map(|(p, h)| {
                        let f = law::face(law_id, p);
                        (f, law::root(&f, h))
                    })
                    .collect();
                Some(law::manifest(law_id, &ids))
            }
            Body::Probe { .. } => None,
        }
    }
}

/// A frame-level failure, and whether the law identifier had been read (rule
/// 8.24: only then is the snapshot head the store's; else 32 zero bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameFailure {
    pub reason: FrameReason,
    pub law_read: bool,
}

const HEADER: usize = 1 + 32 + 8;

/// Read a frame at the frame level (rule 8.24 items 1–5, in that order).
/// `declared` is the outer length `L`; `received` the bytes that came, at most
/// `L` of them (fewer when the stream ended early; bytes beyond `L` are not
/// part of this frame and are ignored). `law_id` is the law this
/// implementation implements.
pub fn read(declared: u32, received: &[u8], limits: &OpLimits, law_id: &Digest) -> Result<Frame, FrameFailure> {
    let bytes = &received[..received.len().min(declared as usize)];
    let early_end = bytes.len() < declared as usize;
    let fail = |reason, law_read| Err(FrameFailure { reason, law_read });
    // 1. The outer length against the frame limit.
    if declared as usize > limits.frame {
        return fail(FrameReason::Size, false);
    }
    // 2. The header.
    if bytes.len() < HEADER {
        return fail(FrameReason::Truncated, false);
    }
    // 3. The operation byte.
    let Some(op) = Op::from_byte(bytes[0]) else {
        return fail(FrameReason::Op, false);
    };
    // 4. The law identifier.
    let mut lid = [0u8; 32];
    lid.copy_from_slice(&bytes[1..33]);
    if Digest(lid) != *law_id {
        return fail(FrameReason::Law, false);
    }
    let mut b = [0u8; 8];
    b.copy_from_slice(&bytes[33..41]);
    let budget = u64::from_le_bytes(b);
    // 5. The operation body, by its length fields only.
    let mut at = HEADER;
    let truncated = FrameFailure {
        reason: FrameReason::Truncated,
        law_read: true,
    };
    let u32_at = |at: &mut usize| -> Result<u32, FrameFailure> {
        let s = bytes.get(*at..*at + 4).ok_or(truncated)?;
        *at += 4;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    };
    let part_at = |at: &mut usize, n: u32| -> Result<Vec<u8>, FrameFailure> {
        let end = at.checked_add(n as usize).ok_or(truncated)?;
        let s = bytes.get(*at..end).ok_or(truncated)?;
        *at = end;
        Ok(s.to_vec())
    };
    let body = match op {
        Op::Admit => {
            let n = u32_at(&mut at)?;
            if n == 0 {
                return fail(FrameReason::Empty, true);
            }
            let mut items = Vec::new();
            for _ in 0..n {
                let a = u32_at(&mut at)?;
                let public = part_at(&mut at, a)?;
                let h = u32_at(&mut at)?;
                let hidden = part_at(&mut at, h)?;
                items.push((public, hidden));
            }
            let k = u32_at(&mut at)?;
            let mut selection: Vec<(Digest, Digest)> = Vec::new();
            for _ in 0..k {
                // In reading order (rule 8.24, "按读的次序取第一处"): a face is
                // compared with the previous one as soon as its 32 bytes are
                // read, so a repeated or descending face is
                // `malformed.frame-selection` even when its root is cut short.
                let mut f = [0u8; 32];
                f.copy_from_slice(&part_at(&mut at, 32)?);
                if selection.last().is_some_and(|(p, _)| p.0 >= f) {
                    return fail(FrameReason::Selection, true);
                }
                let mut r = [0u8; 32];
                r.copy_from_slice(&part_at(&mut at, 32)?);
                selection.push((Digest(f), Digest(r)));
            }
            Body::Admit { items, selection }
        }
        Op::InferClosed | Op::ConvClosed => {
            let a = u32_at(&mut at)?;
            Body::Probe {
                record: part_at(&mut at, a)?,
            }
        }
    };
    // A stream that ended before L: truncated, before the trailing check
    // (trailing bytes are defined against L only).
    if early_end {
        return fail(FrameReason::Truncated, true);
    }
    if at != bytes.len() {
        return fail(FrameReason::Trailing, true);
    }
    Ok(Frame {
        op,
        law_id: *law_id,
        budget,
        body,
    })
}

/// The bytes of an admission frame (§8.3.8). The selection is written as
/// given (sort it by face for a well-formed frame).
pub fn encode_admit(law_id: &Digest, budget: u64, items: &[(Vec<u8>, Vec<u8>)], selection: &[(Digest, Digest)]) -> Vec<u8> {
    let mut out = vec![Op::Admit.byte()];
    out.extend_from_slice(&law_id.0);
    put_u64(&mut out, budget);
    put_u32(&mut out, u32::try_from(items.len()).expect("at most 2³² − 1 items"));
    for (p, h) in items {
        put_u32(&mut out, u32::try_from(p.len()).expect("a part within u32"));
        out.extend_from_slice(p);
        put_u32(&mut out, u32::try_from(h.len()).expect("a part within u32"));
        out.extend_from_slice(h);
    }
    put_u32(&mut out, u32::try_from(selection.len()).expect("a selection within u32"));
    for (f, r) in selection {
        out.extend_from_slice(&f.0);
        out.extend_from_slice(&r.0);
    }
    out
}

/// The bytes of a probe frame (§8.3.8).
pub fn encode_probe(op: Op, law_id: &Digest, budget: u64, record: &[u8]) -> Vec<u8> {
    let mut out = vec![op.byte()];
    out.extend_from_slice(&law_id.0);
    put_u64(&mut out, budget);
    put_u32(&mut out, u32::try_from(record.len()).expect("a record within u32"));
    out.extend_from_slice(record);
    out
}
