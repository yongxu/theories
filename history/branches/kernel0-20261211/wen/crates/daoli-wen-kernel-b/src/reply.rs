//! Rule 8.24 envelopes and the two §12.3 answer formats.
use crate::{evidence::{frame_status, read_outcome, reason, string, write_outcome, Receipt},
    identity::law_id, item::decode_probe_record, sha256::Digest, store::{Answer, Run, Verdict},
    syntax::ProbeOp, wire::{count, Reader, Reason, Result}};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Payload {
    Committed { head: Digest, receipts: Vec<Receipt> },
    Stopped(Vec<Receipt>),
    FrameError(Reason),
    Probe { answer: Result<Answer>, used: u64 },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    pub frame: Digest,
    pub snapshot: Digest,
    pub payload: Payload,
}

impl Reply {
    pub fn from_run(run: &Run, checker: &str, version: &str) -> Self {
        let committed = matches!(run.verdict, Verdict::Committed { .. });
        let receipts = |items: &[crate::store::CheckedItem]| items.iter().map(|i| Receipt {
            law: law_id(), subject: i.subject, cone: i.cone.clone(), checker: checker.into(), version: version.into(),
            reason: i.reason, given: i.given, used: i.used, snapshot: run.snapshot_head,
            manifest: run.manifest.expect("admission passed frame preflight"), frame: run.digest,
            ordinal: i.ordinal.try_into().expect("manifest position fits u32"), committed,
        }).collect();
        let payload = match &run.verdict {
            Verdict::Committed { items, head } => Payload::Committed { head: *head, receipts: receipts(items) },
            Verdict::Stopped(items) => Payload::Stopped(receipts(items)),
            Verdict::FrameError(r) => Payload::FrameError(*r),
            Verdict::Probe { answer, used, .. } => Payload::Probe { answer: answer.clone(), used: *used },
        };
        Self { frame: run.digest, snapshot: run.snapshot_head, payload }
    }

    pub fn receipts(&self) -> &[Receipt] {
        match &self.payload { Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => receipts, _ => &[] }
    }

    pub fn body(&self) -> Result<Vec<u8>> {
        let (status, error) = match self.payload {
            Payload::Committed { .. } => (0,None),
            Payload::Stopped(_) => (1,None),
            Payload::FrameError(e) => (frame_status(e).ok_or(Reason::Tag)?,Some(e)),
            Payload::Probe { .. } => (5,None),
        };
        let mut out = vec![status];
        string(&mut out, error.map_or("", Reason::code))?;
        out.extend(self.frame);
        out.extend(self.snapshot);
        match &self.payload {
            Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => {
                self.check_receipts(receipts, status == 0)?;
                if let Payload::Committed { head, .. } = self.payload { out.extend(head); }
                out.extend(count(receipts.len())?.to_le_bytes());
                for rec in receipts {
                    let bytes = rec.body()?;
                    out.extend(count(bytes.len())?.to_le_bytes());
                    out.extend(bytes);
                }
            }
            Payload::FrameError(_) => {}
            Payload::Probe { answer, used } => {
                write_outcome(&mut out, answer.as_ref().err().copied())?;
                out.extend(used.to_le_bytes());
                if let Ok(a) = answer {
                    match a {
                        Answer::Inferred(record) => {
                            decode_probe_record(record, ProbeOp::Infer)?;
                            out.push(0);
                            out.extend(record);
                        }
                        Answer::Unrepresentable | Answer::Convertible => out.push(1),
                        Answer::NotConvertible => out.push(0),
                        Answer::TypesDiffer => out.push(2),
                    }
                }
            }
        }
        Ok(out)
    }

    fn check_receipts(&self, receipts: &[Receipt], committed: bool) -> Result<()> {
        let first = receipts.first().ok_or(Reason::Bound)?;
        for (i, r) in receipts.iter().enumerate() {
            let final_stop = !committed && i + 1 == receipts.len();
            if r.committed != committed || r.reason.is_some() != final_stop { return Err(Reason::Flag); }
            if r.snapshot != self.snapshot || r.frame != self.frame || r.manifest != first.manifest || r.law != first.law {
                return Err(Reason::Noncanonical);
            }
            // A singleton byte stop names its manifest position, including a later duplicate.
            let byte_stop = r.reason.is_some_and(|e| e.code().starts_with("malformed.") || e == Reason::Size);
            if byte_stop && receipts.len() != 1 || !byte_stop && r.ordinal as usize != i {
                return Err(Reason::Noncanonical);
            }
        }
        Ok(())
    }

    pub fn wire(&self) -> Result<Vec<u8>> {
        let body = self.body()?;
        let mut out = (body.len() as u64).to_le_bytes().to_vec();
        out.extend(body);
        Ok(out)
    }

    pub fn decode_wire(bytes: &[u8], op: Option<ProbeOp>) -> Result<Self> {
        let mut r = Reader(bytes);
        let n = usize::try_from(r.wide()?).map_err(|_| Reason::Truncated)?;
        let body = r.take(n)?;
        r.finish()?;
        Self::decode_body(body, op)
    }
    pub fn decode_body(bytes: &[u8], op: Option<ProbeOp>) -> Result<Self> {
        let mut r = Reader(bytes);
        let status = r.byte()?;
        if status > 5 { return Err(Reason::Tag); }
        let error = reason(&mut r)?;
        let frame = r.digest()?;
        let snapshot = r.digest()?;
        let payload = match (status, error) {
            (0 | 1, None) => {
                let head = if status == 0 { Some(r.digest()?) } else { None };
                let mut receipts = Vec::new();
                for _ in 0..r.word()? {
                    let n = r.word()?;
                    receipts.push(Receipt::decode(r.take(n as usize)?)?);
                }
                match head { Some(head) => Payload::Committed { head, receipts }, None => Payload::Stopped(receipts) }
            }
            (2..=4, Some(e)) if frame_status(e) == Some(status) => Payload::FrameError(e),
            (5, None) => {
                let op = op.ok_or(Reason::Tag)?;
                let code = read_outcome(&mut r)?;
                let used = r.wide()?;
                let answer = match code {
                    Some(e) => Err(e),
                    None => Ok(match (op, r.byte()?) {
                        (ProbeOp::Infer, 0) => {
                            let record = r.take(r.0.len())?;
                            decode_probe_record(record, ProbeOp::Infer)?;
                            Answer::Inferred(record.to_vec())
                        }
                        (ProbeOp::Infer, 1) => Answer::Unrepresentable,
                        (ProbeOp::Convert, 0) => Answer::NotConvertible,
                        (ProbeOp::Convert, 1) => Answer::Convertible,
                        (ProbeOp::Convert, 2) => Answer::TypesDiffer,
                        _ => return Err(Reason::Tag),
                    }),
                };
                Payload::Probe { answer, used }
            }
            _ => return Err(Reason::Tag),
        };
        r.finish()?;
        let reply = Self { frame, snapshot, payload };
        if status <= 1 { reply.check_receipts(reply.receipts(), status == 0)?; }
        Ok(reply)
    }
}
