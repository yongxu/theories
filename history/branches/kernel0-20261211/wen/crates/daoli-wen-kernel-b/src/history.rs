//! Committed transactions and failed attempts share chronological storage.
//! Only commits contribute to a snapshot and its head.
use std::rc::Rc;
use crate::{evidence::Receipt, identity::frame_digest, reply::{Payload, Reply}, sha256::Digest,
    store::{Store, Verdict}, Limits};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Collision(pub Vec<u8>, pub Vec<u8>);

#[derive(Clone, Debug)]
pub struct Entry {
    pub reply: Reply,
    pub manifest: Option<Digest>,
    pub declared: u32,
    pub bytes: Option<Rc<[u8]>>,
    pub limits: Limits,
    pub collision: Option<Collision>,
}
impl Entry {
    pub fn committed(&self) -> bool { matches!(self.reply.payload, Payload::Committed { .. }) }
    pub fn wire_length(&self) -> Option<u32> {
        (self.bytes.as_ref().is_none_or(|b| b.len() != self.declared as usize)).then_some(self.declared)
    }
}

#[derive(Clone, Debug, Default)]
pub struct History(Vec<Rc<Entry>>);

impl History {
    pub(crate) fn push(&mut self, entry: Entry) { self.0.push(Rc::new(entry)); }
    pub fn entries(&self) -> &[Rc<Entry>] { &self.0 }

    pub fn commits(&self, frame: Digest) -> impl Iterator<Item=&Entry> {
        self.0.iter().map(Rc::as_ref).filter(move |e| e.committed() && e.reply.frame == frame)
    }
    pub fn attempts(&self, snapshot: Digest, frame: Digest) -> impl Iterator<Item=&Entry> {
        self.0.iter().map(Rc::as_ref).filter(move |e| !e.committed() && e.reply.snapshot == snapshot && e.reply.frame == frame)
    }
    pub fn receipt(&self, digest: Digest) -> Option<&Receipt> {
        self.0.iter().filter(|e| e.committed()).flat_map(|e| e.reply.receipts())
            .find(|r| r.digest() == Ok(digest))
    }

    /// Rebuild the named snapshot from the committed prefix. The caller may
    /// supply the original frame independently of this log (§12.1 rule 12.3).
    pub fn replay(&self, claimed: &Receipt, bytes: &[u8], limits: Limits) -> bool {
        if !claimed.committed_acceptance() || claimed.body().is_err() || frame_digest(bytes) != claimed.frame {
            return false;
        }
        let Ok(len) = u32::try_from(bytes.len()) else { return false };
        let mut store = Store::default();
        for entry in self.0.iter().filter(|e| e.committed()) {
            if store.head() == claimed.snapshot { break; }
            let Some(bytes) = entry.bytes.as_deref() else { return false };
            let run = store.run(bytes, entry.declared, entry.limits);
            if !matches!(run.verdict, Verdict::Committed { .. }) || run.reply() != entry.reply { return false; }
        }
        if store.head() != claimed.snapshot { return false; }
        let reply = store.run(bytes, len, limits).reply();
        reply.receipts().get(claimed.ordinal as usize).is_some_and(|r| r.replay_equal(claimed))
    }
}
