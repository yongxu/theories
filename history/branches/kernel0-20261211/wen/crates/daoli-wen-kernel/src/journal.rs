//! A durable store: the store of [`crate::store`] behind an append-only
//! journal on disk (SPEC-0 rule 8.23 items 6–7: "写进库的只增不改的日志";
//! "写到一半中断的，重启时整次丢掉").
//!
//! Every operation is decided on the snapshot without changing anything;
//! its effect (a commit, or an attempt) is written to the journal as one
//! record and made durable (`sync_all`), and only then applied in memory and
//! answered. So `Committed` is never answered for a commit that a crash
//! could lose: the frame's bytes, the new head and every receipt are on disk
//! first. A write that fails is rolled back (the file is cut back to the
//! last complete record) and the operation answers an I/O error, the store
//! unchanged; if even the roll-back fails, the journal refuses every later
//! write.
//!
//! Recovery (`open`) reads the records in order. Each record carries its
//! length and a SHA-256 check, so a record cut short by a crash, or written
//! only in part, is recognised: it and everything after it are discarded,
//! after being copied to a file beside the journal (`<journal>.torn.<offset>`)
//! so that nothing is destroyed. Each complete commit is replayed: its frame
//! is decided again by this checker and must give exactly the recorded
//! commit (heads, manifest, receipts), or the journal is refused. Attempts
//! are restored as recorded. The store so rebuilt has the last complete
//! head and the whole attempt history.
//!
//! ```text
//! record  = u8 kind ‖ u64 n ‖ payload (n bytes) ‖ check (32)
//! check   = SHA-256("daoli-wen-kernel/journal" 0x00 ‖ kind ‖ n ‖ payload)
//! kind 00 = header:  magic ‖ law id ‖ string checker name ‖ string version
//! kind 01 = commit:  head before ‖ head after ‖ frame digest ‖ manifest ‖
//!                    bytes frame ‖ u32 R ‖ R × bytes receipt body
//! kind 02 = attempt: snapshot head ‖ frame digest ‖ opt bytes frame ‖
//!                    opt u32 wire length ‖ opt manifest ‖ u8 status ‖
//!                    string reason ‖ u32 R ‖ R × bytes receipt body ‖
//!                    opt (4 × bytes: the collision's stored and new parts)
//! bytes   = u32 length ‖ the bytes;  opt x = u8 0 | u8 1 ‖ x
//! ```
//!
//! The journal is this implementation's file format, not the law's: it is
//! in no digest. It names the checker that wrote it; a journal written by
//! another checker or version is refused (rule 8.13: a receipt is replayed
//! with the checker it names). One store writes a journal at a time: `open`
//! takes an exclusive lock on the file (rule 8.23 item 2: operations on one
//! store one after another).

use std::fs::{File, OpenOptions, TryLockError};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use crate::bytes::{put_string, put_u32, put_u64, Reader};
use crate::law::{Digest, LAW};
use crate::receipt::Receipt;
use crate::sha256::Sha256;
use crate::store::{request, Attempt, Collision, Commit, Effect, OpLimits, Reply, Status, Store};

const DOMAIN: &[u8] = b"daoli-wen-kernel/journal\0";
const MAGIC: &[u8] = b"daoli-wen-kernel journal 1";
const KIND_HEADER: u8 = 0x00;
const KIND_COMMIT: u8 = 0x01;
const KIND_ATTEMPT: u8 = 0x02;
/// Kind, length, check.
const RECORD_OVERHEAD: usize = 1 + 8 + 32;

/// What `open` found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Recovery {
    /// Complete commit records replayed.
    pub commits: usize,
    /// Complete attempt records restored.
    pub attempts: usize,
    /// When the journal ended in an incomplete record: the offset of its
    /// first byte (the journal now ends there), the number of bytes
    /// discarded, and the file they were copied to.
    pub torn: Option<(u64, u64, PathBuf)>,
}

/// A store whose every commit and attempt is on disk before it is answered.
#[derive(Debug)]
pub struct DurableStore {
    store: Store,
    journal: Journal,
    recovery: Recovery,
}

impl DurableStore {
    /// Open the journal at `path` (created when absent) for a store run by
    /// this crate's checker with `limits`, and rebuild the store from it.
    /// Fails if the file is not such a journal, was written by another
    /// checker or version, holds a complete commit that does not replay to
    /// the same commit, or is in use by another store.
    pub fn open(path: impl AsRef<Path>, limits: OpLimits) -> io::Result<DurableStore> {
        let path = path.as_ref().to_path_buf();
        let mut file = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&path)?;
        match file.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => {
                return Err(io::Error::new(io::ErrorKind::WouldBlock, "the journal is in use by another store"))
            }
            Err(TryLockError::Error(e)) => return Err(e),
        }
        let mut buf = Vec::new();
        file.read_to_end(&mut buf)?;
        let mut store = Store::new(limits);
        let header = record(KIND_HEADER, &header_payload(&store));
        let mut recovery = Recovery::default();
        let mut journal = Journal::new(file, path.clone(), 0);
        if buf.len() < header.len() && header.starts_with(&buf) {
            // Empty, or a header cut short when the journal was created.
            if !buf.is_empty() {
                recovery.torn = Some(save_torn(&path, 0, &buf)?);
                journal.cut(0)?;
            }
            journal.append(&header)?;
            sync_parent(&path);
            return Ok(DurableStore {
                store,
                journal,
                recovery,
            });
        }
        if !buf.starts_with(&header) {
            return Err(invalid("not a journal of this checker, law and version"));
        }
        let mut at = header.len();
        while let Some((kind, payload, end)) = next_record(&buf, at) {
            match kind {
                KIND_COMMIT => {
                    let commit = read_commit(payload)?;
                    let (_, effect) = store.decide(commit.frame.len() as u32, &commit.frame);
                    match &effect {
                        Effect::Commit(c) if c.0 == commit => {}
                        _ => return Err(invalid("a journal commit does not replay to the same commit")),
                    }
                    store.apply(effect);
                    recovery.commits += 1;
                }
                KIND_ATTEMPT => {
                    store.apply(Effect::Attempt(read_attempt(payload)?));
                    recovery.attempts += 1;
                }
                _ => return Err(invalid("a journal record of an unknown kind")),
            }
            at = end;
        }
        journal.len = at as u64;
        if at < buf.len() {
            recovery.torn = Some(save_torn(&path, at as u64, &buf[at..])?);
            journal.cut(at as u64)?;
        }
        Ok(DurableStore {
            store,
            journal,
            recovery,
        })
    }

    /// One operation (as [`Store::operate`]): decided, its effect made
    /// durable, then applied. An I/O error leaves the store unchanged and
    /// answers nothing.
    pub fn operate(&mut self, declared: u32, received: &[u8]) -> io::Result<Reply> {
        let (reply, effect) = self.store.decide(declared, received);
        match &effect {
            Effect::None => {}
            Effect::Attempt(a) => self.journal.append(&record(KIND_ATTEMPT, &attempt_payload(a)?))?,
            Effect::Commit(c) => self.journal.append(&record(KIND_COMMIT, &commit_payload(&c.0)?))?,
        }
        self.store.apply(effect);
        Ok(reply)
    }

    /// One request from a byte stream (as [`Store::serve`]).
    pub fn serve(&mut self, stream: &[u8]) -> io::Result<Option<(Vec<u8>, usize)>> {
        let Some((declared, received)) = request(stream) else {
            return Ok(None);
        };
        let reply = self.operate(declared, received)?;
        let wire = reply.wire().map_err(|r| invalid_reason("a reply", r))?;
        Ok(Some((wire, 4 + received.len())))
    }

    /// The store as rebuilt and kept up to date (its head, item table, log,
    /// attempts; replay).
    pub fn store(&self) -> &Store {
        &self.store
    }

    /// What `open` found.
    pub fn recovery(&self) -> &Recovery {
        &self.recovery
    }

    /// The journal's path.
    pub fn path(&self) -> &Path {
        &self.journal.path
    }

    #[cfg(test)]
    pub(crate) fn fail_next_write_after(&mut self, bytes: usize) {
        self.journal.fail_after = Some(bytes);
    }
}

#[derive(Debug)]
struct Journal {
    file: File,
    path: PathBuf,
    /// The length of the complete records.
    len: u64,
    /// A failed write could not be rolled back: no more writes.
    poisoned: bool,
    /// Test only: the next write stops after this many bytes and fails.
    #[cfg(test)]
    fail_after: Option<usize>,
}

impl Journal {
    fn new(file: File, path: PathBuf, len: u64) -> Journal {
        Journal {
            file,
            path,
            len,
            poisoned: false,
            #[cfg(test)]
            fail_after: None,
        }
    }

    /// Append one record and make it durable; on failure cut the file back
    /// to its complete records.
    fn append(&mut self, rec: &[u8]) -> io::Result<()> {
        if self.poisoned {
            return Err(io::Error::other("the journal could not be rolled back after a failed write"));
        }
        match self.write_durably(rec) {
            Ok(()) => {
                self.len += rec.len() as u64;
                Ok(())
            }
            Err(e) => {
                if self.cut(self.len).is_err() {
                    self.poisoned = true;
                }
                Err(e)
            }
        }
    }

    fn write_durably(&mut self, rec: &[u8]) -> io::Result<()> {
        self.file.seek(SeekFrom::Start(self.len))?;
        #[cfg(test)]
        if let Some(n) = self.fail_after.take() {
            self.file.write_all(&rec[..n.min(rec.len())])?;
            self.file.sync_all()?;
            return Err(io::Error::other("injected write failure"));
        }
        self.file.write_all(rec)?;
        self.file.sync_all()
    }

    /// Cut the file to `len` bytes, durably.
    fn cut(&mut self, len: u64) -> io::Result<()> {
        self.file.set_len(len)?;
        self.file.sync_all()?;
        self.len = len;
        Ok(())
    }
}

fn invalid(what: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, what.to_string())
}

fn invalid_reason(what: &str, r: crate::reason::Reason) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{what}: {r}"))
}

/// Make a new journal's directory entry durable. Best effort: some systems
/// cannot sync a directory.
fn sync_parent(path: &Path) {
    if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
        if let Ok(d) = File::open(dir) {
            let _ = d.sync_all();
        }
    }
}

/// Copy discarded bytes beside the journal before they are cut off.
fn save_torn(path: &Path, offset: u64, bytes: &[u8]) -> io::Result<(u64, u64, PathBuf)> {
    let mut name = path.as_os_str().to_owned();
    name.push(format!(".torn.{offset}"));
    let mut side = PathBuf::from(&name);
    let mut n = 1;
    while side.exists() {
        let mut again = name.clone();
        again.push(format!(".{n}"));
        side = PathBuf::from(again);
        n += 1;
    }
    let mut f = OpenOptions::new().write(true).create_new(true).open(&side)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    sync_parent(&side);
    Ok((offset, bytes.len() as u64, side))
}

fn record(kind: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(RECORD_OVERHEAD + payload.len());
    out.push(kind);
    put_u64(&mut out, payload.len() as u64);
    out.extend_from_slice(payload);
    let mut h = Sha256::new();
    h.update(DOMAIN);
    h.update(&out);
    out.extend_from_slice(&h.finalize());
    out
}

/// The complete record at `at`: its kind, payload and end. `None` when the
/// bytes from `at` are not a complete record with a matching check (a record
/// cut short or written only in part).
fn next_record(buf: &[u8], at: usize) -> Option<(u8, &[u8], usize)> {
    let rest = buf.get(at..)?;
    if rest.len() < RECORD_OVERHEAD {
        return None;
    }
    let n = usize::try_from(u64::from_le_bytes(rest[1..9].try_into().ok()?)).ok()?;
    let end = n.checked_add(RECORD_OVERHEAD).filter(|&e| e <= rest.len())?;
    let (body, check) = rest[..end].split_at(end - 32);
    let mut h = Sha256::new();
    h.update(DOMAIN);
    h.update(body);
    if h.finalize() != check {
        return None;
    }
    Some((rest[0], &body[9..], at + end))
}

fn header_payload(store: &Store) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&LAW.id().0);
    put_string(&mut out, &store.checker().name);
    put_string(&mut out, &store.checker().version);
    out
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) -> io::Result<()> {
    put_u32(out, u32::try_from(b.len()).map_err(|_| invalid("a journal field over 4 GiB"))?);
    out.extend_from_slice(b);
    Ok(())
}

fn put_receipts(out: &mut Vec<u8>, rs: &[Receipt]) -> io::Result<()> {
    put_u32(out, u32::try_from(rs.len()).map_err(|_| invalid("too many receipts"))?);
    for r in rs {
        put_bytes(out, &r.body().map_err(|e| invalid_reason("a receipt", e))?)?;
    }
    Ok(())
}

fn commit_payload(c: &Commit) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    for d in [&c.head_before, &c.head_after, &c.frame_digest, &c.manifest] {
        out.extend_from_slice(&d.0);
    }
    put_bytes(&mut out, &c.frame)?;
    put_receipts(&mut out, &c.receipts)?;
    Ok(out)
}

fn attempt_payload(a: &Attempt) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    out.extend_from_slice(&a.snapshot_head.0);
    out.extend_from_slice(&a.frame_digest.0);
    match &a.frame {
        None => out.push(0),
        Some(f) => {
            out.push(1);
            put_bytes(&mut out, f)?;
        }
    }
    match a.wire_length {
        None => out.push(0),
        Some(l) => {
            out.push(1);
            put_u32(&mut out, l);
        }
    }
    match &a.manifest {
        None => out.push(0),
        Some(m) => {
            out.push(1);
            out.extend_from_slice(&m.0);
        }
    }
    out.push(a.status.byte());
    put_string(&mut out, &a.reason);
    put_receipts(&mut out, &a.receipts)?;
    match &a.collision {
        None => out.push(0),
        Some(c) => {
            out.push(1);
            for b in [&c.stored.0, &c.stored.1, &c.new.0, &c.new.1] {
                put_bytes(&mut out, b)?;
            }
        }
    }
    Ok(out)
}

/// A complete record's payload that does not read is not a torn write (its
/// check matched): the journal is refused.
fn bad(r: crate::reason::Reason) -> io::Error {
    invalid_reason("a complete journal record does not read", r)
}

fn get_bytes(r: &mut Reader) -> io::Result<Vec<u8>> {
    let n = r.u32().map_err(bad)?;
    Ok(r.take(n as usize).map_err(bad)?.to_vec())
}

fn get_receipts(r: &mut Reader) -> io::Result<Vec<Receipt>> {
    let n = r.u32().map_err(bad)?;
    let mut out = Vec::new();
    for _ in 0..n {
        out.push(Receipt::decode(&get_bytes(r)?).map_err(bad)?);
    }
    Ok(out)
}

fn get_flag(r: &mut Reader) -> io::Result<bool> {
    match r.u8().map_err(bad)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(invalid("a journal flag outside 0, 1")),
    }
}

fn read_commit(payload: &[u8]) -> io::Result<Commit> {
    let mut r = Reader::new(payload);
    let mut d = || r.digest().map_err(bad);
    let (head_before, head_after, frame_digest, manifest) = (d()?, d()?, d()?, d()?);
    let frame = get_bytes(&mut r)?;
    let receipts = get_receipts(&mut r)?;
    r.finish().map_err(bad)?;
    Ok(Commit {
        head_before,
        head_after,
        frame_digest,
        frame,
        manifest,
        receipts,
    })
}

fn read_attempt(payload: &[u8]) -> io::Result<Attempt> {
    let mut r = Reader::new(payload);
    let snapshot_head = r.digest().map_err(bad)?;
    let frame_digest = r.digest().map_err(bad)?;
    let frame = if get_flag(&mut r)? { Some(get_bytes(&mut r)?) } else { None };
    let wire_length = if get_flag(&mut r)? { Some(r.u32().map_err(bad)?) } else { None };
    let manifest: Option<Digest> = if get_flag(&mut r)? { Some(r.digest().map_err(bad)?) } else { None };
    let status = Status::from_byte(r.u8().map_err(bad)?).ok_or_else(|| invalid("a journal status"))?;
    let reason = r.string().map_err(bad)?;
    let receipts = get_receipts(&mut r)?;
    let collision = if get_flag(&mut r)? {
        let (a, b, c, d) = (get_bytes(&mut r)?, get_bytes(&mut r)?, get_bytes(&mut r)?, get_bytes(&mut r)?);
        Some(Collision {
            stored: (a, b),
            new: (c, d),
        })
    } else {
        None
    };
    r.finish().map_err(bad)?;
    Ok(Attempt {
        snapshot_head,
        frame_digest,
        frame,
        wire_length,
        manifest,
        status,
        reason,
        receipts,
        collision,
    })
}

#[cfg(test)]
mod tests {
    //! The crash tests (finding 1 of the review of the third slice).

    use super::*;
    use crate::frame::encode_admit;
    use crate::item::{Item, ItemKind, Visibility};
    use crate::level::Level;
    use crate::store::Payload;
    use crate::term::{Selector, Terms};

    /// A fresh directory under the system's temporary directory.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("daoli-wen-kernel-journal-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// `d_k : Sort 1 := Sort 0` with a distinct signature level per `k`
    /// (`Sort 1` written as `max 1 … 1`), or citing `cite`.
    fn def(k: usize, cite: Option<Digest>) -> (Vec<u8>, Vec<u8>) {
        let mut t = Terms::new();
        let mut l = Level::one();
        for _ in 0..k {
            l = Level::max(l, Level::one());
        }
        let sig = t.sort(l);
        let body = match cite {
            None => t.sort(Level::Zero),
            Some(f) => t.reference(f, Selector::Item, vec![]),
        };
        Item {
            universes: 0,
            posits: vec![],
            terms: t,
            kind: ItemKind::Definition {
                visibility: Visibility::Shown,
                discriminator: None,
                signature: sig,
                body,
            },
        }
        .encode()
        .unwrap()
    }

    fn frame(items: &[(Vec<u8>, Vec<u8>)]) -> Vec<u8> {
        encode_admit(&LAW.id(), 1_000_000, items, &[])
    }

    fn run(s: &mut DurableStore, f: &[u8]) -> Reply {
        s.operate(f.len() as u32, f).unwrap()
    }

    #[test]
    fn a_commit_is_on_disk_before_it_is_answered_and_survives_a_restart() {
        let dir = scratch("restart");
        let path = dir.join("store.journal");
        let mut s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        let d0 = def(0, None);
        let r = run(&mut s, &frame(&[d0.clone()]));
        assert_eq!(r.status, Status::Committed);
        // Answered: the last record on disk is that complete commit.
        let disk = std::fs::read(&path).unwrap();
        let (_, header, end) = next_record(&disk, 0).unwrap();
        assert_eq!(header, &header_payload(s.store())[..]);
        let (kind, payload, end) = next_record(&disk, end).unwrap();
        assert_eq!((kind, end), (KIND_COMMIT, disk.len()));
        let commit = read_commit(payload).unwrap();
        let Payload::Committed { new_head, receipts } = &r.payload else { panic!() };
        assert_eq!((&commit.head_after, &commit.receipts), (new_head, receipts));
        // A failure is journaled too (the attempt history); here from a
        // byte stream, `u32 L ‖ frame`.
        let cut = frame(&[d0.clone()]);
        let mut stream = 45u32.to_le_bytes().to_vec();
        stream.extend_from_slice(&cut[..45]);
        let (wire, used) = s.serve(&stream).unwrap().unwrap();
        assert_eq!(used, stream.len());
        let r = Reply::decode_body(&wire[8..]).unwrap();
        assert_eq!(r.status, Status::FrameMalformed);
        assert_eq!(s.serve(&[0, 0]).unwrap(), None);
        let (head, log, attempts) = (s.store().head(), s.store().log().to_vec(), s.store().attempts().to_vec());
        drop(s);
        let s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        assert_eq!(s.store().head(), head);
        assert_eq!(s.store().log(), &log[..]);
        assert_eq!(s.store().attempts(), &attempts[..]);
        assert_eq!(s.recovery(), &Recovery { commits: 1, attempts: 1, torn: None });
        // The rebuilt store replays its receipts.
        for r in &log[0].receipts {
            assert!(s.store().replay(r, None).is_ok());
        }
        // Another store cannot write the same journal at the same time.
        let other = DurableStore::open(&path, OpLimits::DEFAULT).unwrap_err();
        assert_eq!(other.kind(), io::ErrorKind::WouldBlock);
        drop(s);
        // Another checker version (other limits) does not open it.
        let mut limits = OpLimits::DEFAULT;
        limits.probe += 1;
        assert_eq!(DurableStore::open(&path, limits).unwrap_err().kind(), io::ErrorKind::InvalidData);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_half_written_record_beside_committed_ones_is_discarded_and_kept_aside() {
        let dir = scratch("crash");
        let path = dir.join("store.journal");
        let mut s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        let (d0, d1) = (def(0, None), def(1, None));
        assert_eq!(run(&mut s, &frame(&[d0.clone()])).status, Status::Committed);
        assert_eq!(run(&mut s, &frame(&[d1.clone()])).status, Status::Committed);
        let failed = run(&mut s, &frame(&[d0.clone(), d0.clone()]));
        assert_eq!(failed.status, Status::ItemStop);
        let (head, log, attempts) = (s.store().head(), s.store().log().to_vec(), s.store().attempts().to_vec());
        let good_len = std::fs::metadata(&path).unwrap().len();
        // A third commit, then a crash halfway through writing its record:
        // what is on disk is the complete records and half of that one.
        let face0 = crate::law::face(&LAW.id(), &d0.0);
        let f2 = frame(&[def(2, Some(face0))]);
        let mut probe = s.store().clone();
        let (_, effect) = probe.decide(f2.len() as u32, &f2);
        let Effect::Commit(c) = &effect else { panic!() };
        let rec = record(KIND_COMMIT, &commit_payload(&c.0).unwrap());
        probe.apply(effect);
        drop(s);
        let mut f = OpenOptions::new().append(true).open(&path).unwrap();
        f.write_all(&rec[..rec.len() / 2]).unwrap();
        drop(f);

        let mut s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        assert_eq!(s.store().head(), head, "the last complete head");
        assert_eq!(s.store().log(), &log[..]);
        assert_eq!(s.store().attempts(), &attempts[..], "the attempt history is kept");
        let (offset, n, side) = s.recovery().torn.clone().expect("a torn record");
        assert_eq!((offset, n), (good_len, (rec.len() / 2) as u64));
        assert_eq!(std::fs::read(&side).unwrap(), rec[..rec.len() / 2], "the discarded bytes are kept aside");
        assert_eq!(std::fs::metadata(&path).unwrap().len(), good_len);
        // The store goes on from the last complete head; the same commit,
        // made again, gives the head the interrupted one would have.
        assert_eq!(run(&mut s, &f2).status, Status::Committed);
        assert_eq!(s.store().head(), probe.head());
        drop(s);
        let s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        assert_eq!(s.store().head(), probe.head());
        assert_eq!(s.recovery().commits, 3);
        assert_eq!(s.recovery().attempts, 1);
        assert!(s.recovery().torn.is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_failed_write_answers_an_error_and_changes_nothing() {
        let dir = scratch("fail");
        let path = dir.join("store.journal");
        let mut s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        assert_eq!(run(&mut s, &frame(&[def(0, None)])).status, Status::Committed);
        let (head, len) = (s.store().head(), std::fs::metadata(&path).unwrap().len());
        let f = frame(&[def(1, None)]);
        s.fail_next_write_after(20);
        assert!(s.operate(f.len() as u32, &f).is_err(), "no answer without a durable record");
        assert_eq!(s.store().head(), head, "the store is unchanged");
        assert_eq!(s.store().log().len(), 1);
        assert_eq!(std::fs::metadata(&path).unwrap().len(), len, "the partial record is cut off");
        assert_eq!(run(&mut s, &f).status, Status::Committed);
        let head = s.store().head();
        drop(s);
        let s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        assert_eq!((s.store().head(), s.recovery().commits), (head, 2));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_complete_record_that_does_not_replay_is_refused() {
        let dir = scratch("forged");
        let path = dir.join("store.journal");
        let mut s = DurableStore::open(&path, OpLimits::DEFAULT).unwrap();
        assert_eq!(run(&mut s, &frame(&[def(0, None)])).status, Status::Committed);
        let mut c = s.store().log()[0].clone();
        drop(s);
        // A well-formed record whose recorded head is not the frame's.
        c.head_after = Digest([9; 32]);
        let mut disk = std::fs::read(&path).unwrap();
        let (_, _, end) = next_record(&disk, 0).unwrap();
        disk.truncate(end);
        disk.extend_from_slice(&record(KIND_COMMIT, &commit_payload(&c).unwrap()));
        std::fs::write(&path, &disk).unwrap();
        assert_eq!(DurableStore::open(&path, OpLimits::DEFAULT).unwrap_err().kind(), io::ErrorKind::InvalidData);
        // A file that is not a journal is refused, not cut.
        std::fs::write(&path, vec![b'x'; 4096]).unwrap();
        assert_eq!(DurableStore::open(&path, OpLimits::DEFAULT).unwrap_err().kind(), io::ErrorKind::InvalidData);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
