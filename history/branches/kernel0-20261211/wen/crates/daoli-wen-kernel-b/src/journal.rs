//! A local append-only journal. Each published file is one complete operation.
//! A crash during writing can leave only an unpublished temporary file.
use std::{collections::BTreeMap, fs::{self, File, OpenOptions}, io::{self, Write}, path::{Path, PathBuf}};
use crate::{frame::Request, history::Entry, reply::Reply, sha256::hash, store::Store, wire::{Limits, Reader}};

fn invalid(message: &'static str) -> io::Error { io::Error::new(io::ErrorKind::InvalidData, message) }
fn field(out: &mut Vec<u8>, data: &[u8]) {
    out.extend((data.len() as u64).to_le_bytes());
    out.extend_from_slice(data);
}

fn record(entry: &Entry) -> io::Result<Vec<u8>> {
    let mut out = b"WEN-B1\0".to_vec();
    let l = entry.limits;
    for n in [l.public, l.hidden, l.probe, l.frame, entry.declared] { out.extend(n.to_le_bytes()); }
    out.extend(entry.reply.frame);
    out.push(entry.bytes.is_some().into());
    if let Some(bytes) = &entry.bytes { field(&mut out, bytes); }
    // Retain exact evidence and both collision preimages, even for a rolled-back frame.
    field(&mut out, &entry.reply.wire().map_err(|_| invalid("invalid native reply"))?);
    out.push(entry.manifest.is_some().into());
    if let Some(m) = entry.manifest { out.extend(m); }
    out.push(entry.collision.is_some().into());
    if let Some(c) = &entry.collision { field(&mut out, &c.0); field(&mut out, &c.1); }
    out.extend(hash(&out));
    Ok(out)
}

fn restore(store: &mut Store, data: &[u8]) -> io::Result<()> {
    let bad = |_| invalid("invalid journal record");
    let (body, sum) = data.split_at_checked(data.len().checked_sub(32).ok_or(invalid("short journal record"))?)
        .ok_or(invalid("short journal record"))?;
    if hash(body) != sum { return Err(invalid("journal checksum mismatch")); }
    let mut r = Reader(body.strip_prefix(b"WEN-B1\0").ok_or(invalid("unknown journal format"))?);
    let l = Limits::new(r.word().map_err(bad)?, r.word().map_err(bad)?, r.word().map_err(bad)?, r.word().map_err(bad)?)
        .ok_or(invalid("invalid limits"))?;
    let len = r.word().map_err(bad)?;
    let frame = r.digest().map_err(bad)?;
    let before = store.history().entries().len();
    if r.flag().map_err(bad)? {
        let n = usize::try_from(r.wide().map_err(bad)?).map_err(|_| invalid("invalid byte count"))?;
        let bytes = r.take(n).map_err(bad)?;
        if n > len as usize || len > l.frame { return Err(invalid("invalid retained length")); }
        store.run(bytes, len, l);
    } else {
        store.omitted_attempt(frame, len, l).ok_or(invalid("missing frame body"))?;
    }
    let e = store.history().entries().get(before).ok_or(invalid("unexpected probe in journal"))?;
    if record(e)? != data { return Err(invalid("journal replay mismatch")); }
    Ok(())
}

pub struct Journal {
    dir: PathBuf,
    _lock: File,
    store: Store,
    poisoned: bool,
}

impl Journal {
    /// Open or create a directory dedicated to this checker. One writer holds
    /// the lock for the session. Opening rechecks all published transactions.
    pub fn open(dir: impl AsRef<Path>) -> io::Result<Self> {
        let dir = dir.as_ref();
        match fs::create_dir(dir) {
            Ok(()) => {
                let parent = dir.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
                File::open(parent)?.sync_all()?;
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        let lock = OpenOptions::new().create(true).truncate(false).read(true).write(true).open(dir.join("lock"))?;
        lock.try_lock().map_err(io::Error::from)?;
        let mut paths = BTreeMap::new();
        for bucket in ["commits", "attempts"] {
            let path = dir.join(bucket);
            fs::create_dir_all(&path)?;
            for entry in fs::read_dir(path)? {
                let path = entry?.path();
                if path.extension().is_some_and(|e| e == "txn") {
                    let name = path.file_name().ok_or(invalid("missing transaction name"))?.to_owned();
                    if paths.insert(name, (bucket, path)).is_some() { return Err(invalid("duplicate sequence number")); }
                }
            }
        }
        File::open(dir)?.sync_all()?;
        let mut store = Store::default();
        for (i, (name, (bucket, path))) in paths.into_iter().enumerate() {
            if name.to_str() != Some(&format!("{i:020}.txn")) { return Err(invalid("journal sequence gap")); }
            restore(&mut store, &fs::read(path)?)?;
            if store.history().entries()[i].committed() != (bucket == "commits") {
                return Err(invalid("transaction in the wrong journal"));
            }
        }
        Ok(Self { dir: dir.to_owned(), _lock: lock, store, poisoned: false })
    }
    pub fn store(&self) -> &Store { &self.store }

    pub fn execute(&mut self, request: &Request) -> io::Result<Reply> {
        if self.poisoned { return Err(io::Error::other("reopen journal after write failure")); }
        let pending_run = self.store.prepare_request(request);
        let ordinal = self.store.history().entries().len();
        if let Some(entry) = &pending_run.entry {
            let data = record(entry)?;
            self.poisoned = true;
            let bucket = self.dir.join(if entry.committed() { "commits" } else { "attempts" });
            let pending = bucket.join("pending");
            let mut file = File::create(&pending)?;
            file.write_all(&data)?;
            file.sync_all()?;
            drop(file);
            fs::rename(pending, bucket.join(format!("{ordinal:020}.txn")))?;
            File::open(bucket)?.sync_all()?;
            self.poisoned = false;
        }
        Ok(self.store.publish(pending_run).reply())
    }
}
