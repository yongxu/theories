//! The basic units of §8.3.1 for frames, receipts, Lean evidence, probe
//! answers and replies: little-endian `u32` and `u64`, 32-byte digests, and
//! strings (a `u32` count of UTF-8 bytes, at most [`MAX_STRING`], then the
//! bytes). Items have their own reader in `codec`.

use crate::law::{Digest, MAX_STRING};
use crate::reason::Reason;

/// A reader over bytes that never reads past the end. A short read is the
/// `short` reason (`malformed.truncated` for records and evidence; frames
/// report their own).
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Reader { bytes, at: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.bytes.len() - self.at
    }

    pub fn take(&mut self, n: usize) -> Result<&'a [u8], Reason> {
        if self.remaining() < n {
            return Err(Reason::Truncated);
        }
        let s = &self.bytes[self.at..self.at + n];
        self.at += n;
        Ok(s)
    }

    pub fn u8(&mut self) -> Result<u8, Reason> {
        Ok(self.take(1)?[0])
    }

    pub fn u32(&mut self) -> Result<u32, Reason> {
        let s = self.take(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub fn u64(&mut self) -> Result<u64, Reason> {
        let s = self.take(8)?;
        let mut b = [0u8; 8];
        b.copy_from_slice(s);
        Ok(u64::from_le_bytes(b))
    }

    pub fn digest(&mut self) -> Result<Digest, Reason> {
        let mut d = [0u8; 32];
        d.copy_from_slice(self.take(32)?);
        Ok(Digest(d))
    }

    /// A string: its byte count first (more than [`MAX_STRING`] is
    /// `malformed.bound`, decided by the count), then valid UTF-8
    /// (`malformed.utf8`).
    pub fn string(&mut self) -> Result<String, Reason> {
        let n = self.u32()?;
        if n > MAX_STRING {
            return Err(Reason::Bound);
        }
        let b = self.take(n as usize)?;
        String::from_utf8(b.to_vec()).map_err(|_| Reason::Utf8)
    }

    pub fn finish(&self) -> Result<(), Reason> {
        if self.remaining() == 0 {
            Ok(())
        } else {
            Err(Reason::Trailing)
        }
    }
}

pub(crate) fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// A string as written: its UTF-8 byte count, then the bytes. Strings this
/// crate writes are within [`MAX_STRING`] (reason codes, and checker names
/// and versions checked when a store is made).
pub(crate) fn put_string(out: &mut Vec<u8>, s: &str) {
    put_u32(out, u32::try_from(s.len()).expect("a string within u32"));
    out.extend_from_slice(s.as_bytes());
}
