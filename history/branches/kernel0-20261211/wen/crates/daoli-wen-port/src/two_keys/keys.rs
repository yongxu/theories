//! The two keys side by side: one store of each, fed the same request bytes through their
//! public operational entry points (`daoli_wen_kernel::Store::operate`, `wen_kernel_b::store::
//! Store::run`), each answering with its reply on the wire.

use super::reply::D;
use daoli_wen_kernel as ka;
use wen_kernel_b as kb;

/// A checker's length limits (rule 8.20), the same for both keys; `None` in [`Keys::new`]
/// takes each key's default profile (16 MiB parts and probe records, 64 MiB frames in both).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Profile {
    pub public: u32,
    pub hidden: u32,
    pub probe: u32,
    pub frame: u32,
}

impl Profile {
    /// Both keys' default profile.
    pub const DEFAULT: Profile = Profile {
        public: 16 << 20,
        hidden: 16 << 20,
        probe: 16 << 20,
        frame: 64 << 20,
    };
}

#[derive(Clone)]
pub struct Keys {
    pub a: ka::Store,
    pub b: kb::store::Store,
    limits_b: kb::Limits,
    /// The length limits both keys run with.
    pub profile: Profile,
}

/// Both replies to one request, as wire bytes; `Err` when a key could not write its reply.
pub struct Exchange {
    pub a: Result<Vec<u8>, String>,
    pub b: Result<Vec<u8>, String>,
}

impl Keys {
    pub fn new(profile: Option<Profile>) -> Keys {
        let (la, lb) = match profile {
            None => {
                let p = Profile::DEFAULT;
                (ka::OpLimits::DEFAULT, kb::Limits::new(p.public, p.hidden, p.probe, p.frame).expect("the default profile"))
            }
            Some(p) => (
                ka::OpLimits {
                    item: ka::Limits {
                        max_public: p.public as usize,
                        max_hidden: p.hidden as usize,
                    },
                    probe: p.probe as usize,
                    frame: p.frame as usize,
                },
                kb::Limits::new(p.public, p.hidden, p.probe, p.frame).expect("a profile within rule 8.20 item 5"),
            ),
        };
        let default = ka::OpLimits::DEFAULT;
        assert!(
            profile.is_some()
                || (default.item.max_public, default.item.max_hidden, default.probe, default.frame)
                    == (Profile::DEFAULT.public as usize, Profile::DEFAULT.hidden as usize, Profile::DEFAULT.probe as usize, Profile::DEFAULT.frame as usize),
            "the first key's default profile is the one the harness assumes"
        );
        Keys {
            a: ka::Store::new(la),
            b: kb::store::Store::default(),
            limits_b: lb,
            profile: profile.unwrap_or(Profile::DEFAULT),
        }
    }

    /// One request: the outer length `declared` and the bytes that came (fewer than `declared`
    /// when the stream ended early).
    pub fn submit(&mut self, declared: u32, bytes: &[u8]) -> Exchange {
        let a = self
            .a
            .operate(declared, bytes)
            .wire()
            .map_err(|r| format!("first key wrote no reply: {}", r.code()));
        let b = self
            .b
            .run(bytes, declared, self.limits_b)
            .reply()
            .wire()
            .map_err(|r| format!("second key wrote no reply: {}", r.code()));
        Exchange { a, b }
    }

    pub fn heads(&self) -> (D, D) {
        (self.a.head().0, self.b.head())
    }

    /// The stored posit set of a face, ascending, in each key.
    pub fn posits(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>) {
        let a = self
            .a
            .environment()
            .posit_set(&ka::Digest(*face))
            .map(|s| s.iter().map(|d| d.0).collect());
        let b = self.b.posits(face).map(|s| s.iter().copied().collect());
        (a, b)
    }

    /// The accepted roots of a face, in the order received, in each key.
    pub fn roots(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>) {
        let a = self
            .a
            .environment()
            .roots(&ka::Digest(*face))
            .map(|v| v.into_iter().map(|d| d.0).collect());
        let b: Vec<D> = self.b.roots(face).collect();
        (a, (!b.is_empty()).then_some(b))
    }
}

/// What the comparison reads from the two stores after a request: each key's stored posit set
/// and accepted roots of a face, and both heads. [`Keys`] is one; a test can plant a
/// difference in another.
pub trait View {
    fn posits(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>);
    fn roots(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>);
    fn heads(&self) -> (D, D);
}

impl View for Keys {
    fn posits(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>) {
        Keys::posits(self, face)
    }
    fn roots(&self, face: &D) -> (Option<Vec<D>>, Option<Vec<D>>) {
        Keys::roots(self, face)
    }
    fn heads(&self) -> (D, D) {
        Keys::heads(self)
    }
}

/// Frame bytes written here from §8.3.8, independent of both keys' encoders.
pub fn admit_frame(law: &D, budget: u64, items: &[(Vec<u8>, Vec<u8>)], selection: &[(D, D)]) -> Vec<u8> {
    let mut out = vec![0u8];
    out.extend_from_slice(law);
    out.extend_from_slice(&budget.to_le_bytes());
    out.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for (p, h) in items {
        out.extend_from_slice(&(p.len() as u32).to_le_bytes());
        out.extend_from_slice(p);
        out.extend_from_slice(&(h.len() as u32).to_le_bytes());
        out.extend_from_slice(h);
    }
    out.extend_from_slice(&(selection.len() as u32).to_le_bytes());
    for (f, r) in selection {
        out.extend_from_slice(f);
        out.extend_from_slice(r);
    }
    out
}

/// A probe frame (§8.3.8): `op` 1 is `infer_closed`, 2 is `conv_closed`.
pub fn probe_frame(op: u8, law: &D, budget: u64, record: &[u8]) -> Vec<u8> {
    let mut out = vec![op];
    out.extend_from_slice(law);
    out.extend_from_slice(&budget.to_le_bytes());
    out.extend_from_slice(&(record.len() as u32).to_le_bytes());
    out.extend_from_slice(record);
    out
}

/// An admission frame read back into its items and selection, when it is one that
/// [`admit_frame`] could have written (complete, no trailing bytes).
pub fn read_admit(frame: &[u8]) -> Option<(u64, Vec<(Vec<u8>, Vec<u8>)>, Vec<(D, D)>)> {
    if frame.len() < 45 || frame[0] != 0 {
        return None;
    }
    let budget = u64::from_le_bytes(frame[33..41].try_into().unwrap());
    let mut at = 41;
    let u32_at = |at: &mut usize| -> Option<u32> {
        let v = u32::from_le_bytes(frame.get(*at..*at + 4)?.try_into().unwrap());
        *at += 4;
        Some(v)
    };
    let n = u32_at(&mut at)?;
    let mut items = Vec::new();
    for _ in 0..n {
        let lp = u32_at(&mut at)? as usize;
        let p = frame.get(at..at.checked_add(lp)?)?.to_vec();
        at += lp;
        let lh = u32_at(&mut at)? as usize;
        let h = frame.get(at..at.checked_add(lh)?)?.to_vec();
        at += lh;
        items.push((p, h));
    }
    let k = u32_at(&mut at)?;
    let mut selection = Vec::new();
    for _ in 0..k {
        let f: D = frame.get(at..at + 32)?.try_into().unwrap();
        let r: D = frame.get(at + 32..at + 64)?.try_into().unwrap();
        at += 64;
        selection.push((f, r));
    }
    (at == frame.len()).then_some((budget, items, selection))
}
