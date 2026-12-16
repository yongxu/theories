//! Properties of the codec, on every accepted vector and on generated items:
//! `encode(decode(b)) = b`, and a single changed byte of an accepted item is
//! either refused or decodes to a different item with a different digest.

mod common;

use common::Vectors;
use daoli_wen_kernel::law::{self, Digest, LAW};
use daoli_wen_kernel::{
    decode, Constructor, Family, Field, Item, ItemKind, Label, Level, Limits, Outcome, Selector,
    TermId, Terms, Visibility,
};

/// xorshift64*: deterministic, no dependency.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn coin(&mut self) -> bool {
        self.next() & 1 == 1
    }
    fn digest(&mut self) -> Digest {
        let mut d = [0u8; 32];
        for c in d.chunks_mut(8) {
            c.copy_from_slice(&self.next().to_le_bytes());
        }
        Digest(d)
    }
}

/// Positions of a part of `len` bytes to change: every byte of a part up to
/// [`EVERY_BYTE_UP_TO`] bytes; of a longer part (the revision-3 vectors have
/// parts of 64 KiB, whose every byte decoded twice is quadratic), the first
/// and last 1024 bytes and 2048 more drawn at random.
fn positions(len: usize, rng: &mut Rng) -> Vec<usize> {
    if len <= EVERY_BYTE_UP_TO {
        return (0..len).collect();
    }
    let mut out: Vec<usize> = (0..1024).chain(len - 1024..len).collect();
    out.extend((0..2048).map(|_| 1024 + rng.below((len - 2048) as u64) as usize));
    out
}

const EVERY_BYTE_UP_TO: usize = 8192;

/// Every accepted decode of `(public, hidden)` with one byte changed must give a
/// different item whose face or root differs; returns (refused, decoded-different).
fn flip_all(public: &[u8], hidden: &[u8], rng: &mut Rng) -> (usize, usize) {
    let law_id = LAW.id();
    let original = decode(public, hidden, &Limits::DEFAULT).expect("accepted input");
    let face0 = law::face(&law_id, public);
    let root0 = law::root(&face0, hidden);
    let (mut refused, mut different) = (0, 0);
    for part in 0..2 {
        let len = if part == 0 { public.len() } else { hidden.len() };
        for i in positions(len, rng) {
            let bit = 1u8 << rng.below(8);
            for mask in [0xFF, bit] {
                let mut p = public.to_vec();
                let mut h = hidden.to_vec();
                if part == 0 {
                    p[i] ^= mask;
                } else {
                    h[i] ^= mask;
                }
                match decode(&p, &h, &Limits::DEFAULT) {
                    Err(r) => {
                        assert_eq!(r.outcome(), Outcome::Malformed, "{r}");
                        refused += 1;
                    }
                    Ok(item) => {
                        assert_ne!(item, original, "byte {i} of part {part} changed nothing");
                        assert_eq!(item.encode().unwrap(), (p.clone(), h.clone()));
                        let face = law::face(&law_id, &p);
                        let root = law::root(&face, &h);
                        assert!(face != face0 || root != root0);
                        if part == 0 {
                            assert_ne!(face, face0);
                        }
                        different += 1;
                    }
                }
            }
        }
    }
    (refused, different)
}

#[test]
fn roundtrip_and_single_byte_changes_on_every_accepted_vector() {
    let v = Vectors::load();
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut accepted, mut refused, mut different) = (0, 0, 0);
    for (id, _) in v.of_kind("item") {
        let (p, h) = v.parts(id);
        let Ok(item) = decode(&p, &h, &Limits::DEFAULT) else {
            continue;
        };
        accepted += 1;
        assert_eq!(item.encode().unwrap(), (p.clone(), h.clone()), "{id}");
        let (r, d) = flip_all(&p, &h, &mut rng);
        refused += r;
        different += d;
    }
    eprintln!("accepted vectors {accepted}; changed bytes refused {refused}, decoded to a different item {different}");
    assert!(accepted > 0 && refused > 0 && different > 0);
}

// ---- generated items

struct Gen<'a> {
    rng: &'a mut Rng,
    terms: Terms,
    universes: u32,
    faces: Vec<Digest>,
}

impl Gen<'_> {
    fn level(&mut self, depth: u32) -> Level {
        let pick = if depth >= 4 { self.rng.below(2) } else { self.rng.below(5) };
        match pick {
            0 => Level::Zero,
            1 if self.universes > 0 => Level::Param(self.rng.below(self.universes as u64) as u32),
            1 => Level::Zero,
            2 => Level::succ(self.level(depth + 1)),
            3 => Level::max(self.level(depth + 1), self.level(depth + 1)),
            _ => Level::imax(self.level(depth + 1), self.level(depth + 1)),
        }
    }

    /// A term whose free variables are below `scope`.
    fn term(&mut self, scope: u32, size: u32) -> TermId {
        let leaf = size == 0 || self.rng.below(3) == 0;
        if leaf {
            return match self.rng.below(3) {
                0 if scope > 0 => {
                    let i = self.rng.below(scope as u64) as u32;
                    self.terms.var(i)
                }
                0 | 1 => {
                    let l = self.level(0);
                    self.terms.sort(l)
                }
                _ => {
                    let face = self.faces[self.rng.below(self.faces.len() as u64) as usize];
                    let sel = match self.rng.below(3) {
                        0 => Selector::Item,
                        1 => Selector::Ctor(self.rng.below(3) as u32),
                        _ => Selector::Rec,
                    };
                    let n = self.rng.below(3);
                    let levels = (0..n).map(|_| self.level(0)).collect();
                    self.terms.reference(face, sel, levels)
                }
            };
        }
        let s = size - 1;
        match self.rng.below(4) {
            0 => {
                let a = self.term(scope, s / 2);
                let b = self.term(scope + 1, s / 2);
                self.terms.pi(a, b)
            }
            1 => {
                let a = self.term(scope, s / 2);
                let b = self.term(scope + 1, s / 2);
                self.terms.lam(a, b)
            }
            2 => {
                let a = self.term(scope, s / 2);
                let b = self.term(scope, s / 2);
                self.terms.app(a, b)
            }
            _ => {
                let a = self.term(scope, s / 3);
                let b = self.term(scope, s / 3);
                let c = self.term(scope + 1, s / 3);
                self.terms.let_(a, b, c)
            }
        }
    }

    fn terms_at(&mut self, n: u64, scope: impl Fn(u32) -> u32) -> Vec<TermId> {
        (0..n as u32).map(|j| self.term(scope(j), 6)).collect()
    }

    fn item(mut self) -> Item {
        let mut posits: Vec<Digest> = (0..self.rng.below(3)).map(|_| self.rng.digest()).collect();
        posits.sort();
        posits.dedup();
        let vis = |rng: &mut Rng| {
            if rng.coin() {
                Visibility::Shown
            } else {
                Visibility::Hidden
            }
        };
        let kind = match self.rng.below(3) {
            0 => {
                let visibility = vis(self.rng);
                let discriminator = match visibility {
                    Visibility::Shown => None,
                    // Whether a hidden definition must carry one needs typing.
                    Visibility::Hidden => self.rng.coin().then(|| self.rng.digest()),
                };
                let signature = self.term(0, 8);
                let body = self.term(0, 8);
                ItemKind::Definition {
                    visibility,
                    discriminator,
                    signature,
                    body,
                }
            }
            1 => {
                let label = [Label::Yan, Label::Yuan, Label::Wen][self.rng.below(3) as usize];
                let identifier = self.rng.digest();
                let signature = self.term(0, 8);
                ItemKind::Posit {
                    label,
                    identifier,
                    signature,
                }
            }
            _ => {
                let visibility = vis(self.rng);
                let discriminator = match visibility {
                    Visibility::Hidden => Some(self.rng.digest()),
                    Visibility::Shown => self.rng.coin().then(|| self.rng.digest()),
                };
                let p = self.rng.below(3) as u32;
                let m = self.rng.below(3);
                let params = self.terms_at(p as u64, |j| j);
                let indices = self.terms_at(m, |j| p + j);
                let mut constructors = Vec::new();
                for _ in 0..self.rng.below(3) {
                    let n = self.rng.below(3) as u32;
                    let mut fields = Vec::new();
                    for t in 0..n {
                        let base = p + t;
                        if self.rng.coin() {
                            fields.push(Field::Ordinary(self.term(base, 6)));
                        } else {
                            let k = self.rng.below(3) as u32;
                            let binders = self.terms_at(k as u64, |l| base + l);
                            let idx = self.terms_at(m, |_| base + k);
                            fields.push(Field::Recursive {
                                binders,
                                indices: idx,
                            });
                        }
                    }
                    let indices = self.terms_at(m, |_| p + n);
                    constructors.push(Constructor { fields, indices });
                }
                let sort = self.level(0);
                ItemKind::Family(Family {
                    visibility,
                    discriminator,
                    params,
                    indices,
                    sort,
                    constructors,
                })
            }
        };
        Item {
            universes: self.universes,
            posits,
            terms: self.terms,
            kind,
        }
    }
}

#[test]
fn generated_items_roundtrip_and_resist_single_byte_changes() {
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    let faces: Vec<Digest> = (0..3).map(|_| rng.digest()).collect();
    let (mut refused, mut different) = (0, 0);
    for _ in 0..300 {
        let universes = rng.below(3) as u32;
        let item = Gen {
            rng: &mut rng,
            terms: Terms::new(),
            universes,
            faces: faces.clone(),
        }
        .item();
        let (p, h) = item.encode().unwrap_or_else(|r| panic!("{r}: {item:?}"));
        let back = decode(&p, &h, &Limits::DEFAULT).expect("encoder output decodes");
        assert_eq!(back.encode().unwrap(), (p.clone(), h.clone()));
        // The decoded item is canonical: decoding is a fixed point.
        assert_eq!(decode(&p, &h, &Limits::DEFAULT).unwrap(), back);
        assert_eq!(back.referenced_faces(), item.referenced_faces());
        assert_eq!(back.posits, item.posits);
        let (r, d) = flip_all(&p, &h, &mut rng);
        refused += r;
        different += d;
    }
    eprintln!("generated: changed bytes refused {refused}, decoded to a different item {different}");
}
