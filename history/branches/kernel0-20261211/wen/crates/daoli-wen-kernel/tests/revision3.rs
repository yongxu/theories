//! What revision 3 of law 1 changes at the level of items (SPEC-0 §0.4, the
//! fourth table; rules 8.13, 8.20, 8.21; §8.3.5–8.3.7): the law preimage, the
//! vector directory, the bounds on universe parameters and on the level
//! arguments of a reference, and the named constants of the format (the cone
//! bound and its marker, the string bound, the lower bounds of the length
//! limits). Rule 3.7's level substitution, now stated once for both cases, is
//! what the families tests already check (small elimination keeps `param i`,
//! large shifts it by one).

mod kit;

use daoli_wen_kernel::law::{
    self, Digest, CONE_UNLISTED, LAW, LAW_VECTOR_DIR, MAX_CONE, MAX_LEVEL_DEPTH, MAX_REF_LEVELS,
    MAX_STRING, MAX_UNIVERSES, MIN_FRAME_LIMIT, MIN_PART_LIMIT,
};
use daoli_wen_kernel::{decode, Item, ItemKind, Label, Level, Limits, Reason, Selector, Terms};

#[test]
fn the_law_is_one_revision_three_not_frozen() {
    assert_eq!((LAW.number, LAW.revision, LAW.frozen), (1, 3, false));
    assert_eq!(LAW_VECTOR_DIR, "law-1r3");
    let mut want = b"WEN-K0/law\0".to_vec();
    want.extend_from_slice(&[1, 0, 0, 0, 3, 0, 0, 0, 0]);
    assert_eq!(LAW.preimage(), want);
    assert_eq!(LAW.id(), Digest::of(&want));
}

#[test]
fn the_format_bounds_are_the_numbers_of_rule_8_20() {
    assert_eq!(MAX_UNIVERSES, 255);
    assert_eq!(MAX_REF_LEVELS, 256);
    assert_eq!(MAX_LEVEL_DEPTH, 256);
    assert_eq!(MAX_CONE, 1 << 20);
    assert_eq!(CONE_UNLISTED, 0xFFFF_FFFF);
    assert_eq!(MAX_STRING, 4096);
    assert_eq!(MIN_PART_LIMIT, 65_536);
    assert_eq!(MIN_FRAME_LIMIT, 1 << 20);
    // This implementation's limits respect the lower bounds (rule 8.20 item 5).
    assert!(Limits::DEFAULT.max_public >= MIN_PART_LIMIT);
    assert!(Limits::DEFAULT.max_hidden >= MIN_PART_LIMIT);
}

/// A posit `Π (x : Sort param_{u−1}), Sort 0` with `u` universe parameters,
/// or `Sort 0` when `u` is 0.
fn posit_with(universes: u32) -> Item {
    let mut t = Terms::new();
    let sig = if universes == 0 {
        t.sort(Level::Zero)
    } else {
        let a = t.sort(Level::Param(universes - 1));
        let b = t.sort(Level::Zero);
        t.pi(a, b)
    };
    Item {
        universes,
        posits: vec![],
        terms: t,
        kind: ItemKind::Posit {
            label: Label::Yan,
            identifier: law::disc_from_text("revision3/universes"),
            signature: sig,
        },
    }
}

#[test]
fn at_most_255_universe_parameters() {
    let (p, h) = posit_with(255).encode().expect("255 parameters are legal");
    assert_eq!(decode(&p, &h, &Limits::DEFAULT).map(|i| i.universes), Ok(255));
    // 256 and 0xFFFFFFFF are malformed.bound, whatever follows the count.
    assert_eq!(posit_with(256).encode(), Err(Reason::Bound));
    for count in [256u32, 0xFFFF_FFFE, 0xFFFF_FFFF] {
        let mut q = p.clone();
        q[1..5].copy_from_slice(&count.to_le_bytes());
        assert_eq!(decode(&q, &h, &Limits::DEFAULT), Err(Reason::Bound), "{count}");
    }
}

/// A definition whose signature is `Sort 0` and whose body is a reference to
/// `face` with `n` levels `zero` (the reference need not resolve: this is the
/// byte step only).
fn reference_with(n: usize) -> Item {
    let mut t = Terms::new();
    let sig = t.sort(Level::Zero);
    let face = law::disc_from_text("revision3/somewhere");
    let body = t.reference(face, Selector::Rec, vec![Level::Zero; n]);
    Item {
        universes: 0,
        posits: vec![],
        terms: t,
        kind: ItemKind::Definition {
            visibility: daoli_wen_kernel::Visibility::Hidden,
            discriminator: Some(law::disc_from_text("revision3/data")),
            signature: sig,
            body,
        },
    }
}

#[test]
fn a_reference_carries_at_most_256_level_arguments() {
    let (p, h) = reference_with(256).encode().expect("256 level arguments are legal");
    assert!(decode(&p, &h, &Limits::DEFAULT).is_ok());
    assert_eq!(reference_with(257).encode(), Err(Reason::Bound));
    // Decided when the count is read: a count above 256 is malformed.bound
    // even when the levels it announces are missing.
    let (_, h256) = reference_with(256).encode().unwrap();
    let count_at = h256
        .windows(4)
        .position(|w| w == 256u32.to_le_bytes())
        .expect("the count is in the hidden part");
    let mut cut = h256[..count_at].to_vec();
    cut.extend_from_slice(&257u32.to_le_bytes());
    assert_eq!(decode(&p, &cut, &Limits::DEFAULT), Err(Reason::Bound));
}

#[test]
fn the_largest_family_has_a_recursor_of_256_levels() {
    // An empty family with 255 universe parameters eliminates into any sort:
    // its recursor takes 256 level arguments, the most a reference can carry.
    let fam = kit::Fam {
        universes: 255,
        visibility: daoli_wen_kernel::Visibility::Shown,
        discriminator: kit::disc("revision3/Empty255"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: Level::succ(Level::Param(254)),
        ctors: vec![],
    }
    .item();
    let mut env = daoli_wen_kernel::Environment::new();
    let f = kit::accept(&mut env, &fam);
    let d = env.derived(&f).unwrap();
    assert!(d.large);
    assert_eq!(d.rec_universes, 256);
}
