//! The three tests every checker of law 1 carries itself (SPEC-0 rule 12.13):
//! they cannot be byte vectors, because they look inside the checker, need a
//! SHA-256 collision, or need a bound smaller than the law's.
//!
//! 1. The private recursor check runs: instrumentation records every
//!    synthesised recursor type checked in the private environment `E⁺`
//!    (rules 3.10, 3.13), for shown and hidden families alike.
//! 2. Injected digest collisions: the face and root functions are replaced by
//!    ones that collide, and the new item is `refused.collision`, the store
//!    unchanged; inside a frame the pair is not `malformed.manifest-duplicate`
//!    (rules 8.6, 8.23 item 3).
//! 3. An injected small cone bound (2 instead of `2²⁰`): accepted, refused and
//!    unsupported items with larger cones are all `unsupported.cone` with the
//!    marker, before anything else of the library step, and the operation
//!    stops with the store unchanged; then the reply bytes and attempt log of
//!    an over-long hidden part with a public reference, and of a frame
//!    truncated inside its first item (rules 8.20, 8.23 items 7–8, 8.24).

use std::collections::BTreeSet;

use crate::codec::Limits;
use crate::family::take_recursor_checks;
use crate::frame::encode_admit;
use crate::item::{Constructor, Family, Field, Item, ItemKind, Visibility};
use crate::law::{self, Digest, CONE_UNLISTED, LAW};
use crate::level::Level;
use crate::receipt::{Cone, ReceiptOutcome};
use crate::store::{OpLimits, Payload, Status, Store};
use crate::term::{Selector, Terms};

const BUDGET: u64 = 10_000_000;

fn store() -> Store {
    Store::new(OpLimits::DEFAULT)
}

fn frame(items: &[&Item]) -> Vec<u8> {
    let parts: Vec<(Vec<u8>, Vec<u8>)> = items.iter().map(|i| i.encode().expect("encodes")).collect();
    encode_admit(&LAW.id(), BUDGET, &parts, &[])
}

fn submit(s: &mut Store, items: &[&Item]) -> crate::store::Reply {
    let f = frame(items);
    s.operate(f.len() as u32, &f)
}

fn face_of(i: &Item) -> Digest {
    law::face(&LAW.id(), &i.encode().unwrap().0)
}

/// `sig : Sort 1 := body`, shown, where `body` is `Sort 0` or a reference.
fn shown_def(body_ref: Option<Digest>, sig_level: Level) -> Item {
    let mut t = Terms::new();
    let sig = t.sort(sig_level);
    let body = match body_ref {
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
}

/// A unit-like family: no parameters, `Sort 1`, one constructor with no field.
fn family(visibility: Visibility, disc: &str) -> Item {
    Item {
        universes: 0,
        posits: vec![],
        terms: Terms::new(),
        kind: ItemKind::Family(Family {
            visibility,
            discriminator: Some(law::disc_from_text(disc)),
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            constructors: vec![Constructor {
                fields: vec![],
                indices: vec![],
            }],
        }),
    }
}

/// A shown family with one recursive field: `N : Sort 1 | z | s (n : N)`.
fn nat_family() -> Item {
    Item {
        universes: 0,
        posits: vec![],
        terms: Terms::new(),
        kind: ItemKind::Family(Family {
            visibility: Visibility::Shown,
            discriminator: Some(law::disc_from_text("selftest/N")),
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            constructors: vec![
                Constructor {
                    fields: vec![],
                    indices: vec![],
                },
                Constructor {
                    fields: vec![Field::Recursive {
                        binders: vec![],
                        indices: vec![],
                    }],
                    indices: vec![],
                },
            ],
        }),
    }
}

// ------------------------------------------------------------ 12.13 item 1

#[test]
fn every_family_has_its_recursor_type_checked_in_the_private_environment() {
    let _ = take_recursor_checks();
    let mut s = store();
    let shown = nat_family();
    let hidden = family(Visibility::Hidden, "selftest/H");
    let unit = family(Visibility::Shown, "selftest/U");
    let r = submit(&mut s, &[&shown, &hidden, &unit]);
    assert_eq!(r.status, Status::Committed, "{r:?}");
    let checks = take_recursor_checks();
    let faces: Vec<Digest> = checks.iter().map(|c| c.face).collect();
    assert_eq!(faces, vec![face_of(&shown), face_of(&hidden), face_of(&unit)]);
    // Each was checked with the generated constructors in E⁺ (rule 3.13: the
    // recursor's type names them) and found to be a type.
    for c in &checks {
        assert!(c.constructors_in_private_environment && c.is_a_type, "{c:?}");
    }
    // The same family again (rule 8.6: checked in full, idempotent on the
    // item table) is checked again.
    let r = submit(&mut s, &[&hidden]);
    assert_eq!(r.status, Status::Committed);
    assert_eq!(take_recursor_checks().len(), 1);
    // A definition is no family: nothing is recorded.
    let r = submit(&mut s, &[&shown_def(None, Level::one())]);
    assert_eq!(r.status, Status::Committed);
    assert!(take_recursor_checks().is_empty());
}

// ------------------------------------------------------------ 12.13 item 2

/// A face that sees only the kind byte and the universe count, and a root
/// that sees only the face: items of one kind collide, and so do all roots of
/// a face.
fn colliding_face(law_id: &Digest, public: &[u8]) -> Digest {
    law::face(law_id, &public[..public.len().min(5)])
}

fn colliding_root(face: &Digest, _hidden: &[u8]) -> Digest {
    law::root(face, &[])
}

/// A hidden proof of `Π (P : Prop), P → P`: `λ P p. p`, or `λ P p. (λ q. q) p`.
/// It declares one (unused) universe parameter, so that its forged face is
/// not the one of the definitions above.
fn proof(twist: bool) -> Item {
    let mut t = Terms::new();
    let s0 = t.sort(Level::Zero);
    let v0 = t.var(0);
    let v1 = t.var(1);
    let inner = t.pi(v0, v1);
    let sig = t.pi(s0, inner);
    let body = if twist {
        let id = t.lam(v1, v0);
        let ap = t.app(id, v0);
        t.lam(v0, ap)
    } else {
        t.lam(v0, v0)
    };
    let body = t.lam(s0, body);
    Item {
        universes: 1,
        posits: vec![],
        terms: t,
        kind: ItemKind::Definition {
            visibility: Visibility::Hidden,
            discriminator: None,
            signature: sig,
            body,
        },
    }
}

#[test]
fn injected_collisions_are_refused_and_change_nothing() {
    let mut s = store();
    s.set_identity_for_test(colliding_face, colliding_root);
    let a = shown_def(None, Level::one());
    let r = submit(&mut s, &[&a]);
    assert_eq!(r.status, Status::Committed, "{r:?}");
    let head = s.head();
    let roots = s.environment().root_count();

    // Different public parts, the same (forged) face.
    let b = shown_def(None, Level::succ(Level::one()));
    let r = submit(&mut s, &[&b]);
    let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
    assert_eq!((rs.len(), rs[0].reason.as_str()), (1, "refused.collision"));
    assert_eq!(rs[0].outcome, ReceiptOutcome::Refused);
    assert_eq!((s.head(), s.environment().root_count()), (head, roots));
    // The two preimages are in the attempt log.
    let c = s.attempts().last().unwrap().collision.clone().expect("collision recorded");
    assert_eq!(c.stored.0, a.encode().unwrap().0);
    assert_eq!(c.new.0, b.encode().unwrap().0);

    // The same public part and (forged) root, different hidden parts.
    let p = proof(false);
    assert_eq!(submit(&mut s, &[&p]).status, Status::Committed);
    let (head, roots) = (s.head(), s.environment().root_count());
    let q = proof(true);
    let r = submit(&mut s, &[&q]);
    let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
    assert_eq!(rs[0].reason, "refused.collision");
    assert_eq!((s.head(), s.environment().root_count()), (head, roots));

    // Inside one frame: two items with equal digests and different bytes
    // pass the byte step (they are not duplicates) and the later one is a
    // collision against the staged earlier one.
    let mut s = store();
    s.set_identity_for_test(colliding_face, colliding_root);
    let head = s.head();
    let r = submit(&mut s, &[&a, &b]);
    assert_eq!(r.status, Status::ItemStop);
    let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
    assert_eq!(rs.len(), 2, "the byte step passed both: {rs:?}");
    assert_eq!((rs[0].outcome, rs[0].committed), (ReceiptOutcome::Accept, false));
    assert_eq!((rs[1].reason.as_str(), rs[1].ordinal), ("refused.collision", 1));
    assert_eq!(s.head(), head);
    // Control: identical bytes are the duplicate, at the byte step.
    let r = submit(&mut s, &[&a, &a]);
    let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
    assert_eq!((rs.len(), rs[0].reason.as_str()), (1, "malformed.manifest-duplicate"));
}

// ------------------------------------------------------------ 12.13 item 3

#[test]
fn an_injected_small_cone_bound() {
    let mut s = store();
    s.set_cone_bound_for_test(2);
    // A chain d0 ← d1 ← d2: the cone of anything citing d2 has three faces.
    let d0 = shown_def(None, Level::one());
    let d1 = shown_def(Some(face_of(&d0)), Level::one());
    let d2 = shown_def(Some(face_of(&d1)), Level::one());
    assert_eq!(submit(&mut s, &[&d0, &d1, &d2]).status, Status::Committed);
    let (head, roots) = (s.head(), s.environment().root_count());

    let unlisted = |r: &crate::store::Reply| -> Vec<(String, bool)> {
        let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
        rs.iter().map(|x| (x.reason.clone(), x.cone == Cone::Unlisted)).collect()
    };
    // Would be accepted.
    let ok = shown_def(Some(face_of(&d2)), Level::one());
    let r = submit(&mut s, &[&ok]);
    assert_eq!(unlisted(&r), vec![("unsupported.cone".to_string(), true)]);
    // Would be refused by typing (d2 : Sort 1, not Sort 0).
    let ill = shown_def(Some(face_of(&d2)), Level::Zero);
    assert_eq!(unlisted(&submit(&mut s, &[&ill]))[0].0, "unsupported.cone");
    // Would be refused as unresolved: the cone is counted first, over the
    // references that resolve.
    let mut t = Terms::new();
    let sig = t.sort(Level::one());
    let x = t.reference(face_of(&d2), Selector::Item, vec![]);
    let y = t.reference(law::disc_from_text("selftest/nowhere"), Selector::Item, vec![]);
    let body = t.app(x, y);
    let unresolved = Item {
        universes: 0,
        posits: vec![],
        terms: t,
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: sig,
            body,
        },
    };
    assert_eq!(unlisted(&submit(&mut s, &[&unresolved]))[0].0, "unsupported.cone");
    // Would be unsupported for another reason (nesting deeper than this
    // implementation's limit): still unsupported.cone, with the marker.
    let mut t = Terms::new();
    let sig = t.sort(Level::one());
    let mut body = t.reference(face_of(&d2), Selector::Item, vec![]);
    let s1 = t.sort(Level::one());
    let v = t.var(0);
    let id = t.lam(s1, v);
    for _ in 0..1000 {
        body = t.app(id, body);
    }
    let deep = Item {
        universes: 0,
        posits: vec![],
        terms: t,
        kind: ItemKind::Definition {
            visibility: Visibility::Shown,
            discriminator: None,
            signature: sig,
            body,
        },
    };
    assert_eq!(unlisted(&submit(&mut s, &[&deep]))[0], ("unsupported.cone".to_string(), true));
    // A frame [good item, over-cone item]: the operation stops, the good one
    // (whose cone is {d1, d0}: at the bound) is staged and not committed, the
    // store is unchanged.
    let good = shown_def(Some(face_of(&d1)), Level::one());
    let r = submit(&mut s, &[&good, &ok]);
    assert_eq!(
        unlisted(&r),
        vec![(String::new(), false), ("unsupported.cone".to_string(), true)]
    );
    assert_eq!((s.head(), s.environment().root_count()), (head, roots));
    // At the bound exactly, the cone is listed.
    let r = submit(&mut s, &[&good]);
    let Payload::Committed { receipts, .. } = &r.payload else { panic!("{r:?}") };
    let mut want = vec![(face_of(&d0), face_of_root(&d0)), (face_of(&d1), face_of_root(&d1))];
    want.sort();
    assert_eq!(receipts[0].cone, Cone::Listed(want));
}

/// A badge's cone walk under a pinned selection stops at the first face over
/// the bound (review of the third slice, finding 7): no receipt lists more.
#[test]
fn a_badge_cone_walk_stops_at_the_bound() {
    let mut s = store();
    let d0 = shown_def(None, Level::one());
    let d1 = shown_def(Some(face_of(&d0)), Level::one());
    let d2 = shown_def(Some(face_of(&d1)), Level::one());
    let x = shown_def(Some(face_of(&d2)), Level::one());
    assert_eq!(submit(&mut s, &[&d0, &d1, &d2, &x]).status, Status::Committed);
    let sigma: std::collections::BTreeMap<Digest, Digest> =
        [&d0, &d1, &d2, &x].iter().map(|i| (face_of(i), face_of_root(i))).collect();
    let (f, r) = (face_of(&x), face_of_root(&x));
    s.set_cone_bound_for_test(3);
    assert_eq!(s.cone_under(&f, &r, &sigma).map(|c| c.len()), Some(3));
    s.set_cone_bound_for_test(2);
    assert_eq!(s.cone_under(&f, &r, &sigma), None);
}

fn face_of_root(i: &Item) -> Digest {
    let (p, h) = i.encode().unwrap();
    law::root(&law::face(&LAW.id(), &p), &h)
}

#[test]
fn reply_bytes_and_attempt_log_of_an_over_long_part_and_a_truncated_frame() {
    // An over-long hidden part whose public part cites a face: not decoded,
    // unsupported.size, the marker (not an empty cone, rule 8.23 item 8).
    // The limits at their lower bounds (rule 8.20 item 5).
    let mut s = Store::new(OpLimits {
        item: Limits {
            max_public: law::MIN_PART_LIMIT,
            max_hidden: law::MIN_PART_LIMIT,
        },
        probe: law::MIN_PART_LIMIT,
        frame: law::MIN_FRAME_LIMIT,
    });
    let d0 = shown_def(None, Level::one());
    assert_eq!(submit(&mut s, &[&d0]).status, Status::Committed);
    let head = s.head();
    let mut t = Terms::new();
    let sig = t.reference(face_of(&d0), Selector::Item, vec![]);
    // 8000 nested Π over Sort 0: 8000 distinct nodes of 9 bytes each.
    let s0 = t.sort(Level::Zero);
    let mut body = s0;
    for _ in 0..8000 {
        body = t.pi(s0, body);
    }
    let long = Item {
        universes: 0,
        posits: vec![],
        terms: t,
        kind: ItemKind::Definition {
            visibility: Visibility::Hidden,
            discriminator: Some(law::disc_from_text("selftest/long")),
            signature: sig,
            body,
        },
    };
    let (lp, lh) = long.encode().unwrap();
    assert!(lh.len() > law::MIN_PART_LIMIT && lp.len() < law::MIN_PART_LIMIT);
    let f = encode_admit(&LAW.id(), BUDGET, &[(lp.clone(), lh.clone())], &[]);
    let r = s.operate(f.len() as u32, &f);
    let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
    assert_eq!((rs[0].reason.as_str(), &rs[0].cone), ("unsupported.size", &Cone::Unlisted));
    // The reply's bytes: status 01, empty reason, frame digest, snapshot head,
    // one receipt whose cone field is ff ff ff ff.
    let body = r.body().unwrap();
    assert_eq!(body[0], 0x01);
    assert_eq!(&body[1..5], &[0, 0, 0, 0]);
    assert_eq!(&body[5..37], &law::frame_digest(&f).0);
    assert_eq!(&body[37..69], &head.0);
    assert_eq!(&body[69..73], &1u32.to_le_bytes());
    let receipt = &body[77..];
    assert_eq!(&receipt[96..100], &CONE_UNLISTED.to_le_bytes());
    let wire = r.wire().unwrap();
    assert_eq!(&wire[..8], &(body.len() as u64).to_le_bytes());
    // The attempt log keeps the snapshot head, the frame digest, the frame's
    // bytes and the manifest, and the receipt.
    let a = s.attempts().last().unwrap();
    assert_eq!((a.snapshot_head, a.frame_digest), (head, law::frame_digest(&f)));
    assert_eq!(a.frame.as_deref(), Some(&f[..]));
    let face = law::face(&LAW.id(), &lp);
    assert_eq!(a.manifest, Some(law::manifest(&LAW.id(), &[(face, law::root(&face, &lh))])));
    assert_eq!(a.receipts.len(), 1);
    assert_eq!(s.head(), head);

    // A frame truncated inside its first item's public part: frame-level,
    // no manifest, the attempt keyed by the frame digest; the law identifier
    // was read, so the snapshot head is the store's.
    let g = encode_admit(&LAW.id(), BUDGET, &[d0.encode().unwrap()], &[]);
    let cut = &g[..41 + 4 + 4 + 3];
    let r = s.operate(cut.len() as u32, cut);
    assert_eq!((r.status, r.reason.as_str()), (Status::FrameMalformed, "malformed.frame-truncated"));
    let mut want = vec![0x02];
    want.extend_from_slice(&25u32.to_le_bytes());
    want.extend_from_slice(b"malformed.frame-truncated");
    want.extend_from_slice(&law::frame_digest(cut).0);
    want.extend_from_slice(&head.0);
    assert_eq!(r.body().unwrap(), want);
    let a = s.attempts().last().unwrap();
    assert_eq!((a.snapshot_head, a.frame_digest, a.manifest), (head, law::frame_digest(cut), None));
    assert_eq!(a.frame.as_deref(), Some(cut));
    assert!(a.receipts.is_empty() && a.wire_length.is_none());
    let keys: BTreeSet<(Digest, Digest)> = s.attempts().iter().map(|a| (a.snapshot_head, a.frame_digest)).collect();
    assert_eq!(keys.len(), 2);
}
