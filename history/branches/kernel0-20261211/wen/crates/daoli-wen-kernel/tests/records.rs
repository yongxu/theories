//! Receipts, Lean evidence, replies and probe answers whose field definitions
//! (SPEC-0 §12.2, §12.3, rule 8.24) make them impossible: the decoders refuse
//! them, and the encoders refuse to write them, with the same reason (review
//! of the third slice, findings 3, 7 and 10; the ruling of the two keys'
//! comparison on these codes, to be written into revision 4).
//!
//! The bytes are written here by an independent writer of the §12.2 layout
//! (`raw`), so that the decoder is judged on bytes the crate's own encoder
//! would refuse to produce.

use daoli_wen_kernel::law::{Digest, LAW};
use daoli_wen_kernel::probe::{ProbeAnswer, ProbePayload};
use daoli_wen_kernel::receipt::{Cone, LeanEvidence, LeanResult, Receipt, ReceiptOutcome};
use daoli_wen_kernel::store::{Payload, Reply, Status};
use daoli_wen_kernel::Reason;

fn d(b: u8) -> Digest {
    Digest([b; 32])
}

fn s(out: &mut Vec<u8>, t: &str) {
    out.extend_from_slice(&(t.len() as u32).to_le_bytes());
    out.extend_from_slice(t.as_bytes());
}

/// A valid committed acceptance: subject (1, 2), cone {(3, 4)}.
fn good() -> Receipt {
    Receipt {
        law_id: LAW.id(),
        face: d(1),
        root: d(2),
        cone: Cone::Listed(vec![(d(3), d(4))]),
        checker: "c".into(),
        version: "v".into(),
        outcome: ReceiptOutcome::Accept,
        reason: String::new(),
        given: 10,
        used: 3,
        snapshot_head: d(5),
        manifest: d(6),
        frame: d(7),
        ordinal: 0,
        committed: true,
    }
}

/// §12.2's receipt body, written field by field without any check.
fn raw(r: &Receipt) -> Vec<u8> {
    let mut out = Vec::new();
    for x in [&r.law_id, &r.face, &r.root] {
        out.extend_from_slice(&x.0);
    }
    match &r.cone {
        Cone::Unlisted => out.extend_from_slice(&u32::MAX.to_le_bytes()),
        Cone::Listed(p) => {
            out.extend_from_slice(&(p.len() as u32).to_le_bytes());
            for (f, g) in p {
                out.extend_from_slice(&f.0);
                out.extend_from_slice(&g.0);
            }
        }
    }
    s(&mut out, &r.checker);
    s(&mut out, &r.version);
    out.push(r.outcome.byte());
    s(&mut out, &r.reason);
    out.extend_from_slice(&r.given.to_le_bytes());
    out.extend_from_slice(&r.used.to_le_bytes());
    for x in [&r.snapshot_head, &r.manifest, &r.frame] {
        out.extend_from_slice(&x.0);
    }
    out.extend_from_slice(&r.ordinal.to_le_bytes());
    out.push(r.committed as u8);
    out
}

/// The decoder refuses the raw bytes with `want`, and the encoder refuses the
/// receipt with the same reason.
fn refused(r: &Receipt, want: Reason, what: &str) {
    assert_eq!(Receipt::decode(&raw(r)), Err(want), "decode: {what}");
    assert_eq!(r.body(), Err(want), "encode: {what}");
    assert_eq!(r.digest(), Err(want), "digest: {what}");
    assert_eq!(r.validate(), Err(want), "validate: {what}");
}

fn not_accepted(outcome: ReceiptOutcome, reason: &str) -> Receipt {
    let mut r = good();
    r.outcome = outcome;
    r.reason = reason.into();
    r.committed = false;
    r
}

#[test]
fn a_valid_receipt_reads_back() {
    let r = good();
    assert_eq!(raw(&r), r.body().unwrap());
    assert_eq!(Receipt::decode(&raw(&r)), Ok(r.clone()));
    // Each outcome with a reason of its own.
    for (o, reason, cone) in [
        (ReceiptOutcome::Malformed, "malformed.tag", Cone::Unlisted),
        (ReceiptOutcome::Malformed, "malformed.manifest-duplicate", Cone::Unlisted),
        (ReceiptOutcome::Refused, "refused.type", Cone::Listed(vec![])),
        (ReceiptOutcome::Unsupported, "unsupported.size", Cone::Unlisted),
        (ReceiptOutcome::Unsupported, "unsupported.cone", Cone::Unlisted),
        (ReceiptOutcome::Unsupported, "unsupported.limit", Cone::Listed(vec![])),
    ] {
        let mut x = not_accepted(o, reason);
        x.cone = cone;
        assert_eq!(Receipt::decode(&x.body().unwrap()), Ok(x.clone()), "{reason}");
    }
    let mut x = not_accepted(ReceiptOutcome::Exhausted, "exhausted.fuel");
    x.used = x.given;
    assert!(x.validate().is_ok());
}

#[test]
fn a_reason_the_outcome_does_not_allow_is_malformed_tag() {
    // Not a code of the README's item table.
    refused(&not_accepted(ReceiptOutcome::Refused, "refused.nonsense"), Reason::Tag, "unknown code");
    // Frame-level codes (they belong to a reply's status, not to a receipt).
    let mut x = not_accepted(ReceiptOutcome::Malformed, "malformed.frame-op");
    x.cone = Cone::Unlisted;
    refused(&x, Reason::Tag, "a frame-level code");
    refused(&not_accepted(ReceiptOutcome::Refused, "refused.selection"), Reason::Tag, "refused.selection");
    refused(&not_accepted(ReceiptOutcome::Unsupported, "unsupported.law"), Reason::Tag, "unsupported.law");
    // Acceptance with a reason; another outcome without one; a reason of
    // another outcome.
    let mut x = good();
    x.reason = "refused.type".into();
    refused(&x, Reason::Tag, "acceptance with a reason");
    refused(&not_accepted(ReceiptOutcome::Refused, ""), Reason::Tag, "refusal without a reason");
    refused(&not_accepted(ReceiptOutcome::Refused, "exhausted.fuel"), Reason::Tag, "another outcome's reason");
    // The reason is checked before the marker.
    let mut x = not_accepted(ReceiptOutcome::Unsupported, "unsupported.law");
    x.cone = Cone::Unlisted;
    refused(&x, Reason::Tag, "reason before marker");
}

#[test]
fn a_marker_that_disagrees_with_the_outcome_is_malformed_bound() {
    let mut x = good();
    x.cone = Cone::Unlisted;
    refused(&x, Reason::Bound, "the marker on acceptance");
    let x = not_accepted(ReceiptOutcome::Malformed, "malformed.truncated");
    refused(&x, Reason::Bound, "a listed cone on malformed");
    let x = not_accepted(ReceiptOutcome::Unsupported, "unsupported.cone");
    refused(&x, Reason::Bound, "a listed cone on unsupported.cone");
}

#[test]
fn impossible_budgets_are_malformed_bound() {
    let mut x = good();
    x.used = x.given + 1;
    refused(&x, Reason::Bound, "used above given");
    let mut x = not_accepted(ReceiptOutcome::Exhausted, "exhausted.fuel");
    x.used = x.given - 1;
    refused(&x, Reason::Bound, "exhausted with used below given");
    // Two possible budget pairs are both receipts (replay does not compare them).
    let mut y = good();
    y.given = 99;
    y.used = 0;
    assert!(y.validate().is_ok() && good().replay_equal(&y));
}

#[test]
fn committed_on_anything_but_acceptance_is_malformed_flag() {
    let mut x = not_accepted(ReceiptOutcome::Refused, "refused.type");
    x.committed = true;
    refused(&x, Reason::Flag, "a committed refusal");
}

#[test]
fn a_cone_listing_the_subjects_own_face_is_malformed_noncanonical() {
    let mut x = good();
    x.cone = Cone::Listed(vec![(d(1), d(9)), (d(3), d(4))]);
    refused(&x, Reason::Noncanonical, "own face");
    // Not ascending.
    x.cone = Cone::Listed(vec![(d(4), d(4)), (d(3), d(4))]);
    refused(&x, Reason::Noncanonical, "descending");
}

#[test]
fn over_long_strings_and_cones_are_refused_before_they_are_written() {
    let mut x = good();
    x.checker = "x".repeat(4097);
    refused(&x, Reason::Bound, "a 4097-byte checker name");
    x.checker = "x".repeat(4096);
    assert!(x.validate().is_ok());
    let mut x = good();
    let big: Vec<(Digest, Digest)> = (0..(1u32 << 20) + 1)
        .map(|i| {
            let mut f = [0xffu8; 32];
            f[..4].copy_from_slice(&i.to_be_bytes());
            (Digest(f), d(0))
        })
        .collect();
    x.cone = Cone::Listed(big);
    assert_eq!(x.body(), Err(Reason::Bound), "a cone over 2²⁰ faces");
}

fn evidence() -> LeanEvidence {
    LeanEvidence {
        law_id: LAW.id(),
        face: d(1),
        root: d(2),
        cone: vec![(d(3), d(4))],
        exporter: "x".into(),
        exporter_version: "0".into(),
        toolchain: "t".into(),
        export_digest: d(0),
        opaque: false,
        result: LeanResult::Accepted,
    }
}

#[test]
fn lean_evidence_encoders_refuse_what_the_decoder_refuses() {
    let e = evidence();
    assert_eq!(LeanEvidence::decode(&e.body().unwrap()), Ok(e.clone()));
    // A 4097-byte exporter name (finding 7).
    let mut x = evidence();
    x.exporter = "x".repeat(4097);
    assert_eq!(x.body(), Err(Reason::Bound));
    assert_eq!(x.digest(), Err(Reason::Bound));
    // The subject's own face in the cone; a cone not ascending.
    let mut x = evidence();
    x.cone = vec![(d(1), d(1))];
    assert_eq!(x.body(), Err(Reason::Noncanonical));
    x.cone = vec![(d(4), d(4)), (d(3), d(3))];
    assert_eq!(x.body(), Err(Reason::Noncanonical));
}

fn envelope(status: Status, reason: &str) -> Vec<u8> {
    let mut out = vec![status.byte()];
    s(&mut out, reason);
    out.extend_from_slice(&d(7).0);
    out.extend_from_slice(&d(5).0);
    out
}

fn with_receipts(mut out: Vec<u8>, rs: &[Receipt]) -> Vec<u8> {
    out.extend_from_slice(&(rs.len() as u32).to_le_bytes());
    for r in rs {
        let b = raw(r);
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(&b);
    }
    out
}

fn committed_reply(rs: &[Receipt]) -> Vec<u8> {
    let mut out = envelope(Status::Committed, "");
    out.extend_from_slice(&d(8).0);
    with_receipts(out, rs)
}

#[test]
fn impossible_replies_do_not_decode() {
    let staged = {
        let mut r = good();
        r.committed = false;
        r
    };
    let stop = not_accepted(ReceiptOutcome::Refused, "refused.type");
    // Possible ones.
    assert!(Reply::decode_body(&committed_reply(&[good()])).is_ok());
    let b = with_receipts(envelope(Status::ItemStop, ""), &[staged.clone(), stop.clone()]);
    assert!(Reply::decode_body(&b).is_ok());
    assert!(Reply::decode_body(&envelope(Status::FrameUnsupported, "unsupported.law")).is_ok());
    // Committed with a frame-level reason, and with no receipt (finding 10).
    let mut b = envelope(Status::Committed, "malformed.frame-op");
    b.extend_from_slice(&d(8).0);
    let b = with_receipts(b, &[good()]);
    assert_eq!(Reply::decode_body(&b).map(drop), Err(Reason::Tag));
    assert_eq!(Reply::decode_body(&committed_reply(&[])).map(drop), Err(Reason::Bound));
    // A frame status with no reason, or with another status's reason.
    assert_eq!(Reply::decode_body(&envelope(Status::FrameMalformed, "")).map(drop), Err(Reason::Tag));
    assert_eq!(Reply::decode_body(&envelope(Status::FrameMalformed, "unsupported.law")).map(drop), Err(Reason::Tag));
    assert_eq!(Reply::decode_body(&envelope(Status::FrameRefused, "refused.type")).map(drop), Err(Reason::Tag));
    // Committed flags that disagree with the status.
    assert_eq!(Reply::decode_body(&committed_reply(&[staged.clone()])).map(drop), Err(Reason::Flag));
    let b = with_receipts(envelope(Status::ItemStop, ""), &[good(), stop.clone()]);
    assert_eq!(Reply::decode_body(&b).map(drop), Err(Reason::Flag));
    // An item stop must end in its one non-acceptance.
    let b = with_receipts(envelope(Status::ItemStop, ""), &[stop.clone(), staged.clone()]);
    assert_eq!(Reply::decode_body(&b).map(drop), Err(Reason::Tag));
    let b = with_receipts(envelope(Status::ItemStop, ""), &[staged.clone()]);
    assert_eq!(Reply::decode_body(&b).map(drop), Err(Reason::Tag));
    assert_eq!(Reply::decode_body(&with_receipts(envelope(Status::ItemStop, ""), &[])).map(drop), Err(Reason::Bound));
    // The encoder refuses the same, and a payload of another status.
    let reply = Reply {
        status: Status::Committed,
        reason: String::new(),
        frame_digest: d(7),
        snapshot_head: d(5),
        payload: Payload::Committed {
            new_head: d(8),
            receipts: vec![],
        },
    };
    assert_eq!(reply.body(), Err(Reason::Bound));
    let mut other = reply.clone();
    other.payload = Payload::None;
    assert_eq!(other.body(), Err(Reason::Tag));
    assert_eq!(other.wire(), Err(Reason::Tag));
}

fn answer(outcome: ReceiptOutcome, reason: &str, payload: Option<ProbePayload>) -> ProbeAnswer {
    ProbeAnswer {
        outcome,
        reason: reason.into(),
        used: 0,
        payload,
    }
}

fn raw_answer(a: &ProbeAnswer, payload: &[u8]) -> Vec<u8> {
    let mut out = vec![a.outcome.byte()];
    s(&mut out, &a.reason);
    out.extend_from_slice(&a.used.to_le_bytes());
    out.extend_from_slice(payload);
    out
}

#[test]
fn impossible_probe_answers_do_not_decode() {
    let ok = answer(ReceiptOutcome::Accept, "", Some(ProbePayload::Raw(vec![1])));
    assert_eq!(ProbeAnswer::decode(&ok.encode().unwrap(), None), Ok(ok));
    let no = answer(ReceiptOutcome::Refused, "refused.unresolved", None);
    assert_eq!(ProbeAnswer::decode(&no.encode().unwrap(), None), Ok(no));
    for (a, payload, want) in [
        (answer(ReceiptOutcome::Accept, "refused.type", Some(ProbePayload::Raw(vec![1]))), &[1u8][..], Reason::Tag),
        (answer(ReceiptOutcome::Refused, "", None), &[][..], Reason::Tag),
        (answer(ReceiptOutcome::Refused, "exhausted.fuel", None), &[][..], Reason::Tag),
        (answer(ReceiptOutcome::Refused, "malformed.frame-op", None), &[][..], Reason::Tag),
        (answer(ReceiptOutcome::Accept, "", None), &[][..], Reason::Truncated),
    ] {
        assert_eq!(ProbeAnswer::decode(&raw_answer(&a, payload), None), Err(want), "{a:?}");
        assert_eq!(a.encode(), Err(want), "encode {a:?}");
    }
}
