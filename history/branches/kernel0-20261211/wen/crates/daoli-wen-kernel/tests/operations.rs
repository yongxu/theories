//! The operational layer against the revision-3 vectors (SPEC-0 rules 8.23,
//! 8.24, §8.3.6–8.3.8, §12.2, §12.3): every `run` is replayed from frame
//! bytes on a store built by committing its `store` frames, and its status,
//! frame-level reason, item outcomes, reasons, cones, committed flags and
//! ordinals, the head after, the attempt log and the item table are compared;
//! every `reply` is compared byte for byte (the two budget fields of each
//! receipt and the probe answer's used budget are recorded, not checked, rule
//! 12.3: they are compared with those fields set from the vector); every
//! `receipt` and `lean` vector is encoded from its fields and decoded from its
//! bytes; every `frame` vector's digest and manifest are recomputed, and the
//! structured ones re-encoded; every committed receipt is replayed.
//!
//! The store writes its own checker's name and version (this crate,
//! `store::Checker::this`); the vectors write `vector` and `0` (README
//! §2.5). The override lives here, in the test fixture only: a receipt or
//! reply of the store is compared with a vector after [`as_vector`] has set
//! those two fields to the vector's, as the two budget fields are.

mod common;
mod kit;

use std::collections::BTreeMap;

use common::{digest_hex, hex, run_limits, unhex, Json, Vectors};
use daoli_wen_kernel::frame::{encode_admit, encode_probe, Op};
use daoli_wen_kernel::law::{self, Digest, LAW};
use daoli_wen_kernel::probe::{ConvAnswer, ProbePayload};
use daoli_wen_kernel::receipt::{Cone, LeanEvidence, LeanResult, Receipt, ReceiptOutcome};
use daoli_wen_kernel::store::{OpLimits, Payload, ReplayError, Reply, Status, Store, CHECKER_NAME};
use daoli_wen_kernel::{Limits, Reason};

/// A receipt of the store as the vectors write it: checker `vector`,
/// version `0` (README §2.5). Test fixture only; the store never writes it.
fn as_vector(r: &Receipt) -> Receipt {
    let mut r = r.clone();
    r.checker = "vector".into();
    r.version = "0".into();
    r
}

/// Limits for an unpinned run: no frame-level limit is reached by any vector
/// (README §2.3: "没有钉住的，不设上限"), so take generous ones.
fn limits_of(run: &Json) -> OpLimits {
    match run_limits(run) {
        Some((public, hidden, probe, frame)) => OpLimits {
            item: Limits {
                max_public: public,
                max_hidden: hidden,
            },
            probe,
            frame,
        },
        None => OpLimits::DEFAULT,
    }
}

struct Ctx {
    v: Vectors,
}

impl Ctx {
    fn new() -> Ctx {
        Ctx { v: Vectors::load() }
    }

    fn get(&self, id: &str) -> &Json {
        self.v.all.get(id).unwrap_or_else(|| panic!("no vector {id}"))
    }

    /// A frame vector's bytes and outer length.
    fn frame(&self, id: &str) -> (Vec<u8>, u32) {
        let f = self.get(id);
        let bytes = unhex(f.at("frame_hex").str());
        let len = f.get("wire_length").map(|w| w.u64() as u32).unwrap_or(bytes.len() as u32);
        (bytes, len)
    }

    fn face(&self, id: &str) -> Digest {
        digest_hex(self.get(id).at("face").at("digest_hex").str())
    }

    fn root(&self, id: &str) -> Digest {
        digest_hex(self.get(id).at("root").at("digest_hex").str())
    }

    /// A digest written as an item id or as 64 hex digits.
    fn named(&self, j: &Json, part: &str) -> Digest {
        let s = j.str();
        if s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) && !self.v.all.contains_key(s) {
            return digest_hex(s);
        }
        match part {
            "face" => self.face(s),
            _ => self.root(s),
        }
    }

    fn cone(&self, j: &Json) -> Cone {
        if j.opt_str() == Some("unlisted") {
            return Cone::Unlisted;
        }
        let mut pairs: Vec<(Digest, Digest)> = j
            .arr()
            .iter()
            .map(|p| (self.named(&p.arr()[0], "face"), self.named(&p.arr()[1], "root")))
            .collect();
        pairs.sort();
        Cone::Listed(pairs)
    }

    /// A store with the run's `store` frames committed, in order.
    fn store_for(&self, run: &Json) -> Store {
        let mut s = Store::new(limits_of(run));
        for f in run.at("store").arr() {
            let (bytes, len) = self.frame(f.str());
            let reply = s.operate(len, &bytes);
            assert_eq!(reply.status, Status::Committed, "store frame {}: {reply:?}", f.str());
        }
        s
    }

    fn run(&self, id: &str) -> (Store, Reply) {
        let run = self.get(id);
        let mut s = self.store_for(run);
        let hb = run.at("head_before");
        assert_eq!(s.head().hex(), hb.at("digest_hex").str(), "{id}: head before");
        let (bytes, len) = self.frame(run.at("frame").str());
        let reply = s.operate(len, &bytes);
        (s, reply)
    }
}

fn outcome_word(o: ReceiptOutcome) -> &'static str {
    o.word()
}

/// Set every budget field of a reply to the vector's: receipts' `given` and
/// `used`, the probe answer's `used` (recorded, not checked, rule 12.3); and
/// the receipts' checker to the vectors' ([`as_vector`]).
fn with_budgets_of(mine: &Reply, theirs: &Reply) -> Reply {
    let mut out = mine.clone();
    match (&mut out.payload, &theirs.payload) {
        (Payload::Committed { receipts: a, .. }, Payload::Committed { receipts: b, .. })
        | (Payload::Stopped(a), Payload::Stopped(b)) => {
            for (x, y) in a.iter_mut().zip(b) {
                assert_eq!(x.checker, CHECKER_NAME);
                *x = as_vector(x);
                x.given = y.given;
                x.used = y.used;
            }
        }
        (Payload::Probe(a), Payload::Probe(b)) => a.used = b.used,
        _ => {}
    }
    out
}

#[test]
fn every_run_vector() {
    let c = Ctx::new();
    let mut by_status: BTreeMap<String, usize> = BTreeMap::new();
    let mut items_checked = 0;
    let mut cones_checked = 0;
    let mut logs_checked = 0;
    for (id, run) in c.v.of_kind("run") {
        let (s, reply) = c.run(id);
        let e = run.at("expected");
        let status = e.at("status").str();
        assert_eq!(reply.status.word(), status, "{id}: status, reply {reply:?}");
        *by_status.entry(status.to_string()).or_default() += 1;
        let frame = c.get(run.at("frame").str());
        assert_eq!(reply.frame_digest.hex(), frame.at("frame_digest").at("digest_hex").str(), "{id}: frame digest");
        match status {
            "probe-answered" => {
                let Payload::Probe(a) = &reply.payload else { panic!("{id}: {reply:?}") };
                assert_eq!(reply.reason, "", "{id}: an answered probe has no frame-level reason");
                assert_eq!(outcome_word(a.outcome), e.at("outcome").str(), "{id}: {a:?}");
                assert_eq!(Some(a.reason.as_str()).filter(|r| !r.is_empty()), e.at("reason").opt_str(), "{id}");
                let p = e.at("payload");
                match (&a.payload, p) {
                    (None, Json::Null) => {}
                    (Some(ProbePayload::Unrepresentable), _) => {
                        assert_eq!(p.get("unrepresentable"), Some(&Json::Bool(true)), "{id}")
                    }
                    (Some(ProbePayload::Type(record)), _) => {
                        assert_eq!(hex(record), p.at("record_hex").str(), "{id}: the type ty")
                    }
                    (Some(ProbePayload::Conv(ans)), Json::Str(w)) => {
                        let word = match ans {
                            ConvAnswer::Convertible => "convertible",
                            ConvAnswer::NotConvertible => "not-convertible",
                            ConvAnswer::TypesDiffer => "types-differ",
                        };
                        assert_eq!(word, w, "{id}")
                    }
                    (got, want) => panic!("{id}: payload {got:?}, the file says {want:?}"),
                }
                assert_eq!(s.head().hex(), run.at("head_before").at("digest_hex").str(), "{id}: a probe changes nothing");
            }
            _ => {
                let want_reason = e.at("reason").opt_str().unwrap_or("");
                assert_eq!(reply.reason, want_reason, "{id}: frame-level reason");
                let receipts: Vec<Receipt> = match &reply.payload {
                    Payload::Committed { new_head, receipts } => {
                        assert_eq!(new_head.hex(), e.at("head_after").str(), "{id}: head after");
                        assert_eq!(s.head(), *new_head, "{id}");
                        receipts.clone()
                    }
                    Payload::Stopped(r) => {
                        assert!(e.at("head_after").is_null());
                        assert_eq!(s.head().hex(), run.at("head_before").at("digest_hex").str(), "{id}: head unchanged");
                        r.clone()
                    }
                    Payload::None => {
                        assert!(e.at("head_after").is_null());
                        Vec::new()
                    }
                    Payload::Probe(_) => panic!("{id}: probe answer to an admission"),
                };
                let rows = e.at("items").arr();
                assert_eq!(receipts.len(), rows.len(), "{id}: receipts {receipts:#?}");
                let frame_items: Vec<&str> =
                    frame.get("items").map(|a| a.arr().iter().map(|x| x.str()).collect()).unwrap_or_default();
                for (row, r) in rows.iter().zip(&receipts) {
                    let item = row.at("item").str();
                    assert_eq!((r.face, r.root), (c.face(item), c.root(item)), "{id}: receipt subject");
                    assert_eq!(outcome_word(r.outcome), row.at("outcome").str(), "{id}: {item}: {r:?}");
                    assert_eq!(
                        Some(r.reason.as_str()).filter(|x| !x.is_empty()),
                        row.at("reason").opt_str(),
                        "{id}: {item}"
                    );
                    assert_eq!(r.cone, c.cone(row.at("cone")), "{id}: {item}: cone");
                    assert_eq!(r.committed, row.at("committed") == &Json::Bool(true), "{id}: {item}");
                    if let Some(o) = row.get("ordinal") {
                        assert_eq!(u64::from(r.ordinal), o.u64(), "{id}: {item}: ordinal");
                    } else {
                        assert_eq!(frame_items.get(r.ordinal as usize).copied(), Some(item), "{id}: ordinal");
                    }
                    assert_eq!(r.law_id, LAW.id());
                    assert_eq!(r.snapshot_head.hex(), run.at("head_before").at("digest_hex").str());
                    assert_eq!(r.frame, reply.frame_digest);
                    assert_eq!(r.manifest.hex(), frame.at("manifest").at("digest_hex").str(), "{id}");
                    assert!(r.used <= r.given, "{id}: used within given");
                    items_checked += 1;
                    if matches!(r.cone, Cone::Listed(_)) {
                        cones_checked += 1;
                    }
                }
            }
        }
        // The snapshot head of the reply (rule 8.24): zero bytes when the law
        // identifier was not read, or was not this checker's.
        let snap = match (status, e.get("reason").and_then(|r| r.opt_str())) {
            (_, Some("unsupported.law")) => Digest([0; 32]),
            ("frame-unsupported", _) => Digest([0; 32]),
            ("frame-malformed", Some(r)) if r == "malformed.frame-op" => Digest([0; 32]),
            _ => digest_hex(run.at("head_before").at("digest_hex").str()),
        };
        if status != "frame-malformed" || e.at("reason").str() != "malformed.frame-truncated" {
            assert_eq!(reply.snapshot_head, snap, "{id}: snapshot head");
        }
        if let Some(log) = run.get("attempt_log") {
            let a = s.attempts().last().unwrap_or_else(|| panic!("{id}: no attempt logged"));
            assert_eq!(a.snapshot_head.hex(), log.at("snapshot_head").str(), "{id}: attempt head");
            assert_eq!(reply.snapshot_head.hex(), log.at("snapshot_head").str(), "{id}: reply head");
            assert_eq!(a.frame_digest.hex(), log.at("frame_digest").str(), "{id}");
            assert_eq!(a.frame.as_ref().map(|f| hex(f)), log.get("frame_hex").map(|f| f.str().to_string()), "{id}");
            assert_eq!(a.wire_length, log.get("wire_length").map(|w| w.u64() as u32), "{id}: wire length");
            assert_eq!(a.manifest.map(|m| m.hex()), log.get("manifest_digest").map(|m| m.str().to_string()), "{id}");
            logs_checked += 1;
        }
        if status != "committed" && status != "probe-answered" {
            // Every failed admission and every frame-level failure is logged.
            let a = s.attempts().last().unwrap_or_else(|| panic!("{id}: not logged"));
            assert_eq!(a.frame_digest, reply.frame_digest, "{id}");
            assert_eq!(a.status, reply.status, "{id}");
        }
        if let Some(t) = run.get("item_table") {
            let before = c.store_for(run);
            assert_eq!(before.environment().root_count() as u64, t.at("roots_before").u64(), "{id}");
            assert_eq!(s.environment().root_count() as u64, t.at("roots_after").u64(), "{id}");
        }
    }
    println!("runs by status: {by_status:?}; receipts checked {items_checked}, listed cones {cones_checked}; attempt logs {logs_checked}");
    assert_eq!(by_status.values().sum::<usize>(), c.v.of_kind("run").len());
}

#[test]
fn every_reply_vector_byte_for_byte() {
    let c = Ctx::new();
    let mut n = 0;
    for (id, rv) in c.v.of_kind("reply") {
        let body = unhex(rv.at("body_hex").str());
        let wire = unhex(rv.at("wire_hex").str());
        assert_eq!(&wire[..8], &(body.len() as u64).to_le_bytes(), "{id}: outer length");
        assert_eq!(&wire[8..], &body[..], "{id}");
        // The vector's bytes decode, and encode back to themselves.
        let theirs = Reply::decode_body(&body).unwrap_or_else(|r| panic!("{id}: {r}"));
        assert_eq!(hex(&theirs.body().unwrap()), hex(&body), "{id}: decode then encode");
        assert_eq!(theirs.status.word(), rv.at("status").str(), "{id}");
        // Ours, with the recorded budgets of the vector's.
        let (_, mine) = c.run(rv.at("run").str());
        let mine = with_budgets_of(&mine, &theirs);
        assert_eq!(hex(&mine.body().unwrap()), hex(&body), "{id}: reply body");
        assert_eq!(hex(&mine.wire().unwrap()), hex(&wire), "{id}: reply on the wire");
        n += 1;
    }
    println!("replies compared byte for byte: {n}");
    assert!(n > 30);
}

fn fields_receipt(c: &Ctx, f: &Json) -> Receipt {
    let outcome = match f.at("outcome").str() {
        "accept" => ReceiptOutcome::Accept,
        "malformed" => ReceiptOutcome::Malformed,
        "rejected" => ReceiptOutcome::Refused,
        "unsupported" => ReceiptOutcome::Unsupported,
        "exhausted" => ReceiptOutcome::Exhausted,
        o => panic!("outcome {o}"),
    };
    Receipt {
        law_id: digest_hex(f.at("law_id").str()),
        face: c.named(f.at("face"), "face"),
        root: c.named(f.at("root"), "root"),
        cone: c.cone(f.at("cone")),
        checker: f.at("checker").str().into(),
        version: f.at("version").str().into(),
        outcome,
        reason: f.at("reason").opt_str().unwrap_or("").into(),
        given: f.at("given").u64(),
        used: f.at("used").u64(),
        snapshot_head: digest_hex(f.at("snapshot_head").str()),
        manifest: digest_hex(f.at("manifest_digest").str()),
        frame: digest_hex(f.at("frame_digest").str()),
        ordinal: f.at("ordinal").u64() as u32,
        committed: f.at("committed") == &Json::Bool(true),
    }
}

#[test]
fn every_receipt_vector() {
    let c = Ctx::new();
    let mut encoded = 0;
    let mut decoded_raw = 0;
    let mut from_runs = 0;
    let mut runs: BTreeMap<String, Reply> = BTreeMap::new();
    for (id, rv) in c.v.of_kind("receipt") {
        if let Some(raw) = rv.get("raw") {
            let body = unhex(raw.at("body_hex").str());
            let want = rv.at("decode_expected");
            match (Receipt::decode(&body), want.at("outcome").str()) {
                (Ok(r), "accept") => assert_eq!(r.body().unwrap(), body, "{id}"),
                (Err(r), "malformed") => assert_eq!(r.code(), want.at("reason").str(), "{id}"),
                (got, w) => panic!("{id}: decoded {got:?}, the file says {w}"),
            }
            decoded_raw += 1;
            continue;
        }
        let body = unhex(rv.at("body_hex").str());
        let r = fields_receipt(&c, rv.at("fields"));
        assert_eq!(hex(&r.body().unwrap()), hex(&body), "{id}: body from fields");
        let mut pre = law::D_RECEIPT.to_vec();
        pre.extend_from_slice(&body);
        assert_eq!(hex(&pre), rv.at("preimage_hex").str(), "{id}");
        assert_eq!(r.digest().unwrap().hex(), rv.at("digest_hex").str(), "{id}: digest");
        assert_eq!(Receipt::decode(&body).as_ref(), Ok(&r), "{id}: decode");
        encoded += 1;
        // The receipt the run gives for the same item, budgets set from the vector.
        if let Some(run) = rv.get("run") {
            let reply = runs.entry(run.str().to_string()).or_insert_with(|| c.run(run.str()).1);
            let list = match &reply.payload {
                Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => receipts,
                _ => panic!("{id}: run {} has no receipts", run.str()),
            };
            let mine = list
                .iter()
                .find(|m| m.ordinal == r.ordinal && m.face == r.face && m.root == r.root)
                .unwrap_or_else(|| panic!("{id}: no receipt of ordinal {} in its run", r.ordinal));
            assert_eq!(mine.checker, CHECKER_NAME, "{id}: the store names this crate");
            let mut mine = as_vector(mine);
            mine.given = r.given;
            mine.used = r.used;
            assert_eq!(hex(&mine.body().unwrap()), hex(&body), "{id}: the run's receipt");
            from_runs += 1;
        }
        if let Some(eq) = rv.get("replay_equal") {
            let other = &rv.at("compare").arr()[0];
            let o = fields_receipt(&c, c.get(other.at("with_id").str()).at("fields"));
            assert_eq!(r.replay_equal(&o), eq == &Json::Bool(true), "{id}: replay_equal");
        }
        if let Some(b) = rv.get("counts_in_badge") {
            assert_eq!(r.counts_as_evidence(), b == &Json::Bool(true), "{id}: counts_in_badge");
        }
    }
    println!("receipts encoded {encoded}, raw decoded {decoded_raw}, compared with their runs {from_runs}");
    assert!(encoded > 20 && decoded_raw > 5);
}

#[test]
fn every_lean_vector() {
    let c = Ctx::new();
    let mut n = 0;
    for (id, lv) in c.v.of_kind("lean") {
        if let Some(raw) = lv.get("raw") {
            let body = unhex(raw.at("body_hex").str());
            let want = lv.at("decode_expected");
            assert_eq!(want.at("outcome").str(), "malformed");
            assert_eq!(LeanEvidence::decode(&body).map(|_| ()).unwrap_err().code(), want.at("reason").str(), "{id}");
            n += 1;
            continue;
        }
        let f = lv.at("fields");
        let text = f.at("export_text").str();
        let e = LeanEvidence {
            law_id: digest_hex(f.at("law_id").str()),
            face: c.named(f.at("face"), "face"),
            root: c.named(f.at("root"), "root"),
            cone: match c.cone(f.at("cone")) {
                Cone::Listed(p) => p,
                Cone::Unlisted => panic!("{id}: Lean evidence lists its cone"),
            },
            exporter: f.at("exporter").str().into(),
            exporter_version: f.at("version").str().into(),
            toolchain: f.at("toolchain").str().into(),
            export_digest: Digest::of(text.as_bytes()),
            opaque: f.at("opaque") == &Json::Bool(true),
            result: match f.at("result").u64() {
                0 => LeanResult::Accepted,
                1 => LeanResult::NotAccepted,
                _ => LeanResult::Unfinished,
            },
        };
        assert_eq!(e.export_digest.hex(), f.at("export_digest_hex").str(), "{id}");
        let body = e.body().unwrap();
        assert_eq!(hex(&body), lv.at("body_hex").str(), "{id}: body");
        assert_eq!(e.digest().unwrap().hex(), lv.at("digest_hex").str(), "{id}: digest");
        assert_eq!(LeanEvidence::decode(&body).as_ref(), Ok(&e), "{id}");
        if let Some(b) = lv.get("counts_in_badge") {
            assert_eq!(e.counts_as_evidence(), b == &Json::Bool(true), "{id}");
        }
        if let Some(eq) = lv.get("replay_equal") {
            let other = c.get(lv.at("compare").arr()[0].at("with_id").str());
            let o = LeanEvidence::decode(&unhex(other.at("body_hex").str())).unwrap();
            assert_eq!(e.replay_equal(&o), eq == &Json::Bool(true), "{id}");
        }
        n += 1;
    }
    assert_eq!(n, c.v.of_kind("lean").len());
}

#[test]
fn every_frame_vector() {
    let c = Ctx::new();
    let (mut structured, mut raw) = (0, 0);
    let limits: BTreeMap<String, OpLimits> = c
        .v
        .of_kind("run")
        .into_iter()
        .map(|(_, r)| (r.at("frame").str().to_string(), limits_of(r)))
        .collect();
    for (id, fv) in c.v.of_kind("frame") {
        let (bytes, len) = c.frame(id);
        assert_eq!(law::frame_digest(&bytes).hex(), fv.at("frame_digest").at("digest_hex").str(), "{id}");
        // The manifest exists exactly when the frame passes the frame-level
        // reading as an admission of this law (README §2.3).
        let lim = limits.get(id.as_str()).copied().unwrap_or(OpLimits::DEFAULT);
        let manifest = daoli_wen_kernel::frame::read(len, &bytes, &lim, &LAW.id())
            .ok()
            .and_then(|f| f.manifest(&LAW.id()));
        assert_eq!(
            manifest.map(|m| m.hex()),
            fv.get("manifest").map(|m| m.at("digest_hex").str().to_string()),
            "{id}: manifest"
        );
        if fv.get("raw").is_some() || fv.get("law_override").is_some() {
            raw += 1;
            continue;
        }
        let budget = fv.at("budget");
        let budget = if budget.is_null() { u64::MAX } else { budget.u64() };
        let built = match fv.at("op").str() {
            "admit" => {
                let items: Vec<(Vec<u8>, Vec<u8>)> =
                    fv.at("items").arr().iter().map(|i| c.v.parts(i.str())).collect();
                let sel: Vec<(Digest, Digest)> = fv
                    .at("selection")
                    .arr()
                    .iter()
                    .map(|p| (c.face(p.arr()[0].str()), c.root(p.arr()[1].str())))
                    .collect();
                encode_admit(&LAW.id(), budget, &items, &sel)
            }
            op => {
                let p = fv.at("probe");
                let op = if op == "infer_closed" { Op::InferClosed } else { Op::ConvClosed };
                let record = match p.get("raw_hex") {
                    Some(raw_hex) => unhex(raw_hex.str()),
                    None => {
                        // Structured terms, built and written as a record.
                        let face_of = |id: &str| c.face(id);
                        let mut b = common::Builder {
                            terms: Default::default(),
                            face: &face_of,
                            shared: None,
                        };
                        let ids: Vec<_> = p.at("terms").arr().iter().map(|t| b.term(t)).collect();
                        match daoli_wen_kernel::probe::encode_record(&b.terms, &ids) {
                            Ok(r) => r,
                            Err(r) => {
                                // Only a record the run finds malformed has no encoding.
                                let run = c.v.of_kind("run").into_iter().find(|(_, x)| x.at("frame").str() == id);
                                let want = run.map(|(_, x)| x.at("expected").at("reason").str().to_string());
                                assert_eq!(Some(r.code().to_string()), want, "{id}");
                                structured += 1;
                                continue;
                            }
                        }
                    }
                };
                encode_probe(op, &LAW.id(), budget, &record)
            }
        };
        assert_eq!(hex(&built), hex(&bytes), "{id}: frame bytes");
        structured += 1;
    }
    println!("frames: structured {structured}, raw or other law {raw}");
}

#[test]
fn every_committed_receipt_replays() {
    let c = Ctx::new();
    let mut n = 0;
    for (id, run) in c.v.of_kind("run") {
        if run.at("expected").at("status").str() != "committed" {
            continue;
        }
        let (s, reply) = c.run(id);
        let Payload::Committed { receipts, .. } = &reply.payload else { unreachable!() };
        for r in receipts {
            assert!(r.counts_as_evidence(), "{id}");
            let again = s.replay(r, None).unwrap_or_else(|e| panic!("{id}: replay: {e:?}"));
            assert!(again.replay_equal(r), "{id}: replayed {again:?}");
            // A receipt whose budgets differ still replays (they are not
            // checked), as long as the pair is possible.
            let mut other = r.clone();
            other.given = other.given.wrapping_add(7);
            other.used = 0;
            assert!(s.replay(&other, None).is_ok(), "{id}: budgets are not checked");
            // An impossible pair is not a receipt at all.
            let mut other = r.clone();
            other.given = 0;
            other.used = 1;
            assert_eq!(s.replay(&other, None), Err(ReplayError::Malformed(Reason::Bound)), "{id}");
            // One field changed is not the same receipt.
            let mut wrong = r.clone();
            wrong.ordinal += 1;
            assert!(s.replay(&wrong, None).is_err(), "{id}: a changed ordinal replays");
            let mut wrong = r.clone();
            wrong.cone = Cone::Unlisted;
            assert!(s.replay(&wrong, None).is_err(), "{id}: a changed cone replays");
            n += 1;
        }
    }
    println!("committed receipts replayed: {n}");
    assert!(n > 50);
}

#[test]
fn a_badge_pins_one_selection() {
    // C21 (rule 12.3): the outer receipt's cone and subject give σ; an inner
    // receipt counts for that badge exactly when its cone is σ restricted to
    // its subject's cone.
    let c = Ctx::new();
    let (s, _) = c.run("outer-a-run");
    let outer = fields_receipt(&c, c.get("outer-a").at("fields"));
    let Cone::Listed(pairs) = &outer.cone else { panic!() };
    let mut sigma: BTreeMap<Digest, Digest> = pairs.iter().copied().collect();
    sigma.insert(outer.face, outer.root);
    assert_eq!(s.cone_under(&outer.face, &outer.root, &sigma).as_ref(), Some(pairs), "outer-a");
    let mut checked = 0;
    for (id, rv) in c.v.of_kind("receipt") {
        let Some(counts) = rv.get("counts_for_outer_a") else { continue };
        let r = fields_receipt(&c, rv.at("fields"));
        let fits = sigma.get(&r.face) == Some(&r.root)
            && s.cone_under(&r.face, &r.root, &sigma).map(Cone::Listed) == Some(r.cone.clone());
        assert_eq!(fits, counts == &Json::Bool(true), "{id}");
        checked += 1;
    }
    assert_eq!(checked, 2);
    // A selection that misses a face on the way gives no cone.
    let mut partial = sigma.clone();
    partial.remove(&c.face("nat"));
    assert_eq!(s.cone_under(&outer.face, &outer.root, &partial), None);
}

// ---------------------------------------------------------------- beyond the vectors

fn admit_frame(items: &[(Vec<u8>, Vec<u8>)], budget: u64) -> Vec<u8> {
    encode_admit(&LAW.id(), budget, items, &[])
}

#[test]
fn the_outer_framing_on_a_byte_stream() {
    let c = Ctx::new();
    let mut s = Store::new(OpLimits::DEFAULT);
    let f = admit_frame(&[c.v.parts("nat")], u64::MAX);
    // `u32 L ‖ frame`, answered by `u64 M ‖ body` (rule 8.24).
    let mut stream = (f.len() as u32).to_le_bytes().to_vec();
    stream.extend_from_slice(&f);
    stream.extend_from_slice(b"next request");
    let (wire, used) = s.serve(&stream).expect("a request");
    assert_eq!(used, 4 + f.len());
    let body = Reply::decode_body(&wire[8..]).unwrap();
    assert_eq!(body.status, Status::Committed);
    assert_eq!(&wire[..8], &((wire.len() - 8) as u64).to_le_bytes());
    // A stream that ends before L: the received bytes are the frame, and the
    // attempt log keeps L (rule 8.23 item 7).
    let g = admit_frame(&[c.v.parts("one")], u64::MAX);
    let mut stream = ((g.len() + 1) as u32).to_le_bytes().to_vec();
    stream.extend_from_slice(&g);
    let (wire, used) = s.serve(&stream).expect("a request");
    assert_eq!(used, stream.len());
    let r = Reply::decode_body(&wire[8..]).unwrap();
    assert_eq!((r.status, r.reason.as_str()), (Status::FrameMalformed, "malformed.frame-truncated"));
    assert_eq!(s.attempts().last().unwrap().wire_length, Some(g.len() as u32 + 1));
    // Fewer than four bytes: no request at all.
    assert!(s.serve(&[1, 0]).is_none());
}

#[test]
fn a_readmission_is_checked_in_full() {
    // Rule 8.6: the same face, root and bytes again is checked in full (so a
    // budget of nothing is exhausted), and when accepted changes no root but
    // advances the head.
    let c = Ctx::new();
    let mut s = Store::new(OpLimits::DEFAULT);
    let items = vec![c.v.parts("nat"), c.v.parts("one")];
    let f = admit_frame(&items, u64::MAX);
    assert_eq!(s.operate(f.len() as u32, &f).status, Status::Committed);
    let (head, roots) = (s.head(), s.environment().root_count());
    let g = admit_frame(&[c.v.parts("one")], 0);
    let r = s.operate(g.len() as u32, &g);
    let Payload::Stopped(rs) = &r.payload else { panic!("{r:?}") };
    assert_eq!(rs[0].reason, "exhausted.fuel");
    assert_eq!(rs[0].used, rs[0].given);
    assert_eq!(s.head(), head);
    let g = admit_frame(&[c.v.parts("one")], u64::MAX);
    let r = s.operate(g.len() as u32, &g);
    assert_eq!(r.status, Status::Committed);
    assert_eq!(s.environment().root_count(), roots);
    assert_ne!(s.head(), head);
}

/// `infer_closed` of a closed term built in `t` with root `id`: the payload.
fn infer(s: &mut Store, t: &daoli_wen_kernel::Terms, id: daoli_wen_kernel::TermId) -> ProbePayload {
    let record = daoli_wen_kernel::probe::encode_record(t, &[id]).unwrap();
    let f = encode_probe(Op::InferClosed, &LAW.id(), u64::MAX, &record);
    let r = s.operate(f.len() as u32, &f);
    let Payload::Probe(a) = r.payload else { panic!("{r:?}") };
    assert_eq!(a.outcome, ReceiptOutcome::Accept, "{a:?}");
    a.payload.unwrap()
}

#[test]
fn infer_closed_answers_the_function_ty_literally() {
    use daoli_wen_kernel::{Level, Terms};
    let mut s = Store::new(OpLimits::DEFAULT);
    let record = |t: &Terms, id| ProbePayload::Type(daoli_wen_kernel::probe::encode_record(t, &[id]).unwrap());
    let one = || Level::succ(Level::Zero);

    // Sort 0 : Sort (succ 0).
    let mut t = Terms::new();
    let x = t.sort(Level::Zero);
    let mut w = Terms::new();
    let y = w.sort(one());
    assert_eq!(infer(&mut s, &t, x), record(&w, y));

    // λ (A : Sort 1) (a : A). a  :  Π (A : Sort 1) (a : A). A — the type of
    // the variable is shifted by its index plus one.
    let mut t = Terms::new();
    let s1 = t.sort(one());
    let v0 = t.var(0);
    let inner = t.lam(v0, v0);
    let x = t.lam(s1, inner);
    let mut w = Terms::new();
    let s1w = w.sort(one());
    let v0w = w.var(0);
    let v1w = w.var(1);
    let inner = w.pi(v0w, v1w);
    let y = w.pi(s1w, inner);
    assert_eq!(infer(&mut s, &t, x), record(&w, y));

    // Π (A : Sort 1). A  :  Sort (imax (succ (succ 0)) (succ 0)), not normalised.
    let mut t = Terms::new();
    let s1 = t.sort(one());
    let v0 = t.var(0);
    let x = t.pi(s1, v0);
    let mut w = Terms::new();
    let y = w.sort(Level::imax(Level::succ(one()), one()));
    assert_eq!(infer(&mut s, &t, x), record(&w, y));

    // let x : Sort 1 := Sort 0 in x  :  Sort 1; and (λ x : Sort 1. x) (Sort 0) : Sort 1.
    let mut t = Terms::new();
    let s1 = t.sort(one());
    let s0 = t.sort(Level::Zero);
    let v0 = t.var(0);
    let x = t.let_(s1, s0, v0);
    let id = t.lam(s1, v0);
    let ap = t.app(id, s0);
    let mut w = Terms::new();
    let y = w.sort(one());
    assert_eq!(infer(&mut s, &t, x), record(&w, y));
    assert_eq!(infer(&mut s, &t, ap), record(&w, y));
}

#[test]
fn infer_closed_reduces_types_by_delta_and_iota_only_at_the_head() {
    use daoli_wen_kernel::{Item, ItemKind, Level, Selector, Terms, Visibility};
    let c = Ctx::new();
    let mut s = Store::new(OpLimits::DEFAULT);
    let nat_face = c.face("nat");
    // T : Sort 1 := Π (_ : nat). nat, a shown definition.
    let mut t = Terms::new();
    let sig = t.sort(Level::one());
    let nat = t.reference(nat_face, Selector::Item, vec![]);
    let body = t.pi(nat, nat);
    let def = Item {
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
    let (dp, dh) = def.encode().unwrap();
    let t_face = law::face(&LAW.id(), &dp);
    let f = admit_frame(&[c.v.parts("nat"), (dp, dh)], u64::MAX);
    assert_eq!(s.operate(f.len() as u32, &f).status, Status::Committed);

    // The terms of nat, T and the large recursor at level 2, in one arena.
    let parts = |t: &mut Terms| {
        let nat = t.reference(nat_face, Selector::Item, vec![]);
        let zero = t.reference(nat_face, Selector::Ctor(0), vec![]);
        let succ = t.reference(nat_face, Selector::Ctor(1), vec![]);
        let rec = t.reference(nat_face, Selector::Rec, vec![Level::succ(Level::one())]);
        let tref = t.reference(t_face, Selector::Item, vec![]);
        (nat, zero, succ, rec, tref)
    };

    // λ (f : T). f zero  :  Π (f : T). nat — the head of f's type unfolds (δ).
    let mut t = Terms::new();
    let (_, zero, _, _, tref) = parts(&mut t);
    let v0 = t.var(0);
    let ap = t.app(v0, zero);
    let x = t.lam(tref, ap);
    let mut w = Terms::new();
    let (nat_w, _, _, _, tref_w) = parts(&mut w);
    let y = w.pi(tref_w, nat_w);
    let want = ProbePayload::Type(daoli_wen_kernel::probe::encode_record(&w, &[y]).unwrap());
    assert_eq!(infer(&mut s, &t, x), want);

    // With M = λ _ : nat. Sort 1, S = λ n ih. Π (_ : nat). ih and Xk = rec.{2}
    // M nat S k: λ (g : X(succ zero)). g zero  :  Π (g : X(succ zero)). X zero.
    // The domain's head reduces by ι, then β twice, to Π (_ : nat). X zero;
    // the answer keeps X(succ zero) and X zero as written.
    let build = |t: &mut Terms| {
        let (nat, zero, succ, rec, _) = parts(t);
        let s1 = t.sort(Level::one());
        let m = t.lam(nat, s1);
        let v1 = t.var(1);
        let inner = t.pi(nat, v1);
        let ih = t.lam(s1, inner);
        let step = t.lam(nat, ih);
        let one_ = t.app(succ, zero);
        let head = t.app(rec, m);
        let head = t.app(head, nat);
        let head = t.app(head, step);
        let x1 = t.app(head, one_);
        let x0 = t.app(head, zero);
        (x1, x0, zero)
    };
    let mut t = Terms::new();
    let (x1, _, zero) = build(&mut t);
    let v0 = t.var(0);
    let ap = t.app(v0, zero);
    let x = t.lam(x1, ap);
    let mut w = Terms::new();
    let (x1w, x0w, _) = build(&mut w);
    let y = w.pi(x1w, x0w);
    let want = ProbePayload::Type(daoli_wen_kernel::probe::encode_record(&w, &[y]).unwrap());
    assert_eq!(infer(&mut s, &t, x), want);
}

// ---------------------------------------------------------------- the review of the third slice

fn reply_receipts(r: &Reply) -> &[Receipt] {
    match &r.payload {
        Payload::Committed { receipts, .. } | Payload::Stopped(receipts) => receipts,
        _ => &[],
    }
}

/// Finding 9 (R15): the failing frame and its follow-up on the same store.
/// The follow-up of every `after_stop` run is run on the store the stopped
/// run left, not on a new one; the item table, the commit log and both
/// attempts (with their receipts) are checked.
#[test]
fn atomicity_on_one_store() {
    let c = Ctx::new();
    let mut checked = 0;
    for (id, run) in c.v.of_kind("run") {
        let Some(stop_id) = run.get("after_stop") else { continue };
        let stop_run = c.get(stop_id.str());
        assert_eq!(stop_run.at("store"), run.at("store"), "{id}: the same snapshot");
        let mut s = c.store_for(stop_run);
        let (roots, log, attempts) = (s.environment().root_count(), s.log().len(), s.attempts().len());
        let (bytes, len) = c.frame(stop_run.at("frame").str());
        let first = s.operate(len, &bytes);
        assert_eq!(first.status, Status::ItemStop, "{id}");
        let (bytes, len) = c.frame(run.at("frame").str());
        let second = s.operate(len, &bytes);
        let e = run.at("expected");
        assert_eq!(second.status.word(), e.at("status").str(), "{id}");
        let rows = e.at("items").arr();
        let got = reply_receipts(&second);
        assert_eq!(got.len(), rows.len(), "{id}");
        for (row, r) in rows.iter().zip(got) {
            assert_eq!(Some(r.reason.as_str()).filter(|x| !x.is_empty()), row.at("reason").opt_str(), "{id}");
        }
        // Nothing of the stopped frame was kept: table, log and head.
        assert_eq!((s.environment().root_count(), s.log().len()), (roots, log), "{id}");
        assert_eq!(s.head().hex(), run.at("head_before").at("digest_hex").str(), "{id}");
        // Both attempts are logged, each with the receipts of its reply.
        assert_eq!(s.attempts().len(), attempts + 2, "{id}");
        let tail = &s.attempts()[attempts..];
        assert_eq!(tail[0].receipts, reply_receipts(&first), "{id}");
        assert_eq!(tail[1].receipts, reply_receipts(&second), "{id}");
        checked += 1;
    }
    assert!(checked >= 1);

    // A later item exhausted on the same path: the frame's budget carries
    // forward (the second item is given what the first left), and the
    // follow-up still finds nothing of the first.
    let stop_run = c.get("atomic-run");
    let base = c.store_for(stop_run);
    let (good, user) = (c.v.parts("atomic-good"), c.v.parts("atomic-user"));
    let mut probe = base.clone();
    let f = admit_frame(&[good.clone(), user.clone()], u64::MAX);
    let r = probe.operate(f.len() as u32, &f);
    assert_eq!(r.status, Status::Committed);
    let (ug, uu) = (reply_receipts(&r)[0].used, reply_receipts(&r)[1].used);
    assert!(uu >= 2, "the follow-up item needs more than one step");
    let budget = ug + uu - 1;
    let mut s = base.clone();
    let f = admit_frame(&[good, user], budget);
    let r = s.operate(f.len() as u32, &f);
    assert_eq!(r.status, Status::ItemStop);
    let rs = reply_receipts(&r);
    assert_eq!(
        (rs[0].outcome, rs[0].committed, rs[0].given, rs[0].used),
        (ReceiptOutcome::Accept, false, budget, ug)
    );
    assert_eq!((rs[1].reason.as_str(), rs[1].given, rs[1].used), ("exhausted.fuel", budget - ug, budget - ug));
    let (bytes, len) = c.frame("after-rollback-frame");
    let r = s.operate(len, &bytes);
    assert_eq!(reply_receipts(&r)[0].reason, "refused.unresolved");
    assert_eq!((s.environment().root_count(), s.log().len()), (base.environment().root_count(), base.log().len()));
    assert_eq!(s.attempts().len(), base.attempts().len() + 2);
}

/// Finding 5: every receipt names this crate as its checker, with a version
/// that states the limits the store enforces; no caller supplies either.
#[test]
fn the_checker_is_this_crate() {
    let c = Ctx::new();
    let small = OpLimits {
        item: Limits {
            max_public: law::MIN_PART_LIMIT,
            max_hidden: law::MIN_PART_LIMIT,
        },
        probe: law::MIN_PART_LIMIT,
        frame: law::MIN_FRAME_LIMIT,
    };
    let mut a = Store::new(OpLimits::DEFAULT);
    let mut b = Store::new(small);
    let f = admit_frame(&[c.v.parts("nat")], u64::MAX);
    let ra = reply_receipts(&a.operate(f.len() as u32, &f))[0].clone();
    let rb = reply_receipts(&b.operate(f.len() as u32, &f))[0].clone();
    assert_eq!((ra.checker.as_str(), rb.checker.as_str()), (CHECKER_NAME, CHECKER_NAME));
    assert_eq!(&ra.version, &daoli_wen_kernel::Checker::this(&OpLimits::DEFAULT).version);
    assert!(ra.version.contains("law 1r3") && ra.version.contains(&format!("public {}", 1 << 24)));
    assert_ne!(ra.version, rb.version, "other limits are another checker version");
    // Each replays its own receipt, not the other's.
    assert!(a.replay(&ra, None).is_ok() && b.replay(&rb, None).is_ok());
    assert_eq!(a.replay(&rb, None), Err(ReplayError::OtherChecker));
    // A receipt naming any other checker does not replay here.
    assert_eq!(a.replay(&as_vector(&ra), None), Err(ReplayError::OtherChecker));
}

/// Finding 6 (rule 12.3): a receipt replays from frame bytes its holder
/// supplies when this store's log does not have them, on the snapshot it
/// names, rebuilt from this store's log.
#[test]
fn an_external_receipt_replays_from_its_frame() {
    let c = Ctx::new();
    // C07: the same manifest committed on one head with two selections.
    let (sa, _) = c.run("select-a-run");
    let (_, reply_b) = c.run("select-b-run");
    let rb = &reply_receipts(&reply_b)[0];
    let (bytes_b, _) = c.frame("select-b-frame");
    assert_eq!(sa.replay(rb, None), Err(ReplayError::NoSuchFrame), "sa never saw select-b");
    let again = sa.replay(rb, Some(&bytes_b)).expect("replays from the holder's bytes");
    assert!(again.replay_equal(rb));
    // The bytes must be that frame's.
    let (bytes_a, _) = c.frame("select-a-frame");
    assert_eq!(sa.replay(rb, Some(&bytes_a)), Err(ReplayError::FrameDigest));
    // A store that never reached the receipt's snapshot head cannot replay it.
    let empty = Store::new(OpLimits::DEFAULT);
    assert_eq!(empty.replay(rb, Some(&bytes_b)), Err(ReplayError::NoSuchHead));
}

/// Finding 2: the public admission paths take the store's steps: duplicates
/// after the whole byte step, the cone's bound first, conforming limits.
#[test]
fn environment_admission_takes_the_store_steps() {
    let c = Ctx::new();
    let mut env = daoli_wen_kernel::Environment::new();
    let (nat, one) = (c.v.parts("nat"), c.v.parts("one"));
    let out = env.admit_all(&[nat.clone(), one.clone(), nat.clone()], &mut daoli_wen_kernel::Fuel::new(u64::MAX));
    assert_eq!(out.len(), 1, "the byte step's failure is the only verdict: {out:?}");
    assert_eq!(out[0].result, Err(Reason::ManifestDuplicate));
    assert!(env.is_empty());
    // The same frame on a store gives the same.
    let mut s = Store::new(OpLimits::DEFAULT);
    let f = admit_frame(&[nat.clone(), one.clone(), nat], u64::MAX);
    let r = s.operate(f.len() as u32, &f);
    let dup = &reply_receipts(&r)[0];
    assert_eq!((dup.reason.as_str(), dup.ordinal), ("malformed.manifest-duplicate", 2));
}

#[test]
#[should_panic(expected = "rule 8.20 item 5")]
fn an_environment_below_the_lower_bound_is_refused() {
    let _ = daoli_wen_kernel::Environment::with_limits(Limits {
        max_public: 8,
        max_hidden: 8,
    });
}

/// Finding 11 and the ruling on probes: a probe resolves the faces it names
/// before any fuel is spent.
#[test]
fn a_probe_resolves_its_faces_before_fuel() {
    let mut s = Store::new(OpLimits::DEFAULT);
    let mut t = daoli_wen_kernel::Terms::new();
    let id = t.reference(Digest([7; 32]), daoli_wen_kernel::Selector::Item, vec![]);
    let record = daoli_wen_kernel::probe::encode_record(&t, &[id]).unwrap();
    for budget in [0, 1, u64::MAX] {
        let f = encode_probe(Op::InferClosed, &LAW.id(), budget, &record);
        let r = s.operate(f.len() as u32, &f);
        let Payload::Probe(a) = &r.payload else { panic!("{r:?}") };
        assert_eq!((a.reason.as_str(), a.used), ("refused.unresolved", 0), "budget {budget}");
    }
    // conv_closed: the absent face is the second term's.
    let mut t = daoli_wen_kernel::Terms::new();
    let s0 = t.sort(daoli_wen_kernel::Level::Zero);
    let ghost = t.reference(Digest([7; 32]), daoli_wen_kernel::Selector::Item, vec![]);
    let record = daoli_wen_kernel::probe::encode_record(&t, &[s0, ghost]).unwrap();
    let f = encode_probe(Op::ConvClosed, &LAW.id(), 0, &record);
    let r = s.operate(f.len() as u32, &f);
    let Payload::Probe(a) = &r.payload else { panic!("{r:?}") };
    assert_eq!(a.reason, "refused.unresolved");
}

/// The ruling on rule 8.24's reading order: a selection's face is compared
/// with the previous one as soon as its 32 bytes are read.
#[test]
fn an_unordered_face_before_a_short_root_is_a_selection_fault() {
    let c = Ctx::new();
    let (nf, ef) = (c.face("nat"), c.face("eq"));
    let (lo, hi) = if nf < ef { (nf, ef) } else { (ef, nf) };
    for (second, cut, want) in [
        (lo, 16, "malformed.frame-selection"),
        (hi, 16, "malformed.frame-selection"),
        (lo, 32, "malformed.frame-selection"),
        // A face cut short is not read: truncated.
        (lo, 64 + 31, "malformed.frame-truncated"),
    ] {
        let selection = [(hi, Digest([0; 32])), (second, Digest([0; 32]))];
        let mut f = encode_admit(&LAW.id(), u64::MAX, &[c.v.parts("one")], &selection);
        f.truncate(f.len() - cut);
        let mut s = Store::new(OpLimits::DEFAULT);
        let r = s.operate(f.len() as u32, &f);
        assert_eq!(r.reason, want, "second face {second:?}, {cut} bytes cut");
    }
}

/// Finding 4: an inferred type whose levels share subterms is sized before
/// it is written, and held to this implementation's probe-record limit.
///
/// `T_k.{u} : Sort 2 := Π (_ : Sort 1). T_{k+1}.{max u u}` and `T_K.{u} :=
/// Sort 1`; `infer_closed` of `λ (f : T_0.{0}). f (Sort 0) … (Sort 0)` with
/// `n` applications: each application unfolds one `T` and doubles the
/// level's tree, while the level held in memory grows by one node.
#[test]
fn an_answer_is_sized_before_it_is_written() {
    use daoli_wen_kernel::Level;
    use kit::{app, arr, item, lam, shown, sort, v};
    const K: usize = 64;
    let limits = OpLimits {
        item: Limits {
            max_public: law::MIN_PART_LIMIT,
            max_hidden: law::MIN_PART_LIMIT,
        },
        probe: law::MIN_PART_LIMIT,
        frame: law::MIN_FRAME_LIMIT,
    };
    let mut s = Store::new(limits);
    let s2 = || sort(Level::succ(Level::one()));
    let last = shown(1, s2(), sort(Level::one()));
    let mut heads = vec![kit::face_of(&last)];
    let mut chain = vec![last];
    for _ in 0..K {
        let next = *heads.last().unwrap();
        let u = Level::Param(0);
        let it = shown(1, s2(), arr(sort(Level::one()), item(next, vec![Level::max(u.clone(), u)])));
        heads.push(kit::face_of(&it));
        chain.push(it);
    }
    for it in &chain {
        let f = admit_frame(&[it.encode().unwrap()], u64::MAX);
        assert_eq!(s.operate(f.len() as u32, &f).status, Status::Committed);
    }
    let top = *heads.last().unwrap();
    let answer = |s: &mut Store, n: usize| {
        let mut body = v("f");
        for _ in 0..n {
            body = app(body, vec![sort(Level::Zero)]);
        }
        let (t, id) = kit::closed(&lam("f", item(top, vec![Level::Zero]), body));
        let record = daoli_wen_kernel::probe::encode_record(&t, &[id]).unwrap();
        let f = encode_probe(Op::InferClosed, &LAW.id(), u64::MAX, &record);
        let Payload::Probe(a) = s.operate(f.len() as u32, &f).payload else { panic!() };
        a
    };
    // A few doublings: written, and within the limit.
    let a = answer(&mut s, 8);
    let Some(ProbePayload::Type(rec)) = &a.payload else { panic!("{a:?}") };
    assert!(rec.len() < 2048, "{}", rec.len());
    // Twenty: 2²⁰ level nodes, over the probe limit: unsupported.limit,
    // not a record longer than this checker reads.
    let a = answer(&mut s, 20);
    assert_eq!(a.reason, "unsupported.limit", "{:?}", a.payload.as_ref().map(|_| "a payload"));
    // Sixty-four: depth 65 (within the format's 256), 2⁶⁴ tree nodes; sized
    // over its distinct nodes, never expanded.
    let a = answer(&mut s, K);
    assert_eq!(a.reason, "unsupported.limit");
}
