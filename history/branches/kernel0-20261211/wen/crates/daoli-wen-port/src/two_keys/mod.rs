//! KERNEL-0 plan step 2.3: the two trusted checkers of law 1 revision 3 side by side on the
//! same raw input.
//!
//! The first key is `daoli-wen-kernel` (normalisation by evaluation), the second
//! `daoli-wen-kernel-b` (written in a clean room from the contract; substitution and weak-head
//! normal forms). Every case here hands both keys THE SAME request bytes through their public
//! operational entry points and reads both replies with a third reader written from the
//! contract ([`reply`]). Four parts:
//!
//! 1. [`vectors`]: every `run` of `law-1r3/` and `closed_cert/` from its setup snapshot.
//! 2. [`library`]: the migrated native library (step 2.2, unchanged) as one admission frame per
//!    unit in the migration's order, judged record by record (receipts attributed by ordinal).
//! 3. [`probes`]: `infer_closed` and `conv_closed` over every admitted face, constructor and
//!    recursor of the library at several level assignments, ι against a reduct built here from
//!    rule 3.9, and admissions of definitions with symbolic levels.
//! 4. [`mutate`]: a seeded, deterministic generator of mutations of the frames of parts 1 and
//!    2, and of well-typed level, family and conversion variations of the library.
//!
//! **How a case is judged** ([`judge`]). Each reply is first read alone against what the
//! contract binds to it: the frame-level verdict and digests the harness computes from the
//! request ([`request`]), and every field definition of rule 8.24, §12.2, §12.3 and the
//! revision-4 queue's decoder rules ([`reply::validate`]). An invalid reply is a DISAGREE even
//! when both keys wrote the same one. Then every deterministic field of the two replies is
//! compared (everything but a receipt's checker name, version and two budget fields and a probe
//! answer's used budget, which the contract makes the checker's own), with the stores after
//! the request. A difference lands in exactly one bucket:
//!
//! * **tolerated**: a difference the revision-4 queue names, granted only with a witness the
//!   harness establishes on this input ([`witness`], [`TOLERANCES`]);
//! * **exhausted** / **unsupported**: one key (or both) stopped on fuel or an implementation
//!   limit (rule 12.6: `未`, not a defect) and nothing else differs but what that stop explains;
//!   each case is listed with what the other key said there, and one against an acceptance is
//!   written out in full, since the stop cannot exclude a wrong acceptance; an exhaustion under
//!   a budget below `2⁶⁴ − 1` is retried with the full budget as a further case;
//! * **unvisited**: a library record a shared stop left without a committed receipt;
//! * **DISAGREE**: everything else, including an invalid reply, a difference nothing explains,
//!   and an answer both keys give that contradicts what the harness derived on its own (a
//!   library record both refuse; a probe of a known answer).
//!
//! Nothing in either key is changed here: a disagreement is the finding.

pub mod keys;
pub mod library;
pub mod mutate;
pub mod probes;
pub mod record;
pub mod reply;
pub mod request;
pub mod vectors;
pub mod witness;

use crate::util::J;
use keys::{Exchange, Keys};
use reply::{decode, differences, is_capacity, validate, Reply, D};
use request::Request;
use std::collections::BTreeMap;

pub const LEDGER: &str = "two_keys_ledger.json";

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The law both keys implement, as the first key states it; the harness's own computation
/// (`request::law_id`) must give the same digest.
pub fn law_id() -> D {
    let a = daoli_wen_kernel::law::LAW.id().0;
    assert_eq!(a, request::law_id(), "the harness and the first key compute the same law identifier");
    a
}

/// The tolerances, each by the name the ledger uses, what it stands for and the witness it
/// needs.
pub const TOLERANCES: [(&str, &str); 3] = [
    (
        "rev4-several-faults",
        "Two keys name two different genuine faults of one input with the same outcome, everything else equal (rules 2.5, 8.23(4f); revision-4 queue: Several genuine faults in one input). Witness: both reason codes are faults the harness establishes in the input itself: for a malformed record or probe record, the third reader of records (src/two_keys/record.rs) finds both; for a hidden definition refused by its discriminator and by another check, both keys' agreed infer_closed answers for its signature (at every 0/1 level assignment) show the discriminator contradicts whether the signature is always a proposition, and with the discriminator repaired both keys give the other reason.",
    ),
    (
        "rev4-probe-precedence",
        "Two probe answers that differ only in outcome and reason, one refused.unresolved and the other a refusal or an exhaustion, never an acceptance (revision-4 queue: Probe precedence). Witness: the third reader reads the probe record whole and finds a face it names that neither store holds.",
    ),
    (
        "rev4-frame-order",
        "Both keys find the frame malformed, one by malformed.frame-truncated and the other by malformed.frame-selection, everything else equal (revision-4 queue: Frame-level order). Witness: the harness's own reading of the frame (src/two_keys/request.rs) gives exactly these two reasons, the first reading a selection pair as one 64-byte unit and the second comparing its face first: a descending face before a short root.",
    ),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bucket {
    Agree,
    Tolerated(&'static str),
    /// A key stopped on fuel; the word is what the other key said there: `accept`, `refusal`
    /// or `both` (it stopped on capacity too).
    Exhausted(&'static str),
    /// A key stopped on an implementation limit (`unsupported.limit`); the word as above.
    Unsupported(&'static str),
    /// A library record a shared stop left without a committed receipt.
    Unvisited,
    Disagree,
}

impl Bucket {
    fn slot(&self) -> usize {
        match self {
            Bucket::Agree => 0,
            Bucket::Tolerated(_) => 1,
            Bucket::Exhausted(_) => 2,
            Bucket::Unsupported(_) => 3,
            Bucket::Unvisited => 4,
            Bucket::Disagree => 5,
        }
    }
    /// A capacity case against an acceptance: written out in full in the ledger.
    pub fn against_accept(&self) -> bool {
        matches!(self, Bucket::Exhausted("accept") | Bucket::Unsupported("accept"))
    }
}

const SLOTS: [&str; 6] = ["agree", "tolerated", "exhausted", "unsupported", "unvisited", "disagree"];

#[derive(Clone, Debug)]
pub struct Judged {
    pub bucket: Bucket,
    pub differences: Vec<String>,
    /// For a tolerated case: what the harness established.
    pub witness: Option<String>,
}

impl Judged {
    pub fn new(bucket: Bucket, differences: Vec<String>) -> Judged {
        Judged { bucket, differences, witness: None }
    }
}

pub fn read_both(ex: &Exchange) -> Result<(Reply, Reply), Vec<String>> {
    let a = ex.a.as_ref().map_err(|e| e.clone()).and_then(|w| decode(w).map_err(|e| format!("first reply unreadable: {e}")));
    let b = ex.b.as_ref().map_err(|e| e.clone()).and_then(|w| decode(w).map_err(|e| format!("second reply unreadable: {e}")));
    match (a, b) {
        (Ok(a), Ok(b)) => Ok((a, b)),
        (a, b) => Err([a.err(), b.err()].into_iter().flatten().collect()),
    }
}

pub fn receipt_index(field: &str) -> Option<usize> {
    field.strip_prefix("receipts[")?.split(']').next()?.parse().ok()
}

/// Where a reply stops on capacity (rule 12.6): the receipt index, or `None` for a probe answer,
/// with `exhausted` or `unsupported`.
pub fn capacity_stop(r: &Reply) -> Option<(Option<usize>, &'static str)> {
    let word = |o: u8| if o == 4 { "exhausted" } else { "unsupported" };
    if let Some(p) = r.probe() {
        return is_capacity(p.outcome, &p.reason).then(|| (None, word(p.outcome)));
    }
    let (i, x) = r.receipts().iter().enumerate().last()?;
    (r.status == 1 && is_capacity(x.outcome, &x.reason)).then(|| (Some(i), word(x.outcome)))
}

/// Whether every difference is one a capacity stop at receipt `i` (or of a probe) explains:
/// the status and payload kind, the receipts after it, the committed flags it rolled back, the
/// stopped receipt's outcome and reason, and what the store did or did not commit. Never a
/// digest, a subject, a cone, an earlier receipt's outcome or reason.
fn capacity_explains(at: Option<usize>, diffs: &[String]) -> bool {
    diffs.iter().all(|d| {
        if matches!(d.as_str(), "status" | "payload" | "receipts.count" | "head_after") {
            return true;
        }
        match (at, receipt_index(d)) {
            (None, _) => matches!(d.as_str(), "probe.outcome" | "probe.reason" | "probe.payload"),
            (Some(i), Some(j)) => {
                let field = d.split("].").nth(1).unwrap_or("");
                (j <= i && field == "committed") || (j == i && (field == "outcome" || field == "reason"))
            }
            (Some(_), None) => false,
        }
    })
}

/// Judge one exchange of `req` on `before`; `extra` are differences found in the two stores
/// after it.
pub fn judge(req: &Request, before: &Keys, ex: &Exchange, extra: Vec<String>) -> Judged {
    let (a, b) = match read_both(ex) {
        Ok(x) => x,
        Err(e) => return Judged::new(Bucket::Disagree, e),
    };
    if !req.heads_equal {
        return Judged::new(Bucket::Disagree, vec!["the two stores' heads differ before the request".into()]);
    }
    let (va, vb) = (validate(&a, req), validate(&b, req));
    let mut diffs = differences(&a, &b);
    diffs.extend(extra);
    if !va.is_empty() || !vb.is_empty() {
        let mut d: Vec<String> = va.iter().map(|x| format!("first invalid: {x}")).chain(vb.iter().map(|x| format!("second invalid: {x}"))).collect();
        d.extend(diffs);
        return Judged::new(Bucket::Disagree, d);
    }
    let (sa, sb) = (capacity_stop(&a), capacity_stop(&b));
    if diffs.is_empty() {
        return match sa {
            Some((_, "exhausted")) => Judged::new(Bucket::Exhausted("both"), diffs),
            Some(_) => Judged::new(Bucket::Unsupported("both"), diffs),
            None => Judged::new(Bucket::Agree, diffs),
        };
    }
    if let Some(t) = witness::tolerance(req, before, &a, &b, &diffs) {
        return Judged { bucket: Bucket::Tolerated(t.name), differences: diffs, witness: Some(t.witness) };
    }
    // A capacity stop: the earlier of the two, if any.
    let stop = match (sa, sb) {
        (Some(x), Some(y)) => Some(if x.0 <= y.0 { (x, &b) } else { (y, &a) }),
        (Some(x), None) => Some((x, &b)),
        (None, Some(y)) => Some((y, &a)),
        (None, None) => None,
    };
    if let Some(((at, word), other)) = stop {
        let statuses_ok = match at {
            None => a.status == 5 && b.status == 5,
            Some(_) => matches!((a.status, b.status), (0 | 1, 0 | 1)),
        };
        let reached = match at {
            None => true,
            Some(i) => a.receipts().len() > i && b.receipts().len() > i,
        };
        if statuses_ok && reached && capacity_explains(at, &diffs) {
            let (o, r) = match at {
                None => other.probe().map(|p| (p.outcome, p.reason.clone())).unwrap(),
                Some(i) => {
                    let x = &other.receipts()[i];
                    (x.outcome, x.reason.clone())
                }
            };
            let against = if is_capacity(o, &r) {
                "both"
            } else if o == 0 {
                "accept"
            } else {
                "refusal"
            };
            let bucket = if word == "exhausted" { Bucket::Exhausted(against) } else { Bucket::Unsupported(against) };
            return Judged::new(bucket, diffs);
        }
    }
    Judged::new(Bucket::Disagree, diffs)
}

/// What the two stores say after an admission, beyond the replies: both heads, and for a frame
/// both keys committed, each item's stored posit set (the one its public part writes) and
/// accepted roots (containing its root).
pub fn store_checks(req: &Request, after: &dyn keys::View, a: &Reply, b: &Reply) -> Vec<String> {
    let mut out = Vec::new();
    let (ha, hb) = after.heads();
    if ha != hb {
        out.push("head_after".into());
    }
    let expect = |r: &Reply| if r.status == 0 { req.successor } else { Some(req.head) };
    if Some(ha) != expect(a) {
        out.push("store: the first store's head after is not the one its reply implies".into());
    }
    if Some(hb) != expect(b) {
        out.push("store: the second store's head after is not the one its reply implies".into());
    }
    if a.status == 0 && b.status == 0 {
        for j in 0..req.items().len() {
            out.extend(item_store_checks(req, after, j));
        }
    }
    out
}

/// After a committed frame: item `j`'s stored posit set in both stores is the one its public
/// part writes, and its accepted roots are the same in both and contain its root.
pub fn item_store_checks(req: &Request, after: &dyn keys::View, j: usize) -> Vec<String> {
    let mut out = Vec::new();
    let ((p, q), (f, r)) = (&req.items()[j], &req.subjects[j]);
    let written = record::read_item(p, q).posits;
    let (pa, pb) = after.posits(f);
    if pa.as_ref() != Some(&written) || pb.as_ref() != Some(&written) {
        out.push(format!("store: item {j}'s posit set (first {}, second {}) is not the one it writes", show_set(&pa), show_set(&pb)));
    }
    let (oa, ob) = after.roots(f);
    if oa != ob || !oa.as_ref().is_some_and(|v| v.contains(r)) {
        out.push(format!("store: item {j}'s accepted roots differ or lack its root (first {}, second {})", show_set(&oa), show_set(&ob)));
    }
    out
}

fn show_set(v: &Option<Vec<D>>) -> String {
    match v {
        None => "absent".into(),
        Some(v) => format!("[{}]", v.iter().map(|d| hex(&d[..4])).collect::<Vec<_>>().join(" ")),
    }
}

/// The first difference of a case with both keys' values: a status, a reason code, or a
/// receipt's outcome and reason.
fn describe(ex: &Exchange, diffs: &[String]) -> String {
    let Ok((a, b)) = read_both(ex) else { return "unreadable".into() };
    let Some(first) = diffs.iter().find(|d| !d.contains("invalid: ")).or(diffs.first()) else { return "no difference".into() };
    let word = |r: &Reply| -> String {
        let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        if let Some(i) = receipt_index(first) {
            return r.receipts().get(i).map_or("none".into(), |x| {
                format!("#{} {} {}", x.ordinal, reply::outcome_word(x.outcome), text(&x.reason))
            });
        }
        if first.starts_with("probe") {
            return r.probe().map_or("none".into(), |p| format!("{} {}", reply::outcome_word(p.outcome), text(&p.reason)));
        }
        let last = r.receipts().last().map_or(String::new(), |x| {
            format!(" (last receipt #{} {} {})", x.ordinal, reply::outcome_word(x.outcome), text(&x.reason))
        });
        format!("{} {}{last}", reply::status_word(r.status), text(&r.reason))
    };
    format!("{first}: first {} / second {}", word(&a).trim_end(), word(&b).trim_end())
}

/// A case written out with what reproduces it: a disagreement, or a capacity stop against an
/// acceptance.
pub struct Disagreement {
    pub part: &'static str,
    pub kind: String,
    pub case: String,
    pub setup: String,
    pub declared: u32,
    pub frame: Vec<u8>,
    pub ex: Exchange,
    pub differences: Vec<String>,
}

/// The counts of one part.
#[derive(Default)]
pub struct Part {
    by_kind: BTreeMap<String, [u64; 6]>,
    /// tolerance → kind → cases
    tolerated: BTreeMap<&'static str, BTreeMap<String, Vec<J>>>,
    /// `exhausted` or `unsupported` → kind → case labels
    capacity: BTreeMap<&'static str, BTreeMap<String, Vec<J>>>,
    pub notes: BTreeMap<String, J>,
}

impl Part {
    pub fn totals(&self) -> [u64; 6] {
        let mut t = [0; 6];
        for v in self.by_kind.values() {
            for i in 0..6 {
                t[i] += v[i];
            }
        }
        t
    }

    fn json(&self) -> J {
        let counts = |v: &[u64; 6]| {
            let mut o = J::obj();
            for (i, s) in SLOTS.iter().enumerate() {
                o.set(s, J::N(v[i]));
            }
            o.set("cases", J::N(v.iter().sum()));
            o
        };
        let mut o = counts(&self.totals());
        o.set("by_kind", J::Obj(self.by_kind.iter().map(|(k, v)| (k.clone(), counts(v))).collect()));
        let nest = |m: &BTreeMap<&'static str, BTreeMap<String, Vec<J>>>| {
            J::Obj(
                m.iter()
                    .map(|(t, kinds)| (t.to_string(), J::Obj(kinds.iter().map(|(k, v)| (k.clone(), J::Arr(v.clone()))).collect())))
                    .collect(),
            )
        };
        o.set("tolerated_cases", nest(&self.tolerated));
        o.set("capacity_cases", nest(&self.capacity));
        for (k, v) in &self.notes {
            o.set(k, v.clone());
        }
        o
    }
}

/// Everything one run of the comparison found.
#[derive(Default)]
pub struct Tally {
    pub parts: BTreeMap<&'static str, Part>,
    pub disagreements: Vec<Disagreement>,
    pub against_accept: Vec<Disagreement>,
    /// How long each part took; never written into the ledger.
    pub timings: Vec<(&'static str, std::time::Duration)>,
}

impl Tally {
    pub fn part(&mut self, name: &'static str) -> &mut Part {
        self.parts.entry(name).or_default()
    }

    /// Record one judged case. `what` says what the input is (a mutation's base and edit);
    /// `frame` is the submitted bytes.
    #[allow(clippy::too_many_arguments)]
    pub fn record(
        &mut self,
        part: &'static str,
        kind: &str,
        case: &str,
        judged: Judged,
        ex: Exchange,
        setup: impl FnOnce() -> String,
        declared: u32,
        frame: &[u8],
    ) {
        let p = self.parts.entry(part).or_default();
        p.by_kind.entry(kind.to_string()).or_default()[judged.bucket.slot()] += 1;
        let summaries = || -> (String, String) {
            match read_both(&ex) {
                Ok((a, b)) => (reply::summary(&a), reply::summary(&b)),
                Err(e) => (e.join("; "), String::new()),
            }
        };
        match &judged.bucket {
            Bucket::Tolerated(t) => {
                let (fa, fb) = summaries();
                let mut e = J::obj();
                e.set("case", J::S(case.to_string()))
                    .set("input", J::S(setup_line(&setup_once(setup))))
                    .set("frame_digest", J::S(hex(&request::frame_digest(&frame[..frame.len().min(declared as usize)]))))
                    .set("differences", J::Arr(judged.differences.iter().map(|d| J::S(d.clone())).collect()))
                    .set("first_difference", J::S(describe(&ex, &judged.differences)))
                    .set("witness", J::S(judged.witness.clone().unwrap_or_default()))
                    .set("first", J::S(fa))
                    .set("second", J::S(fb));
                p.tolerated.entry(t).or_default().entry(kind.to_string()).or_default().push(e);
            }
            Bucket::Exhausted(w) | Bucket::Unsupported(w) => {
                let name = if matches!(judged.bucket, Bucket::Exhausted(_)) { "exhausted" } else { "unsupported" };
                let label = if judged.differences.is_empty() {
                    format!("{case}: against {w}: the same stop in both")
                } else {
                    format!("{case}: against {w}: {}", describe(&ex, &judged.differences))
                };
                p.capacity.entry(name).or_default().entry(kind.to_string()).or_default().push(J::S(label));
                if judged.bucket.against_accept() {
                    self.against_accept.push(Disagreement {
                        part,
                        kind: kind.to_string(),
                        case: case.to_string(),
                        setup: setup(),
                        declared,
                        frame: frame.to_vec(),
                        ex,
                        differences: judged.differences,
                    });
                }
            }
            Bucket::Disagree => self.disagreements.push(Disagreement {
                part,
                kind: kind.to_string(),
                case: case.to_string(),
                setup: setup(),
                declared,
                frame: frame.to_vec(),
                ex,
                differences: judged.differences,
            }),
            Bucket::Agree | Bucket::Unvisited => {}
        }
    }

    /// A required case the harness could not build: a disagreement with nothing submitted.
    pub fn unbuilt(&mut self, part: &'static str, kind: &str, case: &str, why: &str) {
        self.parts.entry(part).or_default().by_kind.entry(kind.to_string()).or_default()[Bucket::Disagree.slot()] += 1;
        self.disagreements.push(Disagreement {
            part,
            kind: kind.to_string(),
            case: case.to_string(),
            setup: "not built".into(),
            declared: 0,
            frame: Vec::new(),
            ex: Exchange { a: Err("not submitted".into()), b: Err("not submitted".into()) },
            differences: vec![format!("not built: {why}")],
        });
    }

    pub fn disagree_count(&self) -> usize {
        self.disagreements.len()
    }

    pub fn json(&self) -> String {
        let s = |x: &str| J::S(x.to_string());
        let mut o = J::obj();
        o.set("schema", s("wen-two-keys-v2"));
        o.set("law_id", s(&hex(&law_id())));
        o.set(
            "keys",
            J::Arr(vec![
                s("first: daoli-wen-kernel (normalisation by evaluation), daoli_wen_kernel::Store::operate"),
                s("second: daoli-wen-kernel-b (clean room; substitution and weak-head normal forms), wen_kernel_b::store::Store::run"),
            ]),
        );
        o.set("reading", s(READING));
        o.set("buckets", J::Arr(SLOTS.iter().map(|x| s(x)).collect()));
        o.set("tolerances", J::Obj(TOLERANCES.iter().map(|(k, v)| (k.to_string(), s(v))).collect()));
        o.set("parts", J::Obj(self.parts.iter().map(|(k, p)| (k.to_string(), p.json())).collect()));
        let mut totals = [0u64; 6];
        for p in self.parts.values() {
            let t = p.totals();
            for i in 0..6 {
                totals[i] += t[i];
            }
        }
        let mut t = J::obj();
        for (i, x) in SLOTS.iter().enumerate() {
            t.set(x, J::N(totals[i]));
        }
        o.set("totals", t);
        // Several cases can share one input (the records of one library frame): each input is
        // written once, under the first 16 hex digits of the SHA-256 of its setup, outer
        // length, frame and both replies.
        let mut inputs: BTreeMap<String, J> = BTreeMap::new();
        let mut list = |cases: &[Disagreement]| -> J {
            let mut out = Vec::new();
            for d in cases {
                let wire = |r: &Result<Vec<u8>, String>| r.clone().unwrap_or_else(|e| e.into_bytes());
                let mut key_src = d.setup.as_bytes().to_vec();
                key_src.extend(d.declared.to_le_bytes());
                for part in [d.frame.clone(), wire(&d.ex.a), wire(&d.ex.b)] {
                    key_src.extend((part.len() as u64).to_le_bytes());
                    key_src.extend(part);
                }
                let key = hex(&request::frame_digest(&key_src))[..16].to_string();
                inputs.entry(key.clone()).or_insert_with(|| {
                    let reply = |r: &Result<Vec<u8>, String>| match r {
                        Ok(w) => (s(&hex(w)), s(&decode(w).map_or_else(|e| format!("unreadable: {e}"), |r| reply::summary(&r)))),
                        Err(e) => (s(""), s(e)),
                    };
                    let (ah, asum) = reply(&d.ex.a);
                    let (bh, bsum) = reply(&d.ex.b);
                    let mut e = J::obj();
                    e.set("setup", s(&d.setup))
                        .set("declared_length", J::N(d.declared.into()))
                        .set("frame_hex", s(&hex(&d.frame)))
                        .set("first_reply_hex", ah)
                        .set("second_reply_hex", bh)
                        .set("first", asum)
                        .set("second", bsum);
                    e
                });
                let mut e = J::obj();
                e.set("part", s(d.part))
                    .set("kind", s(&d.kind))
                    .set("case", s(&d.case))
                    .set("input", s(&key))
                    .set("differences", J::Arr(d.differences.iter().map(|x| s(x)).collect()));
                out.push(e);
            }
            J::Arr(out)
        };
        let dis = list(&self.disagreements);
        let acc = list(&self.against_accept);
        o.set("disagreements", dis);
        o.set("capacity_against_accept", acc);
        o.set("inputs", J::Obj(inputs));
        o.to_string_pretty()
    }
}

fn setup_once(setup: impl FnOnce() -> String) -> String {
    setup()
}

/// The setup of a tolerated case, without the long list of committed library units.
fn setup_line(s: &str) -> String {
    match s.find(" committed in order (") {
        Some(_) if s.len() > 400 => {
            let tail = s.rsplit("; ").next().unwrap_or(s);
            format!("{} …; {tail}", &s[..s.char_indices().nth(120).map_or(s.len(), |(i, _)| i)])
        }
        _ => s.to_string(),
    }
}

const READING: &str = "Both keys receive the same request bytes (outer length and frame). Each reply is read by a third reader written from rule 8.24, §12.2 and §12.3 (src/two_keys/reply.rs) and validated alone against what the contract binds to the request: the frame-level verdict, frame digest, snapshot head, manifest, each receipt's law, face, root (by its ordinal), frame digest and snapshot head, and the successor head, all computed by the harness from the request (src/two_keys/request.rs, SHA-256 of daoli-kernel-v2); and every field definition of §12.2, §12.3 and the revision-4 queue's decoder rules (outcome and reason codes, cone marker and order, string bounds, used <= given, given as what the earlier receipts left, exhaustion using all it was given, committed exactly on a committed frame, probe payloads, a type payload a canonical closed probe record read by src/two_keys/record.rs). An invalid reply is a disagreement even when both keys wrote it. Then compared in every part: status, reason, frame digest, snapshot head, new head, every receipt's law, face, root, cone or marker, outcome, reason, snapshot head, manifest, frame digest, ordinal and committed flag, a probe answer's outcome, reason and payload bytes; and after an admission both stores' heads, and for a committed frame each item's stored posit set and accepted roots. Recorded, not compared: the checker's name and version, the given and used budgets, a probe answer's used budget, and the attempt logs each key keeps.";

/// The bases of part 4 (the frames of parts 1 and 2, each with the snapshot it ran on) and the
/// library; for replaying one mutation case with [`mutate::replay`].
pub fn bases() -> Result<(Vec<mutate::Base>, library::Library), String> {
    let mut tally = Tally::default();
    let mut bases = Vec::new();
    vectors::run(&mut tally, &mut bases)?;
    let lib = library::run(&mut tally, &mut bases)?;
    Ok((bases, lib))
}

/// Submit one request to a copy of `before`, judge it with the stores after it, record it, and
/// when a key exhausted under a budget below `2⁶⁴ − 1`, submit the same frame with the full
/// budget and record that too (kind `<kind>+full-budget`). With `expect_commit`, an admission
/// both keys answer alike without committing is a disagreement with what the harness built
/// (a well-typed variation). Returns the keys after the request, the bucket and both replies
/// (when readable).
#[allow(clippy::too_many_arguments)]
pub fn run_case(
    tally: &mut Tally,
    part: &'static str,
    kind: &str,
    case: &str,
    before: &Keys,
    declared: u32,
    bytes: &[u8],
    setup: &dyn Fn() -> String,
    expect_commit: bool,
) -> (Keys, Bucket, Option<(Reply, Reply)>) {
    let req = Request::new(before, declared, bytes);
    let mut after = before.clone();
    let ex = after.submit(declared, bytes);
    let replies = read_both(&ex).ok();
    let extra = match (&replies, req.op()) {
        (Some((a, b)), Some(0)) => store_checks(&req, &after, a, b),
        _ => {
            let (ha, hb) = after.heads();
            let mut v = Vec::new();
            if ha != hb {
                v.push("head_after".to_string());
            }
            if ha != req.head || hb != req.head {
                v.push("store: a head moved on a request that commits nothing".into());
            }
            v
        }
    };
    let mut judged = judge(&req, before, &ex, extra);
    if expect_commit && judged.bucket == Bucket::Agree && !replies.as_ref().is_some_and(|(a, _)| a.status == 0) {
        judged = Judged::new(Bucket::Disagree, vec!["both keys answer alike without committing; this admission must commit".into()]);
    }
    let bucket = judged.bucket.clone();
    tally.record(part, kind, case, judged, ex, setup, declared, bytes);
    if matches!(bucket, Bucket::Exhausted(_)) {
        if let Some((d, full)) = req.with_full_budget() {
            let retry = format!("{kind}+full-budget");
            let setup2 = || format!("{}; the same frame with the budget raised to 2^64-1", setup());
            run_case(tally, part, &retry, case, before, d, &full, &setup2, expect_commit);
        }
    }
    (after, bucket, replies)
}

/// Run the four parts. `mutations` is the number of mutation cases.
pub fn measure(mutations: usize) -> Result<Tally, String> {
    use std::time::Instant;
    let mut tally = Tally::default();
    let mut bases = Vec::new();
    let t = Instant::now();
    vectors::run(&mut tally, &mut bases)?;
    tally.timings.push((vectors::PART, t.elapsed()));
    let t = Instant::now();
    let lib = library::run(&mut tally, &mut bases)?;
    tally.timings.push((library::PART, t.elapsed()));
    let t = Instant::now();
    probes::run(&mut tally, &lib)?;
    tally.timings.push((probes::PART, t.elapsed()));
    let t = Instant::now();
    mutate::run(&mut tally, &bases, &lib, mutations, mutate::SEED);
    tally.timings.push((mutate::PART, t.elapsed()));
    Ok(tally)
}

/// The number of mutation cases the ledger is generated and reproduced with.
pub const MUTATIONS: usize = 20_000;
