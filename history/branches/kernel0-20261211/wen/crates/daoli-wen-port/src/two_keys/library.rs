//! Part 2: the migrated native library (KERNEL-0 step 2.2), unit by unit in the migration's
//! order, through both keys.
//!
//! The records are the converter's output as `migrate::measure(false)` delivers it
//! (`admitted_library`, 1,095 records; the two reviewed aliases are not submitted); nothing in
//! the migration is changed. Each unit becomes one admission frame (§8.3.8): its records in the
//! migration's order, budget `2⁶⁴ − 1`, no explicit selection. Each frame goes to both keys in
//! turn and is judged twice ([`judge_frame`]):
//!
//! * the frame, by [`super::judge`] with both stores' heads after it; the migration admitted
//!   every record, so both keys must commit, and both heads must be the successor the harness
//!   computes (§8.3.6: `head' = H(D_STORE ‖ law ‖ head ‖ manifest)`, no checker identity in it);
//! * each record, by the receipt that names its ordinal in each reply (not by position): both
//!   keys must have exactly one, accepted and committed, with the record's own face and root;
//!   the two receipts must agree in every field; and both stores must hold the record's posit
//!   set as its public part writes it and the same accepted roots, containing its root. A record
//!   neither key reached, or that both staged before a shared stop, is `unvisited`; one both
//!   refuse alike is a disagreement with the migration.

use super::keys::{admit_frame, Exchange, Keys};
use super::mutate::Base;
use super::reply::{is_capacity, receipt_differences, validate, Receipt};
use super::request::Request;
use super::{item_store_checks, judge, law_id, read_both, store_checks, Bucket, Judged, Tally};
use crate::migrate::measure;
use crate::util::J;
use daoli_wen_kernel as ka;
use std::collections::BTreeMap;
use std::rc::Rc;

pub use super::keys::View;

pub const PART: &str = "2_library";

/// One submitted record.
pub struct Entry {
    pub unit: String,
    pub index: usize,
    pub public: Vec<u8>,
    pub hidden: Vec<u8>,
}

/// The library after part 2: both keys with every unit committed, and the records in the order
/// they were submitted.
pub struct Library {
    pub keys: Keys,
    pub entries: Vec<Entry>,
}

pub fn kind_of(public: &[u8], hidden: &[u8]) -> String {
    match ka::decode(public, hidden, &ka::Limits::NONE) {
        Err(r) => format!("undecodable:{}", r.code()),
        Ok(item) => match item.kind {
            ka::ItemKind::Definition { visibility, .. } => {
                format!("definition-{}", if visibility == ka::Visibility::Shown { "shown" } else { "hidden" })
            }
            ka::ItemKind::Family(f) => {
                format!("family-{}", if f.visibility == ka::Visibility::Shown { "shown" } else { "hidden" })
            }
            ka::ItemKind::Posit { .. } => "posit".into(),
        },
    }
}

fn by_ordinal(rs: &[Receipt], j: usize) -> Option<&Receipt> {
    rs.iter().find(|x| x.ordinal as usize == j)
}

fn capacity_bucket(x: &Receipt, against: &'static str) -> Bucket {
    if x.outcome == 4 {
        Bucket::Exhausted(against)
    } else {
        Bucket::Unsupported(against)
    }
}

/// The judgement of one library frame on `before`, with the stores `after` it: one per record,
/// in manifest order, and one for the frame.
pub fn judge_frame(req: &Request, before: &Keys, ex: &Exchange, after: &dyn View) -> (Vec<Judged>, Judged) {
    let n = req.items().len();
    let (a, b) = match read_both(ex) {
        Ok(x) => x,
        Err(e) => {
            let all = vec![Judged::new(Bucket::Disagree, vec!["a reply of this frame is unreadable".into()]); n];
            return (all, Judged::new(Bucket::Disagree, e));
        }
    };
    // The frame.
    let mut frame = judge(req, before, ex, store_checks(req, after, &a, &b));
    if frame.bucket == Bucket::Agree && a.status != 0 {
        frame = Judged::new(Bucket::Disagree, vec!["both keys answer alike without committing a frame of admitted records".into()]);
    }
    let invalid = !validate(&a, req).is_empty() || !validate(&b, req).is_empty();
    // Each record, by ordinal.
    let committed = a.status == 0 && b.status == 0;
    let mut per = Vec::new();
    for j in 0..n {
        if invalid {
            per.push(Judged::new(Bucket::Disagree, vec!["a reply of this frame is invalid (see the frame)".into()]));
            continue;
        }
        let (ra, rb) = (by_ordinal(a.receipts(), j), by_ordinal(b.receipts(), j));
        let judged = match (ra, rb) {
            (Some(x), Some(y)) => {
                let mut diffs = Vec::new();
                receipt_differences(j, x, y, &mut diffs);
                if committed {
                    diffs.extend(item_store_checks(req, after, j));
                    if diffs.is_empty() {
                        Judged::new(Bucket::Agree, diffs)
                    } else {
                        Judged::new(Bucket::Disagree, diffs)
                    }
                } else if diffs.is_empty() {
                    if x.outcome == 0 {
                        Judged::new(Bucket::Unvisited, vec![format!("receipts[{j}]: staged by both keys, not committed")])
                    } else if is_capacity(x.outcome, &x.reason) {
                        Judged::new(capacity_bucket(x, "both"), diffs)
                    } else {
                        Judged::new(Bucket::Disagree, vec![format!("receipts[{j}]: both keys refuse an admitted record alike")])
                    }
                } else {
                    let explained = diffs.iter().all(|d| d.ends_with(".outcome") || d.ends_with(".reason") || d.ends_with(".committed"));
                    match (is_capacity(x.outcome, &x.reason), is_capacity(y.outcome, &y.reason)) {
                        (true, true) if explained => Judged::new(capacity_bucket(x, "both"), diffs),
                        (true, false) if explained => Judged::new(capacity_bucket(x, if y.outcome == 0 { "accept" } else { "refusal" }), diffs),
                        (false, true) if explained => Judged::new(capacity_bucket(y, if x.outcome == 0 { "accept" } else { "refusal" }), diffs),
                        _ => Judged::new(Bucket::Disagree, diffs),
                    }
                }
            }
            (None, None) => Judged::new(Bucket::Unvisited, vec![format!("receipts[{j}]: neither key reached the record")]),
            (Some(x), None) | (None, Some(x)) => {
                // One key stopped before it. On capacity, the record is reported with that
                // stop; otherwise the stop is the disagreement and is judged at its own record.
                let stopped = if ra.is_none() { &a } else { &b };
                match stopped.receipts().last() {
                    Some(s) if is_capacity(s.outcome, &s.reason) => {
                        Judged::new(capacity_bucket(s, if x.outcome == 0 { "accept" } else { "refusal" }), vec![format!("receipts[{j}]: missing in the key that stopped earlier")])
                    }
                    _ => Judged::new(Bucket::Unvisited, vec![format!("receipts[{j}]: one key stopped before the record")]),
                }
            }
        };
        per.push(judged);
    }
    (per, frame)
}

pub fn run(tally: &mut Tally, bases: &mut Vec<Base>) -> Result<Library, String> {
    let m = measure(false)?;
    let records = m.admitted_library().map_err(String::from)?;
    let mut by_unit: BTreeMap<&str, Vec<&crate::migrate::Record>> = BTreeMap::new();
    for r in records {
        by_unit.entry(r.unit.as_str()).or_default().push(r);
    }
    let law = law_id();
    let mut keys = Keys::new(None);
    let mut entries = Vec::new();
    let mut frames = 0u64;
    let mut stopped = None;
    for (k, unit) in m.order.iter().enumerate() {
        let Some(rs) = by_unit.get(unit.as_str()) else { continue };
        let items: Vec<(Vec<u8>, Vec<u8>)> = rs.iter().map(|r| (r.public.clone(), r.hidden.clone())).collect();
        let frame = admit_frame(&law, u64::MAX, &items, &[]);
        let declared = frame.len() as u32;
        let setup = format!(
            "migrated library: fresh keys (default limits), then the admission frames of units {:?} committed in order (one frame per unit, its records in migration order, budget 2^64-1, no selection), then this frame (unit {unit})",
            &m.order[..k]
        );
        let before = Rc::new(keys.clone());
        let req = Request::new(&before, declared, &frame);
        let ex = keys.submit(declared, &frame);
        frames += 1;
        let (per_item, per_frame) = judge_frame(&req, &before, &ex, &keys);
        let both_committed = read_both(&ex).is_ok_and(|(a, b)| a.status == 0 && b.status == 0);
        bases.push(Base {
            name: format!("library:{k}:{unit}"),
            setup: setup.clone(),
            keys: before,
            declared,
            frame: frame.clone(),
            clean: both_committed,
        });
        for (r, judged) in rs.iter().zip(per_item) {
            let kind = format!("item:{}", kind_of(&r.public, &r.hidden));
            let case = format!("{}[{}]", r.unit, r.index);
            let ex_copy = Exchange { a: ex.a.clone(), b: ex.b.clone() };
            tally.record(PART, &kind, &case, judged, ex_copy, || setup.clone(), declared, &frame);
            entries.push(Entry {
                unit: r.unit.clone(),
                index: r.index,
                public: r.public.clone(),
                hidden: r.hidden.clone(),
            });
        }
        let (ha, hb) = keys.heads();
        tally.record(PART, "frame", &format!("{k}:{unit}"), per_frame, ex, || setup, declared, &frame);
        if ha != hb || !both_committed {
            stopped = Some(k);
            break;
        }
    }
    let p = tally.part(PART);
    p.notes.insert("frames".into(), J::N(frames));
    p.notes.insert("units_in_migration_order".into(), J::N(m.order.len() as u64));
    p.notes.insert("records".into(), J::N(records.len() as u64));
    if let Some(k) = stopped {
        p.notes.insert(
            "stopped".into(),
            J::S(format!("after frame {k}: the two stores differ or did not both commit; later frames are not compared")),
        );
    }
    Ok(Library { keys, entries })
}
