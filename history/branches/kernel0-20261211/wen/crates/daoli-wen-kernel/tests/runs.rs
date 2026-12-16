//! Item verdicts of the `run` vectors, replayed at the level of items.
//!
//! A run is replayed here by its structured fields only, through the item
//! layer: each frame of its `store` is admitted as one atomic batch
//! (`Environment::admit_all`) in the frame's item order, then the run's own
//! frame is admitted the same way, and every item's outcome and reason are
//! compared with `expected.items`. Cones, heads and frame bytes are not looked
//! at here; the whole operation (frames, selection, cones, receipts, replies)
//! is replayed from the frame bytes by `tests/operations.rs`.
//!
//! Skipped, and counted: runs whose frame is a probe; runs whose frame has raw
//! bytes or another law; runs that stop before any item (the frame-level
//! statuses of rule 8.24: `frame-malformed`, `frame-unsupported`,
//! `frame-refused`); runs pinned to another checker (`run.checker`: their
//! budgets and limits are that checker's). Runs that expect
//! `malformed.manifest-duplicate` are replayed: the batch admission takes the
//! same byte step as a store, duplicates included.

mod common;

use std::collections::BTreeMap;

use common::{digest_hex, Json, Vectors};
use daoli_wen_kernel::law::Digest;
use daoli_wen_kernel::{Environment, Fuel};

const BUDGET: u64 = 50_000_000;

fn frame_items(v: &Vectors, frame: &str) -> Vec<String> {
    v.all[frame].at("items").arr().iter().map(|j| j.str().to_string()).collect()
}

fn batch(v: &Vectors, ids: &[String]) -> Vec<(Vec<u8>, Vec<u8>)> {
    ids.iter().map(|id| v.parts(id)).collect()
}

/// The face and root an item vector states (checked against its bytes by
/// `tests/vectors.rs`).
fn identity(v: &Vectors, item: &str) -> (Digest, Digest) {
    let j = &v.all[item];
    (digest_hex(j.at("face").at("digest_hex").str()), digest_hex(j.at("root").at("digest_hex").str()))
}

fn skip_reason(v: &Vectors, run: &Json) -> Option<&'static str> {
    let frame = &v.all[run.at("frame").str()];
    if frame.at("op").str() != "admit" {
        return Some("probe");
    }
    if frame.get("raw").is_some() || frame.get("law_override").is_some() {
        return Some("raw or other-law frame");
    }
    if run.get("checker").is_some_and(|c| !c.is_null()) {
        return Some("pinned to another checker");
    }
    let e = run.at("expected");
    if e.at("status").str().starts_with("frame-") {
        return Some("stops before any item");
    }
    None
}

#[test]
fn item_verdicts_of_the_runs() {
    let v = Vectors::load();
    let mut skipped: BTreeMap<&str, usize> = BTreeMap::new();
    let mut replayed = 0;
    let mut checked_items = 0;
    let mut by_code: BTreeMap<String, usize> = BTreeMap::new();
    let mut posit_sets_checked = 0;
    for (id, run) in v.of_kind("run") {
        if let Some(why) = skip_reason(&v, run) {
            *skipped.entry(why).or_default() += 1;
            continue;
        }
        let mut env = Environment::new();
        for f in run.at("store").arr() {
            let ids = frame_items(&v, f.str());
            let out = env.admit_all(&batch(&v, &ids), &mut Fuel::new(BUDGET));
            assert_eq!(out.len(), ids.len(), "{id}: store frame {}: verdicts {out:?}", f.str());
            for (i, r) in ids.iter().zip(&out) {
                assert_eq!(r.result, Ok(()), "{id}: store frame {} item {i}: {r:?}", f.str());
                assert_eq!((r.face, r.root), identity(&v, i), "{id}: store frame {} item {i}", f.str());
            }
        }
        let ids = frame_items(&v, run.at("frame").str());
        let before = env.clone();
        let out = env.admit_all(&batch(&v, &ids), &mut Fuel::new(BUDGET));
        let expected = run.at("expected");
        let rows = expected.at("items").arr();
        assert_eq!(out.len(), rows.len(), "{id}: items checked: {out:?}");
        for (row, got) in rows.iter().zip(&out) {
            let item = row.at("item").str();
            let want_outcome = row.at("outcome").str();
            let want_reason = row.at("reason").opt_str();
            let got_reason = got.result.err().map(|r| r.code());
            assert_eq!(
                (got.outcome(), got_reason),
                (want_outcome, want_reason),
                "{id}: item {item}: {got:?}"
            );
            // The verdict is about the item the row names.
            assert_eq!((got.face, got.root), identity(&v, item), "{id}: verdict attributed to another item");
            *by_code.entry(want_reason.unwrap_or("accept").to_string()).or_default() += 1;
            checked_items += 1;
        }
        let commit = expected.at("status").str() == "committed";
        if !commit {
            assert!(env == before, "{id}: a stopped batch changed the environment");
        } else {
            // Posit sets and supports of the items this run accepted.
            for item in &ids {
                let iv = &v.all[item.as_str()];
                let face = v.face_of(item);
                if let Some(ps) = iv.get("posit_set") {
                    let mut want: Vec<Digest> = ps.arr().iter().map(|x| v.face_of(x.str())).collect();
                    want.sort();
                    assert_eq!(env.posit_set(&face).map(|s| s.to_vec()), Some(want), "{id}: posit set of {item}");
                    let mut sup: Vec<Digest> = iv.at("support").arr().iter().map(|x| v.face_of(x.str())).collect();
                    sup.sort();
                    assert_eq!(env.support(&face), Some(sup), "{id}: support of {item}");
                    posit_sets_checked += 1;
                }
            }
        }
        replayed += 1;
    }
    println!("runs replayed: {replayed}; items checked: {checked_items}; posit sets checked: {posit_sets_checked}");
    println!("skipped: {skipped:?}");
    println!("by reason: {by_code:?}");
    assert!(replayed >= 100, "too few runs replayed: {replayed}");
}
