use super::support::{bytes, digest, parts, Corpus, Json};
use std::collections::{BTreeMap, BTreeSet};
use wen_kernel_b::{identity::{law_id, Identity}, store::{Answer, CheckedItem, ItemOutcome, Run, Store, Verdict}, Limits};

fn run_frame(store: &mut Store, frame: &Json, limits: Limits) -> Run {
    let data = bytes(&frame["frame_hex"]);
    let length = frame.get("wire_length").map_or(data.len() as u32, Json::word);
    store.run(&data, length, limits)
}

fn outcome(reason: Option<wen_kernel_b::Reason>) -> &'static str {
    match ItemOutcome::from_reason(reason) {
        ItemOutcome::Accept => "accept",
        ItemOutcome::Malformed => "malformed",
        ItemOutcome::Rejected => "rejected",
        ItemOutcome::Unsupported => "unsupported",
        ItemOutcome::Exhausted => "exhausted",
    }
}

fn check_items(c: &Corpus, actual: &[CheckedItem], expected: &Json, committed: bool, run: &str) {
    let list = expected.list();
    assert_eq!(actual.len(), list.len(), "{run}: subjects {actual:?}");
    for (item, v) in actual.iter().zip(list) {
        assert_eq!(outcome(item.reason), v["outcome"].string(), "{run}");
        assert_eq!(item.subject, c.id(&v["item"]), "{run}");
        assert_eq!(item.reason.map(|r| r.code()), v["reason"].optional_str(), "{run} {}", v["item"].string());
        assert_eq!(committed, v["committed"].boolean(), "{run}");
        assert!(item.used <= item.given);
        if let Some(ord) = v.get("ordinal") { assert_eq!(item.ordinal, ord.word() as usize, "{run}"); }
        let cone = if v["cone"].optional_str() == Some("unlisted") { None } else {
            Some(v["cone"].list().iter().map(|pair| {
                let p = pair.list();
                Identity { face: c.id(&p[0]).face, root: c.id(&p[1]).root }
            }).collect::<Vec<_>>())
        };
        assert_eq!(item.cone, cone, "{run} cone");
        if item.reason.is_none() {
            let j = &c.files[v["item"].string()];
            if let Some(d) = j.get("description") {
                assert_eq!(item.private_recursor_checks, usize::from(d["kind"].string() == "family"), "{run}");
            }
        }
    }
}

#[test]
fn every_run() {
    let c = Corpus::load();
    let mut snapshots = BTreeMap::new();
    snapshots.insert(Vec::<String>::new(), Store::default());
    let mut counts = BTreeMap::new();
    let mut resource_outcomes = BTreeMap::new();
    let (mut receipts,mut replies) = (0,0);
    for (id, v) in c.kind("run") {
        let mut chain = Vec::new();
        let mut store = Store::default();
        for f in v["store"].list() {
            chain.push(f.string().to_owned());
            if let Some(cached) = snapshots.get(&chain) { store = cached.clone(); continue; }
            let r = run_frame(&mut store, &c.files[f.string()], Limits::default());
            assert!(matches!(r.verdict, Verdict::Committed { .. }), "{id} requires {}: {:?}", f.string(), r.verdict);
            snapshots.insert(chain.clone(), store.clone());
        }
        let before = store.head();
        let roots = store.root_count();
        if let Some(previous) = v.get("after_stop") {
            let attempt = &c.files[previous.string()];
            assert_eq!(attempt["store"],v["store"]);
            let r = run_frame(&mut store,&c.files[attempt["frame"].string()],Corpus::limits(attempt));
            assert!(matches!(r.verdict,Verdict::Stopped(_)));
            assert_eq!(store.head(),before);
            assert_eq!(store.root_count(),roots);
        }
        let entries = store.history().entries().len();
        assert_eq!(before, digest(&v["head_before"]["digest_hex"]));
        let r = run_frame(&mut store, &c.files[v["frame"].string()], Corpus::limits(v));
        let e = &v["expected"];
        let status = e["status"].string();
        match (&r.verdict, status) {
            (Verdict::FrameError(reason), "frame-malformed" | "frame-unsupported" | "frame-refused") => {
                let class = match ItemOutcome::from_reason(Some(*reason)) {
                    ItemOutcome::Malformed => "frame-malformed",
                    ItemOutcome::Rejected => "frame-refused",
                    ItemOutcome::Unsupported => "frame-unsupported",
                    _ => panic!("invalid frame reason"),
                };
                assert_eq!(class,status,"{id}");
                assert_eq!(Some(reason.code()), e["reason"].optional_str(), "{id}");
            }
            (Verdict::Committed { items, head }, "committed") => {
                assert_eq!(*head, digest(&e["head_after"]), "{id}");
                check_items(c, items, &e["items"], true, id);
                for v in e["items"].list() {
                    let item = &c.files[v["item"].string()];
                    let face = c.id(&v["item"]).face;
                    for (key, actual) in [("posit_set", store.posits(&face).cloned()), ("support", store.support(&face))] {
                        if let Some(written) = item.get(key) {
                            let wanted: BTreeSet<_> = written.list().iter().map(|j| c.id(j).face).collect();
                            assert_eq!(actual, Some(wanted), "{id} {key}");
                        }
                    }
                }
            }
            (Verdict::Stopped(items), "item-stop") => check_items(c, items, &e["items"], false, id),
            (Verdict::Probe { answer, used, given }, "probe-answered") => {
                assert!(used <= given);
                assert_eq!(outcome(answer.as_ref().err().copied()), e["outcome"].string(), "{id}");
                assert_eq!(answer.as_ref().err().map(|r| r.code()), e["reason"].optional_str(), "{id}");
                if let Ok(answer) = answer {
                    let payload = &e["payload"];
                    let wanted = match payload.optional_str() {
                        Some("convertible") => Answer::Convertible,
                        Some("not-convertible") => Answer::NotConvertible,
                        Some("types-differ") => Answer::TypesDiffer,
                        None if payload.get("unrepresentable").is_some() => Answer::Unrepresentable,
                        None => Answer::Inferred(bytes(&payload["record_hex"])),
                        _ => panic!("unexpected probe payload"),
                    };
                    assert_eq!(*answer, wanted, "{id}");
                }
            }
            _ => panic!("{id}: expected {status}, got {:?}", r.verdict),
        }
        if status != "committed" {
            assert_eq!(store.head(), before, "{id} head");
            assert_eq!(store.root_count(), roots, "{id} roots");
        }
        if let Some(t) = v.get("item_table") {
            assert_eq!(roots, t["roots_before"].word() as usize);
            assert_eq!(store.root_count(), t["roots_after"].word() as usize);
        }
        let frame = &c.files[v["frame"].string()];
        let op = super::evidence::operation(frame);
        let reply = r.reply();
        assert_eq!(wen_kernel_b::reply::Reply::decode_wire(&reply.wire().unwrap(),op).unwrap(),reply,"{id}");
        let (nr,np) = super::evidence::on_run(c,id,&r,op);
        receipts += nr;
        replies += np;
        let saved = &store.history().entries()[entries..];
        if status == "probe-answered" {
            assert!(saved.is_empty(),"{id}");
        } else {
            assert_eq!(saved.len(),1,"{id}");
            let entry = &saved[0];
            assert_eq!(entry.reply,reply);
            assert_eq!(entry.manifest,r.manifest);
            assert_eq!(entry.committed(),status == "committed");
            if let Some(log) = v.get("attempt_log") {
                let logged = store.history().attempts(digest(&log["snapshot_head"]),digest(&log["frame_digest"])).last().unwrap();
                assert_eq!(logged.reply,reply);
                assert_eq!(logged.manifest,log.get("manifest_digest").map(digest));
                assert!(logged.bytes.as_deref() == log.get("frame_hex").map(bytes).as_deref());
                assert_eq!(logged.wire_length(),log.get("wire_length").map(Json::word));
            }
            if c.source[id] == "closed_cert" && entry.committed() {
                for claim in reply.receipts() {
                    assert!(store.history().replay(claim,entry.bytes.as_deref().unwrap(),entry.limits),"{id}");
                }
            }
        }
        let terminal = match &r.verdict {
            Verdict::Stopped(items) => items.last().and_then(|r| r.reason),
            Verdict::FrameError(r) => Some(*r),
            Verdict::Probe { answer,.. } => answer.as_ref().err().copied(),
            Verdict::Committed { .. } => None,
        };
        if let Some(reason) = terminal {
            let class = ItemOutcome::from_reason(terminal);
            if matches!(class,ItemOutcome::Unsupported | ItemOutcome::Exhausted) {
                *resource_outcomes.entry((c.source[id].as_str(),reason.code())).or_insert(0) += 1;
            }
        }
        *counts.entry((c.source[id].as_str(), status)).or_insert(0) += 1;
    }
    assert_eq!(receipts,c.kind("receipt").count());
    assert_eq!(replies,c.kind("reply").count());
    println!("resource outcomes by corpus and reason: {resource_outcomes:?}");
    println!("checked all run outcomes: {counts:?}; {receipts} receipt and {replies} reply fixtures");
}

fn singleton(c: &Corpus, store: &mut Store, id: &Json) -> Verdict {
    let mut frame = vec![0];
    frame.extend(law_id());
    frame.extend(u64::MAX.to_le_bytes());
    frame.extend(1u32.to_le_bytes());
    let (p,h) = parts(&c.files[id.string()]);
    for segment in [p,h] { frame.extend((segment.len() as u32).to_le_bytes()); frame.extend(segment); }
    frame.extend(0u32.to_le_bytes());
    store.run(&frame, frame.len() as u32, Limits::default()).verdict
}

#[test]
fn closed_certificate_item_by_item() {
    let c = Corpus::load();
    let mut store = Store::default();
    for id in c.files["manifest"]["items"].list() {
        assert!(matches!(singleton(c, &mut store, id), Verdict::Committed { .. }), "{}", id.string());
    }
    let before = store.head();
    let wrong = c.files["closed-cert-reject-frame"]["items"].list().last().unwrap();
    let Verdict::Stopped(items) = singleton(c, &mut store, wrong) else { panic!("wrong proof passed") };
    assert_eq!(items[0].reason, Some(wen_kernel_b::Reason::Type));
    assert_eq!(store.head(), before);
}
