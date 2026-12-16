#![forbid(unsafe_code)]
mod support;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use support::{bytes, spec_path, description::Builder, digest, identity, item_fault, parts, unhex, Corpus, Json};
use wen_kernel_b::{
    frame::{Outcome, Request},
    identity::*,
    item::{decode_item, encode_item, encode_probe, syntactic_references},
    sha256::{hash, Digest}, Limits, Reason,
};

fn check_preimage(bytes_out: &[u8], fixture: &Json) {
    assert!(bytes_out == bytes(&fixture["preimage_hex"]), "preimage differs");
    assert_eq!(hash(bytes_out), digest(&fixture["digest_hex"]));
}

#[test]
fn law_and_item_vectors() {
    let c = Corpus::load();
    let pin = &c.files["LAW"];
    let law = law_preimage(pin["number"].word(), pin["revision"].word(), pin["frozen"].boolean());
    let (_, law_vector) = c.kind("law").next().unwrap();
    check_preimage(&law, law_vector);
    assert_eq!(hash(&law), law_id());
    // Item fixtures have no verdict of their own. Obtain each structural fault
    // from a run. A duplicate is a frame-local fault of an otherwise valid item.
    let mut faults = BTreeMap::new();
    for (_, run) in c.kind("run") {
        if let Some(items) = run["expected"].get("items") {
            for item in items.list() {
                if let Some(code) = item["reason"].optional_str() {
                    if item_fault(code) && code != Reason::ManifestDuplicate.code() {
                        let prev = faults.insert(item["item"].string(), code);
                        assert!(prev.is_none_or(|old| old == code));
                    }
                }
            }
        }
    }

    let mut counts = BTreeMap::new();
    for (id, v) in c.kind("item") {
        let (p, h) = parts(v);
        let recorded = identity(v);
        check_preimage(&face_preimage(&law_id(), &p), &v["face"]);
        check_preimage(&root_preimage(&recorded.face, &h), &v["root"]);
        assert_eq!(recorded.face, digest(&v["face"]["digest_hex"]), "{id}");
        assert_eq!(recorded.root, digest(&v["root"]["digest_hex"]), "{id}");
        let decoded = decode_item(&p, &h, Corpus::limits(&c.files["oversize-run"]));
        let expected = faults.get(id).copied();
        assert_eq!(decoded.as_ref().err().map(|e| e.code()), expected, "{id}");
        *counts.entry((c.source[id].as_str(), expected.unwrap_or("canonical"))).or_insert(0) += 1;
        if let Ok(item) = &decoded {
            let encoded = encode_item(item).unwrap();
            assert!(encoded.public == p && encoded.hidden == h, "{id} did not round-trip");
            if let Some(edges) = v.get("edges") {
                let expected = edges.list().iter().map(|j| c.id(j).face).collect();
                assert_eq!(syntactic_references(item).unwrap(), expected, "{id} edges");
            }
        }
        for key in ["description", "shared_description"] {
            if let Some(d) = v.get(key) {
                let mut builder = Builder::new(c);
                if key == "shared_description" { builder.add_shared(&v["shared"]); }
                let encoded = builder.item(d).and_then(|item| encode_item(&item));
                assert_eq!(encoded.as_ref().err().map(|e| e.code()), expected, "{id} from description");
                if let Ok(encoded) = encoded {
                    assert!(encoded.public == p && encoded.hidden == h, "{id} from {key}");
                    assert_eq!(builder.refs, syntactic_references(decoded.as_ref().unwrap()).unwrap(), "{id}");
                }
            }
        }
    }
    println!("item counts by corpus and byte outcome: {counts:?}");
}

fn manifest_input(c: &Corpus, frame: &Json) -> (Vec<Identity>, Digest) {
    let ids: Vec<_> = frame["items"].list().iter().map(|j| c.id(j)).collect();
    let preimage = manifest_preimage(&law_id(), &ids).unwrap();
    check_preimage(&preimage, &frame["manifest"]);
    let m = manifest(&law_id(), &ids).unwrap();
    assert_eq!(m, digest(&frame["manifest"]["digest_hex"]));
    (ids, m)
}

fn known_head(c: &Corpus, chain: &Json) -> Digest {
    chain.list().iter().fold(empty_head(&law_id()), |h, id| {
        let (_, m) = manifest_input(c, &c.files[id.string()]);
        next_head(&law_id(), &h, &m)
    })
}

fn check_run(c: &Corpus, run: &Json, frame: &Json) -> &'static str {
    let id = run["id"].string();
    let data = bytes(&frame["frame_hex"]);
    let length = frame.get("wire_length").map_or(data.len() as u32, Json::word);
    let head = known_head(c, &run["store"]);
    assert_eq!(head, known_head(c, &run["head_before"]["chain"]), "{id} setup");
    assert_eq!(head, digest(&run["head_before"]["digest_hex"]), "{id} head");

    let prefix = length.to_le_bytes();
    let mut stream = std::io::Read::chain(&prefix[..], data.as_slice());
    let request = Request::read_from(&mut stream, Corpus::limits(run)).unwrap();
    assert_eq!(request.declared(), length);
    let read = request.inspect(head);
    let expected = &run["expected"];
    let status = expected["status"].string();
    let reason = expected["reason"].optional_str();
    assert_eq!(read.digest, digest(&frame["frame_digest"]["digest_hex"]), "{id}");
    assert_eq!(read.manifest, frame.get("manifest").map(|m| digest(&m["digest_hex"])), "{id}");
    let expected_head = if status == "frame-unsupported" || data.len() < 41 ||
        reason == Some(Reason::FrameOp.code()) { [0; 32] } else { head };
    assert_eq!(read.snapshot_head, expected_head, "{id} snapshot");
    let read_law = !matches!(read.outcome, Outcome::FrameError(Reason::Size | Reason::Law | Reason::FrameOp)) && data.len() >= 41;
    let budget = match &frame["budget"] { Json::Null => u64::MAX, n => n.num() };
    assert_eq!(read.budget, read_law.then_some(budget), "{id} budget");
    if let Some(log) = run.get("attempt_log") {
        assert_eq!(digest(&log["snapshot_head"]), read.snapshot_head);
        assert_eq!(digest(&log["frame_digest"]), read.digest);
        assert_eq!(log.get("manifest_digest").map(digest), read.manifest);
        assert!(log.get("frame_hex").map(bytes).as_deref() == request.bytes());
        let logged_length = log.get("wire_length").map(Json::word);
        assert_eq!(logged_length, (request.bytes().is_none() || length as usize > data.len()).then_some(length));
    }

    match read.outcome {
        Outcome::FrameError(code) => {
            assert_eq!(reason, Some(code.code()), "{id}");
            assert_eq!(status, if matches!(code, Reason::Law | Reason::Size) { "frame-unsupported" } else { "frame-malformed" });
            assert!(expected["items"].list().is_empty());
            "frame error"
        }
        Outcome::ItemStop { ordinal, subject, reason } => {
            assert_eq!(status, "item-stop", "{id}");
            let [stop] = expected["items"].list() else { panic!("{id} byte stop must have one subject") };
            let manifest_pos = stop.get("ordinal").map_or_else(||
                frame["items"].list().iter().position(|v| v.string() == stop["item"].string()).unwrap(),
                |v| v.word() as usize);
            assert_eq!(ordinal, manifest_pos, "{id}");
            assert_eq!(subject, c.id(&stop["item"]), "{id}");
            assert_eq!(reason.code(), stop["reason"].string(), "{id}");
            assert_eq!(stop["outcome"].string(), if reason == Reason::Size { "unsupported" } else { "malformed" });
            assert_eq!(stop["cone"].string(), "unlisted");
            assert!(!stop["committed"].boolean());
            "item byte stop"
        }
        Outcome::Admission(admission) => {
            let (ids, m) = manifest_input(c, frame);
            assert_eq!(admission.items.iter().map(|r| r.id).collect::<Vec<_>>(), ids);
            let selections: Vec<_> = frame["selection"].list().iter().map(|s| {
                let pair = s.list();
                Identity { face: c.id(&pair[0]).face, root: c.id(&pair[1]).root }
            }).collect();
            assert_eq!(admission.selection, selections, "{id} selection");
            let snapshot: BTreeSet<_> = run["store"].list().iter().flat_map(|f|
                c.files[f.string()]["items"].list().iter().map(|x| c.id(x))).collect();
            let selection = admission.check_selection(|pair| snapshot.contains(pair));
            if status == "frame-refused" {
                assert_eq!(selection.unwrap_err().code(), reason.unwrap());
                return "selection refusal";
            }
            selection.unwrap();
            assert!(matches!(status, "committed" | "item-stop"), "{id}");
            for item in expected["items"].list() {
                assert!(!item["reason"].optional_str().is_some_and(item_fault), "{id} missed byte fault");
            }
            if status == "committed" {
                assert_eq!(next_head(&law_id(), &head, &m), digest(&expected["head_after"]), "{id}");
            }
            "admission continues"
        }
        Outcome::Probe { op, record } => {
            assert_eq!(status, "probe-answered", "{id}");
            assert_eq!(record.as_ref().err().map(|e| e.code()), reason.filter(|code| item_fault(code)), "{id}");
            if let Ok(probe) = record {
                let raw = encode_probe(&probe).unwrap();
                assert!(raw == data[45..], "{id}");
                let mut builder = Builder::new(c);
                let operands = builder.slots(&frame["probe"]["terms"]);
                let described = wen_kernel_b::syntax::Probe { nodes: builder.nodes, operands };
                assert_eq!(encode_probe(&described).unwrap(), raw);
                let op_name = match op {
                    wen_kernel_b::syntax::ProbeOp::Infer => "infer_closed",
                    wen_kernel_b::syntax::ProbeOp::Convert => "conv_closed",
                };
                assert_eq!(op_name, frame["op"].string());
                "probe continues"
            } else { "probe byte stop" }
        }
    }
}

#[test]
fn frames_and_run_setups() {
    let c = Corpus::load();
    let mut checked = BTreeSet::new();
    let mut counts = BTreeMap::new();
    let mut run_counts = BTreeMap::new();
    for (_, run) in c.kind("run") {
        let frame_id = run["frame"].string();
        let frame = &c.files[frame_id];
        let result = check_run(c, run, frame);
        *run_counts.entry((c.source[run["id"].string()].as_str(), result)).or_insert(0) += 1;
        if checked.insert(frame_id) {
            let data = bytes(&frame["frame_hex"]);
            let preimage = [FRAME_DOMAIN, data.as_slice()].concat();
            check_preimage(&preimage, &frame["frame_digest"]);
            if frame.get("manifest").is_some() { manifest_input(c, frame); }
            *counts.entry((c.source[frame_id].as_str(), result)).or_insert(0) += 1;
        }
    }
    assert_eq!(checked, c.kind("frame").map(|(id, _)| id).collect());
    println!("distinct frames by corpus and byte outcome: {counts:?}");
    println!("run setups by corpus and byte outcome: {run_counts:?}");
}

// The worked tables in §8.4 are an additional oracle independent of JSON.
// Expand their named faces and discriminator texts, reading the literal octets
// from the Markdown cells themselves.
#[test]
fn worked_preimages() {
    let c = Corpus::load();
    let spec = fs::read_to_string(spec_path()).unwrap();
    let section = spec.split_once("\n### 8.4 ").unwrap().1.split_once("\n### 8.5 ").unwrap().0;
    let mut tables = Vec::new();
    let mut current = Vec::new();
    for line in section.lines() {
        if !line.starts_with('|') {
            if !current.is_empty() { tables.push(std::mem::take(&mut current)); }
            continue;
        }
        let cell = line.split('|').nth(2).unwrap();
        let cell = if line.contains("D_LAW") { cell.split('（').next().unwrap() } else { cell };
        for token in cell.split('`').skip(1).step_by(2) {
            if token.split_whitespace().all(|s| s.len() == 2 && s.bytes().all(|b| b.is_ascii_hexdigit())) {
                current.extend(unhex(&token.replace(' ', "")));
            } else if token.starts_with("F_") {
                let id = match token { "F_数" => "nat", "F_观" => "obs", "F_同" => "eq", _ => panic!("{token}") };
                current.extend(identity(&c.files[id]).face);
            } else if token.starts_with("SHA-256(") {
                let text = token.split('"').nth(3).unwrap();
                current.extend(text_identifier(text));
            } else if token == "C1-LOGIC/Eq" {
                current.extend(text_identifier(token));
            } else {
                panic!("unrecognized worked-example field {token}");
            }
        }
    }
    assert_eq!(tables.len(), 7);
    assert_eq!(tables[0], law_preimage(1, 3, false));
    for (i, id) in ["nat", "one", "obs", "eq", "obs-refl"].iter().enumerate() {
        let mut builder = Builder::new(c);
        let item = builder.item(&c.files[*id]["description"]).unwrap();
        let segments = encode_item(&item).unwrap();
        assert_eq!(segments.public, tables[i+1], "{id} public");
        if *id == "obs-refl" { assert_eq!(segments.hidden, tables[6]); }
        else { assert_eq!(segments.hidden, 0u32.to_le_bytes()); }
    }
}

#[test]
fn length_limits_and_deep_shared_terms() {
    let c = Corpus::load();
    let limits = Corpus::limits(&c.files["oversize-hidden-run"]);
    let raised = Limits::new(u32::MAX, u32::MAX, u32::MAX, u32::MAX).unwrap();
    // This canonical hidden body is deeper than a thread stack can walk
    // recursively. Under a larger profile it must round-trip, even at zero fuel.
    let (p, h) = parts(&c.files["oversize-hidden"]);
    assert_eq!(decode_item(&p, &h, limits).unwrap_err(), Reason::Size);
    let item = decode_item(&p, &h, raised).unwrap();
    let encoded = encode_item(&item).unwrap();
    assert!(encoded.public == p && encoded.hidden == h);
    let (p, h) = parts(&c.files["oversize"]);
    assert_eq!(decode_item(&p, &h, raised).unwrap_err(), Reason::Trailing);

    // Its tree expansion is exponential in the wire length.
    use wen_kernel_b::syntax::{Level, Probe, ProbeOp, Term};
    let mut nodes = vec![Term::Sort(Level::Zero)];
    for i in 0..4096 { nodes.push(Term::App([i, i])); }
    let probe = Probe { nodes, operands: vec![4096] };
    let data = encode_probe(&probe).unwrap();
    assert_eq!(wen_kernel_b::item::decode_probe(&data, ProbeOp::Infer, limits).unwrap(), probe);
}

#[test]
fn truncated_counts_and_segment_boundaries() {
    let c = Corpus::load();
    let (p, h) = parts(&c.files["obs-refl"]);
    let limits = Limits::default();
    for cut in 0..p.len() {
        assert_eq!(decode_item(&p[..cut], &h, limits).unwrap_err(), Reason::Truncated);
    }
    for cut in 0..h.len() {
        assert_eq!(decode_item(&p, &h[..cut], limits).unwrap_err(), Reason::Truncated);
    }
    let count = u32::MAX.to_le_bytes();
    assert_eq!(decode_item(&p, &count, limits).unwrap_err(), Reason::Truncated);
    let oversized_for_vector_profile = vec![0; 65_537];
    let vector_limits = Corpus::limits(&c.files["oversize-hidden-run"]);
    assert_eq!(decode_item(&[], &oversized_for_vector_profile, vector_limits).unwrap_err(), Reason::Size);
    assert_eq!(decode_item(&[], &oversized_for_vector_profile, limits).unwrap_err(), Reason::Truncated);
}

#[test]
fn adjacent_frames_and_short_transport_prefix() {
    use std::io::Cursor;
    let c = Corpus::load();
    let limits = Limits::default();
    let head = empty_head(&law_id());
    let first = bytes(&c.files["infer-succ-frame"]["frame_hex"]);
    let second = bytes(&c.files["outer-complete-frame"]["frame_hex"]);
    let len = first.len() as u32;
    let mut bodies = first.clone();
    bodies.extend(&second);
    let prefix_only = wen_kernel_b::frame::inspect_frame(&bodies, len, head, limits);
    assert_eq!(prefix_only.digest, frame_digest(&first));
    assert!(matches!(prefix_only.outcome, Outcome::Probe { record: Ok(_), .. }));

    let mut stream = Cursor::new([len.to_le_bytes().as_slice(), &first,
        &(second.len() as u32).to_le_bytes(), &second, &[1, 0]].concat());
    for expected in [first, second] {
        let req = Request::read_from(&mut stream, limits).unwrap();
        assert_eq!(req.bytes(), Some(expected.as_slice()));
        assert_eq!(req.inspect(head).digest, frame_digest(&expected));
    }
    assert_eq!(Request::read_from(&mut stream, limits).err().unwrap().kind(), std::io::ErrorKind::UnexpectedEof);
}

#[test]
fn overlapping_structural_faults() {
    use wen_kernel_b::{frame::inspect_frame, item::decode_probe, syntax::ProbeOp};
    let c = Corpus::load();
    let limits = Limits::default();
    let mut data = bytes(&c.files["outer-complete-frame"]["frame_hex"]);
    assert_eq!(data.split_off(data.len() - 4), 0u32.to_le_bytes());
    data.extend(2u32.to_le_bytes());
    data.extend([0; 64]); // Complete first pair.
    data.extend([0; 32]); // Repeated face, missing root.
    let result = inspect_frame(&data, data.len() as u32, empty_head(&law_id()), limits);
    assert!(matches!(result.outcome, Outcome::FrameError(Reason::FrameSelection)));
    assert!(result.manifest.is_none());

    let wrong_arity = [0u32.to_le_bytes(), 2u32.to_le_bytes()].concat();
    assert_eq!(decode_probe(&wrong_arity, ProbeOp::Infer, limits).unwrap_err(), Reason::ProbeArity);

    let mut level = 1u32.to_le_bytes().to_vec();
    level.push(0); // Sort followed by a level that already needs depth 257.
    level.extend([1; 256]);
    assert_eq!(decode_probe(&level, ProbeOp::Infer, limits).unwrap_err(), Reason::LevelDepth);
}

#[path = "support/runs.rs"]
mod runs;

#[path = "support/journal.rs"]
mod journal;

#[path = "support/evidence.rs"]
mod evidence;

#[test]
fn declared_cross_vector_comparisons() {
    fn field<'a>(v: &'a Json, path: &str) -> &'a Json {
        path.split('.').fold(v,|j,k| &j[k])
    }
    let c = Corpus::load();
    for (name,v) in &c.files {
        let Some(comparisons) = v.get("compare") else { continue };
        for comparison in comparisons.list() {
            let other = &c.files[comparison["with_id"].string()];
            for (key,want) in [("equal",true),("different",false)] {
                for path in comparison[key].list() {
                    let path = path.string();
                    assert_eq!(field(v,path) == field(other,path),want,"{name} {path}");
                }
            }
        }
    }
}

#[test]
fn frame_writers_rebuild_the_structured_requests() {
    use wen_kernel_b::frame::{Operation,write_request};
    let c = Corpus::load();
    for (name,frame) in c.kind("frame") {
        let data = bytes(&frame["frame_hex"]);
        let law = frame.get("law_override").map_or_else(law_id,|v|
            hash(&law_preimage(v["number"].word(),v["revision"].word(),v["frozen"].boolean())));
        let budget = match &frame["budget"] { Json::Null => u64::MAX, v => v.num() };
        let mut encoded = if let Some(op) = evidence::operation(frame) {
            // The grammar of an envelope accepts arbitrary operand-record bytes.
            let raw = frame["probe"].get("raw_hex").map(bytes);
            let record = raw.as_deref().unwrap_or(&data[45..]);
            Operation::Probe { op,record }.encode(law,budget).unwrap()
        } else {
            let parts: Vec<_> = frame["items"].list().iter().map(|j| parts(&c.files[j.string()])).collect();
            let items: Vec<_> = parts.iter().map(|(p,h)| (p.as_slice(),h.as_slice())).collect();
            let selection: Vec<_> = frame["selection"].list().iter().map(|j| {
                let pair = j.list();
                Identity { face:c.id(&pair[0]).face, root:c.id(&pair[1]).root }
            }).collect();
            let result = Operation::Admit { items:&items, selection:&selection }.encode(law,budget);
            if items.is_empty() {
                assert_eq!(result,Err(Reason::FrameEmpty));
                continue;
            }
            result.unwrap()
        };
        if let Some(raw) = frame.get("raw") {
            for j in raw["splices"].list().iter().rev() {
                let splice = j.list();
                let pos = splice[0].word() as usize;
                encoded.splice(pos..pos + splice[1].word() as usize,bytes(&splice[2]));
            }
            assert!(encoded == bytes(&raw["frame_hex"]),"{name} splices");
        }
        assert!(encoded == data,"{name} frame");
        let mut wire = Vec::new();
        write_request(&mut wire,&encoded).unwrap();
        assert_eq!(&wire[..4],&(data.len() as u32).to_le_bytes());
        assert!(&wire[4..] == data);
    }
}
