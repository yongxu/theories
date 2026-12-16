//! Every item vector of `wen/spec/kernel_vectors/<law dir>/` and of
//! `wen/tests/kernel0/closed_cert/`, read from the files: its byte-level verdict,
//! its re-encoding, its face and root, its direct edges; and the law vector.

mod common;

use std::collections::BTreeSet;

use common::{hex, read_json, unhex, Builder, Vectors};
use daoli_wen_kernel::law::{self, LAW};
use daoli_wen_kernel::{decode, Limits, Outcome, Reason};

/// Reasons a verdict row can give that are decided by the bytes of the item alone.
fn byte_level(reason: &str) -> bool {
    reason.starts_with("malformed.") && reason != "malformed.manifest-duplicate"
}

/// A pinned checker's length limits for the two parts (README §2.4 `limits`).
fn pinned_limits(limits: (usize, usize)) -> Limits {
    Limits {
        max_public: limits.0,
        max_hidden: limits.1,
    }
}

#[test]
fn law_constant_matches_law_json() {
    let meta = read_json(&common::law_dir().join("LAW.json"));
    assert_eq!(meta.at("number").u64(), LAW.number as u64);
    assert_eq!(meta.at("revision").u64(), LAW.revision as u64);
    assert_eq!(meta.at("frozen"), &common::Json::Bool(LAW.frozen));
}

#[test]
fn law_vector() {
    let v = Vectors::load();
    let laws = v.of_kind("law");
    assert_eq!(laws.len(), 1);
    let (_, law) = laws[0];
    assert_eq!(hex(&LAW.preimage()), law.at("preimage_hex").str());
    assert_eq!(LAW.preimage().len(), 20);
    assert_eq!(LAW.id().hex(), law.at("digest_hex").str());
}

#[derive(Default, Debug)]
struct Tally {
    decoded: usize,
    refused_as_file_says: usize,
    reasons: BTreeSet<String>,
    from_description: usize,
    edges_checked: usize,
}

#[test]
fn every_item_vector() {
    let v = Vectors::load();
    let verdicts = v.item_verdicts();
    let face_of = |id: &str| v.face_of(id);
    let mut tally = Tally::default();
    let items = v.of_kind("item");
    assert!(!items.is_empty());
    for (id, vec) in &items {
        let (public, hidden) = v.parts(id);
        // Face and root are defined for any bytes (§8.3.6).
        let face = law::face(&v.law_id, &public);
        let root = law::root(&face, &hidden);
        let fp = vec.at("face");
        let rp = vec.at("root");
        let mut face_pre = law::D_FACE.to_vec();
        face_pre.extend_from_slice(&v.law_id.0);
        face_pre.extend_from_slice(&public);
        assert_eq!(hex(&face_pre), fp.at("preimage_hex").str(), "{id}: face preimage");
        assert_eq!(face.hex(), fp.at("digest_hex").str(), "{id}: face");
        let mut root_pre = law::D_ROOT.to_vec();
        root_pre.extend_from_slice(&face.0);
        root_pre.extend_from_slice(&hidden);
        assert_eq!(hex(&root_pre), rp.at("preimage_hex").str(), "{id}: root preimage");
        assert_eq!(root.hex(), rp.at("digest_hex").str(), "{id}: root");

        let rows = verdicts
            .get(id.as_str())
            .unwrap_or_else(|| panic!("{id}: no run gives it a verdict"));
        let malformed: BTreeSet<&str> = rows
            .iter()
            .filter_map(|(_, r, _)| r.as_deref())
            .filter(|r| byte_level(r))
            .collect();
        let size: Vec<(usize, usize)> = rows
            .iter()
            .filter(|(_, r, _)| r.as_deref() == Some("unsupported.size"))
            .map(|(_, _, c)| c.expect("unsupported.size is pinned to a checker"))
            .collect();
        assert!(malformed.len() <= 1, "{id}: rows disagree {rows:?}");

        let result = if let Some(limits) = size.first() {
            assert_eq!(rows.len(), 1, "{id}: {rows:?}");
            decode(&public, &hidden, &pinned_limits(*limits))
        } else {
            decode(&public, &hidden, &Limits::DEFAULT)
        };

        let expected: Option<&str> = malformed
            .iter()
            .next()
            .copied()
            .or(size.first().map(|_| "unsupported.size"));
        match (expected, &result) {
            (Some(code), Err(r)) => {
                assert_eq!(r.code(), code, "{id}");
                assert_eq!(
                    r.outcome(),
                    if code.starts_with("malformed") {
                        Outcome::Malformed
                    } else {
                        Outcome::Unsupported
                    }
                );
                tally.refused_as_file_says += 1;
                tally.reasons.insert(code.to_string());
            }
            (Some(code), Ok(_)) => panic!("{id}: decoded, the file says {code}"),
            (None, Err(r)) => panic!("{id}: {r}, the file says {rows:?}"),
            (None, Ok(item)) => {
                tally.decoded += 1;
                let (p2, h2) = item.encode().unwrap_or_else(|r| panic!("{id}: re-encode: {r}"));
                assert_eq!(hex(&p2), hex(&public), "{id}: public re-encoding");
                assert_eq!(hex(&h2), hex(&hidden), "{id}: hidden re-encoding");
                if let Some(edges) = vec.get("edges") {
                    let want: BTreeSet<_> = edges.arr().iter().map(|e| v.face_of(e.str())).collect();
                    assert_eq!(item.referenced_faces(), want, "{id}: direct edges");
                    tally.edges_checked += 1;
                }
                if let Some(d) = vec.get("description") {
                    let declared: Vec<_> = d
                        .at("posits_declared")
                        .arr()
                        .iter()
                        .map(|p| v.face_of(p.str()))
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    assert_eq!(item.posits, declared, "{id}: written posit set");
                }
            }
        }

        // The structured description, built and encoded here, gives the same bytes;
        // when the bytes are malformed, the encoder refuses with the same reason.
        if let (Some(d), None) = (vec.get("description"), vec.get("raw")) {
            let built = Builder {
                terms: Default::default(),
                face: &face_of,
                shared: None,
            }
            .item(d);
            match (built.encode(), expected) {
                (Ok((p, h)), None) => {
                    assert_eq!(hex(&p), hex(&public), "{id}: built public");
                    assert_eq!(hex(&h), hex(&hidden), "{id}: built hidden");
                }
                (Err(r), Some(code)) => assert_eq!(r.code(), code, "{id}: built"),
                (got, want) => panic!("{id}: built {got:?}, the file says {want:?}"),
            }
            if let Some(sd) = vec.get("shared_description") {
                let built = Builder {
                    terms: Default::default(),
                    face: &face_of,
                    shared: Some(vec.at("shared")),
                }
                .item(sd);
                let (p, h) = built.encode().expect("shared description encodes");
                assert_eq!((hex(&p), hex(&h)), (hex(&public), hex(&hidden)), "{id}: shared");
            }
            tally.from_description += 1;
        }
    }
    let raw = items.iter().filter(|(_, x)| x.get("raw").is_some()).count();
    eprintln!(
        "items: {} ({} raw); decoded and re-encoded {}; refused as the file says {}; \
         built from descriptions {}; edges checked {}; reasons {:?}",
        items.len(),
        raw,
        tally.decoded,
        tally.refused_as_file_says,
        tally.from_description,
        tally.edges_checked,
        tally.reasons
    );
    assert_eq!(tally.decoded + tally.refused_as_file_says, items.len());
}

#[test]
fn closed_cert_items_are_all_read() {
    // The nine item files of the closed-certificate corpus are among the vectors.
    let v = Vectors::load();
    let mut n = 0;
    for e in std::fs::read_dir(common::cert_dir()).unwrap() {
        let p = e.unwrap().path();
        if p.extension().is_some_and(|x| x == "json") {
            let j = read_json(&p);
            if j.at("kind").str() == "item" {
                n += 1;
                let id = j.at("id").str();
                let (public, hidden) = v.parts(id);
                let item = decode(&public, &hidden, &Limits::DEFAULT).expect(id);
                assert_eq!(item.encode().unwrap(), (public, hidden));
            }
        }
    }
    assert_eq!(n, 9);
}

#[test]
fn readings_marked_spec_question() {
    // The places marked "SPEC?" in the codec, exercised on mutations of the
    // posit vector `obs` (kind 02, universes, label, identifier, …).
    let v = Vectors::load();
    let (p, h) = v.parts("obs");
    let ok = decode(&p, &h, &Limits::DEFAULT).unwrap();
    assert!(matches!(ok.kind, daoli_wen_kernel::ItemKind::Posit { .. }));
    let mut bad_kind = p.clone();
    bad_kind[0] = 0x03;
    assert_eq!(decode(&bad_kind, &h, &Limits::DEFAULT), Err(Reason::Tag));
    for label in [0x00, 0x04, 0x08, 0x10] {
        let mut bad_label = p.clone();
        bad_label[5] = label;
        assert_eq!(decode(&bad_label, &h, &Limits::DEFAULT), Err(Reason::Tag));
    }
    // The signature slot is the last u32: point it past the node table.
    let mut far = p.clone();
    let n = far.len();
    far[n - 4..].copy_from_slice(&7u32.to_le_bytes());
    assert_eq!(decode(&far, &h, &Limits::DEFAULT), Err(Reason::Noncanonical));
    // A posit's hidden part with one (unreachable) node.
    let hidden_node = unhex("010000000000");
    assert_eq!(decode(&p, &hidden_node, &Limits::DEFAULT), Err(Reason::Noncanonical));
}

#[test]
fn size_limit_comes_before_decoding() {
    // A part over the limit is not decoded, whatever it holds (rule 8.20 item 3).
    let garbage = unhex("ff");
    let tight = Limits {
        max_public: 0,
        max_hidden: 0,
    };
    assert_eq!(decode(&garbage, &[], &tight).unwrap_err(), Reason::Size);
}
