//! Both passes start from native source. Only the ignored generator writes the table.
use daoli_wen_port::{
    corpus::wen_dir,
    migrate::{measure, Measurement},
    util::{parse_json, V},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    sync::OnceLock,
};

fn run() -> &'static Measurement {
    static FIRST: OnceLock<Measurement> = OnceLock::new();
    FIRST.get_or_init(|| measure(false).unwrap())
}
fn array(v: &V) -> &[V] {
    match v {
        V::Arr(a) => a,
        _ => panic!("expected array"),
    }
}
fn field<'a>(v: &'a V, key: &str) -> &'a str {
    v.get(key).unwrap().as_str().unwrap()
}
fn fixture(name: &str) -> String {
    fs::read_to_string(wen_dir().join("spec").join(name)).unwrap()
}
const TABLE: &str = "kernel_migration.json";

#[test]
#[ignore = "explicit regeneration of the step 2.2 measurement"]
fn generate_kernel_migration() {
    assert_eq!(std::env::var("WEN_PORT_WRITE_MIGRATION").as_deref(), Ok("1"));
    let m = run();
    eprintln!(
        "{}; max fuel {} at {}",
        m.admission_time.as_secs_f64(),
        m.max_fuel,
        m.max_fuel_item
    );
    fs::write(wen_dir().join("spec").join(TABLE), &m.json).unwrap();
}

#[test]
fn kernel_migration_matches_bytes() {
    assert!(
        run().json.as_bytes() == fixture(TABLE).as_bytes(),
        "migration table differs from native replay"
    );
}

#[test]
fn kernel_migration() {
    let ledger = parse_json(&fixture("kernel_migration_legacy.json")).unwrap();
    let table = parse_json(&run().json).unwrap();
    let rows = array(table.get("items").unwrap());
    let legacy = array(ledger.get("items").unwrap());
    assert_eq!(rows.len(), 1097);
    assert_eq!(rows.len(), legacy.len());
    let mut families = 0;
    for (row, old) in rows.iter().zip(legacy) {
        for k in ["law", "face", "root", "item_index"] {
            assert_eq!(row.get("old").unwrap().get(k), old.get(k));
        }
        let expected_admission = match array(old.get("names").unwrap())[1].as_str().unwrap() {
            "wall4_stratified_quote_witness" | "pillar_wall4_stratified_quote_witness" => {
                "alias_not_submitted"
            }
            _ => "accept",
        };
        assert_eq!(field(row, "admission"), expected_admission, "{old:?}");
        let comparison = row.get("comparison").unwrap();
        for k in [
            "kind",
            "universes",
            "statement",
            "visibility",
            "posit_set",
            "wall",
            "discriminator",
        ] {
            assert_eq!(field(comparison, k), "equal", "{old:?} {k}");
        }
        match field(old, "kind") {
            "inductive" => {
                families += 1;
                let ctors = array(comparison.get("constructors").unwrap());
                let names = array(row.get("manifest").unwrap().get("constructors").unwrap());
                assert_eq!(ctors.len(), names.len());
                for c in ctors {
                    assert_eq!(field(c, "type"), "equal", "{old:?}");
                    assert_eq!(field(c, "iota"), "equal", "{old:?}");
                }
                assert_eq!(field(comparison, "recursor"), "equal", "{old:?}");
            }
            "posit" => assert_eq!(field(comparison, "label"), "equal"),
            _ => {
                let expected = if array(old.get("names").unwrap())[1].as_str()
                    == Some("wall4_stratified_quote_witness")
                {
                    "omitted_forwarding_proof"
                } else {
                    "equal"
                };
                assert_eq!(field(comparison, "body"), expected, "{old:?}");
            }
        }
    }
    assert_eq!(families, 66);
}

#[test]
fn distinct_faces_except_exactly_the_reviewed_pairs() {
    let table = parse_json(&run().json).unwrap();
    let reviewed = parse_json(&fixture("kernel_migration_identified.json")).unwrap();
    let mut by_face: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for row in array(table.get("items").unwrap()) {
        let new = row.get("new").unwrap();
        let m = row.get("manifest").unwrap();
        let index = row
            .get("old")
            .unwrap()
            .get("item_index")
            .unwrap()
            .as_u64()
            .unwrap();
        by_face
            .entry(field(new, "face").into())
            .or_default()
            .insert(format!("{}[{index}]", field(m, "unit")));
    }
    let actual: BTreeSet<_> = by_face.into_values().filter(|set| set.len() > 1).collect();
    let mut expected = BTreeSet::new();
    for r in array(reviewed.get("pairs").unwrap()) {
        let unit = field(r, "unit");
        let pair = ["carrier", "alias"].map(|k| {
            let index = r.get(k).unwrap().get("item_index").unwrap().as_u64().unwrap();
            format!("{unit}[{index}]")
        });
        if field(&reviewed, "reviewed_law") == daoli_wen_kernel::law::LAW.id().hex() {
            let live = array(table.get("identified").unwrap())
                .iter()
                .find(|v| field(v, "carrier") == pair[0])
                .unwrap();
            assert_eq!(field(live, "face"), field(r, "shared_face"));
        }
        assert!(expected.insert(BTreeSet::from(pair)));
    }
    assert_eq!(actual, expected);
    assert_eq!(actual.len(), 2);
    assert!(array(table.get("collisions").unwrap()).is_empty());
    assert_eq!(field(&table, "status"), "complete");
}

#[test]
fn replay_in_a_different_dependency_order() {
    let other = measure(true).unwrap();
    assert_ne!(run().order, other.order);
    assert!(
        run().json == other.json,
        "old-keyed results changed on independent replay"
    );
}

#[test]
fn every_native_shape_member_keeps_its_face_and_constructor_names() {
    let table = parse_json(&run().json).unwrap();
    let ledger = parse_json(&fixture("family_shape_inventory.json")).unwrap();
    let families: BTreeMap<_, _> = array(table.get("items").unwrap())
        .iter()
        .filter_map(|r| {
            let manifest = r.get("manifest")?;
            manifest.get("constructors")?;
            Some((
                format!(
                    "{}[{}]",
                    field(manifest, "unit"),
                    r.get("old")?.get("item_index")?.as_u64()?
                ),
                r,
            ))
        })
        .collect();
    let mut count = 0;
    let mut boolean = false;
    for group in array(ledger.get("groups").unwrap()) {
        let mut faces = BTreeSet::new();
        for member in array(group.get("members").unwrap()) {
            if field(member, "library") != "native" {
                continue;
            }
            let row = families[field(member, "location")];
            let manifest = row.get("manifest").unwrap();
            assert_eq!(member.get("names"), manifest.get("names"));
            assert_eq!(member.get("constructors"), manifest.get("constructors"));
            assert!(faces.insert(field(row.get("new").unwrap(), "face")));
            count += 1;
            if array(manifest.get("names").unwrap())[0].as_str() == Some("然否") {
                // Different namespaces can reuse 然否. Only the trunk declaration was migrated.
                assert_eq!(field(group, "order"), "order_differs");
                assert_eq!(
                    array(array(manifest.get("constructors").unwrap()).first().unwrap())[1].as_str(),
                    Some("Bool.true")
                );
                assert!(array(group.get("members").unwrap())
                    .iter()
                    .any(|m| array(m.get("names").unwrap())[0].as_str() == Some("DBool")
                        && array(array(m.get("constructors").unwrap()).first().unwrap())[0].as_str()
                            == Some("DBool.bfalse")));
                boolean = true;
            }
        }
    }
    let notes = field(&table, "notes");
    for term in ["8.18", "8.19", "DBool", "prelude", ".wen4", "deferred"] {
        assert!(notes.contains(term), "{term}");
    }
    assert!(boolean);
    assert_eq!(count, families.len());
}

#[test]
fn the_two_aliases_export_only_the_carriers_and_admit_the_master() {
    let doc = parse_json(&run().json).unwrap();
    assert_eq!(field(&doc, "status"), "complete");
    let records = run().admitted_library().unwrap();
    assert_eq!(records.len(), 1095);
    let rows = array(doc.get("items").unwrap());
    let row = |unit: &str, i: u64| {
        rows.iter()
            .find(|r| {
                field(r.get("manifest").unwrap(), "unit") == unit
                    && r.get("old").unwrap().get("item_index").unwrap().as_u64() == Some(i)
            })
            .unwrap()
    };
    for (unit, carrier_i, alias_i) in [("C2-OPEN", 1, 2), ("F03-S7", 7, 8)] {
        let carrier = row(unit, carrier_i);
        let alias = row(unit, alias_i);
        assert_eq!(field(carrier, "outcome"), "identified_carrier");
        assert_eq!(field(alias, "outcome"), "identified_alias");
        assert_eq!(field(carrier, "admission"), "accept");
        assert_eq!(field(alias, "admission"), "alias_not_submitted");
        assert_eq!(carrier.get("new"), alias.get("new"));
        for r in [alias, carrier] {
            assert_eq!(
                field(r.get("manifest").unwrap(), "carrier"),
                format!("{unit}[{carrier_i}]")
            );
        }
        assert!(!records
            .iter()
            .any(|r| r.unit == unit && r.index == alias_i as usize));
    }
    let alias = row("C2-OPEN", 2);
    assert_ne!(
        field(alias, "unsubmitted_candidate_root"),
        field(alias.get("new").unwrap(), "root")
    );
    assert_eq!(
        field(alias.get("comparison").unwrap(), "body"),
        "omitted_forwarding_proof"
    );
    let master = row("F03-S7", 39);
    assert_eq!(field(master, "admission"), "accept");
    assert_eq!(field(master, "outcome"), "equal");
    let via = array(
        master
            .get("through_reviewed_alias")
            .expect("master alias dependencies"),
    );
    assert_eq!(via.len(), 2);
    assert_eq!(
        via.iter().map(|v| v.as_str().unwrap()).collect::<BTreeSet<_>>(),
        BTreeSet::from(["C2-OPEN[2] → C2-OPEN[1]", "F03-S7[8] → F03-S7[7]"])
    );
    assert!(alias.get("through_reviewed_alias").is_none());
    assert!(records.iter().any(|r| r.unit == "F03-S7" && r.index == 39));
    let notes = field(&doc, "notes");
    for term in [
        "四壁分层证",
        "述",
        "stratum 2",
        "5.1",
        "全脊总契",
        "柱四壁分层证",
        "柱展隙",
    ] {
        assert!(notes.contains(term));
    }
}

#[test]
fn reading_describes_the_two_iota_witnesses() {
    let table = parse_json(&run().json).unwrap();
    let reading = field(&table, "reading");
    for term in [
        "wen-li conversion",
        "fresh minor",
        "one kernel ι step",
        "syntactically",
    ] {
        assert!(reading.contains(term), "{term}");
    }
}

#[test]
fn closed_cert_bytes_match_the_eight_independent_contract_vectors() {
    let dir = wen_dir().join("tests/kernel0/closed_cert");
    let historical = fs::read_to_string(dir.join("law-1r2-history.jsonl")).unwrap();
    let mut vectors: Vec<V> = historical.lines().map(|l| parse_json(l).unwrap()).collect();
    let manifest = parse_json(&fs::read_to_string(dir.join("manifest.json")).unwrap()).unwrap();
    let ids: BTreeSet<_> = array(manifest.get("items").unwrap())
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    for id in &ids {
        vectors.push(parse_json(&fs::read_to_string(dir.join(format!("{id}.json"))).unwrap()).unwrap());
    }
    let table = parse_json(&run().json).unwrap();
    let rows = array(table.get("items").unwrap());
    let prefix = format!(
        "{}{}",
        hex(daoli_wen_kernel::law::D_FACE),
        daoli_wen_kernel::law::LAW.id().hex()
    );
    let mut checked = BTreeSet::new();
    for v in vectors.iter().filter(|v| {
        ids.contains(field(v, "id")) && field(v.get("face").unwrap(), "preimage_hex").starts_with(&prefix)
    }) {
        let name = field(v, "name");
        let row = rows
            .iter()
            .find(|r| array(r.get("manifest").unwrap().get("names").unwrap())[0].as_str() == Some(name))
            .unwrap();
        let m = row.get("manifest").unwrap();
        let index = row
            .get("old")
            .unwrap()
            .get("item_index")
            .unwrap()
            .as_u64()
            .unwrap() as usize;
        let (public, hidden) = run().candidate(field(m, "unit"), index).unwrap();
        assert_eq!(hex(public), field(v, "public_hex"), "{name}");
        assert_eq!(hex(hidden), field(v, "hidden_hex"), "{name}");
        let new = row.get("new").unwrap();
        for k in ["face", "root"] {
            assert_eq!(field(new, k), field(v.get(k).unwrap(), "digest_hex"), "{name}");
        }
        checked.insert(name);
    }
    assert_eq!(checked.len(), 8);
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn pinned_texts_cover_exactly_the_original_discriminators_and_posits() {
    let pins = parse_json(&fixture("kernel_migration_texts.json")).unwrap();
    let texts = pins.get("texts").unwrap().as_obj().unwrap();
    let table = parse_json(&fixture(TABLE)).unwrap();
    let mut seen = BTreeSet::new();
    for row in array(table.get("items").unwrap()) {
        let new = row.get("new").unwrap();
        let Some(digest) = new.get("discriminator").or_else(|| new.get("identifier")) else {
            continue;
        };
        let old = row.get("old").unwrap();
        let key = format!(
            "{}[{}]",
            field(old, "face"),
            old.get("item_index").unwrap().as_u64().unwrap()
        );
        let text = texts[&key].as_str().unwrap();
        let manifest = row.get("manifest").unwrap();
        let original = format!(
            "{}/{}",
            field(manifest, "unit"),
            array(manifest.get("names").unwrap())[1].as_str().unwrap()
        );
        assert_eq!(text, original);
        assert_eq!(
            daoli_wen_kernel::law::disc_from_text(text).hex(),
            digest.as_str().unwrap()
        );
        assert!(seen.insert(key));
    }
    assert_eq!(seen.len(), 69);
    assert!(seen.iter().eq(texts.keys()));
}

#[test]
fn persistent_identifiers_are_recorded_for_future_source_manifests() {
    use daoli_wen_kernel::law::disc_from_text;
    let ledger = parse_json(&fixture("kernel_migration_legacy.json")).unwrap();
    let table = parse_json(&run().json).unwrap();
    let mut posits = 0;
    for (old, row) in array(ledger.get("items").unwrap())
        .iter()
        .zip(array(table.get("items").unwrap()))
    {
        let key = match field(old, "kind") {
            "posit" => {
                posits += 1;
                "identifier"
            }
            "opaque-def" | "inductive" => "discriminator",
            _ => continue,
        };
        let en = array(old.get("names").unwrap())[1].as_str().unwrap();
        let origin = format!("{}/{}", field(old, "unit"), en);
        let new = row.get("new").unwrap();
        assert_eq!(field(new, &format!("{key}_text")), origin);
        assert_eq!(field(new, key), disc_from_text(&origin).hex());
    }
    assert_eq!(posits, 2);
}

#[test]
fn bilingual_name_lookup_selects_the_root_in_the_exported_library() {
    use daoli_wen_kernel::{Environment, Fuel};
    let m = run();
    let mut env = Environment::new();
    for record in m.admitted_library().unwrap() {
        let v = env.admit(&record.public, &record.hidden, &mut Fuel::new(u64::MAX));
        assert!(
            v.result.is_ok(),
            "{}[{}]: {:?}",
            record.unit,
            record.index,
            v.result
        );
    }
    assert_eq!(env.len(), 1095);
    for names in [
        [
            "四壁分层证",
            "wall4_stratified_quote_witness",
            "展隙",
            "lawvere_gap_unsaid",
        ],
        [
            "柱四壁分层证",
            "pillar_wall4_stratified_quote_witness",
            "柱展隙",
            "pillar_lawvere_gap_unsaid",
        ],
    ] {
        let (face, root) = m.resolve_item_name(names[0]).unwrap();
        for name in names {
            assert_eq!(m.resolve_item_name(name), Some((face, root)));
        }
        assert_eq!(env.roots(&face), Some(vec![root]));
    }
    let (face, root) = m.resolve_item_name("全脊总契").unwrap();
    assert_eq!(env.roots(&face), Some(vec![root]));
}
