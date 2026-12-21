//! Regenerate with WEN_PORT_WRITE_SHAPES=1 and the ignored generator.
//! The read-only gate recomputes both documents from source.
use daoli_wen_port::corpus::wen_dir;
use daoli_wen_port::util::{parse_json, V};
use std::fs;

const FILES: [&str; 2] = ["family_shape_inventory.json", "kernel_migration_legacy.json"];

#[test]
#[ignore = "explicit rewrite of both migration fixtures"]
fn generate_shape_inventory() {
    assert_eq!(std::env::var("WEN_PORT_WRITE_SHAPES").as_deref(), Ok("1"));
    for (name, contents) in FILES.iter().zip(daoli_wen_port::shapes::measure()) {
        fs::write(wen_dir().join("spec").join(name), contents).unwrap();
    }
}

#[test]
#[ignore = "elaborates the corpus and replays every native unit"]
fn shape_inventory_matches_sources() {
    for (name, contents) in FILES.iter().zip(daoli_wen_port::shapes::measure()) {
        let recorded = fs::read(wen_dir().join("spec").join(name)).unwrap();
        assert!(recorded == contents.as_bytes(), "{name} differs from the sources");
    }
}

fn array(v: &V) -> &[V] {
    match v {
        V::Arr(xs) => xs,
        _ => panic!("expected array"),
    }
}

#[test]
fn boolean_order_and_ternary_collision_are_visible() {
    let contents = fs::read_to_string(wen_dir().join("spec").join(FILES[0])).unwrap();
    let doc = parse_json(&contents).unwrap();
    let groups = array(doc.get("groups").unwrap());
    let group_for = |name| {
        groups
            .iter()
            .find(|g| {
                array(g.get("members").unwrap())
                    .iter()
                    .any(|m| array(m.get("names").unwrap()).iter().any(|n| n.as_str() == Some(name)))
            })
            .unwrap()
    };
    assert_eq!(group_for("Bool"), group_for("DBool"));
    assert_eq!(group_for("Bool").get("order").unwrap().as_str(), Some("order_differs"));
    assert_eq!(group_for("Lv3"), group_for("Fin3"));
    assert_eq!(group_for("Fin3"), group_for("CoverSite"));
}

#[test]
fn named_logic_constructors_match_across_libraries() {
    let contents = fs::read_to_string(wen_dir().join("spec").join(FILES[0])).unwrap();
    let doc = parse_json(&contents).unwrap();
    for name in ["DNat", "DOr", "DAnd", "DEq", "DTrue"] {
        let group = array(doc.get("groups").unwrap())
            .iter()
            .find(|g| {
                array(g.get("members").unwrap())
                    .iter()
                    .any(|m| array(m.get("names").unwrap()).iter().any(|n| n.as_str() == Some(name)))
            })
            .unwrap();
        // Only the traditional pair has a reviewed constructor dictionary.
        if array(group.get("members").unwrap()).len() == 2 {
            assert_eq!(group.get("order").unwrap().as_str(), Some("same"), "{name}");
        }
    }
}
