//! The naming rule of the combined export: English halves, a content-addressed
//! fallback for a missing or unusable half, a content-addressed suffix on a
//! collision, and `WenCone.<theorem>` namespaces.

use daoli_wen_referee::{
    cone_namespace, english_symbol_names, synthetic_item_name, EnglishItem, CONE_NAMESPACE,
};
use daoli_wen_ti::{FaceId, ItemIdx};

fn face(b: u8) -> FaceId {
    FaceId([b; 32])
}

fn item<'a>(f: u8, i: u16, name: &'a str, ctors: &[&'a str]) -> EnglishItem<'a> {
    EnglishItem { face: face(f), item: ItemIdx(i), name, ctors: ctors.to_vec() }
}

#[test]
fn english_halves_fallbacks_and_collisions() {
    let names = english_symbol_names([
        item(1, 0, "agree_refutes_closed_cert", &[]),
        item(1, 1, "", &[]),
        item(1, 2, "x0", &[]),
        item(1, 3, "lfp-ind", &["Lv3.low", "Lv3.rec", "Lv3.low"]),
        item(2, 0, "agree_refutes_closed_cert", &[]),
    ]);
    assert_eq!(names.item(face(1), ItemIdx(0)), Some("agree_refutes_closed_cert"));
    // No English half, or one that is not a usable identifier: content-addressed.
    assert_eq!(names.item(face(1), ItemIdx(1)), Some(synthetic_item_name(face(1), ItemIdx(1)).as_str()));
    assert_eq!(names.item(face(1), ItemIdx(2)), Some(synthetic_item_name(face(1), ItemIdx(2)).as_str()));
    assert_eq!(names.item(face(1), ItemIdx(3)), Some("lfp_ind"));
    assert_eq!(names.ctor(face(1), ItemIdx(3), 0), Some("low"));
    assert_eq!(names.ctor(face(1), ItemIdx(3), 1), Some("ctor_rec"));
    assert_eq!(names.ctor(face(1), ItemIdx(3), 2), Some("c2"));
    // A collision keeps the first and suffixes the later one with its own content address,
    // not with a position in the corpus.
    let later = format!("agree_refutes_closed_cert_{}", synthetic_item_name(face(2), ItemIdx(0)));
    assert_eq!(names.item(face(2), ItemIdx(0)), Some(later.as_str()));
    assert_eq!(CONE_NAMESPACE, "WenCone");
    assert_eq!(cone_namespace("agree_refutes_closed_cert"), "WenCone.agree_refutes_closed_cert");
}
