//! Focused integration tests over `daoli_wen_native_wasm::invoke_bytes`
//! covering the General `.gwen` elegance upgrade (implicits, imports,
//! G2 implicit-drift detection, and `daoli-wen-dong` recheck on `elegant_showcase.gwen`).

use daoli_wen_native_wasm::json::{parse_json, JsonVal, JsonWriter};
use daoli_wen_native_wasm::{
    invoke_bytes, OP_COMPARE_BUNDLES, OP_COMPILE_GENERAL, OP_DONG_ASK_RECHECK,
};

const ELEGANT_SHOWCASE: &str = include_str!("../../../examples/general/elegant_showcase.gwen");

fn parse_resp(bytes: &[u8]) -> (String, JsonVal) {
    let text = String::from_utf8(bytes.to_vec()).expect("valid utf-8 JSON response");
    let val = parse_json(bytes).unwrap_or_else(|e| panic!("invalid JSON ({e}): {text}"));
    (text, val)
}

#[test]
fn op_compile_general_elegant_showcase_exposes_implicits_and_imports() {
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "source");
    req.push_str(ELEGANT_SHOWCASE);
    req.push_raw("}");

    let (text, val) = parse_resp(&invoke_bytes(OP_COMPILE_GENERAL, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert!(
        text.contains("\"active_implicits\""),
        "expected active_implicits key in response: {text}"
    );
    assert!(
        text.contains("\"imported_chapters\""),
        "expected imported_chapters key in response: {text}"
    );
    assert!(
        text.contains("通用记法"),
        "expected 通用记法 import in response: {text}"
    );
    let imports = val
        .get("imported_chapters")
        .and_then(JsonVal::as_arr)
        .expect("imported_chapters array");
    assert!(
        imports.iter().any(|v| v.as_str() == Some("通用记法")),
        "expected 通用记法 in imported_chapters: {imports:?}"
    );
    let implicits = val
        .get("active_implicits")
        .expect("active_implicits field");
    match implicits {
        JsonVal::Obj(entries) => assert!(!entries.is_empty(), "active_implicits must be non-empty"),
        JsonVal::Arr(entries) => assert!(!entries.is_empty(), "active_implicits must be non-empty"),
        other => panic!("unexpected active_implicits JSON shape: {other:?}"),
    }
}

#[test]
fn op_compare_bundles_detects_implicit_mask_drift() {
    let draft_a = r#"
篇 DRIFT-IMP 「偏」 「DriftImp」。
定义 idfn {A : Type 0} (x : A) : A := x。
"#;
    let draft_b = r#"
篇 DRIFT-IMP 「偏」 「DriftImp」。
定义 idfn (A : Type 0) (x : A) : A := x。
"#;
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "source_a");
    req.push_str(draft_a);
    req.push_key(&mut first, "source_b");
    req.push_str(draft_b);
    req.push_raw("}");

    let (text, val) = parse_resp(&invoke_bytes(OP_COMPARE_BUNDLES, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert_eq!(
        val.get("kernel_identical_but_surface_divergent"),
        Some(&JsonVal::Bool(true)),
        "expected G2 surface divergence on implicit mask drift: {text}"
    );
    let diffs = val
        .get("implicit_diffs")
        .and_then(JsonVal::as_arr)
        .expect("implicit_diffs array");
    assert!(!diffs.is_empty(), "expected non-empty implicit_diffs: {text}");

    let sha_a = val
        .get("surface_conventions_sha256_a")
        .and_then(JsonVal::as_str)
        .expect("surface_conventions_sha256_a");
    let sha_b = val
        .get("surface_conventions_sha256_b")
        .and_then(JsonVal::as_str)
        .expect("surface_conventions_sha256_b");
    assert_ne!(
        sha_a, sha_b,
        "surface_conventions_sha256 must differ for implicit mask drift: {text}"
    );
}

#[test]
fn op_dong_ask_recheck_elegant_showcase_split_passes_bad() {
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "gwen_source");
    req.push_str(ELEGANT_SHOWCASE);
    req.push_key(&mut first, "chapter_index");
    req.push_u64(0);
    req.push_key(&mut first, "item_name");
    req.push_str("分裂纵险轨");
    req.push_raw("}");

    let (text, val) = parse_resp(&invoke_bytes(OP_DONG_ASK_RECHECK, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert_eq!(
        val.get("recheck_ok"),
        Some(&JsonVal::Bool(true)),
        "response: {text}"
    );
    assert_eq!(
        val.get("source_kind").and_then(JsonVal::as_str),
        Some("gwen"),
        "response: {text}"
    );
    assert_eq!(
        val.get("item").and_then(|i| i.get("name_zh")).and_then(JsonVal::as_str),
        Some("分裂纵险轨"),
        "response: {text}"
    );
    let checked = val
        .get("checked")
        .and_then(JsonVal::as_arr)
        .expect("checked array");
    assert!(!checked.is_empty(), "expected non-empty rechecked items: {text}");
}

#[test]
fn op_dong_ask_recheck_reads_a_text_that_imports_from_the_library() {
    let mut req = JsonWriter::new();
    let mut first = true;
    req.push_raw("{");
    req.push_key(&mut first, "gwen_source");
    req.push_str(include_str!("../../../examples/general/finite_log_readable.gwen"));
    req.push_key(&mut first, "item_name");
    req.push_str("分裂纵险轨");
    req.push_raw("}");
    let (text, val) = parse_resp(&invoke_bytes(OP_DONG_ASK_RECHECK, &req.out));
    assert_eq!(val.get("ok"), Some(&JsonVal::Bool(true)), "response: {text}");
    assert_eq!(val.get("recheck_ok"), Some(&JsonVal::Bool(true)), "response: {text}");
}
