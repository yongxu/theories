//! The bracketless surface `立喻曰` can declare a bridge into a type with no inhabitant:
//! a `立型曰` whose only constructor is recursive. Under pure 理 that bridge is a posit, and
//! the kernel refuses it at admission (`E-POSIT-UNDER-LI`), before any theorem or export.
//! The same bridge under 隶验 stays a posit under the 验 wall and is admitted; a bridge into
//! an inhabited type is admitted under 理 as before.

use daoli_wen4_elab::elaborate_wen4_module;

const ENDLESS: &str = "立型曰无尽流：或曰续流，入后属无尽流。\n";

#[test]
fn surface_bridge_into_uninhabited_type_is_refused_under_li() {
    let src = format!("{ENDLESS}立喻曰坠喻，自自然数至无尽流。\n");
    let err = elaborate_wen4_module(&src).unwrap_err();
    assert_eq!(err.code, "E-POSIT-UNDER-LI", "{err}");
    assert!(err.detail.contains("PositUnderLi"), "{err}");

    // Written explicitly as 隶理, the same refusal.
    let src = format!("{ENDLESS}立喻曰坠喻，自自然数至无尽流，隶理。\n");
    assert_eq!(elaborate_wen4_module(&src).unwrap_err().code, "E-POSIT-UNDER-LI");
}

#[test]
fn surface_bridge_into_uninhabited_type_is_admitted_under_yan() {
    let src = format!("{ENDLESS}立喻曰坠喻，自自然数至无尽流，隶验。\n");
    let report = elaborate_wen4_module(&src).unwrap();
    assert!(report.module_taint.has_s2);
}

#[test]
fn surface_bridge_into_inhabited_type_is_admitted_under_li() {
    let src = "立型曰数表：或曰空表；或曰接表，入头属自然数、尾属数表。\n\
               立喻曰入表喻，自自然数至数表。\n";
    let report = elaborate_wen4_module(src).unwrap();
    assert!(report.module_taint.is_pure_s1());
}
