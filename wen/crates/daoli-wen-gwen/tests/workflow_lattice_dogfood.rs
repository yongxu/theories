//! Dogfood integration test for `wen/examples/general/workflow_lattice_spec.gwen`.

use daoli_wen_gwen::GeneralSession;

const SRC: &str = include_str!("../../../examples/general/workflow_lattice_spec.gwen");

#[test]
fn workflow_lattice_spec_compiles_pure_li_dual_edition() {
    let mut sess = GeneralSession::with_bootstrap().expect("bootstrap session");
    let bundle = sess
        .compile(SRC)
        .expect("workflow_lattice_spec.gwen must compile cleanly");
    assert_eq!(bundle.chapters.len(), 2, "expected WF-LATTICE and WF-SCENARIO");
    for ch in &bundle.chapters {
        assert_eq!(ch.wall_bits, 0, "chapter {} must be pure Li (wall 0)", ch.id);
        assert!(ch.dual_edition_verified, "chapter {} must pass dual-edition readback", ch.id);
    }
    assert!(
        bundle.library_units.iter().any(|u| u.id == "C2-HORIZON"),
        "late `引 裂蕴。` after `立型` must import C2-HORIZON"
    );
}
