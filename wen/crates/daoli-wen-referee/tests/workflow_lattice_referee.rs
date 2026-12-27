//! Dual-key referee verification (`daoli-kernel-v2`) for `workflow_lattice_spec.gwen`.

use daoli_wen_gwen::GeneralSession;
use daoli_wen_referee::verify_unit_cone;

const SRC: &str = include_str!("../../../examples/general/workflow_lattice_spec.gwen");

#[test]
fn workflow_lattice_spec_passes_dual_key_referee() {
    let mut sess = GeneralSession::with_bootstrap().expect("bootstrap session");
    let bundle = sess
        .compile(SRC)
        .expect("workflow_lattice_spec.gwen must compile cleanly");
    let mut checked = 0usize;
    for ch in &bundle.chapters {
        // Pure-理 chapters without `设` posits must verify completely in daoli-kernel-v2.
        if ch.stated.is_empty() {
            let verdict = verify_unit_cone(&sess.store().view(), &[ch.face], None)
                .unwrap_or_else(|e| panic!("referee rejected {}: {e:?}", ch.id));
            assert!(!verdict.goals.is_empty(), "expected verified goals for {}", ch.id);
            checked += 1;
        }
    }
    assert!(checked >= 1, "expected at least one pure-Li chapter verified by referee");
}
