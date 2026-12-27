//! Fresh-domain end-to-end dogfood test exercising Wave 1 + Wave 2 capabilities
//! together on the Bounded Escrow & Quota Protocol (`bounded_escrow_protocol.gwen`).

use daoli_wen_skin::classical::general::{
    compare_definitions, compare_definitions_at_levels, EquivalenceVerdict, GeneralSession,
};
use daoli_wen_skin::LevelAst;
use daoli_wen_ti::Body;

const DOC: &str = include_str!("../../../examples/general/bounded_escrow_protocol.gwen");

#[test]
fn bounded_escrow_protocol_compiles_pure_li_dual_edition_and_zero_posited() {
    let mut sess = GeneralSession::with_bootstrap().expect("bootstrap session must succeed");
    let bundle = sess
        .compile(DOC)
        .expect("bounded_escrow_protocol.gwen must compile cleanly");

    assert_eq!(bundle.chapters.len(), 3, "expected 3 cohesive chapters");

    let mut total_items = 0usize;
    let mut theorem_count = 0usize;
    let mut posited_count = 0usize;

    for ch in &bundle.chapters {
        assert_eq!(
            ch.wall_bits, 0,
            "chapter {} must stay pure Li (wall_bits == 0), got {}",
            ch.id, ch.wall_bits
        );
        assert!(
            ch.dual_edition_verified,
            "chapter {} must pass empty-store Zh/En dual-edition verification",
            ch.id
        );
        assert!(
            ch.carried.iter().all(|c| c.posited.is_empty()),
            "chapter {} carry notes must have zero posited deps: {:?}",
            ch.id,
            ch.carried
        );

        let zi = sess
            .store()
            .get(ch.face)
            .expect("compiled chapter face must exist in session store");
        for item in zi.items() {
            total_items += 1;
            if item.body == Body::Posited {
                posited_count += 1;
            }
            if matches!(item.role, daoli_wen_ti::Role::Lv) {
                theorem_count += 1;
            }
        }
    }

    assert_eq!(posited_count, 0, "expected zero Posited axioms across all chapters");
    assert!(
        theorem_count >= 18,
        "expected non-trivial theorem count (>= 18), got {theorem_count} (total items: {total_items})"
    );
    assert_eq!(
        bundle.active_instances.len(),
        2,
        "expected 2 registered global 典例 instances (标准额限, 试额规), got {:?}",
        bundle.active_instances
    );

    // Universe-polymorphic G7 `compare_definitions` verdicts:
    // 1. Identical polymorphic ledger selector -> DING (DefinitionallyEquivalent)
    let ding = compare_definitions(
        &sess,
        "选主账",
        "选主账同",
        &[vec!["数", "10", "20"]],
    )
    .expect("选主账 vs 选主账同 comparison must succeed");
    assert_eq!(ding.verdict, EquivalenceVerdict::DefinitionallyEquivalent);
    assert!(ding.to_json().contains("\"verdict\":\"DING\""));

    // 2. Buggy selector agreeing on equal balances -> WEI (AgreedOnSamplesOnly), NEVER DING!
    let wei_sample = compare_definitions(
        &sess,
        "选主账",
        "选主账偏",
        &[vec!["数", "10", "10"]],
    )
    .expect("选主账 vs 选主账偏 equal-sample comparison must succeed");
    assert_eq!(
        wei_sample.verdict,
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: 1 }
    );
    assert!(wei_sample.to_json().contains("\"verdict\":\"WEI\""));
    assert!(!wei_sample.to_json().contains("\"verdict\":\"DING\""));

    // 3. Buggy selector diverging on distinct constructors -> BEI with concrete `u0=0;`
    let bei_type0 = compare_definitions(
        &sess,
        "选主账",
        "选主账偏",
        &[vec!["数", "10", "10"], vec!["然否", "真然", "假然"]],
    )
    .expect("选主账 vs 选主账偏 diverging comparison must succeed");
    match &bei_type0.verdict {
        EquivalenceVerdict::WitnessedDivergence {
            witness,
            lhs_whnf,
            rhs_whnf,
        } => {
            assert_eq!(witness, "u0=0; 然否, 真然, 假然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected WitnessedDivergence (BEI) with u0=0, got {other:?}"),
    }
    assert!(bei_type0.to_json().contains("\"verdict\":\"BEI\""));

    // 4. `Sort u` at `u0=0` (`Prop`, 2-ctor `分命 真 真`) stays Unresolved (WEI), never fake BEI
    let prop_wei = compare_definitions(
        &sess,
        "选凭据",
        "选凭据偏",
        &[vec!["分命 真 真", "分命左 真 真 真立", "分命右 真 真 真立"]],
    )
    .expect("Sort u Prop comparison must succeed");
    match &prop_wei.verdict {
        EquivalenceVerdict::Unresolved { sample, .. } => {
            assert!(
                sample.starts_with("u0=0; "),
                "expected u0=0 label in Prop Unresolved witness, got {sample}"
            );
        }
        other => panic!("expected Unresolved (WEI) in Prop, got {other:?}"),
    }
    assert!(prop_wei.to_json().contains("\"verdict\":\"WEI\""));

    // 5. `Sort u` at `u0=1` (`Type 0`, `然否`) cleanly separates -> BEI with `u0=1;`
    let sort_bei = compare_definitions(
        &sess,
        "选凭据",
        "选凭据偏",
        &[vec!["然否", "真然", "假然"]],
    )
    .expect("Sort u Type 0 comparison must succeed");
    match &sort_bei.verdict {
        EquivalenceVerdict::WitnessedDivergence {
            witness,
            lhs_whnf,
            rhs_whnf,
        } => {
            assert_eq!(witness, "u0=1; 然否, 真然, 假然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected WitnessedDivergence (BEI) at u0=1, got {other:?}"),
    }

    // 6. Phantom universe parameter refuses silent guess, succeeds with explicit `compare_definitions_at_levels`
    let phantom_err = compare_definitions(
        &sess,
        "虚阶额",
        "虚阶额偏",
        &[vec!["真然"]],
    )
    .expect_err("unconstrained universe param must refuse to guess");
    assert_eq!(phantom_err.code, "E-GEN-CMP");

    let explicit_zero = compare_definitions_at_levels(
        &sess,
        "虚阶额",
        "虚阶额偏",
        &[LevelAst::Zero],
        &[vec!["真然"]],
    )
    .expect("explicit u0=0 comparison must succeed");
    match &explicit_zero.verdict {
        EquivalenceVerdict::WitnessedDivergence {
            witness,
            lhs_whnf,
            rhs_whnf,
        } => {
            assert_eq!(witness, "u0=0; 真然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected BEI at explicit u0=0, got {other:?}"),
    }

    let explicit_one = compare_definitions_at_levels(
        &sess,
        "选凭据",
        "选凭据偏",
        &[LevelAst::Succ(Box::new(LevelAst::Zero))],
        &[vec!["然否", "真然", "假然"]],
    )
    .expect("explicit u0=1 comparison must succeed");
    match &explicit_one.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, .. } => {
            assert_eq!(witness, "u0=1; 然否, 真然, 假然");
        }
        other => panic!("expected BEI at explicit u0=1, got {other:?}"),
    }
}
