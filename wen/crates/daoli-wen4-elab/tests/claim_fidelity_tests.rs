//! A proof step must mean what it says.
//!
//! - A closing `算得<X>` states the goal: `X`, lowered by the typed reader in the current
//!   context, must be the current goal up to the kernel's conversion. A wrong claim, or one that
//!   does not lower at all, fails `E-WEN4-CLAIM-MISMATCH`.
//! - `由<A、B…>，算得<X>` restricts the hypotheses the arithmetic may read to the cited ones (plus
//!   variables, their domains and `令` definitions). A cited premise that does not exist is an
//!   error; one that is not needed is allowed. A `算得` with no `由` reads the whole context.
//! - The other claim-bearing steps: a `由…得<X>` whose `X` does not lower, a `反设<X>` whose `X`
//!   lowers to something other than the assumption, and a `合证<X>` whose `X` lowers to something
//!   other than the goal are refused with the same code.

use daoli_kernel_v2::{verify_dcert_v2, KernelBudget};
use daoli_wen4_elab::elaborate_wen4_module;

const CLAIM_MISMATCH: &str = "E-WEN4-CLAIM-MISMATCH";
const CITES_UNFORMALISED: &str = "E-WEN4-TACTIC-CITES-UNFORMALISED";

/// Elaborate, then check every theorem's certificate against the goal crate's independent
/// DGOAL; returns the DCERT bytes of the theorem `name`.
fn ok(src: &str, name: &str) -> Vec<u8> {
    let rep = elaborate_wen4_module(src).unwrap_or_else(|e| panic!("expected OK, got {e}\n{src}"));
    let goal = daoli_wen4_goal::decode_wen4_module(src)
        .unwrap_or_else(|e| panic!("goal crate: {} {}", e.code, e.detail));
    for t in &rep.theorems {
        let (_, g) = goal.all_goal_v2_bytes.iter().find(|(n, _)| n == &t.name).unwrap();
        assert_eq!(g, &t.status.certificate().dgoal_v2_bytes, "DGOAL of {} differs from the goal crate", t.name);
        let mut b = KernelBudget::default();
        verify_dcert_v2(&t.status.certificate().dcert_v2_bytes, g, &mut b)
            .unwrap_or_else(|e| panic!("verify_dcert_v2 on {}: {}", t.name, e.code()));
    }
    rep.theorems.iter().find(|t| t.name == name).unwrap().status.certificate().dcert_v2_bytes.clone()
}

fn err(src: &str) -> (String, String) {
    match elaborate_wen4_module(src) {
        Ok(_) => panic!("expected an error, elaboration succeeded:\n{src}"),
        Err(e) => (String::from(e.code), e.detail),
    }
}

const SQUEEZE: &str = "立律曰夹逼传递：凡甲、乙、丙属有理，若甲不逾乙且乙严不及丙则甲严不及丙。\n";

fn squeeze(proof: &str) -> String {
    format!("{SQUEEZE}证：{proof}毕。")
}

#[test]
fn closing_suande_right_claim_passes() {
    ok(&squeeze("算得甲严不及丙。"), "夹逼传递");
}

#[test]
fn closing_suande_false_claim_is_rejected() {
    // Scratch case Q4-b: before, `算得零同一` gave the same proof as the right claim.
    let (code, detail) = err(&squeeze("算得零同一。"));
    assert_eq!(code, CLAIM_MISMATCH);
    assert!(detail.contains("零同一") && detail.contains("current goal"), "{detail}");
}

#[test]
fn closing_suande_unreadable_claim_is_rejected() {
    // Scratch case Q4-b2: before, `算得天下太平` also gave the same proof.
    let (code, detail) = err(&squeeze("算得天下太平。"));
    assert_eq!(code, CLAIM_MISMATCH);
    assert!(detail.contains("天下太平") && detail.contains("does not read"), "{detail}");
}

#[test]
fn closing_suande_true_but_other_claim_is_rejected() {
    // `甲不逾丙` follows from the premises too, but it is not the goal.
    let (code, _) = err(&squeeze("算得甲不逾丙。"));
    assert_eq!(code, CLAIM_MISMATCH);
    let (code, _) = err(&squeeze("算得丙严不及甲。"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn closing_claim_is_checked_up_to_conversion() {
    // In an induction branch the goal is the statement at the constructor; the claim may
    // state it in reduced form (here `表长于空表` is `零` by computation).
    let src = "立型曰数表：或曰空表；或曰接表，入头属自然数、尾属数表。\n\
立定曰表长，入甲表属数表，属自然数，谓循甲表而归：于空表，零；于接表，继尾归；合归。\n\
立律曰空长：表长于空表同零。\n";
    ok(&format!("{src}证：算得零同零。毕。"), "空长");
    ok(&format!("{src}证：算得表长于空表同零。毕。"), "空长");
    let (code, _) = err(&format!("{src}证：算得零同一。毕。"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn non_final_suande_then_closing_claim() {
    // Scratch case Q4-d: a non-final `算得` proves its claim and adds it as a hypothesis.
    ok(&squeeze("算得甲严不及丙益一，算得甲严不及丙。"), "夹逼传递");
    let (code, _) = err(&squeeze("算得甲严不及丙益一，算得甲不逾零。"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn cited_premise_must_exist() {
    // Scratch case Q4-c2: the two premises of `若A且B` are one hypothesis, `前设一`.
    let (code, _) = err(&squeeze("由前设二，算得甲严不及丙。"));
    assert_eq!(code, "E-WEN4-TACTIC-UNKNOWN-PREMISE");
}

#[test]
fn cited_premise_suffices() {
    // Scratch case Q4-c: before, this failed `E-WEN4-TACTIC-APPLY-FAIL` (the `由` tried to
    // justify the goal by itself); now it restricts the arithmetic to `前设一`, which suffices.
    ok(&squeeze("由前设一，算得甲严不及丙。"), "夹逼传递");
}

const CHAIN: &str = "立律曰自界：凡甲属有理，甲不逾甲益一。\n证：算得甲不逾甲益一。毕。\n\
立律曰链界：凡甲、乙、丙属有理，若甲不逾乙且乙不逾丙则甲不逾丙。\n";

#[test]
fn restricted_step_needs_its_premise_named() {
    // Only an unneeded prior theorem cited: the hypothesis `前设一` is hidden from the step.
    let src = format!("{CHAIN}证：由自界，算得甲不逾丙。毕。");
    let (code, detail) = err(&src);
    assert_eq!(code, "E-WEN4-FARKAS-COUNTERMODEL", "{detail}");
    assert!(detail.contains("cited by 由"), "{detail}");
    // Naming it passes; the unneeded citation is allowed.
    ok(&format!("{CHAIN}证：由自界、前设一，算得甲不逾丙。毕。"), "链界");
    // No `由`: the step reads the whole context, as before.
    ok(&format!("{CHAIN}证：算得甲不逾丙。毕。"), "链界");
}

#[test]
fn restricted_step_may_cite_a_derived_fact() {
    let base = "立律曰链界：凡甲、乙、丙属有理，若甲不逾乙且乙不逾丙则甲不逾丙益一。\n";
    // A fact derived by an earlier step is a hypothesis named by its claim.
    ok(&format!("{base}证：算得甲不逾丙，由甲不逾丙，算得甲不逾丙益一。毕。"), "链界");
    // Citing it alone is not enough for a claim that needs `前设一` itself.
    let src = format!("{base}证：算得甲不逾乙益零，由甲不逾乙益零，算得甲不逾丙益一。毕。");
    let (code, detail) = err(&src);
    assert_eq!(code, "E-WEN4-FARKAS-COUNTERMODEL", "{detail}");
    assert!(detail.contains("cited by 由"), "{detail}");
}

#[test]
fn deduce_conclusion_must_read() {
    let src = "立律曰自界：凡甲属有理，甲不逾甲益一。\n证：算得甲不逾甲益一。毕。\n\
立律曰自界再述：凡乙属有理，乙不逾乙益一。\n";
    ok(&format!("{src}证：由自界得乙不逾乙益一。毕。"), "自界再述");
    let (code, _) = err(&format!("{src}证：由自界得所求。毕。"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn refutation_label_that_reads_must_be_the_assumption() {
    let st = "立律曰正非不正：凡甲属有理，若零严不及甲则非「甲不逾零」。\n";
    ok(&format!("{st}证：反设甲不逾零：算得悖。遂悖。毕。"), "正非不正");
    ok(&format!("{st}证：反设所设：算得悖。遂悖。毕。"), "正非不正");
    let (code, _) = err(&format!("{st}证：反设甲不逾一：算得悖。遂悖。毕。"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn conjoin_detail_that_reads_must_be_the_goal() {
    let st = "立律曰双界：凡甲、乙属有理，若甲不逾乙则甲不逾乙益一且甲不逾乙益二。\n";
    let proof = |d: &str| {
        format!("{st}证：先证左：算得甲不逾乙益一。小毕；先证右：算得甲不逾乙益二。小毕；合证{d}。毕。")
    };
    ok(&proof("两界"), "双界");
    ok(&proof("甲不逾乙益一且甲不逾乙益二"), "双界");
    let (code, _) = err(&proof("零同一"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn restricted_step_masks_implication_hypotheses() {
    // An implication hypothesis has sort `imax(0, 0)`, which is `Prop`: it must be masked like
    // any other uncited proposition. Here `引` (`若「甲同零」则悖`) is the only nonzero guard
    // left readable when `由前设二` hides `前设一`; the field prover must not use it.
    let st = "立律曰守倒：凡甲、乙属有理，若零严不及甲则若零不逾乙则甲乘倒甲同一。\n";
    let lemma = "先证引：若「甲同零」则悖：反设甲同零：算得悖。遂悖小毕；";
    let (code, detail) = err(&format!("{st}证：{lemma}由前设二，算得甲乘倒甲同一。毕。"));
    assert!(
        code == "E-WEN4-TACTIC-ARITH-FAIL" || code == "E-WEN4-DIFF-ZERO-DENOM",
        "{code}: {detail}"
    );
    // Citing the guard, or citing nothing, passes.
    ok(&format!("{st}证：{lemma}由引，算得甲乘倒甲同一。毕。"), "守倒");
    ok(&format!("{st}证：{lemma}算得甲乘倒甲同一。毕。"), "守倒");
}

#[test]
fn restricted_step_reads_a_cited_prior_theorem() {
    // A cited prior theorem joins the readable scope (closed, it needs no instance).
    let src = "立律曰半正：零严不及二分之一。\n证：算得零严不及二分之一。毕。\n\
立律曰半界：凡甲属有理，若甲不逾零则甲严不及二分之一。\n";
    ok(&format!("{src}证：由半正、前设一，算得甲严不及二分之一。毕。"), "半界");
    let (code, detail) = err(&format!("{src}证：由半正，算得甲严不及二分之一。毕。"));
    assert_eq!(code, "E-WEN4-FARKAS-COUNTERMODEL", "{detail}");
}

#[test]
fn refutation_ending_in_a_derived_fact_then_suibei() {
    // `反设P：…，算得X，遂悖`: the parser strips `遂悖`, so the block ends in `算得X`. That
    // step derives `X` (it is not the goal `悖`); `遂悖` then closes from what was derived.
    let st = "立律曰正非不正：凡甲属有理，若零严不及甲则非「甲不逾零」。\n";
    ok(&format!("{st}证：反设甲不逾零：算得甲严不及零，遂悖。毕。"), "正非不正");
    // The derived claim must still read. (Whether it is derived is the arithmetic's business;
    // under the contradictory assumption every linear claim is, so no negative case here.)
    let (code, _) = err(&format!("{st}证：反设甲不逾零：算得天下太平，遂悖。毕。"));
    assert_eq!(code, CLAIM_MISMATCH);
    // When the block's goal is not `悖` (an implication used as an introduction), a final
    // `算得X` that is that goal still closes it as written.
    let st2 = "立律曰正自蕴：凡甲属有理，若零严不及甲则零严不及甲。\n";
    ok(&format!("{st2}证：反设零严不及甲：算得零严不及甲。遂悖。毕。"), "正自蕴");
    // `矛盾` is not a word of the language for `悖`.
    let (code, _) = err(&format!("{st}证：反设甲不逾零：算得矛盾，遂悖。毕。"));
    assert_eq!(code, CLAIM_MISMATCH);
}

#[test]
fn steps_after_a_closing_refutation_are_refused() {
    // `反设…遂悖` closes the implication; a step written after it used to be dropped unread.
    let st = "立律曰正非不正：凡甲属有理，若零严不及甲则非「甲不逾零」。\n";
    let (code, detail) = err(&format!("{st}证：反设甲不逾零：算得悖。遂悖；算得零同一。毕。"));
    assert_eq!(code, "E-WEN4-TACTIC-EXTRA-STEPS", "{detail}");
}

#[test]
fn unresolved_sentence_cannot_be_cited_as_a_prior_theorem() {
    let src = "立定域曰器，具储、耗皆属自然数。\n\
               立律曰器守：凡甲属器，若甲稳则甲长存。证：由前设一。毕。\n\
               立律曰自界：凡甲属有理，甲不逾甲益一。证：由器守，算得甲不逾甲益一。毕。";
    let (code, detail) = err(src);
    assert_eq!(code, CITES_UNFORMALISED, "{detail}");
    assert!(detail.contains("器守"), "{detail}");
}

#[test]
fn citation_does_not_fall_back_past_an_unformalised_sentence_of_the_same_name() {
    // An earlier checked `器守`, then a skeleton under the same name: the most recent
    // declaration carrying the name is the one a reader means, and it is not yet formalised.
    // Before, the lookup skipped it and silently cited the older checked theorem.
    let checked = "立律曰器守：零严不及二分之一。\n证：算得零严不及二分之一。毕。\n";
    let skeleton = "立定域曰器，具储、耗皆属自然数。\n\
                    立律曰器守：凡甲属器，若甲稳则甲长存。证：由前设一。毕。\n";
    let cite = "立律曰自界：凡甲属有理，甲不逾甲益一。证：由器守，算得甲不逾甲益一。毕。";
    // The checked theorem alone can be cited.
    ok(&format!("{checked}{cite}"), "自界");
    let (code, detail) = err(&format!("{checked}{skeleton}{cite}"));
    assert_eq!(code, CITES_UNFORMALISED, "{detail}");
}
