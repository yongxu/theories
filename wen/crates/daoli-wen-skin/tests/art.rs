//! A whole, authored proof, not a signature grafted onto an old body.
use daoli_wen_skin::classical::art::check;

const CLASSIC: &str = include_str!("../../../web/art_classic.txt");
const MIXED: &str = include_str!("../../../web/art_mixed.txt");
const NEW: &str = include_str!("../../../web/art_new.txt");

fn refuses(text: &str, reason: &str) {
    match check(text) {
        Ok(_) => panic!("accepted {text}"),
        Err(msg) => assert!(msg.contains(reason), "{msg}"),
    }
}

#[test]
fn two_sources_one_program_including_proofs_and_non_commuting_controls() {
    let page = check(CLASSIC).unwrap();
    let other = check(MIXED).unwrap();
    assert_eq!((page.face, page.root), (other.face, other.root));
    assert_eq!(page.chinese, other.chinese);
    assert_eq!(page.english, other.english);
    // A mistaken reversal in both readers would pass the preceding comparisons.
    assert!(page.chinese.contains("原 : 境]) : 境 := (法1 (法0 原))"));
    assert!(page.chinese.contains("(前提 (法0 原))"));
    assert!(page.chinese.contains("(@ 同映 1 1)"));
    assert!(page.chinese.contains("律问1"));
    assert!(page.chinese.contains("例2两止异"));
    assert!(other
        .readings
        .iter()
        .any(|r| r.detail.contains("左　0 ─f→ 1 ─g→ 0")));
    let reversed = check(
        &MIXED
            .replace("乙 ∘ 甲」", "甲 ∘ 乙」")
            .replace("f then (g then f)", "(f then g) then f"),
    )
    .unwrap();
    assert!(reversed.chinese.contains("例1两止异"));
    assert!(reversed.chinese.contains("律问2"));
    assert_ne!(page.chinese, reversed.chinese);
}

#[test]
fn new_signs_can_use_previous_signs_and_cannot_escape_scope() {
    let p = check(NEW).unwrap();
    assert!(
        p.chinese.contains("术三叠") && p.chinese.contains("律问1") && p.chinese.contains("例2两止异")
    );
    refuses("篇曰别。问曰，凡 f 为法，f² = f 乎？", "读不出");
    refuses(&NEW.replace("「甲²」者，复行甲也。", ""), "读不出");
    refuses(&format!("{NEW}「甲²」者，甲也。"), "相冲");
    refuses(&format!("{NEW}「甲 after 乙」者，乙也。"), "没有用到");
    refuses(&format!("{NEW}问曰，凡甲、乙皆为法，甲而乙而甲 = 乙乎？"), "括号");
}

#[test]
fn a_law_consumes_every_link_and_its_quantified_premise() {
    refuses(&MIXED.replace("f then (g then f) = ", ""), "中项");
    refuses(
        &MIXED.replace("若先 f 而后 g 与先 g 而后 f 同功，则 ", ""),
        "前提",
    );
    refuses(&MIXED.replace("证曰，g ∘ f²", "证曰，恒"), "首尾");
    refuses(
        &MIXED.replace("证曰，g ∘ f² = f then (g then f) = f² ∘ g。", ""),
        "立律还需推导",
    );
    refuses(&format!("{MIXED}无关的话。"), "未识");
    refuses("篇曰别。问曰，凡 f 为法，若 f = 恒，则 f = 恒乎？", "前提");
    let p = check("篇曰试。律曰来回。凡甲为法，若甲 = 恒，则恒 = 恒。证曰，恒 = 甲 = 恒。").unwrap();
    assert!(p.chinese.contains("同对") && p.chinese.contains("同传"));
    check("篇曰内。律曰其间。凡甲、乙、丙皆为法，若甲 = 乙，则先丙而后（先甲而后丙）与先丙而后（先乙而后丙）同功。证曰，先丙而后（先甲而后丙）=先丙而后（先乙而后丙）。").unwrap();
}

#[test]
fn a_binder_must_not_disappear_into_syntax() {
    refuses("篇曰试。「甲而乙」者，先甲而后乙也。问曰，凡甲、先甲、后甲皆为法，先甲而后甲 = 先 甲 而后 甲乎？","相冲");
    refuses(
        "篇曰相承。问曰，凡甲、乙、先甲而后乙皆为法，先甲而后乙 = 先 甲 而后 乙乎？",
        "相冲",
    );
    refuses("篇曰试。凡甲为法，甲，谓之甲与乙。", "另取");
    refuses("篇曰试。问曰，凡甲、若乙皆为法，若乙 = 甲乎？", "相冲");
    refuses("篇曰试。凡甲为法，甲，谓之代。凡代为法，代，谓之叠。", "相冲");
    let p = check("篇曰试。问曰，凡 x 为法，x = x 乎？").unwrap();
    assert!(p.readings[0].detail.contains("任取 x₀，x(x₀) = x(x₀)"));
}

#[test]
fn long_and_empty_substitutions_are_bounded_before_native_checking() {
    refuses(
        "篇曰试。「甲²」者，先甲而后甲也。问曰，凡甲为法，恒²²²²² = 甲乎？",
        "十六",
    );
    let p = check("篇曰试。凡甲为法，先甲而后甲，谓之叠。问曰，凡α为法，叠(叠(叠(叠(α)))) = 叠(α)乎？")
        .unwrap();
    assert!(p.chinese.contains("例1两止异"));
}

#[test]
fn overlapping_cuts_and_failed_proofs_never_choose_a_different_question() {
    let line="篇曰试。「甲再再乙」者，先甲而后乙也。问曰，凡东、东再、再东皆为法，东再再再东 = 先东而后再东乎？";
    refuses(line, "重叠");
    let a = check(&line.replace("东再再再东", "东 再再 再东")).unwrap();
    let b = check(&line.replace("东再再再东", "东再 再再 东")).unwrap();
    assert!(a.chinese.contains("律问1") && b.chinese.contains("例1两止异"));
    refuses(
        &MIXED.replace("证曰，g ∘ f² = f then (g then f) = f² ∘ g。", "证曰，展之。"),
        "保留前提",
    );
    assert!(!CLASSIC.contains(['（', '）', '(', ')', '＝', '=']));
    let c = check(CLASSIC).unwrap();
    let r = c.readings.iter().find(|r| r.title.starts_with("律成")).unwrap();
    assert!(r.detail.contains("在 甲(x) 处用前提") && r.detail.contains("再对两边同施 甲"));
}

#[test]
fn proof_links_respect_arguments_and_grouping() {
    let p=check("篇曰试。凡甲、乙皆为法，先甲而后乙，谓之继。「再行甲」者，先甲而后甲也。律曰合。凡甲、得皆为法，甲、得之继 = 继（甲，得）。证曰，继（甲，得），得甲、得之继。问曰，凡甲、乙皆为法，再行甲、乙之继 = 再行（继(甲,乙)）乎？问曰，凡甲、乙皆为法，再行甲、乙之继 = 继(再行甲,乙)乎？").unwrap();
    assert!(p.chinese.contains("律问1") && p.chinese.contains("例2两止异"));
}
