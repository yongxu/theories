//! Sentences can define new sentences. Inferences must justify every handoff.
use daoli_wen_skin::classical::art::check;

const FIRST: &str = include_str!("../../../web/art_rules.txt");
const MIXED: &str = include_str!("../../../web/art_infer.txt");
const BOOK: &str = include_str!("../../../web/art_book.txt");
const QUESTION: &str = include_str!("../../../web/art_dispute.txt");
const COMMUTE: &str = include_str!("../../../web/art_commute.txt");

fn refuses(s: &str, why: &str) {
    match check(s) {
        Ok(_) => panic!("accepted {s}"),
        Err(msg) => assert!(msg.contains(why), "{msg}"),
    }
}

#[test]
fn an_author_can_change_the_words_and_the_language_without_changing_the_proof() {
    let a = check(FIRST).unwrap();
    let b = check(MIXED).unwrap();
    assert_eq!(a.chinese, b.chinese);
    assert_eq!(a.root, b.root);
    assert!(a.chinese.contains("(出 用 透 句1") && a.chinese.contains("展句1"));
    assert!(a.chinese.contains("((律两消 境 法0 法1 前提) 原)"));
    assert!(a.readings[1].detail.contains("乙(甲(x)) = 乙(x)"));
    let english = BOOK
        .replace("倍甲而以乙消之", "double 甲 before 乙")
        .replace("倍复(甲)而以乙消之", "double 复(甲) before 乙")
        .replace("倍复(复(f))而以 g 消之", "double 复(复(f)) before g")
        .replace("能消", "erases ");
    let two = check(&format!("{FIRST}{BOOK}")).unwrap();
    assert_eq!(check(&format!("{MIXED}{english}")).unwrap().chinese, two.chinese);
    refuses(&format!("{MIXED}{BOOK}"), "没有合用的推式");
    let swap = check(&FIRST.replace("据两消(甲,乙)", "据两消(乙,甲)")).unwrap();
    assert_ne!(a.face, swap.face);
    assert_ne!(a.root, swap.root);
}

#[test]
fn composing_inferences_synthesizes_a_law_used_by_the_next_chapter() {
    let book = check(&format!("{FIRST}{BOOK}{QUESTION}")).unwrap();
    assert_eq!(book.face.lines().count(), 3);
    assert_eq!(book.root.lines().count(), 3);
    assert_eq!(book.english.matches("(zi ").count(), 3);
    assert!(book.chinese.starts_with(&check(FIRST).unwrap().chinese));
    assert!(book
        .chinese
        .contains("(术复 境 法0 入)) 法1 (律推1 境 法0 法1 前提)"));
    assert!(book.chinese.contains("(律推2 境 法0 法1 前提)"));
    assert!(
        book.chinese.contains("律问1")
            && book.chinese.contains("例2驳句")
            && book.chinese.contains("例3驳句")
    );
    let last = book.readings.last().unwrap();
    assert!(last.title.starts_with("有反例") && last.detail.contains("g　0↦0，1↦1"));
    let other = check(COMMUTE).unwrap();
    assert!(other.chinese.contains("律易重") && other.chinese.contains("律易复"));
    assert!(!other.chinese.contains("两消"));
}

#[test]
fn a_sentence_can_reuse_one_sentence_and_a_rule_can_reuse_an_inferred_rule() {
    let s = format!(
        "{FIRST}{BOOK}
    续篇曰另读。
    句曰「〔甲〕无碍于〔乙〕」，即「乙能消甲」。
    推曰「〔甲〕行八次亦无碍于〔乙〕」，据八消(甲,乙)。
    律曰另证。凡 α、β 皆为法，若 α 无碍于 β，则复(复(复(α)))无碍于 β。
    证曰，依「α 行八次亦无碍于 β」。
    问曰，凡 f 为法，恒无碍于 f 乎？"
    );
    let p = check(&s).unwrap();
    for t in [
        "句2",
        "律推3",
        "(律八消 境 法0 法1 前提)",
        "(律推3 境 法0 法1 前提)",
        "律问1",
    ] {
        assert!(p.chinese.contains(t), "{t}");
    }
    let ternary = "篇曰相继。句曰「〔丙〕承〔甲〕及〔乙〕」，即「依次行甲、乙、丙 = 丙」。
        问曰，凡 f、g 皆为法，f 承恒及恒乎？问曰，凡 f、g 皆为法，恒承 f 及 g 乎？";
    let t = check(ternary).unwrap();
    assert!(t.chinese.contains("律问1") && t.chinese.contains("例2驳句"));
}

#[test]
fn no_silent_repair_of_a_missing_or_misdirected_premise() {
    let s = format!("{FIRST}{BOOK}");
    for (from, to, why) in [
        ("若 g 能消 f，则 ", "", "本句没有前提"),
        ("若 g 能消 f", "若 f 能消 g", "所需前提"),
        (
            "再依「倍复(甲)而以乙消之」",
            "再依「倍甲而以乙消之」",
            "上一步所得",
        ),
        ("据两消(甲,乙)", "据两消(乙,甲)", "上一步所得"),
        ("，再依「倍复(复(f))而以 g 消之」", "", "所求"),
        ("据两消(甲,乙)", "据两消(甲)", "要填 2 法"),
        ("据两消(甲,乙)", "据八消(甲,乙)", "还没有证成"),
        ("据两消(甲,乙)", "依「倍甲而以乙消之」", "没有合用的推式"),
        ("得先甲而后乙，", "", "不能用一次前提"),
        ("先甲而后乙 = 乙", "先乙而后甲 = 乙", "推导首尾"),
        ("倍复(复(f))而以 g 消之", "倍复(复(复(复(f))))而以 g 消之", "十六"),
    ] {
        refuses(&s.replace(from, to), why);
    }
    // An invalid rule cannot be hidden in a declaration that has no callers.
    let unused = BOOK.split("律曰八消").next().unwrap().replace("倍复(甲)", "倍甲");
    refuses(&format!("{FIRST}{unused}"), "第2步");
    let weak = "篇曰试。律曰弃。凡甲为法，若甲 = 恒，则恒 = 恒。证曰，展之。";
    assert!(check(weak).unwrap().readings[0].detail.contains("未用前提"));
    refuses(&format!("{weak}推曰「消〔甲〕」，据弃(甲)。"), "未用前提");
    let actual = weak.replace("展之", "恒 = 甲 = 恒");
    assert!(check(&format!("{actual}推曰「消〔甲〕」，据弃(甲)。"))
        .unwrap()
        .chinese
        .contains("律推1"));
}

#[test]
fn an_ambiguous_reading_must_not_turn_a_refutation_into_a_proof() {
    let start = "篇曰异读。句曰「〔甲〕与〔乙〕」，即「先甲而后乙 = 乙」。问曰，凡东、东同功皆为法，";
    refuses(&format!("{start}东与东同功乎？"), "同功");
    assert!(check(&format!("{start}东 = 东乎？"))
        .unwrap()
        .chinese
        .contains("律问1"));
    assert!(check(&format!("{start}东与(东同功)乎？"))
        .unwrap()
        .chinese
        .contains("例1驳句"));
    let one = "句曰「〔甲〕消〔乙〕」，即「先乙而后甲 = 甲」。";
    let two = "句曰「〔甲〕能消〔乙〕」，即「先甲而后乙 = 乙」。";
    for a in [format!("{one}{two}"), format!("{two}{one}")] {
        refuses(
            &format!("篇曰试。{a}问曰，凡东、东能皆为法，东能消恒乎？"),
            "既可依",
        );
    }
    refuses("篇曰试。句曰「〔甲〕消〔乙〕」，即「甲 = 恒」。", "没有用到");
    refuses(
        &format!("{FIRST}推曰「以〔甲〕及〔乙〕消〔丙〕」，据两消(甲,乙)。"),
        "没有用到",
    );
    refuses(
        &format!("{FIRST}句曰「〔乙〕能消〔甲〕」，即「甲 = 乙」。"),
        "已有定义",
    );
    refuses(
        "篇曰试。句曰「〔甲〕能消〔乙〕」，即「乙能消甲」。",
        "没有合用的句式",
    );
}

#[test]
fn boundaries_are_explicit_and_previous_trial_pronouns_are_local() {
    refuses(&format!("{FIRST}续篇曰消迹。"), "另取");
    refuses(&format!("{FIRST}续篇曰未完。"), "至少");
    refuses(
        &format!("{FIRST}{BOOK}{QUESTION}续篇曰其四。凡法，施之三次，谓之三行。续篇曰其五。"),
        "四篇",
    );
    let order = include_str!("../../../web/art_order.txt");
    let carry = format!("{order}续篇曰议。句曰「〔甲〕如初」，即「甲 = 恒」。问曰，凡甲为法，甲如初乎？");
    assert!(check(&carry).unwrap().chinese.contains("例1驳句"));
    refuses("有二法焉，一曰增，一曰倍。增者，益其一也。续篇曰议。", "尚未定义");
    let make = include_str!("../../../web/art_make.txt");
    refuses(&format!("{make}续篇曰试。所得之法，可复用以造法乎？"), "还没有");
    let next = check(&format!(
        "{make}名之曰进四。续篇曰明指。今有进四法，复之，得何法？"
    ))
    .unwrap();
    assert!(next.chinese.contains("(承法4 (术复 数))"));
}
