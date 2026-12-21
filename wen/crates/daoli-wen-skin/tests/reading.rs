//! The author chooses a reading. Two readings can agree on every input.
use daoli_wen_skin::classical::art::check;

const READ: &str = include_str!("../../../web/art_read.txt");
const ALT: &str = include_str!("../../../web/art_read_alt.txt");
const SAME: &str = include_str!("../../../web/art_same.txt");
const REPEAT: &str = include_str!("../../../web/art_bracket.txt");
const NEXT: &str = include_str!("../../../web/art_consequence.txt");
const BOOK: &str = include_str!("../../../web/art_book.txt");
const RULE: &str = "定读「甲连乙夹丙」，如「(甲连乙)夹丙」。";

fn refuses(src: &str, reason: &str) {
    match check(src) {
        Ok(_) => panic!("accepted {src}"),
        Err(e) => assert!(e.contains(reason), "{e}"),
    }
}

#[test]
fn reverse_order_in_a_later_chapter_uses_the_second_reading() {
    let a = check(READ).unwrap();
    let b = check(ALT).unwrap();
    assert_eq!(READ.replace("(甲连乙)夹丙", "甲连(乙夹丙)"), ALT);
    for (p, n, cut) in [(&a, 5, "增 夹 (恒连倍)"), (&b, 6, "(增夹恒) 连 倍")] {
        let last = p.readings.last().unwrap();
        assert!(last.title.ends_with(&format!("得 {n}")));
        assert!(last.detail.contains(cut));
        assert!(p.chinese.contains("(读法2 数 数法0"));
        assert!(p.chinese.contains("(断2 (箭 境 境) (字联2 境) (字联1 境)"));
        assert_eq!(p.face.lines().count(), 2);
    }
    assert_ne!(a.face.lines().next(), b.face.lines().next());
    refuses(&READ.replace(RULE, ""), "尚未约定");
    for src in [READ, ALT, &READ.replace(RULE, "")] {
        let p = check(&src.replace("增夹恒连倍", "(增夹恒)连倍")).unwrap();
        assert!(p.readings.last().unwrap().title.ends_with("得 6"));
    }
}

#[test]
fn a_choice_of_tree_survives_even_when_every_result_agrees() {
    let a = check(SAME).unwrap();
    let b = check(&SAME.replace("甲 then (乙 then 丙)", "(甲 then 乙) then 丙")).unwrap();
    for p in [&a, &b] {
        assert_eq!(p.readings.last().unwrap().title, "同功");
        assert!(p.chinese.contains("核断1") && p.chinese.contains("展读1"));
        assert!(p.chinese.contains("(读法1 境 法0 法1 法2 原)"));
    }
    assert_ne!(a.face, b.face);
    refuses(
        &SAME
            .lines()
            .filter(|s| !s.starts_with("定读"))
            .collect::<String>(),
        "尚未约定",
    );
}

#[test]
fn one_changed_convention_reaches_an_old_law_and_its_proof() {
    let book = format!("{REPEAT}{NEXT}{BOOK}");
    let a = check(&book).unwrap();
    assert_eq!(a.root.lines().count(), 3);
    assert!(a.chinese.contains("(律推2 境 法0 法1 前提)") && a.chinese.contains("律八消"));
    let swap = |s: &str| s.replace("甲夹(乙夹丙)", "(甲夹乙)夹丙");
    let b = check(&swap(REPEAT)).unwrap();
    assert!(b.readings.last().unwrap().title.contains("3 ≠ 2"));
    refuses(
        &swap(&book),
        "所立　甲 → 甲 → 甲 → 甲 → 乙 ＝ 乙\n此证　甲 → 甲 → 乙 ＝ 乙",
    );
    // Repair the definition locally, keeping the new convention.
    let fixed = swap(&book).replace("甲夹恒夹恒", "甲夹(恒夹恒)");
    assert!(check(&fixed).unwrap().chinese.contains("律八消"));
}

#[test]
fn two_signs_with_identical_actions_keep_their_distinct_places() {
    let head = "篇曰并用。「甲夹乙」者，依次行甲、乙、甲也。「甲绕乙」者，依次行甲、乙、甲也。";
    let tail="续篇曰验数。有二法焉，一曰增，一曰倍。增者，益其一也。倍者，自加也。今有一，增夹倍夹恒，得几何？";
    let bind = |a, b| {
        format!("{head}定读「甲{a}乙{a}丙」，如「(甲{a}乙){a}丙」。定读「甲{b}乙{b}丙」，如「甲{b}(乙{b}丙)」。{tail}")
    };
    let a = check(&bind("夹", "绕")).unwrap();
    let b = check(&bind("绕", "夹")).unwrap();
    assert_ne!(a.face.lines().next(), b.face.lines().next());
    assert!(a.readings.last().unwrap().title.ends_with("得 13"));
    assert!(b.readings.last().unwrap().title.ends_with("得 9"));
}

#[test]
fn transitivity_is_visible_and_cannot_be_redefined() {
    let laws="「甲倒乙」者，先乙而后甲也。定读「甲连乙倒丙」，如「(甲连乙)倒丙」。定读「甲倒乙夹丙」，如「(甲倒乙)夹丙」。";
    let src = READ.replace(RULE, laws);
    let p = check(&src).unwrap();
    assert!(p.readings.iter().any(|r| r.detail.contains("连 先于 倒 先于 夹")));
    let last = p.readings.last().unwrap();
    assert!(last.title.ends_with("得 5") && last.detail.contains("增 夹 (恒连倍)"));
    refuses(&src.replace(laws, &format!("{laws}{RULE}")), "重订");
    refuses(&ALT.replace("定读「", &format!("{laws}定读「")), "成环");
    refuses(&READ.replace("(甲连乙)夹丙", "(乙连甲)夹丙"), "只可");
}

#[test]
fn a_failed_slot_cannot_silently_select_a_different_claim() {
    let s="篇曰疑。「甲夹乙」者，依次行甲、乙、甲也。句曰「〔甲〕可〔乙〕」，即「先甲而后乙 = 乙」。句曰「〔甲〕夹恒夹恒可〔乙〕」，即「甲 = 乙」。问曰，凡 f 为法，f夹恒夹恒可f乎？";
    refuses(s, "既可依");
    let p = check(&s.replace("f夹恒夹恒可f", "((f夹恒)夹恒)可f")).unwrap();
    assert!(p.readings.last().unwrap().title.starts_with("有反例"));
}

#[test]
fn a_dictionary_alone_can_precede_two_incompatible_choices() {
    let (head, rest) = READ.split_once(RULE).unwrap();
    let first = check(head).unwrap();
    assert!(first.chinese.contains("字联2"));
    assert!(!first.chinese.contains("读法1"));
    for (law, result) in [
        (RULE.to_string(), "得 5"),
        (RULE.replace("(甲连乙)夹丙", "甲连(乙夹丙)"), "得 6"),
    ] {
        let p = check(&format!("{head}续篇曰断。{law}{rest}")).unwrap();
        assert!(p.chinese.starts_with(&first.chinese));
        assert!(p.readings.last().unwrap().title.ends_with(result));
    }
    refuses(&format!("{head}续篇曰空。"), "尚无声明");
    refuses(&format!("{head}凡甲为法，甲，谓之如。续篇曰空。"), "尚无声明");
}
