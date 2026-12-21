//! The author's maps survive the chapter boundary. Trial pronouns expire.
use daoli_wen_skin::classical::art::check;

const ORDER: &str = include_str!("../../../web/art_order.txt");
const ALTERED: &str = include_str!("../../../web/art_altered.txt");
const PLUS_TWO: &str = "有二法焉，一曰增，一曰倍。增者，益其二也。倍者，自加也。";
const TWICE: &str = "凡甲为法，先甲而后甲，谓之复。";

fn refuses(text: &str) {
    assert!(check(text).is_err(), "accepted {text}");
}

#[test]
fn the_same_question_must_not_change_from_five_to_four() {
    let ask = "今有三，增，得几何？";
    let page = check(&format!("{PLUS_TWO}{ask}续篇曰再算。{ask}")).unwrap();
    let (first, next) = page.chinese.split_once("(子 篇再算\n").unwrap();
    assert!(first.contains("所得4 (理) () : 数 := (数法0 所从4)"));
    assert!(next.contains("所得6 (理) () : 数 := (数法0 所从6)"));
    assert!(page.readings[3].detail.contains("3 ─增→ 5"));
    assert!(page.readings[5].detail.contains("3 ─增→ 5"));
    refuses(&format!("{PLUS_TWO}{ask}续篇曰再算。今有三，增，得四。"));
}

#[test]
fn the_same_continuation_agrees_at_three_and_diverges_at_one() {
    let tail = "续篇曰再算。今有三，先增而后倍，得八。易其次，得七。今有一，先增而后倍，得四。";
    for (book, trace, proof, wrong) in [
        (ORDER, "1 ─倍→ 2 ─增→ 3", "此处异12", "四"),
        (ALTERED, "1 ─倍→ 3 ─增→ 4", "此处同12", "三"),
    ] {
        let original = check(book).unwrap();
        let page = check(&format!("{book}{tail}易其次，得几何？")).unwrap();
        let next = page.chinese.strip_prefix(&original.chinese).unwrap();
        assert!(next.contains("所得11 (理) () : 数 := (数法1 (数法0 所从11))"));
        assert!(next.contains("所得12 (理) () : 数 := (数法0 (数法1 所从12))"));
        assert!(next.contains(proof));
        assert!(page.readings.last().unwrap().detail.contains(trace));
        refuses(&format!("{book}{tail}易其次，得{wrong}。"));
    }
}

#[test]
fn a_new_operation_takes_the_old_map_by_name_in_either_slot() {
    let swapped = "有二法焉，一曰倍，一曰增。倍者，自加也。增者，益其二也。";
    let renamed = swapped.replace('增', "添");
    let cases = [
        (PLUS_TWO, "增", 0),
        (swapped, "增", 1),
        (renamed.as_str(), "添", 1),
    ];
    for (book, name, slot) in cases {
        let text = format!("{book}续篇曰再算。{TWICE}今有一，复({name})，得几何？");
        let page = check(&text).unwrap();
        let next = page.chinese.split_once("(子 篇再算\n").unwrap().1;
        assert!(next.contains(&format!("所得6 (理) () : 数 := (术复 数 数法{slot} 所从6)")));
        let trace = format!("1 ─{name}→ 3 ─{name}→ 5");
        assert!(page.readings.last().unwrap().detail.contains(&trace));
    }
    refuses(&format!("{renamed}续篇曰再算。今有一，增，得几何？"));
    refuses(&format!("{PLUS_TWO}续篇曰再算。{TWICE}今有增法，复之，得何法？"));
    refuses(&format!("{PLUS_TWO}续篇曰再算。凡甲为法，先甲而后甲，谓之增。"));
    refuses(&format!("{PLUS_TWO}续篇曰再算。{ORDER}"));
}

#[test]
fn a_trial_can_only_be_resumed_in_its_own_chapter() {
    let one = format!("{PLUS_TWO}今有三，先增而后倍，得十。");
    let both = format!("{one}易其次，得八。");
    for (start, resume) in [
        (&one, "以其所得，增，得十二。"),
        (&one, "易其次，得八。"),
        (&both, "取前者所得，增，得十二。"),
        (&both, "取后者所得，增，得十。"),
    ] {
        check(&format!("{start}{resume}")).unwrap();
        refuses(&format!("{start}续篇曰再算。{resume}"));
    }
}

#[test]
fn a_new_sign_cannot_capture_part_of_an_inherited_name() {
    let src = PLUS_TWO.replace('增', "回增");
    let p = check(&format!("{src}续篇曰核。今有三，回增，得五。")).unwrap();
    assert!(p.readings.last().unwrap().detail.contains("3 ─回增→ 5"));
    refuses(&format!(
        "{src}续篇曰核。「回甲」者，先甲而后甲也。今有三，回增，得几何？"
    ));
    let e = check(&format!("{src}续篇曰核。今有回增法，复之，得何法？"))
        .err()
        .unwrap();
    assert!(e.contains("今有一，回增，得几何？"), "{e}");
}
