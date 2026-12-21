//! One authored page, two levels of application, and an actual next use.
use daoli_wen_skin::classical::art::check;

const START: &str = include_str!("../../../web/art_make.txt");
const OTHER: &str = include_str!("../../../web/art_iterate.txt");
const MORE: &str = include_str!("../../../web/art_continue.txt");
const LEVELS: &str = include_str!("../../../web/art_levels.txt");
const SLOTS: &str = include_str!("../../../web/art_slot.txt");
const TWICE: &str = "凡法，施之二次，谓之复。";

fn refuses(s: &str, why: &str) {
    match check(s) {
        Ok(_) => panic!("accepted {s}"),
        Err(msg) => assert!(msg.contains(why), "{msg}"),
    }
}

#[test]
fn a_four_sentence_page_supplies_an_open_map_to_an_arbitrary_next_maker() {
    let p = check(START).unwrap();
    let q = check(OTHER).unwrap();
    assert_eq!((p.face, p.root, &p.chinese), (q.face, q.root, &q.chinese));
    assert_eq!(p.readings.len(), 4);
    assert!(p.chinese.contains("得法3 (理) () : (箭 数 数) := (术重 数 数继)"));
    assert!(p.chinese.contains("核得法3 (理) ([n : 数])"));
    assert!(p
        .chinese
        .contains("核承法4 (理) ([造 : (箭 (箭 数 数) (箭 数 数))] [n : 数])"));
    let next = check(&format!("{START}{MORE}今有一，进四，得五。")).unwrap();
    for t in [
        "数法进四 (理) () : (箭 数 数) := 得法3",
        "(承法4 (术复 数))",
        "(术复 数 数法进四 n)",
        "核得法6",
        "核所得8",
        "(数法进四 (数继 数零))",
    ] {
        assert!(next.chinese.contains(t), "{t}");
    }
    let direct = START.split("所得之法").next().unwrap();
    let next = check(&format!("{direct}{MORE}")).unwrap();
    assert!(next.chinese.contains(":= (术复 数 数法进四)"));
    refuses(&format!("{START}{}", MORE.replace("十一", "十二")), "实得 11");
}

#[test]
fn what_two_twos_hide_three_can_expose() {
    let ordinary = "问曰，凡 f 为法，复(复(f)) 与复[法](复, f)同功乎？";
    assert!(check(&format!("{TWICE}{ordinary}"))
        .unwrap()
        .chinese
        .contains("律问1"));
    let compare = |defs: &str, n: usize| {
        let text = format!("{defs}今有增法，甲途之，得何法？今有增法，乙途之，得何法？");
        let p = check(&text).unwrap();
        assert!(p.chinese.contains("(术复 (箭 境 境) (术参 境) 法0 原)"));
        assert!(p.chinese.contains("例1两止异"));
        assert_eq!(p.readings[5].title, "得法　加 6");
        assert_eq!(p.readings[6].title, format!("得法　加 {n}"));
        p
    };
    let p = compare(LEVELS, 9);
    assert!(p.readings[4].detail.contains("0↦1，1↦0"));
    let swap = LEVELS.replace("二次", "3次").replace("三次", "2次");
    let q = compare(&swap, 8);
    assert!(!q.readings[4].detail.contains("0↦1，1↦0"));
    let symbols = LEVELS
        .replace("参之又复", "凡 f 为法，复(参(f))")
        .replace("以复施于造法参", "凡 f 为法，复[法](参, f)");
    assert_eq!(compare(&symbols, 9).chinese, p.chinese);
}

#[test]
fn a_new_maker_can_itself_be_lifted_and_used_in_a_law() {
    let s = "凡法，施之二次，谓之twice。以twice施于造法twice，谓之四行。
           以twice施于造法四行，谓之再造。「甲²」者，twice(甲)也。
           律曰展开。凡 φ 为法，再造(φ) = 四行(四行(φ))。证曰，展之。
           问曰，凡 f 为法，再造(f) = f²²²²乎？";
    let p = check(s).unwrap();
    assert!(p.chinese.contains("(术twice (箭 境 境) (术四行 境) 法0 原)"));
    assert!(p.chinese.contains("律展开") && p.chinese.contains("律问1"));
    refuses(&format!("{s}以twice施于造法再造，谓之又造。"), "十六步");
}

#[test]
fn same_counts_different_slots_and_shared_holes() {
    let s = format!("{SLOTS}问曰，凡 f 为法，复[法](继(□, □), f) = 复(复(f))乎？");
    let p = check(&s).unwrap();
    assert!(p.chinese.contains("(术继 境 当前法 法1)"));
    assert!(
        p.chinese.contains("律问1") && p.chinese.contains("例2两止异") && p.chinese.contains("律问3")
    );
    assert!(p.readings[5].detail.contains("0 ─f→ 1 ─g→ 0 ─g→ 0"));
    assert!(p.readings[6].detail.contains("同一对括号"));
    refuses(&SLOTS.replace("□, 乙", "甲, 乙"), "□");
    for (s, err) in [
        ("以复施于造法继，谓之错。", "要填 2 法"),
        ("以继施于造法复，谓之错。", "要填 2 法"),
        ("问曰，凡 f 为法，复[法](复(□, f), f) = f 乎？", "要填 1 法"),
        ("问曰，凡 f 为法，复[法](继(□, h), f) = f 乎？", "h"),
        ("今有增法，继之，得何法？", "要填 2 法"),
    ] {
        refuses(&format!("{SLOTS}{s}"), err);
    }
}

#[test]
fn no_guessing_the_kind_or_the_referent() {
    for (s, err) in [
        ("今有新法，重之，得何法？", "尚未定义数法"),
        ("今有重法，复之，得何法？", "一个数法"),
        ("名之曰复。", "相冲"),
        ("名之曰进四。今有增法，进四之，得何法？", "只能施于数"),
        ("名之曰进四。以进四施于造法重，谓之错。", "是数法"),
        ("今有三，施之，得七。名之曰七。", "所指不明"),
        ("今有三十二，施之，得几何？", "32"),
        ("凡法，施之零次，谓之空。", "一至十六"),
        ("凡法，施之十六次，又施之一次，谓之长。", "一至十六"),
        ("凡法，施之一次，又施之一次，又止，谓之误。", "施之"),
    ] {
        refuses(&format!("{START}{s}"), err);
    }
    refuses("篇曰试。今有三，增，得四。有二法焉，一曰增，一曰倍。增者，益其二也。倍者，自加也。今有三，增，得五。","另起一篇");
    refuses(
        &format!("{TWICE}凡法，施之二次，谓之增法。今有增法，复之，得何法？"),
        "相冲",
    );
    refuses(
        &format!("{TWICE}凡法，施之二次，谓之增法。今有增 法，复之，得何法？"),
        "相冲",
    );
    refuses(&format!("{TWICE}所得之法，可复用以造法乎？"), "还没有");
    let p = check(&format!(
        "{START}今有三，施之，得七。所得之法，可复用以造法乎？名之曰行。今有五，行，得九。"
    ))
    .unwrap();
    assert!(p.chinese.contains("核所得8"));
}

#[test]
fn do_not_silently_choose_between_two_complete_readings() {
    let start =
        "凡法，施之二次，谓之复。凡法，施之一次，谓之复施于造法参。凡法，施之三次，谓之参施于造法复。";
    let tail = "，谓之合。今有增法，合之，得何法？";
    refuses(&format!("{start}以复施于造法参施于造法复{tail}"), "两处");
    for (expr, n) in [("复[法](参施于造法复, f)", 9), ("复施于造法参[法](复, f)", 2)] {
        let page = check(&format!("{start}凡 f 为法，{expr}{tail}")).unwrap();
        assert_eq!(page.readings[4].title, format!("得法　加 {n}"));
    }
}

#[test]
fn a_separately_written_unit_can_take_the_names_back_to_numbers_and_across_to_a_lamp() {
    use daoli_wen_li::WenLiLaw;
    use daoli_wen_skin::{admit_source, Skin, SkinSideTable, STEP_BUDGET};
    use daoli_wen_ti::{Fuel, Store};
    const C0: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
    const AGAIN: &str = include_str!("../../../examples/in-use/again.wenz");
    let page = check(&format!("{START}{MORE}")).unwrap();
    let take = |first: &str, second: &str| -> Result<(), String> {
        let mut store = Store::new(WenLiLaw);
        let mut names = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        for unit in [C0, first, second] {
            admit_source(&mut store, &mut names, unit, Skin::Zh, &mut fuel).map_err(|e| e.to_string())?;
        }
        Ok(())
    };
    take(&page.chinese, AGAIN).unwrap();
    let bad = AGAIN.replace("(术复 然否 然反)", "然反");
    assert!(take(&page.chinese, &bad).unwrap_err().contains("灯复其初"));

    // Same names, both routes still agree, but they now advance one.
    let start = START.replace("一次，又施之一次", "一次");
    let more = MORE.replace("得十一。", "得几何？");
    let other = check(&format!("{start}{more}")).unwrap();
    let err = take(&other.chinese, AGAIN).unwrap_err();
    assert!(err.contains("确进十六"), "{err}");
}
