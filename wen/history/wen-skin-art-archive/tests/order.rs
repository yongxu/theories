//! The same observed trajectories can support incompatible answers at a new input.
use daoli_wen_skin::classical::art::check;

const ORDER: &str = include_str!("../../../web/art_order.txt");
const ALTERED: &str = include_str!("../../../web/art_altered.txt");
const NOTATION: &str = include_str!("../../../web/art_notation.txt");
const RULES: &str = "有二法焉，一曰增，一曰倍。增者，益其一也。倍者，自加也。";
const QUESTION: &str = "凡数，其序皆不可易乎？";

fn refuses(text: &str, reason: &str) {
    match check(text) {
        Ok(_) => panic!("accepted {text}"),
        Err(msg) => assert!(msg.contains(reason), "{msg}"),
    }
}

#[test]
fn the_original_prose_is_a_complete_page_and_the_extra_question_is_a_new_law() {
    let p = check(ORDER.split_once(QUESTION).unwrap().0).unwrap();
    for claim in [
        "核所得4",
        "核所得5",
        "此处异5",
        "非恒同5",
        "各有增6",
        "结语6 (理) () : (合",
    ] {
        assert!(p.chinese.contains(claim), "{claim}")
    }
    assert!(!p.chinese.contains("恒异"));
    assert!(p.chinese.contains("所从5 (理) () : 数 := 所从4"));
    let all = check(ORDER).unwrap();
    assert!(all.chinese.contains("恒异7") && all.chinese.contains("恒差7"));
    assert!(
        all.chinese.contains("(@ 数归 零)") && all.readings.last().unwrap().detail.contains("前路恒多 1")
    );
    let reversed = check(
        &ORDER
            .replace("先增而后倍，得八", "先倍而后增，得七")
            .replace("易其次，得七", "易其次，得八"),
    )
    .unwrap();
    assert!(reversed.readings.last().unwrap().detail.contains("后路恒多 1"));
}

#[test]
fn notation_reaches_the_same_nodes_but_reversing_composition_breaks_the_eight() {
    let p = check(ORDER).unwrap();
    for text in [
        NOTATION.to_owned(),
        NOTATION.replace("double ∘ inc", "inc then double"),
    ] {
        let m = check(&text).unwrap();
        assert_eq!(p.face, m.face);
        assert_eq!(p.root, m.root);
    }
    refuses(&NOTATION.replace("乙 ∘ 甲」", "甲 ∘ 乙」"), "实得 7");
    let text = "篇曰承前。凡甲、乙皆为法，先甲而后乙，谓之继。";
    let p = check(&format!("{text}{}", ORDER.replace("先增而后倍", "增、倍之继"))).unwrap();
    assert!(p.chinese.contains("术继 数 数法0 数法1 所从6"));
}

#[test]
fn the_change_below_two_is_invisible_at_three_but_not_at_one() {
    let p = check(ORDER).unwrap();
    let other = check(ALTERED).unwrap();
    for j in 3..6 {
        assert_eq!(p.readings[j].detail, other.readings[j].detail);
    }
    assert!(other.chinese.contains("非恒异7"));
    assert!(other.chinese.contains("此处同7"));
    assert!(other.readings[6].detail.contains("1 ─倍→ 3 ─增→ 4"));
    assert!(other.readings[6].detail.contains("1 ─增→ 2 ─倍→ 4"));
    assert_ne!(p.face, other.face);
    // With a different cutoff the only counterexample is zero.
    let zero = check(&ALTERED.replace("益其二", "益其一")).unwrap();
    assert!(zero.readings[6].title.contains("从 0 起"));
}

#[test]
fn below_the_cutoff_every_exception_is_checked_and_the_tail_is_lifted() {
    // The two orders differ even at the exceptional input zero, in the opposite direction.
    let t = format!(
        "{}今有三，先增而后倍，得八。易其次，得七。{QUESTION}",
        RULES.replace("倍者，自加", "倍者，不足一则益其二，余则自加")
    );
    let p = check(&t).unwrap();
    assert!(p.chinese.contains("恒异6 (理)") && p.chinese.contains("此处异601"));
    let upper = check(&t.replace("不足一则益其二", "不足八则自加")).unwrap();
    assert!(upper.chinese.contains("此处异608"));
    assert!(upper.chinese.contains("恒异6 (理)"));
}

#[test]
fn resolving_a_pronoun_keeps_its_origin_even_for_equal_numbers() {
    let simple = format!("{RULES}今有三，先增而后倍，得八。");
    let p = check(&format!("{simple}以其所得，增，得九。")).unwrap();
    assert!(p.chinese.contains("所从5 (理) () : 数 := 所得4"));
    let both = format!("{simple}易其次，得七。");
    refuses(&format!("{both}以其所得，增，得几何？"), "取前者所得");
    refuses(&format!("{both}易其次，得几何？"), "已有两路");
    let same =
        ALTERED.split("今有").next().unwrap().to_owned() + "今有一，先增而后倍，得四。易其次，得四。";
    refuses(&format!("{same}以其所得，增，得五。"), "两个所得");
    for (r, j) in [("前", 4), ("后", 5)] {
        let p = check(&format!("{same}取{r}者所得，增，得五。")).unwrap();
        assert!(p.chinese.contains(&format!("所从6 (理) () : 数 := 所得{j}")));
    }
    // There must be no earlier conclusion: its duplicate guard would
    // otherwise hide a mistaken reference to 3 after the witness at 1.
    let short = ALTERED.replace("故二法虽同有所增，其序不可易也。", "");
    refuses(&format!("{short}故于此数，其序不可易也。"), "重新点明");
    refuses(&format!("{short}故于此数，其序可易也。"), "重新点明");
    refuses(&format!("{ALTERED}取前者所得，增，得九。"), "重新点明");
    check(&format!(
        "{ALTERED}今有一，先增而后倍，得四。易其次，得四。故于此数，其序可易也。"
    ))
    .unwrap();
}

#[test]
fn a_valid_order_difference_does_not_excuse_a_false_clause() {
    refuses(
        &format!("{RULES}今有零，先增而后倍，得二。易其次，得一。故二法虽同有所增，其序不可易也。"),
        "仍得 0",
    );
    refuses(&ORDER.replace("得七", "得八"), "实得 7");
    refuses(&ORDER.replace("益其一", "益其二"), "实得 10");
    refuses(&ORDER.replace("得七", "得07"), "正写");
    refuses(&ORDER.replace("自加", "不足二则益其二"), "其余");
    refuses(&format!("{RULES}今有三，增，得四。易其次，得几何？"), "各一次");
    refuses(&format!("{RULES}易其次，得七。"), "所指");
    refuses(
        &format!("{RULES}今有三，先增而后增，得五。易其次，得几何？"),
        "各一次",
    );
    refuses(&format!("{RULES}今有十七，倍，得几何？"), "32");
    refuses("有二法焉，一曰增，一曰倍。增者，益其一也。", "尚未定义");
    refuses(&format!("{ORDER}不应忽略。"), "重新点明");
}
