//! Read the actual calls in C0, where even equal execution orders must
//! preserve the grouping the author was shown.
use daoli_wen_skin::{classical::art::check, parse_term, parse_wenz, Skin, Term};
use std::collections::BTreeSet;

const FIVE: &str = include_str!("../../../web/art_five.txt");
const JOIN: &str = "篇曰全读。「甲连乙」者，先甲而后乙也。";

fn app(t: &Term) -> (&str, &[Term]) {
    let Term::App { head, args } = t else {
        panic!("{t:?}")
    };
    match head.as_ref() {
        Term::Ident(name) | Term::Inst { name, .. } => (name, args),
        _ => panic!("{head:?}"),
    }
}

fn shape(t: &Term) -> String {
    match t {
        Term::Ident(n) => match n.as_str() {
            "法0" | "例1术0" => "f".into(),
            "法1" | "例1术1" => "g".into(),
            "法2" => "h".into(),
            _ => panic!("{n}"),
        },
        Term::Fun { body, .. } => shape(body),
        _ => {
            let (name, [_, a, b, _]) = app(t) else {
                panic!("{t:?}")
            };
            let sign = match name {
                "字联1" => "连",
                "字联2" => "倒",
                _ => panic!("{name}"),
            };
            format!("({} {sign} {})", shape(a), shape(b))
        }
    }
}

#[test]
fn only_the_middle_of_five_differs_and_the_witness_uses_that_tree() {
    let p = check(FIVE).unwrap();
    let q = p.readings.iter().find(|r| r.title.starts_with("有反例")).unwrap();
    let trees = [
        "(((f 连 g) 倒 f) 连 g)",
        "((f 连 (g 倒 f)) 连 g)",
        "((f 连 g) 倒 (f 连 g))",
        "(f 连 ((g 倒 f) 连 g))",
        "(f 连 (g 倒 (f 连 g)))",
    ];
    let mut lines = q.detail.lines();
    assert_eq!(lines.next(), Some("共 5 种读法。"));
    for (k, tree) in trees.iter().enumerate() {
        let word = if k == 2 {
            "f → g → f → g"
        } else {
            "f → f → g → g"
        };
        assert_eq!(lines.next().unwrap(), format!("第{}读　{tree}　{word}", k + 1));
    }
    assert_eq!(lines.next(), Some("左取第1读，右取第3读。"));
    let units = parse_wenz(&p.chinese, Skin::Zh).unwrap();
    let witness = units[0].decls.iter().find(|d| d.name.zh == "例1两止异").unwrap();
    let ("非", [eq]) = app(&witness.ty) else { panic!() };
    let ("同", [_, a, b]) = app(eq) else { panic!() };
    assert_eq!(shape(a), trees[0]);
    assert_eq!(shape(b), trees[2]);

    let end = ("施行　得 12", "1 ─增→ 2 ─增→ 3 ─倍→ 6 ─倍→ 12");
    let middle = ("施行　得 10", "1 ─增→ 2 ─倍→ 4 ─增→ 5 ─倍→ 10");
    let trials: Vec<_> = p
        .readings
        .iter()
        .filter(|r| r.title.starts_with("施行"))
        .map(|r| (r.title.as_str(), r.detail.as_str()))
        .collect();
    assert_eq!(trials, [end, end, middle]);
}

#[test]
fn fourteen_distinct_call_trees_agree_at_every_point() {
    let p = check(&format!(
        "{JOIN}问读曰，凡 f、g、h 皆为法，f连g连h连f连g，各读同功乎？"
    ))
    .unwrap();
    let q = p.readings.last().unwrap();
    assert_eq!(q.title, "各读同功");
    let mut lines = q.detail.lines();
    assert_eq!(lines.next(), Some("共 14 种读法。"));
    let units = parse_wenz(&p.chinese, Skin::Zh).unwrap();
    let laws: Vec<_> = units[0]
        .decls
        .iter()
        .filter(|d| d.name.zh.starts_with("律问1读"))
        .collect();
    assert_eq!(laws.len(), 14);
    let flat = parse_term("(法1 (法0 (法2 (法1 (法0 原)))))", Skin::Zh).unwrap();
    let mut seen = BTreeSet::new();
    for (k, law) in laws.iter().enumerate() {
        let n = k + 1;
        assert_eq!(law.name.zh, format!("律问1读{n}"));
        let ("同", [_, actual, expected]) = app(&law.ty) else {
            panic!()
        };
        assert_eq!(expected, &flat);
        let tree = shape(actual);
        assert_eq!(tree.matches(" 连 ").count(), 4);
        assert_eq!(
            tree.chars().filter(char::is_ascii_alphabetic).collect::<String>(),
            "fghfg"
        );
        assert_eq!(lines.next().unwrap(), format!("第{n}读　{tree}"));
        assert!(seen.insert(tree), "repeated call tree in {}", law.name.zh);
    }
    assert_eq!(lines.next(), Some("各读依次施行　f → g → h → f → g"));
    assert!(lines.next().is_none());
}

fn refuses(s: &str, why: &str) {
    match check(s) {
        Ok(_) => panic!("accepted {s}"),
        Err(e) => assert!(e.contains(why), "{s} — {e}"),
    }
}

#[test]
fn only_outer_cuts_vary_and_each_operand_must_already_be_readable() {
    let ask = |body: &str| format!("{JOIN}问读曰，凡 f、g 皆为法，{body}，各读同功乎？");
    for (body, why) in [
        ("f连g", "二至四"),
        ("f连g连f连g连f连g", "二至四"),
        ("f连g连", "少了一法"),
        ("f连连g", "少了一法"),
        ("若f = g，则f连g连f", "前提"),
        ("先f而后g连f连g", "括号"),
        ("依次行f、g连f连g", "括号"),
        ("f连g、f之继连g", "括号"),
        ("(f连g连f)连g连f", "尚未约定"),
        ("(f连g)连f", "二至四"),
        ("(f连g连f", "少了右括号"),
    ] {
        refuses(&ask(body), why);
    }
    let p = check(&ask("（先f而后g）连（依次行g、f）连f")).unwrap();
    let q = p.readings.last().unwrap();
    assert!(q.detail.contains("共 2 种读法。") && q.detail.contains("f → g → g → f → f"));
}

#[test]
fn an_early_counterexample_cannot_hide_a_later_overflow() {
    // Lengths start at 9 and 11, but the right fold takes 31 steps.
    let start = "篇曰试。「甲叠乙」者，依次行甲、乙、乙也。问读曰，凡 f 为法，";
    for body in ["f叠f叠f叠f叠f", "恒叠恒叠恒叠恒叠恒"] {
        refuses(&format!("{start}{body}，各读同功乎？"), "十六");
    }
}
