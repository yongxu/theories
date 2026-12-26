//! Break or remove an input, and the answer must be `未` or an error, never `定`.

use daoli_seed::json::{self, Value as V};
use daoli_seed::live_engine::SeedEngine;

fn call(op: u32, req: &V) -> V {
    let out = SeedEngine::new().invoke_op(op, json::stringify(req).as_bytes());
    json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
}

fn ask(op: u32, req: &str) -> V {
    call(op, &json::parse(req).unwrap())
}

fn read(text: &str) -> V {
    let res = call(10, &V::object(&[("text", V::from(text))]));
    assert_eq!(res.get("ok"), Some(&V::Bool(true)), "{text}: {res:?}");
    res
}

fn frames_say(res: &V, word: &str) -> bool {
    json::stringify(res).contains(word)
}

fn assert_refused(res: &V, what: &str) {
    assert_eq!(res.get("ok"), Some(&V::Bool(false)), "{what}: {res:?}");
    assert!(res.str("error_code").is_some(), "{what}: {res:?}");
    assert!(matches!(res.str("verdict"), None | Some("未")), "{what}: {res:?}");
}

#[test]
fn a_theorem_is_never_proved_by_its_own_proof_text() {
    let bodies = [
        "证：由自同，得之。毕。",
        "证：毕。",
        "",
        "证：分甲为枝：或零，定；或继，定；合归。毕。",
        "证：山高水长。毕。",
    ];
    for body in bodies {
        let res = read(&format!("立律曰伪算律：凡甲属自然数，零同一。{body}"));
        assert_eq!(res.str("verdict"), Some("未"), "{body}: {res:?}");
        assert_eq!(res.get("proof_checked"), Some(&V::Bool(false)));
        assert_eq!(res.list("unchecked_claims"), &[V::from("伪算律")][..], "{body}");
        assert!(!frames_say(&res, "证毕"), "{body}: {res:?}");
        assert!(!frames_say(&res, "\"discharged\":true"), "{body}: {res:?}");
    }
    // A later sentence that is fine by itself does not cover the open claim.
    let res = read("立律曰伪算律：凡甲属自然数，零同一。证：得之。毕。\n立定域曰器，具储属自然数。");
    assert_eq!(res.str("verdict"), Some("未"), "{res:?}");
}

#[test]
fn an_unread_sentence_is_listed_and_not_ding() {
    let unread = [
        "山高水长。",
        "施无名法以甲与乙。",
        "施于甲之储为归零。",
        "立先序曰甲。",
        "判隔曰甲。",
        "判隔曰甲与乙，足印不详。",
        "互饲曰甲与乙。",
        "互饲曰甲与乙，增益若干与若干。",
        "对易曰横旋。",
        "对易曰无名甚与无名甚。",
        "扰测曰某态。",
        "序守曰某物。",
        "溯复曰某态。",
        "换位曰某物。",
        "覆甲传为图册，环贯。",
        "立开维曰器开温维，由器开维至温器域，唯于可感器支增温。",
        "立开维曰器开温维。",
        "官使窗生裂蕴。",
        "施探蕴于官使窗。",
        "立喻曰。",
    ];
    for text in unread {
        let res = read(text);
        assert!(!matches!(res.str("verdict"), Some("定" | "闭")), "{text}: {res:?}");
        assert!(
            res.str("verdict") == Some("未") || !res.list("error_codes").is_empty(),
            "{text}: {res:?}"
        );
    }
    let res = read("立定域曰器，具储属自然数。\n山高水长。\n立定域曰皿，具储属自然数。");
    assert_eq!(res.str("verdict"), Some("未"), "{res:?}");
    assert_eq!(res.list("unread_clauses").len(), 1, "{res:?}");
    assert_eq!(read("").str("verdict"), Some("未"));
}

#[test]
fn stated_parts_are_still_judged() {
    let spacelike = "立先序曰甲先于乙。\n立先序曰甲先于丙。\n判隔曰乙与丙，异栏足印。";
    for (text, want) in [
        (spacelike, "定"),
        ("互饲曰甲与乙，增益二分之一与三分之一。", "定"),
        ("互饲曰甲与乙，增益二与一。", "逾"),
        ("对易曰纵旋与纵旋。", "定"),
        ("对易曰横旋与纵旋。", "缺"),
    ] {
        let res = read(text);
        assert_eq!(res.str("verdict"), Some(want), "{text}: {res:?}");
        assert!(res.list("unread_clauses").is_empty(), "{text}: {res:?}");
    }
}

const CARRY: &str = "\
立定域曰质，具重、坚皆属自然数。
立定域曰手，具力属自然数。
立定曰拿，入主属手、客属质，须客之重不逾主之力：施于客之重为主之力。
立定曰我手，属手。
立定曰石，属质。
施拿以我手与石，得逾。";

fn carry(text: &str, valuations: &str) -> V {
    call(
        10,
        &V::object(&[("text", V::from(text)), ("valuations", json::parse(valuations).unwrap())]),
    )
}

#[test]
fn a_quantity_nobody_stated_is_not_made_up() {
    // The text claims `得逾`, and that claim is not evidence for itself.
    let res = read(CARRY);
    assert_eq!(res.str("verdict"), Some("未"), "{res:?}");
    assert!(!frames_say(&res, "9990") && !frames_say(&res, "10000"), "{res:?}");

    // The numbers say `定` and the author says `逾`, so the text as a whole stays open.
    let light = carry(CARRY, r#"{"我手": {"力": "10"}, "石": {"重": "3"}}"#);
    assert_eq!(light.str("verdict"), Some("未"), "{light:?}");
    assert_eq!(light.list("unchecked_claims").len(), 1, "{light:?}");
    let light = carry(&CARRY.replace("得逾", "得定"), r#"{"我手": {"力": "10"}, "石": {"重": "3"}}"#);
    assert_eq!(light.str("verdict"), Some("定"), "{light:?}");
    let heavy = carry(CARRY, r#"{"我手": {"力": "10"}, "石": {"重": "30"}}"#);
    assert_eq!(heavy.str("verdict"), Some("逾"), "{heavy:?}");
    let half = carry(CARRY, r#"{"我手": {"力": "10"}}"#);
    assert_eq!(half.str("verdict"), Some("未"), "{half:?}");

    for bad in [r#"{"石": {"重": "重得很"}}"#, r#"{"石": {"重": null}}"#, r#"{"石": 3}"#, "[]"] {
        assert_refused(&carry(CARRY, bad), bad);
    }
}

#[test]
fn a_condition_that_cannot_be_read_is_not_dropped() {
    let given = r#"{"我手": {"力": "10"}, "石": {"重": "3"}}"#;
    for (from, to) in [
        ("须客之重不逾主之力", "须客之重合乎主之力"),
        ("须客之重不逾主之力", "须客之重不逾主之力且心诚"),
        ("立定曰拿，入", "立定曰拿，细化无名法，入"),
    ] {
        let text = CARRY.replace(from, to);
        assert_ne!(text, CARRY);
        let res = carry(&text, given);
        assert_eq!(res.str("verdict"), Some("未"), "{to}: {res:?}");
        assert!(frames_say(&res, "PRECOND_UNREAD"), "{to}: {res:?}");
    }
    // A bridge nobody declared carries nothing over.
    let text = CARRY.replace("施拿以我手与石", "令怪石为无名映于石，施拿以我手与怪石");
    let res = carry(&text, given);
    assert_eq!(res.str("verdict"), Some("未"), "{res:?}");
}

#[test]
fn op_10_without_text_is_an_error() {
    assert_refused(&ask(10, "{}"), "no text");
    assert_refused(&ask(10, r#"{"txt": "立定域曰器。"}"#), "misspelled text");
    assert_refused(&ask(10, r#"{"text": 5}"#), "text is a number");
}

#[test]
fn ops_15_17_18_judge_only_what_was_sent() {
    let whole: &[(u32, &str)] = &[
        (17, r#"{"mode":"spacelike_claim","events":["甲","乙"],"edges":[],"a":"甲","b":"乙"}"#),
        (17, r#"{"mode":"spacelike_footprints","events":["甲","乙"],"edges":[],
            "action_a":{"event":"甲","read_slots":[],"write_slots":["一"]},
            "action_b":{"event":"乙","read_slots":[],"write_slots":["二"]}}"#),
        (17, r#"{"mode":"proper_time","edges":[["甲","乙"],["乙","丙"]],"a":"甲","b":"乙","c":"丙"}"#),
        (17, r#"{"mode":"cyclic_feedback","g12":"1/2","g21":"1/3"}"#),
        (17, r#"{"mode":"cyclic_feedback","gain_matrix":[["0","1/2"],["1/3","0"]]}"#),
        (18, r#"{"mode":"commute","a":"Z","b":"Z"}"#),
        (18, r#"{"mode":"seq_prod","sqrt_g":"P0","e0":"P0","steps":2}"#),
    ];
    for (op, req) in whole {
        let res = ask(*op, req);
        assert_eq!(res.str("verdict"), Some("定"), "{req}: {res:?}");
        // Take away each input in turn (`events` may be read off the edges, `mode` picks the question).
        let V::Object(fields) = json::parse(req).unwrap() else { unreachable!() };
        for key in fields.keys().filter(|k| *k != "mode" && *k != "events") {
            let mut less = fields.clone();
            less.remove(key);
            assert_refused(&call(*op, &V::Object(less)), &format!("{req} without {key}"));
        }
    }
    let bad: &[(u32, &str)] = &[
        (17, "{}"),
        (18, "{}"),
        (17, r#"{"mode":"spacelike_claim","events":["甲","乙"],"edges":[["甲"]],"a":"甲","b":"乙"}"#),
        (17, r#"{"mode":"spacelike_claim","events":["甲","乙"],"edges":[],"a":"甲","b":"误"}"#),
        (17, r#"{"mode":"cyclic_feedback","gain_matrix":[["0",true],["1","0"]]}"#),
        (17, r#"{"mode":"cyclic_feedback","gain_matrix":[["0","1/2"],["1/3","0"]],"drive":["1"]}"#),
        (18, r#"{"mode":"commute","a":"无名甚","b":"Z"}"#),
        (18, r#"{"mode":"commute","a":[[true,"0"],["0","1"]],"b":"Z"}"#),
        (18, r#"{"mode":"luders_measure","rho":"half_diag"}"#),
        (18, r#"{"mode":"petz_recovery","state_kind":"diag"}"#),
        (18, r#"{"mode":"petz_recovery","state_kind":"diag","prior_p":"若干"}"#),
        (18, r#"{"mode":"commutant_boundary"}"#),
        (15, r#"{"action":"f5_bayes","labels_x":["a"],"labels_y":["b"],"prior":[null],"kernel_rows":[["1"]]}"#),
        (15, r#"{"action":"drift_ladder","from_domain":"器","base_fields":["储"],
            "traces":[{"state_label":"甲","coarse_obs":"同","action_history":[]}]}"#),
        (15, r#"{"action":"intersubjective_mirror","shared_base_dims":[],"agents":[],
            "gluing_cover":{"values":["零","一"],"patches":[{"name":"甲","local_valid":["x"]}],"overlaps":[]}}"#),
        (15, r#"{"action":"intersubjective_mirror","shared_base_dims":[],"agents":[],
            "gluing_cover":{"values":["零","一"],"patches":[{"name":"甲"},{"name":"乙"}],"overlaps":[{"src":0}]}}"#),
    ];
    for (op, req) in bad {
        assert_refused(&ask(*op, req), req);
    }
    // A gain sent as a JSON number counts: it used to be read as 0, and the loop came out stable.
    let res = ask(17, r#"{"mode":"cyclic_feedback","gain_matrix":[[0,2],[1,0]]}"#);
    assert_eq!(res.str("verdict"), Some("逾"), "{res:?}");
}

/// Each text used to pass: a name nobody declared, or a tail nobody read.
#[test]
fn an_undeclared_name_or_unread_part_never_passes() {
    let world = "\
立定域曰器，具储属自然数。
立定域曰手，具力属自然数。
立定曰壶，属器。
立定曰我手，属手。
立定曰守，入靶属器：靶之储同靶之储。
";
    for tail in [
        "天之高。",
        "壶之色。",
        "山高于水。",
        "令甲为乙。",
        "使甲乙。",
        "施守以壹。",
        "施守以壶与我手。",
        "以壶守石。",
        "判隔曰甲与乙。",
        "扰测曰非对角之态。",
        "序守曰天气非不变量。",
        "序守曰不变量。",
        "对易曰甲虫与甲板。",
        "临推演：胡言。",
        "立定曰胡言。",
        "立定曰币，属器之混分布，谓以若干混正与二分之一混反。",
        "立定曰币，属器之混分布，谓以二分之一混正与三分之一混反。",
        "立定曰怪，入靶属器，须山高水长：靶之储同靶之储。",
        "处上格理某，述下格理一曰「甲」。",
        "处上格理二。",
        "立纪年曰元年，隶验证，史源为某书，隶雁。",
        "立开维曰壶开温维，由器开维至温器域，唯于可感器支增温，截面恒保，破盲同器异温，覆验环贯。",
    ] {
        let res = read(&format!("{world}{tail}"));
        assert_eq!(res.str("verdict"), Some("未"), "{tail}: {res:?}");
        let listed = res.list("unread_clauses").len() + res.list("unchecked_claims").len();
        let coded = !res.list("error_codes").is_empty();
        assert!(listed > 0 || coded, "{tail}: {res:?}");
        assert!(!frames_say(&res, "\"promoted_s1\":true"), "{tail}: {res:?}");
    }
    for tail in ["壶之储。", "令甲为壶。", "施守以壶。"] {
        let res = read(&format!("{world}{tail}"));
        assert_eq!(res.str("verdict"), Some("定"), "{tail}: {res:?}");
    }
}

#[test]
fn a_later_good_sentence_does_not_hide_a_bad_one() {
    let good = "\n立定域曰器，具储属自然数。";
    for (bad, want) in [
        ("立先序曰甲先于乙。\n立先序曰乙先于甲。", "悖"),
        ("互饲曰甲与乙，增益二与一。", "逾"),
        ("对易曰横旋与纵旋。", "缺"),
    ] {
        assert_eq!(read(bad).str("verdict"), Some(want), "{bad}");
        assert_eq!(read(&format!("{bad}{good}")).str("verdict"), Some(want), "{bad}");
    }
}

#[test]
fn a_split_needs_two_named_objects_and_an_assertion() {
    let world = "\
立定域曰局，具炭属自然数。
立定曰甲局，属局。
立定曰甲局东，属局。
立定曰乙局，属局。
";
    for (tail, want) in [
        ("由官窗同映甲局与乙局而相异，得官窗生裂蕴。", "缺"),
        ("甲局与乙局无裂蕴。", "未"),
        ("由甲局东得官窗生裂蕴。", "未"),
    ] {
        assert_eq!(read(&format!("{world}{tail}")).str("verdict"), Some(want), "{tail}");
    }
}

#[test]
fn a_cover_glues_only_the_patches_it_names() {
    let world = "\
立定域曰纪，具初、次、终皆属然否。
立定曰子片，入纪属纪，谓纪之初同纪之次。
立定曰丑片，入纪属纪，谓纪之次同纪之终。
";
    for tail in ["覆寅片为图册，环贯。", "覆子片、寅片为图册，环贯。"] {
        assert_eq!(read(&format!("{world}{tail}")).str("verdict"), Some("未"), "{tail}");
    }
}

/// Frames that other calls add to the session are not part of the text's verdict.
#[test]
fn asking_again_after_another_call_gives_the_same_verdict() {
    let mut eng = SeedEngine::new();
    let mut go = |op: u32, req: &str| {
        let out = eng.invoke_op(op, req.as_bytes());
        json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
    };
    let text = r#"{"session_id": "s", "text": "立定域曰器，具储属自然数。"}"#;
    let first = go(10, text);
    assert_eq!(first.str("verdict"), Some("定"));
    let cycle = go(
        17,
        r#"{"session_id": "s", "mode": "validate_causal_poset", "edges": [["a", "b"], ["b", "a"]]}"#,
    );
    assert_ne!(cycle.str("verdict"), Some("定"), "{cycle:?}");
    assert_eq!(go(10, text).str("verdict"), Some("定"));
}

#[test]
fn a_promotion_without_a_checked_proof_keeps_the_effect() {
    let res = read(include_str!("../../../tests/wen4_corpus/09_ranked_exec_promote_yong.wen4"));
    assert_eq!(res.str("verdict"), Some("未"), "{res:?}");
    let wall = json::stringify(res.get("wall_taint").expect("wall"));
    assert!(wall.contains("\"has_eff\":true"), "{wall}");
}

#[test]
fn a_field_of_the_wrong_kind_is_an_error() {
    let text = "立定域曰器，具储属自然数。";
    let res = ask(10, &format!(r#"{{"text": "{text}", "yuan_forbids": "器"}}"#));
    assert_refused(&res, "yuan_forbids");
    let qmat = ask(
        18,
        r#"{"mode": "luders_measure", "rho": [[{"display": "1"}, "0"], ["0", "0"]], "proj0": "P0", "proj1": "P1"}"#,
    );
    assert_refused(&qmat, "a cell with only its display text");
    let unread = ask(16, r#"{"mode": "diff_ring", "expr": {"op": "nope"}}"#);
    assert_refused(&unread, "an expression we cannot read");
}

const VESSEL: &str = "\
立定域曰器，具储属自然数。
立定域曰手，具力属自然数。
立定曰壶，属器。
立定曰我手，属手。
立定曰守，入靶属器：靶之储同靶之储。
立定曰取，入靶属器，须靶之储逾零：靶之储同靶之储。
";

fn assert_open(tail: &str, listed: &str) {
    let res = read(&format!("{VESSEL}{tail}"));
    assert_eq!(res.str("verdict"), Some("未"), "{tail}: {res:?}");
    let open = [res.list("unread_clauses"), res.list("unchecked_claims")].concat();
    assert!(open.iter().any(|c| json::stringify(c).contains(listed)), "{tail}: {res:?}");
}

/// Words after the part that was read are listed, and an outcome the author states is compared.
#[test]
fn words_after_the_part_that_was_read_are_listed() {
    for (tail, listed) in [
        ("施守以壶，然壶已碎。", "然壶已碎"),
        ("施守以壶，不得定。", "不得定"),
        ("施守以壶，得悖也。", "得悖也"),
        ("施守以壶，然壶已碎，得定。", "然壶已碎"),
        ("施守以壶，物理账得悖，规范账亮愿警。", "算得定"),
        ("施守以壶，物理账得悖。", "算得定"),
        ("令甲为壶，而壶已碎。", "而壶已碎"),
        ("令甲为壶，而壶已碎，施守以甲。", "而壶已碎"),
        ("令甲为壶，施守以甲，然甲已碎。", "然甲已碎"),
    ] {
        assert_open(tail, listed);
    }
    for tail in ["施守以壶，得定。", "施守以壶，物理账得定。", "令甲为壶，施守以甲，得定。"] {
        let res = read(&format!("{VESSEL}{tail}"));
        assert_eq!(res.str("verdict"), Some("定"), "{tail}: {res:?}");
    }
}

#[test]
fn a_declaration_lists_the_parts_it_could_not_read() {
    for (tail, listed) in [
        ("立喻曰渠喻，自手至器，契力，列储。", "列储"),
        ("立喻曰渠喻，自手至器，契力，量容若干。", "量容若干"),
        ("立喻曰渠喻，自手至器，契力，映力作储。", "映力作储"),
        ("立映曰渡。", "渡"),
        ("立映曰渡，从手至器。", "从手至器"),
        ("立定曰瓶，属气。", "属气"),
        ("立定曰瓶，属器，已碎。", "已碎"),
        // The object is still known to be a 器, so an operator on it is judged on that.
        ("立定曰瓶，属器，已碎。\n施守以瓶。", "已碎"),
        ("立定曰瓶，属气。\n施守以瓶。", "属气"),
    ] {
        assert_open(tail, listed);
    }
    for tail in ["立定曰数，属自然数。", "立喻曰渠喻，自手至器，契力，裂储，量容十分之一。"] {
        let res = read(&format!("{VESSEL}{tail}"));
        assert_eq!(res.str("verdict"), Some("定"), "{tail}: {res:?}");
    }
}

/// An analogy carries what its source has. It does not fill in a quantity, or a source.
#[test]
fn an_analogy_makes_up_no_quantity_and_no_source() {
    let yu = "立喻曰渠喻，自手至器，契力。\n";
    for tail in ["令渠象为渠喻喻我手。\n施取以渠象。", "令渠象为渠喻喻无名。"] {
        let res = read(&format!("{VESSEL}{yu}{tail}"));
        assert_eq!(res.str("verdict"), Some("未"), "{tail}: {res:?}");
    }
    let res = read(&format!("{VESSEL}{yu}令渠象为渠喻喻我手。"));
    assert_eq!(res.str("verdict"), Some("定"), "{res:?}");
}

#[test]
fn a_numeral_is_read_whole_or_not_at_all() {
    for (gains, want) in [
        ("一〇与二〇", "未"),
        ("一二与零", "未"),
        ("一百五与零", "未"),
        ("零与五", "定"),
        ("二分之一与一百零五分之一", "定"),
        ("一百零五与一", "逾"),
        ("二十万分之一与三十万", "逾"),
        ("一十万分之一与二十万零五", "逾"),
        ("二十万分之一与十九万", "定"),
        ("十二与十分之一", "逾"),
    ] {
        let res = read(&format!("互饲曰甲与乙，增益{gains}。"));
        assert_eq!(res.str("verdict"), Some(want), "{gains}: {res:?}");
    }
}

#[test]
fn a_condition_in_the_body_is_still_a_condition() {
    for body in ["，谓须靶之储逾零", "：须靶之储逾零", "，谓增须靶之储逾零"] {
        let text = format!("{VESSEL}立定曰核，入靶属器{body}。\n施核以壶。");
        assert_eq!(read(&text).str("verdict"), Some("未"), "{body}");
        let full = carry(&text, r#"{"壶": {"储": "2"}}"#);
        assert_eq!(full.str("verdict"), Some("定"), "{body}: {full:?}");
    }
    let text = format!("{VESSEL}立定曰核，入靶属器，谓须山高水长。\n施核以壶。");
    assert_eq!(read(&text).str("verdict"), Some("未"));
}

#[test]
fn op_10_reports_an_option_it_does_not_know() {
    assert_refused(&ask(10, r#"{"text": "立定域曰器。", "yuan_forbid": ["石"]}"#), "yuan_forbid");
    let text = format!("{VESSEL}施守以壶。");
    let req = |forbid: &str| {
        call(10, &V::object(&[
            ("text", V::from(text.as_str())),
            ("source", V::from(text.as_str())),
            ("canon", V::from("05")),
            ("yuan_forbids", V::Array(vec![V::from(forbid)])),
        ]))
    };
    assert_eq!(req("胡").list("unmatched_forbids"), &[V::from("胡")][..]);
    assert!(req("壶").list("unmatched_forbids").is_empty());
}
