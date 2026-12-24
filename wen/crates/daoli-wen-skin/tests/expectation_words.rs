//! Two chapters on words that weigh what was expected against what is so: 「料与此」 and 「微管仲」.
//! They compile, and false sentences about 微 are refused.

use daoli_wen_skin::classical::general::GeneralSession;

const LIAO: &str = include_str!("../../../examples/general/liao_yu_ci.gwen");
const WEI: &str = include_str!("../../../examples/general/wei_guan_zhong.gwen");
const SHI: &str = include_str!("../../../examples/general/shi_intervention.gwen");

/// Compile a chapter, then another chapter that cites it and says `body`.
fn say(chapter: &str, id: &str, body: &str) -> Result<(), String> {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let doc = format!("{chapter}\n篇 USE-IT 「用之」 「UseIt」。\n引 {id}。\n{body}\n");
    let bundle = sess.compile(&doc).map_err(|e| e.to_string())?;
    assert_eq!(bundle.chapters.len(), 2);
    for ch in &bundle.chapters {
        assert!(ch.dual_edition_verified, "{} zh/en editions differ", ch.id);
        assert_eq!(ch.wall_bits, 0, "{} must stay in pure 理", ch.id);
    }
    Ok(())
}

#[test]
fn the_chapter_on_expectation_compiles() {
    say(LIAO, "LIAO-YU-CI", "律曰 引用|cite (境 : 型) (料 : 境 → 理境) (P : 境 → 理境) (h : 必 境 料 P) : 岂 境 料 (反说 境 P) 证 := 必则岂不 境 料 P h。").unwrap();
}

/// Each false sentence is given the proof that would work if it were true. Its opposite is a 律 of the chapter.
#[test]
fn false_sentences_about_wei_are_refused() {
    let without_one = "λ (h : ∃ (x : 人), (皆在 x ∧ ¬ (是管仲 x)) ∧ 管鲍二人 x) => 拆 h 得 (x, a, b)， 拆 a 得 (_, 非)， 非 b";
    let bao_can = "成(鲍叔, 成(成(同反(数零), λ (z : 空) => z), 同反(数零)))";
    let sentences = [
        // Bao can do it too, yet without Guan it is said to fail.
        (format!("律曰 误|bad : ¬ (微 人 皆在 是管仲 (有能者 人 管鲍二人)) 证 := {without_one}。"),
         "律曰 正|good : 微 人 皆在 是管仲 (有能者 人 管鲍二人) 证 := 拆 足而可少 得 (_, 可少)， 可少。"),
        // Only Guan can do it, yet without him it is said to hold.
        (format!("律曰 误|bad : 微 人 皆在 是管仲 (有能者 人 是管仲) 证 := {bao_can}。"),
         "律曰 正|good : ¬ (微 人 皆在 是管仲 (有能者 人 是管仲)) 证 := 拆 眼前同而微异 得 (_, 异)， 拆 异 得 (不成, _)， 不成。"),
        // Either can be spared, so both can.
        (format!("律曰 误|bad : 微 人 皆在 管鲍二人 (有能者 人 管鲍二人) 证 := {bao_can}。"),
         "律曰 正|good : ¬ (微 人 皆在 管鲍二人 (有能者 人 管鲍二人)) 证 := 拆 去一不见去二乃见 得 (_, 余)， 拆 余 得 (_, 不成)， 不成。"),
        // It takes two, yet Guan alone is said to be enough.
        ("律曰 误|bad : 合力 是管仲 证 := 成(同反(数零), 同反(数零))。".to_string(),
         "律曰 正|good : ¬ (合力 是管仲) 证 := 单有管仲不足。"),
    ];
    for (bad, good) in sentences {
        assert!(say(WEI, "WEI-GUAN-ZHONG", &bad).is_err(), "accepted: {bad}");
        say(WEI, "WEI-GUAN-ZHONG", good).unwrap();
    }
}

/// 微 as a case of 使: put 「nothing」 in one place, then let the system run a step.
#[test]
fn without_the_rooster_the_day_still_comes_and_without_the_dawn_it_does_not() {
    let absent = "定义 无|absent (_s : 晨景) : 然否 := 假然。";
    say(SHI, "DAO-SHI-INTERVENTION", &format!("{absent}\n律曰 微鸡|a (s : 晨景) : 景读 天 (任 晨机构 随晨 (使 晨机构 随晨 鸡 无 s)) = 景读 天 (任 晨机构 随晨 (任 晨机构 随晨 s)) 证 := 展。\n律曰 微晨|b (s : 晨景) : 景读 天 (任 晨机构 随晨 (使 晨机构 随晨 晨 无 s)) = 假然 证 := 展。")).unwrap();
    let err = say(SHI, "DAO-SHI-INTERVENTION", &format!("{absent}\n律曰 误|bad (s : 晨景) : 景读 天 (任 晨机构 随晨 (使 晨机构 随晨 鸡 无 s)) = 假然 证 := 展。")).unwrap_err();
    assert!(err.contains("E-GEN-REFL"), "{err}");
}
