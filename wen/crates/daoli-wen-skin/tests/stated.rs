//! 设, 改, 例曰: what a chapter states stands until it ends, and what comes later is about it
//! without saying so again. What the program puts in is what the author would have written
//! out; where a reader could take it in two ways, the text is refused.

use daoli_wen_skin::classical::general::{render_carried, render_chapter_readable, GeneralSession, VerifiedChapter};

const HEAD: &str = "篇 S 「所设」 「Stated」。\n引 通用记法。\n";

/// Fish, one place, the years.
const FISH: &str = "设 鱼 「添」 : Type 0。
设 在 : 数 → 鱼 → 理境。
设 获 : 数 → 鱼 → 理境。
设 今 「原文」 : 数。
定义 有鱼|has_fish : 理境 := ∃ (x : 鱼), 在 今 x。
定义 无鱼|no_fish : 理境 := ¬ 有鱼。
定义 有获|catch : 理境 := ∃ (x : 鱼), 获 今 x。
记法 前缀 明年 〔P〕 := 改 今 为 数继 今; 〔P〕。
记法 前缀 今年 〔P〕 := 改 今 为 今; 〔P〕。
句曰 「〔P〕 则来年 〔Q〕」 := 〔P〕 → (改 今 为 数继 今; 〔Q〕)。
句曰 「来年 〔Q〕 ， 由今 〔P〕」 := 〔P〕 → (改 今 为 数继 今; 〔Q〕)。
";

const PREMISES: &str = "设 今有 「原文」 : 有鱼。\n设 未获 「没说」 : ¬ 有获。\n";

/// The same words, with everything written out.
const FISH_BY_HAND: &str = "定义 有鱼|has_fish (鱼 : Type 0) (在 : 数 → 鱼 → 理境) (今 : 数) : 理境 := ∃ (x : 鱼), 在 今 x。
定义 无鱼|no_fish (鱼 : Type 0) (在 : 数 → 鱼 → 理境) (今 : 数) : 理境 := ¬ (有鱼 鱼 在 今)。
定义 有获|catch (鱼 : Type 0) (获 : 数 → 鱼 → 理境) (今 : 数) : 理境 := ∃ (x : 鱼), 获 今 x。
";

/// No fish next year; a fish this year; none caught.
const ONLY_THIS_YEAR: &str = "成(数, λ (年 : 数) (_ : 数) => 析 年 归 (λ (_ : 数) => 理境) { | 数零 => 真 | 数继 (_m _ih) => 空 }, \
    λ (_ : 数) (_ : 数) => 空, 数零, 成(数零, 真立), \
    成(λ (h : ∃ (x : 数), 空) => 拆 h 得 (_x, 无之)， 无之, λ (h : ∃ (x : 数), 空) => 拆 h 得 (_x, 无之)， 无之))";

fn chapters(body: &str) -> Result<Vec<VerifiedChapter>, String> {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    sess.compile(&format!("{HEAD}{body}\n")).map(|b| b.chapters).map_err(|e| e.to_string())
}

fn chapter(body: &str) -> VerifiedChapter {
    chapters(body).unwrap_or_else(|e| panic!("{body}\n{e}")).swap_remove(0)
}

fn accepted(body: &str) {
    chapter(body);
}

fn refused(body: &str, why: &str) {
    let err = chapters(body).map(|_| ()).expect_err(body);
    assert!(err.contains(why), "{body}\nrefused for another reason: {err}");
}

/// Is the sentence `says` accepted? Its proof is trivial, so only the reading is at stake.
fn says(what: &str) -> String {
    format!("{FISH}律曰 甲|a : ({what}) → 真 证 := λ (_ : _) => 真立。")
}

/// `short` and `long` say the same to the kernel, letter for letter.
fn same(short: &str, long: &str) {
    assert_eq!(chapter(short).root_hex, chapter(long).root_hex, "{short}\n—\n{long}");
}

#[test]
fn what_is_left_unsaid_is_what_one_would_have_written() {
    let premises = "(鱼 : Type 0) (在 : 数 → 鱼 → 理境) (获 : 数 → 鱼 → 理境) (今 : 数) (今有 : 有鱼 鱼 在 今) (未获 : ¬ (有获 鱼 获 今))";
    for (short, long) in [
        ("律曰 甲|a : 有鱼 证 := 今有。", format!("律曰 甲|a {premises} : 有鱼 鱼 在 今 证 := 今有。")),
        ("律曰 甲|a : 真 证 := 真立。", format!("律曰 甲|a {premises} : 真 证 := 真立。")),
        (
            "律曰 甲|a (x : 鱼) : (明年 无鱼) → ¬ (在 (数继 今) x) 证 := λ (无 : 明年 无鱼) (见 : 在 (数继 今) x) => 无 成(x, 见)。",
            format!(
                "律曰 甲|a {premises} (x : 鱼) : (无鱼 鱼 在 (数继 今)) → ¬ (在 (数继 今) x) \
                 证 := λ (无 : 无鱼 鱼 在 (数继 今)) (见 : 在 (数继 今) x) => 无 成(x, 见)。"
            ),
        ),
        (
            "律曰 甲|a : 有鱼 证 := 今有。 律曰 乙|b : 有鱼 证 := 甲。",
            format!("律曰 甲|a {premises} : 有鱼 鱼 在 今 证 := 今有。 律曰 乙|b {premises} : 有鱼 鱼 在 今 证 := 甲 鱼 在 获 今 今有 未获。"),
        ),
        (
            &format!("例曰 甲|a : 明年 无鱼 证 := {ONLY_THIS_YEAR}。"),
            format!(
                "律曰 甲|a : ∃ (鱼 : Type 0), ∃ (在 : 数 → 鱼 → 理境), ∃ (获 : 数 → 鱼 → 理境), ∃ (今 : 数), \
                 (有鱼 鱼 在 今) ∧ ((¬ (有获 鱼 获 今)) ∧ (无鱼 鱼 在 (数继 今))) 证 := {ONLY_THIS_YEAR}。"
            ),
        ),
    ] {
        same(&format!("{FISH}{PREMISES}{short}"), &format!("{FISH_BY_HAND}{long}"));
    }
}

#[test]
fn several_things_change_at_once() {
    let owe = "设 人 : Type 0。 设 债 : 人 → 人 → 理境。 设 借者 : 人。 设 贷者 : 人。
        定义 欠|owes : 理境 := 债 借者 贷者。 记法 前缀 互易 〔P〕 := 改 借者、贷者 为 贷者、借者; 〔P〕。\n";
    accepted(&format!("{owe}律曰 甲|a : 债 贷者 借者 → (互易 欠) 证 := λ (h : _) => h。"));
    refused(&format!("{owe}律曰 甲|a : 债 贷者 贷者 → (互易 欠) 证 := λ (h : _) => h。"), "");
    refused(&format!("{owe}律曰 甲|a : (改 借者、借者 为 贷者、贷者; 欠) → 真 证 := λ (_ : _) => 真立。"), "改了两次");
}

#[test]
fn each_year_in_turn() {
    accepted(&format!("{FISH}律曰 甲|a : (∀ (年 : 数), 改 今 为 年; 有鱼) → (今年 有鱼) 证 := λ (h : ∀ (年 : 数), 改 今 为 年; 有鱼) => h 今。"));
    // The inner 年, a fish, must not take the year that 改 speaks of.
    accepted(&format!(
        "{FISH}定义 在此|here (x : 鱼) : 理境 := 在 今 x。
         律曰 甲|a : (∀ (年 : 数), 改 今 为 年; ∃ (年 : 鱼), 在此 年) → (∀ (t : 数), ∃ (y : 鱼), 在 t y) 证 := λ (h : _) => h。"
    ));
}

#[test]
fn a_word_that_could_go_with_either_is_refused() {
    let unmarked = "没有标明";
    refused(&says("(明年 无鱼) ∧ 有获"), unmarked);
    refused(&says("明年 无鱼 ∧ 有获"), unmarked);
    refused(&format!("{FISH}律曰 甲|a : (明年 无鱼) → 有获 → 真 证 := λ (_ : _) (_ : _) => 真立。"), unmarked);
    accepted(&says("明年 (无鱼 ∧ 有获)"));
    accepted(&says("(明年 无鱼) ∧ (今年 有获)"));
    accepted(&says("有获 ∧ (明年 无鱼)"));
    accepted(&says("(明年 无鱼) ∧ (明年 有获)"));
    accepted(&says("(明年 无鱼) ↔ (明年 (¬ 有鱼))"));
    // The order is that of the text, not that of what a phrase stands for.
    accepted(&says("有获 则来年 无鱼"));
    refused(&says("来年 无鱼 ， 由今 有获"), unmarked);
    refused(&says("(有获 则来年 无鱼) ∧ 有鱼"), unmarked);
}

#[test]
fn a_phrase_that_speaks_of_it_is_held_to_the_same() {
    let see = |what: &str| says(what).replace("律曰", "记法 前缀 见 〔x〕 := 在 今 〔x〕。\n律曰");
    accepted(&see("∀ (x : 鱼), 见 x"));
    accepted(&see("明年 (∀ (x : 鱼), 见 x)"));
    accepted(&see("∀ (x : 鱼) (年 : 数), 改 今 为 年; 见 x"));
    refused(&see("∀ (x : 鱼), (明年 无鱼) ∧ (见 x)"), "没有标明");
    refused(&see("∀ (x : 鱼) (年 : 数), 见 x"), "更近的同类变量「年」");
    // Its own variable is not in the reader's way.
    accepted(&says("∀ (x : 鱼), 曾见 x").replace("律曰", "记法 前缀 曾见 〔x〕 := ∃ (年 : 数), 在 年 〔x〕 ∧ 在 今 〔x〕。\n律曰"));
}

#[test]
fn a_nearer_variable_of_the_same_kind_is_refused() {
    let nearer = "更近的同类变量「年」";
    refused(&says("∀ (年 : 数), 有鱼"), nearer);
    refused(&says("∀ 年, 在 年 = 在 年 ∧ 有鱼"), nearer);
    refused(&says("∀ (P : 数 → 理境), (P = λ (年 : 数) => 有鱼)"), nearer);
    refused(&says("置 年 : 数 为 数零; 有鱼"), nearer);
    refused(&format!("{FISH}律曰 甲|a (年 : 数) : 有鱼 → 真 证 := λ (_ : _) => 真立。"), nearer);
    refused(&format!("{FISH}定义 丙|c (年 : 数) : 理境 := 在 年 = 在 年 ∧ 有鱼。"), nearer);
    accepted(&says("∀ (年 : 数), 改 今 为 年; 有鱼"));
    accepted(&says("∀ (年 : 数), 在 年 = 在 年 ∧ (今年 有鱼)"));
    accepted(&says("∀ (x : 鱼), 有鱼"));
}

#[test]
fn a_stretch_that_is_changed_must_change_as_it_reads() {
    refused(&says("明年 (在 今 = 在 今)"), "是指原来的，还是指改过的");
    refused(&says("明年 (明年 有鱼)"), "再改一次");
    refused(&says("明年 (今年 有鱼)"), "再改一次");
    refused(&says("有获 则来年 (有获 则来年 无鱼)"), "再改一次");
    refused(&says("明年 (真 ∧ 真)"), "没有一处说到它");
    refused(&format!("{FISH}律曰 甲|a (P : 理境) : (明年 (P ∧ 有鱼)) → 真 证 := λ (_ : _) => 真立。"), "不随着改");
    refused(&says("置 旧 : 理境 为 有鱼; 明年 (旧 ∧ 有鱼)"), "不随着改");
    refused(&says("置 旧 : 鱼 → 理境 为 λ (x : 鱼) => 在 今 x; ∀ (x : 鱼), 明年 (旧 x ∧ 有鱼)"), "不随着改");
    let alias = format!("{FISH}定义 此年|this : 数 := 今。\n");
    refused(&format!("{alias}律曰 甲|a : (明年 (在 此年 = 在 此年)) → 真 证 := λ (_ : _) => 真立。"), "这一类东西");
    accepted(&says("置 旧 : 数 为 今; 明年 (有鱼 ∧ (在 旧 = 在 旧))"));
    accepted(&says("∀ (P : 理境), P ∧ (明年 有鱼)"));
}

#[test]
fn a_proof_may_change_a_premise_and_a_statement_may_not() {
    let given = format!("{FISH}设 今有 : 有鱼。 律曰 甲|a : 有鱼 证 := 今有。\n");
    accepted(&format!("{given}律曰 乙|b : (明年 有鱼) → (明年 有鱼) 证 := λ (h : 明年 有鱼) => 改 今、今有 为 数继 今、h; 甲。"));
    // One premise is about another year than the rest: no such law.
    refused(&format!("{given}律曰 乙|b : 明年 有鱼 证 := 改 今 为 数继 今; 甲。"), "E-GEN-KERNEL");
    refused(&format!("{given}律曰 乙|b : (改 今有 为 今有; 真) → 真 证 := λ (_ : _) => 真立。"), "不能改指");
}

#[test]
fn only_names_that_stand_and_mean_one_thing() {
    refused(&format!("{FISH}设 今 : 数。"), "已经设过");
    refused(&format!("{FISH}设 有鱼 : 数。"), "已有定义");
    refused(&format!("{FISH}定义 今|now : 数 := 数零。"), "所设的名字");
    refused(&says("∀ (今 : 数), 今 = 今"), "不能再作变量名");
    refused(&format!("{FISH}设 明 : 数。"), "同一类东西");
    refused("记法 前缀 皆 〔P〕 := ∀ (今 : 数), 〔P〕 今。 设 今 : 数。", "名叫「今」的变量");
    refused(&format!("{FISH}设 丁 : _。"), "写全");
    refused(&format!("{FISH}设 丁 : 今。"), "不是一个型");
    refused(&says("改 丑 为 数零; 真"), "「丑」不是");
    refused("律曰 甲|a : (改 今 为 数零; 真) → 真 证 := λ (_ : _) => 真立。", "没有立着「今」");
    refused("记法 前缀 明年 〔P〕 := 改 今 为 数继 今; 〔P〕。", "还没有立");
    refused(&says("省境(有鱼)"), "省境");
}

#[test]
fn nothing_rests_on_what_is_stated_unseen() {
    refused(&format!("{FISH}设 尽 : 无鱼。 定义 丙|c : 理境 := 尽 = 尽。"), "定义里提到了所设的前提");
    refused(&format!("{FISH}设 尽 : 无鱼。 设 丙 : 尽 = 尽。"), "提到了前提");
    refused(&format!("{FISH}律曰 甲|a : 真 证 := (λ (_ : 有鱼 = 有鱼) => 真立) (恒等)。"), "证明里用到了");
    refused(&format!("{FISH}立据 丙|c : 有鱼。"), "不能承接所设");
    refused(&format!("{FISH}立型 丙|C : Type 0 | 构 丁|d (x : 鱼) : 丙。"), "立型不能承接所设");
}

#[test]
fn an_example_brings_its_own() {
    accepted(&format!("{FISH}{PREMISES}例曰 甲|a : ¬ (明年 有鱼) 证 := {ONLY_THIS_YEAR}。"));
    refused(&format!("{FISH}{PREMISES}例曰 甲|a : 明年 有鱼 证 := {ONLY_THIS_YEAR}。"), "E-GEN-KERNEL");
    refused(&format!("{FISH}{PREMISES}例曰 甲|a : 真 证 := 成(鱼, 在, 获, 今, 今有, 未获, 真立)。"), "不能靠所设");
    refused(&format!("{FISH}{PREMISES}例曰 甲|a (x : 鱼) : 真 证 := 真立。"), "例子自己另取一套");
    refused("例曰 甲|a : 真 证 := 真立。", "还没有所设");
}

#[test]
fn an_example_about_nothing_shows_nothing() {
    let given = "设 甲 : 理境。 设 然 : 甲。 设 不然 : ¬ 甲。 例曰 伪|f (h : 空) : 真 证 := 析 h 归 (λ (_ : 空) => ∃ (P : 理境), P ∧ ((¬ P) ∧ 真)) { }。 律曰 乙|b : 空 证 := 不然 然。";
    assert_eq!(chapter(given).carried.last().unwrap().shown_by, None);
}

#[test]
fn it_ends_with_the_chapter() {
    let next = |body: &str| format!("{FISH}律曰 甲|a : (明年 有鱼) → (明年 有鱼) 证 := λ (h : _) => h。\n\n续篇 S2 「后」 「Next」。\n{body}");
    // A word is an ordinary word from here on, with all its parameters.
    accepted(&next("律曰 乙|b (物 : Type 0) (某 : 数 → 物 → 理境) (今 : 数) : 有鱼 物 某 今 → 有鱼 物 某 今 证 := λ (h : _) => h。"));
    refused(&next("律曰 乙|b : 明年 真 证 := 真立。"), "未绑定名称「明年」");
    // The names are free again, and so are the phrases.
    accepted(&next(
        "设 今 : 数。 设 兽 : Type 0。 设 见 : 数 → 兽 → 理境。 定义 有兽|has_beast : 理境 := ∃ (x : 兽), 见 今 x。
         记法 前缀 明年 〔P〕 := 改 今 为 数继 (数继 今); 〔P〕。
         律曰 乙|b : (明年 有兽) → (∃ (x : 兽), 见 (数继 (数继 今)) x) 证 := λ (h : _) => h。",
    ));
    let sign = "设 物 : Type 0。 设 近 : 物 → 物 → 理境。 记法 中缀 〔x〕 邻 〔y〕 := 近 〔x〕 〔y〕。";
    accepted(&format!(
        "{sign} 定读 邻 先于 ∧。 律曰 甲|a (x : 物) : x 邻 x ∧ x 邻 x → 真 证 := λ (_ : _) => 真立。\n\n续篇 S2 「后」 「Next」。\n\
         记法 中缀 〔P〕 邻 〔Q〕 := 〔P〕 → 〔Q〕。 定读 ∧ 先于 邻。 律曰 乙|b (P : 理境) : P ∧ P 邻 P 证 := λ (h : P ∧ P) => 拆 h 得 (p, _q)， p。"
    ));
}

#[test]
fn a_refused_text_leaves_nothing_standing() {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let doc = |body: &str| format!("{HEAD}{body}\n");
    sess.compile(&doc(&format!("{FISH}律曰 甲|a : 有鱼 证 := 真立。"))).unwrap_err();
    sess.compile(&doc("律曰 甲|a (今 : 数) : 今 = 今 证 := 展。")).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn the_whole_can_be_read() {
    let ch = chapter(&format!(
        "{FISH}{PREMISES}律曰 甲|a : 有鱼 证 := 今有。 例曰 乙|b : 明年 无鱼 证 := {ONLY_THIS_YEAR}。
         律曰 丁|d : 有鱼 证 := 甲。 例曰 戊|e (n : 数) : 明年 无鱼 证 := {ONLY_THIS_YEAR}。
         设 别 「添」 : 有鱼 → 有鱼。 律曰 丙|c : (明年 有鱼) → (明年 有鱼) 证 := λ (h : _) => h。"
    ));
    let note = |name: &str| ch.carried.iter().find(|n| n.name == name).unwrap();
    let (a, b, c) = (note("甲"), note("乙"), note("丙"));
    assert_eq!(a.takes, ["鱼", "在", "获", "今", "今有", "未获"]);
    assert_eq!((a.restates.as_deref(), a.shown_by.as_deref()), (Some("今有"), Some("乙")));
    assert_eq!(a.unused, ["未获"]);
    // 丁 hands 未获 on to 甲, which does not need it.
    assert_eq!((note("丁").takes.len(), &note("丁").unused), (6, &a.unused));
    assert!(b.whole.contains("∃ (今 : 数), 有鱼 鱼 在 今 ∧ ¬有获 鱼 获 今 ∧ 无鱼 鱼 在 (数继 今)"), "{}", b.whole);
    // The example came before 别 was stated, so it says nothing of the three together.
    assert_eq!((c.restates.as_deref(), c.shown_by.as_deref()), (None, None));
    assert!(c.whole.ends_with(": 有鱼 鱼 在 (数继 今) → 有鱼 鱼 在 (数继 今)。"), "{}", c.whole);
    let shown = render_carried(&ch);
    for line in ["所论 今 : 数　出处：原文", "前提 未获 : ¬有获 鱼 获 今　出处：没说", "证明没有提到：未获（没说）", "见例 乙"] {
        assert!(shown.contains(line), "{line}\n{shown}");
    }
    assert_eq!(render_carried(&chapter("定义 甲|a : 数 := 数零。")), "");
}

#[test]
fn what_is_printed_compiles_to_the_same() {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let body = format!("{FISH}{PREMISES}律曰 甲|a : (明年 有鱼) → 有获 = 有获 证 := λ (_ : _) => 展。");
    refused(&body, "没有标明");
    let body = body.replace("有获 = 有获", "(今年 (有获 = 有获))");
    let bundle = sess.compile(&format!("{HEAD}{body}\n")).unwrap_or_else(|e| panic!("{e}"));
    let text = render_chapter_readable(&bundle.chapters[0], sess.notations(), sess.prec()).unwrap();
    let (_, text) = text.split_once("。\n").unwrap();
    assert_eq!(chapter(text).root_hex, bundle.chapters[0].root_hex, "{text}");
}
