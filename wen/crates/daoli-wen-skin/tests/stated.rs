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
            "律曰 甲|a (x : 鱼) : (明年 无鱼) → (今年 (¬ (在 (数继 今) x))) 证 := λ (无 : 明年 无鱼) (见 : 在 (数继 今) x) => 无 成(x, 见)。",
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
    // Of an arbitrary P there is nothing to mistake.
    accepted(&format!("{FISH}律曰 甲|a (P : 理境) : (明年 (P ∧ 有鱼)) → 真 证 := λ (_ : _) => 真立。"));
    refused(&says("置 旧 : 理境 为 有鱼; 明年 (旧 ∧ 有鱼)"), "不随着改");
    refused(&says("置 旧 : 鱼 → 理境 为 λ (x : 鱼) => 在 今 x; ∀ (x : 鱼), 明年 (旧 x ∧ 有鱼)"), "不随着改");
    let alias = format!("{FISH}定义 此年|this : 数 := 今。\n");
    refused(&format!("{alias}律曰 甲|a : (明年 (在 此年 = 在 此年)) → 真 证 := λ (_ : _) => 真立。"), "另一个叫法");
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
    refused(&format!("{FISH}设 丁 : _。"), "要写出来");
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
         律曰 乙|b : (明年 有兽) → (改 今 为 今; ∃ (x : 兽), 见 (数继 (数继 今)) x) 证 := λ (h : _) => h。",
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
         律曰 丁|d : 有鱼 证 := 甲。 例曰 戊|e (p : 理境) : 明年 无鱼 证 := {ONLY_THIS_YEAR}。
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
    for line in ["所论 今 : 数　出处：原文", "前提 未获 : ¬有获 鱼 获 今　出处：没说", "证明没有用到：未获（没说）", "见例 乙"] {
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

/// The names of the parameters in `s` that are written in ( ), and what comes after all of them.
fn params(s: &str) -> (Vec<&str>, &str) {
    let (mut names, mut rest) = (Vec::new(), s.trim_start());
    while rest.starts_with(['(', '{']) {
        let mut deep = 0;
        let end = rest.find(|c| {
            deep += i32::from(matches!(c, '(' | '{')) - i32::from(matches!(c, ')' | '}'));
            deep == 0
        });
        let (one, more) = rest.split_at(end.unwrap() + 1);
        names.extend(one.strip_prefix('(').map(|one| one.split(':').next().unwrap().trim()));
        rest = more.trim_start();
    }
    (names, rest)
}

/// What the expansion of `body` says is compiled in a chapter where nothing is stated: a word
/// must be what it is said to stand for, and a law must prove what it is said to state.
fn reads_back(body: &str) {
    let mut checks = String::new();
    let notes = chapter(body).carried;
    for (k, note) in notes.iter().enumerate() {
        let (_, says) = note.whole.trim_end_matches('。').split_once(' ').unwrap();
        let (names, rest) = params(says);
        let own = &says[..says.len() - rest.len()];
        let (word, says) = (format!("{} {}", note.name, names.join(" ")), rest.trim_start_matches(':'));
        checks += &match note.kind.as_str() {
            "定义" => format!("律曰 核{k}|c{k} {own} : (({}) = ({word})) 证 := 展。\n", says.split_once(":=").unwrap().1),
            _ => format!("律曰 核{k}|c{k} {own} : {says} 证 := {word}。\n"),
        };
    }
    assert!(!notes.is_empty());
    accepted(&format!("{body}\n续篇 S2 「核」 「Check」。\n{checks}"));
}

#[test]
fn the_expansion_compiles_to_what_it_expands() {
    let (_, page) = include_str!("../../../examples/general/jie_ze_er_yu.gwen").split_once("引 通用记法。").unwrap();
    reads_back(page);
    reads_back(&format!("{FISH}{PREMISES}律曰 甲|a (x : 鱼) : (明年 无鱼) → (今年 (¬ (在 (数继 今) x))) 证 := λ (无 : 明年 无鱼) (见 : 在 (数继 今) x) => 无 成(x, 见)。 例曰 乙|b : 明年 无鱼 证 := {ONLY_THIS_YEAR}。"));
    for what in ["∀ (年 : 数), 改 今 为 年; (丰收 → 明年 丰收)", "∃ (几 : 数), 几 年后 (丰收 ∧ 其贫)", "贫 (几年后 3) 甲 → ∀ (某 : 人), 改 甲 为 某; 有欠"] {
        reads_back(&debts(what));
    }
}

/// The laws `short` and `long`, over the same words, say the same.
fn reads_as(what: &str, params: &str, long: &str) {
    let law = |params: &str, what: &str| format!("律曰 甲|a {params} : ({what}) → 真 证 := λ (_ : _) => 真立。");
    same(&format!("{FISH}{}", law("", what)), &format!("{FISH_BY_HAND}{}", law(params, long)));
}

#[test]
fn next_year_is_counted_from_the_year_at_hand() {
    let from = "从所设的「今」算起";
    refused(&says("∀ (年 : 数), 明年 有鱼"), from);
    refused(&says("∀ 年, 在 年 = 在 年 ∧ (明年 有鱼)"), from);
    refused(&says("∀ (年 : 数), (∀ (x : 鱼), 获 年 x) 则来年 无鱼"), from);
    // 年年, where one may go on from each year.
    let (fish, params) = ("(鱼 : Type 0) (在 : 数 → 鱼 → 理境)", "(鱼 : Type 0) (在 : 数 → 鱼 → 理境) (今 : 数)");
    reads_as("∀ (年 : 数), 改 今 为 年; (有鱼 → 明年 有鱼)", fish, "∀ (年 : 数), 有鱼 鱼 在 年 → 有鱼 鱼 在 (数继 年)");
    reads_as("∀ (年 : 数), 改 今 为 今; 明年 有鱼", params, "∀ (年 : 数), 有鱼 鱼 在 (数继 今)");
    reads_as("∀ (年 : 数), 改 今 为 数继 今; 有鱼", params, "∀ (年 : 数), 有鱼 鱼 在 (数继 今)");
    refused(&says("∀ (年 : 数), 改 今 为 年; 明年 (明年 有鱼)"), "再改一次");
}

#[test]
fn one_year_is_not_counted_from_another_in_passing() {
    let again = "又从「今」算起";
    refused(&says("(改 今 为 数零; 有鱼) ∧ 明年 无鱼"), again);
    refused(&says("(明年 无鱼) ∧ (改 今 为 数继 (数继 今); 有鱼)"), again);
    refused(&says("∀ (年 : 数), (改 今 为 年; 有获) → (改 今 为 数继 今; 无鱼)"), again);
    refused(&says("(明年 有鱼) 则来年 无鱼"), again);
    accepted(&says("(明年 有鱼) ∧ (明年 无鱼) ∧ (明年 有获)"));
    accepted(&says("(改 今 为 数零; 有鱼) ∧ (改 今 为 今; 明年 无鱼)"));
}

#[test]
fn what_a_phrase_says_of_another_year_does_not_lead_on() {
    let phrase = |what: &str| says(what).replace("律曰", "句曰 「来年无鱼 ， 〔P〕」 := (改 今 为 数继 今; 无鱼) ∧ 〔P〕。\n律曰");
    refused(&phrase("来年无鱼 ， 有获"), "没有标明");
    accepted(&phrase("来年无鱼 ， 改 今 为 今; 有获"));
    // A mark after its sentence would go with the last part of it only.
    let after = |how: &str| says("有鱼 ∧ 有获 于明年").replace("律曰", &format!("{how} := 改 今 为 数继 今; 〔P〕。\n律曰"));
    refused(&after("记法 后缀 〔P〕 于明年"), "请改用「句曰");
    refused(&after("句曰 「〔P〕 于明年」"), "请照本意加括号");
}

#[test]
fn a_name_said_outright_is_no_clearer_than_a_word_that_carries_it() {
    let king = "设 人 : Type 0。 设 仁 : 人 → 理境。 设 王 : 人。\n";
    let says = |what: &str| {
        format!("{king}记法 前缀 易主后 〔P〕 := ∀ (新 : 人), 改 王 为 新; 〔P〕。 定义 王仁|good : 理境 := 仁 王。
                 律曰 甲|a : ({what}) → 真 证 := λ (_ : _) => 真立。")
    };
    refused(&says("(易主后 王仁) ∧ 仁 王"), "又直说「王」");
    refused(&says("(易主后 王仁) ∧ 王仁"), "后面的「王仁」也说到「王」");
    accepted(&says("仁 王 ∧ (易主后 王仁)"));
    accepted(&says("(易主后 王仁) ∧ (改 王 为 王; 仁 王)"));
}

#[test]
fn every_thing_that_one_says_is_turned_is_spoken_of() {
    let place = |what: &str| {
        format!("{FISH}设 泽 : Type 0。 设 处 : 泽。 设 深 : 泽 → 理境。 定义 水深|deep : 理境 := 深 处。
                 记法 前缀 他时他处 〔P〕 := ∃ (彼 : 泽), 改 今、处 为 数继 今、彼; 〔P〕。
                 句曰 「在 〔v〕 地 ， 〔P〕」 := 改 今、处 为 数继 今、〔v〕; 〔P〕。
                 律曰 甲|a : ({what}) → 真 证 := λ (_ : _) => 真立。")
    };
    let idle = "改了「处」";
    refused(&place("∀ (彼 : 泽), 改 今、处 为 数继 今、彼; 有鱼"), idle);
    accepted(&place("∀ (彼 : 泽), 改 今、处 为 数继 今、彼; 有鱼 ∧ 水深"));
    // Who only uses the phrase does not see all that it turns, but did say 彼.
    accepted(&place("他时他处 有鱼"));
    refused(&place("∀ (彼 : 泽), 在 彼 地 ， 有鱼"), idle);
    refused(&place("他时他处 真"), "没有一处说到它");
}

#[test]
fn a_bystander_is_kept_out_of_the_stretch() {
    let rain = |ty: &str, what: &str| {
        format!("{FISH}设 雨 : {ty}。 定义 大雨|rain : 理境 := {}。
                 律曰 甲|a : ({what}) → 真 证 := λ (_ : _) => 真立。", if ty == "理境" { "雨" } else { "雨 今" })
    };
    refused(&rain("理境", "明年 (大雨 ∧ 有鱼)"), "并不随着改");
    refused(&rain("理境", "明年 (雨 ∧ 有鱼)"), "并不随着改");
    refused(&rain("理境", "有获 则来年 (有鱼 → 大雨)"), "并不随着改");
    accepted(&rain("理境", "大雨 ∧ (明年 有鱼)"));
    accepted(&rain("数 → 理境", "明年 (大雨 ∧ 有鱼)"));
    let old = "置 旧 : 鱼 → 理境 为 λ (x : 鱼) => 在 今 x; 置 再 : 鱼 → 理境 为 旧; ∀ (x : 鱼), 明年";
    refused(&says(&format!("{old} (再 x ∧ 有鱼)")), "不随着改");
    refused(&says("置 鱼多 : 理境 为 今 = 数零; 明年 (有鱼 ∧ 鱼多)"), "不随着改");
    accepted(&says("置 旧 : 数 为 今; 置 原 : 数 为 旧; 明年 (有鱼 ∧ (在 原 = 在 原))"));
}

#[test]
fn a_kind_is_the_same_under_any_name() {
    let nearer = "更近的同类变量「年」";
    for what in [
        "∀ (年 : Nat), 有鱼",
        "∀ (年 : 省型(今)), 有鱼",
        "置 年 : _ 为 数零; 有鱼",
        "∀ 年, 年 = 数零 → 有鱼",
        "∀ (n : 鱼), 析 数零 归 (λ (_ : 数) => 理境) { | 数零 => 真 | 数继 (年 _r) => 有鱼 }",
        "∀ (年 : 岁), 有鱼",
    ] {
        refused(&says(what).replace("律曰", "定义 岁|years : Type 0 := 数。\n律曰"), nearer);
    }
    refused(&says("∀ (彼 : ∀ (_ : 数) (_ : 鱼), 理境), 有鱼"), "更近的同类变量「彼」");
    // Only what is around the word counts, whatever else has the name.
    accepted(&says("(∀ x, 在 今 x → 有鱼) ∧ (∀ x, 在 x = 在 x)"));
    accepted(&says("∀ x, 在 今 x → 有鱼"));
    // In here a year is a person's.
    refused(
        "设 物 : Type 0。 设 贤 : 物 → 理境。 设 主 : 物。 定义 主贤|good : 理境 := 贤 主。
         律曰 甲|a : (∀ (人 : Type 0) (德 : 人 → 理境) (王 : 人), 改 物、贤、主 为 人、德、王; ∀ (丁 : 人), 主贤) → 真 证 := λ (_ : _) => 真立。",
        "更近的同类变量「丁」",
    );
}

#[test]
fn a_later_relation_is_not_taken_for_an_earlier_one() {
    let people = "设 人 : Type 0。 设 老 : 人 → 理境。 定义 有老|old : 理境 := ∃ (x : 人), 老 x。\n";
    accepted(&format!("{people}设 幼 : 人 → 理境。 定义 有幼|young : 理境 := ∃ (x : 人), 幼 x。"));
}

#[test]
fn nothing_is_found_by_searching() {
    let around = "这一句承了所设，又用了「省境」";
    let rules = "律曰 本律|base (P : 理境) (h : P) : P 证 := h。
        推曰 就境 依 本律 (P) := 本律 〔P〕 省境(〔P〕)。 推曰 再境 依 本律 (P) := 本律 〔P〕 (推 就境(〔P〕))。\n";
    refused(&format!("{rules}设 甲 : 理境。 设 然 : 甲。 律曰 乙|b : 甲 证 := 推 再境(甲)。"), around);
    refused("设 怪 : 空。 律曰 乙|b : 空 证 := 省境(空)。", around);
    accepted("设 今 : 数。 定义 早|early : 理境 := 今 = 数零。
              律曰 甲|a (n : 数) : (改 今 为 数零; 早) → 真 证 := λ (_ : 改 今 为 数零; 早) => (λ (_ : 数) => 真立) (省境(数))。");
}

#[test]
fn only_what_is_put_in_is_carried() {
    let ch = chapter(
        "设 人 : Type 0。 设 己 : 人。 设 彼 : 人。 设 愿 : 人 → 理境。
         定义 己不欲|p : 理境 := ¬ (愿 己)。 定义 彼不欲|q : 理境 := 改 己 为 彼; 己不欲。 定义 二|two : 数 := 2。",
    );
    let takes = |name: &str| ch.carried.iter().find(|n| n.name == name).unwrap().takes.clone();
    assert_eq!(takes("彼不欲"), ["人", "彼", "愿"]);
    assert_eq!(takes("二"), [""; 0]);
    assert!(render_carried(&ch).contains("没有承什么，照原文读：二"));
    // What rests on nothing outlives the chapter.
    accepted("设 今 : 数。 定义 倍|double (n : 数) : 数 := n + n。 记法 前缀 倍之 〔x〕 := 倍 〔x〕。\n\n续篇 S2 「后」 「Next」。
              律曰 乙|b : 倍之 数零 = 倍 数零 证 := 展。");
    accepted("设 今 : 数。 律曰 自等|refl (n : 数) : n = n 证 := 展。 推曰 等推 依 自等。");
}

#[test]
fn the_notes_say_what_the_proof_rests_on() {
    let ch = chapter(
        "设 甲 : 理境。 设 乙 : 理境。 设 甲然 「原文」 : 甲。 设 乙然 「没说」 : 乙。
         律曰 甲成|a : 甲 证 := 甲然。 律曰 乙成|b : 乙 证 := 改 甲、甲然 为 乙、乙然; 甲成。",
    );
    let note = |name: &str| ch.carried.iter().find(|n| n.name == name).unwrap();
    assert_eq!(note("甲成").unused, ["乙然"]);
    assert_eq!(note("乙成").unused, ["甲然"]);
    assert_eq!(note("乙成").restates.as_deref(), Some("乙然"));

    // An example that itself rests on what nobody proved shows nothing.
    let ch = chapter(
        "立据 荒|absurd 壁 (验) : 空。 设 甲 : 理境。 设 然 : 甲。 设 不然 : ¬ 甲。
         例曰 伪|f 壁 (验) : 真 证 := 析 荒 归 (λ (_ : 空) => ∃ (P : 理境), P ∧ ((¬ P) ∧ 真)) { }。
         律曰 乙|b : 空 证 := 不然 然。",
    );
    assert_eq!(ch.carried.last().unwrap().shown_by, None);
    assert_eq!(ch.carried[0].posited, ["荒"]);
    let ch = chapter(
        "立据 某数|some 壁 (验) : 数。 立据 某数为三|is_three 壁 (验) : 某数 = 3。 设 甲 : 理境。 设 然 : 甲。
         律曰 乙|b 壁 (验) : 某数 = 3 ∧ 甲 证 := 成(某数为三, 然)。 律曰 丙|c 壁 (验) : 某数 = 3 证 := 某数为三。
         定义 三|three : 数 := 3。",
    );
    assert_eq!(ch.carried[0].posited, ["某数", "某数为三"]);
    assert!(render_carried(&ch).contains("没有承什么，照原文读：三"), "{}", render_carried(&ch));

    // Nor does one from before there was a thing that cannot be.
    let given = "设 甲 : 理境。 设 然 : 甲。 例曰 可|ok : 真 证 := 成(真, 真立, 真立)。\n";
    let last = |body: &str| chapter(&format!("{given}{body}")).carried.last().unwrap().shown_by.clone();
    assert_eq!(last("律曰 乙|b : 甲 证 := 然。").as_deref(), Some("可"));
    assert_eq!(last("设 怪 : 空。 律曰 乙|b : 怪 = 怪 证 := 展。"), None);
}

#[test]
fn the_expansion_keeps_the_words_of_the_author() {
    let ch = chapter(&format!(
        "{FISH}定义 有余|left : 理境 := ∃ 某, 在 今 某 ∧ ¬ (获 今 某)。 律曰 甲|a : 有鱼 → 有鱼 证 := λ (h : _) => h。
         定义 义|sense : 理境 := ∀ 物, ∃ 某, 在 某 物。"
    ));
    let whole = |name: &str| &ch.carried.iter().find(|n| n.name == name).unwrap().whole;
    assert!(whole("有余").contains("∃ (某 : 鱼), 在 今 某 ∧ ¬获 今 某"), "{}", whole("有余"));
    assert!(whole("义").starts_with("义|sense") && whole("义").contains("∀ (物 : 鱼), ∃ (某 : 数), 在 某 物"), "{}", whole("义"));

    // A sign that means something else here does not stand for what it mostly means.
    let doc = "篇 S 「所设」 「Stated」。\n记法 中缀 〔P〕 ∧ 〔Q〕 := 分命 〔P〕 〔Q〕。 记法 中缀 〔a〕 + 〔b〕 := 数乘 〔a〕 〔b〕。
        设 甲 : 理境。 律曰 乙|b (n : 数) : 合 甲 (甲 ∧ 甲) → (@ 同 1) 数 (数加 n n) (n + n) → 甲 证 := λ (h : _) (_ : _) => 拆 h 得 (a, _b)， a。\n";
    let ch = GeneralSession::with_bootstrap().unwrap().compile(doc).unwrap_or_else(|e| panic!("{e}")).chapters.remove(0);
    let whole = &ch.carried.last().unwrap().whole;
    assert!(whole.contains("合 甲 (甲 ∧ 甲) → 数加 n n = n + n → 甲"), "{whole}");
}

#[test]
fn a_refusal_says_what_would_do() {
    // The parts of an example, in order.
    refused(&format!("{FISH}{PREMISES}例曰 甲|a : 真 证 := 真立。"), "依次给出：鱼、在、获、今；再依次证：今有、未获；末了证这句话本身");
    // A word whose chapter has ended.
    refused(&format!("{FISH}\n续篇 S2 「后」 「Next」。\n律曰 乙|b : 有鱼 → 真 证 := λ (_ : _) => 真立。"), "要写全：有鱼 鱼 在 今");
    refused("设 甲 「一\n二」 : 理境。", "写在一行里");
    refused("定义 原|o (n : 数) : 数 := n。 定义 泛|g (k : 数) (n : 数) : 数 := n。 设 今 : 数。 回填核对 原 依 泛 (0) 名 今。", "所设的名字");
}

#[test]
fn several_things_of_one_kind_are_stated_at_once() {
    let (short, long) = ("设 甲、乙 「添」 : 理境。", "设 甲 「添」 : 理境。 设 乙 「添」 : 理境。");
    let law = "律曰 丙|c : 甲 ∧ 乙 → 甲 证 := λ (h : _) => 拆 h 得 (a, _b)， a。";
    same(&format!("{short}{law}"), &format!("{long}{law}"));
    assert_eq!(chapter(&format!("{short}{law}")).stated.len(), 2);
    // The types may be left out inside, as anywhere else.
    accepted(&format!("{FISH}句曰 「〔Q〕 之鱼 皆 〔P〕」 := ∀ x, 〔Q〕 x → 〔P〕 x。 设 尽 : (在 今) 之鱼 皆 (获 今)。"));
}

#[test]
fn an_order_of_signs_outlives_the_sign_that_settled_it() {
    let signs = "设 物 : Type 0。 设 近 : 物 → 物 → 理境。 记法 中缀 〔x〕 邻 〔y〕 := 近 〔x〕 〔y〕。
        记法 中缀 〔x〕 且 〔y〕 := 合 〔x〕 〔y〕。 记法 中缀 〔x〕 或 〔y〕 := 分命 〔x〕 〔y〕。 定读 且 先于 邻。 定读 邻 先于 或。
        律曰 甲|a (x : 物) : x 邻 x → 真 证 := λ (_ : _) => 真立。\n\n续篇 S2 「后」 「Next」。\n";
    accepted(&format!("{signs}律曰 乙|b (P : 理境) (Q : 理境) : (P 且 Q 或 P) → 真 证 := λ (_ : _) => 真立。"));
    refused(&format!("{signs}定读 或 先于 且。"), "循环");
}

/// Drought, of which no year is said, and people who are hungry whatever the year.
fn drought(what: &str) -> String {
    says(what).replace(
        "律曰",
        "设 雨 : 理境。 设 人 : Type 0。 设 饥 : 人 → 理境。 设 己、彼 : 人。 设 斤 : 人 → 数。
         定义 大旱|drought : 理境 := ¬ 雨。 定义 旱而有鱼|both : 理境 := 大旱 ∧ 有鱼。
         记法 前缀 易地 〔P〕 := 改 己、彼 为 彼、己; 〔P〕。\n律曰",
    )
}

#[test]
fn a_bystander_is_one_however_it_is_said() {
    let stays = "并不随着改";
    for what in ["明年 (有鱼 ∧ 饥 己)", "明年 (有鱼 ∧ ¬ (饥 己))", "明年 ((∃ 某, 饥 某) ∧ 有鱼)", "明年 (有鱼 ∧ 斤 己 = 0)", "明年 旱而有鱼"] {
        refused(&drought(what), stays);
    }
    refused(&drought("明年 旱而有鱼"), "「旱而有鱼」里的「大旱」");
    refused(&drought("明年 (太平 ∧ 有鱼)").replace("律曰", "定义 太平|peace : 理境 := 真。\n律曰"), stays);
    // How a word was made does not show in the sentence.
    let more = "立型 治世|order : 理境 | 构 治|mk : 治世。 定义 皆|all (物 : Type 0) (P : 物 → 理境) : 理境 := ∀ (x : 物), P x。
                定义 性|kind : Type 0 := 人 → 理境。 设 病 : 性。 定义 与饥|and_hungry (谁 : 人) : 理境 := 有鱼 ∧ 饥 谁。
                定义 饱|fed : 性 := λ (谁 : 人) => ¬ (饥 谁)。\n律曰";
    for what in [
        "明年 (治世 ∧ 有鱼)", "明年 (皆 人 饥 ∧ 有鱼)", "明年 (有鱼 ∧ 病 己)", "明年 (有鱼 ∧ 饱 己)", 
        "明年 (有鱼 ∧ ∃ (某 : 人), 真)", "明年 (与饥 己)", "置 旱 : 理境 为 ¬ 雨; 明年 (旱 ∧ 有鱼)",
        "改 己 为 彼; 明年 (有鱼 ∧ 饥 己)",
    ] {
        refused(&drought(what).replace("律曰", more), stays);
    }
    accepted(&drought("明年 (有鱼 ∧ 真)"));
    accepted(&drought("易地 己饥").replace("律曰", "定义 己饥|starved : 理境 := 饥 己 ∧ 斤 己 = 0。\n律曰"));
    // What is said of a variable from outside may be meant for that year or not: see below.
    accepted(&drought("∀ (某 : 人), 明年 (有鱼 ∧ 饥 某)"));
    // It says itself of which year it is.
    accepted(&drought("明年 (起初 ∧ 有鱼)").replace("律曰", "定义 元年|first : 理境 := 今 = 0。 定义 起初|start : 理境 := 改 今 为 0; 元年。\n律曰"));
}

#[test]
fn a_stretch_without_brackets_may_go_on() {
    let open = "到哪里为止却没有标明";
    refused(&drought("明年 无鱼 ∧ 大旱"), open);
    refused(&drought("明年 无鱼 ∧ 饥 己"), open);
    refused(&drought("明年 无鱼 → 大旱"), open);
    refused(&drought("有获 则来年 无鱼 ∧ 大旱"), "请照本意加括号");
    accepted(&drought("(明年 无鱼) ∧ 大旱"));
    accepted(&drought("(明年 无鱼) → 大旱"));
    accepted(&drought("(有鱼 ∧ 明年 无鱼) ∧ 大旱"));
    accepted(&drought("大旱 ∧ 明年 无鱼"));
}

#[test]
fn this_year_within_each_year_could_be_either() {
    let of_each = |what: &str| says(what).replace("律曰", "记法 前缀 年年 〔P〕 := ∀ (隔 : 数), 改 今 为 隔 + 今; 〔P〕。\n律曰");
    refused(&of_each("年年 (有鱼 → 今年 有获)"), "是说原来的「今」，还是说改过的");
    refused(&says("∀ (年 : 数), 改 今 为 年; (有鱼 ∧ 今年 无鱼)"), "是说原来的「今」，还是说改过的");
    accepted(&of_each("年年 (有鱼 → 明年 有鱼)"));
    accepted(&says("∀ (年 : 数), 改 今 为 年; ((明年 有鱼) → 改 今 为 年; 有获)"));
    accepted(&says("置 旧 : 数 为 今; ∀ (年 : 数), 改 今 为 年; (有鱼 ∧ 改 今 为 旧; 无鱼)"));
}

#[test]
fn a_variable_is_asked_about_wherever_it_is() {
    let nearer = "更近的同类变量「某」";
    // Each of two with one name; one within another; one that a phrase brings.
    refused(&says("(∀ 某, 在 今 某 → 有鱼) ∧ (∀ 某, (∃ y, 在 某 y) → 有鱼)"), nearer);
    refused(&says("(∀ 某, (∃ y, 在 某 y) → 有鱼) ∧ (∀ 某, 在 今 某 → 有鱼)"), nearer);
    refused(&says("∀ 某, (∃ y, 在 某 y) → ∀ 某, 在 今 某 → 有鱼"), nearer);
    let phrase = |body: &str, what: &str| says(what).replace("律曰", &format!("{body}\n律曰"));
    refused(&phrase("句曰 「见 〔x〕 之年 必 有鱼」 := ∀ 某, 在 某 〔x〕 → 有鱼。", "∀ (x : 鱼), 见 x 之年 必 有鱼"), "一个句式却自带一个更近的同类变量「某」");
    accepted(&phrase("句曰 「鱼皆 〔P〕」 := ∀ 某, 在 今 某 → 〔P〕 某。", "有鱼 ∧ (鱼皆 (获 今))"));
    refused(&phrase("记法 前缀 后年 〔P〕 := 改 今 为 今; 改 今 为 数继 (数继 今); 〔P〕。", "∀ (某 : 数), 后年 有鱼"), nearer);
    // Its type is found only by way of a 置, or not at all.
    refused(
        "设 今 : 数。 定义 早|early : 理境 := 今 = 数零。 律曰 甲|a : (置 岁 : Type 0 为 数; ∀ (某 : 岁), 早) → 真 证 := λ (_ : _) => 真立。",
        "请把变量的型都写出来",
    );
    refused(&says("∀ 某, 有鱼"), "请把变量的型都写出来");
    // The value of a 置 is asked about, and the 置 itself is still seen for what it is.
    accepted(&says("∀ x, 在 今 x → 置 旧 : 数 为 今; (今年 有鱼) ∧ 有鱼").replace("∧ 有鱼) →", "∧ (在 旧 = 在 旧)) →"));
}

#[test]
fn a_variable_that_has_its_place_is_not_mistaken() {
    let debt = |what: &str| {
        format!("设 今、本 「原文」 : 数。 设 人 : Type 0。 设 甲、乙 : 人。 设 欠 : 数 → 人 → 人 → 数 → 理境。
                 定义 欠本|owes : 理境 := 欠 今 甲 乙 本。 定义 甲欠|owes_whom (谁 : 人) : 理境 := 欠 今 甲 谁 本。
                 记法 前缀 年年 〔P〕 := ∀ (某年 : 数), 改 今 为 某年; 〔P〕。 记法 前缀 每 〔P〕 := ∀ (某年 : 数), 〔P〕。
                 律曰 丙|c : ({what}) → 真 证 := λ (_ : _) => 真立。")
    };
    accepted(&debt("年年 欠本"));
    accepted(&debt("∃ (某 : 人), 甲欠 某"));
    accepted(&debt("∀ (某 : 人), 改 甲 为 某; 欠本"));
    refused(&debt("每 欠本"), "自带一个更近的同类变量「某年」");
    refused(&debt("∃ (某 : 人), 欠本"), "更近的同类变量「某」");
}

#[test]
fn an_amount_is_not_a_year() {
    let water = |what: &str| {
        format!("设 今 : 数。 设 深 : 数 → 数。 设 肩高 : 数。 定义 水深|deep : 数 := 深 今。 定义 几年后|in_years (n : 数) : 数 := n + 今。
                 记法 前缀 明日 〔P〕 := 改 今 为 数继 今; 〔P〕。
                 律曰 丙|c : ({what}) → 真 证 := λ (_ : _) => 真立。")
    };
    accepted(&water("明日 (水深 = 肩高)"));
    refused(&water("明日 (深 (几年后 3) = 肩高)"), "从它算起的");
}

#[test]
fn a_kind_is_the_same_whatever_its_parts_are_called() {
    for (one, other) in [("人", "事"), ("事", "人")] {
        refused(
            &format!("设 {one} : Type 0。 设 {other} : Type 0。 设 愿、厌 : 人 → 事 → 理境。 定义 所好|likes : 人 → 事 → 理境 := 愿。
                      律曰 丙|c : (∀ (某 : 人) (何 : 事), 改 愿 为 厌; 所好 某 何) → 真 证 := λ (_ : _) => 真立。"),
            "另一个叫法",
        );
    }
}

#[test]
fn what_a_reader_may_overlook_is_pointed_out() {
    let remarks = |text: &str| chapter(text).carried.last().unwrap().remarks.join("\n");
    assert_eq!(remarks(&drought("明年 (∃ (某 : 人), 饥 某 ∧ 有鱼)")), "「饥 某」不随「今」改");
    assert_eq!(remarks(&drought("明年 (有鱼 ∧ ¬ (己 = 彼))")), "「己、彼」不随「今」改");
    assert_eq!(remarks(&drought("∀ (某 : 人), 有获")), "「某」后面没有说到；「有获」说的不是它");
    assert_eq!(remarks(&drought("∀ (h : 有鱼), 有获")), "");
    let turned = drought("彼饥 → 己饥").replace("律曰", "定义 己饥|p : 理境 := 饥 己。 定义 彼饥|q : 理境 := 改 己 为 彼; 己饥。\n律曰");
    assert_eq!(remarks(&turned), "「彼饥」里已把「己」改指别处；其后的「己饥」说的仍是原来的「己」");
    let both = drought("邻塘明年 有鱼").replace("律曰", "记法 前缀 邻塘明年 〔P〕 := 改 今、己 为 数继 今、彼; 〔P〕。\n律曰");
    assert_eq!(remarks(&both), "所用的句式也改了「己」，这一句没有说到");
}

#[test]
fn the_expansion_shows_what_was_put_in_and_calls_nothing_by_a_sign() {
    let ch = chapter(
        "设 今 : 数。 定义 起初|start : 理境 := 今 = 数零。 律曰 元年|first : 改 今 为 数零; 起初 证 := 展。
         定义 年年起初|always : 理境 := ∀ (年 : 数), 改 今 为 年; 起初。",
    );
    let shown = render_carried(&ch);
    assert!(shown.contains("所说到的都已改指别处\n  全文：元年|first : 起初 0。"), "{shown}");
    assert!(shown.contains("∀ (年 : 数), 起初 年"), "{shown}");
    let ch = chapter(
        "设 人 : Type 0。 设 父、子 : 人。 设 两然 : (父 = 父) ∧ (子 = 子)。
         律曰 换位|swap (合 : 人 → 人 → 理境) (h : ∀ (x : 人) (y : 人), 合 x y → 合 y x) : 合 父 子 → 合 子 父 证 := h 父 子。
         律曰 似|like (合 : 理境 → 理境 → 理境) (h : 合 (父 = 父) (子 = 子)) : 合 (父 = 父) (子 = 子) 证 := h。",
    );
    assert!(ch.carried[0].whole.ends_with("合_2 父 子 → 合_2 子 父。"), "{}", ch.carried[0].whole);
    assert_eq!(ch.carried[1].restates, None);
}

#[test]
fn a_refusal_leads_to_what_is_accepted() {
    // 欠's three things at once, not one after another.
    let two = "设 人 : Type 0。 设 甲、乙 : 人。 设 欠 : 人 → 人 → 理境。 定义 有欠|owes : 理境 := 欠 甲 乙。
               记法 前缀 反过来 〔P〕 := 改 甲、乙 为 乙、甲; 〔P〕。 律曰 丙|c : ((反过来 有欠) ∧ 有欠) → 真 证 := λ (_ : _) => 真立。";
    refused(two, "请写「改 甲、乙 为 甲、乙; …」");
    accepted(&two.replace("∧ 有欠", "∧ (改 甲、乙 为 甲、乙; 有欠)"));
    refused(&says("(明年 有鱼) → (改 今 为 数继 (数继 今); 无鱼)"), "改 今 为 今; 改 今 为 〈从「今」算起的全值〉");
    accepted(&says("(明年 有鱼) → (改 今 为 今; 改 今 为 数继 (数继 今); 无鱼)"));
    accepted(&says("(明年 有鱼) → (改 今 为 今; 明年 无鱼)"));
    let named = format!("{FISH}设 明年有鱼 : 明年 有鱼。 律曰 甲|a : 明年 有鱼 证 := 明年有鱼。");
    refused(&named, "请给它换个名字");
    accepted(&named.replace("明年有鱼", "来岁有鱼"));
    // A variable is not the word of the same name in the chapter before.
    let next = "设 甲 : 理境。 定义 然|so : 理境 := 甲。\n\n续篇 S2 「后」 「Next」。\n律曰 乙|b (然 : 理境) (h : 然) : 然 证 := 真立。";
    assert!(!chapters(next).unwrap_err().contains("前面一篇"));
}

#[test]
fn what_a_premise_leaves_out_can_be_taken_apart() {
    accepted(&format!(
        "{FISH}设 有自 : ∀ x, 在 (数继 今) x → 在 今 x ∨ 获 今 x。
         律曰 甲|a (x : 鱼) : 在 (数继 今) x → 获 今 x ∨ 在 今 x 证 := λ (h : 在 (数继 今) x) => 析 (有自 x h) {{
           | 分命左 (l) => 分命右 (获 今 x) (在 今 x) l
           | 分命右 (r) => 分命左 (获 今 x) (在 今 x) r }}。"
    ));
}

#[test]
fn a_phrase_may_turn_a_stretch_with_several_blanks() {
    let each = |what: &str| {
        says(what).replace(
            "律曰",
            "记法 前缀 年年 〔P〕 := ∀ (隔 : 数), 改 今 为 隔 + 今; 〔P〕。
             句曰 「每 〔P〕 ， 则 〔Q〕」 := ∀ (隔 : 数), 改 今 为 隔 + 今; (〔P〕 → 〔Q〕)。
             句曰 「每 〔P〕 ， 来年便 〔Q〕」 := ∀ (隔 : 数), 改 今 为 隔 + 今; (〔P〕 → (改 今 为 数继 今; 〔Q〕))。
             句曰 「来岁 〔P〕 与 〔Q〕」 := 改 今 为 数继 今; (〔P〕 ∧ 〔Q〕)。
             设 大旱 : 理境。\n律曰",
        )
    };
    let by_hand = |what: &str| format!("∀ (隔 : 数), 改 今 为 隔 + 今; ({what})");
    for (short, long) in [
        ("每 有鱼 ， 则 有获", by_hand("有鱼 → 有获")),
        ("每 有鱼 ， 则 明年 有鱼", by_hand("有鱼 → 明年 有鱼")),
        ("每 有鱼 ， 来年便 有鱼", by_hand("有鱼 → 明年 有鱼")),
        ("来岁 有鱼 与 有获", String::from("明年 (有鱼 ∧ 有获)")),
    ] {
        same(&each(short), &each(&long));
    }
    // Within the stretch it is as anywhere else.
    refused(&each("每 明年 有鱼 ， 则 有获"), "却没有标明是改过的还是原来的");
    refused(&each("每 明年 有鱼 ， 来年便 有获"), "再改一次");
    refused(&each("每 有鱼 ， 则 今年 有获"), "是说原来的「今」，还是说改过的");
    refused(&each("每 有鱼 ， 则 大旱"), "并不随着改");
    refused(&each("(每 有鱼 ， 则 有获) ∧ 有鱼"), "却没有标明是改过的还是原来的");
    refused(&each("(每 有鱼 ， 则 有获) ∧ (来岁 有鱼 与 有获)"), "再改一次");
}

/// Debts, and the years from which they run.
fn debts(what: &str) -> String {
    format!(
        "设 今、本 : 数。 设 人 : Type 0。 设 甲、乙、丙 : 人。 设 生年 : 人 → 数。 设 主 : 数 → 人。 设 欠 : 人 → 人 → 理境。
         设 仇 : 人 → 人 → 理境。 设 贫 : 数 → 人 → 理境。 设 熟 : 数 → 理境。
         定义 有欠|owes : 理境 := 欠 甲 乙。 定义 有仇|hates : 理境 := 仇 甲 乙。 定义 其贫|poor : 理境 := 贫 今 甲。
         定义 丰收|good : 理境 := 熟 今。 定义 本熟|then : 理境 := 熟 今 ∧ 熟 本。
         记法 前缀 明年 〔P〕 := 改 今 为 数继 今; 〔P〕。 记法 前缀 反过来 〔P〕 := 改 甲、乙 为 乙、甲; 〔P〕。
         记法 后缀 〔谁〕 欠甲 := 欠 〔谁〕 甲。 句曰 「〔几〕 年后 〔P〕」 := 改 今 为 〔几〕 + 今; 〔P〕。
         句曰 「过 〔几〕 载」 := 〔几〕 + 今。 句曰 「〔年〕 困 〔谁〕 ， 来年 〔P〕」 := 贫 〔年〕 〔谁〕 → (改 今 为 数继 今; 〔P〕)。
         定义 几年后|in_years : 数 → 数 := λ (几 : 数) => 几 + 今。
         律曰 丁|d : ({{what}}) → 真 证 := λ (_ : _) => 真立。"
    )
    .replace("{what}", what)
}

#[test]
fn a_variable_said_beside_it_is_not_mistaken_for_it() {
    for what in ["∃ (某 : 人), 某 欠甲", "∃ (几 : 数), 几 年后 丰收", "∀ (某 : 人), 改 甲 为 某; 有欠"] {
        accepted(&debts(what));
    }
    refused(&debts("∀ (某 : 人), 有欠"), "更近的同类变量「某」");
    // What 某 says here is only the year.
    refused(&debts("∀ (某 : 人), 改 今 为 生年 某; 其贫"), "更近的同类变量「某」");
    refused(&debts("∀ (年 : 数) (谁 : 人), 年 困 谁 ， 来年 丰收"), "更近的同类变量「年」");
}

#[test]
fn a_phrase_is_read_in_the_order_of_its_words() {
    let phrases = "句曰 「〔P〕 则来年丰收」 := 〔P〕 → (改 今 为 数继 今; 丰收)。 句曰 「来年丰收 ， 〔P〕」 := (改 今 为 数继 今; 丰收) ∧ 〔P〕。
                   句曰 「来年丰收 ， 只要 〔P〕」 := 〔P〕 → (改 今 为 数继 今; 丰收)。 记法 前缀 后年 〔P〕 := 改 今 为 数继 (数继 今); 〔P〕。\n律曰";
    let says = |what: &str| debts(what).replace("律曰", phrases);
    let (again, open) = ("再改一次", "到哪里为止却没有标明");
    refused(&says("(明年 ¬ 丰收) 则来年丰收"), again);
    refused(&says("来年丰收 ， 后年 丰收"), again);
    refused(&says("来年丰收 ， ¬ 有欠"), open);
    refused(&says("来年丰收 ， 只要 有欠"), open);
    refused(&says("有欠 则来年丰收 ∧ 有仇"), open);
    refused(&says("来年丰收 ， 丰收"), "却没有标明是改过的还是原来的");
    for what in ["有欠 则来年丰收", "丰收 则来年丰收", "(有欠 则来年丰收) ∧ 有仇", "来年丰收 ， 明年 丰收", "来年丰收 ， 只要 明年 丰收"] {
        accepted(&says(what));
    }
}

#[test]
fn a_stretch_is_open_until_something_shows_its_end() {
    let open = "到哪里为止却没有标明";
    refused(&drought("∀ (某 : 人), 明年 有鱼 ∧ 饥 某 → 大旱"), open);
    accepted(&drought("明年 (无鱼 ∧ 有获) ∧ 大旱"));
    accepted(&drought("来年 (无鱼) ， 由今 大旱"));
    refused(&drought("来年 无鱼 ， 由今 大旱"), open);
    accepted(&drought("明年 无鱼 ∧ 今年 有获 ∧ 大旱"));
    accepted(&drought("置 荒 : 理境 为 明年 无鱼; 大旱"));
    let remarks = |text: &str| chapter(text).carried.last().unwrap().remarks.join("\n");
    assert_eq!(remarks(&drought("∀ (某 : 人), 明年 有鱼 ∧ 饥 某")), "前面把「今」改指别处；其后的「饥 某」没有说到「今」，不随它改");
}

#[test]
fn what_is_turned_twice_is_one_or_the_other() {
    accepted(&debts("(反过来 有欠) ∧ (反过来 有仇)"));
    refused(&debts("(改 甲、乙 为 乙、丙; 有欠) ∧ (改 甲 为 乙; 其贫)"), "再改一次");
    refused(&debts("(明年 丰收) ∧ (改 今、本 为 数继 今、数继 (数继 今); 本熟)"), "再改一次");
    refused(&debts("(明年 丰收) ∧ (改 本、今 为 数继 (数继 今)、数继 今; 本熟)"), "再改一次");
    // 甲 becomes 乙, and then 乙 becomes 丙.
    refused(&debts("改 甲 为 乙; (改 乙 为 丙; 有欠)"), "「甲」里的「乙」是原来的，还是改过的");
    accepted(&debts("改 甲、乙 为 乙、丙; 有欠"));
    accepted(&debts("置 旧 : 人 为 乙; 改 甲 为 旧; (改 乙 为 丙; 有欠)"));
    refused(&debts("改 甲 为 主 今; 明年 其贫"), "「甲」里的「今」是原来的，还是改过的");
    // To say a year again settles nothing about it.
    for what in [
        "∀ (年 : 数), 改 今 为 年; (丰收 → 改 今 为 年; 熟 今)",
        "∀ (年 : 数), 改 今 为 年; (丰收 ∧ 改 今 为 年; (改 今 为 今; 丰收))",
        "改 今 为 0; (丰收 → 改 今 为 0; 明年 丰收)",
        "置 元 : 数 为 0; 改 今 为 元; (丰收 → 明年 丰收)",
        "∀ (年 : 数), 改 今 为 年; 置 旧况 : 理境 为 丰收; 明年 (旧况 → 丰收)",
    ] {
        assert!(chapters(&debts(what)).is_err_and(|e| e.contains("E-GEN-AMBIGUOUS")), "{what}");
    }
}

#[test]
fn an_amount_of_years_is_one_however_it_is_said() {
    for what in ["明年 (熟 (几年后 3))", "明年 (熟 (过 3 载))"] {
        refused(&debts(what), "从它算起的");
    }
    refused(&debts("明年 (丰收 ∧ 本 = 0)"), "并不随着改");
    accepted(&debts("熟 (几年后 3) ∧ 熟 (过 3 载)"));
    accepted(&debts("∀ (年 : 数), 改 今 为 年; 熟 (过 3 载)"));
}

#[test]
fn what_could_be_overlooked_is_said_where_it_stands() {
    let remarks = |text: &str| chapter(text).carried.last().unwrap().remarks.join("\n");
    assert_eq!(remarks(&drought("明年 (∃ (某 : 人), 斤 某 = 0 ∧ 有鱼)")), "「斤 某」不随「今」改");
    let sick = "设 病 : 鱼 → 理境。 定义 有病鱼|sick : 理境 := ∃ x, 病 x ∧ 在 今 x。\n律曰";
    assert_eq!(remarks(&drought("明年 有病鱼").replace("律曰", sick)), "「有病鱼」里的「病 x」不随「今」改");
    let hungry = "定义 己饥|hungry : 理境 := 饥 己。\n律曰";
    let both = "「有鱼」不随「己」改\n「己饥」不随「今」改";
    assert_eq!(remarks(&drought("改 今、己 为 数继 今、彼; (有鱼 ∧ 己饥)").replace("律曰", hungry)), both);
    let there = format!("记法 前缀 彼明年 〔P〕 := 改 今、己 为 数继 今、彼; 〔P〕。\n{hungry}");
    assert_eq!(remarks(&drought("彼明年 (有鱼 ∧ 己饥)").replace("律曰", &there)), both);
    let next = "定义 来岁有鱼|next : 理境 := 改 今 为 数继 今; 有鱼。\n律曰";
    assert_eq!(
        remarks(&drought("明年 (来岁有鱼 ∧ 有获)").replace("律曰", next)),
        "「来岁有鱼」里又把「今」改指别处；其后的「有获」说的仍是这一段所改成的「今」"
    );
    let apart = "「某」后面没有说到；「有获」说的不是它";
    let ch = chapter(&drought("真").replace("律曰", "设 皆然 : ∀ (某 : 人), 有获。 律曰 乙|b (某 : 人) : 有获 → 有获 证 := λ (h : _) => h。\n律曰"));
    assert_eq!(ch.stated.last().unwrap().remarks, [apart]);
    assert_eq!(ch.carried[ch.carried.len() - 2].remarks, [apart]);
    assert!(render_carried(&ch).contains(&format!("    留意：{apart}\n")));
    // What only the proof turns is not what the statement speaks of.
    let ch = chapter("设 今 : 数。 定义 早|early : 理境 := 今 = 0。 律曰 乙|b : 真 证 := (λ (_ : (改 今 为 0; 早) → 真) => 真立) (λ (_ : _) => 真立)。");
    assert!(!ch.carried.last().unwrap().put_in);
}

#[test]
fn a_refusal_within_a_stretch_leads_out_of_it() {
    let nearer = |what: &str| format!("∀ (年 : 数), 改 今 为 年; ∀ (岁 : 数), 岁 = 年 → {what}");
    refused(&debts(&nearer("丰收")), "「丰收」说的是这一段所改成的「今」");
    refused(&debts(&nearer("丰收")), "请写「改 今 为 年; …」");
    accepted(&debts(&nearer("改 今 为 年; 丰收")));
    let daily = |what: &str| debts(what).replace("律曰", "记法 前缀 年年 〔P〕 := ∀ (某年 : 数), 改 今 为 某年; 〔P〕。\n律曰");
    refused(&daily("年年 ((明年 丰收) → 丰收)"), "请把前面改过的那段话立成一个定义，在那里用那个词");
    let next = "定义 来岁丰|next : 理境 := 明年 丰收。\n律曰";
    accepted(&daily("年年 (来岁丰 → 丰收)").replace("律曰", next));
    let back = "定义 回丰|back : 理境 := (明年 丰收) → 改 今 为 今; 丰收。\n律曰";
    accepted(&daily("年年 回丰").replace("律曰", back));
    // All types are written, whatever else has to be asked on the way.
    let beasts = "设 兽 : Type 0。 设 见 : 数 → 兽 → 理境。\n律曰";
    accepted(&says("改 鱼、在 为 兽、见; ∀ (甲 : 兽), 有鱼 → ∀ (乙 : 兽), 有鱼").replace("律曰", beasts));
}

#[test]
fn to_say_this_year_leads_back_to_it() {
    let two_on = "记法 前缀 后年 〔P〕 := 改 今 为 数继 (数继 今); 〔P〕。\n律曰";
    for what in [
        "(明年 有鱼) ∧ (今年 无鱼) ∧ 有获",
        "((明年 有鱼) ∧ (今年 无鱼)) ∧ 有获",
        "(明年 有鱼) ∧ (今年 无鱼) ∧ (后年 有获)",
    ] {
        accepted(&says(what).replace("律曰", two_on));
    }
    for what in ["(明年 有鱼) ∧ 有获 ∧ (今年 无鱼)", "(今年 无鱼) ∧ (明年 有鱼) ∧ 有获", "(今年 (明年 有鱼)) ∧ 有获"] {
        refused(&says(what), "后面的「有获」也说到「今」");
    }
}

#[test]
fn what_a_refusal_advises_is_accepted() {
    let two_on = "记法 前缀 后年 〔P〕 := 改 今 为 数继 (数继 今); 〔P〕。 记法 前缀 隔年 〔P〕 := 改 今 为 今; 后年 〔P〕。\n律曰";
    let years = |what: &str| says(what).replace("律曰", two_on);
    refused(&years("(明年 有鱼) ∧ (后年 无鱼)"), "请在后面那句的外面写「改 今 为 今; …」");
    accepted(&years("(明年 有鱼) ∧ (改 今 为 今; 后年 无鱼)"));
    accepted(&years("(明年 有鱼) ∧ (隔年 无鱼)"));
    refused(&years("(明年 有鱼) 则来年 无鱼"), "请分开写");
    accepted(&years("(明年 有鱼) → (改 今 为 今; 改 今 为 数继 (数继 今); 无鱼)"));
    // All that the word could be about, at once.
    refused(&debts("∃ (某 : 人), 仇 某 丙 ∧ 有欠"), "请写「改 甲、乙 为 甲、乙; …」");
    accepted(&debts("∃ (某 : 人), 仇 某 丙 ∧ (改 甲、乙 为 甲、乙; 有欠)"));
    // It cannot be put before a stretch while it is in the word.
    refused(&drought("旱而有鱼 ∧ (明年 (¬ 旱而有鱼))"), "请在这一段里不用「旱而有鱼」，拆开来写");
    accepted(&drought("旱而有鱼 ∧ (明年 (¬ 有鱼))"));
}

#[test]
fn a_note_within_a_phrase_says_what_holds_there() {
    let remarks = |text: &str| chapter(text).carried.last().unwrap().remarks.join("\n");
    let next = "句曰 「每 〔P〕 ， 则 〔Q〕」 := ∀ (隔 : 数), 改 今 为 隔 + 今; (〔P〕 → 〔Q〕)。\n定义 来岁有鱼|next : 理境 := 明年 有鱼。\n律曰";
    let years = |what: &str| says(what).replace("律曰", next);
    let note = "「来岁有鱼」里又把「今」改指别处；其后的「有获」说的仍是这一段所改成的「今」";
    assert_eq!(remarks(&years("每 来岁有鱼 ， 则 有获")), note);
    assert_eq!(remarks(&years("∀ (隔 : 数), 改 今 为 隔 + 今; (来岁有鱼 → 有获)")), note);
    refused(&years("每 明年 有鱼 ， 则 有获"), "请把前面改过的那段话立成一个定义，在那里用那个词");
    accepted(&years("每 明年 有鱼 ， 则 明年 有获"));
}

#[test]
fn a_word_is_a_sentence_however_it_was_made() {
    let left = "并不随着改";
    let calm = |params: &str, given: &str| {
        says(&format!("明年 (国泰 {given} ∧ 有鱼)")).replace("律曰", &format!("定义 国泰|calm {params} : 理境 := x = x。\n律曰"))
    };
    refused(&calm("(物 : Type 0) (x : 物)", "数 3"), left);
    refused(&calm("{物 : Type 0} (x : 物)", "3"), left);
    let earlier = "立型 国|State : Type 0 | 构 秦|qin : 国。\n定义 泰|peace (g : 国) : 理境 := g = g。\n续篇 S2 「后」 「Next」。\n";
    refused(&format!("{earlier}{}", says("明年 (泰 秦 ∧ 有鱼)")), left);
    // 年年 has a variable of its own, but 有鱼 does not speak of it.
    let yearly = "设 人 : Type 0。 设 己、彼 : 人。 设 饿 : 数 → 人 → 理境。\n定义 己饿|starve : 理境 := 饿 今 己。\n\
                  记法 前缀 年年 〔P〕 := ∀ (隔 : 数), 改 今 为 隔 + 今; 〔P〕。\n律曰";
    refused(&says("年年 (改 己 为 彼; (己饿 ∧ 有鱼))").replace("律曰", yearly), left);
}

#[test]
fn what_is_posited_is_shown_if_something_was_put_in() {
    let early = "定义 早|early : 理境 := 今 = 0。\n";
    let ch = chapter(&format!("{FISH}{early}立据 据|p 壁 (验) : ∀ (年 : 数), 改 今 为 年; ∀ (丙 : 理境), 丙 → 早。"));
    let note = ch.carried.last().unwrap();
    assert_eq!((note.kind.as_str(), note.name.as_str()), ("立据", "据"));
    assert!(note.takes.is_empty() && note.whole.contains("早 年"), "{}", note.whole);
    refused(&format!("{FISH}立据 据|p 壁 (验) : ∀ (丙 : 理境), 丙 → 有鱼。"), "不能承接所设");
}

#[test]
fn a_chain_too_long_is_refused_and_not_a_crash() {
    let chain = |n: usize| vec!["有鱼"; n].join(" ∧ ");
    accepted(&says(&chain(8)));
    refused(&says(&chain(200)), "E-GEN-DEPTH");
}

#[test]
fn no_variable_of_a_proof_takes_a_word() {
    accepted(&format!("{FISH}律曰 甲|a : 有鱼 → 有鱼 证 := λ (有鱼 : has_fish) => (λ (h : has_fish) => h) 有鱼。"));
}

#[test]
fn a_word_of_the_library_is_carried_like_any_other() {
    let with = |what: &str| format!("引 限裂。\n{}", says(what));
    let split = "裂蕴 (λ (x : 数) => x) (λ (x : 数) => x = 0)";
    refused(&with(&format!("明年 (有鱼 ∧ {split})")), "没有说到「今」，把「今」改指别处");
    accepted(&with(&format!("(明年 有鱼) → {split} → (今年 有鱼)")));
    let told = format!("引 限裂。\n{FISH}定义 混|blurred : 理境 := 裂蕴 (在 今) (获 今)。");
    reads_back(&format!("{told}\n律曰 甲|a : (明年 混) → (明年 混) 证 := λ (h : _) => h。"));
    // Neither takes the name of the other.
    refused(&format!("设 裂蕴 : 理境。\n{told}"), "其中的「裂蕴」本文已另有所指");
    refused(&told.replace("设 今 ", "设 裂蕴 : 理境。\n设 今 "), "「裂蕴」已有定义，是「引」带来的单元");
    // Nor when the chapter that stated it is over, unless the library's is asked for by name.
    let next = "设 倍 : 数 → 数。 律曰 一|t1 : 倍 3 = 倍 3 证 := 展。\n续篇 S2 「后」 「Next」。\n引 因网。\n律曰 二|t2 : 倍 3 = 6 证 := 展。";
    refused(next, "与前面一篇所说的「倍」不是一回事");
    accepted(&next.replace("引 因网", "引 倍"));
    refused(&next.replace("设 倍 : 数 → 数。", "设 今 : 数。 记法 前缀 倍 〔x〕 := 今 + 〔x〕。"), "与前面一篇所说的「倍」不是一回事");
}

#[test]
fn a_word_is_a_sentence_whatever_it_leaves_out() {
    let left = "没有说到「今」，把「今」改指别处";
    let calm = |what: &str| says(what).replacen("律曰", "定义 国泰|calm 设阶 u {物 : Type u} (x : 物) : 理境 := x = x。\n律曰", 1);
    refused(&calm("明年 (有鱼 ∧ 国泰 3)"), left);
    refused(&calm("明年 (有鱼 ∧ (@ 国泰 0) 数 3)"), left);
    accepted(&calm("(明年 有鱼) ∧ (今年 ((@ 国泰 0) 数 今))"));
    // Its type has a name, here or in a chapter before, or in the library.
    let next = "定义 动向|Move (物 : Type 0) : Type 0 := 物 → 物 → 理境。 定义 后随|follows : 动向 数 := λ (a : 数) (b : 数) => b = 数继 a。\n";
    let what = says("明年 (有鱼 ∧ 后随 0 1)");
    refused(&format!("{next}{what}"), left);
    refused(&format!("{next}续篇 S2 「后」 「Next」。\n{what}"), left);
    refused(&format!("引 裂蕴。\n{}", says("明年 (有鱼 ∧ 图动 数继 0 1)")), left);
}

#[test]
fn a_variable_called_like_a_word_is_printed_apart_from_it() {
    let body = "引 裂蕴。 设 今 : 数。 设 恒常 : ∀ (顺 : 数 → 数), 顺 今 = 顺 0。 定义 早|early : 理境 := 今 = 0。
        律曰 一|t1 (迭 : 数 → 数) (甲 : 迭 今 = 3) : 迭 今 = 3 证 := 甲。
        律曰 二|t2 (裂蕴 : 理境) : 裂蕴 → (@ 裂蕴 0 0) 数 数 (λ (x : 数) => x) (λ (x : 数) => x = 今) → 早 → 早
          证 := λ (_ : _) (_ : _) (h : _) => h。
        律曰 三|t3 : (∀ (迭 : 数), 改 今 为 迭; 早) → 真 证 := λ (_ : _) => 真立。";
    let whole = &chapter(body).carried[1].whole;
    assert!(whole.contains("(恒常 : ∀ (顺_2 : 数 → 数), 顺_2 今 = 顺_2 0)"), "{whole}");
    reads_back(body);
}

/// Whether what is stated is a sentence is a question to the kernel, which here has to count
/// down from 2 to the power `k`. If a limit stops it, nobody knows, and the text is refused.
#[test]
fn a_question_the_kernel_did_not_finish_is_no_answer() {
    let states = |k: usize| {
        let mut body = String::from(
            "定义 倍|twice (n : 数) : 数 := 析 n 归 (λ (_ : 数) => 数) { | 数零 => 数零 | 数继 (_m ih) => 数继 (数继 ih) }。
定义 族|family (n : 数) : Type 0 := 析 n 归 (λ (_ : 数) => Type 0) { | 数零 => 数 | 数继 (_m ih) => ih }。
定义 幂0|p0 : 数 := 数继 数零。
",
        );
        for i in 1..=k {
            body += &format!("定义 幂{i}|p{i} : 数 := 倍 幂{}。\n", i - 1);
        }
        body + &format!("设 某 : 族 幂{k}。\n")
    };
    accepted(&states(3));
    refused(&states(26), "内核未及判定");
}
