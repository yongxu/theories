//! A word that a numeral, a phrase (句曰, 记法), a 推 rule or the compiler itself
//! writes is always the defined word. A reader's binder of the same name does
//! not take it over, and neither does a binder inside the phrase.

use daoli_wen_skin::classical::general::GeneralSession;

fn compile(body: &str) -> Result<String, String> {
    let doc = format!("篇 SAY 「说」 「Say」。\n引 通用记法。\n{body}\n");
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    sess.compile(&doc).map(|b| b.chapters[0].root_hex.clone()).map_err(|e| e.to_string())
}

/// The kernel identity of what was said. It does not depend on binder names.
fn root(body: &str) -> String {
    compile(body).unwrap_or_else(|e| panic!("{body}\n{e}"))
}

fn refused(body: &str, why: &str) {
    let err = compile(body).expect_err(body);
    assert!(err.contains(why), "{body}\nrefused for another reason: {err}");
}

/// `law` reads the same whether its binder is called `某` or takes the word's name.
fn name_makes_no_difference(word: &str, law: &str) {
    assert!(law.contains("某"));
    assert_eq!(root(law), root(&law.replace('某', word)), "{word}: {law}");
}

const GIVEN: &str = "定义 原数|given : 数 := 0。 定义 首|fst2 (a : 数) (_b : 数) : 数 := a。\n";

#[test]
fn a_numeral_is_a_number() {
    refused("律曰 伪|f (数零 : 数) : 0 = 数零 证 := 展。", "E-GEN-REFL");
    refused("律曰 伪|f (数继 : 数 → 数) : 1 = 数继 0 证 := 展。", "E-GEN-REFL");
    name_makes_no_difference("数零", "律曰 甲|a (某 : 数) (h : 0 = 某) : 某 = 0 证 := 同对 h。");
    name_makes_no_difference("数继", "律曰 甲|a (某 : 数) (h : 2 = 某) : 某 = 2 证 := 同对 h。");
    name_makes_no_difference("数零", "定义 甲|a : 数 → 数 := λ (某 : 数) => 析 某 归 (λ (_ : 数) => 数) { | 数零 () => 0 | 数继 (n _h) => 1 }。");
}

#[test]
fn a_phrase_keeps_its_words() {
    let w = format!("{GIVEN}句曰 「〔a〕 偏」 := 首 原数 〔a〕。 记法 中缀 〔a〕 ⊕ 〔b〕 := 首 〔a〕 〔b〕。 记法 前缀 § 〔a〕 := 首 〔a〕 原数。 记法 后缀 〔a〕 ‡ := 首 原数 〔a〕。\n");
    refused(&format!("{w}律曰 伪|f (原数 : 数) : (1 偏) = 原数 证 := 展。"), "E-GEN-REFL");
    for says in ["(某 偏) = 0", "(某 ‡) = 0", "(§ 某) = 某", "(某 ⊕ 1) = 某", "((某 ⊕ 1) 偏) = 原数"] {
        let law = format!("律曰 甲|a (某 : 数) : {says} 证 := 展。");
        let plain = root(&format!("{w}{law}"));
        // The last sentence says 原数 itself, so only 首 may be taken there.
        let names: &[&str] = if says.contains("原数") { &["首"] } else { &["原数", "首"] };
        for name in names {
            assert_eq!(plain, root(&format!("{w}{}", law.replace('某', name))), "{name}: {says}");
        }
    }
    // A function of the right type takes over the head just as little.
    refused(&format!("{w}律曰 伪|f (首 : 数 → 数 → 数) : (1 ⊕ 2) = 首 1 2 证 := 展。"), "E-GEN-REFL");
}

/// `(@ 词)` and a bare word mean the same inside a phrase, also under a binder
/// that has to be renamed, and also when the new name is taken.
#[test]
fn a_binder_inside_a_phrase_takes_only_its_own() {
    let w = format!("{GIVEN}句曰 「取外 〔t〕」 := (λ (原数 : 数) => (@ 原数)) 〔t〕。 句曰 「取内 〔t〕」 := (λ (原数 : 数) => 原数) 〔t〕。\n");
    for more in ["", "定义 原数_g0|other : 数 := 1。\n"] {
        for name in ["原数", "某", "原数_g0"] {
            let law = |says: &str| format!("{w}{more}律曰 甲|a ({name} : 数) : {says} 证 := 展。");
            root(&law(&format!("(取外 {name}) = 0")));
            root(&law(&format!("(取内 {name}) = {name}")));
            refused(&law(&format!("(取外 {name}) = 1")), "E-GEN-REFL");
            refused(&law(&format!("(取内 {name}) = 0")), "E-GEN-REFL");
        }
    }
    // A phrase used under another phrase's binder.
    let nest = format!("{w}句曰 「是原数 〔a〕」 := 首 原数 〔a〕。 句曰 「设数 〔t〕 为 〔b〕」 := (λ (原数 : 数) => 是原数 〔t〕) 〔b〕。\n");
    root(&format!("{nest}律曰 甲|a (n : 数) : (设数 n 为 3) = 0 证 := 展。"));
    refused(&format!("{nest}律曰 伪|f (n : 数) : (设数 n 为 3) = 3 证 := 展。"), "E-GEN-REFL");
}

#[test]
fn a_rule_keeps_its_theorem_and_its_words() {
    let law = "律曰 本律|base (n : 数) : n = n 证 := 展。 ";
    for rule in ["推曰 用本 依 本律。", "推曰 用本 依 本律 (x) := 本律 〔x〕。"] {
        let says = |binder: &str| format!("{law}{rule} 律曰 甲|a (m : 数) ({binder} : ∀ (n : 数), n = n) : m = m 证 := 推 用本(m)。");
        assert_eq!(root(&says("某")), root(&says("本律")), "{rule}");
        refused(&format!("{law}{rule} 律曰 伪|f (本律 : ∀ (n : 数), n = 0) (m : 数) : m = 0 证 := 推 用本(m)。"), "E-GEN");
    }
}

/// What the compiler works out and writes back is not taken over either.
#[test]
fn what_the_compiler_writes_back_keeps_its_words() {
    // `=` writes down the type of its sides; the type here is a defined word.
    let w = "立型 色|Hue 归 色归|Hue.rec : Type 0 | 构 红|Hue.red : 色 | 构 青|Hue.blue : 色。 定义 正色|main : 色 := 红。\n";
    for word in ["色", "红", "正色", "同", "同反"] {
        name_makes_no_difference(word, &format!("{w}律曰 甲|a (h : 正色 = 青) (某 : 数) : 青 = (@ 正色) 证 := 同对 h。"));
    }
    // A bare word is still the nearest binder.
    root(&format!("{w}律曰 甲|a (红 : 数) : 红 = 红 证 := 展。"));
    refused(&format!("{w}律曰 伪|f (正色 : 色) : 正色 = 红 证 := 展。"), "E-GEN-REFL");
}

/// A variable that an inner binder hides cannot be named any more, but what the
/// compiler works out may still be about it.
#[test]
fn a_hidden_variable_is_still_itself() {
    // 省型
    let law = |inner: &str| format!("律曰 伪|f (n : 数) (h : n = 0) ({inner} : 数) : 省型(h) → {inner} = 0 证 := λ (k : {inner} = 0) => k。");
    refused(&law("n"), "TypeMismatch");
    refused(&law("m"), "TypeMismatch");
    // 省境
    let law = |says: &str, inner: &str| format!("定义 甲|a (X : Type 0) ({inner} : Prop) : 省境(Type 0) → 省境({says}) := λ (x : 省境(Type 0)) => x。");
    assert_eq!(root(&law("Type 0", "X")), root(&law("Type 0", "Y")));
    refused(&law("Prop", "X"), "TypeMismatch");
    refused(&law("Prop", "Y"), "TypeMismatch");
    // The binder that hides it may be one the reader never sees.
    let w = "定义 束|fam (_n : 数) : Type 0 := 数。 句曰 「〔a〕 恒定」 := ∀ (x : 数), 〔a〕 = 〔a〕。\n";
    let law = |x: &str| format!("{w}律曰 甲|a ({x} : 数) (v : 束 {x}) : v 恒定 证 := λ (_ : 数) => 同反 v。");
    assert_eq!(root(&law("x")), root(&law("y")));
    // `_` twice, with an induction hypothesis about the outer one.
    let law = |a: &str, b: &str| format!("定义 双比|cmpb (a b : 数) : Prop := 析 a 归 (λ (_ : 数) => Prop) {{ | 数零 () => 0 = 0 | 数继 ({a} 前) => 析 b 归 (λ (_ : 数) => Prop) {{ | 数零 () => 0 = 1 | 数继 ({b} 后) => 前 = 后 }} }}。");
    assert_eq!(root(&law("_", "_")), root(&law("_m", "_n")));
}

/// Names the compiler makes up are not words, so no definition can meet one.
#[test]
fn the_compilers_own_variables_are_not_words() {
    let w = "立型 甲双|PairA : Type 0 | 构 成双|pairA (_左 : 数) (_右 : 数) : 甲双。 立型 甲三|TripA : Type 0 | 构 成三|tripA (_首 : 数) (_余 : 甲双) : 甲三。\n";
    for spare in ["某", "_x0", "_x1", "_x2"] {
        let w = format!("{w}定义 {spare}|spare : 甲双 := 成双 0 0。 定义 取余|rest (p : 甲三) : 甲双 := 拆 p 得 (a, b, c); {spare}。\n");
        root(&format!("{w}律曰 甲|a : 取余 (成三 7 (成双 1 2)) = 成双 0 0 证 := 展。"));
        refused(&format!("{w}律曰 伪|f : 取余 (成三 7 (成双 1 2)) = 成双 1 2 证 := 展。"), "E-GEN-REFL");
    }
    // `_` in 拆 is the reader's own.
    let law = |a: &str| format!("律曰 甲|a (h : ∃ (k : 数), (k = 0) ∧ (k = 0)) : 0 = 0 证 := 拆 h 得 ({a}, r); 同传(同对((拆 r 得 (p, q); p)), (拆 r 得 (p, q); q))。");
    assert_eq!(root(&law("_")), root(&law("w")));
}

/// 问读 asks the kernel under a name of its own; a word of the reader's with a
/// similar name does not change the answer.
#[test]
fn asking_for_readings_does_not_depend_on_the_readers_words() {
    let classes = |word: &str| {
        let doc = format!("篇 SAY 「说」 「Say」。\n引 通用记法。\n定义 顺合|seqc (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ g (f x)。 记法 中缀 〔f〕 连 〔g〕 := 顺合 〔f〕 〔g〕。 定义 {word} : 数 := 0。\n问读 (f : 数 → 数) (g : 数 → 数) (h : 数 → 数) : f 连 g 连 h。\n");
        let b = GeneralSession::with_bootstrap().unwrap().compile(&doc).unwrap();
        let r = &b.chapters[0].readings[0];
        (r.classes.len(), r.all_equivalent)
    };
    for word in ["某", "__ask_probe", "__问读核"] {
        assert_eq!(classes(word), (1, true), "{word}");
    }
}

/// A form is shown as its author wrote it; a binder is renamed only when it
/// shares its name with a word of the form.
#[test]
fn a_form_is_shown_as_written() {
    let shown = |form: &str| {
        let doc = format!("篇 SAY 「说」 「Say」。\n引 通用记法。\n{GIVEN}{form}\n");
        let b = GeneralSession::with_bootstrap().unwrap().compile(&doc).unwrap();
        b.active_notations.last().unwrap().expansion.clone()
    };
    let twice = shown("句曰 「〔a〕 两说」 := 合 (∀ (x : 数), x = x) (∀ (x : 数), x = 〔a〕)。");
    assert!(!twice.contains("_g"), "{twice}");
    let clash = shown("句曰 「取外 〔t〕」 := (λ (原数 : 数) => (@ 原数)) 〔t〕。");
    assert!(clash.contains("原数_g0"), "{clash}");
}

/// Inside its own constructors a type may be named by a phrase, next to a field
/// of the same name, also when the type has universe parameters.
#[test]
fn a_type_being_declared_is_a_word_too() {
    let decl = |field: &str| format!("记法 前缀 § 〔A〕 := 串 〔A〕。 立型 串|Str 归 串归|Str.rec 设阶 u (A : Type u) : Type u | 构 串空|Str.nil : § A | 构 串加|Str.cons ({field} : A) (余 : § A) : § A。");
    assert_eq!(root(&decl("头")), root(&decl("串")));
}

/// The names a reader gave are the names a reader is shown.
#[test]
fn a_reader_sees_the_names_as_given() {
    let mut s = GeneralSession::with_bootstrap().unwrap();
    s.compile("篇 SAY 「说」 「Say」。\n引 通用记法。\n立型 双|Two : Type 0 | 构 成双|two (左 : 数) (右 : 数) : 双。 律曰 甲|a (n : 数) (h : n = 0) : n = 0 证 := h。\n").unwrap();
    let names = |w: &str| {
        let (f, i) = s.table().item_by_name(w).unwrap();
        s.table().item_names(f, i).unwrap().clone()
    };
    assert_eq!(names("甲").params, ["n", "h"]);
    assert_eq!(names("双").ctors[0].fields, ["左", "右"]);
    let err = s.compile("篇 SAY2 「再」 「Again」。\n引 通用记法。\n律曰 甲二|b (n : 数) (m : 数) : 省境(数) = 0 证 := 展。\n").unwrap_err().to_string();
    assert!(err.contains("E-GEN-AMBIGUOUS") && !err.contains('@'), "{err}");
}

/// 回填: the parameters are written after the words they could take over.
#[test]
fn fill_back_keeps_its_words() {
    let w = "定义 泛甲|geng (a : 数) (_n : 数) : 数 := a。 定义 原乙|origh (_n : 数) : 数 := 1。";
    for name in ["乙", "泛甲", "原乙", "数零", "数继"] {
        compile(&format!("{w} 回填核对 原乙 依 泛甲 (1) 于 ({name} : 数) 名 核乙。")).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(compile(&format!("{w} 回填核对 原乙 依 泛甲 (0) 于 ({name} : 数) 名 核乙。")).is_err(), "{name}");
    }
    // Two parameters of one name are two parameters, and a word called like a
    // parameter the compiler made up is still the word.
    let w = "定义 左取|left2 (a : 数) (_b : 数) : 数 := a。 定义 右取|right2 (_a : 数) (b : 数) : 数 := b。 定义 同左|left3 (a : 数) (_b : 数) : 数 := a。 定义 fb_x0 : 数 := 1。 定义 _x0 : 数 := 1。 定义 自身|own (n : 数) : 数 := n。";
    for two in ["(n : 数) (n : 数)", "(n : 数) (m : 数)", "(_ : 数) (_ : 数)"] {
        root(&format!("{w} 回填核对 左取 依 同左 () 于 {two} 名 核乙。"));
        refused(&format!("{w} 回填核对 左取 依 右取 () 于 {two} 名 核乙。"), "E-GEN-KERNEL");
    }
    for one in ["1", "fb_x0", "_x0"] {
        refused(&format!("{w} 回填核对 自身 依 左取 ({one}) 名 核乙。"), "E-GEN-KERNEL");
    }
}
