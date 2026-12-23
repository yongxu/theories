//! A word that a numeral, a phrase (句曰, 记法), a 推 rule or the compiler itself
//! writes is always the defined word. A reader's binder of the same name does
//! not take it over, and neither does a binder inside the phrase. Nor can a name
//! be given that would always be read as something else.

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
/// shares its name with a word of the form. Two forms that read differently look
/// different, also when only what a blank can see differs.
#[test]
fn a_form_is_shown_as_written() {
    let shown = |form: &str| {
        let doc = format!("篇 SAY 「说」 「Say」。\n引 通用记法。\n{GIVEN}{form}\n");
        let b = GeneralSession::with_bootstrap().unwrap().compile(&doc).unwrap();
        // The last one written, wherever the list has put it.
        let place = |surface: &str| form.rfind(&format!("「{surface}」"));
        b.active_notations.iter().max_by_key(|n| place(&n.surface)).unwrap().expansion.clone()
    };
    let twice = shown("句曰 「〔a〕 两说」 := 合 (∀ (x : 数), x = x) (∀ (x : 数), x = 〔a〕)。");
    assert!(!twice.contains("_g"), "{twice}");
    let clash = shown("句曰 「取外 〔t〕」 := (λ (原数 : 数) => (@ 原数)) 〔t〕。");
    assert!(clash.contains("原数_g0"), "{clash}");
    // The writer of 和 cannot see `j`; the writer of 加 can.
    let w = "句曰 「设三 〔b〕」 := (λ (k : 数) => 〔b〕) 3。 句曰 「双设 〔b〕」 := (λ (j : 数) => (λ (k : 数) => 〔b〕) 3) 4。 ";
    let inner = shown(&format!("{w}句曰 「加 〔b〕」 := (λ (j : 数) => 设三 (数加 省境(数) 〔b〕)) 4。"));
    let outer = shown(&format!("{w}句曰 「和 〔b〕」 := 双设 (数加 省境(数) 〔b〕)。"));
    assert!(inner.contains("省境") && outer.contains("省境"), "{inner} / {outer}");
    assert_ne!(inner, outer);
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

/// A name that would always be read as something else cannot be given.
#[test]
fn a_word_of_the_language_is_nobodys_name() {
    for law in ["(型 : Type 1) : 型 = Type", "(Type : Type 1) : Type = 型", "(理境 : Type 0) : 理境 = Prop", "(展 : 0 = 1) : 0 = 0", "(成 : 数 → 数) : 0 = 0"] {
        refused(&format!("律曰 伪|f {law} 证 := 展。"), "E-GEN-RESERVED");
    }
    for def in ["定义 展|x : 数 := 0。", "定义 某|by : 数 := 0。", "立型 丙|C : Type 0 | 构 成|c : 丙。", "定义 甲|a : 数 := 置 得 : 数 为 0; 得。", "定义 甲|a (h : ∃ (n : 数), n = n) : 0 = 0 := 拆 h 得 (型, 证); 展。"] {
        refused(def, "E-GEN-RESERVED");
    }
    // `_` is a variable nobody will use, and nothing else.
    for def in ["定义 _|x : 数 := 5。", "定义 某|_ : 数 := 5。", "记法 前缀 _ 〔x〕 := 数继 〔x〕。", "句曰 「_ 〔x〕」 := 数继 〔x〕。"] {
        refused(def, "E-GEN-RESERVED");
    }
    // Names that are not written after 定义 or 律曰.
    let g = "定义 泛甲|geng (a : 数) (_n : 数) : 数 := a。 定义 原乙|origh (_n : 数) : 数 := 1。";
    for name in ["展", "省境", "_"] {
        refused(&format!("{g} 回填核对 原乙 依 泛甲 (1) 于 (n : 数) 名 {name}。"), "E-GEN-RESERVED");
    }
    refused("记法 前缀 甲归 〔x〕 := 数继 〔x〕。 立型 甲|J : Type 0 | 构 甲一|j1 : 甲。", "E-GEN-RESERVED");
    // A phrase cannot open with a word that is always read before phrases are.
    refused("句曰 「换 〔a〕 得 〔b〕」 := 合 〔a〕 〔b〕。", "E-GEN-RESERVED");
    // A level called 零 would be read as level 0.
    let law = |u: &str| format!("律曰 甲|a 设阶 {u} (A : Type {u}) (x : A) : x = x 证 := 展。");
    refused(&law("零"), "E-GEN-RESERVED");
    assert_eq!(root(&law("u")), root(&law("一")));
    // `as` has a meaning only where a name cannot stand.
    assert_eq!(root("定义 甲|a (as : 数) : 数 → 数 := λ b => as。"), root("定义 甲|a (某 : 数) : 数 → 数 := λ as => 某。"));
    // The word may still open the body after an untyped binder.
    root("定义 甲|a (h : 0 = 0) : (0 = 0) → ((0 = 0) ∧ (0 = 0)) := λ x 成(h, x)。");
}

#[test]
fn an_operator_is_nobodys_name() {
    let ops = "定义 倍加|dbl (a : 数) : 数 := 数加 a a。 记法 前缀 倍 〔x〕 := 倍加 〔x〕。 记法 中缀 〔x〕 先 〔y〕 := 数加 〔x〕 〔y〕。 记法 后缀 〔x〕 后 := 数继 〔x〕。\n";
    for law in ["(倍 : 数 → 数) : 倍 3 = 6", "(取 : 数 → 数 → 数) (先 : 数) : (1 先 2) = 3", "(取 : 数) (后 : 数) : (取 后) = 数继 取"] {
        refused(&format!("{ops}律曰 伪|f {law} 证 := 展。"), "E-GEN-RESERVED");
    }
    root(&format!("{ops}律曰 甲|a (n : 数) : (n 后) = 数继 n 证 := 展。"));
    // Whichever of the two comes first.
    refused(&format!("{ops}定义 倍|d : 数 := 0。"), "E-GEN-RESERVED");
    refused("定义 倍|d (a : 数) : 数 := 数加 a a。 记法 前缀 倍 〔x〕 := 数继 〔x〕。", "E-GEN-RESERVED");
    refused("记法 前缀 型 〔x〕 := 数继 〔x〕。", "E-GEN-RESERVED");
}

/// An operator has to come back from a text as the one sign or word it is.
#[test]
fn a_sign_is_read_back_whole() {
    for sign in ["n+", "→", "->", ":=", "，", "--", "a b", "3", ""] {
        refused(&format!("记法 中缀 〔a〕 「{sign}」 〔b〕 := 数加 〔a〕 〔b〕。"), "E-GEN");
    }
    for sign in ["⊕", "<+>", "⊕⊕", "同加", "'"] {
        root(&format!("记法 中缀 〔a〕 「{sign}」 〔b〕 := 数加 〔a〕 〔b〕。 律曰 甲|a : (1 {sign} 2) = 3 证 := 展。"));
    }
    // A longer sign takes the place of its parts, so a phrase keeps the signs it was
    // written with, and a new one may not change them.
    let (sign, phrase) = ("记法 中缀 〔a〕 「⊕⊕」 〔b〕 := 数加 〔a〕 〔b〕。", "句曰 「〔a〕 ⊕⊕ 〔b〕」 := 数乘 〔a〕 〔b〕。");
    refused(&format!("{phrase} {sign}"), "E-GEN-RESERVED");
    refused(&format!("{sign} {phrase} 律曰 甲|a : (1 ⊕⊕ 2) = 3 证 := 展。"), "E-GEN-AMBIGUOUS");
    // `(甲 ： 乙)` always gives a variable.
    refused("句曰 「〔P〕 ： 〔Q〕」 := 合 〔P〕 〔Q〕。", "E-GEN-NOTE");
    // A sign of the language inside a phrase is still that sign everywhere else, and
    // where both could be meant the sentence is refused.
    let w = "句曰 「自 〔a〕 → 〔b〕」 := 数加 〔a〕 〔b〕。 句曰 「〔a〕 同于 〔b〕， 〔c〕」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。\n";
    root(&format!("{w}律曰 甲|a (f : 数 → 数) : (自 1 → 2) = 3 证 := 展。"));
    root(&format!("{w}律曰 甲|a : (1 同于 2， 数加(3， 4)) = 10 证 := 展。"));
    refused("句曰 「〔A〕 → 〔B〕」 := 合 〔A〕 〔B〕。 律曰 伪|f (A : Prop) (B : Prop) (a : A) (b : B) : (A → B) 证 := 成(a, b)。", "E-GEN-AMBIGUOUS");
    // A word with a dot does not take the start of a longer one.
    root("句曰 「〔a〕 Eq.r 〔b〕」 := 数加 〔a〕 〔b〕。 律曰 甲|a (n : 数) : n = n 证 := (@ Eq.refl 1) 数 n。");
}

/// A word or sign inside a phrase may be the one that ends a part of the sentence. The
/// part ends where it can be read, and if that is in two places the sentence is refused.
#[test]
fn a_part_ends_where_it_can_be_read() {
    let w = "定义 首|fst2 (a : 数) (_b : 数) : 数 := a。 记法 中缀 〔a〕 ⊗ 〔b〕 := 数乘 〔a〕 〔b〕。 句曰 「〔a〕 ⊗ 〔b〕， 〔c〕」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。 句曰 「〔a〕 同于 〔b〕， 〔c〕」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。 句曰 「〔a〕 in 〔b〕」 := 数加 〔a〕 (数加 〔b〕 〔b〕)。 句曰 「由 〔a〕 得 〔b〕」 := 数加 〔a〕 〔b〕。\n";
    for says in ["数继 (1 同于 2， 4) = 8", "首 (2， 4) = 2", "首 (1 同于 2， 4， 5) = 7", "首 ((2 ⊗ 3)， 4) = 6", "(let k : 数 := 1 in k) = 1", "(let k : 数 := (1 in 2) in k) = 5", "(由 1 得 2) = 3"] {
        root(&format!("{w}律曰 甲|a : {says} 证 := 展。"));
    }
    // Also when a phrase would have been glad to take what is left open.
    refused(&format!("{w} 句曰 「首 〔x〕」 := 数继 〔x〕。 律曰 伪|f : (首 (2 ⊗ 3， 4)) = 10 证 := 展。"), "E-GEN-AMBIGUOUS");
    // The part has to be followed by what the form needs next, and the `=` of a 步证
    // always ends its part.
    let w2 = "句曰 「〔P〕 得 〔Q〕」 := 〔P〕 → 〔Q〕。 句曰 「〔a〕 止」 := 数继 〔a〕。 句曰 「〔a〕 = 〔b〕 于 〔c〕」 := 〔a〕 = (数加 〔b〕 〔c〕)。 句曰 「〔a〕 <= 〔b〕」 := 不逾 〔a〕 〔b〕。\n";
    root(&format!("{w2}律曰 甲|a (P : 数 → Prop) (a : 数) (b : 数) (h : a = b) (hb : P b) : P a 证 := 逆换 h 得 hb。"));
    root(&format!("{w2}律曰 甲|a (n : 数) (_h : n <= n) : n = n 证 := 起 n = n = n 止。"));
    // (Also when `=` itself comes from a phrase and not from 通用记法.)
    let own = "篇 SAY 「说」 「Say」。 句曰 「〔a〕 = 〔b〕」 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。 律曰 甲|a (n : 数) : n = n 证 := 起 n = n = n 止。";
    GeneralSession::with_bootstrap().unwrap().compile(own).unwrap();
    for says in ["首 (2 ⊗ 3， 4) = 6", "(let k : 数 := 1 in 2 in k) = 4"] {
        refused(&format!("{w}律曰 伪|f : {says} 证 := 展。"), "E-GEN-AMBIGUOUS");
    }
}

/// A long sentence with a mistake in it is refused without trying every way its
/// variables could reach.
#[test]
fn a_long_sentence_is_read_in_reasonable_time() {
    let parts: Vec<String> = (1..=18).map(|k| format!("∀ (x{k} : 数), x{k} = {}", if k < 18 { "0" } else { "" })).collect();
    refused(&format!("句曰 「〔P〕 且 〔Q〕」 := 合 〔P〕 〔Q〕。 律曰 甲|a : {} 证 := 展。", parts.join(" 且 ")), "E-GEN-PATTERN-WORD");
    // Where it matters which variables are in sight there may be too many ways: it gives
    // up on some, and refuses.
    let names = "零 逆 省阶 省型阶 升 succ 大 max 极大 imax p q r s t u v w";
    let parts: Vec<String> = names.split(' ').map(|x| format!("∀ ({x} : 数), {x} = {}", if x == "w" { "" } else { "0" })).collect();
    refused(&format!("句曰 「〔P〕 且 〔Q〕」 := 合 〔P〕 〔Q〕。 律曰 甲|a 设阶 p q r s t u v w : {} 证 := 展。", parts.join(" 且 ")), "E-GEN-");
}

/// Some words have a meaning in one place only. They may be names, but not in a
/// sentence where both could be meant.
#[test]
fn a_word_with_two_meanings_in_one_place_is_refused() {
    let zero = |x: &str, says: &str| format!("律曰 甲|a ({x} : 数) (g : Type 1 → 数 → 数) : (g {says} {x}) = (g (Type) {x}) 证 := 展。");
    refused(&zero("零", "Type"), "E-GEN-AMBIGUOUS");
    assert_eq!(root(&zero("零", "(Type)")), root(&zero("某", "Type")));
    refused("律曰 伪|f (大 : 数 → 数 → 数) (g : Type 3 → 数 → 数) : (g Type (大 1 2)) = (g Type (大 2 1)) 证 := 展。", "E-GEN-AMBIGUOUS");
    refused("定义 大|big (a : 数) (_b : 数) : 数 := a。 律曰 甲|a 设阶 u (A : Type (大 u 0)) : A = A 证 := 展。", "E-GEN-AMBIGUOUS");
    refused("律曰 甲|a 设阶 u (u : 数) (g : Type (升 u) → 数) : (g Type u) = (g Type u) 证 := 展。", "E-GEN-AMBIGUOUS");
    // The level a sentence declares is nearer than a word from elsewhere.
    root("定义 u|uu : 数 := 0。 律曰 甲|a 设阶 u (A : Type u) (x : A) : x = x 证 := 展。");
    let turned = |x: &str, says: &str| format!("律曰 甲|a ({x} : (0 = 0) → (0 = 1)) (h : 0 = 0) : 0 = 1 证 := 起 0 = 1 由 {says} 止。");
    refused(&turned("逆", "逆 h"), "E-GEN-AMBIGUOUS");
    assert_eq!(root(&turned("逆", "(逆 h)")), root(&turned("某", "某 h")));
    root("律曰 甲|a (h : 1 = 0) : 0 = 1 证 := 起 0 = 1 由 逆 h 止。");
    // An operator or a phrase can be meant as well as a name.
    refused("记法 后缀 〔A〕 零 := 〔A〕 → 数。 律曰 伪|f : (Type 零) = (Type) 证 := 展。", "E-GEN-AMBIGUOUS");
    for form in ["记法 前缀 逆 〔h〕 := 存 〔h〕。", "句曰 「逆 〔h〕」 := 存 〔h〕。"] {
        let w = format!("律曰 存|keep (h : 0 = 1) : 0 = 1 证 := h。 {form}");
        refused(&format!("{w} 律曰 甲|a (h : 1 = 0) : 0 = 1 证 := 起 0 = 1 由 逆 h 止。"), "E-GEN-AMBIGUOUS");
        root(&format!("{w} 律曰 甲|a (h : 0 = 1) : 0 = 1 证 := 起 0 = 1 由 (逆 h) 止。"));
    }
    // A variable is one only where it is seen: not after its own part, and in 回填核对
    // already in the arguments, though 于 comes after them.
    root("律曰 甲|a (_h : ∀ (零 : 数), 零 = 零) (A : Type 零) (x : A) : x = x 证 := 展。");
    root("律曰 甲|a (零 : Type 零) (x : 零) : x = x 证 := 展。");
    root("立型 丙|Cc : Type 1 | 构 丙一|cc1 (零 : 数) : 丙 | 构 丙二|cc2 (A : Type 零) : 丙。");
    refused("立型 丙|Cc : Type 1 | 构 丙一|cc1 (零 : 数) (A : Type 零) : 丙。", "E-GEN-AMBIGUOUS");
    root("句曰 「u 〔a〕」 := 数继 〔a〕。 律曰 甲|a 设阶 u (A : Type u) (x : A) : x = x 证 := 展。");
    refused("句曰 「型 〔x〕」 := 数继 〔x〕。 律曰 甲|a (零 : 数) : (型 零) = 数继 零 证 := 展。", "E-GEN-AMBIGUOUS");
    let fill = "定义 阶数|lvn (_A : Type 1) (n : 数) : 数 := n。 定义 泛用|genf (f : 数 → 数) (n : 数) : 数 := f n。 定义 原用|origf (n : 数) : 数 := n。";
    refused(&format!("{fill} 回填核对 原用 依 泛用 (阶数 Type 零) 于 (零 : 数) 名 核乙。"), "E-GEN-AMBIGUOUS");
    root(&format!("{fill} 回填核对 原用 依 泛用 (阶数 Type 零) 于 (某 : 数) 名 核乙。"));
}

/// The words that end the list of levels do so in both languages.
#[test]
fn levels_end_where_the_next_part_begins() {
    let law = |univ: &str, wall: &str| format!("定义 甲|a {univ} u {wall} (A : Type u) (x : A) : A := x。");
    assert_eq!(root(&law("设阶", "壁 验")), root(&law("univ", "wall yan")));
}

/// 省境 takes a variable that whoever wrote it can see. In a blank of a phrase the
/// variables of the phrase are not among them.
#[test]
fn what_is_said_in_a_blank_sees_no_variable_of_the_phrase() {
    let w = "句曰 「设三 〔b〕」 := (λ (k : 数) => 〔b〕) 3。 句曰 「设二 〔b〕」 := (λ (k : 数) (k : 数) => 〔b〕) 3 4。 句曰 「前数 〔n〕 否则 〔b〕」 := 析 〔n〕 归 (λ (_ : 数) => 数) { | 数零 () => 0 | 数继 (p _h) => 〔b〕 }。 句曰 「加四 〔b〕」 := (λ (j : 数) => 设三 (数加 省境(数) 〔b〕)) 4。\n";
    // The reader has no variable, so there is none to take.
    for says in ["(设三 省境(数)) = 3", "(设二 省境(数)) = 4", "(前数 5 否则 省境(数)) = 4", "(加四 省境(数)) = 8", "(设三 (设三 省境(数))) = 3"] {
        refused(&format!("{w}律曰 伪|f : {says} 证 := 展。"), "E-GEN-OMIT");
    }
    // The reader has one, whatever it is called: it is that one.
    for says in ["(设三 省境(数)) = 某", "(设二 省境(数)) = 某", "(前数 5 否则 省境(数)) = 某", "(设三 (设三 (数继 省境(数)))) = 数继 某"] {
        for name in ["某", "k", "p", "_h"] {
            root(&format!("{w}律曰 甲|a ({name} : 数) : {} 证 := 展。", says.replace('某', name)));
        }
    }
    // One bound inside the blank is the reader's too, and the phrase may use its own.
    root(&format!("{w}律曰 甲|a : (设三 ((λ (k : 数) => 省境(数)) 5)) = 5 证 := 展。"));
    root(&format!("{w}律曰 甲|a : (加四 1) = 5 证 := 展。"));
    // A 推 in a blank looks for its variables from there as well.
    let w = format!("{w}律曰 二说|two (n : 数) (_m : 数) : n = n 证 := 展。 推曰 就二 依 二说 (z) := 二说 〔z〕 省境(数)。\n");
    refused(&format!("{w}律曰 甲|a : 0 = 0 证 := 设三 (推 就二(0))。"), "E-GEN-OMIT");
    root(&format!("{w}律曰 甲|a (k : 数) : 0 = 0 证 := 设三 (推 就二(0))。"));
    refused(&format!("{w}律曰 甲|a : 0 = 0 证 := 推 就二(省境(数))。"), "E-GEN-OMIT");
    // A blank handed on through a 推 into the blank of its rule.
    let w = "律曰 本律|base (n : 数) : n = n 证 := 展。 立型 带据|W 归 带据归|W.rec : Type 0 | 构 带|W.mk (值 : 数) (_据 : 值 = 值) : 带据。 定义 取值|val (w : 带据) : 数 := 析 w 归 (λ (_ : 带据) => 数) { | 带 (a _b) => a }。 推曰 就带 依 本律 (z) := (λ (m : 数) (_ : 数) => 带 〔z〕 (本律 〔z〕)) 0 1。 句曰 「依三 〔b〕」 := (λ (k : 数) => 推 就带(〔b〕)) 3。 句曰 「再三 〔b〕」 := (λ (j : 数) => 依三 (数加 (数加 0 省境(数)) 〔b〕)) 4。\n";
    refused(&format!("{w}律曰 伪|f : 取值 (依三 省境(数)) = 3 证 := 展。"), "E-GEN-OMIT");
    refused(&format!("{w}律曰 伪|f : 取值 (再三 省境(数)) = 8 证 := 展。"), "E-GEN-OMIT");
    for x in ["某", "m", "k", "j"] {
        root(&format!("{w}律曰 甲|a ({x} : 数) : 取值 (依三 省境(数)) = {x} 证 := 展。"));
    }
    root(&format!("{w}律曰 甲|a : 取值 (再三 1) = 5 证 := 展。"));
    // `_` stands for something its writer could have said.
    let w = "句曰 「皆等 〔b〕」 := ∀ (k : 数), k = 〔b〕。 句曰 「皆零 〔b〕」 := ∀ (_k : 数), 〔b〕 = 0。";
    refused(&format!("{w} 律曰 伪|f : 皆等 _ 证 := λ (k : 数) => 展。"), "E-GEN-REFL");
    root(&format!("{w} 律曰 甲|a : 皆零 _ 证 := λ (k : 数) => 展。"));
    // A type left out is worked out all the same.
    let w = "立型 束|Fam (n : 数) : Type 0 | 构 束一|fam1 : 束 n。 定义 每束|each (P : ∀ (n : 数), 束 n → Prop) : Prop := ∀ (n : 数) (v : 束 n), P n v。 句曰 「诸束皆 〔P〕」 := 每束 (λ (n : 数) => 〔P〕)。";
    for says in ["∃ w, v = w", "∀ w, v = w", "∃ (w : _), v = w"] {
        root(&format!("{w} 定义 甲|a : Prop := 诸束皆 (λ v => {says})。"));
    }
    // Every variable that could have the type counts, also when the type is written in
    // another way or not at all.
    let of = |ty: &str| format!("立型 束|Fam (n : 数) : Type 0 | 构 束一|fam1 : 束 n。 律曰 甲|a (p : {ty}) (q : 束 (数加 0 0)) : 省境(束 0) = q 证 := 展。");
    root(&of("束 1"));
    refused(&of("束 0"), "E-GEN-AMBIGUOUS");
    root("立型 束|Fam (n : 数) : Type 0 | 构 束一|fam1 : 束 n。 定义 甲|a (时 : 束 19) (刻 : 束 20) : 束 19 := 省境(束 19)。");
    refused("律曰 甲|a (n : 数) : ((λ x => 省境(数)) 5) = n 证 := 展。", "E-GEN-AMBIGUOUS");
    // What the compiler binds on the way through 拆 is nobody's.
    refused("定义 甲|a (h : (0 = 0) ∧ ((1 = 1) ∧ (2 = 2))) : (1 = 1) ∧ (2 = 2) := 拆 h 得 (a, b, c); 省境((1 = 1) ∧ (2 = 2))。", "E-GEN-OMIT");
}

/// What a 推 rule rests on is looked up when it is registered, so every word in it
/// has to be there by then.
#[test]
fn a_rule_cannot_rest_on_a_word_to_come() {
    let law = "律曰 本律|base (n : 数) : n = n 证 := 展。";
    let rule = "推曰 借理 依 本律 (x) := 后据 〔x〕 (本律 〔x〕)。";
    let posit = "立据 后据|later 壁 (验) (n : 数) (_h : n = n) : n = 0。";
    let proved = "律曰 后据|later (n : 数) (_h : n = n) : n = n 证 := _h。";
    refused(&format!("{law} {rule} {posit}"), "E-GEN-RULE-UNKNOWN");
    refused(&format!("{law} {rule} {proved}"), "E-GEN-RULE-UNKNOWN");
    refused(&format!("{law} {posit} {rule}"), "E-GEN-RULE-UNPROVED");
    root(&format!("{law} {proved} {rule} 律曰 甲|a (m : 数) : m = m 证 := 推 借理(m)。"));
    // Nor on a rule to come, itself included, nor on a constructor to come.
    for other in ["借理", "无此法"] {
        refused(&format!("{law} 推曰 借理 依 本律 (x) := 同传(本律 〔x〕, 推 {other}(〔x〕))。"), "E-GEN-RULE-UNKNOWN");
    }
    root(&format!("{law} 推曰 先理 依 本律 (x) := 本律 〔x〕。 推曰 借理 依 本律 (x) := 同传(本律 〔x〕, 推 先理(〔x〕))。 律曰 甲|a : 0 = 0 证 := 推 借理(0)。"));
    let rule = "推曰 借理 依 本律 (x) := 析 〔x〕 { | 后造 (h) => 同传(本律 0, h) }。";
    let of = |given: &str, wall: &str| format!("{given} 立型 后型|Later {wall} : Prop | 构 后造|Later.mk (h : 0 = 假零) : 后型。");
    let posit = of("立据 假零|fake0 壁 (验) : 数。", "壁 (验)");
    let plain = of("定义 假零|fake0 : 数 := 0。", "");
    refused(&format!("{law} {rule} {plain}"), "E-GEN-RULE-UNKNOWN");
    refused(&format!("{law} {posit} {rule}"), "E-GEN-RULE-UNPROVED");
    root(&format!("{law} {plain} {rule} 律曰 甲|a (e : 后型) : 0 = 假零 证 := 推 借理(e)。"));
}
