//! Stage B2b regression & adversarial test suite for the 4 `.gwen` authoring
//! surface expressiveness upgrades:
//! 1. User-defined `句曰` binder slots (`〔定 x〕` / `〔定 x : T〕`).
//! 2. Explicit cross-chapter `设` / `改` / `例曰` carry-over (`续篇 ... 承设`).
//! 3. Generalized N-field `拆 ... 得` (0/1/2/3+ fields) + deterministic `{α}` implicits.
//! 4. Ergonomic equational rewrite & congruence sugar (`同传`/`同映` variadic, `于 <ctx>`, `换 [...]`).

use daoli_wen_skin::classical::general::bundle::compare_bundles;
use daoli_wen_skin::classical::general::{compile_document, render_carried, GeneralSession};

// ===========================================================================
// Upgrade 1: User-defined `句曰` Binder Slots (`〔定 x〕` / `〔定 x : T〕`)
// ===========================================================================

#[test]
fn binder_slots_quantifiers_sum_fix_and_dual_edition() {
    let src = r#"
篇 B2B-BINDER-1 「绑定句式正测」 「B2bBinderPos」。
引 通用记法。

// 1) Typed binder slot `〔定 x : T〕`: custom quantifier + omitted-type inference
句曰 「任取 〔定 x : T〕 使 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。

律曰 自反证|refl_custom : 任取 (n : 数) 使 (n = n)
  证 := λ (n : 数) => 展。

// Omitted type on `〔定 x : T〕` resolved deterministically from `数加 x 0`
律曰 省型绑定证|omitted_ty_binder : 任取 n 使 (n + 0 = n)
  证 := λ (n : 数) => 加零右 n。

// 2) Untyped binder slot `〔定 i〕`: custom bounded summation operator
定义 累和|nat_sum (n : 数) (f : 数 → 数) : 数 :=
  析 n 归 (λ (_ : 数) => 数) {
    | 数零 () => 0
    | 数继 (k ih) => ih + f k
  }。

句曰 「求和 〔定 i〕 至 〔n〕 之 〔e〕」 := 累和 〔n〕 (λ (〔i〕 : 数) => 〔e〕)。

律曰 求和验算|sum_check : (求和 i 至 3 之 (i + 1)) = 6
  证 := 展。

// Wildcard binder `_` must not be alpha-renamed into a named variable
律曰 匿名绑定求和|wildcard_sum : (求和 _ 至 3 之 2) = 6
  证 := 展。

// 3) Unique existence via disjoint sibling scopes binding `〔x〕`, plus
//    referencing `〔x〕` strictly inside its own binder scope
句曰 「存且唯 〔定 x : T〕 使 〔P〕」 :=
  (∃ (〔x〕 : 〔T〕), 〔P〕) ∧ (∀ (a b : 〔T〕), (λ (〔x〕 : 〔T〕) => 〔P〕) a → (λ (〔x〕 : 〔T〕) => 〔P〕) b → a = b)。

律曰 零唯一|zero_unique : 存且唯 (x : 数) 使 (x = 0)
  证 := 成(成(0, 展), λ (a b : 数) (ha : a = 0) (hb : b = 0) => 同传(ha, 同对(hb)))。

// Referencing `〔x〕` as an expression strictly inside its binder scope
句曰 「全同 〔定 x : T〕 使 〔P〕」 :=
  ∃ (〔x〕 : 〔T〕), 〔P〕 ∧ (∀ (y : 〔T〕), y = 〔x〕 → 〔P〕)。

律曰 全同证|self_ref_in_scope : 全同 (x : 数) 使 (x = 0)
  证 := 成(0, 成(展, λ (y : 数) (hy : y = 0) => 展))。

// 4) Dependent two-binder telescope
句曰 「依双 〔定 x : A〕 与 〔定 y : B〕 使 〔P〕」 :=
  ∀ (〔x〕 : 〔A〕) (〔y〕 : 〔B〕), 〔P〕。

律曰 依双证|dep_double : 依双 (A : Type 0) 与 (a : A) 使 (a = a)
  证 := λ (A : Type 0) (a : A) => 展。

// 5) Custom fixpoint syntax under `Wall::YUN`
句曰 「不动 〔定 f : T〕 乃 〔e〕」 := 驻 (〔f〕 : 〔T〕) => 〔e〕。

定义 运例|yun_fix 壁 (运) : 数 → 数 :=
  不动 (self : 数 → 数) 乃 (λ (n : 数) => n)。
"#;
    let bundle = compile_document(src).expect("binder-slot positive suite must compile");
    let ch = &bundle.chapters[0];
    assert!(ch.dual_edition_verified, "must pass empty-store Zh/En dual-edition check");

    // Verify pure-Li chapter (without the Wall::YUN def) has wall_bits == 0
    let pure_src = src.split("// 5) Custom fixpoint").next().unwrap();
    let pure_bundle = compile_document(pure_src).expect("pure-Li subset must compile");
    assert_eq!(pure_bundle.chapters[0].wall_bits, 0);
    assert!(pure_bundle.chapters[0].dual_edition_verified);
}

#[test]
fn binder_slots_capture_avoiding_alpha_renaming_and_inblank_visibility() {
    let src = r#"
篇 B2B-BINDER-2 「捕获规避与作用域」 「B2bBinderCapture」。
引 通用记法。

// Template has its own binder `y` AND a user binder slot `〔定 x : T〕`.
// 1. User's outer `y` in `〔P〕` must NOT be captured by template's own `y`.
// 2. User naming their binder `y` must NOT be shadowed by template's own `y`.
// 3. `省境` inside `〔P〕` MUST see user binder `x`, and MUST NOT see template-own `y`.
句曰 「双域 〔定 x : T〕 验 〔P〕」 :=
  ∀ (y : 然否) (〔x〕 : 〔T〕), 〔P〕。

律曰 避捕外名|no_capture_outer_y (y : 数) : 双域 (k : 数) 验 (k + y = k + y)
  证 := λ (_ : 然否) (k : 数) => 展。

律曰 避遮用户绑|no_shadow_user_y : 双域 (y : 数) 验 (y + 0 = y)
  证 := λ (_ : 然否) (y : 数) => 加零右 y。

// `省境(数)` sees user binder `x : 数` (not template-own `y : 然否`),
// and `省境(然否)` sees ONLY outer `b : 然否` (NOT template-own `y : 然否`!).
律曰 空格可见性|inblank_sees_user_hides_own (b : 然否) :
  双域 (x : 数) 验 ((省境(数) = x) ∧ (省境(然否) = b))
  证 := λ (_ : 然否) (x : 数) => 成(展, 展)。

// 4. Outer type variable named `x : Type 0`; user writes `偏唯一 (x : x) 使 (x = v)`.
// The inner `∀ (y : 〔T〕)` uses `〔T〕 = x` INSIDE `〔x〕`'s scope, so `〔x〕`
// must alpha-rename itself AND free `x` in `〔P〕` without capturing outer `x`!
句曰 「偏唯一 〔定 x : T〕 使 〔P〕」 :=
  ∃ (〔x〕 : 〔T〕), 〔P〕 ∧ (∀ (y : 〔T〕), y = 〔x〕 → y = 〔x〕)。

律曰 同名型与绑|same_name_type_and_binder (x : Type 0) (v : x) :
  偏唯一 (x : x) 使 (x = v)
  证 := 成(v, 成(展, λ (y : x) (hy : y = v) => hy))。
"#;
    let bundle = compile_document(src).expect("capture-avoiding alpha-renaming must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
}

#[test]
fn binder_slots_negative_controls_zero_drop_scope_a1_and_carry() {
    // 1. Unused binder slot (zero silent slot drop DE-27/DE-28)
    let e_unused_b = compile_document(
        "篇 BN1。 句曰 「坏 〔定 x〕 之 〔P〕」 := 〔P〕。",
    )
    .unwrap_err();
    assert_eq!(e_unused_b.code, "E-GEN-NOTE", "got {e_unused_b}");

    // 2. Unused binder type slot `T`
    let e_unused_t = compile_document(
        "篇 BN2。 句曰 「坏 〔定 x : T〕 之 〔P〕」 := ∀ (〔x〕 : 数), 〔P〕。",
    )
    .unwrap_err();
    assert_eq!(e_unused_t.code, "E-GEN-NOTE", "got {e_unused_t}");

    // 3. Binder slot referenced outside its binder scope
    let e_out_scope = compile_document(
        "篇 BN3。 引 通用记法。 句曰 「坏 〔定 x : T〕 之 〔P〕」 := 合 (〔x〕 = 〔x〕) (∀ (〔x〕 : 〔T〕), 〔P〕)。",
    )
    .unwrap_err();
    assert_eq!(e_out_scope.code, "E-GEN-NOTE", "got {e_out_scope}");

    // 4. Nested rebinding of same binder slot rejected
    let e_nested = compile_document(
        "篇 BN4。 句曰 「坏 〔定 x : T〕 之 〔P〕」 := ∀ (〔x〕 : 〔T〕), ∀ (〔x〕 : 〔T〕), 〔P〕。",
    )
    .unwrap_err();
    assert_eq!(e_nested.code, "E-GEN-NOTE", "got {e_nested}");

    // 5. Inconsistent scope for body slot (appears both outside and inside binder slot)
    let e_inconsistent = compile_document(
        "篇 BN5。 引 通用记法。 句曰 「坏 〔定 x : T〕 之 〔P〕」 := 〔P〕 ∧ (∀ (〔x〕 : 〔T〕), 〔P〕)。",
    )
    .unwrap_err();
    assert_eq!(e_inconsistent.code, "E-GEN-NOTE", "got {e_inconsistent}");

    // 6. Bare unparenthesized `v : ty` refused (Rule A1 / no `:` in mixfix)
    let e_bare_colon = compile_document(
        "篇 BN6。 引 通用记法。 句曰 「任取 〔定 x : T〕 使 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。 律曰 坏 : 任取 n : 数 使 (n = n) 证 := λ (n : 数) => 展。",
    )
    .unwrap_err();
    assert_ne!(e_bare_colon.code, "", "bare v : ty must be refused");

    // 7. Skeleton conflict between Hole and Binder with same literal skeleton
    let e_skel = compile_document(
        "篇 BN7。 句曰 「求 〔a〕 之 〔b〕」 := 〔a〕 → 〔b〕。 句曰 「求 〔定 x〕 之 〔P〕」 := ∀ (〔x〕 : 数), 〔P〕。",
    )
    .unwrap_err();
    assert_eq!(e_skel.code, "E-GEN-NOTE-CONFLICT", "got {e_skel}");

    // 8. Adjacent non-literal slots (Binder next to Hole) rejected
    let e_adj = compile_document(
        "篇 BN8。 句曰 「任 〔定 x〕 〔P〕」 := ∀ (〔x〕 : 数), 〔P〕。",
    )
    .unwrap_err();
    assert_eq!(e_adj.code, "E-GEN-NOTE", "got {e_adj}");

    // 9. Wildcard `_` must NOT be visible to `省境`
    let e_wild = compile_document(
        "篇 BN9。 引 通用记法。 句曰 「任取 〔定 x : T〕 使 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。 律曰 坏 : 任取 (_ : 数) 使 (省境(数) = 0) 证 := λ (_ : 数) => 展。",
    )
    .unwrap_err();
    assert_eq!(e_wild.code, "E-GEN-OMIT", "got {e_wild}");

    // 10. Interaction with `carry/` Rule 1: user binder slot of same kind as stated `今` is refused
    let e_carry = compile_document(
        r#"
篇 BN10。
引 通用记法。
设 今 : 数。
定义 早 : 理境 := 今 = 0。
句曰 「任取 〔定 x : T〕 使 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。
律曰 坏 : (任取 (年 : 数) 使 早) → 真 证 := λ (_ : _) => 真立。
"#,
    )
    .unwrap_err();
    assert_eq!(e_carry.code, "E-GEN-AMBIGUOUS", "got {e_carry}");
    assert!(
        e_carry.msg.contains("外面却有一个更近的同类变量「年」"),
        "user binder slot must be reported as user variable, not phrase-own: {}",
        e_carry.msg
    );

    // 11. G2 `surface_conventions_sha256` distinguishes BinderOrigin::Slot vs BinderOrigin::Own
    let b_slot = compile_document(
        "篇 BN11。 句曰 「任 〔定 x : T〕 ， 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。 律曰 一 : 真 证 := 真立。",
    )
    .unwrap();
    let b_own = compile_document(
        "篇 BN11。 句曰 「任 〔T〕 ， 〔P〕」 := ∀ (x : 〔T〕), 〔P〕。 律曰 一 : 真 证 := 真立。",
    )
    .unwrap();
    assert_eq!(b_slot.chapters[0].face, b_own.chapters[0].face);
    assert_eq!(b_slot.chapters[0].root, b_own.chapters[0].root);
    let cmp = compare_bundles(&b_slot, &b_own);
    assert!(cmp.kernel_identical_but_surface_divergent);
    assert_ne!(b_slot.surface_conventions_sha256(), b_own.surface_conventions_sha256());

    // 12. Non-retroactivity & transactional rollback with binder-slot `句曰`
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let b1 = sess
        .compile("篇 NR1。 律曰 一 : 真 证 := 真立。")
        .unwrap();
    let f1 = b1.chapters[0].face;
    let r1 = b1.chapters[0].root;
    // Failing compile with new binder-slot `句曰` must roll back cleanly
    assert!(sess
        .compile("续篇 NR2。 句曰 「坏 〔定 x : T〕 ， 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。 律曰 错 : 数 证 := 真立。")
        .is_err());
    assert_eq!(sess.notations().mixfix_templates().len(), 0);
    assert_eq!(sess.chapters().len(), 1);
    assert_eq!(sess.chapters()[0].face, f1);
    assert_eq!(sess.chapters()[0].root, r1);
}

// ===========================================================================
// Upgrade 2: Explicit Cross-Chapter `设` / `改` / `例曰` Carry-Over (`承设`)
// ===========================================================================

#[test]
fn cross_chapter_carry_over_chained_separate_compiles_and_expand_provenance() {
    let ch1 = r#"
篇 POND-1 「池塘上」 「Pond1」。
引 通用记法。
设 鱼 「原文」 : Type 0。
设 在 「添」 : 数 → 鱼 → 理境。
设 今 「原文」 : 数。
定义 有鱼|has_fish : 理境 := ∃ (x : 鱼), 在 今 x。
记法 前缀 明年 〔P〕 := 改 今 为 数继 今; 〔P〕。
记法 前缀 今年 〔P〕 := 改 今 为 今; 〔P〕。
设 今有 「原文」 : 有鱼。
例曰 初始可合|base_fits : 有鱼
  证 := 成(数, λ (_ : 数) (_ : 数) => 真, 数零, 成(数零, 真立), 成(数零, 真立))。
律曰 首篇有鱼|ch1_has : 有鱼 证 := 今有。
"#;
    let ch2 = r#"
续篇 POND-2 「池塘中」 「Pond2」 承设。
// Uses CH1's carried definition `有鱼`, notation `明年`, and stated premise `今有`
律曰 承前有鱼|ch2_has : 有鱼 证 := 首篇有鱼。
// Adds a new premise on top of carried `设`
设 年年相继 「新添」 : ∀ (年 : 数), 改 今 为 年; (有鱼 → 明年 有鱼)。
律曰 来岁犹有|ch2_next : 明年 有鱼 证 := 年年相继 今 今有。
"#;
    let ch3 = r#"
续篇 POND-3 「池塘下」 「Pond3」 承设。
// Chained carry-over from CH1 -> CH2 -> CH3
律曰 后岁犹有|ch3_after_next : 改 今 为 数继 (数继 今); 有鱼
  证 := 年年相继 (数继 今) 来岁犹有。
例曰 三篇同合|all_fits : 明年 有鱼
  证 := 成(数, λ (_ : 数) (_ : 数) => 真, 数零, 成(数零, 真立), λ (_ : 数) (h : ∃ (x : 数), 真) => h, 成(数零, 真立))。
"#;
    let ch4_plain = r#"
续篇 POND-4 「池塘结」 「Pond4」。
// Ordinary `续篇` without `承设` terminates carry-over cleanly
律曰 显式复用|explicit_after_end (鱼 : Type 0) (在 : 数 → 鱼 → 理境) (今 : 数)
  (今有 : 有鱼 鱼 在 今) : 有鱼 鱼 在 今
  证 := 首篇有鱼 鱼 在 今 今有。
"#;

    // Compile across separate `sess.compile` calls (proving multi-turn session continuity)
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let b1 = sess.compile(ch1).expect("CH1 must compile");
    let f1 = b1.chapters[0].face;
    let r1 = b1.chapters[0].root;
    let ch1_shown_before = b1.chapters[0].carried.last().unwrap().shown_by.clone();

    let b2 = sess.compile(ch2).expect("CH2 with 承设 must compile");
    let b3 = sess.compile(ch3).expect("CH3 with chained 承设 must compile");
    let b4 = sess.compile(ch4_plain).expect("CH4 plain 续篇 must compile");

    assert_eq!(b4.chapters.len(), 4);
    for ch in &b4.chapters {
        assert_eq!(ch.wall_bits, 0, "chapter {} must stay pure Li", ch.id);
        assert!(ch.dual_edition_verified, "chapter {} must pass dual-edition", ch.id);
    }

    // Non-retroactivity: CH1 FaceId/RootId/shown_by unchanged after CH2..CH4
    assert_eq!(b4.chapters[0].face, f1);
    assert_eq!(b4.chapters[0].root, r1);
    assert_eq!(b4.chapters[0].carried.last().unwrap().shown_by, ch1_shown_before);
    assert_eq!(b4.chapters[0].carried_from, None);
    assert_eq!(b4.chapters[1].carried_from.as_deref(), Some("POND-1"));
    assert_eq!(b4.chapters[2].carried_from.as_deref(), Some("POND-2"));
    assert_eq!(b4.chapters[3].carried_from, None);

    // Cross-chapter `shown_by` soundness:
    // - `承前有鱼` in CH2 depends ONLY on CH1's premises -> validly witnessed by `POND-1.初始可合`
    // - `来岁犹有` in CH2 depends on CH2's new `设 年年相继` -> MUST NOT cite `POND-1.初始可合`!
    let ch2_notes = &b2.chapters[1].carried;
    let ch2_has_note = ch2_notes.iter().find(|n| n.name == "承前有鱼").unwrap();
    let ch2_next_note = ch2_notes.iter().find(|n| n.name == "来岁犹有").unwrap();
    assert_eq!(ch2_has_note.shown_by.as_deref(), Some("POND-1.初始可合"));
    assert_eq!(ch2_next_note.shown_by, None, "must not cite CH1 example for CH2 new premise");

    // In CH3, `三篇同合` covers all premises including `年年相继`, witnessing `后岁犹有`
    let ch3_note = b3.chapters[2].carried.iter().find(|n| n.name == "后岁犹有").unwrap();
    assert_eq!(ch3_note.shown_by.as_deref(), Some("三篇同合"));

    // `--expand` (`render_carried`) reports exact provenance (`承自 POND-1` and `承自 POND-2`)
    let exp2 = render_carried(&b2.chapters[1]);
    assert!(exp2.contains("所设（承自 POND-1）："), "{exp2}");
    assert!(exp2.contains("出处：原文（承自 POND-1）"), "{exp2}");
    assert!(exp2.contains("出处：新添"), "{exp2}");
    let exp3 = render_carried(&b3.chapters[2]);
    assert!(exp3.contains("出处：原文（承自 POND-1）"), "{exp3}");
    assert!(exp3.contains("出处：新添（承自 POND-2）"), "{exp3}");

    // Single-call `compile_document` produces bit-identical FaceId/RootId to multi-call
    let combined = format!("{ch1}\n{ch2}\n{ch3}\n{ch4_plain}");
    let b_single = compile_document(&combined).expect("single-call combined must compile");
    for (a, b) in b4.chapters.iter().zip(&b_single.chapters) {
        assert_eq!(a.face, b.face);
        assert_eq!(a.root, b.root);
    }
}

#[test]
fn cross_chapter_carry_over_preserves_8_rules_named_target_reach_in_and_rollback() {
    let base = r#"
篇 CC-A 「前篇」 「CcA」。
引 通用记法。
设 鱼 : Type 0。
设 在 : 数 → 鱼 → 理境。
设 今 : 数。
定义 有鱼|has_fish : 理境 := ∃ (x : 鱼), 在 今 x。
定义 大旱|drought : 理境 := 真。
记法 前缀 明年 〔P〕 := 改 今 为 数继 今; 〔P〕。
记法 前缀 今年 〔P〕 := 改 今 为 今; 〔P〕。
律曰 占位|a0 : 有鱼 → 有鱼 证 := λ (h : _) => h。
"#;

    // 1. Misreading rules enforced across chapter boundary:
    // Rule 1: nearer same-kind variable
    let e_r1 = compile_document(&format!(
        "{base}\n续篇 CC-B 承设。\n律曰 误一 : (∀ (年 : 数), 有鱼) → 真 证 := λ (_ : _) => 真立。"
    ))
    .unwrap_err();
    assert_eq!(e_r1.code, "E-GEN-AMBIGUOUS", "got {e_r1}");

    // Rule 2: unmarked drift after `明年`
    let e_r2 = compile_document(&format!(
        "{base}\n续篇 CC-B 承设。\n律曰 误二 : ((明年 有鱼) ∧ 有鱼) → 真 证 := λ (_ : _) => 真立。"
    ))
    .unwrap_err();
    assert_eq!(e_r2.code, "E-GEN-AMBIGUOUS", "got {e_r2}");

    // Rule 5: bystander sentence from CH1 inside `明年`
    let e_r5 = compile_document(&format!(
        "{base}\n续篇 CC-B 承设。\n律曰 误五 : (明年 (有鱼 ∧ 大旱)) → 真 证 := λ (_ : _) => 真立。"
    ))
    .unwrap_err();
    assert_eq!(e_r5.code, "E-GEN-AMBIGUOUS", "got {e_r5}");

    // Rule 8: stating another thing of same kind `数` after `有鱼` carried `今`
    let e_r8 = compile_document(&format!(
        "{base}\n续篇 CC-B 承设。\n设 明 : 数。"
    ))
    .unwrap_err();
    assert_eq!(e_r8.code, "E-GEN-AMBIGUOUS", "got {e_r8}");

    // 2. Named target `续篇 CC-C 承设 CC-A` across an unrelated intermediate chapter
    let named_ok = compile_document(&format!(
        "{base}\n续篇 CC-MID 「插曲」 「Mid」。\n定义 闲|idle : 数 := 1。\n续篇 CC-C 承设 CC-A。\n律曰 跨插曲 : (明年 有鱼) → (明年 有鱼) 证 := λ (h : _) => h。"
    ))
    .expect("named target carry-over across unrelated chapter must work");
    assert_eq!(named_ok.chapters[2].carried_from.as_deref(), Some("CC-A"));
    assert!(named_ok.chapters[2].dual_edition_verified);

    // 3. `承设` on `篇` rejected
    let e_first = compile_document("篇 BAD 承设。 律曰 一 : 真 证 := 真立。").unwrap_err();
    assert_eq!(e_first.code, "E-GEN-CARRY", "got {e_first}");

    // 4. `承设` when previous chapter has no `设` rejected
    let e_empty = compile_document("篇 NO-STATE。 律曰 一 : 真 证 := 真立。\n续篇 S2 承设。").unwrap_err();
    assert_eq!(e_empty.code, "E-GEN-CARRY", "got {e_empty}");

    // 5. `Reach::In` private item referenced by `设` or carry-notation refused on `承设`
    let e_priv_stated = compile_document(
        r#"
篇 PRIV-1。
引 通用记法。
内 定义 秘型|priv_ty : Type 0 := 数。
设 秘值 : 秘型。
内 律曰 一 : 秘值 = 秘值 证 := 展。
律曰 公开 : 真 证 := 真立。
续篇 PRIV-2 承设。
"#,
    )
    .unwrap_err();
    assert_eq!(e_priv_stated.code, "E-GEN-CARRY", "got {e_priv_stated}");

    let e_priv_note = compile_document(
        r#"
篇 PRIV-N1。
引 通用记法。
设 今 : 数。
内 定义 秘移|priv_shift (n : 数) : 数 := 数继 n。
记法 前缀 秘明 〔P〕 := 改 今 为 秘移 今; 〔P〕。
定义 早 : 理境 := 今 = 0。
内 律曰 一 : 秘明 早 → 秘明 早 证 := λ (h : _) => h。
续篇 PRIV-N2 承设。
"#,
    )
    .unwrap_err();
    assert_eq!(e_priv_note.code, "E-GEN-CARRY", "got {e_priv_note}");

    // 6. Transactional rollback on failing `续篇 ... 承设`: session stays clean!
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let b1 = sess.compile(base).unwrap();
    let f1 = b1.chapters[0].face;
    let r1 = b1.chapters[0].root;
    assert!(sess
        .compile("续篇 CC-FAIL 承设。 设 错 : _。")
        .is_err());
    // Session must still have 1 chapter, clean notations (no leaked `明年`), and valid rollback
    assert_eq!(sess.chapters().len(), 1);
    assert_eq!(sess.chapters()[0].face, f1);
    assert_eq!(sess.chapters()[0].root, r1);
    assert!(sess.notations().get_prefix("明年").is_none());
    // And a subsequent valid `续篇 CC-OK 承设` still succeeds cleanly!
    let b2 = sess
        .compile("续篇 CC-OK 承设。 律曰 复通 : (明年 有鱼) → (明年 有鱼) 证 := λ (h : _) => h。")
        .expect("subsequent 承设 after rollback must succeed");
    assert_eq!(b2.chapters.len(), 2);
    assert!(b2.chapters[1].dual_edition_verified);

    // 7. G2 surface hash distinguishes `carried_from`
    let b_plain = compile_document(
        "篇 G2-A。 引 通用记法。 设 今 : 数。 律曰 一 : 今 = 今 证 := 展。\n续篇 G2-B。 律曰 二 : 真 证 := 真立。",
    )
    .unwrap();
    let b_carry = compile_document(
        "篇 G2-A。 引 通用记法。 设 今 : 数。 律曰 一 : 今 = 今 证 := 展。\n续篇 G2-B 承设。 律曰 二 : 真 证 := 真立。",
    )
    .unwrap();
    assert_eq!(b_plain.chapters[1].face, b_carry.chapters[1].face);
    let cmp = compare_bundles(&b_plain, &b_carry);
    assert!(cmp.kernel_identical_but_surface_divergent);
    assert_ne!(b_plain.surface_conventions_sha256(), b_carry.surface_conventions_sha256());
}

// ===========================================================================
// Upgrade 3: Generalized `拆 ... 得` (0/1/2/3+ fields) & Deterministic `{α}`
// ===========================================================================

#[test]
fn generalized_unpack_0_1_2_3_fields_and_parameterized_records() {
    let src = r#"
篇 B2B-UNPACK 「泛化拆解」 「B2bUnpack」。
引 通用记法。

// 0-field single-constructor inductive (`真` and parameterized 0-field record)
定义 拆真|unpack_true (u : 真) : 数 := 拆 u 得 (); 42。
律曰 拆真验|unpack_true_ok : 拆真 真立 = 42 证 := 展。

立型 标记|Tag (A : Type 0) : Type 0
  构 标记立|Tag.mk : 标记 A。

定义 拆标|unpack_tag (A : Type 0) (t : 标记 A) : 数 := 拆 t 得 (); 7。
律曰 拆标验|unpack_tag_ok : 拆标 数 (标记立 数) = 7 证 := 展。

// 1-field parameterized single-constructor inductive
立型 盒|Box (A : Type 0) : Type 0
  构 盒立|Box.mk (val : A) : 盒 A。

定义 取盒|unbox (A : Type 0) (b : 盒 A) : A := 拆 b 得 (v); v。
律曰 取盒验|unbox_ok (n : 数) : 取盒 数 (盒立 数 n) = n 证 := 展。

// 3-field parameterized dependent record + omitted return type (`: _`)
立型 依三|DepTriple (A : Type 0) (P : A → 理境) : Type 0
  构 依三立|DepTriple.mk (x : A) (hx : P x) (tag : 数) : 依三 A P。

定义 取依三标|dep_triple_tag (A : Type 0) (P : A → 理境) (d : 依三 A P) : _ :=
  拆 d 得 (x, hx, t); t。

律曰 取依三标验|dep_triple_tag_ok (n : 数) :
  取依三标 数 (λ (k : 数) => k = k) (依三立 数 (λ (k : 数) => k = k) n 展 9) = 9
  证 := 展。

// Right-nested 2-field pair with omitted return type (`: _`)
定义 嵌套省返|nested_omitted (p : (@ 积 0 0) 数 ((@ 积 0 0) 数 然否)) : _ :=
  拆 p 得 (a, b, c); c。

律曰 嵌套省返验|nested_omitted_ok : 嵌套省返 ⟨1, 2, 真然⟩ = 真然 证 := 展。
"#;
    let bundle = compile_document(src).expect("generalized 拆 must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
}

#[test]
fn generalized_unpack_negative_controls_and_prop_large_elim_gate() {
    // 1. Multi-constructor inductive refused (`E-GEN-UNPACK`)
    let e_multi = compile_document(
        "篇 UN1。 定义 bad (b : 然否) : 数 := 拆 b 得 (); 0。",
    )
    .unwrap_err();
    assert_eq!(e_multi.code, "E-GEN-UNPACK", "got {e_multi}");

    // 2. Indexed inductive (`同`) refused (`E-GEN-UNPACK`)
    let e_idx = compile_document(
        "篇 UN2。 引 通用记法。 定义 bad (a b : 数) (h : a = b) : 数 := 拆 h 得 (); 0。",
    )
    .unwrap_err();
    assert_eq!(e_idx.code, "E-GEN-UNPACK", "got {e_idx}");

    // 3. Arity mismatch: 0 binders on 1-field, 1 binder on 0-field, 2 binders on 3-field
    let e_a1 = compile_document(
        "篇 UN3A。 立型 盒 : Type 0 构 盒立 (x : 数) : 盒。 定义 bad (b : 盒) : 数 := 拆 b 得 (); 0。",
    )
    .unwrap_err();
    assert_eq!(e_a1.code, "E-GEN-UNPACK", "got {e_a1}");

    let e_a2 = compile_document(
        "篇 UN3B。 定义 bad (u : 真) : 数 := 拆 u 得 (x); 0。",
    )
    .unwrap_err();
    assert_eq!(e_a2.code, "E-GEN-UNPACK", "got {e_a2}");

    let e_a3 = compile_document(
        "篇 UN3C。 立型 三 : Type 0 构 三立 (a b c : 数) : 三。 定义 bad (t : 三) : 数 := 拆 t 得 (a, b); a。",
    )
    .unwrap_err();
    assert_eq!(e_a3.code, "E-GEN-UNPACK", "got {e_a3}");

    // 4. Dependent result type referencing unpacked inner variable refused (`E-GEN-UNPACK`)
    let e_dep_var = compile_document(
        "篇 UN4。 引 通用记法。 定义 bad (P : 数 → 理境) (h : ∃ (x : 数), P x) : _ := 拆 h 得 (x, hx); hx。",
    )
    .unwrap_err();
    assert_eq!(e_dep_var.code, "E-GEN-UNPACK", "got {e_dep_var}");

    // 5. Scrutinee-dependent motive goal refused (`E-GEN-UNPACK`)
    let e_dep_scrut = compile_document(
        "篇 UN5。 引 通用记法。 律曰 bad (p : (@ 积 0 0) 数 数) : p = p 证 := 拆 p 得 (a, b); (λ (h : (@ 积立 0 0) 数 数 a b = (@ 积立 0 0) 数 数 a b) => h) 展。",
    )
    .unwrap_err();
    assert_eq!(e_dep_scrut.code, "E-GEN-UNPACK", "got {e_dep_scrut}");

    // 6. Prop large elimination gate: `拆` on `有` (`Prop`) eliminating into `Type 0` MUST be rejected!
    let e_prop_elim = compile_document(
        "篇 UN6。 引 通用记法。 定义 bad (h : ∃ (x : 数), x = 0) : 数 := 拆 h 得 (x, _hx); x。",
    )
    .unwrap_err();
    assert!(
        matches!(e_prop_elim.code, "E-GEN-KERNEL" | "E-GEN-UNPACK" | "E-GEN-MATCH"),
        "Prop large elim via 拆 must be refused, got {e_prop_elim}"
    );
}

#[test]
fn deterministic_implicits_ctor_fields_higher_order_local_and_a1_refusals() {
    let src = r#"
篇 B2B-IMPLICIT 「确定性隐参」 「B2bImplicit」。
引 通用记法。

// 1) Constructor `{...}` fields concatenated with inductive `{...}` params
立型 双箱|PairBox {A : Type 0} : Type 1
  构 双箱立|PairBox.mk {B : Type 0} (a : A) (b : B) : 双箱 A。

定义 造箱|mk_box : (@ 双箱) 数 := 双箱立 7 真然。
律曰 造箱同|mk_box_eq : 造箱 = (@ 双箱立) 数 然否 7 真然 证 := 展。

// Also test explicit inductive param `(A : Type 0)` + implicit ctor field `{B : Type 0}`
立型 混箱|MixBox (A : Type 0) : Type 1
  构 混箱立|MixBox.mk {B : Type 0} (a : A) (b : B) : 混箱 A。

定义 造混箱|mk_mix : 混箱 数 := 混箱立 数 7 真然。
律曰 造混箱同|mk_mix_eq : 造混箱 = (@ 混箱立) 数 然否 7 真然 证 := 展。

// 2) Leading `∀ {A : Type 0}` in declaration return type + untyped `{A}` in lambda
定义 恒返|poly_id : ∀ {A : Type 0}, A → A := λ {A} (x : A) => x。
律曰 恒返验|poly_id_ok : 恒返 5 = 5 证 := 展。

// 3) Local higher-order parameter `(f : ∀ {A : Type 0}, A → A)`:
//    - applied directly (`f 5`, `f 真然`)
//    - passed unapplied to another higher-order consumer expecting `∀ {A : Type 0}, A → A`
//    - aliased via `置 g : _ 为 f; g 5`
定义 吞多态|take_poly (h : ∀ {A : Type 0}, A → A) : 数 := h 3。

定义 传与用|pass_and_use (f : ∀ {A : Type 0}, A → A) : 数 :=
  置 g : _ 为 f;
  (吞多态 f) + (g 4)。

律曰 传与用验|pass_and_use_ok : 传与用 (@ 恒返) = 7 证 := 展。
"#;
    let bundle = compile_document(src).expect("deterministic implicits suite must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);

    // Negative 1: Unconstrained implicit parameter fails closed with Rule A1 diagnostic naming callee
    let e_unsolved = compile_document(
        r#"
篇 IMP-N1。
定义 虚参|phantom {A : Type 0} (n : 数) : 数 := n。
定义 bad : 数 := 虚参 0。
"#,
    )
    .unwrap_err();
    assert_eq!(e_unsolved.code, "E-GEN-UNSOLVED-META", "got {e_unsolved}");
    assert!(
        e_unsolved.msg.contains("虚参") && e_unsolved.msg.contains("隐式参数"),
        "expected diagnostic naming callee & implicit param, got: {}",
        e_unsolved.msg
    );

    // Negative 2: Untyped `{A}` refused in `立型` and `构`
    let e_ind_untyped = compile_document(
        "篇 IMP-N2。 立型 坏 {A} : Type 0 构 坏立 : 坏。",
    )
    .unwrap_err();
    assert_eq!(e_ind_untyped.code, "E-GEN-SYNTAX", "got {e_ind_untyped}");

    let e_ctor_untyped = compile_document(
        "篇 IMP-N3。 立型 坏 : Type 1 构 坏立 {A} (x : A) : 坏。",
    )
    .unwrap_err();
    assert_eq!(e_ctor_untyped.code, "E-GEN-SYNTAX", "got {e_ctor_untyped}");
}

#[test]
fn upgrade4_variadic_trans_and_multi_arg_cong_with_6arg_fallback() {
    let src = r#"
篇 B2B-EQSUGAR 「多元同传同映」 「B2bEqSugar」。
引 通用记法。

// 1) Variadic 同传 (4 equalities)
律曰 四步同传|trans4 (a b c d e : 数) (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : d = e) : a = e
  证 := 同传(h1, h2, h3, h4)。

// 2) Variadic 同传 with 6 equalities (must NOT be misclassified as explicit 6-arg call)
律曰 六步同传|trans6 (x0 x1 x2 x3 x4 x5 x6 : 数)
    (h1 : x0 = x1) (h2 : x1 = x2) (h3 : x2 = x3)
    (h4 : x3 = x4) (h5 : x4 = x5) (h6 : x5 = x6) : x0 = x6
  证 := 同传(h1, h2, h3, h4, h5, h6)。

// 3) Explicit 6-arg fallback: 同传 A a b c h1 h2
律曰 显式六参同传|explicit_trans6 (a b c : 数) (h1 : a = b) (h2 : b = c) : a = c
  证 := 同传 数 a b c h1 h2。

// 4) Multi-arg 同映 (2 args: 数加)
律曰 二元同映|cong2 (a b c d : 数) (h1 : a = b) (h2 : c = d) : a + c = b + d
  证 := 同映(数加, h1, h2)。

// 5) Multi-arg 同映 (3 args, mixed domain types)
定义 三合|tri_combine (x : 数) (flag : 然否) (y : 数) : 数 :=
  析 flag 归 (λ (_ : 然否) => 数) { | 真然 => x + y | 假然 => y }。

律曰 三元同映|cong3 (a b : 数) (p q : 然否) (c d : 数)
    (h1 : a = b) (h2 : p = q) (h3 : c = d) : 三合 a p c = 三合 b q d
  证 := 同映(三合, h1, h2, h3)。

// 6) Explicit 6-arg fallback: 同映 A B f a b h
律曰 显式六参同映|explicit_cong6 (f : 数 → 数) (a b : 数) (h : a = b) : f a = f b
  证 := 同映 数 数 f a b h。
"#;
    let bundle = compile_document(src).expect("variadic 同传/同映 & 6-arg fallback must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);

    // Negative 1: Dependent function refused by multi-arg 同映
    let e_dep = compile_document(
        r#"
篇 EQS-N1。
引 通用记法。
立型 依盒|DepBox (n : 数) : Type 0 构 依盒立|DepBox.mk (k : 数) : 依盒 n。
定义 依函|dep_fn (n : 数) (b : 依盒 n) : 依盒 n := b。
律曰 bad (a b : 数) (h1 : a = b) (x y : 依盒 a) (h2 : x = y) : 依函 a x = 依函 a y
  证 := 同映(依函, h1, h2)。
"#,
    )
    .unwrap_err();
    assert_eq!(e_dep.code, "E-GEN-EQSUGAR", "got {e_dep}");

    // Negative 2: Mismatched endpoints in variadic 同传 refused
    let e_mismatch = compile_document(
        r#"
篇 EQS-N2。
引 通用记法。
律曰 bad (a b c d : 数) (h1 : a = b) (h2 : c = d) (h3 : d = a) : a = a
  证 := 同传(h1, h2, h3)。
"#,
    )
    .unwrap_err();
    assert_eq!(e_mismatch.code, "E-GEN-EQSUGAR", "got {e_mismatch}");
}

#[test]
fn upgrade4_contextual_rewrite_and_transport_resolving_rule_a1() {
    // 1) Baseline: bare `由 换 加零右` on `(a + 0) + 0 = a + 0` MUST fail with Rule A1 ambiguity
    let e_ambig = compile_document(
        r#"
篇 CTX-AMBIG。
引 通用记法。
律曰 amb (a : 数) : (a + 0) + 0 = a + 0
  证以步：
    起 (a + 0) + 0
     = a + 0 由 换 加零右
    止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_ambig.code, "E-GEN-REWRITE-AMBIGUOUS", "got {e_ambig}");

    // 2) Positive: explicit `于 <ctx>` resolves Rule A1 in BOTH inner and outer positions,
    //    supports reverse `逆换 ... 于 <ctx>`, and supports contextual transport `换 ... 于 P 得 pf`.
    let src = r#"
篇 B2B-CTX-RW 「带上下文换写」 「B2bCtxRw」。
引 通用记法。

// Resolve Rule A1 by picking inner redex: ctx = λ z => z + 0
律曰 内层消歧|inner_ctx (a : 数) : (a + 0) + 0 = a + 0
  证以步：
    起 (a + 0) + 0
     = a + 0 由 换 加零右 于 (λ z => z + 0)
    止。

// Resolve Rule A1 by picking outer redex: ctx = λ z => z
律曰 外层消歧|outer_ctx (a : 数) : (a + 0) + 0 = a + 0
  证以步：
    起 (a + 0) + 0
     = a + 0 由 换 加零右 于 (λ z => z)
    止。

// Contextual reverse rewrite: a + 0 = (a + 0) + 0 via inner context
律曰 逆向带境|rev_ctx (a : 数) : a + 0 = (a + 0) + 0
  证以步：
    起 a + 0
     = (a + 0) + 0 由 逆换 加零右 于 (λ z => z + 0)
    止。

// Contextual predicate transport resolving Rule A1 ambiguity
律曰 带境传输|ctx_transport (a : 数) (pf : (a + 0) + 0 = (a + 0) + 0) : a + 0 = (a + 0) + 0
  证 := 换 加零右 于 (λ z => z + 0 = (a + 0) + 0) 得 pf。

// Contextual reverse predicate transport
律曰 逆向带境传输|rev_ctx_transport (a b : 数) (h : a = b) (pf : b = 0) : a = 0
  证 := 逆换 h 于 (λ z => z = 0) 得 pf。
"#;
    let bundle = compile_document(src).expect("contextual rewrite & transport must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);

    // Negative 1: Non-function `于 0` in 步证 refused with E-GEN-REWRITE-TYPE
    let e_nonfn = compile_document(
        r#"
篇 CTX-N1。
引 通用记法。
律曰 bad (a b : 数) (h : a = b) : a = b
  证以步：
    起 a = b 由 换 h 于 0 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_nonfn.code, "E-GEN-REWRITE-TYPE", "got {e_nonfn}");

    // Negative 2: Dependent context function in 步证 refused with E-GEN-REWRITE-TYPE
    let e_depctx = compile_document(
        r#"
篇 CTX-N2。
引 通用记法。
立型 依箱|DepBox (n : 数) : Type 0 构 依箱立|DepBox.mk : 依箱 n。
律曰 bad (a b : 数) (h : a = b) : 依箱立 a = 依箱立 a
  证以步：
    起 依箱立 a = 依箱立 a 由 换 h 于 (λ (z : 数) => 依箱立 z) 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_depctx.code, "E-GEN-REWRITE-TYPE", "got {e_depctx}");

    // Negative 3: Non-Prop predicate in `换 ... 于 P 得 pf` refused with E-GEN-REWRITE-TYPE
    let e_nonprop = compile_document(
        r#"
篇 CTX-N3。
引 通用记法。
律曰 bad (a b : 数) (h : a = b) (pf : a = 0) : b = 0
  证 := 换 h 于 (λ (z : 数) => z + 1) 得 pf。
"#,
    )
    .unwrap_err();
    assert_eq!(e_nonprop.code, "E-GEN-REWRITE-TYPE", "got {e_nonprop}");

    // Negative 4: Unconstrained ∀ lemma parameter in `于` refused (Rule A1, zero guessing)
    let e_unsolved = compile_document(
        r#"
篇 CTX-N4。
引 通用记法。
律曰 bad : 0 = 0
  证以步：
    起 0 = 0 由 换 加零右 于 (λ (_ : 数) => 0) 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_unsolved.code, "E-GEN-UNSOLVED-META", "got {e_unsolved}");
}

#[test]
fn upgrade4_sequential_rewrite_and_transport_chains_and_rollback() {
    let src = r#"
篇 B2B-RW-CHAIN 「序列换写链」 「B2bRwChain」。
引 通用记法。

// 1) Multi-step rewrite chain inside 步证 combining forward, reverse, and contextual steps
律曰 步证换链|step_rw_chain (a b c : 数) (h1 : a = b) (h2 : c = b) :
  (a + 0) + 0 = c
  证以步：
    起 (a + 0) + 0
     = c 由 换 [加零右 于 (λ z => z + 0), 加零右, h1, 逆 h2]
    止。

// 2) Single-item rewrite chain
律曰 单项换链|single_rw_chain (a b : 数) (h : a = b) : a + 1 = b + 1
  证以步：
    起 a + 1
     = b + 1 由 换 [h]
    止。

// 3) Sequential predicate transport chain: forward + reverse
律曰 传输换链|transport_chain (P : 数 → 数 → 理境) (a b c d : 数)
    (h1 : a = b) (h2 : c = b) (h3 : d = 0) (pf : P a d) : P c 0
  证 := 换 [h1, 逆 h2, h3] 得 pf。

// 4) Sequential predicate transport chain with explicit intermediate predicate
律曰 带境传输链|ctx_transport_chain (a b : 数) (h1 : a = b) (pf : a + a = a + a) : b + a = a + a
  证 := 换 [h1 于 (λ z => z + a = a + a)] 得 pf。

律曰 两步带境传输链|two_step_ctx_transport (a b c : 数) (h1 : a = b) (h2 : b = c)
    (pf : a + a = 0) : c + a = 0
  证 := 换 [h1 于 (λ z => z + a = 0), h2] 得 pf。
"#;
    let bundle = compile_document(src).expect("sequential rewrite & transport chains must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);

    // Negative 1: Intermediate step with 2 occurrences of `a` MUST be rejected (Rule A1, zero guessing!)
    let e_multi_occ = compile_document(
        r#"
篇 RWC-N1。
引 通用记法。
律曰 bad (a b c : 数) (h1 : a = b) (h2 : b = c) : c + a = c + a
  证以步：
    起 a + a = c + a 由 换 [h1, h2] 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_multi_occ.code, "E-GEN-REWRITE-AMBIGUOUS", "got {e_multi_occ}");

    // Negative 2: Intermediate step with 2 distinct ∀ instantiations (`(a + 0) + 0`) rejected
    let e_multi_inst = compile_document(
        r#"
篇 RWC-N2。
引 通用记法。
律曰 bad (a : 数) : (a + 0) + 0 = a
  证以步：
    起 (a + 0) + 0 = a 由 换 [加零右, 加零右] 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_multi_inst.code, "E-GEN-REWRITE-AMBIGUOUS", "got {e_multi_inst}");

    // Negative 3: Intermediate transport step with 2 occurrences of `a` rejected
    let e_tr_ambig = compile_document(
        r#"
篇 RWC-N3。
引 通用记法。
律曰 bad (a b c : 数) (h1 : a = b) (h2 : b = c) (pf : a + a = 0) : c + a = 0
  证 := 换 [h1, h2] 得 pf。
"#,
    )
    .unwrap_err();
    assert_eq!(e_tr_ambig.code, "E-GEN-REWRITE-AMBIGUOUS", "got {e_tr_ambig}");

    // Negative 4: Empty list and `逆换 [...]` refused at parse layer
    for bad in [
        "篇 RWC-S1。 引 通用记法。 律曰 bad (a : 数) : a = a 证以步： 起 a = a 由 换 [] 止。",
        "篇 RWC-S2。 引 通用记法。 律曰 bad (a b : 数) (h : a = b) : b = a 证以步： 起 b = a 由 逆换 [h] 止。",
        "篇 RWC-S3。 引 通用记法。 律曰 bad (a : 数) (pf : a = a) : a = a 证 := 换 [] 得 pf。",
        "篇 RWC-S4。 引 通用记法。 律曰 bad (a b : 数) (h : a = b) (pf : b = b) : a = b 证 := 逆换 [h] 得 pf。",
    ] {
        let err = compile_document(bad).unwrap_err();
        assert_eq!(err.code, "E-GEN-SYNTAX", "expected syntax error for `{bad}`, got {err}");
    }

    // Negative 5: Transactional rollback after failed rewrite chain leaves session clean
    let mut sess = GeneralSession::with_bootstrap().expect("bootstrap");
    let err = sess
        .compile(
            r#"
篇 RWC-ROLLBACK-BAD。
引 通用记法。
定义 脏项|dirty_item : 数 := 42。
律曰 bad (a : 数) : (a + 0) + 0 = a
  证以步：
    起 (a + 0) + 0 = a 由 换 [加零右, 加零右] 止。
"#,
        )
        .unwrap_err();
    assert_eq!(err.code, "E-GEN-REWRITE-AMBIGUOUS", "got {err}");

    let clean_bundle = sess
        .compile(
            r#"
篇 RWC-ROLLBACK-OK。
引 通用记法。
定义 脏项|dirty_item : 数 := 7。
律曰 干净|clean (a : 数) : (a + 0) + 0 = a
  证以步：
    起 (a + 0) + 0 = a 由 换 [加零右 于 (λ z => z + 0), 加零右] 止。
"#,
        )
        .expect("session must roll back cleanly after failed rewrite chain");
    assert_eq!(clean_bundle.chapters.len(), 1);
    assert_eq!(clean_bundle.chapters[0].id, "RWC-ROLLBACK-OK");
    assert!(clean_bundle.chapters[0].dual_edition_verified);
}

// ===========================================================================
// Wave 1 Lane B: General Pattern Matching Tier 1 (`析` upgrades)
// ===========================================================================

#[test]
fn match_tier1_nested_wildcard_multi_scrutinee_ih_omission_and_motive_unify() {
    let src = r#"
篇 MATCH-T1 「析一阶升级」 「MatchTier1」。
引 通用记法。

立型 三处|ShiChan 归 三处归|ShiChan.rec : Type 0
  | 构 晨|ShiChan.dawn : 三处
  | 构 鸡|ShiChan.rooster : 三处
  | 构 天|ShiChan.day : 三处。

立型 晨景|ShiScene 归 晨景归|ShiScene.rec : Type 0
  | 构 景立|ShiScene.mk (z : 然否) (x : 然否) (y : 然否) : 晨景。

// 1) Nested constructor patterns + wildcard field + omitted motive
定义 挑景|pick_scene (s : 晨景) : 然否 :=
  析 s {
    | 景立 (真然, x, _) => x
    | 景立 (假然, _, y) => y
  }。
律曰 挑景真|pick_scene_true : 挑景 (景立 真然 假然 真然) = 假然 证 := 展。
律曰 挑景假|pick_scene_false : 挑景 (景立 假然 假然 真然) = 真然 证 := 展。

// 2) Nested recursive patterns + nat literals + single trailing `_`
定义 减二|sub2 (n : 数) : 数 :=
  析 n {
    | 数继 (数继 (k)) => k
    | _ => 0
  }。
律曰 减二零|sub2_0 : 减二 0 = 0 证 := 展。
律曰 减二一|sub2_1 : 减二 1 = 0 证 := 展。
律曰 减二三|sub2_3 : 减二 3 = 1 证 := 展。

// 3) Optional trailing `ih` omission (exact `nf` binders vs `nf + nr` binders)
定义 前驱省|pred_no_ih (n : 数) : 数 :=
  析 n {
    | 数零 => 0
    | 数继 (k) => k
  }。
律曰 前驱省验|pred_no_ih_ok : 前驱省 4 = 3 证 := 展。

定义 前驱显归|pred_explicit_motive (n : 数) : 数 :=
  析 n 归 (λ (_ : 数) => 数) {
    | 数零 => 0
    | 数继 (k) => k
  }。
律曰 前驱显归验|pred_explicit_motive_ok : 前驱显归 2 = 1 证 := 展。

定义 加二倍|double_with_ih (n : 数) : 数 :=
  析 n {
    | 数零 => 0
    | 数继 (_k, ih) => 数继 (数继 ih)
  }。
律曰 加二倍验|double_with_ih_ok : 加二倍 3 = 6 证 := 展。

// 4) Multi-scrutinee with single trailing `_` wildcard and omitted motive
定义 同处|same_chan (a b : 三处) : 然否 :=
  析 a, b {
    | 晨, 晨 => 真然
    | 鸡, 鸡 => 真然
    | 天, 天 => 真然
    | _ => 假然
  }。
律曰 同处验一|same_chan_1 : 同处 鸡 鸡 = 真然 证 := 展。
律曰 同处验二|same_chan_2 : 同处 晨 天 = 假然 证 := 展。

// 5) Improved MetaCtx motive inference: arm 0 polymorphic/hole solved by arm 1
立型 选箱|OptBox (A : Type 0) : Type 0
  | 构 无箱|OptBox.none : 选箱 A
  | 构 有箱|OptBox.some (v : A) : 选箱 A。

定义 选数|choose_opt (b : 然否) (n : 数) : _ :=
  析 b {
    | 真然 => 无箱 _
    | 假然 => 有箱 数 n
  }。
律曰 选数验|choose_opt_ok : 选数 假然 5 = 有箱 数 5 证 := 展。

// 6) Explicit-motive single-scrutinee wildcard and nested matches
定义 显归通配|explicit_motive_wild (b : 然否) : 数 :=
  析 b 归 (λ (_ : 然否) => 数) {
    | 真然 => 0
    | _ => 1
  }。
律曰 显归通配验|explicit_motive_wild_ok : 显归通配 假然 = 1 证 := 展。

定义 显归嵌套|explicit_motive_nested (s : 晨景) : 然否 :=
  析 s 归 (λ (_ : 晨景) => 然否) {
    | 景立 (真然, x, _) => x
    | 景立 (假然, _, y) => y
  }。
律曰 显归嵌套验|explicit_motive_nested_ok : 显归嵌套 (景立 假然 假然 真然) = 真然 证 := 展。
"#;
    let bundle = compile_document(src).expect("match tier 1 suite must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
}

#[test]
fn match_tier1_rule_a1_negatives_and_named_missing_ctors() {
    // 1. Missing constructor error names the actual constructor (NOT `第 1 个构造子`)
    let e_miss = compile_document(
        "篇 MT-N1。 定义 bad (b : 然否) : 数 := 析 b 归 (λ (_ : 然否) => 数) { | 真然 => 0 }。",
    )
    .unwrap_err();
    assert_eq!(e_miss.code, "E-GEN-MATCH", "got {e_miss}");
    assert!(
        e_miss.msg.contains("假然"),
        "expected missing ctor name `假然`, got: {}",
        e_miss.msg
    );

    let e_miss_bidir = compile_document(
        "篇 MT-N1B。 定义 bad (b : 然否) : 数 := 析 b { | 真然 => 0 }。",
    )
    .unwrap_err();
    assert_eq!(e_miss_bidir.code, "E-GEN-MATCH", "got {e_miss_bidir}");
    assert!(
        e_miss_bidir.msg.contains("假然"),
        "expected missing ctor name `假然`, got: {}",
        e_miss_bidir.msg
    );

    // 2. Non-trailing `_` wildcard refused
    let e_non_trail = compile_document(
        "篇 MT-N2。 定义 bad (b : 然否) : 数 := 析 b { | _ => 0 | 真然 => 1 }。",
    )
    .unwrap_err();
    assert_eq!(e_non_trail.code, "E-GEN-MATCH", "got {e_non_trail}");

    // 3. Multiple `_` wildcard arms refused
    let e_multi_wild = compile_document(
        "篇 MT-N3。 定义 bad (b : 然否) : 数 := 析 b { | _ => 0 | _ => 1 }。",
    )
    .unwrap_err();
    assert_eq!(e_multi_wild.code, "E-GEN-MATCH", "got {e_multi_wild}");

    // 4. Redundant trailing `_` when all constructors already covered refused
    let e_redun_wild = compile_document(
        "篇 MT-N4。 定义 bad (b : 然否) : 数 := 析 b { | 真然 => 0 | 假然 => 1 | _ => 2 }。",
    )
    .unwrap_err();
    assert_eq!(e_redun_wild.code, "E-GEN-MATCH", "got {e_redun_wild}");

    // 5. Partial overlap under Rule A1 refused
    let e_overlap = compile_document(
        "篇 MT-N5。 定义 bad (a b : 然否) : 数 := 析 a, b { | 真然, _ => 0 | _, 真然 => 1 | _, _ => 2 }。",
    )
    .unwrap_err();
    assert_eq!(e_overlap.code, "E-GEN-MATCH", "got {e_overlap}");

    // 6. Duplicate nested row refused
    let e_dup_nested = compile_document(
        r#"
篇 MT-N6。
立型 晨景 : Type 0 | 构 景立 (z x y : 然否) : 晨景。
定义 bad (s : 晨景) : 然否 :=
  析 s {
    | 景立 (真然, x, _y) => x
    | 景立 (真然, _a, b) => b
    | _ => 假然
  }。
"#,
    )
    .unwrap_err();
    assert_eq!(e_dup_nested.code, "E-GEN-MATCH", "got {e_dup_nested}");

    // 7. Wrong arity on recursive ctor (neither `nf` nor `nf + nr`) refused
    let e_arity = compile_document(
        r#"
篇 MT-N7。
立型 树 : Type 0
  | 构 叶 : 树
  | 构 枝 (v : 数) (l : 树) (r : 树) : 树。
定义 bad (t : 树) : 数 :=
  析 t {
    | 叶 => 0
    | 枝 (v, _l, _r, _ih1) => v
  }。
"#,
    )
    .unwrap_err();
    assert_eq!(e_arity.code, "E-GEN-MATCH", "got {e_arity}");

    // 8. Non-linear duplicate variable name inside one pattern arm refused
    let e_nonlin = compile_document(
        r#"
篇 MT-N8。
立型 对 : Type 0 | 构 对立 (a b : 然否) : 对。
定义 bad (p : 对) : 然否 := 析 p { | 对立 (x, x) => x }。
"#,
    )
    .unwrap_err();
    assert_eq!(e_nonlin.code, "E-GEN-MATCH", "got {e_nonlin}");

    // 9. Multi-scrutinee pattern arity mismatch refused
    let e_multi_arity = compile_document(
        "篇 MT-N9。 定义 bad (a b : 然否) : 数 := 析 a, b { | 真然 => 0 | _ => 1 }。",
    )
    .unwrap_err();
    assert_eq!(e_multi_arity.code, "E-GEN-MATCH", "got {e_multi_arity}");

    // 10. Omitted-motive arm type mismatch refused
    let e_arm_mismatch = compile_document(
        "篇 MT-N10。 定义 bad (b : 然否) : _ := 析 b { | 真然 => 0 | 假然 => 真然 }。",
    )
    .unwrap_err();
    assert_eq!(e_arm_mismatch.code, "E-GEN-MATCH", "got {e_arm_mismatch}");

    // 11. Prop large elimination gate still enforced on `析`
    let e_prop_elim = compile_document(
        "篇 MT-N11。 引 通用记法。 定义 bad (h : ∃ (x : 数), x = 0) : 数 := 析 h { | 有立 (x, _hx) => x }。",
    )
    .unwrap_err();
    assert!(
        matches!(e_prop_elim.code, "E-GEN-KERNEL" | "E-GEN-MATCH"),
        "Prop large elim via 析 must be refused, got {e_prop_elim}"
    );
}

#[test]
fn match_tier1_dogfood_shi_intervention_identical_face_id() {
    // Original nested `析 ... 归 ...` block from `wen/examples/general/shi_intervention.gwen`
    // (lines 149–212: `三处`, `景读`, `景换`, `景换中`, `景换外`).
    let orig = r#"
篇 DOGFOOD-SHI 「公鸡模型」 「DogfoodShi」。
引 通用记法。

立型 三处|ShiChan 归 三处归|ShiChan.rec : Type 0
  | 构 晨|ShiChan.dawn : 三处
  | 构 鸡|ShiChan.rooster : 三处
  | 构 天|ShiChan.day : 三处。

立型 晨景|ShiScene 归 晨景归|ShiScene.rec : Type 0
  | 构 景立|ShiScene.mk (z : 然否) (x : 然否) (y : 然否) : 晨景。

定义 景读|shi_scene_read (i : 三处) (s : 晨景) : 然否 :=
  析 s 归 (λ (_ : 晨景) => 然否) {
    | 景立 (z x y) => 析 i 归 (λ (_ : 三处) => 然否) {
        | 晨 () => z
        | 鸡 () => x
        | 天 () => y
      }
  }。

定义 景换|shi_scene_override (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  晨景 → 然否 :=
  析 i 归 (λ (_ : 三处) => 晨景 → 然否) {
    | 晨 () => 析 j 归 (λ (_ : 三处) => 晨景 → 然否) {
        | 晨 () => m
        | 鸡 () => sys 鸡
        | 天 () => sys 天
      }
    | 鸡 () => 析 j 归 (λ (_ : 三处) => 晨景 → 然否) {
        | 晨 () => sys 晨
        | 鸡 () => m
        | 天 () => sys 天
      }
    | 天 () => 析 j 归 (λ (_ : 三处) => 晨景 → 然否) {
        | 晨 () => sys 晨
        | 鸡 () => sys 鸡
        | 天 () => m
      }
  }。

律曰 景换中|shi_scene_override_eq (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) :
  景换 sys i m i = m
  证 := 析 i 归 (λ (k : 三处) => 景换 sys k m k = m) {
    | 晨 () => 展
    | 鸡 () => 展
    | 天 () => 展
  }。

律曰 景换外|shi_scene_override_ne (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  ¬ (j = i) → 景换 sys i m j = sys j
  证 := 析 i 归 (λ (k : 三处) => ¬ (j = k) → 景换 sys k m j = sys j) {
    | 晨 () => 析 j 归 (λ (l : 三处) => ¬ (l = 晨) → 景换 sys 晨 m l = sys l) {
        | 晨 () => λ (h : ¬ (晨 = 晨)) => 空消命 (景换 sys 晨 m 晨 = sys 晨) (h 展)
        | 鸡 () => λ (_ : ¬ (鸡 = 晨)) => 展
        | 天 () => λ (_ : ¬ (天 = 晨)) => 展
      }
    | 鸡 () => 析 j 归 (λ (l : 三处) => ¬ (l = 鸡) → 景换 sys 鸡 m l = sys l) {
        | 晨 () => λ (_ : ¬ (晨 = 鸡)) => 展
        | 鸡 () => λ (h : ¬ (鸡 = 鸡)) => 空消命 (景换 sys 鸡 m 鸡 = sys 鸡) (h 展)
        | 天 () => λ (_ : ¬ (天 = 鸡)) => 展
      }
    | 天 () => 析 j 归 (λ (l : 三处) => ¬ (l = 天) → 景换 sys 天 m l = sys l) {
        | 晨 () => λ (_ : ¬ (晨 = 天)) => 展
        | 鸡 () => λ (_ : ¬ (鸡 = 天)) => 展
        | 天 () => λ (h : ¬ (天 = 天)) => 空消命 (景换 sys 天 m 天 = sys 天) (h 展)
      }
  }。
"#;

    // Shrunk Tier 1 version: zero `归 (...)` motives, multi-scrutinee `析 i, j`,
    // nested `景立 (z, x, y)` pattern, and trailing `_` wildcard.
    let shrunk = r#"
篇 DOGFOOD-SHI 「公鸡模型」 「DogfoodShi」。
引 通用记法。

立型 三处|ShiChan 归 三处归|ShiChan.rec : Type 0
  | 构 晨|ShiChan.dawn : 三处
  | 构 鸡|ShiChan.rooster : 三处
  | 构 天|ShiChan.day : 三处。

立型 晨景|ShiScene 归 晨景归|ShiScene.rec : Type 0
  | 构 景立|ShiScene.mk (z : 然否) (x : 然否) (y : 然否) : 晨景。

定义 景读|shi_scene_read (i : 三处) (s : 晨景) : 然否 :=
  析 s, i {
    | 景立 (z, _x, _y), 晨 => z
    | 景立 (_z, x, _y), 鸡 => x
    | 景立 (_z, _x, y), 天 => y
  }。

定义 景换|shi_scene_override (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  晨景 → 然否 :=
  析 i, j {
    | 晨, 晨 => m | 晨, 鸡 => sys 鸡 | 晨, 天 => sys 天
    | 鸡, 晨 => sys 晨 | 鸡, 鸡 => m | 鸡, 天 => sys 天
    | 天, 晨 => sys 晨 | 天, 鸡 => sys 鸡 | 天, 天 => m
  }。

律曰 景换中|shi_scene_override_eq (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) :
  景换 sys i m i = m
  证 := 析 i {
    | 晨 => 展
    | 鸡 => 展
    | 天 => 展
  }。

律曰 景换外|shi_scene_override_ne (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  ¬ (j = i) → 景换 sys i m j = sys j
  证 := 析 i, j {
    | 晨, 晨 => λ h => 空消命 (景换 sys 晨 m 晨 = sys 晨) (h 展)
    | 鸡, 鸡 => λ h => 空消命 (景换 sys 鸡 m 鸡 = sys 鸡) (h 展)
    | 天, 天 => λ h => 空消命 (景换 sys 天 m 天 = sys 天) (h 展)
    | _ => λ _ => 展
  }。
"#;

    let b_orig = compile_document(orig).expect("original shi_intervention block must compile");
    let b_shrunk = compile_document(shrunk).expect("shrunk Tier 1 shi_intervention block must compile");
    assert_eq!(b_orig.chapters[0].wall_bits, 0);
    assert_eq!(b_shrunk.chapters[0].wall_bits, 0);
    assert!(b_orig.chapters[0].dual_edition_verified);
    assert!(b_shrunk.chapters[0].dual_edition_verified);
    assert_eq!(
        b_orig.chapters[0].face, b_shrunk.chapters[0].face,
        "shrunk Tier 1 pattern block must preserve exact FaceId"
    );
}

#[test]
fn match_convoy_single_en_alias_and_omitted_motive() {
    let base = r#"
篇 CV-SINGLE 「携测试」 「ConvoySingle」。
引 通用记法。

定义 翻转|flip (b : 然否) : 然否 :=
  析 b { | 真然 => 假然 | 假然 => 真然 }。

律曰 显式动机携|convoy_explicit (b : 然否) :
  ¬ (b = 假然) → 翻转 b = 假然
  证 := λ (h : ¬ (b = 假然)) =>
    析 b 携 h 归 (λ (x : 然否) => 翻转 x = 假然) {
      | 真然 => 展
      | 假然 => 空消命 (真然 = 假然) (h 展)
    }。

律曰 省略动机携|convoy_omitted (b : 然否) :
  ¬ (b = 假然) → 翻转 b = 假然
  证 := λ (h : ¬ (b = 假然)) =>
    析 b 携 h {
      | 真然 => 展
      | 假然 => 空消命 (真然 = 假然) (h 展)
    }。

律曰 英文携|convoy_en (b : 然否) :
  ¬ (b = 假然) → 翻转 b = 假然
  证 := λ (h : ¬ (b = 假然)) =>
    match b generalizing h : (fun (x : 然否) => 翻转 x = 假然) {
      | 真然 => 展
      | 假然 => 空消命 (真然 = 假然) (h 展)
    }。

律曰 英文省动机携|convoy_en_omitted (b : 然否) :
  ¬ (b = 假然) → 翻转 b = 假然
  证 := λ (h : ¬ (b = 假然)) =>
    match b generalizing h {
      | 真然 => 展
      | 假然 => 空消命 (真然 = 假然) (h 展)
    }。
"#;
    let b = compile_document(base).expect("single convoy (zh/en, explicit/omitted motive) must compile");
    assert_eq!(b.chapters[0].wall_bits, 0);
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn match_convoy_dependent_reverse_order_and_inductive_ih() {
    // 1. Two-variable dependent convoy written in REVERSE order `携 (h2, h1)` where `h2` mentions `h1` and `b`.
    // 2. Inductive `数` convoy where the step MUST call `ih` at a *different* value of `acc` (`数继 acc`).
    // 3. Contextual check: `generalizing` and `携` are NOT reserved outside `析`/`match`.
    let src_clean = r#"
篇 CV-DEP 「依赖携」 「ConvoyDep」。
引 通用记法。

定义 保持|keep (n : 数) (acc : 数) : 数 :=
  析 n {
    | 数零 => acc
    | 数继 (_k, ih) => 数继 ih
  }。

律曰 逆序依赖携|convoy_dep_reverse (b : 然否) (h1 : b = 真然) (h2 : (b = 真然) → (真然 = 真然)) :
  b = 真然
  证 := 析 b 携 (h2, h1) 归 (λ (x : 然否) => x = 真然) {
    | 真然 => h2 h1
    | 假然 => 空消命 (假然 = 真然) (真异假 ((@ 同对 1) 然否 假然 真然 h1))
  }。

// `ih` is generalized over `acc`, so `ih` has type `∀ acc, 保持 k (数继 acc) = 数继 (保持 k acc)`.
律曰 归纳携异值|convoy_ih_different_arg (n : 数) (acc : 数) :
  保持 n (数继 acc) = 数继 (保持 n acc)
  证 := 析 n 携 acc 归 (λ (k : 数) => 保持 k (数继 acc) = 数继 (保持 k acc)) {
    | 数零 => 展
    | 数继 (k, ih) => 同映 (λ (x : 数) => 数继 x) (ih acc)
  }。

定义 尾加|tail_add (n : 数) (acc : 数) : 数 :=
  析 n 携 acc {
    | 数零 => acc
    | 数继 (_k, ih) => ih (数继 acc)
  }。

律曰 尾递归携|convoy_tail_rec_ih (n : 数) (acc : 数) :
  尾加 n acc = 保持 n acc
  证 := 析 n 携 acc 归 (λ (k : 数) => 尾加 k acc = 保持 k acc) {
    | 数零 => 展
    | 数继 (k, ih) =>
      起 尾加 (数继 k) acc
        = 尾加 k (数继 acc) 由 展
        = 保持 k (数继 acc) 由 ih (数继 acc)
        = 数继 (保持 k acc) 由 归纳携异值 k acc
      止
  }。

定义 generalizing (x : 数) : 数 := x。
定义 携 (x : 数) : 数 := generalizing x。
"#;
    let b = compile_document(src_clean)
        .expect("dependent reverse-order convoy, inductive ih convoy, and contextual keywords must compile");
    assert_eq!(b.chapters[0].wall_bits, 0);
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn match_convoy_rejects_invalid_and_preserves_prop_gate() {
    // 1. Unknown convoy variable
    let e_unknown = compile_document(
        "篇 CV-N1。 定义 bad (b : 然否) : 然否 := 析 b 携 nope { | 真然 => 真然 | 假然 => 假然 }。",
    )
    .unwrap_err();
    assert_eq!(e_unknown.code, "E-GEN-MATCH", "got {e_unknown}");

    // 2. Duplicate convoy variable
    let e_dup = compile_document(
        "篇 CV-N2。 引 通用记法。 定义 bad (b : 然否) (h : b = b) : 然否 := 析 b 携 (h, h) { | 真然 => 真然 | 假然 => 假然 }。",
    )
    .unwrap_err();
    assert_eq!(e_dup.code, "E-GEN-MATCH", "got {e_dup}");

    // 3. Convoy variable equals scrutinee variable
    let e_scrut = compile_document(
        "篇 CV-N3。 定义 bad (b : 然否) : 然否 := 析 b 携 b { | 真然 => 真然 | 假然 => 假然 }。",
    )
    .unwrap_err();
    assert_eq!(e_scrut.code, "E-GEN-MATCH", "got {e_scrut}");

    // 4. Wildcard `_` in convoy
    let e_wild = compile_document(
        "篇 CV-N4。 定义 bad (b : 然否) : 然否 := 析 b 携 _ { | 真然 => 真然 | 假然 => 假然 }。",
    )
    .unwrap_err();
    assert_eq!(e_wild.code, "E-GEN-MATCH", "got {e_wild}");

    // 5. Empty parens `携 ()`
    let e_empty = compile_document(
        "篇 CV-N5。 定义 bad (b : 然否) : 然否 := 析 b 携 () { | 真然 => 真然 | 假然 => 假然 }。",
    )
    .unwrap_err();
    assert_eq!(e_empty.code, "E-GEN-MATCH", "got {e_empty}");

    // 6. Trailing comma `携 (h, )`
    let e_trail = compile_document(
        "篇 CV-N6。 引 通用记法。 定义 bad (b : 然否) (h : b = b) : 然否 := 析 b 携 (h, ) { | 真然 => 真然 | 假然 => 假然 }。",
    )
    .unwrap_err();
    assert_eq!(e_trail.code, "E-GEN-MATCH", "got {e_trail}");

    // 7. Prop large-elimination gate on `∃` (`有`) still enforced with convoy
    let e_prop = compile_document(
        "篇 CV-N7。 引 通用记法。 定义 bad (p : ∃ (x : 数), x = 0) (k : 数) : 数 := 析 p 携 k { | 有立 (x, _hx) => x }。",
    )
    .unwrap_err();
    assert!(
        matches!(e_prop.code, "E-GEN-KERNEL" | "E-GEN-MATCH"),
        "Prop large elim via convoy must be refused, got {e_prop}"
    );

    // 8. Convoy variable coinciding with an indexed scrutinee's index variable (`idx_tm`)
    //    must be rejected cleanly with `E-GEN-MATCH` on both direct and pattern-matrix paths.
    let e_idx_direct = compile_document(
        r#"
篇 CV-N8A。
引 通用记法。
立型 标箱|IdxBox 归 标箱归|IdxBox.rec : 数 → Type 0
  | 构 标装|IdxBox.mk (n : 数) : 标箱 n。
定义 bad (n : 数) (d : 标箱 n) : 数 :=
  析 d 携 n 归 (λ (k : 数) (_ : 标箱 k) => 数) { | 标装 (k) => k }。
"#,
    )
    .unwrap_err();
    assert_eq!(e_idx_direct.code, "E-GEN-MATCH", "got {e_idx_direct}");
    assert!(e_idx_direct.msg.contains("索引变量"), "got {e_idx_direct}");

    let e_idx_pat = compile_document(
        r#"
篇 CV-N8B。
引 通用记法。
立型 标箱|IdxBox 归 标箱归|IdxBox.rec : 数 → Type 0
  | 构 标装|IdxBox.mk (n : 数) : 标箱 n。
定义 bad (n : 数) (d : 标箱 n) : 数 :=
  析 d 携 n { | 标装 (k) => k }。
"#,
    )
    .unwrap_err();
    assert_eq!(e_idx_pat.code, "E-GEN-MATCH", "got {e_idx_pat}");
    assert!(e_idx_pat.msg.contains("索引变量"), "got {e_idx_pat}");
}

#[test]
fn match_convoy_dogfood_shi_intervention_identical_face_id() {
    // Exact original convoy block from `wen/examples/general/shi_intervention.gwen`
    // (lines 149–212, focusing on `景换外` L196–L210 manual convoy lambdas).
    let orig = r#"
篇 DOGFOOD-CONVOY 「公鸡携模型」 「DogfoodConvoy」。
引 通用记法。

立型 三处|ShiChan 归 三处归|ShiChan.rec : Type 0
  | 构 晨|ShiChan.dawn : 三处
  | 构 鸡|ShiChan.rooster : 三处
  | 构 天|ShiChan.day : 三处。

立型 晨景|ShiScene 归 晨景归|ShiScene.rec : Type 0
  | 构 景立|ShiScene.mk (z : 然否) (x : 然否) (y : 然否) : 晨景。

定义 景换|shi_scene_override (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  晨景 → 然否 :=
  析 i 归 (λ (_ : 三处) => 晨景 → 然否) {
    | 晨 () => 析 j 归 (λ (_ : 三处) => 晨景 → 然否) {
        | 晨 () => m | 鸡 () => sys 鸡 | 天 () => sys 天
      }
    | 鸡 () => 析 j 归 (λ (_ : 三处) => 晨景 → 然否) {
        | 晨 () => sys 晨 | 鸡 () => m | 天 () => sys 天
      }
    | 天 () => 析 j 归 (λ (_ : 三处) => 晨景 → 然否) {
        | 晨 () => sys 晨 | 鸡 () => sys 鸡 | 天 () => m
      }
  }。

律曰 景换外|shi_scene_override_ne (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  ¬ (j = i) → 景换 sys i m j = sys j
  证 := 析 i 归 (λ (k : 三处) => ¬ (j = k) → 景换 sys k m j = sys j) {
    | 晨 () => 析 j 归 (λ (l : 三处) => ¬ (l = 晨) → 景换 sys 晨 m l = sys l) {
        | 晨 () => λ (h : ¬ (晨 = 晨)) => 空消命 (景换 sys 晨 m 晨 = sys 晨) (h 展)
        | 鸡 () => λ (_ : ¬ (鸡 = 晨)) => 展
        | 天 () => λ (_ : ¬ (天 = 晨)) => 展
      }
    | 鸡 () => 析 j 归 (λ (l : 三处) => ¬ (l = 鸡) → 景换 sys 鸡 m l = sys l) {
        | 晨 () => λ (_ : ¬ (晨 = 鸡)) => 展
        | 鸡 () => λ (h : ¬ (鸡 = 鸡)) => 空消命 (景换 sys 鸡 m 鸡 = sys 鸡) (h 展)
        | 天 () => λ (_ : ¬ (天 = 鸡)) => 展
      }
    | 天 () => 析 j 归 (λ (l : 三处) => ¬ (l = 天) → 景换 sys 天 m l = sys l) {
        | 晨 () => λ (_ : ¬ (晨 = 天)) => 展
        | 鸡 () => λ (_ : ¬ (鸡 = 天)) => 展
        | 天 () => λ (h : ¬ (天 = 天)) => 空消命 (景换 sys 天 m 天 = sys 天) (h 展)
      }
  }。
"#;

    // Convoy-shrunk version: explicit inner motive `归 m` with `携 h` (zero manual `λ h =>` in arms),
    // PLUS a second theorem using multi-scrutinee `析 i, j 携 h` with omitted motive & `_ => 展`.
    let shrunk_explicit = r#"
篇 DOGFOOD-CONVOY 「公鸡携模型」 「DogfoodConvoy」。
引 通用记法。

立型 三处|ShiChan 归 三处归|ShiChan.rec : Type 0
  | 构 晨|ShiChan.dawn : 三处
  | 构 鸡|ShiChan.rooster : 三处
  | 构 天|ShiChan.day : 三处。

立型 晨景|ShiScene 归 晨景归|ShiScene.rec : Type 0
  | 构 景立|ShiScene.mk (z : 然否) (x : 然否) (y : 然否) : 晨景。

定义 景换|shi_scene_override (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  晨景 → 然否 :=
  析 i, j {
    | 晨, 晨 => m | 晨, 鸡 => sys 鸡 | 晨, 天 => sys 天
    | 鸡, 晨 => sys 晨 | 鸡, 鸡 => m | 鸡, 天 => sys 天
    | 天, 晨 => sys 晨 | 天, 鸡 => sys 鸡 | 天, 天 => m
  }。

律曰 景换外|shi_scene_override_ne (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  ¬ (j = i) → 景换 sys i m j = sys j
  证 := λ h => 析 i 携 h 归 (λ (k : 三处) => 景换 sys k m j = sys j) {
    | 晨 => 析 j 携 h 归 (λ (l : 三处) => 景换 sys 晨 m l = sys l) {
        | 晨 => 空消命 (景换 sys 晨 m 晨 = sys 晨) (h 展)
        | 鸡 => 展
        | 天 => 展
      }
    | 鸡 => 析 j 携 h 归 (λ (l : 三处) => 景换 sys 鸡 m l = sys l) {
        | 晨 => 展
        | 鸡 => 空消命 (景换 sys 鸡 m 鸡 = sys 鸡) (h 展)
        | 天 => 展
      }
    | 天 => 析 j 携 h 归 (λ (l : 三处) => 景换 sys 天 m l = sys l) {
        | 晨 => 展
        | 鸡 => 展
        | 天 => 空消命 (景换 sys 天 m 天 = sys 天) (h 展)
      }
  }。
"#;

    let shrunk_multi = r#"
篇 DOGFOOD-CONVOY 「公鸡携模型」 「DogfoodConvoy」。
引 通用记法。

立型 三处|ShiChan 归 三处归|ShiChan.rec : Type 0
  | 构 晨|ShiChan.dawn : 三处
  | 构 鸡|ShiChan.rooster : 三处
  | 构 天|ShiChan.day : 三处。

立型 晨景|ShiScene 归 晨景归|ShiScene.rec : Type 0
  | 构 景立|ShiScene.mk (z : 然否) (x : 然否) (y : 然否) : 晨景。

定义 景换|shi_scene_override (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  晨景 → 然否 :=
  析 i, j {
    | 晨, 晨 => m | 晨, 鸡 => sys 鸡 | 晨, 天 => sys 天
    | 鸡, 晨 => sys 晨 | 鸡, 鸡 => m | 鸡, 天 => sys 天
    | 天, 晨 => sys 晨 | 天, 鸡 => sys 鸡 | 天, 天 => m
  }。

律曰 景换外|shi_scene_override_ne (sys : 三处 → (晨景 → 然否)) (i : 三处) (m : 晨景 → 然否) (j : 三处) :
  ¬ (j = i) → 景换 sys i m j = sys j
  证 := λ h => 析 i, j 携 h {
    | 晨, 晨 => 空消命 (景换 sys 晨 m 晨 = sys 晨) (h 展)
    | 鸡, 鸡 => 空消命 (景换 sys 鸡 m 鸡 = sys 鸡) (h 展)
    | 天, 天 => 空消命 (景换 sys 天 m 天 = sys 天) (h 展)
    | _ => 展
  }。
"#;

    let b_orig = compile_document(orig).expect("original shi_intervention block must compile");
    let b_exp = compile_document(shrunk_explicit).expect("explicit-motive convoy block must compile");
    let b_multi = compile_document(shrunk_multi).expect("multi-scrutinee convoy block must compile");
    for (label, b) in [("orig", &b_orig), ("explicit", &b_exp), ("multi", &b_multi)] {
        assert_eq!(b.chapters[0].wall_bits, 0, "{label} wall_bits");
        assert!(b.chapters[0].dual_edition_verified, "{label} dual_edition_verified");
    }
    assert_eq!(
        b_orig.chapters[0].face, b_exp.chapters[0].face,
        "explicit-motive convoy block must preserve exact FaceId"
    );
    assert_eq!(
        b_orig.chapters[0].face, b_multi.chapters[0].face,
        "multi-scrutinee convoy block must preserve exact FaceId"
    );
}

#[test]
fn match_convoy_nested_pattern_and_omitted_expected() {
    let src = r#"
篇 CV-NEST 「嵌套携」 「ConvoyNest」。
引 通用记法。

立型 匣|BoxB 归 匣归|BoxB.rec : Type 0
  | 构 装|BoxB.mk (v : 然否) : 匣。

律曰 嵌套携|convoy_nested (w : 匣) :
  ¬ (w = 装 假然) → w = 装 真然
  证 := λ h => 析 w 携 h {
    | 装 (真然 ()) => 展
    | 装 (假然 ()) => 空消命 (装 假然 = 装 真然) (h 展)
  }。

// Omitted motive with NO expected type (`: _`) on a single-scrutinee convoy match.
定义 携无期|convoy_inferred (b : 然否) (acc : 数) : _ :=
  析 b 携 acc {
    | 真然 => acc
    | 假然 => 数继 acc
  }。

// Nested convoy where inner `析` shadows outer `h` and carries the specialized type.
立型 双态|Two 归 双态归|Two.rec : Type 0
  | 构 甲|Two.a : 双态
  | 构 乙|Two.b : 双态。

律曰 双层嵌套携|convoy_inner_nested (x : 双态) (y : 双态) :
  ¬ (x = y) → (析 x { | 甲 => 析 y { | 甲 => 假然 | 乙 => 真然 } | 乙 => 析 y { | 甲 => 真然 | 乙 => 假然 } }) = 真然
  证 := λ h => 析 x 携 h {
    | 甲 => 析 y 携 h {
        | 甲 => 空消命 (假然 = 真然) (h 展)
        | 乙 => 展
      }
    | 乙 => 析 y 携 h {
        | 甲 => 展
        | 乙 => 空消命 (假然 = 真然) (h 展)
      }
  }。
"#;
    let b = compile_document(src).expect("nested pattern, inferred motive, and shadowed nested convoy must compile");
    assert_eq!(b.chapters[0].wall_bits, 0);
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn nested_multi_scrutinee_inside_convoy_match() {
    let base = r#"
篇 CV-NEST-MULTI 「携内多析」 「ConvoyNestedMulti」。
引 通用记法。

立型 仓态|Mode 归 仓态归|Mode.rec : Type 0
  | 构 启仓|Mode.open : 仓态
  | 构 封仓|Mode.frozen : 仓态。

立型 托管态|Escrow 归 托管态归|Escrow.rec : Type 0
  | 构 态立|Escrow.mk (m : 仓态) (a : 数) (l : 数) (q : 数) (s : 数) : 托管态。

立型 仓令|Cmd 归 仓令归|Cmd.rec : Type 0
  | 构 封冻|Cmd.freeze : 仓令
  | 构 解冻|Cmd.unfreeze : 仓令
  | 构 提额|Cmd.bump (extra : 数) : 仓令
  | 构 留空|Cmd.noop : 仓令
  | 构 停甲|Cmd.stop_a : 仓令
  | 构 停乙|Cmd.stop_b : 仓令。

定义 总账面|total (st : 托管态) : 数 :=
  析 st { | 态立 (_m, a, l, _q, s) => a + l + s }。

定义 步态|step (st : 托管态) (cmd : 仓令) : 托管态 :=
  析 st, cmd {
    | 态立 (启仓, a, l, q, s), 封冻 => 态立 封仓 a l q s
    | 态立 (封仓, a, l, q, s), 解冻 => 态立 启仓 a l q s
    | 态立 (启仓, a, l, q, s), 提额 (_extra) => 态立 启仓 a l q s
    | _, _ => st
  }。
"#;

    // Case A: outer `析 st 携 h`, inner multi-scrutinee `析 m, cmd 携 h`
    let case_a = format!(
        r#"{base}
律曰 守恒甲|cons_a (st : 托管态) (cmd : 仓令) (cap : 数) :
  总账面 st = cap → 总账面 (步态 st cmd) = cap
  证 := λ h => 析 st 携 h {{
    | 态立 (m, a, l, q, s) => 析 m, cmd 携 h {{
        | 启仓, 封冻 => h
        | 封仓, 解冻 => h
        | 启仓, 提额 (_extra) => h
        | _ => h
      }}
  }}。
"#
    );

    // Case D: outer `析 st 携 h`, inner multi-scrutinee `析 m, cmd` (no inner `携`)
    let case_d = format!(
        r#"{base}
律曰 守恒丁|cons_d (st : 托管态) (cmd : 仓令) (cap : 数) :
  总账面 st = cap → 总账面 (步态 st cmd) = cap
  证 := λ h => 析 st 携 h {{
    | 态立 (m, a, l, q, s) => 析 m, cmd {{
        | 启仓, 封冻 => h
        | 封仓, 解冻 => h
        | 启仓, 提额 (_extra) => h
        | _ => h
      }}
  }}。
"#
    );

    // Case E: outer `析 st 携 h 归 ...`, inner multi-scrutinee `析 m, cmd` (no inner `携`)
    let case_e = format!(
        r#"{base}
律曰 守恒戊|cons_e (st : 托管态) (cmd : 仓令) (cap : 数) :
  总账面 st = cap → 总账面 (步态 st cmd) = cap
  证 := λ h => 析 st 携 h 归 (λ (s0 : 托管态) => 总账面 (步态 s0 cmd) = cap) {{
    | 态立 (m, a, l, q, s) => 析 m, cmd {{
        | 启仓, 封冻 => h
        | 封仓, 解冻 => h
        | 启仓, 提额 (_extra) => h
        | _ => h
      }}
  }}。
"#
    );

    for (label, src) in [("A", &case_a), ("D", &case_d), ("E", &case_e)] {
        let b = compile_document(src).unwrap_or_else(|e| panic!("case {label} failed: {e}"));
        assert_eq!(b.chapters[0].wall_bits, 0, "case {label} wall_bits");
        assert!(b.chapters[0].dual_edition_verified, "case {label} dual_edition_verified");
    }
}
