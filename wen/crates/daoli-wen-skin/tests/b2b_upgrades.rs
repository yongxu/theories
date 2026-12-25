//! Stage B2b regression & adversarial test suite for the 4 `.gwen` authoring
//! surface expressiveness upgrades:
//! 1. User-defined `句曰` binder slots (`〔定 x〕` / `〔定 x : T〕`).
//! 2. Explicit cross-chapter `设` / `改` / `例曰` carry-over (`续篇 ... 承设`).
//! 3. Generalized N-field `拆 ... 得` (0/1/2/3+ fields) + deterministic `{α}` implicits.
//! 4. Ergonomic equational rewrite & congruence sugar (`同传`/`同映` variadic, `于 <ctx>`, `换 [...]`).

use daoli_wen_skin::classical::general::bundle::compare_bundles;
use daoli_wen_skin::classical::general::{compile_document, GeneralSession};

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
