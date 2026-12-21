//! Anti-过家家 Trial Stones for the real general `daoli-wen-skin` compiler
//! (`daoli_wen_skin::classical::general`).
//!
//! Zero domain hardcoding: every test compiles full dependent-type Wen
//! documents (inductives, universe polymorphism, multi-arg/higher-order
//! functions, inline notations/mixfix/precedence, derived rules, `问读`,
//! `回填核对`) directly into `crate::ast::UnitAst` -> `elaborate_unit` ->
//! `daoli_wen_ti::Store<Xing, WenLiLaw>` with independent ZH/EN dual-edition
//! `FaceId`/`RootId` verification.

use daoli_wen_skin::classical::general::{
    compare_bundles, compare_definitions, compile_chapters, compile_document, EquivalenceVerdict,
    GeneralSession,
};

// ============================================================================
// Trial Stone 1: General Multi-Arg & Higher-Order Dependent Math
// ============================================================================

#[test]
fn trial_stone_1_dependent_math_notations_mixfix_and_dual_edition() {
    let doc = r#"
篇 GEN-TS1 「多参高阶依型试金石」 「GeneralDependentMathTrialStone」。

// 1. Polymorphic equality infix notation using Sem-backed `省阶` & `省型`
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。

// 2. Custom universe-polymorphic inductive type (arbitrary parameter α : Type u)
立型 列表|MyList 归 列表归|MyList.rec 设阶 u (α : Type u) : Type u
  | 构 空列|MyList.nil : (@ 列表 u) α
  | 构 接列|MyList.cons (hd : α) (tl : (@ 列表 u) α) : (@ 列表 u) α。

// 3. Multi-argument recursive function over our custom inductive using `析` / `match`
定义 列长|list_len 设阶 u (α : Type u) (xs : (@ 列表 u) α) : 数 :=
  析 xs 归 (λ (_ : (@ 列表 u) α) => 数) {
    | 空列 () => 0
    | 接列 (hd tl ih) => 数继 ih
  }。

// 4. Higher-order polymorphic function composition + infix `∘` + postfix `²`
定义 复合|compose 设阶 u v w (α : Type u) (β : Type v) (γ : Type w)
  (g : β → γ) (f : α → β) : α → γ :=
  (x : α) ↦ g (f x)。

记法 中缀 〔g〕 ∘ 〔f〕 := (@ 复合 0 0 0) 数 数 数 〔g〕 〔f〕。
定读 ∘ 右结合。
定读 ∘ 先于 =。

记法 后缀 〔f〕 ² := 〔f〕 ∘ 〔f〕。

// 5. Arithmetic infix operators + explicit precedence DAG (`*` > `+` > `=`)
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 × 〔b〕 := 数乘 〔a〕 〔b〕。
定读 × 先于 +。
定读 + 先于 =。
定读 + 左结合。
定读 × 左结合。

// 6. General 3-argument mixfix sentence template with argument reordering!
句曰 「自 〔x〕 经 〔f〕 复经 〔g〕 得 〔y〕」 := (〔g〕 (〔f〕 〔x〕)) = 〔y〕。

// 7. Kernel-checked theorem over custom inductive + mixfix + arithmetic precedence
律曰 单列长一|singleton_len_one (x : 数) : ((@ 列长 0) 数 ((@ 接列 0) 数 x ((@ 空列 0) 数))) = 1
  证 := (@ 同反 1) 数 1。

// 8. Theorem using precedence DAG (`1 + 2 × 3 = 7`) and equational proof chain (`证以步`)
律曰 先乘后加|mul_before_add_example : 1 + 2 × 3 = 7
  证 := (@ 同反 1) 数 7。

律曰 加法重排|add_rearrange (a : 数) (b : 数) (c : 数) : (a + b) + c = (a + c) + b
  证以步：
    起 (a + b) + c
    = a + (b + c) 由 加结 a b c
    = a + (c + b) 由 (@ 同映 1 1) 数 数 (数加 a) (b + c) (c + b) (加换 b c)
    = (a + c) + b 由 (@ 同对 1) 数 ((a + c) + b) (a + (c + b)) (加结 a c b)
  止。

// 9. Derived inference rule (`推曰`) backed strictly by our proved kernel theorem
推曰 用重排 依 加法重排 (a, b, c) := 加法重排 〔a〕 〔b〕 〔c〕。

// 10. Downstream theorem using derived rule + mixfix sentence + postfix `²`
律曰 复合自证|compose_step_check (x : 数) : 自 x 经 数继 复经 (数继 ²) 得 (x + 3)
  证以步：
    起 数继 (数继 (数继 x))
    = 3 + x 由 (@ 同反 1) 数 (3 + x)
    = x + 3 由 加换 3 x
  止。

// 11. Chinese & multi-char universe parameter names with `型` / `Type` (BUG-4)
定义 阶甲恒|zh_univ_id 设阶 阶甲 (T : 型 阶甲) (x : T) : T := x。
定义 多字阶恒|multichar_univ_id 设阶 lvl_a (T : Type lvl_a) (x : T) : T := x。

// 12. Same-chapter `省型` referencing a `Shown` def that contains `析` (BUG-5)
律曰 列长零核|list_len_zero_check : ((@ 列长 0) 数 ((@ 空列 0) 数)) = 0
  证 := (@ 同反 1) 数 0。

律曰 推法再用|derived_rule_reuse (m : 数) (n : 数) (k : 数) : (m + n) + k = (m + k) + n
  证 := 推 用重排(m, n, k)。
"#;

    let bundle = compile_document(doc).expect("Trial Stone 1 must compile and pass kernel + dual-edition");
    assert_eq!(bundle.chapters.len(), 1);
    let ch = &bundle.chapters[0];
    assert_eq!(ch.id, "GEN-TS1");
    assert!(ch.dual_edition_verified, "dual ZH/EN reload must produce bit-identical FaceId/RootId");
    assert_eq!(ch.face_hex.len(), 64);
    assert_eq!(ch.root_hex.len(), 64);
    assert!(ch.canonical_zh_wenz.contains("列表"));
    assert!(ch.canonical_en_wenz.contains("MyList"));
    assert!(ch.canonical_en_wenz.contains("add_rearrange"));
    assert!(ch.canonical_en_wenz.contains("derived_rule_reuse"));
    assert_eq!(bundle.active_derived_rules.len(), 1);
    assert_eq!(bundle.active_derived_rules[0].name, "用重排");
}

// ============================================================================
// Trial Stone 2: Real `Dao` Theorems (FiniteLog + ResidualReadout) — ZERO Hardcoding
// ============================================================================

#[test]
fn trial_stone_2a_dao_finite_log_boundary_in_general_wen() {
    // Mirrors `/Users/ren/theories/formal/Dao/Core/Kernel/FiniteLog.lean` §1:
    //   - `PrefixSplit`, `SoundAlarm`, `ExactPrefixCert`
    //   - `soundAlarmPassesMate`
    //   - `splitPassesBad`
    //   - `splitRefutesExactCert`
    // Full universe-polymorphic dependent type theory, zero axioms, zero hardcoding!
    let doc = r#"
篇 DAO-FINITELOG 「模世之界·有限记录边界」 「DaoFiniteLogBoundary」。

// Polymorphic equality & logical connectives
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。
定读 = 先于 ∧。
定读 ∧ 右结合。
定读 ∧ 先于 ↔。
定读 ↔ 不结合。
定读 = 不结合。

// 1. Definitions directly mirroring Dao.Core.Kernel.FiniteLog (using native `∃` quantifier!)
定义 前缀分裂|PrefixSplit 设阶 u v
  (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
  (D : Tr → 理境) (Safe : Tr → 理境) (T : 数) : 理境 :=
  ∃ (g : Tr) (b : Tr),
    D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))))。

定义 无误警报|SoundAlarm 设阶 u v
  (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
  (D : Tr → 理境) (Safe : Tr → 理境) (T : 数) (alarm : Q → 然否) : 理境 :=
  ∀ (x : Tr), D x → Safe x → (alarm (prefixOf T x) = 假然)。

定义 精确前缀证|ExactPrefixCert 设阶 u v
  (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
  (D : Tr → 理境) (Safe : Tr → 理境) (T : 数) : 理境 :=
  ∃ (clf : Q → 理境), ∀ (x : Tr), D x → (Safe x ↔ clf (prefixOf T x))。

// 2. `soundAlarmPassesMate`: any sound alarm stays silent on a trajectory sharing a safe mate's T-prefix
律曰 无误纵同首|soundAlarmPassesMate 设阶 u v
  (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
  (D : Tr → 理境) (Safe : Tr → 理境) (T : 数)
  (g : Tr) (b : Tr)
  (hg : D g) (hSafe : Safe g)
  (hEq : prefixOf T g = prefixOf T b)
  (alarm : Q → 然否)
  (hSound : (@ 无误警报 u v) Tr Q prefixOf D Safe T alarm) :
  alarm (prefixOf T b) = 假然
  证 :=
    (@ 同延 (升 v)) Q (λ (q : Q) => alarm q = 假然)
      (prefixOf T g) (prefixOf T b) hEq (hSound g hg hSafe)。

// 3. `splitPassesBad`: where a split exists at T, every sound alarm stays silent on some admitted unsafe trajectory
律曰 分裂纵险轨|splitPassesBad 设阶 u v
  (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
  (D : Tr → 理境) (Safe : Tr → 理境) (T : 数)
  (hSplit : (@ 前缀分裂 u v) Tr Q prefixOf D Safe T)
  (alarm : Q → 然否)
  (hSound : (@ 无误警报 u v) Tr Q prefixOf D Safe T alarm) :
  (@ 有 (升 u)) Tr (λ (b : Tr) => D b ∧ ((¬ (Safe b)) ∧ (alarm (prefixOf T b) = 假然)))
  证 :=
    析 hSplit 归 (λ (_ : (@ 前缀分裂 u v) Tr Q prefixOf D Safe T) =>
      (@ 有 (升 u)) Tr (λ (b : Tr) => D b ∧ ((¬ (Safe b)) ∧ (alarm (prefixOf T b) = 假然)))) {
      | 有立 (g h1) =>
        析 h1 归 (λ (_ : (@ 有 (升 u)) Tr (λ (b : Tr) =>
            D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b))))))) =>
          (@ 有 (升 u)) Tr (λ (b : Tr) => D b ∧ ((¬ (Safe b)) ∧ (alarm (prefixOf T b) = 假然)))) {
          | 有立 (b h2) =>
            析 h2 归 (λ (_ : D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))))) =>
              (@ 有 (升 u)) Tr (λ (b0 : Tr) => D b0 ∧ ((¬ (Safe b0)) ∧ (alarm (prefixOf T b0) = 假然)))) {
              | 合立 (hg h3) =>
                析 h3 归 (λ (_ : D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b))))) =>
                  (@ 有 (升 u)) Tr (λ (b0 : Tr) => D b0 ∧ ((¬ (Safe b0)) ∧ (alarm (prefixOf T b0) = 假然)))) {
                  | 合立 (hb h4) =>
                    析 h4 归 (λ (_ : (prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))) =>
                      (@ 有 (升 u)) Tr (λ (b0 : Tr) => D b0 ∧ ((¬ (Safe b0)) ∧ (alarm (prefixOf T b0) = 假然)))) {
                      | 合立 (hEq h5) =>
                        析 h5 归 (λ (_ : Safe g ∧ (¬ (Safe b))) =>
                          (@ 有 (升 u)) Tr (λ (b0 : Tr) => D b0 ∧ ((¬ (Safe b0)) ∧ (alarm (prefixOf T b0) = 假然)))) {
                          | 合立 (hSafe hBad) =>
                            (@ 有立 (升 u)) Tr
                              (λ (b0 : Tr) => D b0 ∧ ((¬ (Safe b0)) ∧ (alarm (prefixOf T b0) = 假然)))
                              b
                              (合立 (D b) ((¬ (Safe b)) ∧ (alarm (prefixOf T b) = 假然))
                                hb
                                (合立 (¬ (Safe b)) (alarm (prefixOf T b) = 假然)
                                  hBad
                                  ((@ 无误纵同首 u v) Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)))
                        }
                    }
                }
            }
        }
    }。

// 4. `splitRefutesExactCert`: where a split exists at T, NO exact T-prefix decoder can exist
律曰 分裂拒精确证|splitRefutesExactCert 设阶 u v
  (Tr : Type u) (Q : Type v) (prefixOf : 数 → Tr → Q)
  (D : Tr → 理境) (Safe : Tr → 理境) (T : 数)
  (hSplit : (@ 前缀分裂 u v) Tr Q prefixOf D Safe T) :
  ¬ ((@ 精确前缀证 u v) Tr Q prefixOf D Safe T)
  证 :=
    λ (hCert : (@ 精确前缀证 u v) Tr Q prefixOf D Safe T) =>
      析 hCert 归 (λ (_ : (@ 精确前缀证 u v) Tr Q prefixOf D Safe T) => 空) {
        | 有立 (clf hClf) =>
          析 hSplit 归 (λ (_ : (@ 前缀分裂 u v) Tr Q prefixOf D Safe T) => 空) {
            | 有立 (g h1) =>
              析 h1 归 (λ (_ : (@ 有 (升 u)) Tr (λ (b : Tr) =>
                  D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b))))))) => 空) {
                | 有立 (b h2) =>
                  析 h2 归 (λ (_ : D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))))) => 空) {
                    | 合立 (hg h3) =>
                      析 h3 归 (λ (_ : D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b))))) => 空) {
                        | 合立 (hb h4) =>
                          析 h4 归 (λ (_ : (prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))) => 空) {
                            | 合立 (hEq h5) =>
                              析 h5 归 (λ (_ : Safe g ∧ (¬ (Safe b))) => 空) {
                                | 合立 (hSafe hBad) =>
                                  hBad
                                    (合右 (Safe b → clf (prefixOf T b)) (clf (prefixOf T b) → Safe b)
                                      (hClf b hb)
                                      ((@ 同延 (升 v)) Q clf (prefixOf T g) (prefixOf T b) hEq
                                        (合左 (Safe g → clf (prefixOf T g)) (clf (prefixOf T g) → Safe g)
                                          (hClf g hg) hSafe)))
                              }
                          }
                      }
                  }
              }
          }
      }。
"#;

    let bundle = compile_document(doc).expect("Dao.FiniteLog must compile and pass WenLiLaw + dual-edition");
    assert_eq!(bundle.chapters.len(), 1);
    let ch = &bundle.chapters[0];
    assert!(ch.dual_edition_verified);
    assert!(ch.canonical_en_wenz.contains("splitPassesBad"));
    assert!(ch.canonical_en_wenz.contains("splitRefutesExactCert"));
}

#[test]
fn trial_stone_2b_dao_residual_readout_over_arbitrary_nonabelian_group() {
    // Mirrors `/Users/ren/theories/formal/Dao/Learning/Neural/ResidualReadout.lean`:
    // Over an ARBITRARY non-commutative group `(S, add, neg, zero)` with readout `C : S → O`,
    // if `R x = x + F (C x)` for all `x`, then `C x = C y → R x - R y = x - y`,
    // where `a - b = a + neg b` (proved via equational chain `证以步`!).
    let doc = r#"
篇 DAO-RESIDUAL 「残差写回保差律」 「DaoResidualReadout」。

记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。

// Helper: abstract right-cancellation `(a + c) + (neg c + neg b) = a + neg b`
// Proved for ANY abstract group (no commutativity assumed; minimal hypotheses!) using `证以步`!
律曰 群右消差|group_add_sub_add_right
  (S : Type 0) (add : S → S → S) (neg : S → S) (zero : S)
  (hAssoc : ∀ (a : S) (b : S) (c : S), add (add a b) c = add a (add b c))
  (hAddNeg : ∀ (a : S), add a (neg a) = zero)
  (hZeroAdd : ∀ (a : S), add zero a = a)
  (hNegAdd : ∀ (a : S) (b : S), neg (add a b) = add (neg b) (neg a))
  (a : S) (b : S) (c : S) :
  add (add a c) (neg (add b c)) = add a (neg b)
  证以步：
    起 add (add a c) (neg (add b c))
    = add (add a c) (add (neg c) (neg b))
      由 (@ 同映 1 1) S S (add (add a c)) (neg (add b c)) (add (neg c) (neg b)) (hNegAdd b c)
    = add a (add c (add (neg c) (neg b)))
      由 hAssoc a c (add (neg c) (neg b))
    = add a (add (add c (neg c)) (neg b))
      由 (@ 同映 1 1) S S (add a) (add c (add (neg c) (neg b))) (add (add c (neg c)) (neg b))
         ((@ 同对 1) S (add (add c (neg c)) (neg b)) (add c (add (neg c) (neg b))) (hAssoc c (neg c) (neg b)))
    = add a (add zero (neg b))
      由 (@ 同映 1 1) S S (add a) (add (add c (neg c)) (neg b)) (add zero (neg b))
         ((@ 同映 1 1) S S (λ (z : S) => add z (neg b)) (add c (neg c)) zero (hAddNeg c))
    = add a (neg b)
      由 (@ 同映 1 1) S S (add a) (add zero (neg b)) (neg b) (hZeroAdd (neg b))
  止。

// Derived inference rule backed strictly by `群右消差`
推曰 消右残差 依 群右消差。

// Main theorem mirroring `ResidualReadout.preservesDifferenceIffResidual` (← direction)
律曰 残差保差|residual_preserves_difference
  (S : Type 0) (O : Type 0)
  (add : S → S → S) (neg : S → S) (zero : S)
  (hAssoc : ∀ (a : S) (b : S) (c : S), add (add a b) c = add a (add b c))
  (hAddNeg : ∀ (a : S), add a (neg a) = zero)
  (hZeroAdd : ∀ (a : S), add zero a = a)
  (hNegAdd : ∀ (a : S) (b : S), neg (add a b) = add (neg b) (neg a))
  (C : S → O) (R : S → S) (F : O → S)
  (hRes : ∀ (x : S), R x = add x (F (C x)))
  (x : S) (y : S) (hxy : C x = C y) :
  add (R x) (neg (R y)) = add x (neg y)
  证以步：
    起 add (R x) (neg (R y))
    = add (add x (F (C x))) (neg (R y))
      由 (@ 同映 1 1) S S (λ (z : S) => add z (neg (R y))) (R x) (add x (F (C x))) (hRes x)
    = add (add x (F (C x))) (neg (add y (F (C y))))
      由 (@ 同映 1 1) S S (λ (z : S) => add (add x (F (C x))) (neg z)) (R y) (add y (F (C y))) (hRes y)
    = add (add x (F (C y))) (neg (add y (F (C y))))
      由 (@ 同映 1 1) O S (λ (o : O) => add (add x (F o)) (neg (add y (F (C y))))) (C x) (C y) hxy
    = add x (neg y)
      由 推 消右残差(S, add, neg, zero, hAssoc, hAddNeg, hZeroAdd, hNegAdd, x, y, F (C y))
  止。
"#;

    let bundle = compile_document(doc).expect("Dao.ResidualReadout must compile and pass WenLiLaw + dual-edition");
    assert_eq!(bundle.chapters.len(), 1);
    assert!(bundle.chapters[0].dual_edition_verified);
    assert!(bundle.chapters[0].canonical_en_wenz.contains("residual_preserves_difference"));
}

// ============================================================================
// Trial Stone 3: Golden Counterexamples G1–G7 & Misinterpretation Regressions
// ============================================================================

#[test]
fn golden_g1_cross_chapter_author_redefinition_never_falls_back_to_builtin() {
    // G1 (18ad8e9628): Ch.1 defines `增` as `+2`. Ch.2 (`续篇`) uses `增`.
    // Must compute `增 3 = 5`, NEVER silently fall back to `+1` (`增 3 = 4`).
    let ch1 = r#"
篇 G1-CH1 「自定义增法」 「CustomInc」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 增|author_inc (n : 数) : 数 := 数加 n 2。
"#;
    let ch2_good = r#"
续篇 G1-CH2 「续篇核对增三得五」 「ContInc3Is5」。
律曰 增三得五|inc_3_is_5 : 增 3 = 5 证 := (@ 同反 1) 数 5。
"#;
    let ch2_bad_fallback = r#"
续篇 G1-CH2-BAD 「误以为增三得四」 「WrongFallback4」。
律曰 增三得四|inc_3_is_4 : 增 3 = 4 证 := (@ 同反 1) 数 4。
"#;

    let bundle = compile_chapters(&[ch1, ch2_good]).expect("Ch.2 must preserve Ch.1's `增 = +2`");
    assert_eq!(bundle.chapters.len(), 2);
    assert!(bundle.chapters[1].dual_edition_verified);

    let err = compile_chapters(&[ch1, ch2_bad_fallback]).unwrap_err();
    assert_eq!(err.code, "E-GEN-KERNEL", "silent +1 fallback must be rejected by WenLiLaw: {err}");
}

#[test]
fn golden_g2_identical_face_and_root_yet_divergent_surface_conventions_detected() {
    // G2 (d665fb6408): Draft A and Draft B emit BIT-IDENTICAL Ch.1 kernel units
    // (identical `FaceId` & `RootId`), yet swap associativity of `夹` and `绕`!
    // `compare_bundles` MUST catch `kernel_identical_but_surface_divergent == true`,
    // and appending the exact same Ch.2 continuation yields divergent kernel results!
    let draft_a_ch1 = r#"
篇 G2-CH1 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 左结合。
定读 绕 右结合。
定读 夹 先于 =。
定读 绕 先于 =。
"#;
    let draft_b_ch1 = r#"
篇 G2-CH1 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 右结合。
定读 绕 左结合。
定读 夹 先于 =。
定读 绕 先于 =。
"#;

    let mut sess_a = GeneralSession::with_bootstrap().unwrap();
    let bundle_a = sess_a.compile(draft_a_ch1).unwrap();
    let mut sess_b = GeneralSession::with_bootstrap().unwrap();
    let bundle_b = sess_b.compile(draft_b_ch1).unwrap();

    let cmp = compare_bundles(&bundle_a, &bundle_b);
    assert!(cmp.same_faces, "Ch.1 kernel FaceId must be bit-identical");
    assert!(cmp.same_roots, "Ch.1 kernel RootId must be bit-identical");
    assert!(!cmp.surface_conventions_equal, "surface conventions differ!");
    assert!(
        cmp.kernel_identical_but_surface_divergent,
        "G2 detector MUST flag identical FaceId/RootId with divergent surface conventions"
    );
    assert!(!cmp.precedence_diffs.is_empty());

    // Now feed the EXACT SAME Ch.2 continuation to both sessions!
    // Under Draft A (`夹` left-assoc): ((inc 夹 dbl) 夹 id)(1) = 13!
    // Under Draft B (`夹` right-assoc): (inc 夹 (dbl 夹 id))(1) = 9!
    let ch2_expect_13 = r#"
续篇 G2-CH2 「同文续篇」 「SameContinuation」。
定义 加一|inc1 (n : 数) : 数 := 数继 n。
定义 翻倍|dbl (n : 数) : 数 := 数乘 2 n。
定义 恒|idn (n : 数) : 数 := n。
律曰 续篇得十三|cont_is_13 : (加一 夹 翻倍 夹 恒) 1 = 13 证 := (@ 同反 1) 数 13。
"#;
    let ch2_expect_9 = r#"
续篇 G2-CH2 「同文续篇」 「SameContinuation」。
定义 加一|inc1 (n : 数) : 数 := 数继 n。
定义 翻倍|dbl (n : 数) : 数 := 数乘 2 n。
定义 恒|idn (n : 数) : 数 := n。
律曰 续篇得九|cont_is_9 : (加一 夹 翻倍 夹 恒) 1 = 9 证 := (@ 同反 1) 数 9。
"#;

    sess_a.compile(ch2_expect_13).expect("Draft A (left-assoc 夹) gives 13");
    sess_b.compile(ch2_expect_9).expect("Draft B (right-assoc 夹) gives 9");
}

#[test]
fn golden_g3_ask_readings_all_5_catalan_trees_and_assoc_vs_nonassoc() {
    // G3 (`art_five.txt`): 4 operands with 3 infix operators -> 5 Catalan groupings!
    // `a 连 b := b ∘ a` (first a then b), `a 倒 b := a ∘ b` (first b then a).
    // In `f 连 g 倒 f 连 g`:
    //   - extreme left `(((f 连 g) 倒 f) 连 g)` = g ∘ (g ∘ f) ∘ f -> applies f,f,g,g (from 1 with +1, *2: 1->2->3->6->12!)
    //   - extreme right `(f 连 (g 倒 (f 连 g)))` = (g ∘ (g ∘ f)) ∘ f -> applies f,f,g,g (ALSO 12!)
    //   - middle `((f 连 g) 倒 (f 连 g))` = (g ∘ f) ∘ (g ∘ f) -> applies f,g,f,g (1->2->4->5->10 != 12!)
    // Also test associative `∘` (2 groupings, all equivalent) vs non-associative `夹` (2 groupings, divergent).
    let doc = r#"
篇 G3-ASK 「五读问读与结合性辨异」 「AskReadingsFiveTrees」。

定义 顺合|seq_comp (A : Type 0) (f : A → A) (g : A → A) : A → A := (x : A) ↦ g (f x)。
定义 逆合|rev_comp (A : Type 0) (f : A → A) (g : A → A) : A → A := (x : A) ↦ f (g x)。
定义 夹合|sand (A : Type 0) (f : A → A) (g : A → A) : A → A := (x : A) ↦ f (g (f x))。

记法 中缀 〔f〕 连 〔g〕 := 顺合 数 〔f〕 〔g〕。
记法 中缀 〔f〕 倒 〔g〕 := 逆合 数 〔f〕 〔g〕。
记法 中缀 〔f〕 夹 〔g〕 := 夹合 数 〔f〕 〔g〕。

// 1. Associative operator (`连` = composition): both groupings are kernel-equivalent!
问读 (f : 数 → 数) (g : 数 → 数) (h : 数 → 数) : f 连 g 连 h。

// 2. Non-associative operator (`夹`): the 2 groupings diverge in the kernel!
问读 (f : 数 → 数) (g : 数 → 数) (h : 数 → 数) : f 夹 g 夹 h。

// 3. G3 five-reading counterexample: extreme left & extreme right agree, middle diverges!
问读 (f : 数 → 数) (g : 数 → 数) : f 连 g 倒 f 连 g。
"#;

    let bundle = compile_document(doc).expect("G3 AskReadings chapter must compile");
    let readings = &bundle.chapters[0].readings;
    assert_eq!(readings.len(), 3);

    // 1. Associative `连`: 2 groupings, 1 equivalence class
    assert_eq!(readings[0].total_groupings, 2);
    assert!(readings[0].all_equivalent, "composition must be kernel-equivalent across groupings");
    assert_eq!(readings[0].classes.len(), 1);

    // 2. Non-associative `夹`: 2 groupings, 2 equivalence classes
    assert_eq!(readings[1].total_groupings, 2);
    assert!(!readings[1].all_equivalent, "sandwich must diverge between left and right groupings");
    assert_eq!(readings[1].classes.len(), 2);

    // 3. G3 5-reading counterexample: 5 Catalan trees, extreme left (idx 0) & extreme right (idx 4)
    // share class_id, while middle `((f 连 g) 倒 (f 连 g))` is in a DIFFERENT class!
    let r5 = &readings[2];
    assert_eq!(r5.total_groupings, 5);
    assert!(!r5.all_equivalent, "G3 middle grouping must prevent claiming all_equivalent");
    assert!(r5.classes.len() >= 2);
    let left_most = r5.entries.iter().find(|e| e.grouping == "(((f 连 g) 倒 f) 连 g)").unwrap();
    let right_most = r5.entries.iter().find(|e| e.grouping == "(f 连 (g 倒 (f 连 g)))").unwrap();
    let middle = r5.entries.iter().find(|e| e.grouping == "((f 连 g) 倒 (f 连 g))").unwrap();
    assert_eq!(left_most.class_id, right_most.class_id, "extremes both evaluate to f,f,g,g");
    assert_ne!(left_most.class_id, middle.class_id, "middle tree evaluates to f,g,f,g and must be separated!");
}

#[test]
fn golden_g4_changing_assoc_breaks_proof_and_single_parens_restores_it() {
    let base = r#"
篇 G4-TEST 「改读与加括」 「AssocChangeAndParens」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 夹法|sand (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
定义 恒|idn (n : 数) : 数 := n。
记法 中缀 〔f〕 夹 〔g〕 := 夹法 〔f〕 〔g〕。
定读 夹 先于 =。
"#;
    // Right-assoc: `f 夹 恒 夹 恒` = `f 夹 (恒 夹 恒)` = `f ∘ f` (2 applications of f).
    let ok_right = format!(
        "{base}\n定读 夹 右结合。\n律曰 二重|twice (f : 数 → 数) (x : 数) : (f 夹 恒 夹 恒) x = f (f x) 证 := (@ 同反 1) 数 (f (f x))。"
    );
    compile_document(&ok_right).expect("right-assoc proves f 夹 恒 夹 恒 = f ∘ f");

    // Switching to left-assoc breaks the exact same unparenthesized theorem!
    let broken_left = format!(
        "{base}\n定读 夹 左结合。\n律曰 二重|twice (f : 数 → 数) (x : 数) : (f 夹 恒 夹 恒) x = f (f x) 证 := (@ 同反 1) 数 (f (f x))。"
    );
    let err = compile_document(&broken_left).unwrap_err();
    assert_eq!(err.code, "E-GEN-KERNEL", "left-assoc makes f 夹 恒 夹 恒 = f^4 != f^2");

    // Adding ONE pair of parentheses restores kernel admission under left-assoc!
    let fixed_parens = format!(
        "{base}\n定读 夹 左结合。\n律曰 二重|twice (f : 数 → 数) (x : 数) : (f 夹 (恒 夹 恒)) x = f (f x) 证 := (@ 同反 1) 数 (f (f x))。"
    );
    compile_document(&fixed_parens).expect("one explicit pair of parentheses restores the proof");
}

#[test]
fn golden_g5_general_fill_back_passes_faithful_and_refuses_smuggled_step() {
    // G5 (2473e01396): General parameter-abstraction fill-back verification (`回填核对`)
    // over arbitrary types & definitions:
    //   - `原收(f, x) := clear(f(x))` vs `泛收(end_step, f, x) := end_step(f(x))` -> fill-back PASSES!
    //   - `偷改泛收(end_step, f, x) := end_step(end_step(f(x)))` -> smuggles an extra step;
    //     on a concrete idempotent `clear`, final outputs might match, yet on an arbitrary
    //     abstract `end_step` (or non-idempotent `数继`), structural fill-back FAILS in `WenLiLaw`!
    let pass_doc = r#"
篇 G5-PASS 「忠实回填」 「FaithfulFillBack」。
定义 原收|orig_finish (A : Type 0) (f : A → A) (clear : A → A) (x : A) : A := clear (f x)。
定义 泛收|gen_finish (A : Type 0) (step : A → A) (f : A → A) (x : A) : A := step (f x)。
// Parameterized fill-back: `gen_finish(A, clear, f, x) = orig_finish(A, f, clear, x)`
定义 具原|concrete_orig (f : 数 → 数) (x : 数) : 数 := 数继 (f x)。
定义 具泛|concrete_gen (end_step : 数 → 数) (f : 数 → 数) (x : 数) : 数 := end_step (f x)。
回填核对 具原 依 具泛 (数继)。
"#;
    let bundle = compile_document(pass_doc).expect("faithful fill-back must be admitted by WenLiLaw");
    assert_eq!(bundle.chapters[0].fill_backs.len(), 1);
    assert!(bundle.chapters[0].fill_backs[0].verified);
    assert!(bundle.chapters[0].dual_edition_verified);

    let smuggled_doc = r#"
篇 G5-FAIL 「偷加一步回填必拒」 「SmuggledStepFillBackFails」。
定义 具原|concrete_orig (f : 数 → 数) (x : 数) : 数 := 数继 (f x)。
定义 偷泛|smuggled_gen (end_step : 数 → 数) (f : 数 → 数) (x : 数) : 数 := end_step (end_step (f x))。
回填核对 具原 依 偷泛 (数继)。
"#;
    let err = compile_document(smuggled_doc).unwrap_err();
    assert_eq!(
        err.code, "E-GEN-KERNEL",
        "smuggled extra step MUST be rejected by kernel fill-back check: {err}"
    );
}

#[test]
fn golden_g6_rule_a1_ambiguity_cycles_overlap_nonretroactivity_and_unused_hyp() {
    // (a) Unordered infix operators refused (Rule A1)
    let unordered = r#"
篇 G6A 「无序算符」 「Unordered」。
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 × 〔b〕 := 数乘 〔a〕 〔b〕。
定义 歧义式|ambig (a : 数) (b : 数) (c : 数) : 数 := a + b × c。
"#;
    assert_eq!(compile_document(unordered).unwrap_err().code, "E-GEN-AMBIGUOUS");

    // (b) Cyclic `定读` refused
    let cyclic = r#"
篇 G6B 「定读成环」 「CyclicPrec」。
记法 中缀 〔a〕 ⊕ 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 ⊗ 〔b〕 := 数乘 〔a〕 〔b〕。
记法 中缀 〔a〕 ⊙ 〔b〕 := 数加 〔a〕 〔b〕。
定读 ⊕ 先于 ⊗。
定读 ⊗ 先于 ⊙。
定读 ⊙ 先于 ⊕。
"#;
    let err = compile_document(cyclic).unwrap_err();
    assert_eq!(err.code, "E-GEN-PREC-CYCLE");
    assert!(err.msg.contains("环"));

    // (c) Unspaced Han lexical overlap refused (G6: `东与东同功` splits two ways)
    let overlap = r#"
篇 G6C 「词界重叠」 「HanOverlap」。
定义 东|east : 数 := 1。
定义 东同功|east_same : 数 := 2。
定义 东与东|east_and_east : 数 := 3。
记法 中缀 〔a〕 与 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 同功 〔b〕 := 数乘 〔a〕 〔b〕。
定读 与 先于 同功。
定义 歧词|ambig_word : 数 := 东与东同功。
"#;
    assert_eq!(compile_document(overlap).unwrap_err().code, "E-GEN-AMBIGUOUS");

    // (d) Premise-ignoring theorem refused as a `推曰` rule (G6)
    let unused_hyp = r#"
篇 G6D 「伪前提推法」 「UnusedHypRule」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
律曰 假借前提|ignores_hyp (n : 数) (h : 空) : n = n 证 := (@ 同反 1) 数 n。
推曰 伪推 依 假借前提。
"#;
    assert_eq!(compile_document(unused_hyp).unwrap_err().code, "E-GEN-RULE-UNUSED-HYP");

    // (e) Posited (unproved) declaration under non-Li wall refused as `推曰` rule (zero unproven axioms!)
    let unproved_rule = r#"
篇 G6E 「公设不得作推法」 「PositedRuleRefused」。
立据 某验据|some_emp 壁 (验) : 理境。
推曰 伪公推 依 某验据。
"#;
    assert_eq!(compile_document(unproved_rule).unwrap_err().code, "E-GEN-RULE-UNPROVED");

    // (f) Non-retroactivity: Ch.2's new `定读` never mutates Ch.1's sealed FaceId/RootId!
    let ch1 = r#"
篇 G6F-CH1 「前篇」 「Ch1」。
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 × 〔b〕 := 数乘 〔a〕 〔b〕。
定义 甲式|expr1 (a : 数) (b : 数) (c : 数) : 数 := (a + b) × c。
"#;
    let ch2 = r#"
续篇 G6F-CH2 「后篇定读」 「Ch2Prec」。
定读 × 先于 +。
定义 乙式|expr2 (a : 数) (b : 数) (c : 数) : 数 := a + b × c。
"#;
    let solo = compile_document(ch1).unwrap();
    let both = compile_chapters(&[ch1, ch2]).unwrap();
    assert_eq!(solo.chapters[0].face, both.chapters[0].face);
    assert_eq!(solo.chapters[0].root, both.chapters[0].root);

    // (g) Overlapping mixfix templates matching the same sentence refused (Rule A1)
    let mixfix_overlap = r#"
篇 G6G 「重叠句式」 「OverlappingMixfix」。
句曰 「以 〔a〕 加 〔b〕」 := 数加 〔a〕 〔b〕。
句曰 「〔a〕 乘 〔b〕」 := 数乘 〔a〕 〔b〕。
// `以 x 加 y 乘 z` parses BOTH as `以 x 加 (y 乘 z)` AND as `(以 x 加 y) 乘 z`!
定义 歧句|ambig_mixfix (x : 数) (y : 数) (z : 数) : 数 := 以 x 加 y 乘 z。
"#;
    assert_eq!(compile_document(mixfix_overlap).unwrap_err().code, "E-GEN-AMBIGUOUS");

    // (h) Custom `推曰` body audits (BUG-2): duplicate params, undeclared slot, ignored theorem, smuggled posited axiom
    let rule_dup_param = r#"
篇 G6H1 「重参推法」 「DupParamRule」。
推曰 坏推1 依 加换 (a, a) := 加换 〔a〕 〔a〕。
"#;
    assert_eq!(compile_document(rule_dup_param).unwrap_err().code, "E-GEN-RULE");

    let rule_bad_slot = r#"
篇 G6H2 「未声明槽推法」 「UndeclaredSlotRule」。
推曰 坏推2 依 加换 (a) := 加换 〔a〕 〔b〕。
"#;
    assert_eq!(compile_document(rule_bad_slot).unwrap_err().code, "E-GEN-RULE");

    let rule_ignores_thm = r#"
篇 G6H3 「挂羊头推法」 「IgnoredTheoremRule」。
推曰 坏推3 依 加换 (a, b) := 加零右 〔a〕。
"#;
    assert_eq!(compile_document(rule_ignores_thm).unwrap_err().code, "E-GEN-RULE");

    let rule_smuggles_posited = r#"
篇 G6H4 「夹带公设推法」 「SmuggledPositedRule」。
立据 私设|secret_ax 壁 (验) : 理境。
推曰 坏推4 依 加换 (a, b) := 合立 ((@ 同 1) 数 (数加 〔a〕 〔b〕) (数加 〔b〕 〔a〕)) 私设 (加换 〔a〕 〔b〕) 私设。
"#;
    assert_eq!(compile_document(rule_smuggles_posited).unwrap_err().code, "E-GEN-RULE-UNPROVED");
}

#[test]
fn golden_g7_independent_authors_definition_comparison() {
    // G7: Distinguish (a) universal definitional equivalence, (b) agreed on tested
    // sample inputs only (NOT proved equivalent everywhere), and (c) witnessed divergence!
    let doc = r#"
篇 G7-CMP 「两人各造一字辨同异」 「CompareIndependentDefs」。

// Author A's `倍甲`: `n + n`
定义 倍甲|dbl_a (n : 数) : 数 := 数加 n n。
// Author A2's `倍甲同`: literally `n + n` (definitionally equal everywhere!)
定义 倍甲同|dbl_a2 (n : 数) : 数 := 数加 n n。
// Author B's piecewise `倍乙`: equals `n + n` on `0` and `2`, but returns `0` on `1`!
定义 倍乙|dbl_b (n : 数) : 数 :=
  析 n 归 (λ (_ : 数) => 数) {
    | 数零 () => 0
    | 数继 (k _ih) =>
      析 k 归 (λ (_ : 数) => 数) {
        | 数零 () => 0
        | 数继 (m _ih2) => 数加 (数继 (数继 m)) (数继 (数继 m))
      }
  }。
// Incompatible signature (`然否 → 然否`) and opaque (`藏`) definitions for BUG-3 checks
定义 否法|bool_id (b : 然否) : 然否 := b。
藏 定义 隐甲|opaque_a (n : 数) : 数 := 数加 n n。
藏 定义 隐乙|opaque_b (n : 数) : 数 := 数加 n n。
"#;

    let mut session = GeneralSession::with_bootstrap().unwrap();
    session.compile(doc).unwrap();

    // (a) Universally definitionally equivalent
    let eq_res = compare_definitions(&session, "倍甲", "倍甲同", &[]).unwrap();
    assert_eq!(eq_res.verdict, EquivalenceVerdict::DefinitionallyEquivalent);

    // (b) Tested ONLY on inputs `0` and `2` where both happen to agree ->
    // MUST report `AgreedOnSamplesOnly`, NEVER falsely claim `DefinitionallyEquivalent`!
    let sample_only = compare_definitions(&session, "倍甲", "倍乙", &[vec!["0"], vec!["2"]]).unwrap();
    assert_eq!(
        sample_only.verdict,
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: 2 }
    );

    // (c) Adding input `1` exposes the real constructor divergence (`数继(数继(数零))` vs `数零`)!
    let diverged =
        compare_definitions(&session, "倍甲", "倍乙", &[vec!["0"], vec!["2"], vec!["1"]]).unwrap();
    match &diverged.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, .. } => {
            assert_eq!(witness, "1");
        }
        other => panic!("expected WitnessedDivergence at witness `1`, got {:?}", other),
    }

    // (d) BUG-3: Wrong-typed sample (`真然` for `数 → 数`) MUST error (`E-GEN-CMP`), never fake divergence!
    let bad_sample = compare_definitions(&session, "倍甲", "倍乙", &[vec!["真然"]]).unwrap_err();
    assert_eq!(bad_sample.code, "E-GEN-CMP");

    // (e) BUG-3: Incompatible signatures (`数 → 数` vs `然否 → 然否`) MUST error (`E-GEN-CMP`)!
    let bad_sig = compare_definitions(&session, "倍甲", "否法", &[]).unwrap_err();
    assert_eq!(bad_sig.code, "E-GEN-CMP");

    // (f) BUG-3: Opaque/hidden defs do not reduce to distinct constructors -> `Unresolved` (未), NEVER false `WitnessedDivergence`!
    let stuck = compare_definitions(&session, "隐甲", "隐乙", &[vec!["1"]]).unwrap();
    match &stuck.verdict {
        EquivalenceVerdict::Unresolved { sample, .. } => {
            assert_eq!(sample, "1");
        }
        other => panic!("expected Unresolved for opaque defs, got {:?}", other),
    }

    // (g) JSON serialization maps verdicts cleanly: `AgreedOnSamplesOnly` and `Unresolved` -> `WEI`,
    // `DefinitionallyEquivalent` -> `DING`, `WitnessedDivergence` -> `BEI`.
    let eq_json = eq_res.to_json();
    assert!(eq_json.contains("\"schema\":\"wen-def-comparison/v1\""));
    assert!(eq_json.contains("\"verdict\":\"DING\""));
    assert!(eq_json.contains("\"subkind\":\"DefinitionallyEquivalent\""));

    let sample_json = sample_only.to_json();
    assert!(sample_json.contains("\"verdict\":\"WEI\""));
    assert!(sample_json.contains("\"verdict_zh\":\"未\""));
    assert!(sample_json.contains("\"subkind\":\"AgreedOnSamplesOnly\""));
    assert!(sample_json.contains("\"tested_count\":2"));
    assert!(!sample_json.contains("\"verdict\":\"DING\""));
    assert!(!sample_json.contains("\"verdict\":\"QUE\""));

    let div_json = diverged.to_json();
    assert!(div_json.contains("\"verdict\":\"BEI\""));
    assert!(div_json.contains("\"subkind\":\"WitnessedDivergence\""));

    let stuck_json = stuck.to_json();
    assert!(stuck_json.contains("\"verdict\":\"WEI\""));
    assert!(stuck_json.contains("\"subkind\":\"Unresolved\""));
}

#[test]
fn general_bundle_json_is_deterministic_and_detects_g2_surface_hash_drift() {
    let draft_a = r#"
篇 JSON-G2 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 左结合。
定读 绕 右结合。
定读 夹 先于 =。
定读 绕 先于 =。
"#;
    let draft_b = r#"
篇 JSON-G2 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 右结合。
定读 绕 左结合。
定读 夹 先于 =。
定读 绕 先于 =。
"#;

    let bundle_a1 = compile_document(draft_a).unwrap();
    let bundle_a2 = compile_document(draft_a).unwrap();
    let bundle_b = compile_document(draft_b).unwrap();

    // Determinism & schema fields
    let json_a1 = bundle_a1.to_json();
    let json_a2 = bundle_a2.to_json();
    assert_eq!(json_a1, json_a2, "GeneralBundle::to_json must be byte-deterministic");
    assert!(json_a1.starts_with('{') && json_a1.ends_with('}'));
    assert!(json_a1.contains("\"schema\":\"wen-general-bundle/v1\""));
    assert!(json_a1.contains("\"surface_conventions_sha256\":\""));
    assert!(json_a1.contains("\"verbatim_source_sha256\":\""));
    assert!(json_a1.contains("\"wall_bits\":0"));
    assert!(json_a1.contains("\"stratum\":0"));
    assert!(json_a1.contains("\"dual_edition_verified\":true"));

    // G2: Identical kernel FaceId/RootId, DIFFERENT surface_conventions_sha256!
    assert_eq!(bundle_a1.chapters[0].face, bundle_b.chapters[0].face);
    assert_eq!(bundle_a1.chapters[0].root, bundle_b.chapters[0].root);
    assert_ne!(
        bundle_a1.surface_conventions_sha256(),
        bundle_b.surface_conventions_sha256(),
        "G2 associativity swap MUST change surface_conventions_sha256"
    );
    assert_eq!(
        bundle_a1.surface_conventions_sha256(),
        bundle_a2.surface_conventions_sha256()
    );

    // BundleComparison JSON
    let cmp = compare_bundles(&bundle_a1, &bundle_b);
    let cmp_json = cmp.to_json();
    assert!(cmp_json.contains("\"schema\":\"wen-bundle-comparison/v1\""));
    assert!(cmp_json.contains("\"same_faces\":true"));
    assert!(cmp_json.contains("\"same_roots\":true"));
    assert!(cmp_json.contains("\"kernel_identical_but_surface_divergent\":true"));
    assert!(cmp_json.contains("\"surface_conventions_equal\":false"));
}
