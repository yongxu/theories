//! Anti-过家家 Trial Stones for the real general `daoli-wen-skin` compiler
//! (`daoli_wen_skin::classical::general`).
//!
//! Zero domain hardcoding: every test compiles full dependent-type Wen
//! documents (inductives, universe polymorphism, multi-arg/higher-order
//! functions, inline notations/mixfix/precedence, derived rules, `问读`,
//! `回填核对`) directly into `crate::ast::UnitAst` -> `elaborate_unit` ->
//! `daoli_wen_ti::Store<Xing, WenLiLaw>` with independent ZH/EN dual-edition
//! `FaceId`/`RootId` verification.

use daoli_wen_skin::LevelAst;
use daoli_wen_skin::classical::general::{
    analyze_concept_split, compare_bundles, compare_definitions, compare_definitions_at_levels,
    compare_definitions_with_proof, compare_independent_authors, compile_chapters,
    compile_document, render_chapter_readable, EquivalenceVerdict, GeneralSession,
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
    // Mirrors `formal/Dao/Core/Kernel/FiniteLog.lean` §1:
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
    // Mirrors `formal/Dao/Learning/Neural/ResidualReadout.lean`:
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
fn golden_g6_premise_must_survive_reduction_in_the_proof() {
    // The old G6D counterexample with the same proof hidden under dead code.
    // Each law is well-typed. Only its use as a derived rule must be refused.
    for (extra, proof) in [
        ("", "let tmp : 空 := h in (@ 同反 1) 数 n"),
        ("", "(λ (tmp : 空) => (@ 同反 1) 数 n) h"),
        ("", "(@ 同反 1) 数 (let tmp : 空 := h in n)"),
        ("定义 discard (t : 空) (x : 数) : 数 := x。", "(@ 同反 1) 数 (discard h n)"),
    ] {
        let law = format!(
            "篇 G6D。 引 通用记法。 {extra}
             律曰 假借前提|ignores_hyp (n : 数) (h : 空) : n = n 证 := {proof}。"
        );
        compile_document(&law).expect("law itself must check");
        let rule = format!("{law} 推曰 伪推 依 假借前提。");
        assert_eq!(compile_document(&rule).unwrap_err().code, "E-GEN-RULE-UNUSED-HYP", "{proof}");
    }

    let alias = "篇 G6Alias。 引 通用记法。
                 定义 可忽 (n : 数) : 理境 := 空 → (n = n)。
                 律曰 别名引 (n : 数) : 可忽 n 证 := λ (h : 空) => (@ 同反 1) 数 n。
                 推曰 假推 依 别名引。";
    assert_eq!(compile_document(alias).unwrap_err().code, "E-GEN-RULE-UNUSED-HYP");

    let mut session = GeneralSession::with_bootstrap().unwrap();
    session.compile(
        "篇 G6A。 引 通用记法。
         律曰 真引 (P : 理境) (h : P) : P 证 := let tmp : P := h in (λ (q : P) => q) tmp。
         律曰 空引 (P : 理境) (h : P) (q : P) : P 证 := let tmp : P := h in q。"
    ).unwrap();
    let err = session.compile("续篇 G6B。 推曰 伪推 依 空引。").unwrap_err();
    assert_eq!(err.code, "E-GEN-RULE-UNUSED-HYP");
    session.compile("续篇 G6C。 推曰 真推 依 真引。 定义 示例 : 数 := 0。").unwrap();
}

#[test]
fn golden_g6_template_must_retain_theorem_and_arguments() {
    let base = "篇 G6Template。 律曰 真引 (h : 空) : 空 证 := h。
                定义 discard (t : 空) (x : 空) : 空 := x。";
    for template in [
        "let tmp : 空 := 真引 〔h〕 in (@ 同反 1) 数 〔n〕",
        "(λ (tmp : 空) => (@ 同反 1) 数 〔n〕) (真引 〔h〕)",
        "let tmp : 空 := 〔n〕 in 真引 〔h〕",
        "(λ (tmp : 空) => 真引 〔h〕) 〔n〕",
        "discard (真引 〔h〕) 〔n〕",
        "let 真引 : 空 := 〔h〕 in discard 〔n〕 真引",
    ] {
        let rule = format!("{base} 推曰 伪推 依 真引 (h,n) := {template}。");
        assert_eq!(compile_document(&rule).unwrap_err().code, "E-GEN-RULE", "{template}");
    }
    let valid = format!("{base}
        推曰 真推 依 真引 (h) := let tmp : 空 := 真引 〔h〕 in (λ (q : 空) => q) tmp。
        律曰 引用 (h : 空) : 空 证 := 推 真推(h)。");
    compile_document(&valid).expect("live alias through let and lambda");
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
fn golden_g7_universe_polymorphic_sample_evaluation() {
    let doc = r#"
篇 G7-UNIV 「宇宙多态样例试算」 「UnivPolySampleEval」。

// 1. Type-polymorphic pair selectors (u = 0 for 数 / 然否)
定义 选左型|pick_l_ty 设阶 u (A : Type u) (x : A) (y : A) : A := x。
定义 选左型同|pick_l_ty_eq 设阶 u (A : Type u) (x : A) (y : A) : A := x。
定义 选右型|pick_r_ty 设阶 u (A : Type u) (x : A) (y : A) : A := y。

// 2. Sort-polymorphic pair selectors (u = 0 is Prop; u = 1 is Type 0)
定义 选左界|pick_l_sort 设阶 u (A : Sort u) (x : A) (y : A) : A := x。
定义 选右界|pick_r_sort 设阶 u (A : Sort u) (x : A) (y : A) : A := y。

// 3. Phantom/unconstrained universe parameter
定义 虚阶甲|phantom_a 设阶 u (b : 然否) : 然否 := b。
定义 虚阶乙|phantom_b 设阶 u (b : 然否) : 然否 := 然反 b。

// 4. Ambiguous `max` universe constraint
定义 混阶甲|max_a 设阶 u v (A : Type (max u v)) (x : A) (y : A) : A := x。
定义 混阶乙|max_b 设阶 u v (A : Type (max u v)) (x : A) (y : A) : A := y。

// 5. Mismatched universe arity (`0` vs `1`)
定义 单阶然|mono_bool (b : 然否) : 然否 := b。
"#;

    let mut session = GeneralSession::with_bootstrap().unwrap();
    session.compile(doc).unwrap();

    // Case 1a: Identical poly defs stay DefinitionallyEquivalent (DING)
    let eq_res =
        compare_definitions(&session, "选左型", "选左型同", &[vec!["数", "1", "1"]]).unwrap();
    assert_eq!(eq_res.verdict, EquivalenceVerdict::DefinitionallyEquivalent);

    // Case 1b: Agree on `["数", "1", "1"]` (inferred u0=0) -> AgreedOnSamplesOnly (WEI), never DING!
    let agree_res =
        compare_definitions(&session, "选左型", "选右型", &[vec!["数", "1", "1"]]).unwrap();
    assert_eq!(
        agree_res.verdict,
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: 1 }
    );
    let agree_json = agree_res.to_json();
    assert!(agree_json.contains("\"verdict\":\"WEI\""));
    assert!(!agree_json.contains("\"verdict\":\"DING\""));

    // Case 1c: Diverge on `["然否", "真然", "假然"]` (inferred u0=0) -> WitnessedDivergence (BEI) with u0=0
    let div_res = compare_definitions(
        &session,
        "选左型",
        "选右型",
        &[vec!["数", "1", "1"], vec!["然否", "真然", "假然"]],
    )
    .unwrap();
    match &div_res.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            assert_eq!(witness, "u0=0; 然否, 真然, 假然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected WitnessedDivergence at u0=0, got {:?}", other),
    }
    assert!(div_res.to_json().contains("\"verdict\":\"BEI\""));

    // Case 2a: `Sort u` at `u = 0` (`Prop`, 2-ctor `分命 真 真`) MUST stay Unresolved (WEI), NEVER fake BEI!
    let prop_res = compare_definitions(
        &session,
        "选左界",
        "选右界",
        &[vec!["分命 真 真", "分命左 真 真 真立", "分命右 真 真 真立"]],
    )
    .unwrap();
    match &prop_res.verdict {
        EquivalenceVerdict::Unresolved { sample, .. } => {
            assert!(sample.starts_with("u0=0; "), "expected u0=0 in sample, got {sample}");
        }
        other => panic!("expected Unresolved in Prop (no fake BEI), got {:?}", other),
    }
    assert!(prop_res.to_json().contains("\"verdict\":\"WEI\""));

    // Case 2b: `Sort u` at `u = 1` (`Type 0`, `然否`) genuinely separates `真然` vs `假然` -> BEI with u0=1!
    let type0_res =
        compare_definitions(&session, "选左界", "选右界", &[vec!["然否", "真然", "假然"]]).unwrap();
    match &type0_res.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            assert_eq!(witness, "u0=1; 然否, 真然, 假然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected WitnessedDivergence at u0=1, got {:?}", other),
    }

    // Case 3a: Unconstrained/phantom universe param fails closed with E-GEN-CMP (Rule A1, no silent guess!)
    let phantom_err =
        compare_definitions(&session, "虚阶甲", "虚阶乙", &[vec!["真然"]]).unwrap_err();
    assert_eq!(phantom_err.code, "E-GEN-CMP");
    assert!(
        phantom_err.msg.contains("compare_definitions_at_levels"),
        "expected guidance to explicit levels, got: {}",
        phantom_err.msg
    );

    // Case 3b: Explicit `compare_definitions_at_levels` with [0] succeeds and records u0=0
    let exp_zero = compare_definitions_at_levels(
        &session,
        "虚阶甲",
        "虚阶乙",
        &[LevelAst::Zero],
        &[vec!["真然"]],
    )
    .unwrap();
    match &exp_zero.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            assert_eq!(witness, "u0=0; 真然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected WitnessedDivergence with explicit u0=0, got {:?}", other),
    }

    // Case 3c: Explicit `compare_definitions_at_levels` with [1] (`Succ(Zero)`) works at Sort 1 / Type 1
    let exp_one = compare_definitions_at_levels(
        &session,
        "选左界",
        "选右界",
        &[LevelAst::Succ(Box::new(LevelAst::Zero))],
        &[vec!["然否", "真然", "假然"]],
    )
    .unwrap();
    match &exp_one.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, .. } => {
            assert_eq!(witness, "u0=1; 然否, 真然, 假然");
        }
        other => panic!("expected WitnessedDivergence with explicit u0=1, got {:?}", other),
    }

    // Case 3d: Explicit `compare_definitions_at_levels` rejects wrong length, free Param, and wrong-level sample
    let bad_len = compare_definitions_at_levels(&session, "虚阶甲", "虚阶乙", &[], &[vec!["真然"]])
        .unwrap_err();
    assert_eq!(bad_len.code, "E-GEN-CMP");
    let free_param = compare_definitions_at_levels(
        &session,
        "虚阶甲",
        "虚阶乙",
        &[LevelAst::Param(String::from("u"))],
        &[vec!["真然"]],
    )
    .unwrap_err();
    assert_eq!(free_param.code, "E-GEN-CMP");
    let wrong_lv_sample = compare_definitions_at_levels(
        &session,
        "选左型",
        "选右型",
        &[LevelAst::Succ(Box::new(LevelAst::Zero))],
        &[vec!["然否", "真然", "假然"]],
    )
    .unwrap_err();
    assert_eq!(wrong_lv_sample.code, "E-GEN-CMP");

    // Case 4: Ambiguous `max u v` constraint fails closed with E-GEN-CMP (Rule A1, never guesses!)
    let ambig_err = compare_definitions(
        &session,
        "混阶甲",
        "混阶乙",
        &[vec!["然否", "真然", "假然"]],
    )
    .unwrap_err();
    assert_eq!(ambig_err.code, "E-GEN-CMP");
    assert!(
        ambig_err.msg.contains("compare_definitions_at_levels"),
        "expected guidance to explicit levels, got: {}",
        ambig_err.msg
    );
    // Explicit levels resolve the ambiguous `max` cleanly
    let ambig_explicit = compare_definitions_at_levels(
        &session,
        "混阶甲",
        "混阶乙",
        &[LevelAst::Zero, LevelAst::Zero],
        &[vec!["然否", "真然", "假然"]],
    )
    .unwrap();
    match &ambig_explicit.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            assert_eq!(witness, "u0=0, u1=0; 然否, 真然, 假然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected WitnessedDivergence with explicit [0, 0], got {:?}", other),
    }

    // Case 5: Wrong-typed sample and mismatched `univ_a != univ_b` still return E-GEN-CMP
    let bad_arg = compare_definitions(
        &session,
        "选左型",
        "选右型",
        &[vec!["数", "真然", "1"]],
    )
    .unwrap_err();
    assert_eq!(bad_arg.code, "E-GEN-CMP");
    let bad_univ_cnt =
        compare_definitions(&session, "虚阶甲", "单阶然", &[vec!["真然"]]).unwrap_err();
    assert_eq!(bad_univ_cnt.code, "E-GEN-CMP");

    // Case 6: Cross-author `compare_independent_authors` with two poly defs sharing the same name
    let author_a = r#"
篇 G7-AUTH-A 「甲多态选」 「AuthorAPolyPick」。
定义 选|pick 设阶 u (A : Type u) (x : A) (y : A) : A := x。
"#;
    let author_b = r#"
篇 G7-AUTH-B 「乙多态选」 「AuthorBPolyPick」。
定义 选|pick 设阶 u (A : Type u) (x : A) (y : A) : A := y。
"#;
    let x_agree =
        compare_independent_authors(author_a, author_b, "选", "选", &[vec!["数", "1", "1"]], None)
            .unwrap();
    assert_eq!(
        x_agree.definition_comparison.verdict,
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: 1 }
    );
    let x_div = compare_independent_authors(
        author_a,
        author_b,
        "选",
        "选",
        &[vec!["然否", "真然", "假然"]],
        None,
    )
    .unwrap();
    match &x_div.definition_comparison.verdict {
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            assert_eq!(witness, "u0=0; 然否, 真然, 假然");
            assert_eq!(lhs_whnf, "真然");
            assert_eq!(rhs_whnf, "假然");
        }
        other => panic!("expected cross-author WitnessedDivergence, got {:?}", other),
    }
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

// ============================================================================
// Trial Stone 4: Takeover Audit Regressions (All 5 Bugs + New Capabilities)
// ============================================================================

#[test]
fn regression_unused_slots_refused_in_notation_mixfix_and_derived_rule() {
    // 1. Exact Codex repro: `推曰` declaring unused 4th param `d` MUST be rejected!
    let unused_rule_param = r#"
篇 REG-RULE-UNUSED 「推法漏参必拒」 「RuleUnusedParam」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
定读 + 左结合。
定读 + 先于 =。
律曰 加重排|add_re (a : 数) (b : 数) (c : 数) : (a + b) + c = (a + c) + b
  证以步：
    起 (a + b) + c
    = a + (b + c) 由 加结 a b c
    = a + (c + b) 由 (@ 同映 1 1) 数 数 (数加 a) (b + c) (c + b) (加换 b c)
    = (a + c) + b 由 (@ 同对 1) 数 ((a + c) + b) (a + (c + b)) (加结 a c b)
  止。
推曰 用重排 依 加重排 (a, b, c, d) := 加重排 〔a〕 〔b〕 〔c〕。
"#;
    let err = compile_document(unused_rule_param).unwrap_err();
    assert_eq!(err.code, "E-GEN-RULE");
    assert!(err.msg.contains("未使用"), "unexpected msg: {err}");

    // 2. `推曰` with param list and no `:=` expansion body MUST be rejected!
    let rule_params_no_body = r#"
篇 REG-RULE-NOBODY 「推法有参无体必拒」 「RuleParamsNoBody」。
推曰 空体推 依 加换 (a, b)。
"#;
    assert_eq!(compile_document(rule_params_no_body).unwrap_err().code, "E-GEN-RULE");

    // 3. `记法` declaring unused slot `b` MUST be rejected!
    let unused_infix_slot = r#"
篇 REG-NOTE-UNUSED 「记法漏槽必拒」 「NotationUnusedSlot」。
记法 中缀 〔a〕 ⊘ 〔b〕 := 〔a〕。
"#;
    let err_note = compile_document(unused_infix_slot).unwrap_err();
    assert_eq!(err_note.code, "E-GEN-NOTE");
    assert!(err_note.msg.contains("未使用"), "unexpected msg: {err_note}");

    // 4. `句曰` declaring unused slot `y` MUST be rejected!
    let unused_mixfix_slot = r#"
篇 REG-MIXFIX-UNUSED 「句式漏槽必拒」 「MixfixUnusedSlot」。
句曰 「取 〔x〕 忽略 〔y〕」 := 〔x〕。
"#;
    let err_mf = compile_document(unused_mixfix_slot).unwrap_err();
    assert_eq!(err_mf.code, "E-GEN-NOTE");
    assert!(err_mf.msg.contains("未使用"), "unexpected msg: {err_mf}");
}

#[test]
fn regression_single_step_eq_chain_checks_rhs() {
    // A single-step `步证` with a bogus `= 9` MUST be rejected by WenLiLaw!
    let bogus = r#"
篇 REG-EQCHAIN-BAD 「单步步证伪右式必拒」 「SingleStepEqChainBad」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
律曰 假步证|bad_step : 1 = 1
  证以步：
    起 1 = 9 由 (@ 同反 1) 数 1
  止。
"#;
    let err = compile_document(bogus).unwrap_err();
    assert_eq!(err.code, "E-GEN-KERNEL", "bogus single-step rhs MUST be rejected: {err}");

    // Valid single-step `步证` MUST still pass cleanly.
    let good = r#"
篇 REG-EQCHAIN-OK 「单步步证正例」 「SingleStepEqChainOk」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
律曰 真步证|good_step : 1 = 1
  证以步：
    起 1 = 1 由 (@ 同反 1) 数 1
  止。
"#;
    compile_document(good).expect("valid single-step EqChain must pass");
}

#[test]
fn regression_failed_compile_never_pollutes_session() {
    // Exact Codex repro: failing doc defines `＋` then references unbound ident.
    let mut session = GeneralSession::with_bootstrap().unwrap();
    let fail = "篇 TEST-A 「前」 「Prev」。记法 中缀 〔a〕 ＋ 〔b〕 := 数加 〔a〕 〔b〕。定义 试|try_unknown (x : 数) : 数 := 从未定义过的项。";
    let tail = "篇 TEST-B 「后」 「Post」。定义 试二|try_post (x : 数) : 数 := x ＋ 2。";

    assert_eq!(session.compile(fail).unwrap_err().code, "E-GEN-UNBOUND");
    assert!(session.notations().extra_symbols().is_empty(), "failed doc must roll back notations");
    assert!(session.chapters().is_empty(), "failed doc must not seal any chapter");
    let err_after = session.compile(tail).unwrap_err();
    assert_eq!(err_after.code, "E-GEN-SYNTAX", "rolled-back session must reject leaked `＋`: {err_after}");

    // Multi-chapter rollback: ch1 succeeds & seals, ch2 fails -> ch1 MUST also roll back!
    let mut sess2 = GeneralSession::with_bootstrap().unwrap();
    let multi_fail = r#"
篇 MC-A 「先成」 「FirstOk」。
定义 仅前篇|only_ch1 : 数 := 42。
续篇 MC-B 「后败」 「SecondFail」。
定义 坏|bad_ch2 : 数 := 不存在。
"#;
    assert_eq!(sess2.compile(multi_fail).unwrap_err().code, "E-GEN-UNBOUND");
    assert!(sess2.chapters().is_empty(), "multi-chapter failure must roll back ch1 as well");
    let use_ch1 = "篇 MC-C 「查漏」 「LeakCheck」。定义 试|try_leak : 数 := 仅前篇。";
    assert_eq!(sess2.compile(use_ch1).unwrap_err().code, "E-GEN-UNBOUND");
}

#[test]
fn regression_match_real_recursor_lowering_in_sem() {
    // `Shown` recursive defs using `析` must lower via real `Tm::Rec` (not Fix/Sort(0) placeholders),
    // enabling nested matches and `省型`/`省阶` inference across them!
    let doc = r#"
篇 REG-MATCH-REC 「析真归约」 「RealMatchRecursor」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 减一|my_pred (n : 数) : 数 :=
  析 n 归 (λ (_ : 数) => 数) {
    | 数零 () => 0
    | 数继 (k _ih) => k
  }。
定义 减二|my_pred2 (n : 数) : 数 :=
  析 (减一 n) 归 (λ (_ : 数) => 数) {
    | 数零 () => 0
    | 数继 (k _ih) => k
  }。
律曰 减二核|pred2_check : 减二 5 = 3 证 := (@ 同反 1) 数 3。
律曰 嵌套析核|nested_check : (析 (减一 3) 归 (λ (_ : 数) => 数) { | 数零 () => 9 | 数继 (k _ih) => k }) = 1
  证 := (@ 同反 1) 数 1。
"#;
    let bundle = compile_document(doc).expect("real recursor lowering must handle Shown Match defs & nested Match");
    assert!(bundle.chapters[0].dual_edition_verified);
}

#[test]
fn regression_g7_independent_authors_same_name_poly_and_prop_equiv() {
    // 1. Two genuinely independent documents BOTH defining `定义 倍|dbl ...`!
    let author_a = r#"
篇 AUTH-A 「甲稿倍」 「AuthorADbl」。
定义 倍|dbl (n : 数) : 数 := 数加 n n。
"#;
    let author_b = r#"
篇 AUTH-B 「乙稿倍」 「AuthorBDbl」。
定义 倍|dbl (n : 数) : 数 :=
  析 n 归 (λ (_ : 数) => 数) {
    | 数零 () => 0
    | 数继 (k _ih) =>
      析 k 归 (λ (_ : 数) => 数) {
        | 数零 () => 0
        | 数继 (m _ih2) => 数加 (数继 (数继 m)) (数继 (数继 m))
      }
  }。
"#;
    // 0 samples -> MUST report `Unresolved`, NOT `AgreedOnSamplesOnly { tested_count: 0 }`!
    let zero_samples = compare_independent_authors(author_a, author_b, "倍", "倍", &[], None).unwrap();
    assert!(
        matches!(zero_samples.definition_comparison.verdict, EquivalenceVerdict::Unresolved { .. }),
        "0 samples must yield Unresolved, got {:?}",
        zero_samples.definition_comparison.verdict
    );

    // Samples 0 and 2 -> AgreedOnSamplesOnly { tested_count: 2 }
    let two_samples =
        compare_independent_authors(author_a, author_b, "倍", "倍", &[vec!["0"], vec!["2"]], None).unwrap();
    assert_eq!(
        two_samples.definition_comparison.verdict,
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: 2 }
    );

    // Adding sample 1 -> WitnessedDivergence!
    let div = compare_independent_authors(
        author_a,
        author_b,
        "倍",
        "倍",
        &[vec!["0"], vec!["2"], vec!["1"]],
        None,
    )
    .unwrap();
    assert!(matches!(
        div.definition_comparison.verdict,
        EquivalenceVerdict::WitnessedDivergence { ref witness, .. } if witness == "1"
    ));

    // 2. Universe-polymorphic functions compared across two independent authors!
    let poly_a = r#"
篇 POLY-A 「甲恒」 「PolyA」。
定义 恒|my_id 设阶 u (T : Type u) (x : T) : T := x。
"#;
    let poly_b = r#"
篇 POLY-B 「乙恒」 「PolyB」。
定义 恒|my_id 设阶 u (T : Type u) (x : T) : T := (y : T) ↦ y x。
"#;
    // Simpler beta-equivalent definition for poly_b:
    let poly_b_clean = r#"
篇 POLY-B 「乙恒」 「PolyB」。
定义 恒|my_id 设阶 u (T : Type u) (x : T) : T := ((y : T) ↦ y) x。
"#;
    let _ = poly_b;
    let poly_cmp =
        compare_independent_authors(poly_a, poly_b_clean, "恒", "恒", &[], None).unwrap();
    assert_eq!(
        poly_cmp.definition_comparison.verdict,
        EquivalenceVerdict::DefinitionallyEquivalent
    );

    // 3. Propositional equivalence (`加零` vs `恒数`, NOT `Eq.refl`, proved via `加零右`!)
    let prop_a = r#"
篇 PROP-A 「加零」 「AddZero」。
定义 加零|f (n : 数) : 数 := 数加 n 0。
"#;
    let prop_b = r#"
篇 PROP-B 「恒数」 「NatId」。
定义 加零|f (n : 数) : 数 := n。
"#;
    let bridge = r#"
篇 BRIDGE 「证相等」 「BridgeProof」。
律曰 同证|same_pf (n : 数) : (@ 同 1) 数 (甲__加零 n) (乙__加零 n) 证 := 加零右 n。
"#;
    let prop_cmp =
        compare_independent_authors(prop_a, prop_b, "加零", "加零", &[], Some((bridge, "同证")))
            .unwrap();
    assert_eq!(
        prop_cmp.definition_comparison.verdict,
        EquivalenceVerdict::PropositionallyEquivalent { proof_theorem: String::from("同证") }
    );
    assert!(prop_cmp.definition_comparison.to_json().contains("\"subkind\":\"PropositionallyEquivalent\""));
}

#[test]
fn regression_g5_abstract_idempotent_fillback_and_turn13_concept_split() {
    // Part A: Universe-polymorphic fill-back + concrete list `clear_all` vs `drop_last`!
    // Part B: Turn-13 concept split: `填` splits into `追加` (append) vs `只填` (overwrite).
    //         `读首项` witnesses divergence (forces split), `读末项` does NOT split!
    let doc = r#"
篇 G5-T13 「真回填与词义分化」 「FillBackAndConceptSplit」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。

立型 列|Lst 归 列归|Lst.rec 设阶 u (α : Type u) : Type u
  | 构 空列|Lst.nil : (@ 列 u) α
  | 构 接列|Lst.cons (hd : α) (tl : (@ 列 u) α) : (@ 列 u) α。

// Universe-polymorphic original & generalized fill-back
定义 原清|orig_clr 设阶 u (α : Type u) (xs : (@ 列 u) α) : (@ 列 u) α := (@ 空列 u) α。
定义 泛末|gen_end 设阶 u (α : Type u) (end_op : (@ 列 u) α → (@ 列 u) α) (xs : (@ 列 u) α) : (@ 列 u) α := end_op xs。
回填核对 原清 依 泛末 ((@ 空列 0) 数) 于 (xs : (@ 列 0) 数) 名 泛清核。

// Note: concrete `clear_all` is idempotent, while `drop_last` distinguishes `[1,1,1,1]` from `[1]`!
定义 撤末|drop_last (xs : (@ 列 0) 数) : (@ 列 0) 数 :=
  析 xs 归 (λ (_ : (@ 列 0) 数) => (@ 列 0) 数) {
    | 空列 () => (@ 空列 0) 数
    | 接列 (h t _ih) =>
      析 t 归 (λ (_ : (@ 列 0) 数) => (@ 列 0) 数) {
        | 空列 () => (@ 空列 0) 数
        | 接列 (h2 t2 _ih2) => (@ 接列 0) 数 h ((@ 接列 0) 数 h2 t2)
      }
  }。
定义 四一|four_ones : (@ 列 0) 数 :=
  (@ 接列 0) 数 1 ((@ 接列 0) 数 1 ((@ 接列 0) 数 1 ((@ 接列 0) 数 1 ((@ 空列 0) 数))))。
定义 一一|one_one : (@ 列 0) 数 := (@ 接列 0) 数 1 ((@ 空列 0) 数)。
定义 清四一|clr_four : (@ 列 0) 数 := 恒清 四一。
定义 清一一|clr_one : (@ 列 0) 数 := 恒清 一一。
定义 撤四一|drop_four : (@ 列 0) 数 := 撤末 四一。
定义 撤一一|drop_one : (@ 列 0) 数 := 撤末 一一。

// Turn 13: refine `填` into `追加` (append) vs `只填` (overwrite)
定义 追加|append_item (x : 数) (xs : (@ 列 0) 数) : (@ 列 0) 数 := (@ 接列 0) 数 x xs。
定义 只填|overwrite_item (x : 数) (_xs : (@ 列 0) 数) : (@ 列 0) 数 := (@ 接列 0) 数 x ((@ 空列 0) 数)。

定义 首项|head_or_zero (xs : (@ 列 0) 数) : 数 :=
  析 xs 归 (λ (_ : (@ 列 0) 数) => 数) {
    | 空列 () => 0
    | 接列 (h _t _ih) => h
  }。
定义 末项|last_or_zero (xs : (@ 列 0) 数) : 数 :=
  析 xs 归 (λ (_ : (@ 列 0) 数) => 数) {
    | 空列 () => 0
    | 接列 (h t ih) =>
      析 t 归 (λ (_ : (@ 列 0) 数) => 数) {
        | 空列 () => h
        | 接列 (_h2 _t2 _ih2) => ih
      }
  }。

// After filling `西(1)` then `东(2)` (i.e. `op 2 (op 1 [])`):
//   - `读末项` (oldest item, bottom of stack) gives `1` for append vs `2` for overwrite -> DIVERGES!
//   - `读首项` (newest item, top of stack) gives `2` for BOTH -> AGREES!
定义 末_追加|obs_last_append (x : 数) (y : 数) : 数 := 末项 (追加 y (追加 x ((@ 空列 0) 数)))。
定义 末_只填|obs_last_overwrite (x : 数) (y : 数) : 数 := 末项 (只填 y (只填 x ((@ 空列 0) 数)))。
定义 首_追加|obs_head_append (x : 数) (y : 数) : 数 := 首项 (追加 y (追加 x ((@ 空列 0) 数)))。
定义 首_只填|obs_head_overwrite (x : 数) (y : 数) : 数 := 首项 (只填 y (只填 x ((@ 空列 0) 数)))。
"#;
    // Note: in `原清 依 泛末`, `泛末` takes `(α, end_op, xs)` — verify fill-back passes via explicit `回填核对` below!
    let doc_clean = doc.replace(
        "回填核对 原清 依 泛末 ((@ 空列 0) 数) 于 (xs : (@ 列 0) 数) 名 泛清核。",
        "定义 原清零|orig_clr0 (xs : (@ 列 0) 数) : (@ 列 0) 数 := (@ 空列 0) 数。\n\
         定义 泛末零|gen_end0 (end_op : (@ 列 0) 数 → (@ 列 0) 数) (xs : (@ 列 0) 数) : (@ 列 0) 数 := end_op xs。\n\
         定义 恒清|const_clr (_xs : (@ 列 0) 数) : (@ 列 0) 数 := (@ 空列 0) 数。\n\
         回填核对 原清零 依 泛末零 (恒清)。\n\
         // Universe-polymorphic fill-back:\n\
         定义 泛恒|poly_gen 设阶 u (α : Type u) (x : α) : α := ((y : α) ↦ y) x。\n\
         定义 原恒|poly_orig 设阶 u (α : Type u) (x : α) : α := x。\n\
         回填核对 原恒 依 泛恒 ()。"
    );

    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let bundle = sess.compile(&doc_clean).expect("G5 + Turn-13 doc must compile");
    assert_eq!(bundle.chapters[0].fill_backs.len(), 2);
    assert!(bundle.chapters[0].fill_backs.iter().all(|fb| fb.verified));

    // Verify `恒清` equates `四一` & `一一`, while `撤末` separates them (G5 end-action boundary)!
    let clr_cmp = compare_definitions(&sess, "清四一", "清一一", &[]).unwrap();
    assert_eq!(clr_cmp.verdict, EquivalenceVerdict::DefinitionallyEquivalent);
    let drop_cmp = compare_definitions(&sess, "撤四一", "撤一一", &[vec![]]).unwrap();
    assert!(
        matches!(drop_cmp.verdict, EquivalenceVerdict::WitnessedDivergence { .. }),
        "drop_last must separate [1,1,1,1] from [1], got {:?}",
        drop_cmp.verdict
    );

    // Check Turn-13 concept split using real WenLiLaw kernel!
    let report = analyze_concept_split(
        &sess,
        "追加",
        "只填",
        &[
            ("读首项", "首_追加", "首_只填", vec![]),
            ("读末项", "末_追加", "末_只填", vec![vec!["1", "2"]]),
        ],
    )
    .unwrap();
    assert!(report.forced_split, "读末项 must force splitting 追加 vs 只填");
    assert_eq!(report.observations[0].verdict, EquivalenceVerdict::DefinitionallyEquivalent);
    assert!(matches!(
        report.observations[1].verdict,
        EquivalenceVerdict::WitnessedDivergence { ref witness, .. } if witness == "1, 2"
    ));

    // Verify abstract smuggled double-step is rejected even under non-idempotent abstract `end_op`
    let bad_double = r#"
篇 G5-DOUBLE 「抽象双清必拒」 「AbstractDoubleStepRejected」。
立型 列|Lst 归 列归|Lst.rec 设阶 u (α : Type u) : Type u
  | 构 空|Lst.nil : (@ 列 u) α
  | 构 接|Lst.cons (hd : α) (tl : (@ 列 u) α) : (@ 列 u) α。
定义 原收|orig (end_op : (@ 列 0) 数 → (@ 列 0) 数) (xs : (@ 列 0) 数) : (@ 列 0) 数 := end_op xs。
定义 偷双|bad (end_op : (@ 列 0) 数 → (@ 列 0) 数) (xs : (@ 列 0) 数) : (@ 列 0) 数 := end_op (end_op xs)。
回填核对 原收 依 偷双 ()。
"#;
    assert_eq!(compile_document(bad_double).unwrap_err().code, "E-GEN-KERNEL");
}

#[test]
fn regression_readable_destructuring_finite_log_and_surface_printer() {
    let src = include_str!("../../../examples/general/finite_log_readable.gwen");
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let bundle = sess
        .compile(src)
        .expect("readable FiniteLog using `拆 ... 得` must compile and pass dual-edition");
    assert_eq!(bundle.chapters.len(), 1);
    let ch = &bundle.chapters[0];
    assert!(ch.dual_edition_verified);
    assert!(ch.canonical_en_wenz.contains("splitPassesBad"));
    assert!(ch.canonical_en_wenz.contains("splitRefutesExactCert"));

    let readable = render_chapter_readable(ch, sess.notations(), sess.prec())
        .expect("readable surface printer must succeed");
    assert!(readable.contains("定义 前缀分裂"));
    assert!(readable.contains("律曰 分裂纵险轨"));
    assert!(readable.contains("∃"));
    assert!(readable.contains("="));
    assert!(readable.contains("∧"));
    assert!(readable.contains("→"));
    assert!(!readable.contains("(出 律"), "readable print must NOT be raw S-expression .wenz");

    // The definitions this text imports are written out, with `∀`, in the library chapter.
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let bundle = sess.compile(include_str!("../../../library/split.gwen")).unwrap();
    let readable = render_chapter_readable(&bundle.chapters[0], sess.notations(), sess.prec()).unwrap();
    for part in ["定义 限裂", "定义 限不误警", "律曰 限裂则警有漏", "∀", "∃", "=", "∧", "→"] {
        assert!(readable.contains(part), "{part} missing from:\n{readable}");
    }
}

// ============================================================================
// Trial Stone 5: Transitive Posited Axiom Audit & Sem-Backed Eq Combinators
// ============================================================================

#[test]
fn regression_transitive_posited_axiom_refused_by_rule_and_prop_equiv() {
    // 1. Same-chapter transitive `Posited` via intermediate lemma refused by `推曰` (Case 1).
    let same_ch_rule = r#"
篇 POS-SC-RULE 「同篇传递公设拒推」 「SameChTransPositedRule」。
定义 甲|lhs (n : 数) : 数 := 数加 n 0。
定义 乙|rhs (n : 数) : 数 := n。
立据 假公设|fake_ax 壁 (验) : ∀ (n : 数), (@ 同 1) 数 (甲 n) (乙 n)。
律曰 中介律|mid_lem 壁 (验) (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 假公设 n。
律曰 顶层律|top_lem 壁 (验) (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 中介律 n。
推曰 偷推 依 顶层律。
"#;
    let err = compile_document(same_ch_rule).unwrap_err();
    assert_eq!(err.code, "E-GEN-RULE-UNPROVED", "unexpected err: {err}");
    assert!(err.msg.contains("假公设"), "error must name root posited axiom: {err}");

    // 2. Same-chapter transitive `Posited` refused by `推曰` body smuggling an intermediate lemma.
    let same_ch_body_smuggle = r#"
篇 POS-SC-BODY 「同篇推体夹带传递公设」 「SameChBodySmugglePosited」。
立据 私设|secret_ax 壁 (验) : 理境。
律曰 包裹|wrap_ax 壁 (验) : 私设 证 := 私设。
推曰 坏体推 依 加换 (a, b) := 合立 ((@ 同 1) 数 (数加 〔a〕 〔b〕) (数加 〔b〕 〔a〕)) 私设 (加换 〔a〕 〔b〕) 包裹。
"#;
    let err_body = compile_document(same_ch_body_smuggle).unwrap_err();
    assert_eq!(err_body.code, "E-GEN-RULE-UNPROVED", "unexpected err: {err_body}");
    assert!(err_body.msg.contains("私设"), "error must name root posited axiom: {err_body}");

    // 3. Same-chapter direct & transitive `Posited` refused by `PropositionallyEquivalent`!
    let same_ch_cmp = r#"
篇 POS-SC-CMP 「同篇传递公设拒判等」 「SameChTransPositedCmp」。
定义 甲|lhs (n : 数) : 数 := 数加 n 0。
定义 乙|rhs (n : 数) : 数 := n。
立据 假公设|fake_ax 壁 (验) : ∀ (n : 数), (@ 同 1) 数 (甲 n) (乙 n)。
律曰 中介律|mid_lem 壁 (验) (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 假公设 n。
律曰 顶层律|top_lem 壁 (验) (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 中介律 n。
"#;
    let mut sess_sc = GeneralSession::with_bootstrap().unwrap();
    sess_sc.compile(same_ch_cmp).expect("chapter itself is valid under 验 wall");

    let err_direct_cmp =
        compare_definitions_with_proof(&sess_sc, "甲", "乙", Some("假公设"), &[]).unwrap_err();
    assert_eq!(err_direct_cmp.code, "E-GEN-CMP");
    assert!(err_direct_cmp.msg.contains("公设"), "unexpected err: {err_direct_cmp}");

    let err_trans_cmp =
        compare_definitions_with_proof(&sess_sc, "甲", "乙", Some("顶层律"), &[]).unwrap_err();
    assert_eq!(err_trans_cmp.code, "E-GEN-CMP");
    assert!(err_trans_cmp.msg.contains("假公设"), "error must name root posited axiom: {err_trans_cmp}");

    // 4. Cross-chapter transitive `Posited`: Ch.1 `立据` -> Ch.2 `中介律` -> Ch.3 `顶层律`.
    //    Refused by BOTH `推曰` (Case 2: committed store!) AND `PropositionallyEquivalent`!
    let ch1 = r#"
篇 POS-CC-1 「跨篇公设源」 「CrossChPosited1」。
定义 甲|lhs (n : 数) : 数 := 数加 n 0。
定义 乙|rhs (n : 数) : 数 := n。
立据 跨公设|cross_ax 壁 (验) : ∀ (n : 数), (@ 同 1) 数 (甲 n) (乙 n)。
"#;
    let ch2 = r#"
续篇 POS-CC-2 「跨篇中介律」 「CrossChPosited2」。
律曰 跨中介|cross_mid 壁 (验) (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 跨公设 n。
"#;
    let ch3 = r#"
续篇 POS-CC-3 「跨篇顶层律」 「CrossChPosited3」。
定义 跨标|cross_tag : 数 := 3。
律曰 跨顶层|cross_top 壁 (验) (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 跨中介 n。
"#;
    let mut sess_cc = GeneralSession::with_bootstrap().unwrap();
    sess_cc.compile(ch1).unwrap();
    sess_cc.compile(ch2).unwrap();
    sess_cc.compile(ch3).unwrap();

    // Cross-chapter `PropositionallyEquivalent` must refuse `跨顶层` and cite `跨公设`!
    let err_cc_cmp =
        compare_definitions_with_proof(&sess_cc, "甲", "乙", Some("跨顶层"), &[]).unwrap_err();
    assert_eq!(err_cc_cmp.code, "E-GEN-CMP");
    assert!(err_cc_cmp.msg.contains("跨公设"), "unexpected err: {err_cc_cmp}");

    // Cross-chapter `推曰` (Case 2: referencing committed store theorem `跨顶层`) must refuse!
    let ch4_rule = r#"
续篇 POS-CC-4 「跨篇拒推」 「CrossChPositedRule」。
推曰 跨偷推 依 跨顶层。
"#;
    let err_cc_rule = sess_cc.compile(ch4_rule).unwrap_err();
    assert_eq!(err_cc_rule.code, "E-GEN-RULE-UNPROVED");
    assert!(err_cc_rule.msg.contains("跨公设"), "unexpected err: {err_cc_rule}");

    // Honest control: a genuine axiom-free proof theorem `加零右` STILL passes both!
    let ch4_honest = r#"
续篇 POS-CC-OK 「真证可推可判」 「HonestProofAccepted」。
律曰 真顶层|honest_top (n : 数) : (@ 同 1) 数 (甲 n) (乙 n) 证 := 加零右 n。
推曰 真推 依 真顶层。
"#;
    sess_cc.compile(ch4_honest).expect("axiom-free proof theorem must pass 推曰");
    let ok_cmp = compare_definitions_with_proof(&sess_cc, "甲", "乙", Some("真顶层"), &[]).unwrap();
    assert_eq!(
        ok_cmp.verdict,
        EquivalenceVerdict::PropositionallyEquivalent {
            proof_theorem: String::from("真顶层"),
        }
    );
}

#[test]
fn regression_sem_equality_combinators_group_cancellation_and_poly_subst() {
    // Rewrites Trial Stone 2b (non-abelian group right-cancellation + residual readout)
    // AND universe-polymorphic `同延` / `同反` / `同对` / `同传` / `同映` cleanly using
    // `Sem`-backed equality helpers (ZERO manual `(@ 同映 1 1) S S ...` boilerplate!),
    // while keeping explicit `(@ 同映 1 1) ...` working side-by-side.
    let doc = r#"
篇 EQ-SUGAR-GRP 「省型等式算子与群右消」 「SemEqCombinatorsAndGroup」。

记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。

// 1. Abstract non-abelian group right-cancellation using `同映`, `同对`, `同传`, `同反`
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
      由 同映(add (add a c), hNegAdd b c)
    = add a (add c (add (neg c) (neg b)))
      由 hAssoc a c (add (neg c) (neg b))
    = add a (add (add c (neg c)) (neg b))
      由 同映(add a, 同对(hAssoc c (neg c) (neg b)))
    = add a (add zero (neg b))
      由 同映(add a, 同映(λ (z : S) => add z (neg b), hAddNeg c))
    = add a (neg b)
      由 同映(add a, hZeroAdd (neg b))
  止。

// 2. Direct proof using `同传` and `同反` and `同对` (plus explicit `(@ 同映 1 1)` coexistence!)
律曰 群左恒自返|group_conj_chain
  (S : Type 0) (add : S → S → S) (neg : S → S) (zero : S)
  (hAssoc : ∀ (a : S) (b : S) (c : S), add (add a b) c = add a (add b c))
  (hAddNeg : ∀ (a : S), add a (neg a) = zero)
  (hZeroAdd : ∀ (a : S), add zero a = a)
  (hNegAdd : ∀ (a : S) (b : S), neg (add a b) = add (neg b) (neg a))
  (x : S) (y : S) (z : S) (hxy : x = y) (hyz : y = z) :
  add (add z x) (neg (add x x)) = add z (neg x)
  证 :=
    同传(
      (@ 同映 1 1) S S (λ (w : S) => add (add w x) (neg (add x x))) z z (同反(z)),
      同传(
        同映(λ (w : S) => add (add z w) (neg (add x x)), 同传(hxy, hyz)),
        同传(
          同对(同映(λ (w : S) => add (add z w) (neg (add x x)), 同传(hxy, hyz))),
          群右消差 S add neg zero hAssoc hAddNeg hZeroAdd hNegAdd z x x
        )
      )
    )。

// 3. Universe-polymorphic `同延(P, h, pa)` across arbitrary `Q : Type v`!
律曰 多态同延核|poly_subst_check 设阶 v
  (Q : Type v) (P : Q → 理境) (a : Q) (b : Q) (h : a = b) (pa : P a) : P b
  证 := 同延(P, h, pa)。

// 4. Residual readout theorem rewritten cleanly with `同映` + derived rule `推`
推曰 消右残差 依 群右消差。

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
      由 同映(λ (z : S) => add z (neg (R y)), hRes x)
    = add (add x (F (C x))) (neg (add y (F (C y))))
      由 同映(λ (z : S) => add (add x (F (C x))) (neg z), hRes y)
    = add (add x (F (C y))) (neg (add y (F (C y))))
      由 同映(λ (o : O) => add (add x (F o)) (neg (add y (F (C y)))), hxy)
    = add x (neg y)
      由 推 消右残差(S, add, neg, zero, hAssoc, hAddNeg, hZeroAdd, hNegAdd, x, y, F (C y))
  止。
"#;
    let bundle = compile_document(doc)
        .expect("Sem-backed equality combinators must compile and pass WenLiLaw + dual-edition");
    assert_eq!(bundle.chapters.len(), 1);
    let ch = &bundle.chapters[0];
    assert!(ch.dual_edition_verified, "dual ZH/EN reload must be bit-identical");
    assert!(ch.canonical_en_wenz.contains("eq_congr_arg"));
    assert!(ch.canonical_en_wenz.contains("eq_symm"));
    assert!(ch.canonical_en_wenz.contains("eq_trans"));
    assert!(ch.canonical_en_wenz.contains("eq_subst"));
    assert!(ch.canonical_en_wenz.contains("Eq.refl"));

    // Negative checks: non-equality proof passed to `同对`, dependent fn passed to `同映`.
    let bad_symm = r#"
篇 EQ-SUGAR-BAD1 「同对非等式必拒」 「EqSymmBadArg」。
律曰 假对|bad_symm : 数 证 := 同对(0)。
"#;
    assert_eq!(compile_document(bad_symm).unwrap_err().code, "E-GEN-EQSUGAR");

    let bad_dep_congr = r#"
篇 EQ-SUGAR-BAD2 「同映拒依赖函数」 「EqCongrDepRejected」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
律曰 假映|bad_congr (A : Type 0) (B : A → Type 0) (f : ∀ (x : A), B x) (a : A) (b : A) (h : a = b) : 理境
  证 := 同映(f, h)。
"#;
    assert_eq!(compile_document(bad_dep_congr).unwrap_err().code, "E-GEN-EQSUGAR");
}

#[test]
fn regression_meta_corpus_gwen_files_pure_li_and_dual_edition() {
    let cases = [
        (
            "group_dynamics_bridge.gwen",
            1,
            include_str!("../../../examples/general/group_dynamics_bridge.gwen"),
        ),
        (
            "transform_information_laws.gwen",
            1,
            include_str!("../../../examples/general/transform_information_laws.gwen"),
        ),
        (
            "stratified_meta_level1.gwen",
            1,
            include_str!("../../../examples/general/stratified_meta_level1.gwen"),
        ),
        (
            "stratified_l0_binders_meta.gwen",
            1,
            include_str!("../../../examples/general/stratified_l0_binders_meta.gwen"),
        ),
        (
            "open_carrier_and_monoid.gwen",
            1,
            include_str!("../../../examples/general/open_carrier_and_monoid.gwen"),
        ),
        (
            "xing_dependent_and_noether_laws.gwen",
            1,
            include_str!("../../../examples/general/xing_dependent_and_noether_laws.gwen"),
        ),
        (
            "canon/01_kernel_canon.gwen",
            9,
            include_str!("../../../examples/general/canon/01_kernel_canon.gwen"),
        ),
        (
            "canon/02_dissipation_canon.gwen",
            1,
            include_str!("../../../examples/general/canon/02_dissipation_canon.gwen"),
        ),
        (
            "canon/03_structure_canon.gwen",
            1,
            include_str!("../../../examples/general/canon/03_structure_canon.gwen"),
        ),
        (
            "canon/04_communication_canon.gwen",
            1,
            include_str!("../../../examples/general/canon/04_communication_canon.gwen"),
        ),
        (
            "canon/05_alignment_canon.gwen",
            1,
            include_str!("../../../examples/general/canon/05_alignment_canon.gwen"),
        ),
        (
            "canon/06_shengsheng_boundary.gwen",
            1,
            include_str!("../../../examples/general/canon/06_shengsheng_boundary.gwen"),
        ),
        (
            "canon/07_core_alignment_spine.gwen",
            4,
            include_str!("../../../examples/general/canon/07_core_alignment_spine.gwen"),
        ),
        (
            "canon/08_dynamic_meta_bridges.gwen",
            4,
            include_str!("../../../examples/general/canon/08_dynamic_meta_bridges.gwen"),
        ),
        (
            "canon/09_encounter_sediment.gwen",
            4,
            include_str!("../../../examples/general/canon/09_encounter_sediment.gwen"),
        ),
        (
            "ideal_wen_prelude.gwen",
            1,
            include_str!("../../../examples/general/ideal_wen_prelude.gwen"),
        ),
        (
            "ideal_wen_scale_drift.gwen",
            1,
            include_str!("../../../examples/general/ideal_wen_scale_drift.gwen"),
        ),
        (
            "shi_intervention.gwen",
            1,
            include_str!("../../../examples/general/shi_intervention.gwen"),
        ),
    ];

    for (name, expected_chapters, src) in cases {
        let mut sess = GeneralSession::with_bootstrap().unwrap();
        let bundle = sess
            .compile(src)
            .unwrap_or_else(|e| panic!("{name} failed to compile: {e:?}"));
        assert_eq!(
            bundle.chapters.len(),
            expected_chapters,
            "{name} should produce {expected_chapters} chapter(s)"
        );
        for ch in &bundle.chapters {
            assert!(
                ch.dual_edition_verified,
                "{name} chapter {} must pass dual-edition ZH/EN bit-identity",
                ch.id
            );
            assert_eq!(
                ch.wall_bits, 0,
                "{name} chapter {} must be pure Li wall (wall_bits == 0), got {}",
                ch.id, ch.wall_bits
            );
        }
    }
}

#[test]
fn canon_09_encounter_sediment_all_chapters_pure_li_and_dual_edition() {
    let src = include_str!("../../../examples/general/canon/09_encounter_sediment.gwen");
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let bundle = sess
        .compile(src)
        .unwrap_or_else(|e| panic!("canon/09_encounter_sediment.gwen failed to compile: {e:?}"));
    let expected_ids = [
        "DAO-ENCOUNTER-SEDIMENT-A",
        "DAO-ENCOUNTER-SEDIMENT-B",
        "DAO-ENCOUNTER-SEDIMENT-C",
        "DAO-ENCOUNTER-SEDIMENT-D",
    ];
    assert_eq!(bundle.chapters.len(), expected_ids.len());
    for (ch, expected_id) in bundle.chapters.iter().zip(expected_ids.iter()) {
        assert_eq!(ch.id, *expected_id);
        assert!(
            ch.dual_edition_verified,
            "{} must pass dual-edition ZH/EN bit-identity",
            ch.id
        );
        assert_eq!(
            ch.wall_bits, 0,
            "{} must be pure Li wall (wall_bits == 0), got {}",
            ch.id, ch.wall_bits
        );
        println!(
            "CANON09 {} wall_bits={} dual={} face={} root={}",
            ch.id, ch.wall_bits, ch.dual_edition_verified, ch.face_hex, ch.root_hex
        );
    }
}

// ============================================================================
// 句式之内的歧义：不得悄悄选一种读法
// ============================================================================

const NESTED_FORMS: &str = r#"
篇 NF 「句式相套」 「NestedForms」。
句曰 「倍 〔a〕」 := 数乘 2 〔a〕。
句曰 「〔a〕 并 〔b〕」 := 数加 〔a〕 〔b〕。
句曰 「〔a〕 添一」 := 数继 〔a〕。
句曰 「若 〔a〕 则 〔b〕」 := 数加 〔b〕 (数乘 3 〔a〕)。
句曰 「若 〔a〕 则 〔b〕 否则 〔c〕」 := 数加 〔a〕 (数加 (数乘 3 〔b〕) (数乘 4 〔c〕))。
定义 原样|same (n : 数) : 数 := n。
"#;

fn nested_forms_session() -> GeneralSession {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    sess.compile(NESTED_FORMS).expect("the patterns alone are fine");
    sess
}

#[test]
fn nested_pattern_ambiguity_is_refused_not_resolved() {
    // `倍 倍 余 并 补` can be 倍(倍(余 并 补)), 倍((倍 余) 并 补) or (倍 倍 余) 并 补.
    // It used to compile as the last of these, because an ambiguity inside the blank of
    // `倍 〔a〕` was taken to mean that `倍 〔a〕` did not match at all.
    let ask = |body: &str| {
        nested_forms_session().compile(&format!(
            "续篇 NF2 「一问」 「Ask」。\n定义 甲|jia (余 : 数) (补 : 数) : 数 := {body}。\n"
        ))
    };
    assert_eq!(ask("倍 余 并 补").unwrap_err().code, "E-GEN-AMBIGUOUS");
    assert_eq!(ask("倍 倍 余 并 补").unwrap_err().code, "E-GEN-AMBIGUOUS");
    // Parentheses still settle it, each way.
    for body in ["倍 (倍 (余 并 补))", "倍 ((倍 余) 并 补)", "(倍 (倍 余)) 并 补"] {
        ask(body).unwrap_or_else(|e| panic!("{body}: {e:?}"));
    }

    // The same fault with patterns in English words.
    let en = r#"
篇 NFE 「英文句式」 「NestedEnglish」。
句曰 「double 〔a〕」 := 数乘 2 〔a〕。
句曰 「〔a〕 plus 〔b〕」 := 数加 〔a〕 〔b〕。
定义 甲|jia (l : 数) (a : 数) : 数 := double double l plus a。
"#;
    assert_eq!(compile_document(en).unwrap_err().code, "E-GEN-AMBIGUOUS");
}

#[test]
fn pattern_against_ambiguous_plain_reading() {
    let doc = |pattern: &str, body: &str| {
        compile_document(&format!(
            r#"
篇 NP 「句式与算式」 「PatternOrPlain」。
记法 中缀 〔a〕 ⊕ 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 ⊗ 〔b〕 := 数乘 〔a〕 〔b〕。
句曰 「{pattern}」 := 数加 〔a〕 〔b〕。
定义 甲|jia (x : 数) (y : 数) (z : 数) : 数 := {body}。
"#
        ))
    };
    // Every word of this pattern already means something, and the plain reading does not
    // settle ⊕ against ⊗. Refuse; do not let the pattern win by default.
    assert_eq!(doc("数继 〔a〕 ⊗ 〔b〕", "数继 x ⊕ y ⊗ z").unwrap_err().code, "E-GEN-AMBIGUOUS");
    // Here the plain reading is ambiguous only if 合 and 与 are taken for names, which they
    // are not. The pattern, closed by 终, is the one reading.
    doc("合 〔a〕 与 〔b〕 终", "合 x ⊕ y 与 y ⊗ z 终").expect("one reading");
}

#[test]
fn pattern_words_are_not_names() {
    // One reading: 否则 belongs to the longer pattern. Read as a name inside the blank of
    // the shorter one, it would seem to leave ⊕ and ⊗ in one unordered chain.
    let shared = r#"
篇 PW1 「同头句式」 「SharedWords」。
记法 中缀 〔a〕 ⊕ 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 ⊗ 〔b〕 := 数乘 〔a〕 〔b〕。
句曰 「若 〔a〕 则 〔b〕」 := 数加 〔a〕 〔b〕。
句曰 「若 〔a〕 则 〔b〕 否则 〔c〕 终」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。
定义 甲|jia (x : 数) (y : 数) (z : 数) : 数 := 若 x 则 x ⊕ y 否则 y ⊗ z 终。
"#;
    compile_document(shared).unwrap_or_else(|e| panic!("one reading: {e:?}"));

    // A variable named like a pattern word: `倍 x` would be both the pattern and the
    // variable applied to x, and the pattern used to win.
    let variable = r#"
篇 PW2 「变量同名」 「VariableNamedAsPattern」。
句曰 「倍 〔a〕」 := 数乘 2 〔a〕。
定义 甲|jia (倍 : 数 → 数) (x : 数) : 数 := 倍 x。
"#;
    assert_eq!(compile_document(variable).unwrap_err().code, "E-GEN-PATTERN-WORD");
    // A declared word is a name, so there are two readings.
    let declared = r#"
篇 PW3 「词与句式同名」 「WordNamedAsPattern」。
定义 倍|bei (n : 数) : 数 := 数继 n。
句曰 「倍 〔a〕」 := 数乘 2 〔a〕。
定义 甲|jia (x : 数) : 数 := 倍 x。
"#;
    assert_eq!(compile_document(declared).unwrap_err().code, "E-GEN-AMBIGUOUS");
}

#[test]
fn pattern_cuts_are_judged_by_what_can_be_read() {
    let doc = |patterns: &str, body: &str| {
        compile_document(&format!(
            "篇 PC 「切分」 「PatternCuts」。\n\
             记法 中缀 〔a〕 ⊕ 〔b〕 := 数加 〔a〕 〔b〕。\n\
             记法 中缀 〔a〕 ⊗ 〔b〕 := 数乘 〔a〕 〔b〕。\n{patterns}\
             定义 甲|jia (x : 数) (y : 数) (z : 数) (w : 数) : 数 := {body}。\n"
        ))
    };
    // Cut at 合, the left part has two readings but the right part, `z 终`, has none.
    doc(
        "句曰 「倍 〔a〕」 := 数乘 2 〔a〕。\n句曰 「〔a〕 并 〔b〕」 := 数加 〔a〕 〔b〕。\n\
         句曰 「〔a〕 合 〔b〕」 := 数加 〔b〕 〔a〕。\n\
         句曰 「倍 〔a〕 并 〔b〕 合 〔c〕 终」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。\n",
        "倍 x 并 y 合 z 终",
    )
    .expect("one reading");
    // The plain chain stops at the comma, so its missing order does not matter.
    doc("句曰 「数继 〔a〕 ⊗ 〔b〕， 〔c〕」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。\n", "数继 x ⊕ y ⊗ z， w")
        .expect("one reading");
    // Long sentences are read in reasonable time whether or not they have a reading.
    let chain = "句曰 「倍 〔a〕」 := 数乘 2 〔a〕。\n句曰 「〔a〕 并 〔b〕」 := 数加 〔a〕 〔b〕。\n";
    assert!(doc(chain, &format!("x ⊕ 倍 y{}", " 并 z".repeat(30))).is_err());
    let if_else = "句曰 「若 〔a〕 则 〔b〕 否则 〔c〕」 := 数加 〔a〕 (数加 〔b〕 〔c〕)。\n";
    doc(if_else, &format!("{}w", "若 x 则 y 否则 ".repeat(12))).expect("one reading");
}

#[test]
fn a_type_may_be_named_by_a_pattern_word() {
    let doc = r#"
篇 TW 「型与句式同名」 「TypeNamedByPatternWord」。
句曰 「树 〔a〕」 := 数继 〔a〕。
立型 树|tree : 型 | 叶|leaf : 树 | 枝|br (l : 树) (r : 树) : 树。
"#;
    compile_document(doc).unwrap_or_else(|e| panic!("{e:?}"));
}

/// Every way to build a sentence with `ops` of the patterns of `NESTED_FORMS` (the two
/// 若 patterns only if `with_if`), as (sentence without parentheses, the same meaning spelled
/// out without patterns, number of names used). The parser is not used here. Only patterns;
/// for operators and `→` beside one, see `a_pattern_beside_an_operator_is_refused`.
fn every_nested_sentence(ops: usize, with_if: bool, first: usize) -> Vec<(String, String, usize)> {
    if ops == 0 {
        let name = ["甲", "乙", "丙", "丁", "戊"][first];
        return vec![(name.to_string(), name.to_string(), first + 1)];
    }
    let part = |n: usize, at: usize| every_nested_sentence(n, with_if, at);
    let mut out = Vec::new();
    for (s, m, next) in part(ops - 1, first) {
        out.push((format!("倍 {s}"), format!("(数乘 2 {m})"), next));
        out.push((format!("{s} 添一"), format!("(数继 {m})"), next));
    }
    for i in 0..ops {
        for (s1, m1, p1) in part(i, first) {
            for (s2, m2, p2) in part(ops - 1 - i, p1) {
                out.push((format!("{s1} 并 {s2}"), format!("(数加 {m1} {m2})"), p2));
                if with_if {
                    out.push((format!("若 {s1} 则 {s2}"), format!("(数加 {m2} (数乘 3 {m1}))"), p2));
                }
            }
            for j in 0..(if with_if { ops - i } else { 0 }) {
                for (s2, m2, p2) in part(j, p1) {
                    for (s3, m3, p3) in part(ops - 1 - i - j, p2) {
                        out.push((
                            format!("若 {s1} 则 {s2} 否则 {s3}"),
                            format!("(数加 {m1} (数加 (数乘 3 {m2}) (数乘 4 {m3})))"),
                            p3,
                        ));
                    }
                }
            }
        }
    }
    out
}

#[test]
fn nested_patterns_accepted_exactly_when_there_is_one_reading() {
    use std::collections::BTreeMap;
    let mut readings: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let sizes = [(1, true), (2, true), (3, false)];
    for (s, m, _) in sizes.iter().flat_map(|&(n, w)| every_nested_sentence(n, w, 0)) {
        readings.entry(s).or_default().push(m);
    }
    // Sentences built twice, with 若 allowed and without, are the same reading.
    readings.values_mut().for_each(|ms| {
        ms.sort();
        ms.dedup();
    });
    let define = |i: usize, body: &str| {
        format!("定义 义{i}|m{i} (甲 : 数) (乙 : 数) (丙 : 数) (丁 : 数) (戊 : 数) : 数 := {body}。\n")
    };
    let mut sess = nested_forms_session();
    let head = "续篇 ONE 「各有一读」 「OneReading」。\n";
    let (mut one, mut many) = (0, 0);
    let (mut as_sentences, mut spelled_out) = (String::from(head), String::from(head));
    for (i, (s, meanings)) in readings.iter().enumerate() {
        if let [meaning] = &meanings[..] {
            one += 1;
            as_sentences += &define(i, s);
            spelled_out += &define(i, meaning);
        } else {
            many += 1;
            let e = sess
                .compile(&format!("续篇 MANY 「多读」 「ManyReadings」。\n{}", define(i, s)))
                .err()
                .unwrap_or_else(|| panic!("`{s}` has {} readings", meanings.len()));
            assert_eq!(e.code, "E-GEN-AMBIGUOUS", "`{s}`: {e:?}");
        }
    }
    let accepted = sess.compile(&as_sentences).unwrap_or_else(|e| {
        let line = as_sentences.get(..e.pos).map_or(0, |s| s.matches('\n').count());
        panic!("one reading, yet refused: {:?}\n{e:?}", as_sentences.lines().nth(line))
    });
    let expected = nested_forms_session().compile(&spelled_out).unwrap();
    let (accepted, expected) = (accepted.chapters.last().unwrap(), expected.chapters.last().unwrap());
    assert_eq!(accepted.root, expected.root, "a sentence was misread");
    println!("{one} sentences with one reading, {many} with more");
    assert!(one >= 20 && many >= 20, "both kinds must be tried: {one} with one, {many} with more");
}

const BESIDE: &str = r#"
篇 BES 「句式旁有算符」 「PatternBesideOperator」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 中缀 〔a〕 ⊕ 〔b〕 := 数加 〔a〕 〔b〕。
记法 中缀 〔a〕 ⊗ 〔b〕 := 数乘 〔a〕 〔b〕。
记法 前缀 ~ 〔a〕 := 数乘 5 〔a〕。
记法 后缀 〔a〕 ! := 数继 〔a〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔a〕 - 〔b〕 := 数加 〔a〕 (数乘 7 〔b〕)。
记法 前缀 - 〔a〕 := 数乘 11 〔a〕。
定读 ⊗ 先于 ⊕。
定读 ⊗ 先于 -。
定读 ⊕ 左结合。
句曰 「倍 〔a〕」 := 数乘 2 〔a〕。
句曰 「〔a〕 又半」 := 数乘 3 〔a〕。
句曰 「自 〔a〕 至 〔b〕 止步」 := 数加 〔a〕 〔b〕。
句曰 「〔a〕 不及 〔b〕」 := 不逾 〔a〕 〔b〕。
句曰 「〔P〕 且 〔Q〕」 := 合 〔P〕 〔Q〕。
句曰 「若 〔P〕 则 〔Q〕」 := 〔P〕 → 〔Q〕。
定义 原样|same (n : 数) : 数 := n。
"#;

/// Chapters that each say one thing after `BESIDE`. (One session takes the same content only
/// once.)
struct Beside(GeneralSession, usize);

impl Beside {
    fn new() -> Self {
        let mut sess = GeneralSession::with_bootstrap().unwrap();
        sess.compile(BESIDE).expect("the patterns alone are fine");
        Self(sess, 0)
    }

    /// Compile `body` as a number (or, if `prop`, a proposition) and give its identity.
    fn say(&mut self, prop: bool, body: &str) -> Result<String, daoli_wen_skin::classical::general::GeneralError> {
        self.1 += 1;
        let (n, sort) = (self.1, if prop { "理境" } else { "数" });
        let out = self.0.compile(&format!(
            "续篇 ASK{n} 「一问」 「Ask」。\n定义 甲{n}|jia{n} (P : 理境) (Q : 理境) (R : 理境) (f : 数 → 数) \
             (x : 数) (y : 数) (z : 数) : {sort} := {body}。\n"
        ))?;
        let asked = out.chapters.last().unwrap();
        assert_eq!(asked.id, format!("ASK{n}"));
        Ok(format!("{:?}", asked.root))
    }
}

#[test]
fn a_pattern_beside_an_operator_is_refused() {
    let mut wen = Beside::new();
    // Each sentence, and the two readings the message has to write out.
    let cases: [(bool, &str, &[&str]); 18] = [
        (false, "倍 x ⊕ y", &["倍 (x ⊕ y)", "(倍 x) ⊕ y"]),
        (false, "x ⊕ y 又半", &["(x ⊕ y) 又半", "x ⊕ (y 又半)"]),
        (false, "倍 x ⊗ y ⊕ z", &["倍 (x ⊗ y ⊕ z)", "(倍 x) ⊗ y ⊕ z"]),
        (false, "~ x 又半", &["(~ x) 又半", "~ (x 又半)"]),
        (false, "倍 x !", &["倍 (x !)", "(倍 x) !"]),
        (false, "倍 f x ⊕ y", &["倍 (f x ⊕ y)", "(倍 f x) ⊕ y"]),
        (false, "倍 (x ⊕ y) ⊕ z", &["倍 ((x ⊕ y) ⊕ z)", "(倍 (x ⊕ y)) ⊕ z"]),
        // A sign that is both prefix and infix, whatever 定读 says of it.
        (false, "倍 x ⊗ - y", &["倍 (x ⊗ - y)", "(倍 x) ⊗ - y"]),
        (true, "x ⊕ y 不及 y ⊕ z", &["(x ⊕ y) 不及 (y ⊕ z)", "x ⊕ (y 不及 (y ⊕ z))"]),
        (true, "P 且 Q → R", &["P 且 (Q → R)", "(P 且 Q) → R"]),
        (true, "P → Q 且 R", &["(P → Q) 且 R", "P → (Q 且 R)"]),
        (true, "若 P 则 Q → R", &["若 P 则 (Q → R)", "(若 P 则 Q) → R"]),
        (true, "¬ P 且 Q", &["(¬ P) 且 Q", "¬ (P 且 Q)"]),
        (true, "x = y 且 Q", &["(x = y) 且 Q", "x = (y 且 Q)"]),
        (true, "x 不及 y ⊕ z", &["x 不及 (y ⊕ z)", "(x 不及 y) ⊕ z"]),
        // ∀ reaches to the end of its own blank, not past 则.
        (true, "若 ∀ (n : 数), P 则 Q → R", &["若 (∀ (n : 数), P) 则 (Q → R)", "(若 (∀ (n : 数), P) 则 Q) → R"]),
        (true, "若 (h : P) → Q 则 Q → R", &["若 ((h : P) → Q) 则 (Q → R)", "(若 ((h : P) → Q) 则 Q) → R"]),
        // Inside a larger part, and inside parentheses, the same.
        (true, "(P 且 Q → R) → R", &["P 且 (Q → R)", "(P 且 Q) → R"]),
    ];
    for (prop, body, readings) in cases {
        let e = wen.say(prop, body).err().unwrap_or_else(|| panic!("`{body}` was accepted"));
        assert_eq!(e.code, "E-GEN-AMBIGUOUS", "`{body}`: {e:?}");
        for r in readings {
            assert!(e.msg.contains(&format!("「{r}」")), "`{body}` does not show `{r}`: {}", e.msg);
        }
        // Whoever copies a shown reading is not refused a second time for its form.
        for shown in e.msg.split_once('如').unwrap().1.split('「').skip(1).map(|s| s.split('」').next().unwrap()) {
            if let Err(again) = wen.say(prop, shown) {
                assert!(matches!(again.code, "E-GEN-KERNEL" | "E-GEN-TYPE" | "E-GEN-IMPLICIT"), "`{shown}`: {again:?}");
            }
        }
    }
    let mut wen = Beside::new();
    // With the parentheses of a reading that has a type, the sentence is accepted, and the
    // two readings of one sentence are not the same thing.
    for (prop, a, b) in [
        (false, "倍 (x ⊕ y)", "(倍 x) ⊕ y"),
        (false, "(x ⊕ y) 又半", "x ⊕ (y 又半)"),
        (false, "倍 (x !)", "(倍 x) !"),
        (true, "P 且 (Q → R)", "(P 且 Q) → R"),
        (true, "(¬ P) 且 Q", "¬ (P 且 Q)"),
    ] {
        let mut read = |s: &str| wen.say(prop, s).unwrap_or_else(|e| panic!("`{s}`: {e:?}"));
        assert_ne!(read(a), read(b), "`{a}` and `{b}`");
    }
}

#[test]
fn a_pattern_with_one_place_for_the_operator_is_accepted() {
    let (mut wen, mut plain) = (Beside::new(), Beside::new());
    for (prop, body, spelled) in [
        // Between two words of the pattern there is no other way to divide.
        (false, "自 x ⊕ y 至 z 止步", "数加 (数加 x y) z"),
        // After → the reading begins anew, so a pattern can stand there.
        (true, "P → 若 Q 则 R", "P → (Q → R)"),
        (true, "x = y → P → 若 Q 则 R", "x = y → P → (Q → R)"),
        // A pattern beside an operator, where the pattern is closed or stands last.
        (false, "x ⊕ 倍 y", "数加 x (数乘 2 y)"),
        (false, "自 x 至 y 止步 ⊗ z ⊕ x", "数加 (数乘 (数加 x y) z) x"),
        (false, "~ 倍 x", "数乘 5 (数乘 2 x)"),
        (true, "P 且 若 Q 则 R", "合 P (Q → R)"),
        // A form can stand right after an operator, and takes in the rest.
        (true, "¬ ∀ (n : 数), n = x", "非 (∀ (n : 数), n = x)"),
        // Arguments bind tightest, beside a pattern as beside an operator.
        (false, "倍 f x", "数乘 2 (f x)"),
        (true, "f x 不及 f y", "不逾 (f x) (f y)"),
        // ∀, λ and (x : A) → reach to the end.
        (true, "若 P 则 ∀ (n : 数), Q → R", "P → (∀ (n : 数), Q → R)"),
        (true, "P 且 (h : Q) → R → P", "合 P ((h : Q) → R → P)"),
        (true, "(x = y) 且 (y = z)", "合 (x = y) (y = z)"),
        (true, "P 且 (¬ R)", "合 P (非 R)"),
        (true, "P 且 ¬ Q", "合 P (非 Q)"),
    ] {
        let got = wen.say(prop, body);
        let got = got.unwrap_or_else(|e| panic!("`{body}`: {e:?}"));
        assert_eq!(got, plain.say(prop, spelled).unwrap(), "`{body}` was misread");
    }
}

#[test]
fn a_part_is_counted_past_the_commas_of_its_own_forms() {
    let (mut wen, mut plain) = (Beside::new(), Beside::new());
    // The `，` after `∀ (n : 数)` ends neither the argument nor what is counted.
    for body in [
        "非 (P → ∀ (n : 数), Q 且 R)",
        "合 (P → ∀ (n : 数), Q 且 R) P",
        "合(P → ∀ (n : 数), Q 且 R, P)",
        "置 w : 理境 := P → ∀ (n : 数), Q 且 R ; w",
        "非 (P 且 Q → ∀ (n : 数), R)",
    ] {
        assert_eq!(wen.say(true, body).unwrap_err().code, "E-GEN-AMBIGUOUS", "`{body}`");
    }
    for (prop, body, spelled) in [
        (true, "非 (P 且 ∀ (n : 数), Q)", "非 (合 P (∀ (n : 数), Q))"),
        (true, "合(若 P 则 ∀ (n : 数), Q, R)", "合 (P → (∀ (n : 数), Q)) R"),
        (true, "非 (¬ ∀ (n : 数), P)", "非 (非 (∀ (n : 数), P))"),
        // Groups of variables in brackets of several kinds.
        (true, "若 (n : 数) {m : 数} → Q 则 R", "((n : 数) {m : 数} → Q) → R"),
        (true, "P 且 (h : P) [m : 数] → Q", "合 P ((h : P) [m : 数] → Q)"),
        // Names after a group are variables up to the `，`, wherever the part might end.
        (true, "非 (∀ (n : 数) m, m = n)", "非 ((∀ (n : 数) (m : 数), m = n))"),
        (true, "合(∀ (n : 数) m, m = n, P)", "合 ((∀ (n : 数) (m : 数), m = n)) P"),
        (true, "非 (P → ∀ (n : 数) m, m = n)", "非 (P → (∀ (n : 数) (m : 数), m = n))"),
        // One thing in parentheses is an item, comma or not; two are a list of arguments.
        (false, "f (置 w : 数 := x, w) !", "f (数继 (置 w : 数 := x ; w))"),
        (false, "数加(x, y) !", "数继 (数加 x y)"),
    ] {
        let got = wen.say(prop, body).unwrap_or_else(|e| panic!("`{body}`: {e:?}"));
        assert_eq!(got, plain.say(prop, spelled).unwrap(), "`{body}` was misread");
    }
    let no_body = wen.say(true, "置 w : 理境 := ∀ (n : 数) P, w").unwrap_err();
    assert_eq!(no_body.code, "E-GEN-SYNTAX", "{no_body:?}");
    // `{q : 数}` holds variables; the branches of 析 come after it.
    let motive = |m: &str| {
        compile_document(&format!(
            "{BESIDE}定义 甲|jia (P : 理境) (Q : 理境) (x : 数) : (P → ∀ {{q : 数}}, Q) → P → ∀ {{q : 数}}, Q := \
             λ (r : P → ∀ {{q : 数}}, Q) => 析 x 归 λ (m : 数) => {m} {{ | 数零 => r | 数继(n, i) => i }}。\n"
        ))
        .unwrap_or_else(|e| panic!("`{m}`: {e:?}"))
    };
    let (open, closed) = (motive("若 P 则 ∀ {q : 数}, Q"), motive("(P → ∀ {q : 数}, Q)"));
    assert_eq!(open.chapters.last().unwrap().root, closed.chapters.last().unwrap().root);
    // A separator of an inner form does not hide a later place where the part may end.
    let comma = "句曰 「〔a〕 ， 〔b〕」 := 数加 〔a〕 (数乘 3 〔b〕)。\n";
    let value = "定义 甲|jia (x : 数) (y : 数) (z : 数) : 数 := 置 w : 数 := 置 v : 数 := x ; v ， y ， z。\n";
    assert_eq!(compile_document(&format!("{BESIDE}{comma}{value}")).unwrap_err().code, "E-GEN-AMBIGUOUS");
    let step = "定义 先取|xq (h : 1 = 1) (i : 1 = 1) : 1 = 1 := h。\n句曰 「〔a〕 得 〔b〕」 := 先取 〔a〕 〔b〕。\n\
                律曰 甲|jia : 1 = 1 证 := 起 1 = 1 由 换 (同反(1)) 得 (同反(1)) 止。\n";
    assert_eq!(compile_document(&format!("{BESIDE}{step}")).unwrap_err().code, "E-GEN-AMBIGUOUS");
}

#[test]
fn a_refusal_says_what_can_be_done() {
    let mut wen = Beside::new();
    for (body, says) in [
        ("自 x - y - z 至 x 止步", "定读 - 左结合"),
        ("自 x ⊕ y - z 至 x 止步", "定读 ⊕ 先于 -"),
    ] {
        let e = wen.say(false, body).unwrap_err();
        assert!(e.code == "E-GEN-AMBIGUOUS" && e.msg.contains(says), "`{body}`: {e:?}");
    }
    // No parentheses choose the pattern here, so the message must not ask for them.
    let word = "定义 倍|beib (n : 数) : 数 := n。\n定义 甲|jia (x : 数) : 数 := ";
    let e = compile_document(&format!("{BESIDE}{word}x ⊕ 倍 x。\n")).unwrap_err();
    assert!(e.msg.contains("「x ⊕ (倍) x」") && e.msg.contains("换一个词"), "{}", e.msg);
    compile_document(&format!("{BESIDE}{word}x ⊕ (倍) x。\n")).expect("the word alone is the name");
    // A name both readings have in common is not to blame, though some pattern has it too.
    let mo = "定义 末|mo : 数 := 1。\n句曰 「〔a〕 末 〔b〕」 := 数加 〔a〕 〔b〕。\n定义 甲|jia (x : 数) : 数 := 倍 x ⊕ 末。\n";
    let e = compile_document(&format!("{BESIDE}{mo}")).unwrap_err();
    assert!(e.msg.contains("括号") && !e.msg.contains("换一个词"), "{}", e.msg);
    // Of these two, only one can be written with parentheses.
    let signs = "句曰 「~ 〔a〕 ⊕ 〔b〕」 := 数乘 〔a〕 〔b〕。\n定义 甲|jia (x : 数) (y : 数) : 数 := ~ x ⊕ y。\n";
    let e = compile_document(&format!("{BESIDE}{signs}")).unwrap_err();
    assert!(e.msg.contains("「(~ x) ⊕ y」") && e.msg.contains("换一个词"), "{}", e.msg);
}

#[test]
fn deep_and_long_sentences_are_read_or_refused_in_time() {
    let mut wen = Beside::new();
    let wrap = |n: usize, a: &str, s: &str, b: &str| format!("{}{s}{}", a.repeat(n), b.repeat(n));
    wen.say(false, &wrap(55, "(", "倍 x", ")")).expect("brackets around a pattern");
    wen.say(false, &wrap(7, "自 数加(", "x", ", x) ⊕ y ⊕ z 至 x 止步")).expect("lists inside patterns");
    // A slip in the innermost bracket is reported as that.
    let e = wen.say(false, &wrap(28, "(", "x ⊕", ") 又半")).unwrap_err();
    assert_eq!(e.code, "E-GEN-SYNTAX", "{}", e.msg);
    for (prop, body) in [
        (true, wrap(3000, "若 P 则 ", "Q", "")),
        (false, wrap(300, "~ ", "倍 x", "")),
        (true, wrap(40, "(", &wrap(300, "若 P 则 ", "Q", ""), ")")),
    ] {
        assert_eq!(wen.say(prop, &body).unwrap_err().code, "E-GEN-DEPTH");
    }
}

#[test]
fn a_word_that_is_also_a_pattern_is_refused_beside_an_operator() {
    let doc = |more: &str, body: &str| {
        compile_document(&format!(
            "篇 WP 「词与句式」 「WordOrPattern」。\n记法 中缀 〔a〕 ⊕ 〔b〕 := 数加 〔a〕 〔b〕。\n\
             记法 前缀 ~ 〔a〕 := 数乘 5 〔a〕。\n{more}\
             定义 甲|jia (x : 数) (y : 数) : 数 := {body}。\n"
        ))
    };
    let both = "定义 倍|bei (n : 数) : 数 := 数继 n。\n句曰 「倍 〔a〕」 := 数乘 2 〔a〕。\n";
    for body in ["倍 y", "x ⊕ 倍 y", "~ 倍 y", "倍 y ⊕ x", "x ⊕ (x ⊕ 倍 y)"] {
        assert_eq!(doc(both, body).unwrap_err().code, "E-GEN-AMBIGUOUS", "`{body}`");
    }
    // The pattern may hold operators, as its own words or in a blank, or begin where the
    // blank of a longer one ends.
    let holds = "句曰 「~ 〔a〕 ⊕ 〔b〕」 := 数乘 〔a〕 〔b〕。\n";
    for body in ["~ x ⊕ y", "y ⊕ ~ x ⊕ y", "y ⊕ (y ⊕ ~ x ⊕ y)"] {
        assert_eq!(doc(&format!("定读 ⊕ 左结合。\n{holds}"), body).unwrap_err().code, "E-GEN-AMBIGUOUS", "`{body}`");
    }
    let around = "定读 ⊕ 左结合。\n定义 起头|qt (n : 数) : 数 := n。\n定义 收尾|sw : 数 := 0。\n句曰 「起头 〔a〕 收尾」 := 数继 〔a〕。\n";
    assert_eq!(doc(around, "x ⊕ 起头 y ⊕ 数继 收尾").unwrap_err().code, "E-GEN-AMBIGUOUS");
    let longer = "句曰 「倍 〔a〕」 := 数乘 2 〔a〕。\n句曰 「〔a〕 ⊕ 倍 〔b〕」 := 数乘 〔a〕 〔b〕。\n";
    let e = doc(longer, "x ⊕ 倍 y").unwrap_err();
    assert_eq!(e.code, "E-GEN-AMBIGUOUS");
    assert!(e.msg.contains("「x ⊕ (倍 y)」"), "{}", e.msg);
    let at_the_end = "定义 又半|half : 数 := 0。\n句曰 「〔a〕 又半」 := 数乘 3 〔a〕。\n";
    assert_eq!(doc(at_the_end, "数继 又半 ⊕ y").unwrap_err().code, "E-GEN-AMBIGUOUS");
}

#[test]
fn a_long_chain_beside_a_pattern_is_refused_for_the_right_reason() {
    let mut wen = Beside::new();
    let chain = vec!["x"; 80].join(" ⊕ ");
    for (prop, body) in [
        (false, format!("倍 {chain}")),
        (false, format!("{chain} 又半")),
        (true, format!("{chain} 不及 {chain}")),
    ] {
        let e = wen.say(prop, &body).unwrap_err();
        assert_eq!(e.code, "E-GEN-AMBIGUOUS", "{}", e.msg);
    }
}

/// The literal used to be expanded into one boxed node per unit before any check.
#[test]
fn a_universe_literal_beyond_the_cap_is_refused_before_it_is_built() {
    let doc = |n: u32| format!("篇 GEN-LEVEL-LIT 「阶」 「Level」。\n定义 高型|high : Sort {} := Sort {n}。\n", n + 1);
    compile_document(&doc(127)).expect("128 is within the cap");
    for n in [128, 1_000_000] {
        let err = compile_document(&doc(n)).unwrap_err();
        assert_eq!(err.code, "E-GEN-LEVEL", "{err:?}");
    }
}

#[test]
fn a_tree_built_without_a_parser_meets_the_same_cap_on_universe_literals() {
    use daoli_wen_li::WenLiLaw;
    use daoli_wen_skin::{
        elaborate_unit, BodyKind, DeclAst, DualName, LevelAst, SkinSideTable, Term, UnitAst,
    };
    use daoli_wen_ti::{Reach, Role, Store};

    let unit = |n: u32| UnitAst {
        id: "LEVEL-LIT".into(),
        zh_label: "阶".into(),
        en_label: "Level".into(),
        stratum: None,
        decls: vec![DeclAst {
            reach: Reach::Out,
            role: Role::Yong,
            body: BodyKind::Shown,
            name: DualName::new("高型", "high"),
            rec_name: None,
            univs: vec![],
            walls: vec![],
            params: vec![],
            ty: Term::Sort(LevelAst::Succ(Box::new(LevelAst::Lit(n)))),
            ctors: vec![],
            value: Some(Term::Sort(LevelAst::Lit(n))),
        }],
    };
    let store = Store::new(WenLiLaw);
    let table = SkinSideTable::new();
    assert!(elaborate_unit(store.view(), &table, &unit(128)).is_ok());
    let Err(err) = elaborate_unit(store.view(), &table, &unit(129)) else {
        panic!("129 is above the cap");
    };
    assert!(format!("{err:?}").contains("above the cap"), "{err:?}");
}

#[test]
fn a_level_one_above_the_largest_literal_prints_as_something_that_parses() {
    use daoli_wen_skin::classical::general::notation::NotationTable;
    use daoli_wen_skin::classical::general::precedence::PrecTable;
    use daoli_wen_skin::classical::general::printer::render_term_readable;
    use daoli_wen_skin::{LevelAst, Term};

    let show = |n| {
        let sort = Term::Sort(LevelAst::Succ(Box::new(LevelAst::Lit(n))));
        render_term_readable(&sort, &NotationTable::new(), &PrecTable::new())
    };
    assert_eq!(show(127), "界 128");
    assert_eq!(show(128), "界 (升 128)");
}

/// Two variables fit; the comparison with the second does not finish. That is not "one fits".
#[test]
fn a_context_search_that_ran_out_of_budget_does_not_choose() {
    let up = |n: u32| (0..n).fold(String::from("u"), |l, _| format!("(升 {l})"));
    let search = |k: u32, with_hole: bool| {
        let mut doc = String::from("篇 GEN-CTX-BUDGET 「省境之限」 「CtxBudget」。\n定义 甲0|A0 设阶 u : 界 (升 (升 u)) := 界 (升 u)。\n");
        for i in 1..=k {
            doc += &format!("定义 甲{i}|A{i} 设阶 u : 界 {} := (@ 甲{} (大 u (升 u)))。\n", up(i + 2), i - 1);
        }
        let want = format!("界 {}", up(k + 1));
        doc += &format!("定义 恒|keep 设阶 u (A : 界 u) (a : A) : A := a。\n");
        let said = format!("省境({want})");
        let said = if with_hole { format!("(@ 恒 {}) _ ({said})", up(k + 2)) } else { said };
        doc += &format!("定义 问|ask 设阶 u (x : (@ 甲{k} u)) (y : (@ 甲{k} u)) : {want} := {said}。\n");
        compile_document(&doc).map(|_| ()).unwrap_err()
    };
    for with_hole in [false, true] {
        let few = search(2, with_hole);
        assert_eq!(few.code, "E-GEN-AMBIGUOUS", "{few:?}");
        let many = search(18, with_hole);
        assert!(many.msg.contains("reduction step budget exhausted"), "{many:?}");
    }
}

/// The general twin of `exponential_let_in_a_constructor_field_hits_the_step_budget`. Twenty-one
/// doublings, so that code which does not count them still fits in memory.
#[test]
fn a_let_doubled_at_every_step_is_paid_for_while_comparing() {
    let mut said = String::from("置 a1 : 界 1 := 数 → 数; ");
    for i in 2..=21 {
        said += &format!("置 a{i} : 界 1 := a{0} → a{0}; ", i - 1);
    }
    let err = compile_document(&format!(
        "篇 GEN-LET-BUDGET 「置之限」 「LetBudget」。\n定义 问|ask (n : 数) : 数 := 省境({said}a21)。\n"
    ))
    .unwrap_err();
    assert!(err.msg.contains("reduction step budget exhausted"), "{err:?}");
}
