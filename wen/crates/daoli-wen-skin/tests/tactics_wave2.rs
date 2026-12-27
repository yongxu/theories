//! Wave 2 Lane B tests: zero-TCB sequential tactic block (`由证 { ... }` / `by { ... }`),
//! `归 x` induction motive omission, bounded `i128` Fourier-Motzkin / Farkas `算证`,
//! Rule A1 `假`/`assumption`, and `shift1` budget hygiene.

use daoli_wen_skin::classical::general::compile_document;

#[test]
fn by_block_composes_all_core_tactics_zh_and_en() {
    let src = r#"
篇 TACTIC-W2-CORE 「由证综合」 「ByBlockCore」。
引 通用记法。

律曰 入与假|intro_and_assumption (P Q : 理境) : P → Q → P
  证 := 由证 {
    入 hp, hq;
    假
  }。

律曰 入与反|intro_and_rfl (A : 型 零) : ∀ (x : A), x = x
  证 := by {
    intros x;
    rfl
  }。

律曰 入与即|intro_and_exact (P Q : 理境) (f : P → Q) : P → Q
  证 := 由证 {
    入 hp;
    即 f hp
  }。

律曰 简证续算证|simp_reduce_then_omega (a b c : 数) (h1 : a = b) (h2 : b ≤ c) : 数加 a 0 ≤ 数加 c 1
  证 := 由证 {
    简证 [h1, 加零右];
    算证
  }。

律曰 简证续反|simp_reduce_then_rfl (a b : 数) (h : a = b) : 数加 a 0 = b
  证 := by {
    simp [加零右];
    exact h
  }。

律曰 成合|ctor_and (P Q : 理境) : P → Q → (P ∧ Q)
  证 := 由证 {
    入 hp, hq;
    成 { 假; 假 }
  }。

律曰 成双当|ctor_iff (P : 理境) : P ↔ P
  证 := by {
    ctor { { intros hp; assumption }; { intros hp; assumption } }
  }。

律曰 成有|ctor_exists (a : 数) : ∃ (k : 数), a ≤ k
  证 := 由证 {
    成 { 即 数加 a 2; 算证 }
  }。

律曰 简证展续反|simp_unfold_then_exact (a : 数) : a = a
  证 := 由证 {
    简证 [] 展
  }。

律曰 归零左|ind_zero_add (m : 数) : 数加 0 m = m
  证 := 由证 {
    归 m {
      | 数零 () => 反
      | 数继 (k ih) => 简证 [ih]
    }
  }。

律曰 归然否双反|ind_bool_not_invol (b : 然否) : 然反 (然反 b) = b
  证 := by {
    induction b {
      | 真然 () => rfl
      | 假然 () => rfl
    }
  }。

律曰 归省略归纳假|ind_omitted_ih (m : 数) : 0 ≤ m
  证 := 由证 {
    归 m {
      | 数零 () => 算证
      | 数继 (k) => 算证
    }
  }。
"#;

    let bundle = compile_document(src).expect("by_block_composes_all_core_tactics_zh_and_en should compile");
    assert!(bundle.chapters[0].dual_edition_verified);
}

#[test]
fn dogfood_sub_antitone_right_exact_face_id_and_dual_edition() {
    let orig = r#"
篇 TACTIC-W2-SUBANTI 「减右反序」 「SubAntitoneRight」。
引 通用记法。

律曰 减差单调|canon_a_sub_le_self (w : 数) (y : 数) : 数减 w y ≤ w
  证 :=
    逾减移 w y w
      (同延(λ (t : 数) => w ≤ t, 加换 w y, 逾加右 w y))。

律曰 减右反序|canon_a_sub_antitone_right (d : 数) (a : 数) (b : 数) (h : a ≤ b) :
  数减 d b ≤ 数减 d a
  证 :=
    (@ 数归 0)
      (λ (x : 数) => ∀ (y : 数) (z : 数), x ≤ y → 数减 z y ≤ 数减 z x)
      (λ (y : 数) (z : 数) (_ : 0 ≤ y) => 减差单调 z y)
      (λ (x : 数) (ih : ∀ (y : 数) (z : 数), x ≤ y → 数减 z y ≤ 数减 z x)
         (y : 数) (z : 数) (hxy : 数继 x ≤ y) =>
        析 y 归 (λ (y0 : 数) => 数继 x ≤ y0 → 数减 z y0 ≤ 数减 z (数继 x)) {
          | 数零 () => λ (h0 : 数继 x ≤ 0) => 空消命 (数减 z 0 ≤ 数减 z (数继 x)) (继不逾零 x h0)
          | 数继 (y1 _ihy) => λ (hy : 数继 x ≤ 数继 y1) =>
            析 z 归 (λ (z0 : 数) => 数减 z0 (数继 y1) ≤ 数减 z0 (数继 x)) {
              | 数零 () =>
                同延(λ (t : 数) => t ≤ 数减 0 (数继 x), 同对(零减零 (数继 y1)), 零不逾 (数减 0 (数继 x)))
              | 数继 (z1 _ihz) =>
                二元迁 数 不逾 (数减 z1 y1) (数减 (数继 z1) (数继 y1)) (数减 z1 x) (数减 (数继 z1) (数继 x))
                  (同对(减继继 z1 y1)) (同对(减继继 z1 x)) (ih y1 z1 (去继保逾 x y1 hy))
            }
        } hxy)
      a b d h。
"#;

    let tactic = r#"
篇 TACTIC-W2-SUBANTI 「减右反序」 「SubAntitoneRight」。
引 通用记法。

律曰 减差单调|canon_a_sub_le_self (w : 数) (y : 数) : 数减 w y ≤ w
  证 := 逾减移 w y w 算证。

律曰 减右反序|canon_a_sub_antitone_right (d : 数) (a : 数) (b : 数) (h : a ≤ b) :
  数减 d b ≤ 数减 d a
  证 :=
    置 f : ∀ (y : 数) (z : 数), a ≤ y → 数减 z y ≤ 数减 z a 为
      由证 {
        归 a {
          | 数零 () => 入 y, z, _h0; 即 减差单调 z y
          | 数继 (x ih) =>
            入 y, z;
            归 y {
              | 数零 () => 入 h0; 算证
              | 数继 (y1 _ihy) =>
                入 hy;
                归 z {
                  | 数零 () => 简证 [零减零]; 算证
                  | 数继 (z1 _ihz) =>
                    简证 [减继继];
                    即 ih y1 z1 (去继保逾 x y1 hy)
                }
            }
        }
      };
    f b d h。
"#;

    let b_orig = compile_document(orig).expect("orig sub_antitone_right should compile");
    let b_tac = compile_document(tactic).expect("tactic sub_antitone_right should compile");
    assert!(b_orig.chapters[0].dual_edition_verified);
    assert!(b_tac.chapters[0].dual_edition_verified);
    assert_eq!(
        b_orig.chapters[0].face, b_tac.chapters[0].face,
        "proof-only 由证/归/算证 rewrite must preserve exact FaceId"
    );
}

#[test]
fn dogfood_twist_holonomy_induction_exact_face_id_and_dual_edition() {
    let orig = r#"
篇 TACTIC-W2-HOLONOMY 「扭全纯内归纳」 「TwistHolonomyStep」。
引 通用记法。

定义 累步|iter_step (stepFn : 数 → 数 → 数) (n : 数) (x0 : 数) : 数 :=
  (@ 数归 1) (λ (_ : 数) => 数) x0 (λ (j : 数) (acc : 数) => stepFn j acc) n。

律曰 沿步一致|force_along_steps
  (len : 数)
  (stepClaim : 数 → 数)
  (stepFn : 数 → 数 → 数)
  (g : 数 → 数)
  (hEdges : ∀ (i : 数), 严小 i len → g (stepClaim (数继 i)) = stepFn i (g (stepClaim i))) :
  ∀ (n : 数), 不逾 n len → g (stepClaim n) = 累步 stepFn n (g (stepClaim 0))
  证 :=
    (@ 数归 0)
      (λ (n : 数) => 不逾 n len → g (stepClaim n) = 累步 stepFn n (g (stepClaim 0)))
      (λ (_h0 : 不逾 0 len) => 同反(g (stepClaim 0)))
      (λ (j : 数)
         (ih : 不逾 j len → g (stepClaim j) = 累步 stepFn j (g (stepClaim 0)))
         (hSj : 严小 j len) =>
        置 hjLe : 不逾 j len 为 逾传 j (数继 j) len (逾继 j) hSj;
        同传(hEdges j hSj, 同映(stepFn j, ih hjLe)))。
"#;

    let tactic = r#"
篇 TACTIC-W2-HOLONOMY 「扭全纯内归纳」 「TwistHolonomyStep」。
引 通用记法。

定义 累步|iter_step (stepFn : 数 → 数 → 数) (n : 数) (x0 : 数) : 数 :=
  (@ 数归 1) (λ (_ : 数) => 数) x0 (λ (j : 数) (acc : 数) => stepFn j acc) n。

律曰 沿步一致|force_along_steps
  (len : 数)
  (stepClaim : 数 → 数)
  (stepFn : 数 → 数 → 数)
  (g : 数 → 数)
  (hEdges : ∀ (i : 数), 严小 i len → g (stepClaim (数继 i)) = stepFn i (g (stepClaim i))) :
  ∀ (n : 数), 不逾 n len → g (stepClaim n) = 累步 stepFn n (g (stepClaim 0))
  证 := 由证 {
    入 n;
    归 n {
      | 数零 () => 入 _h0; 反
      | 数继 (j ih) =>
        入 hSj;
        简证 [hEdges j hSj, ih (逾传 j (数继 j) len (逾继 j) hSj)]
    }
  }。
"#;

    let b_orig = compile_document(orig).expect("orig force_along_steps should compile");
    let b_tac = compile_document(tactic).expect("tactic force_along_steps should compile");
    assert!(b_orig.chapters[0].dual_edition_verified);
    assert!(b_tac.chapters[0].dual_edition_verified);
    assert_eq!(
        b_orig.chapters[0].face, b_tac.chapters[0].face,
        "proof-only 归/简证 rewrite of canon/03_structure_canon hForce must preserve exact FaceId"
    );
}

#[test]
fn omega_bounded_fm_inequalities_and_contradictions() {
    let src = r#"
篇 TACTIC-W2-FM 「算证FM」 「OmegaFM」。
引 通用记法。

律曰 传严小|fm_trans_lt (a b c : 数) (h1 : a ≤ b) (h2 : 数加 b 1 ≤ c) : a < c
  证 := 算证。

律曰 和逾矛|fm_sum_absurd (a b c : 数) (h1 : 数加 a b ≤ c) (h2 : 数加 c 1 ≤ 数加 a b) : 空
  证 := 算证。

律曰 二倍矛|fm_double_absurd (a b : 数) (h1 : 数乘 2 a ≤ b) (h2 : 数加 b 1 ≤ 数乘 2 a) : 空
  证 := 算证。

律曰 逾加逾|fm_add_le_add (a b c d : 数) (h1 : a ≤ b) (h2 : c ≤ d) : 数加 a c ≤ 数加 b d
  证 := 算证。

律曰 消二倍|fm_scale_cancel (a b : 数) (h : 数乘 2 a ≤ 数乘 2 b) : a ≤ b
  证 := omega。

律曰 夹二倍|fm_sandwich_two (a b c : 数) (h1 : 数乘 2 a ≤ b) (h2 : b ≤ 数乘 2 c) : a ≤ c
  证 := 算证。

律曰 非逾得小|fm_lt_of_not_le (a b : 数) (h : ¬ (a ≤ b)) : b < a
  证 := 算证。

律曰 小非逾例|fm_not_le_of_lt (a b : 数) (h : a < b) : ¬ (b ≤ a)
  证 := 算证。

律曰 小非等|fm_ne_of_lt (a b : 数) (h : 数加 a 1 ≤ b) : ¬ (a = b)
  证 := 算证。

律曰 显提示FM|fm_explicit_hints (a b c : 数) (h1 : a ≤ b) (h2 : 数加 b 1 ≤ c) : a < c
  证 := 算证 [h1, h2]。
"#;

    let bundle = compile_document(src).expect("omega_bounded_fm_inequalities_and_contradictions should compile");
    assert!(bundle.chapters[0].dual_edition_verified);
}

#[test]
fn tactic_wave2_negative_guards_and_non_regression() {
    // 1. Ambiguous `假` / `assumption` (Rule A1: >= 2 non-defEq matching hyps -> E-GEN-TACTIC-AMBIGUOUS).
    let amb = r#"
篇 TACTIC-W2-NEG1 「假歧义」 「AssumpAmbig」。
引 通用记法。

律曰 歧义例|ambig (P : 理境) (h1 : P) (h2 : P) : P
  证 := 由证 { 假 }。
"#;
    let err = compile_document(amb).expect_err("ambiguous assumption must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-AMBIGUOUS", "got: {err:?}");

    // 2. Missing `假` / `assumption` -> E-GEN-TACTIC-UNSOLVED.
    let miss = r#"
篇 TACTIC-W2-NEG2 「假无匹配」 「AssumpMissing」。
引 通用记法。

律曰 无匹配|missing (P Q : 理境) (h : Q) : P
  证 := 由证 { 假 }。
"#;
    let err = compile_document(miss).expect_err("missing assumption must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSOLVED", "got: {err:?}");

    // 3. FM coefficient blowup (each hyp <= 64, combined weight > 64 -> E-GEN-TACTIC-LIMIT).
    let fm_cap = r#"
篇 TACTIC-W2-NEG3 「FM超限」 「OmegaFmLimit」。
引 通用记法。

律曰 系数爆炸|coeff_blowup (a b : 数)
  (h1 : 数乘 10 a ≤ 数乘 9 b)
  (h2 : 数加 (数乘 10 b) 1 ≤ 数乘 11 a) : 空
  证 := 算证。
"#;
    let err = compile_document(fm_cap).expect_err("FM cap blowup must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-LIMIT", "got: {err:?}");

    // 4. Direct Peano weight > 64 -> E-GEN-TACTIC-LIMIT (each literal well below kernel depth limit).
    let direct_cap = r#"
篇 TACTIC-W2-NEG4 「直超限」 「OmegaDirectLimit」。
引 通用记法。

律曰 权重超限|weight_blowup (a b c d e f : 数)
  (h1 : 数加 (数加 (数加 (数乘 12 a) (数乘 12 b)) (数加 (数乘 12 c) (数乘 12 d))) (数加 (数乘 12 e) (数乘 12 f)) ≤ 0) : 空
  证 := 算证。
"#;
    let err = compile_document(direct_cap).expect_err("direct weight > 64 must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-LIMIT", "got: {err:?}");

    // 5. Trailing step after a closing tactic (`假; 反`) -> E-GEN-TACTIC-UNSOLVED.
    let trailing = r#"
篇 TACTIC-W2-NEG5 「多余步骤」 「TrailingStep」。
引 通用记法。

律曰 多余步骤|trailing_step (P : 理境) (h : P) : P
  证 := 由证 { 假; 反 }。
"#;
    let err = compile_document(trailing).expect_err("trailing step after closing tactic must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSOLVED", "got: {err:?}");

    // 6. Non-regression: `分`, `split`, `intro` remain usable as ordinary identifiers,
    //    and `by` continues to work in `步证` (`由`/`by` is already reserved at parser/mod.rs:354).
    let non_reg = r#"
篇 TACTIC-W2-NONREG 「保留字不回归」 「NonReg」。
引 通用记法。

律曰 名字可用|names_ok (split : 数) (intro : 数) (分 : 数) :
  split = split ∧ (intro = intro ∧ 分 = 分)
  证 := 成(反, 成(反, 反))。

律曰 步证仍可用|calc_by_still_ok (a : 数) : 数加 a 0 = a
  证 := 起 数加 a 0 = a by 加零右 a 止。
"#;
    let bundle = compile_document(non_reg).expect("split/intro/分 and calc `by` must remain valid");
    assert!(bundle.chapters[0].dual_edition_verified);
}
