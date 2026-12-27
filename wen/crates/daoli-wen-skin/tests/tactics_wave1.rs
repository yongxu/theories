//! Wave 1 Lane C tests: zero-TCB proof automation (`反`/`rfl`, `简证`/`simp`, `算证`/`omega` Tier 1).

use daoli_wen_skin::classical::general::compile_document;

#[test]
fn dogfood_margin_transfer_exact_face_id_and_dual_edition() {
    let orig = r#"
篇 TACTIC-MARGIN 「余量差搬运」 「MarginTransfer」。
引 通用记法。

律曰 余量差搬运|cd_margin_offset_carried
  (us : 数) (ut : 数) (us' : 数) (uy : 数)
  (ms : 数) (mt : 数) (ms' : 数) (my : 数) (delta : 数)
  (hStartQ : us = ut)
  (hEndQ : us' = uy)
  (hDelta : 数加 ms delta = mt)
  (hKeepT : 数加 uy my = 数加 ut mt)
  (hKeepS : 数加 us' ms' = 数加 us ms) :
  my = 数加 ms' delta
  证 :=
    加右消 my (数加 ms' delta) uy
      (同传(加换 my uy,
        同传(hKeepT,
          同传(同映(λ (x : 数) => 数加 x mt, 同对(hStartQ)),
            同传(同映(λ (x : 数) => 数加 us x, 同对(hDelta)),
              同传(同对(加结 us ms delta),
                同传(同映(λ (x : 数) => 数加 x delta, 同对(hKeepS)),
                  同传(同映(λ (x : 数) => 数加 (数加 x ms') delta, hEndQ),
                    同传(加结 uy ms' delta, 加换 uy (数加 ms' delta))))))))))。
"#;

    let tactic = r#"
篇 TACTIC-MARGIN 「余量差搬运」 「MarginTransfer」。
引 通用记法。

律曰 余量差搬运|cd_margin_offset_carried
  (us : 数) (ut : 数) (us' : 数) (uy : 数)
  (ms : 数) (mt : 数) (ms' : 数) (my : 数) (delta : 数)
  (hStartQ : us = ut)
  (hEndQ : us' = uy)
  (hDelta : 数加 ms delta = mt)
  (hKeepT : 数加 uy my = 数加 ut mt)
  (hKeepS : 数加 us' ms' = 数加 us ms) :
  my = 数加 ms' delta
  证 := 算证。
"#;

    let b_orig = compile_document(orig).expect("orig margin transfer should compile");
    let b_tac = compile_document(tactic).expect("tactic margin transfer should compile");
    assert!(b_orig.chapters[0].dual_edition_verified);
    assert!(b_tac.chapters[0].dual_edition_verified);
    assert_eq!(
        b_orig.chapters[0].face, b_tac.chapters[0].face,
        "proof-only 算证 rewrite must preserve exact FaceId"
    );
}

#[test]
fn dogfood_sub_le_self_exact_face_id_and_dual_edition() {
    let orig = r#"
篇 TACTIC-SUBLE 「减差单调」 「SubLeSelf」。
引 通用记法。

律曰 减差单调|canon_a_sub_le_self (w : 数) (y : 数) : 数减 w y ≤ w
  证 :=
    逾减移 w y w
      (同延(λ (t : 数) => w ≤ t, 加换 w y, 逾加右 w y))。
"#;

    let tactic = r#"
篇 TACTIC-SUBLE 「减差单调」 「SubLeSelf」。
引 通用记法。

律曰 减差单调|canon_a_sub_le_self (w : 数) (y : 数) : 数减 w y ≤ w
  证 := 逾减移 w y w 算证。
"#;

    let b_orig = compile_document(orig).expect("orig sub_le_self should compile");
    let b_tac = compile_document(tactic).expect("tactic sub_le_self should compile");
    assert!(b_orig.chapters[0].dual_edition_verified);
    assert!(b_tac.chapters[0].dual_edition_verified);
    assert_eq!(
        b_orig.chapters[0].face, b_tac.chapters[0].face,
        "proof-only 算证 rewrite must preserve exact FaceId"
    );
}

#[test]
fn omega_tier1_positive_suite() {
    let src = r#"
篇 TACTIC-OMEGA-POS 「算证正例」 「OmegaPos」。
引 通用记法。

律曰 交换结合|ac_shuffle (a b c : 数) : 数加 (数加 a b) c = 数加 c (数加 b a)
  证 := 算证。

律曰 常数加|const_add (a : 数) : 数加 a 2 = 数继 (数继 a)
  证 := omega。

律曰 常数逾|const_le : 2 ≤ 5
  证 := 算证。

律曰 常数小|const_lt : 2 < 5
  证 := omega。

律曰 乘二|mul_two (a : 数) : 数乘 2 a = 数加 a a
  证 := 算证。

律曰 逾传例|le_trans_ex (a b c : 数) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c
  证 := 算证。

律曰 显提示例|explicit_hint (a b c : 数) (h1 : a = b) (h2 : b = c) : a = c
  证 := 算证 [h1, h2]。

律曰 逾矛例|le_absurd (a : 数) (h : 5 ≤ 2) : a = 数零
  证 := 算证。

律曰 等矛例|eq_absurd (a : 数) (h : 3 = 1) : a = 数零
  证 := 算证。
"#;

    let b = compile_document(src).expect("omega positive suite should compile");
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn simp_and_rfl_positive_suite() {
    let src = r#"
篇 TACTIC-SIMP-POS 「简证正例」 「SimpPos」。
引 通用记法。

定义 加一|inc (n : 数) : 数 := 数继 n。

律曰 反例|rfl_zh : 数加 1 2 = 3
  证 := 反。

律曰 反英例|rfl_en : 数加 2 1 = 3
  证 := rfl。

律曰 简证链|simp_chain (a b c : 数) (h1 : a = b) (h2 : c = b) : a = c
  证 := 简证 [h1, 逆 h2]。

律曰 简证英|simp_en (a b c : 数) (h1 : a = b) (h2 : c = b) : a = c
  证 := simp [h1, sym h2]。

律曰 简证展|simp_unfold (a b : 数) (h : a = b) : 加一 a = 数继 b
  证 := 简证 [h] 展。

律曰 简证展英|simp_unfold_en (a b : 数) (h : a = b) : 加一 a = 数继 b
  证 := simp [h] unfold。

律曰 简证命|simp_prop (P : 数 → 理境) (a b : 数) (h : a = b) (hp : P b) : P a
  证 := 简证 [h]。
"#;

    let b = compile_document(src).expect("simp/rfl positive suite should compile");
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn rfl_and_blocked_words_remain_usable_as_identifiers() {
    let src = r#"
篇 TACTIC-NO-SHADOW 「无误保留字」 「NoShadow」。
引 通用记法。

定义 反|my_inv (x : 数) : 数 := x。
定义 rfl|my_rfl (x : 数) : 数 := x。
定义 split|my_split_en (x : 数) : 数 := x。
定义 intro|my_intro (x : 数) : 数 := x。

律曰 用之|use_them (x : 数) : 反 x = x
  证 := 同反(x)。

律曰 局反|local_rfl (rfl : 数) : rfl = rfl
  证 := 同反(rfl)。

律曰 局分|local_split (分 : 数) : 分 = 分
  证 := 同反(分)。
"#;

    let b = compile_document(src).expect("non-reserved identifiers must keep working");
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn negative_simp_loop_detected() {
    let src = r#"
篇 TACTIC-LOOP 「循环检测」 「Loop」。
引 通用记法。

律曰 环|looping (a b c d : 数) : 数加 a b = 数加 c d
  证 := 简证 [加换]。
"#;

    let err = compile_document(src).expect_err("simp [加换] must fail with loop error");
    assert_eq!(err.code, "E-GEN-TACTIC-LOOP", "got: {err:?}");
}

#[test]
fn negative_omega_peano_cap_limit() {
    let src = r#"
篇 TACTIC-LIMIT 「超限检测」 「Limit」。
引 通用记法。

律曰 超|over_cap : 数加 40 30 = 数加 30 40
  证 := 算证。
"#;

    let err = compile_document(src).expect_err("sum > 64 must fail with limit error");
    assert_eq!(err.code, "E-GEN-TACTIC-LIMIT", "got: {err:?}");
}

#[test]
fn negative_tactic_requires_expected_goal() {
    for (name, body) in [
        ("bad_omega", "算证"),
        ("bad_simp", "简证 []"),
        ("bad_rfl", "反"),
    ] {
        let src = format!(
            "篇 TACTIC-GOAL 「无目标」 「NoGoal」。\n引 通用记法。\n定义 {name} : 理境 := 省型({body})。\n"
        );
        let err = compile_document(&src).expect_err("tactic without goal must fail");
        assert_eq!(err.code, "E-GEN-TACTIC-GOAL", "case {name}: {err:?}");
    }
}

#[test]
fn negative_tactic_unsolved_reports_remaining_goal() {
    let src_omega = r#"
篇 TACTIC-UNSOLVED-O 「未解」 「Unsolved」。
引 通用记法。

律曰 错|bad (a b : 数) : a = b
  证 := 算证。
"#;
    let err = compile_document(src_omega).expect_err("unsolvable omega must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSOLVED", "got: {err:?}");
    assert!(err.msg.contains("剩余目标"), "expected remaining goal in: {}", err.msg);

    let src_simp = r#"
篇 TACTIC-UNSOLVED-S 「未解」 「Unsolved」。
引 通用记法。

律曰 错|bad (a b : 数) : a = b
  证 := 简证 []。
"#;
    let err = compile_document(src_simp).expect_err("unsolvable simp must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSOLVED", "got: {err:?}");
    assert!(err.msg.contains("剩余目标"), "expected remaining goal in: {}", err.msg);

    let src_rfl = r#"
篇 TACTIC-UNSOLVED-R 「未解」 「Unsolved」。
引 通用记法。

律曰 错|bad (a b : 数) : a = b
  证 := 反。
"#;
    let err = compile_document(src_rfl).expect_err("unsolvable rfl must fail");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSOLVED", "got: {err:?}");
}

#[test]
fn negative_omega_unsupported_sub_and_nonlinear_mul() {
    let src_sub = r#"
篇 TACTIC-SUB 「减法不支持」 「NoSub」。
引 通用记法。

律曰 减|bad_sub (a b : 数) : 数减 a b ≤ a
  证 := 算证。
"#;
    let err = compile_document(src_sub).expect_err("数减 must return unsupported");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSUPPORTED", "got: {err:?}");

    let src_mul = r#"
篇 TACTIC-MUL 「非线性不支持」 「NoMul」。
引 通用记法。

律曰 乘|bad_mul (a b : 数) : 数乘 a b = 数乘 b a
  证 := 算证。
"#;
    let err = compile_document(src_mul).expect_err("nonlinear 数乘 must return unsupported");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSUPPORTED", "got: {err:?}");
}

#[test]
fn negative_omega_shadowed_nat_ref_unsupported() {
    let src = r#"
篇 TACTIC-SHADOW-NAT 「遮蔽」 「ShadowNat」。
引 通用记法。

定义 加换|fake_add_comm (x : 数) : 数 := x。

律曰 测|test_shadow (a : 数) : a = a
  证 := 算证。
"#;
    let err = compile_document(src).expect_err("shadowed 加换 must fail unsupported");
    assert_eq!(err.code, "E-GEN-TACTIC-UNSUPPORTED", "got: {err:?}");
}
