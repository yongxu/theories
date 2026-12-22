//! Wave 3 showcase & adversarial regression suite for General Wen elegance upgrades.

use std::collections::BTreeMap;

use daoli_wen_skin::classical::general::bundle::compare_bundles;
use daoli_wen_skin::classical::general::notation::NotationTable;
use daoli_wen_skin::classical::general::precedence::PrecTable;
use daoli_wen_skin::classical::general::printer::{
    render_chapter_readable, render_decl_readable_with_implicits,
    render_term_readable_with_implicits,
};
use daoli_wen_skin::classical::general::{compile_document, GeneralSession};
use daoli_wen_skin::{Binder, BodyKind, DeclAst, DualName, LevelAst, Term, WallTag};
use daoli_wen_ti::{Reach, Role};

const FINITE_LOG_READABLE: &str = include_str!("../../../examples/general/finite_log_readable.gwen");
const ELEGANT_SHOWCASE: &str = include_str!("../../../examples/general/elegant_showcase.gwen");

const FINITE_LOG_CLEAN_EXACT: &str = r#"
篇 DAO-FINITELOG-READABLE 「模世之界·有限记录边界（可读版）」 「DaoFiniteLogReadable」。

引 通用记法。

定义 前缀分裂|PrefixSplit 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数) : 理境 :=
  ∃ (g : Tr) (b : Tr),
    D g ∧ (D b ∧ ((prefixOf T g = prefixOf T b) ∧ (Safe g ∧ (¬ (Safe b)))))。

定义 无误警报|SoundAlarm 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数) (alarm : Q → 然否) : 理境 :=
  ∀ (x : Tr), D x → Safe x → (alarm (prefixOf T x) = 假然)。

定义 精确前缀证|ExactPrefixCert 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数) : 理境 :=
  ∃ (clf : Q → 理境), ∀ (x : Tr), D x → (Safe x ↔ clf (prefixOf T x))。

律曰 无误纵同首|soundAlarmPassesMate 设阶 u v
  {Tr : Type u} {Q : Type v} {prefixOf : 数 → Tr → Q}
  {D Safe : Tr → 理境} {T : 数}
  {g b : Tr}
  (hg : D g) (hSafe : Safe g)
  (hEq : prefixOf T g = prefixOf T b)
  {alarm : Q → 然否}
  (hSound : 无误警报 prefixOf D Safe T alarm) :
  alarm (prefixOf T b) = 假然
  证 :=
    换 hEq 得 hSound g hg hSafe。

律曰 分裂纵险轨|splitPassesBad 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数)
  (hSplit : 前缀分裂 prefixOf D Safe T)
  (alarm : Q → 然否)
  (hSound : 无误警报 prefixOf D Safe T alarm) :
  ∃ (b : Tr), D b ∧ ((¬ (Safe b)) ∧ (alarm (prefixOf T b) = 假然))
  证 :=
    拆 hSplit 得 (g, b, hg, hb, hEq, hSafe, hBad);
    成(b, hb, hBad, 无误纵同首 hg hSafe hEq hSound)。

律曰 分裂拒精确证|splitRefutesExactCert 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数)
  (hSplit : 前缀分裂 prefixOf D Safe T) :
  ¬ (精确前缀证 prefixOf D Safe T)
  证 :=
    λ (hCert : 精确前缀证 prefixOf D Safe T) =>
      拆 hCert 得 (clf, hClf);
      拆 hSplit 得 (g, b, hg, hb, hEq, hSafe, hBad);
      hBad
        (合右 (Safe b → clf (prefixOf T b)) (clf (prefixOf T b) → Safe b)
          (hClf b hb)
          (换 hEq 得 合左 (Safe g → clf (prefixOf T g)) (clf (prefixOf T g) → Safe g)
            (hClf g hg) hSafe))。
"#;

#[test]
fn finite_log_clean_is_bit_identical_to_readable_original() {
    let orig = compile_document(FINITE_LOG_READABLE)
        .expect("original finite_log_readable.gwen must compile");
    let clean = compile_document(FINITE_LOG_CLEAN_EXACT)
        .expect("clean elegant FiniteLog must compile");

    let o = &orig.chapters[0];
    let c = &clean.chapters[0];
    assert_eq!(c.face, o.face, "clean FiniteLog FaceId must match original exactly");
    assert_eq!(c.root, o.root, "clean FiniteLog RootId must match original exactly");
    assert!(c.dual_edition_verified, "clean FiniteLog must pass dual-edition verification");
    assert_eq!(c.wall_bits, 0, "clean FiniteLog must stay pure Li (wall_bits == 0)");

    // Check implicit-aware printer output
    let decl = DeclAst {
        reach: Reach::Out,
        role: Role::Yong,
        body: BodyKind::Shown,
        name: DualName::new("前缀分裂", "PrefixSplit"),
        rec_name: None,
        univs: vec!["u".into(), "v".into()],
        walls: vec![WallTag::Li],
        params: vec![
            Binder { name: "Tr".into(), ty: Term::Type(LevelAst::Param("u".into())) },
            Binder { name: "Q".into(), ty: Term::Type(LevelAst::Param("v".into())) },
            Binder { name: "T".into(), ty: Term::Ident("数".into()) },
        ],
        ty: Term::Prop,
        ctors: Vec::new(),
        value: Some(Term::Prop),
    };
    let rendered = render_decl_readable_with_implicits(
        &decl,
        &[true, true, false],
        &NotationTable::new(),
        &PrecTable::new(),
    );
    assert!(rendered.contains("{Tr :"), "expected implicit brace for Tr: {rendered}");
    assert!(rendered.contains("{Q :"), "expected implicit brace for Q: {rendered}");
    assert!(rendered.contains("(T : 数)"), "expected explicit paren for T: {rendered}");
}

#[test]
fn art_commute_and_cancel_unify_in_general_gwen() {
    let src = r#"
篇 ART-COMMUTE-CANCEL 「相承易位与消迹」 「ArtCommuteCancel」。
引 通用记法。

定义 复合|compose 设阶 u {X : Type u} (g f : X → X) (x : X) : X := g (f x)。
定义 叠|square 设阶 u {X : Type u} (f : X → X) (x : X) : X := f (f x)。
记法 中缀 〔g〕 ∘ 〔f〕 := 复合 〔g〕 〔f〕。
记法 后缀 〔f〕 ² := 叠 〔f〕。
定读 ∘ 右结合。

// 1) Explicit `由 展` + fluent transparent unfold `= f (g (f x)) 由 换 h`
律曰 易位显|commute_explicit 设阶 u {X : Type u} (f g : X → X)
  (h : ∀ x, g (f x) = f (g x)) (x : X) :
  (g ∘ f²) x = (f² ∘ g) x
  证 :=
    起 (g ∘ f²) x
     = g (f (f x)) 由 展
     = f (g (f x)) 由 换 h
     = f (f (g x)) 由 换 h
     = (f² ∘ g) x  由 展
    止。

// 2) Omitted `由` on definitional steps
律曰 易位省|commute_omitted 设阶 u {X : Type u} (f g : X → X)
  (h : ∀ x, g (f x) = f (g x)) (x : X) :
  (g ∘ f²) x = (f² ∘ g) x
  证 :=
    起 (g ∘ f²) x
     = g (f (f x))
     = f (g (f x)) 由 换 h
     = f (f (g x)) 由 换 h
     = (f² ∘ g) x
    止。

// 3) 消迹 + 推曰 derived rule
句曰 「〔g〕能消〔f〕」 := ∀ x, (〔g〕 ∘ 〔f〕) x = 〔g〕 x。

律曰 两消|cancel_sq 设阶 u {X : Type u} (f g : X → X)
  (h : g 能消 f) (x : X) :
  (g ∘ f²) x = g x
  证 :=
    起 (g ∘ f²) x
     = g (f (f x))
     = g (f x) 由 换 h
     = g x     由 换 h
    止。

推曰 倍消 依 两消 (f, g, h, x) := 两消 〔f〕 〔g〕 〔h〕 〔x〕。

律曰 验倍消|use_cancel 设阶 u {X : Type u} (f g : X → X)
  (h : ∀ x, g (f x) = g x) (x : X) :
  g (f (f x)) = g x
  证 :=
    推 倍消(f, g, h, x)。
"#;
    let bundle = compile_document(src).expect("art commute + cancel must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
    assert_eq!(bundle.active_derived_rules.len(), 1);
    assert_eq!(bundle.active_derived_rules[0].name, "倍消");
}

#[test]
fn multi_field_records_construct_unpack_match_hole_refl_and_sym() {
    let src = r#"
篇 RECORD-AND-SUGAR 「多元记录与简写」 「RecordAndSugar」。
引 通用记法。

// 3-field record
立型 三元|Triple : 型
  构 三元立 (甲 : 数) (乙 : 数) (丙 : 然否) : 三元。

定义 造三a (a b : 数) (c : 然否) : 三元 := 成(a, b, c)。
定义 造三b (a b : 数) (c : 然否) : 三元 := ⟨a, b, c⟩。
律曰 造三同 (a b : 数) (c : 然否) : 造三a a b c = 造三b a b c 证 := 展。
定义 取三甲 (t : 三元) : 数 := 拆 t 得 (a, b, c); a。
律曰 取三甲验 (a b : 数) (c : 然否) : 取三甲 ⟨a, b, c⟩ = a 证 := 展。

// 7-field record
立型 七元|Septuple : 型
  构 七元立 (f1 f2 f3 f4 f5 f6 f7 : 数) : 七元。

定义 造七 (a b c d e f g : 数) : 七元 := ⟨a, b, c, d, e, f, g⟩。
定义 取七丁 (s : 七元) : 数 := 拆 s 得 (a, b, c, d, e, f, g); d。
律曰 取七丁验 (a b c d e f g : 数) : 取七丁 (造七 a b c d e f g) = d 证 := 展。

// Right-nested 2-field pair with 3 binders
定义 取嵌套三 (p : (@ 积 0 0) 数 ((@ 积 0 0) 数 数)) : 数 :=
  拆 p 得 (a, b, c); c。
律曰 取嵌套三验 (a b c : 数) : 取嵌套三 ⟨a, b, c⟩ = c 证 := 展。

// Omitted `归 motive` in `析`
定义 布尔非 (x : 然否) : 然否 :=
  析 x {
    | 真然 () => 假然
    | 假然 () => 真然
  }。
律曰 非真为假 : 布尔非 真然 = 假然 证 := 展。

// `_` hole, `由 逆`, `由 逆换`, and `逆换 h 得 pf`
律曰 逆证 (a b : 数) (h : a = b) : b = a
  证 := 起 b = a 由 逆 h 止。

律曰 逆换步 (f : 数 → 数) (a b : 数) (h : a = b) : f b = f a
  证 := 起 f b = f a 由 逆换 h 止。

律曰 逆换运 (P : 数 → 理境) (a b : 数) (h : a = b) (hb : P b) : P a
  证 := 逆换 h 得 hb。

律曰 显式逃逸 (x : 数) : (@ 数加) x 0 = x
  证 :=
    起 x + 0
     = x 由 加零右 x
    止。

// Hole inferred from expected type
律曰 洞推 (a b : 数) (h : a = b) : b = a
  证 := 同对 _ a b h。
"#;
    let bundle = compile_document(src).expect("multi-field record & sugar suite must compile");
    let ch = &bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
}

#[test]
fn standalone_elegant_showcase_compiles_pure_li_dual_edition() {
    let bundle = compile_document(ELEGANT_SHOWCASE)
        .expect("wen/examples/general/elegant_showcase.gwen must compile");
    assert_eq!(bundle.chapters.len(), 2);
    for ch in &bundle.chapters {
        assert_eq!(ch.wall_bits, 0, "chapter {} must stay pure Li", ch.id);
        assert!(ch.dual_edition_verified, "chapter {} must pass dual-edition", ch.id);
    }
    assert!(bundle.imported_chapters.contains(&String::from("通用记法")));
    assert!(!bundle.active_implicits.is_empty());

    let json = bundle.to_json();
    assert!(json.contains("\"active_implicits\""));
    assert!(json.contains("\"imported_chapters\""));
}

#[test]
fn negative_controls_and_rule_a1_refusals() {
    // 1. Unsolved TermMeta (`_` with unconstrained type)
    let e_unsolved = compile_document(
        "篇 N1。 定义 bad : 数 := _。",
    ).unwrap_err();
    assert_eq!(e_unsolved.code, "E-GEN-UNSOLVED-META", "got {e_unsolved}");

    // 2. Unsolved LevelMeta (unconstrained polymorphic constant)
    let e_lvl = compile_document(
        "篇 N2。 定义 bad 设阶 u : Type u := _。",
    ).unwrap_err();
    assert_eq!(e_lvl.code, "E-GEN-UNSOLVED-META", "got {e_lvl}");

    // 3. Rule A1 ambiguous rewrite: `h : ∀ x, f x = x` on `f (f a) = f a`
    // has two competing instantiations (outer `x := f a` vs inner `x := a`).
    let e_amb_real = compile_document(
        r#"
篇 N3E。
引 通用记法。
律曰 amb_idem (f : 数 → 数) (a : 数)
  (h : ∀ (x : 数), f x = x) :
  f (f a) = f a
  证 := 起 f (f a) = f a 由 换 h 止。
"#,
    ).unwrap_err();
    assert_eq!(e_amb_real.code, "E-GEN-REWRITE-AMBIGUOUS", "got {e_amb_real}");

    // 4. Skipping 2 propositional rewrites in 1 step rejected (`E-GEN-REWRITE`).
    let e_two = compile_document(
        r#"
篇 N4。
引 通用记法。
律曰 two_steps (f : 数 → 数) (a b c : 数)
  (h1 : a = b) (h2 : b = c) :
  f a = f c
  证 := 起 f a = f c 由 换 h1 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_two.code, "E-GEN-REWRITE", "got {e_two}");

    // 5. Omitting `由` when lhs and rhs are NOT def-eq rejected (`E-GEN-EQCHAIN`).
    let e_defeq = compile_document(
        r#"
篇 N5。
引 通用记法。
律曰 bad_defeq (a b : 数) : a = b
  证 := 起 a = b 止。
"#,
    )
    .unwrap_err();
    assert_eq!(e_defeq.code, "E-GEN-EQCHAIN", "got {e_defeq}");

    // 6. Wrong arity / missing expected type on `成(...)`
    let e_cons_arity = compile_document(
        r#"
篇 N6A。
立型 三元 : 型 构 三元立 (a b c : 数) : 三元。
定义 bad : 三元 := 成(0, 1)。
"#,
    ).unwrap_err();
    assert_eq!(e_cons_arity.code, "E-GEN-CONSTRUCT", "got {e_cons_arity}");

    let e_cons_no_ty = compile_document(
        r#"
篇 N6B。
定义 bad (a b : 数) : 数 := 成(a, b)。
"#,
    ).unwrap_err();
    assert_eq!(e_cons_no_ty.code, "E-GEN-CONSTRUCT", "got {e_cons_no_ty}");

    // 7. Unknown `引` import
    let e_imp = compile_document("篇 N7。 引 不存在的模块。").unwrap_err();
    assert_eq!(e_imp.code, "E-GEN-IMPORT", "got {e_imp}");
}

#[test]
fn g1_continuity_and_g2_implicit_and_import_drift_detection() {
    // G1: `引 通用记法。` persists across `续篇`
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    sess.compile(
        r#"
篇 CH1 「首篇」 「Ch1」。
引 通用记法。
定义 等式 {A : Type 0} (a b : A) : 理境 := a = b。
"#,
    )
    .expect("CH1 must compile");
    let b2 = sess
        .compile(
            r#"
续篇 CH2 「次篇」 「Ch2」。
律曰 自反 (x : 数) : 等式 x x 证 := 展。
"#,
        )
        .expect("CH2 must inherit 通用记法 and implicit masks across 续篇");
    assert_eq!(b2.chapters.len(), 2);
    assert!(b2.chapters[1].dual_edition_verified);

    // G2 implicit mask drift: identical FaceId/RootId, different `{...}` mask
    let b_imp = compile_document(
        r#"
篇 DRIFT-IMP 「偏」 「DriftImp」。
定义 idfn {A : Type 0} (x : A) : A := x。
"#,
    )
    .unwrap();
    let b_exp = compile_document(
        r#"
篇 DRIFT-IMP 「偏」 「DriftImp」。
定义 idfn (A : Type 0) (x : A) : A := x。
"#,
    )
    .unwrap();
    assert_eq!(b_imp.chapters[0].face, b_exp.chapters[0].face);
    assert_eq!(b_imp.chapters[0].root, b_exp.chapters[0].root);
    let cmp_imp = compare_bundles(&b_imp, &b_exp);
    assert!(
        cmp_imp.kernel_identical_but_surface_divergent,
        "implicit mask drift must trigger G2 surface divergence: {cmp_imp:?}"
    );
    assert!(!cmp_imp.implicit_diffs.is_empty(), "expected non-empty implicit_diffs");

    // G2 import drift: one uses `引 通用记法。`, other declares identical notations inline
    let b_via_import = compile_document(
        r#"
篇 DRIFT-NOTE 「记」 「DriftNote」。
引 通用记法。
律曰 恒 (x : 数) : x = x 证 := 展。
"#,
    )
    .unwrap();
    let b_inline = compile_document(
        r#"
篇 DRIFT-NOTE 「记」 「DriftNote」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ∨ 〔Q〕 := 分命 〔P〕 〔Q〕。
记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。
记法 中缀 〔a〕 ≤ 〔b〕 := 不逾 〔a〕 〔b〕。
记法 中缀 〔a〕 < 〔b〕 := 严小 〔a〕 〔b〕。
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
定读 + 先于 =。
定读 + 先于 ≤。
定读 + 先于 <。
定读 = 先于 ∧。
定读 ≤ 先于 ∧。
定读 < 先于 ∧。
定读 ∧ 先于 ∨。
定读 ∨ 先于 ↔。
定读 + 左结合。
定读 ∧ 右结合。
定读 ∨ 右结合。
定读 = 不结合。
定读 ≤ 不结合。
定读 < 不结合。
定读 ↔ 不结合。
律曰 恒 (x : 数) : x = x 证 := 展。
"#,
    )
    .unwrap();
    assert_eq!(b_via_import.chapters[0].face, b_inline.chapters[0].face);
    assert_eq!(b_via_import.chapters[0].root, b_inline.chapters[0].root);
    let cmp_note = compare_bundles(&b_via_import, &b_inline);
    assert!(
        cmp_note.kernel_identical_but_surface_divergent,
        "import drift must trigger G2 surface divergence: {cmp_note:?}"
    );
    assert!(!cmp_note.import_diffs.is_empty(), "expected non-empty import_diffs");
}

#[test]
fn printer_hides_implicit_headers_and_call_site_args() {
    let bundle = compile_document(ELEGANT_SHOWCASE)
        .expect("wen/examples/general/elegant_showcase.gwen must compile");
    let ch0 = &bundle.chapters[0];
    let rendered = render_chapter_readable(ch0, &NotationTable::new(), &PrecTable::new())
        .expect("render_chapter_readable must succeed");

    // Header binders marked implicit must render with `{...}`.
    assert!(
        rendered.contains("{Tr :"),
        "expected implicit brace for Tr in header:\n{rendered}"
    );
    assert!(
        rendered.contains("{prefixOf :"),
        "expected implicit brace for prefixOf in header:\n{rendered}"
    );
    assert!(
        rendered.contains("{alarm :"),
        "expected implicit brace for alarm in header:\n{rendered}"
    );
    // Call site of `无误纵同首` inside `分裂纵险轨` must suppress `(@ ...)` and implicit args.
    assert!(
        !rendered.contains("(@ 无误纵同首"),
        "expected bare `无误纵同首` without explicit (@ ...) in call site:\n{rendered}"
    );
    // Canonical `.wenz` alpha-renames inner `拆` binders (`hg`/`hSafe`/`hEq` -> `x20`/`x32`/`x28`),
    // while keeping outer `hSound`; all 9 implicit args and `(@ ...)` must be omitted.
    assert!(
        rendered.contains("(无误纵同首 x20 x32 x28 hSound)"),
        "expected implicit call-site args omitted for `无误纵同首`:\n{rendered}"
    );

    // Direct test of `render_term_readable_with_implicits` suppressing `Term::Inst`.
    let mut imps = BTreeMap::new();
    imps.insert(
        String::from("无误纵同首"),
        vec![true, true, true, true, true, true, true, true, false, false, false, true, false],
    );
    let call = Term::App {
        head: Box::new(Term::Inst {
            name: String::from("无误纵同首"),
            levels: vec![LevelAst::Param(String::from("u")), LevelAst::Param(String::from("v"))],
        }),
        args: vec![
            Term::Ident(String::from("Tr")),
            Term::Ident(String::from("Q")),
            Term::Ident(String::from("prefixOf")),
            Term::Ident(String::from("D")),
            Term::Ident(String::from("Safe")),
            Term::Ident(String::from("T")),
            Term::Ident(String::from("g")),
            Term::Ident(String::from("b")),
            Term::Ident(String::from("hg")),
            Term::Ident(String::from("hSafe")),
            Term::Ident(String::from("hEq")),
            Term::Ident(String::from("alarm")),
            Term::Ident(String::from("hSound")),
        ],
    };
    let s = render_term_readable_with_implicits(&call, &NotationTable::new(), &PrecTable::new(), &imps);
    assert_eq!(s, "无误纵同首 hg hSafe hEq hSound");
}

#[test]
fn bundle_import_order_sensitivity_and_surface_hash_domain_separation() {
    let base = compile_document(
        r#"
篇 HASH-TEST 「哈希」 「HashTest」。
引 通用记法。
律曰 恒 (x : 数) : x = x 证 := 展。
"#,
    )
    .unwrap();

    // Order-sensitive `import_diffs`: [A, B] vs [B, A].
    let mut b_ab = base.clone();
    let mut b_ba = base.clone();
    b_ab.imported_chapters = vec![String::from("A"), String::from("B")];
    b_ba.imported_chapters = vec![String::from("B"), String::from("A")];
    b_ab.chapters[0].imported_chapters = b_ab.imported_chapters.clone();
    b_ba.chapters[0].imported_chapters = b_ba.imported_chapters.clone();

    let cmp_order = compare_bundles(&b_ab, &b_ba);
    assert!(!cmp_order.import_diffs.is_empty(), "reordered imports must populate import_diffs");
    assert!(
        cmp_order.import_diffs[0].contains("引入顺序不一致"),
        "unexpected import_diffs: {:?}",
        cmp_order.import_diffs
    );
    assert!(!cmp_order.surface_conventions_equal);
    assert!(cmp_order.kernel_identical_but_surface_divergent);
    assert_ne!(
        b_ab.surface_conventions_sha256(),
        b_ba.surface_conventions_sha256(),
        "reordered imports must yield distinct surface_conventions_sha256"
    );

    // Cross-field domain separation: `active_implicits` vs `imported_chapters`
    // and per-chapter `implicits_after` vs `imported_chapters` must never collide
    // even when fed carefully matched byte layouts.
    let mut b_imp = base.clone();
    let mut b_mod = base.clone();
    b_imp.active_implicits.insert(String::from("甲"), vec![true]);
    b_mod.imported_chapters.push(String::from("甲"));
    assert_ne!(
        b_imp.surface_conventions_sha256(),
        b_mod.surface_conventions_sha256(),
        "active_implicits and imported_chapters must be domain-separated"
    );

    // Even when a single chapter carries the exact same field name/length pattern:
    let mut b_ch_imp = base.clone();
    let mut b_ch_mod = base.clone();
    b_ch_imp.chapters[0].implicits_after.insert(String::from("乙"), vec![]);
    b_ch_mod.chapters[0].imported_chapters.push(String::from("乙"));
    assert_ne!(
        b_ch_imp.surface_conventions_sha256(),
        b_ch_mod.surface_conventions_sha256(),
        "per-chapter implicits_after and imported_chapters must be domain-separated"
    );
}
