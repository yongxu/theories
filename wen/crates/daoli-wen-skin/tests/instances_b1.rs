//! Integration tests for Tier B1 depth-0 scoped canonical instances
//! (`{{x : T}}` / `{{T}}` + `典例` / `inst_def`).

use daoli_wen_skin::classical::general::instances::{InstanceEntry, InstanceTable};
use daoli_wen_skin::classical::general::{
    compare_bundles, parse_statement, render_decl_readable_with_instances, GeneralSession, Stmt,
};
use daoli_wen_skin::{Binder, BodyKind, DeclAst, DualName, LevelAst, Term, WallTag};
use daoli_wen_skin::classical::general::notation::NotationTable;
use daoli_wen_skin::classical::general::precedence::PrecTable;
use daoli_wen_ti::{Reach, Role};
use alloc::collections::BTreeSet;

extern crate alloc;

const GROUP_AXIOMS: &str = "\
篇 GRP 「群测试」 「GroupTest」。
引 通用记法。
定义 群公理|canon_s_GroupAxioms 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G) : 理境 :=
  (∀ (a : G) (b : G) (c : G), mul (mul a b) c = mul a (mul b c)) ∧
  ((∀ (a : G), mul one a = a) ∧
   ((∀ (a : G), mul a one = a) ∧
    ((∀ (a : G), mul (inv a) a = one) ∧
     (∀ (a : G), mul a (inv a) = one))))。
";

#[test]
fn dogfood_group_idem_local_instance_exact_face_id_parity() {
    // Baseline: explicit `canon/03_structure_canon.gwen:1545-1573` signatures and call site.
    let explicit_src = format!(
        "{GROUP_AXIOMS}
律曰 群左消|canon_s_group_mul_left_cancel 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G)
  (hG : (@ 群公理 u) G mul one inv)
  (a : G) (b : G) (c : G) (h : mul a b = mul a c) :
  b = c
  证 :=
    拆 hG 得 (hAssoc, hOneL, _hOneR, hInvL, _hInvR);
    同传(
      同对(hOneL b),
      同传(
        同对(同映(λ (k : G) => mul k b, hInvL a)),
        同传(
          hAssoc (inv a) a b,
          同传(
            同映(mul (inv a), h),
            同传(
              同对(hAssoc (inv a) a c),
              同传(
                同映(λ (k : G) => mul k c, hInvL a),
                hOneL c))))))。

律曰 群幂等归一|canon_s_group_idem_eq_one 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G)
  (hG : (@ 群公理 u) G mul one inv)
  (a : G) (h : mul a a = a) :
  a = one
  证 :=
    拆 hG 得 (_hAssoc, _hOneL, hOneR, _hInvL, _hInvR);
    (@ 群左消 u) G mul one inv hG a a one (同传(h, 同对(hOneR a)))。
"
    );

    // Variant A: `{G}` implicit (solved from `a : G`), `(mul) (one) (inv)` explicit
    // (under Miller pattern unification without `outParam`, `?mul a a = mul a a` is
    // non-pattern and neither `one` nor `inv` appears in `a b c h : mul a b = mul a c → b = c`),
    // and `{{hG}}` synthesized from local scope at the call site!
    let inst_src_a = format!(
        "{GROUP_AXIOMS}
律曰 群左消|canon_s_group_mul_left_cancel 设阶 u
  {{G : Type u}} (mul : G → G → G) (one : G) (inv : G → G)
  {{{{hG : (@ 群公理 u) G mul one inv}}}}
  (a : G) (b : G) (c : G) (h : mul a b = mul a c) :
  b = c
  证 :=
    拆 hG 得 (hAssoc, hOneL, _hOneR, hInvL, _hInvR);
    同传(
      同对(hOneL b),
      同传(
        同对(同映(λ (k : G) => mul k b, hInvL a)),
        同传(
          hAssoc (inv a) a b,
          同传(
            同映(mul (inv a), h),
            同传(
              同对(hAssoc (inv a) a c),
              同传(
                同映(λ (k : G) => mul k c, hInvL a),
                hOneL c))))))。

律曰 群幂等归一|canon_s_group_idem_eq_one 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G)
  {{{{hG : (@ 群公理 u) G mul one inv}}}}
  (a : G) (h : mul a a = a) :
  a = one
  证 :=
    拆 hG 得 (_hAssoc, _hOneL, hOneR, _hInvL, _hInvR);
    群左消 mul one inv a a one (同传(h, 同对(hOneR a)))。
"
    );

    // Variant B: all 4 `(G) (mul) (one) (inv)` explicit, only `{{hG}}` omitted.
    let inst_src_b = format!(
        "{GROUP_AXIOMS}
律曰 群左消|canon_s_group_mul_left_cancel 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G)
  {{{{hG : (@ 群公理 u) G mul one inv}}}}
  (a : G) (b : G) (c : G) (h : mul a b = mul a c) :
  b = c
  证 :=
    拆 hG 得 (hAssoc, hOneL, _hOneR, hInvL, _hInvR);
    同传(
      同对(hOneL b),
      同传(
        同对(同映(λ (k : G) => mul k b, hInvL a)),
        同传(
          hAssoc (inv a) a b,
          同传(
            同映(mul (inv a), h),
            同传(
              同对(hAssoc (inv a) a c),
              同传(
                同映(λ (k : G) => mul k c, hInvL a),
                hOneL c))))))。

律曰 群幂等归一|canon_s_group_idem_eq_one 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G)
  {{{{hG : (@ 群公理 u) G mul one inv}}}}
  (a : G) (h : mul a a = a) :
  a = one
  证 :=
    拆 hG 得 (_hAssoc, _hOneL, hOneR, _hInvL, _hInvR);
    群左消 G mul one inv a a one (同传(h, 同对(hOneR a)))。
"
    );

    let mut s_exp = GeneralSession::with_bootstrap().unwrap();
    let b_exp = s_exp.compile(&explicit_src).expect("explicit baseline compiles");

    let mut s_a = GeneralSession::with_bootstrap().unwrap();
    let b_a = s_a.compile(&inst_src_a).expect("instance variant A compiles");
    assert!(b_a.chapters[0].dual_edition_verified);
    assert_eq!(
        b_a.chapters[0].face, b_exp.chapters[0].face,
        "Variant A FaceId must be bit-identical to explicit baseline"
    );
    assert_eq!(
        b_a.chapters[0].root, b_exp.chapters[0].root,
        "Variant A RootId must be bit-identical to explicit baseline"
    );

    let mut s_b = GeneralSession::with_bootstrap().unwrap();
    let b_b = s_b.compile(&inst_src_b).expect("instance variant B compiles");
    assert!(b_b.chapters[0].dual_edition_verified);
    assert_eq!(
        b_b.chapters[0].face, b_exp.chapters[0].face,
        "Variant B FaceId must be bit-identical to explicit baseline"
    );
    assert_eq!(
        b_b.chapters[0].root, b_exp.chapters[0].root,
        "Variant B RootId must be bit-identical to explicit baseline"
    );
}

#[test]
fn group_unconstrained_one_inv_refuses_to_guess_under_rule_a1() {
    // When `{one}` and `{inv}` are also implicit, neither appears in `(a b c : G) (h : mul a b = mul a c) : b = c`.
    // Rule A1 forbids guessing `?one`/`?inv` inside the target class goal `群公理 G mul ?one ?inv`.
    let src = format!(
        "{GROUP_AXIOMS}
律曰 群左消|canon_s_group_mul_left_cancel 设阶 u
  {{G : Type u}} {{mul : G → G → G}} {{one : G}} {{inv : G → G}}
  {{{{hG : (@ 群公理 u) G mul one inv}}}}
  (a : G) (b : G) (c : G) (h : mul a b = mul a c) :
  b = c
  证 :=
    拆 hG 得 (hAssoc, hOneL, _hOneR, hInvL, _hInvR);
    同传(
      同对(hOneL b),
      同传(
        同对(同映(λ (k : G) => mul k b, hInvL a)),
        同传(
          hAssoc (inv a) a b,
          同传(
            同映(mul (inv a), h),
            同传(
              同对(hAssoc (inv a) a c),
              同传(
                同映(λ (k : G) => mul k c, hInvL a),
                hOneL c))))))。

律曰 群幂等归一|canon_s_group_idem_eq_one 设阶 u
  (G : Type u) (mul : G → G → G) (one : G) (inv : G → G)
  {{{{hG : (@ 群公理 u) G mul one inv}}}}
  (a : G) (h : mul a a = a) :
  a = one
  证 :=
    拆 hG 得 (_hAssoc, _hOneL, hOneR, _hInvL, _hInvR);
    群左消 a a one (同传(h, 同对(hOneR a)))。
"
    );
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(&src).expect_err("must refuse to guess ?one/?inv");
    assert_eq!(err.code, "E-GEN-UNSOLVED-META", "unexpected error: {err}");
}

#[test]
fn global_canon_inst_zh_and_en_and_implicit_param_synthesis() {
    let src = "\
篇 INST1 「典例测试」 「InstTest」。
引 通用记法。
典例 真可判 : 可判 真 := 可判是 真 真立。
inst_def dec_true_prop (P : 理境) : 理境 := P。
";
    // Note: `inst_def` with explicit param is rejected in Tier B1.
    let mut s_bad = GeneralSession::with_bootstrap().unwrap();
    let err_exp = s_bad.compile(src).expect_err("explicit param on inst_def rejected in B1");
    assert_eq!(err_exp.code, "E-GEN-INST-LIMIT", "unexpected: {err_exp}");

    // Valid global `典例` + `inst_def` with plain `{...}` implicit param + anonymous `{{T}}`.
    let src_ok = "\
篇 INST1 「典例测试」 「InstTest」。
引 通用记法。
立型 标类 (A : Type 0) : Type 0
  | 构 造标 (v : A) : 标类 A。
典例 数标 : 标类 数 := 造标 数 数零。
立型 恒等证 (A : Type 0) : Prop
  | 构 恒证 : 恒等证 A。
inst_def inst_any_proof {A : Type 0} : 恒等证 A := 恒证 A。

定义 取标 {A : Type 0} {{h : 标类 A}} (x : A) : A :=
  析 h 归 (λ (_ : 标类 A) => A) {
    | 造标 (v) => v
  }。
定义 取数 : 数 := 取标 (数继 数零)。
律曰 用匿证 {{恒等证 数}} : 恒等证 数 证 := 恒证 数。
律曰 调匿证 : 恒等证 数 证 := 用匿证。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let b = s.compile(src_ok).expect("global inst_def with implicit param should compile");
    assert!(b.chapters[0].dual_edition_verified);
    assert_eq!(b.active_instances.len(), 2);
}

#[test]
fn instance_keyword_remains_stmt_example() {
    let notations = NotationTable::new();
    let prec = PrecTable::new();
    let known = BTreeSet::new();
    let st = parse_statement("instance ex1 : 真 证 := 真立。", 0, &notations, &prec, &known)
        .expect("`instance` must still parse as Stmt::Example");
    assert!(matches!(st, Stmt::Example { .. }));
}

#[test]
fn escape_hatch_at_disambiguates_and_ambiguous_errors_name_competitors() {
    let src_amb = "\
篇 AMB 「歧义测试」 「AmbTest」。
引 通用记法。
立型 选数 : Type 0
  | 构 造选 (v : 数) : 选数。
典例 选零 : 选数 := 造选 数零。
典例 选一 : 选数 := 造选 (数继 数零)。
定义 读选 {{h : 选数}} : 数 :=
  析 h 归 (λ (_ : 选数) => 数) {
    | 造选 (v) => v
  }。
定义 坏调 : 数 := 读选。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src_amb).expect_err("competing non-defEq instances must fail");
    assert_eq!(err.code, "E-GEN-INST-AMBIGUOUS", "unexpected: {err}");
    assert!(err.msg.contains("选零") && err.msg.contains("选一"), "must name competitors: {}", err.msg);
    assert!(err.msg.contains("(@"), "must suggest (@ ...) escape hatch: {}", err.msg);

    // Same setup, using `(@ 读选) 选一` escape hatch succeeds!
    let src_esc = "\
篇 AMB 「歧义测试」 「AmbTest」。
引 通用记法。
立型 选数 : Type 0
  | 构 造选 (v : 数) : 选数。
典例 选零 : 选数 := 造选 数零。
典例 选一 : 选数 := 造选 (数继 数零)。
定义 读选 {{h : 选数}} : 数 :=
  析 h 归 (λ (_ : 选数) => 数) {
    | 造选 (v) => v
  }。
定义 好调 : 数 := (@ 读选) 选一。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let b2 = s2.compile(src_esc).expect("(@ ...) escape hatch must bypass ambiguity");
    assert!(b2.chapters[0].dual_edition_verified);
}

#[test]
fn ambiguous_distinct_prop_proofs_rejected_without_proof_irrelevance() {
    // `WenLiLaw` has NO definitional proof irrelevance: two distinct Prop proofs
    // of the same class MUST be rejected as `E-GEN-INST-AMBIGUOUS`.
    let src = "\
篇 PRFAMB 「命题歧义」 「PropAmb」。
立型 双证 : 理境
  | 构 证甲 : 双证
  | 构 证乙 : 双证。
典例 甲例 : 双证 := 证甲。
典例 乙例 : 双证 := 证乙。
律曰 用双 {{h : 双证}} : 双证 证 := h。
律曰 坏调 : 双证 证 := 用双。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src).expect_err("two distinct Prop proofs must trigger E-GEN-INST-AMBIGUOUS");
    assert_eq!(err.code, "E-GEN-INST-AMBIGUOUS", "unexpected: {err}");
    assert!(err.msg.contains("甲例") && err.msg.contains("乙例"), "{}", err.msg);

    // By contrast, two `Shown` `典例`s with definitionally equal bodies succeed!
    let src_eq = "\
篇 PRFEQ 「命题等价」 「PropEq」。
立型 双证 : 理境
  | 构 证甲 : 双证
  | 构 证乙 : 双证。
典例 甲例一 : 双证 := 证甲。
典例 甲例二 : 双证 := 证甲。
律曰 用双 {{h : 双证}} : 双证 证 := h。
律曰 好调 : 双证 证 := 用双。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let b2 = s2.compile(src_eq).expect("defEq Prop instances should be accepted");
    assert!(b2.chapters[0].dual_edition_verified);
}

#[test]
fn no_instance_and_unsolved_meta_errors() {
    let src_none = "\
篇 NOINST 「无实例」 「NoInst」。
立型 孤类 (A : Type 0) : 理境
  | 构 孤证 (A : Type 0) : 孤类 A。
律曰 用孤 {A : Type 0} {{h : 孤类 A}} (x : A) : 孤类 A 证 := h。
律曰 坏调 : 孤类 数 证 := 用孤 数零。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src_none).expect_err("0 matches must return E-GEN-NO-INSTANCE");
    assert_eq!(err.code, "E-GEN-NO-INSTANCE", "unexpected: {err}");

    // Single instance exists, yet goal is `孤类 ?A` — MUST NOT guess `?A := 数`!
    let src_meta = "\
篇 META 「未解元」 「UnsolvedMeta」。
立型 孤类 (A : Type 0) : 理境
  | 构 孤证 (A : Type 0) : 孤类 A。
典例 孤数 : 孤类 数 := 孤证 数。
律曰 取孤 {A : Type 0} {{h : 孤类 A}} : 理境 证 := 真。
律曰 坏调 : 理境 证 := 取孤。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let err2 = s2.compile(src_meta).expect_err("must never guess ?A from unique instance");
    assert_eq!(err2.code, "E-GEN-UNSOLVED-META", "unexpected: {err2}");
}

#[test]
fn explicit_param_rejected_and_candidate_cap_enforced() {
    let src_exp = "\
篇 EXP 「禁显」 「NoExplicit」。
立型 甲类 : 理境 | 构 甲证 : 甲类。
立型 乙类 : 理境 | 构 乙证 : 乙类。
典例 显例 (h : 甲类) : 乙类 := 乙证。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src_exp).expect_err("B2 must still reject explicit (x : T) params on 典例");
    assert_eq!(err.code, "E-GEN-INST-LIMIT", "unexpected: {err}");

    let mut src_cap = String::from(
        "篇 CAP 「上限」 「Cap」。\n立型 大类 : 理境 | 构 大证 : 大类。\n",
    );
    for i in 0..33 {
        src_cap.push_str(&format!("典例 大例{i} : 大类 := 大证。\n"));
    }
    src_cap.push_str("律曰 取大 {{h : 大类}} : 大类 证 := h。\n律曰 调大 : 大类 证 := 取大。\n");
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let err2 = s2.compile(&src_cap).expect_err(">32 candidates must return E-GEN-INST-LIMIT");
    assert_eq!(err2.code, "E-GEN-INST-LIMIT", "unexpected: {err2}");
}

#[test]
fn rollback_on_error_and_non_retroactivity_and_g2_hash_zero_drift() {
    // 1. Rollback: failed compile must not leak registered `典例`.
    let mut s = GeneralSession::with_bootstrap().unwrap();
    s.compile("篇 CH1 「首篇」 「Ch1」。\n立型 示类 : 理境 | 构 示证 : 示类。\n").unwrap();
    assert!(s.instances().is_empty());

    let err = s.compile("续篇 CH2 「次篇」 「Ch2」。\n典例 漏例 : 示类 := 示证。\n律曰 错 : 示类 证 := 不存在。");
    assert!(err.is_err());
    assert!(s.instances().is_empty(), "rollback must clear rolled-back 典例");

    // 2. Non-retroactivity + G2 surface_conventions_sha256:
    let mut s_a = GeneralSession::with_bootstrap().unwrap();
    let b_a = s_a.compile("篇 P 「同篇」 「Same」。\n立型 示类 : 理境 | 构 示证 : 示类。\n").unwrap();
    assert!(b_a.active_instances.is_empty());
    let json_a = b_a.to_json();
    assert!(!json_a.contains("\"active_instances\""), "empty instances omitted from JSON");
    assert!(!json_a.contains("\"instances_after\""), "empty instances_after omitted from JSON");

    // Zero drift: same bundle with no instances has identical hash across repeated compiles.
    let mut s_a2 = GeneralSession::with_bootstrap().unwrap();
    let b_a2 = s_a2.compile("篇 P 「同篇」 「Same」。\n立型 示类 : 理境 | 构 示证 : 示类。\n").unwrap();
    assert_eq!(b_a.surface_conventions_sha256(), b_a2.surface_conventions_sha256());

    // Add a `典例` in a synthetic comparison (same kernel FaceId/RootId, divergent instance table)
    let mut b_b = b_a.clone();
    b_b.active_instances.push(daoli_wen_skin::classical::general::InstanceSnapshot {
        name: String::from("示类例"),
        en_name: String::from("show_inst"),
        class_head: String::from("示类"),
        reach_out: true,
        signature: String::from("示类"),
    });
    assert_ne!(
        b_a.surface_conventions_sha256(),
        b_b.surface_conventions_sha256(),
        "INSTANCES_V1 must alter surface_conventions_sha256 when non-empty"
    );
    let cmp = compare_bundles(&b_a, &b_b);
    assert!(cmp.same_faces && cmp.same_roots);
    assert!(cmp.kernel_identical_but_surface_divergent);
    assert!(!cmp.instance_diffs.is_empty());
    assert!(cmp.to_json().contains("\"instance_diffs\""));
    assert!(b_b.to_json().contains("\"active_instances\""));
}

#[test]
fn carry_refuses_instance_synthesis_and_allows_explicit_at() {
    let src_bad = "\
篇 C1 「承设禁」 「CarryNoInst」。
引 通用记法。
立型 示类 : 理境 | 构 示证 : 示类。
律曰 用示 {{h : 示类}} : 示类 证 := h。
典例 示例 : 示类 := 示证。
设 甲 : 数。
律曰 坏律 : 合 (甲 = 甲) 示类 证 := 合立 (甲 = 甲) 示类 展 用示。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src_bad).expect_err("carried statement must forbid instance synthesis");
    assert_eq!(err.code, "E-GEN-CARRY", "unexpected: {err}");

    let src_ok = "\
篇 C2 「承设显」 「CarryExplicit」。
引 通用记法。
立型 示类 : 理境 | 构 示证 : 示类。
律曰 用示 {{h : 示类}} : 示类 证 := h。
典例 示例 : 示类 := 示证。
设 甲 : 数。
律曰 好律 : 合 (甲 = 甲) 示类 证 := 合立 (甲 = 甲) 示类 展 ((@ 用示) 示例)。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let b2 = s2.compile(src_ok).expect("explicit (@ ...) must work with 设");
    assert!(b2.chapters[0].dual_edition_verified);
}

#[test]
fn reach_out_export_filtering_and_printer_and_untyped_ind_rejected() {
    // 1. InstanceTable::extend_exported imports ONLY Reach::Out instances.
    let mut src_tbl = InstanceTable::new();
    src_tbl.register(InstanceEntry {
        name: String::from("外例"),
        en_name: String::from("out_inst"),
        class_head: Some(String::from("示类")),
        reach: Reach::Out,
        has_instance_params: false,
        implicit_mask: Vec::new(),
        instance_mask: Vec::new(),
        signature: String::from("示类"),
    });
    src_tbl.register(InstanceEntry {
        name: String::from("内例"),
        en_name: String::from("in_inst"),
        class_head: Some(String::from("示类")),
        reach: Reach::In,
        has_instance_params: false,
        implicit_mask: Vec::new(),
        instance_mask: Vec::new(),
        signature: String::from("示类"),
    });
    let mut dst_tbl = InstanceTable::new();
    dst_tbl.extend_exported(src_tbl.entries());
    assert!(dst_tbl.contains_name("外例"));
    assert!(!dst_tbl.contains_name("内例"));

    // 2. Printer formats instance binders as `{{name : ty}}`.
    let d = DeclAst {
        reach: Reach::Out,
        role: Role::Lv,
        body: BodyKind::Hidden,
        name: DualName::new("示律", "show_law"),
        rec_name: None,
        univs: Vec::new(),
        walls: vec![WallTag::Li],
        params: vec![
            Binder { name: String::from("A"), ty: Term::Type(LevelAst::Zero) },
            Binder { name: String::from("h"), ty: Term::Ident(String::from("示类")) },
        ],
        ty: Term::Prop,
        ctors: Vec::new(),
        value: Some(Term::Ident(String::from("真立"))),
    };
    let rendered = render_decl_readable_with_instances(
        &d,
        &[true, true],
        &[false, true],
        &NotationTable::new(),
        &PrecTable::new(),
    );
    assert!(rendered.contains("{A :"), "got: {rendered}");
    assert!(rendered.contains("{{h : 示类}}"), "got: {rendered}");

    // 3. `立型` forbids untyped `{{x}}`.
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s
        .compile("篇 U 「无型」 「Untyped」。\n立型 坏型 {{x}} : Type 0 | 构 坏构 : 坏型。")
        .expect_err("立型 must reject untyped {{x}}");
    assert_eq!(err.code, "E-GEN-SYNTAX", "unexpected: {err}");
}

#[test]
fn unresolved_local_candidate_fails_closed_instead_of_skipping_to_global() {
    // Same rigid class `示类`: inside `(λ {{h : 示类 _}} => 取示 数零) (示证 数)`,
    // the lambda is lowered with `expected = None`, so `h`'s type is `示类 ?a` when
    // `取示 数零` runs. Rule A1 must NOT silently skip `h` and pick global `典例 数示`.
    let src_meta = "\
篇 LOCMETA 「局部未解元」 「LocalMeta」。
立型 示类 (A : Type 0) : 理境 | 构 示证 (A : Type 0) : 示类 A。
典例 数示 : 示类 数 := 示证 数。
律曰 取示 {A : Type 0} {{h : 示类 A}} (x : A) : 示类 A 证 := h。
律曰 坏调 : 示类 数 证 :=
  (λ {{h : 示类 _}} => 取示 数零) (示证 数)。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s
        .compile(src_meta)
        .expect_err("unresolved local {{h : 示类 ?a}} must fail closed instead of picking global 数示");
    assert_eq!(err.code, "E-GEN-INST-AMBIGUOUS", "unexpected: {err}");
    assert!(err.msg.contains("h"), "must name local candidate h: {}", err.msg);
    assert!(err.msg.contains("(@ 取示"), "must suggest (@ 取示 ...): {}", err.msg);

    // By contrast, an unrelated rigid class `{{k : 别类 _}}` does NOT block resolving `示类 数` to `数示`:
    // it must NOT return `E-GEN-INST-AMBIGUOUS` (only the lambda's own `_` remains unsolved at boundary).
    let src_unrelated = "\
篇 LOCMETA2 「异类不阻」 「UnrelatedClassOk」。
立型 示类 (A : Type 0) : 理境 | 构 示证 (A : Type 0) : 示类 A。
立型 别类 (A : Type 0) : 理境 | 构 别证 (A : Type 0) : 别类 A。
典例 数示 : 示类 数 := 示证 数。
律曰 取示 {A : Type 0} {{h : 示类 A}} (x : A) : 示类 A 证 := h。
律曰 好调 : 示类 数 证 :=
  (λ {{k : 别类 _}} => 取示 数零) (别证 数)。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let err2 = s2
        .compile(src_unrelated)
        .expect_err("lambda's own unsolved `_` still surfaces as E-GEN-UNSOLVED-META");
    assert_eq!(err2.code, "E-GEN-UNSOLVED-META", "unrelated rigid class must not trigger E-GEN-INST-AMBIGUOUS: {err2}");
}
