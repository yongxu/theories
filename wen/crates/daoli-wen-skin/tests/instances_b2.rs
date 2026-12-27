//! Integration tests for Tier B2 bounded acyclic canonical instance chaining
//! (`{{x : T}}` + `典例` / `inst_def`, `MAX_INST_DEPTH = 8`, `MAX_INST_NODES = 64`,
//! `MAX_INST_CANDIDATES = 32`, and strict diamond `def_eq_ground` coherence).

extern crate alloc;

use daoli_wen_skin::classical::general::instances::{InstanceEntry, InstanceTable};
use daoli_wen_skin::classical::general::{
    compare_bundles, GeneralSession, InstanceSnapshot, MAX_INST_CANDIDATES, MAX_INST_DEPTH,
    MAX_INST_NODES,
};
use daoli_wen_ti::Reach;

#[test]
fn b2_caps_exported_with_expected_values() {
    assert_eq!(MAX_INST_DEPTH, 8);
    assert_eq!(MAX_INST_NODES, 64);
    assert_eq!(MAX_INST_CANDIDATES, 32);
}

#[test]
fn decidability_1hop_and_2hop_chaining_pure_li_dual_edition() {
    let src = "\
篇 DECCHAIN 「可判链」 「DecChain」。
引 通用记法。

定义 判合 {P : 理境} {Q : 理境} {{hP : 可判 P}} {{hQ : 可判 Q}} : 可判 (P ∧ Q) :=
  析 hP 归 (λ (_ : 可判 P) => 可判 (P ∧ Q)) {
    | 可判非 (np) => 可判非 (P ∧ Q) (λ (pq : P ∧ Q) => np (合左 P Q pq))
    | 可判是 (p) =>
      析 hQ 归 (λ (_ : 可判 Q) => 可判 (P ∧ Q)) {
        | 可判非 (nq) => 可判非 (P ∧ Q) (λ (pq : P ∧ Q) => nq (合右 P Q pq))
        | 可判是 (q) => 可判是 (P ∧ Q) (合立 P Q p q)
      }
  }。

定义 判非 {P : 理境} {{hP : 可判 P}} : 可判 (¬ P) :=
  析 hP 归 (λ (_ : 可判 P) => 可判 (¬ P)) {
    | 可判非 (np) => 可判是 (¬ P) np
    | 可判是 (p) => 可判非 (¬ P) (λ (np : ¬ P) => np p)
  }。

典例 可判合 {P : 理境} {Q : 理境} {{hP : 可判 P}} {{hQ : 可判 Q}} : 可判 (P ∧ Q) :=
  (@ 判合) P Q hP hQ。

典例 可判非例 {P : 理境} {{hP : 可判 P}} : 可判 (¬ P) :=
  (@ 判非) P hP。

典例 可判真 : 可判 真 := 可判是 真 真立。
典例 可判空 : 可判 空 := 可判非 空 (λ (e : 空) => e)。

定义 取判 {P : 理境} {{h : 可判 P}} : 可判 P := h。

定义 测一跳 : 可判 (真 ∧ 空) := 取判。
定义 测二跳 : 可判 ((真 ∧ 真) ∧ ¬ 空) := 取判。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let b = s.compile(src).expect("1-hop and 2-hop decidability chaining should compile");
    let ch = &b.chapters[0];
    assert_eq!(ch.wall_bits, 0, "pure Li wall required");
    assert!(ch.dual_edition_verified, "dual edition bit-identity required");
    assert!(
        b.active_instances
            .iter()
            .any(|i| i.signature.contains("{{hP :") && i.signature.contains("可判 P")),
        "expected instance signature with `{{{{hP : 可判 P}}}}`, got: {:?}",
        b.active_instances
    );
}

#[test]
fn generic_container_3hop_eq_dec_chaining() {
    let src = "\
篇 EQCHAIN 「容器判等链」 「EqDecChain」。
引 通用记法。

立型 相等判 (A : Type 0) : Type 0
  | 构 造判 (f : A → A → 然否) : 相等判 A。

定义 然同 (a : 然否) (b : 然否) : 然否 :=
  析 a 归 (λ (_ : 然否) => 然否) {
    | 真然 () => b
    | 假然 () => 然反 b
  }。

定义 然与 (a : 然否) (b : 然否) : 然否 :=
  析 a 归 (λ (_ : 然否) => 然否) {
    | 真然 () => b
    | 假然 () => 假然
  }。

定义 数同 : 数 → 数 → 然否 :=
  λ (m : 数) =>
    (@ 数归 1) (λ (_ : 数) => 数 → 然否)
      (λ (n : 数) => 析 n 归 (λ (_ : 数) => 然否) { | 数零 () => 真然 | 数继 (_) => 假然 })
      (λ (_ : 数) (ih : 数 → 然否) (n : 数) =>
        析 n 归 (λ (_ : 数) => 然否) { | 数零 () => 假然 | 数继 (k) => ih k })
      m。

典例 判数 : 相等判 数 := 造判 数 数同。
典例 判然 : 相等判 然否 := 造判 然否 然同。

典例 判积 {A : Type 0} {B : Type 0} {{hA : 相等判 A}} {{hB : 相等判 B}} : 相等判 ((@ 积 0 0) A B) :=
  造判 ((@ 积 0 0) A B) (λ (p : (@ 积 0 0) A B) (q : (@ 积 0 0) A B) =>
    拆 p 得 (a1, b1);
    拆 q 得 (a2, b2);
    析 hA 归 (λ (_ : 相等判 A) => 然否) {
      | 造判 (fA) =>
        析 hB 归 (λ (_ : 相等判 B) => 然否) {
          | 造判 (fB) => 然与 (fA a1 a2) (fB b1 b2)
        }
    })。

定义 测同 {A : Type 0} {{h : 相等判 A}} (x : A) (y : A) : 然否 :=
  析 h 归 (λ (_ : 相等判 A) => 然否) { | 造判 (f) => f x y }。

定义 样例一 : (@ 积 0 0) 数 ((@ 积 0 0) 数 然否) :=
  积立 数 ((@ 积 0 0) 数 然否) 数零 (积立 数 然否 数零 真然)。

定义 样例二 : (@ 积 0 0) 数 ((@ 积 0 0) 数 然否) :=
  积立 数 ((@ 积 0 0) 数 然否) 数零 (积立 数 然否 (数继 数零) 真然)。

定义 判嵌套 : 然否 := 测同 样例一 样例二。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let b = s.compile(src).expect("3-hop container EqDec chaining should compile");
    let ch = &b.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
}

#[test]
fn dependent_subgoal_chaining_substitutes_earlier_witness() {
    // `{{h2 : C2 A h1}}` depends on the resolved witness of `{{h1 : C1 A}}`.
    let src = "\
篇 DEPCHAIN 「依赖子目标链」 「DepSubgoalChain」。
立型 甲类 (A : Type 0) : Type 0
  | 构 甲构 (v : A) : 甲类 A。

立型 乙类 (A : Type 0) (x : 甲类 A) : Type 0
  | 构 乙构 (w : A) : 乙类 A x。

立型 丙类 (A : Type 0) : Type 0
  | 构 丙构 (u : A) : 丙类 A。

典例 甲数 : 甲类 数 := 甲构 数 数零。
典例 乙数 : 乙类 数 甲数 := 乙构 数 甲数 (数继 数零)。

典例 合丙 {A : Type 0} {{h1 : 甲类 A}} {{h2 : 乙类 A h1}} : 丙类 A :=
  析 h2 归 (λ (_ : 乙类 A h1) => 丙类 A) {
    | 乙构 (w) => 丙构 A w
  }。

定义 取丙 {A : Type 0} {{h : 丙类 A}} : 丙类 A := h。
定义 测丙 : 丙类 数 := 取丙。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let b = s.compile(src).expect("dependent subgoal chaining should compile");
    let ch = &b.chapters[0];
    assert_eq!(ch.wall_bits, 0);
    assert!(ch.dual_edition_verified);
}

#[test]
fn coherent_diamond_passes_via_def_eq_ground() {
    // Two distinct derivation paths (`左路(底)` and `右路(底)`) both reduce via
    // `def_eq_ground` to the same normal form `顶构 数零`.
    let src = "\
篇 DIACO 「一致菱形」 「CoherentDiamond」。
立型 底类 : Type 0 | 构 底构 : 底类。
立型 顶类 : Type 0 | 构 顶构 (v : 数) : 顶类。

典例 底例 : 底类 := 底构。
典例 左路 {{h : 底类}} : 顶类 := 顶构 (数加 数零 数零)。
典例 右路 {{h : 底类}} : 顶类 := 顶构 数零。

定义 取顶 {{h : 顶类}} : 顶类 := h。
定义 测菱 : 顶类 := 取顶。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let b = s.compile(src).expect("coherent diamond reducing to same def_eq_ground witness must pass");
    assert_eq!(b.chapters[0].wall_bits, 0);
    assert!(b.chapters[0].dual_edition_verified);
}

#[test]
fn incoherent_diamond_rejected_including_prop_and_escape_hatch_works() {
    // Two distinct Prop derivation paths MUST be rejected as `E-GEN-INST-AMBIGUOUS`
    // because `WenLiLaw` has no definitional proof irrelevance.
    let src_prop = "\
篇 DIAPROP 「命题菱形歧义」 「PropDiamondAmb」。
立型 底证 : 理境 | 构 底立 : 底证。
立型 顶证 : 理境 | 构 顶甲 : 顶证 | 构 顶乙 : 顶证。

典例 底例 : 底证 := 底立。
典例 路径甲 {{h : 底证}} : 顶证 := 顶甲。
典例 路径乙 {{h : 底证}} : 顶证 := 顶乙。

律曰 取顶 {{h : 顶证}} : 顶证 证 := h。
律曰 坏调 : 顶证 证 := 取顶。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src_prop).expect_err("incoherent Prop diamond must fail with E-GEN-INST-AMBIGUOUS");
    assert_eq!(err.code, "E-GEN-INST-AMBIGUOUS", "unexpected: {err}");
    assert!(err.msg.contains("路径甲") && err.msg.contains("路径乙"), "must name competing paths: {}", err.msg);
    assert!(err.msg.contains("底例"), "must include sub-derivation labels: {}", err.msg);
    assert!(err.msg.contains("(@ 取顶"), "must suggest escape hatch: {}", err.msg);

    // Explicit `(@ ...)` escape hatch bypasses diamond ambiguity and compiles cleanly.
    let src_esc = "\
篇 DIAPROP2 「命题菱形逃生」 「PropDiamondEsc」。
立型 底证 : 理境 | 构 底立 : 底证。
立型 顶证 : 理境 | 构 顶甲 : 顶证 | 构 顶乙 : 顶证。

典例 底例 : 底证 := 底立。
典例 路径甲 {{h : 底证}} : 顶证 := 顶甲。
典例 路径乙 {{h : 底证}} : 顶证 := 顶乙。

律曰 取顶 {{h : 顶证}} : 顶证 证 := h。
律曰 好调 : 顶证 证 := (@ 取顶) ((@ 路径乙) 底例)。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let b2 = s2.compile(src_esc).expect("(@ ...) escape hatch must bypass diamond ambiguity");
    assert!(b2.chapters[0].dual_edition_verified);

    // Subgoal ambiguity MUST propagate immediately and NOT be hidden behind another direct candidate.
    let src_sub_amb = "\
篇 SUBAMB 「子目标歧义上抛」 「SubgoalAmbPropagate」。
立型 子类 : 理境 | 构 子甲 : 子类 | 构 子乙 : 子类。
立型 母类 : 理境 | 构 母甲 : 母类 | 构 母乙 : 母类。

典例 子例甲 : 子类 := 子甲。
典例 子例乙 : 子类 := 子乙。
典例 母由子 {{h : 子类}} : 母类 := 母甲。
典例 母直 : 母类 := 母乙。

律曰 取母 {{h : 母类}} : 母类 证 := h。
律曰 坏调 : 母类 证 := 取母。
";
    let mut s3 = GeneralSession::with_bootstrap().unwrap();
    let err3 = s3.compile(src_sub_amb).expect_err("ambiguous subgoal must propagate immediately");
    assert_eq!(err3.code, "E-GEN-INST-AMBIGUOUS", "must not hide subgoal ambiguity: {err3}");
}

#[test]
fn cyclic_instances_terminate_cleanly_with_or_without_base() {
    // 1. Only cyclic instance → terminates cleanly with `E-GEN-NO-INSTANCE` noting cycle.
    let src_only_cycle = "\
篇 CYC1 「纯环」 「CycleOnly」。
立型 环类 (A : Type 0) : 理境 | 构 环构 : 环类 A。
典例 自环 {A : Type 0} {{h : 环类 A}} : 环类 A := h。
律曰 取环 {A : Type 0} {{h : 环类 A}} : 环类 A 证 := h。
律曰 坏调 : 环类 数 证 := 取环。
";
    let mut s1 = GeneralSession::with_bootstrap().unwrap();
    let err1 = s1.compile(src_only_cycle).expect_err("purely cyclic instance must fail cleanly");
    assert_eq!(err1.code, "E-GEN-NO-INSTANCE", "unexpected: {err1}");
    assert!(err1.msg.contains("循环"), "diagnostic should mention cycle pruning: {}", err1.msg);

    // 2. Cyclic instance + unique finite base instance → prunes cyclic branch, resolves base!
    let src_cycle_plus_base = "\
篇 CYC2 「环配底」 「CycleWithBase」。
立型 环类 (A : Type 0) : 理境 | 构 环构 : 环类 A。
典例 自环 {A : Type 0} {{h : 环类 A}} : 环类 A := h。
典例 底环 : 环类 数 := 环构 数。
律曰 取环 {A : Type 0} {{h : 环类 A}} : 环类 A 证 := h。
律曰 好调 : 环类 数 证 := 取环。
";
    let mut s2 = GeneralSession::with_bootstrap().unwrap();
    let b2 = s2.compile(src_cycle_plus_base).expect("cyclic branch must be pruned so unique finite base wins");
    assert_eq!(b2.chapters[0].wall_bits, 0);
    assert!(b2.chapters[0].dual_edition_verified);
}

#[test]
fn depth_cap_exceeded_fails_closed_with_inst_limit() {
    // Non-cyclic chain of depth 9 (> MAX_INST_DEPTH = 8) MUST fail closed with E-GEN-INST-LIMIT.
    let mut src = String::from("篇 DEEP 「超深」 「DepthLimit」。\n");
    for i in 0..=9 {
        src.push_str(&format!("立型 阶类{i} : 理境 | 构 阶构{i} : 阶类{i}。\n"));
    }
    src.push_str("典例 底层 : 阶类0 := 阶构0。\n");
    for i in 1..=9 {
        let prev = i - 1;
        src.push_str(&format!(
            "典例 升层{i} {{{{h : 阶类{prev}}}}} : 阶类{i} := 阶构{i}。\n"
        ));
    }
    src.push_str("律曰 取九 {{h : 阶类9}} : 阶类9 证 := h。\n");
    src.push_str("律曰 坏调 : 阶类9 证 := 取九。\n");

    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(&src).expect_err("depth 9 chain must fail closed with E-GEN-INST-LIMIT");
    assert_eq!(err.code, "E-GEN-INST-LIMIT", "unexpected: {err}");
    assert!(err.msg.contains("深度") || err.msg.contains("8"), "{}", err.msg);

    // By contrast, depth 8 (== MAX_INST_DEPTH) succeeds cleanly!
    let mut src_ok = String::from("篇 DEEP8 「满深」 「DepthMaxOk」。\n");
    for i in 0..=8 {
        src_ok.push_str(&format!("立型 阶类{i} : 理境 | 构 阶构{i} : 阶类{i}。\n"));
    }
    src_ok.push_str("典例 底层 : 阶类0 := 阶构0。\n");
    for i in 1..=8 {
        let prev = i - 1;
        src_ok.push_str(&format!(
            "典例 升层{i} {{{{h : 阶类{prev}}}}} : 阶类{i} := 阶构{i}。\n"
        ));
    }
    src_ok.push_str("律曰 取八 {{h : 阶类8}} : 阶类8 证 := h。\n");
    src_ok.push_str("律曰 好调 : 阶类8 证 := 取八。\n");

    let mut s_ok = GeneralSession::with_bootstrap().unwrap();
    let b_ok = s_ok.compile(&src_ok).expect("depth 8 chain (== MAX_INST_DEPTH) should succeed");
    assert!(b_ok.chapters[0].dual_edition_verified);
}

#[test]
fn unsolved_implicit_param_on_chaining_inst_fails_closed() {
    // `{B : Type 0}` does NOT appear in the conclusion `目类 A`, so no `outParam` guessing is allowed.
    let src = "\
篇 UNSOLVED 「未解隐参」 「UnsolvedImplicit」。
立型 源类 (B : Type 0) : 理境 | 构 源构 : 源类 B。
立型 目类 (A : Type 0) : 理境 | 构 目构 : 目类 A。

典例 源数 : 源类 数 := 源构 数。
典例 坏链 {A : Type 0} {B : Type 0} {{h : 源类 B}} : 目类 A := 目构 A。

律曰 取目 {A : Type 0} {{h : 目类 A}} : 目类 A 证 := h。
律曰 坏调 : 目类 数 证 := 取目。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src).expect_err("unsolved implicit {B} on chaining 典例 must fail closed");
    assert_eq!(err.code, "E-GEN-UNSOLVED-META", "unexpected: {err}");
}

#[test]
fn interleaved_forall_binders_and_cross_chapter_rollback_and_hash() {
    // 1. Cross-chapter chaining via `续篇` + `引` + interleaved `{A}` / `{{h}}` inside `ty`.
    let ch1 = "\
篇 CH1 「底篇」 「BaseCh」。
立型 基类 (A : Type 0) : 理境 | 构 基构 : 基类 A。
立型 扩类 (A : Type 0) : 理境 | 构 扩构 : 扩类 A。
典例 基数 : 基类 数 := 基构 数。
典例 扩由基 : ∀ {A : Type 0} {{h : 基类 A}}, 扩类 A := λ {A : Type 0} {{h : 基类 A}} => 扩构 A。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    s.compile(ch1).expect("chapter 1 compiles");
    assert_eq!(s.instances().len(), 2);

    // Rollback on error inside a chaining chapter must NOT leak newly registered chaining `典例`.
    let bad_ch2 = "\
续篇 CH2BAD 「败篇」 「BadCh」。
立型 终类 (A : Type 0) : 理境 | 构 终构 : 终类 A。
典例 漏链 {A : Type 0} {{h : 扩类 A}} : 终类 A := 终构 A。
律曰 崩 : 终类 数 证 := 不存在。
";
    assert!(s.compile(bad_ch2).is_err());
    assert_eq!(s.instances().len(), 2, "rollback must drop leaked chaining 典例");

    // Valid continuation chapter importing CH1 and chaining 2 hops across chapter boundary.
    let ch2 = "\
续篇 CH2 「续篇」 「ContCh」。
引 CH1。
立型 终类 (A : Type 0) : 理境 | 构 终构 : 终类 A。
典例 终由扩 {A : Type 0} {{h : 扩类 A}} : 终类 A := 终构 A。
律曰 取终 {A : Type 0} {{h : 终类 A}} : 终类 A 证 := h。
律曰 调终 : 终类 数 证 := 取终。
";
    let b = s.compile(ch2).expect("cross-chapter chaining should succeed");
    assert_eq!(b.chapters.len(), 2);
    assert!(b.chapters[1].dual_edition_verified);
    assert_eq!(b.chapters[1].wall_bits, 0);

    // 2. `InstanceTable::extend_exported` preserves `instance_mask` & `has_instance_params`
    // and filters strictly to `Reach::Out`.
    let mut src_tbl = InstanceTable::new();
    src_tbl.register(InstanceEntry {
        name: String::from("外链"),
        en_name: String::from("out_chain"),
        class_head: Some(String::from("扩类")),
        reach: Reach::Out,
        has_instance_params: true,
        implicit_mask: vec![true, true],
        instance_mask: vec![false, true],
        signature: String::from("{A : Type 0} {{h : 基类 A}} : 扩类 A"),
    });
    src_tbl.register(InstanceEntry {
        name: String::from("内链"),
        en_name: String::from("in_chain"),
        class_head: Some(String::from("扩类")),
        reach: Reach::In,
        has_instance_params: true,
        implicit_mask: vec![true, true],
        instance_mask: vec![false, true],
        signature: String::from("{A : Type 0} {{h : 基类 A}} : 扩类 A"),
    });
    let mut dst_tbl = InstanceTable::new();
    dst_tbl.extend_exported(src_tbl.entries());
    assert_eq!(dst_tbl.len(), 1);
    assert_eq!(dst_tbl.entries()[0].instance_mask, vec![false, true]);
    assert!(dst_tbl.entries()[0].has_instance_params);

    // 3. `surface_conventions_sha256` zero-drift when empty vs diff when non-empty.
    let mut sa1 = GeneralSession::with_bootstrap().unwrap();
    let ba1 = sa1.compile("篇 EMPTY 「无典例」 「NoInst」。\n立型 空类 : 理境 | 构 空构 : 空类。\n").unwrap();
    let mut sa2 = GeneralSession::with_bootstrap().unwrap();
    let ba2 = sa2.compile("篇 EMPTY 「无典例」 「NoInst」。\n立型 空类 : 理境 | 构 空构 : 空类。\n").unwrap();
    assert!(ba1.active_instances.is_empty());
    assert_eq!(ba1.surface_conventions_sha256(), ba2.surface_conventions_sha256());

    let mut ba_diff = ba1.clone();
    ba_diff.active_instances.push(InstanceSnapshot {
        name: String::from("扩由基"),
        en_name: String::from("ext_from_base"),
        class_head: String::from("扩类"),
        reach_out: true,
        signature: String::from("{A : Type 0} {{h : 基类 A}} : 扩类 A"),
    });
    assert_ne!(ba1.surface_conventions_sha256(), ba_diff.surface_conventions_sha256());
    let cmp = compare_bundles(&ba1, &ba_diff);
    assert!(cmp.same_faces && cmp.same_roots && cmp.kernel_identical_but_surface_divergent);
}

#[test]
fn ambiguous_level_unification_fails_closed_instead_of_skipping_candidate() {
    // `max(?u, ?v) = max(w1, w2)` admits two distinct level solutions (`E-GEN-AMBIGUOUS`).
    // Rule A1 must fail closed with `E-GEN-INST-AMBIGUOUS` naming `歧例` rather than
    // silently skipping it and letting a subsequent candidate `直例` win.
    let src = "\
篇 MAXAMB 「阶歧义」 「MaxLevelAmb」。
立型 阶类 设阶 w : 理境 | 构 阶构 : 阶类。
典例 歧例 设阶 u v : (@ 阶类 (大 u v)) := (@ 阶构 (大 u v))。
典例 直例 设阶 w : (@ 阶类 w) := (@ 阶构 w)。
律曰 取阶 设阶 w {{h : (@ 阶类 w)}} (x : (@ 阶类 w)) : (@ 阶类 w) 证 := h。
律曰 坏调 设阶 w1 w2 (x : (@ 阶类 (大 w1 w2))) : (@ 阶类 (大 w1 w2)) 证 := 取阶 x。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s
        .compile(src)
        .expect_err("ambiguous max-level unification must fail closed as E-GEN-INST-AMBIGUOUS");
    assert_eq!(err.code, "E-GEN-INST-AMBIGUOUS", "unexpected: {err}");
    assert!(err.msg.contains("歧例"), "must name candidate 歧例: {}", err.msg);
    assert!(err.msg.contains("(@ 取阶"), "must suggest (@ 取阶 ...) escape hatch: {}", err.msg);
}

#[test]
fn prop_diamond_conflict_explains_no_proof_irrelevance() {
    let src = "\
篇 PROPDIAM 「Prop菱形」 「PropDiamond」。
立型 徽|Badge : 理境 | 构 徽甲|Badge.a : 徽 | 构 徽乙|Badge.b : 徽。
典例 例甲 : 徽 := 徽甲。
典例 例乙 : 徽 := 徽乙。
律曰 需徽 {{h : 徽}} (p : 徽) : 徽 证 := h。
律曰 试冲突 (p : 徽) : 徽 证 := 需徽 p。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let err = s.compile(src).expect_err("distinct Prop proofs must fail closed");
    assert_eq!(err.code, "E-GEN-INST-AMBIGUOUS", "unexpected: {err}");
    assert!(
        err.msg.contains("Prop") && err.msg.contains("证明无关性"),
        "diagnostic should explain lack of definitional proof irrelevance: {}",
        err.msg
    );
}

#[test]
fn acc_large_elim_works_end_to_end_in_gwen() {
    let src = "\
篇 ACCDEMO 「可达大消去」 「AccDemo」。
引 通用记法。
立型 可达|Acc 归 可达归|Acc.rec 设阶 u (A : Type u) (r : A → A → 理境) : A → 理境
  | 构 可达立|Acc.intro (x : A) (h : ∀ (y : A), r y x → 可达 A r y) : 可达 A r x。
定义 取值|extract_val (r : 数 → 数 → 理境) (n : 数) (a : 可达 数 r n) : 数 :=
  析 a 归 (λ (k : 数) (_ : 可达 数 r k) => 数) {
    | 可达立 (x, _h) => x
  }。
律曰 取值算|extract_computes (r : 数 → 数 → 理境) (n : 数)
  (h : ∀ (y : 数), r y n → 可达 数 r y) :
  取值 r n (可达立 数 r n h) = n
  证 := 反。
";
    let mut s = GeneralSession::with_bootstrap().unwrap();
    let b = s.compile(src).expect("Acc large elimination into Type 0 must work in .gwen");
    assert_eq!(b.chapters[0].wall_bits, 0);
    assert!(b.chapters[0].dual_edition_verified);
}
