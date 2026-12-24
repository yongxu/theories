//! Independent `daoli-goal` negative controls (`G-ATK-1..4`) and positive goal-syntax parity tests.

use daoli_goal::{
    encode_goal_bundle, encode_goal_bundle_with_guitu, GuituEntry, GuituKind, PRELUDE_DCERT,
};
use daoli_kernel::{
    decode_dcert, encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput,
    KernelBudget, KernelError, Level, RoleSlot, TaintEffect, Term,
};

fn replace_root_decl(bundle: &mut CertBundle, f: impl FnOnce(&mut DeclInput)) {
    for d in &mut bundle.decls {
        let id = match d {
            DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
            _ => continue,
        };
        if id == bundle.root_id {
            f(d);
            return;
        }
    }
    panic!("root decl {} not found", bundle.root_id);
}

#[test]
fn prelude_dcert_decodes_expected_ids_1_to_35() {
    let (bundle, _) = decode_dcert(PRELUDE_DCERT, &mut KernelBudget::default()).unwrap();
    assert_eq!(bundle.root_id, 35);
    let ids: Vec<u32> = bundle
        .decls
        .iter()
        .map(|d| match d {
            DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
            DeclInput::Inductive(i) => i.id,
            DeclInput::Offer { id, .. } | DeclInput::Reading { id, .. } => *id,
        })
        .collect();
    assert_eq!(ids, vec![1, 10, 14, 15, 16, 20, 23, 25, 28, 31, 35]);
}

#[test]
fn g_atk_1_altered_theorem_conclusion_rejected() {
    let src = r#"
prelude;
theorem t_id : forall (P : Prop), P -> P := by {
  intro P h;
  exact h;
};
"#;
    let goal_bytes = encode_goal_bundle(src).unwrap();
    let (mut bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    let alt_ty = Term::pi_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::pi_clean(RoleSlot::Premise, Term::var(0), Term::const_simple(25)),
    );
    let alt_proof = Term::lam_clean(
        RoleSlot::Domain,
        Term::prop(),
        Term::lam_clean(RoleSlot::Premise, Term::var(0), Term::const_simple(26)),
    );
    replace_root_decl(&mut bundle, |d| {
        if let DeclInput::Thm { ty, proof, .. } = d {
            *ty = alt_ty;
            *proof = alt_proof;
        }
    });
    let tampered_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn g_atk_2_tampered_s2_offer_and_goal_mismatch_rejected() {
    let src = r#"
prelude;
offer shengsheng (id := 1) : "keep future open";
offer alt (id := 2) : "alt";
def tainted_helper [S2@1] : DBool := btrue;
theorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by {
  exact (let _ := tainted_helper in DEq.refl btrue);
};
"#;
    let goal_bytes = encode_goal_bundle(src).unwrap();
    let (mut bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    let s2_2 = TaintEffect::s2([2].into_iter().collect());
    for d in &mut bundle.decls {
        if let DeclInput::Def {
            id,
            declared_eff,
            ..
        } = d
        {
            if *id == 40 {
                *declared_eff = s2_2.clone();
            }
        }
    }
    replace_root_decl(&mut bundle, |d| {
        if let DeclInput::Thm {
            declared_eff,
            proof,
            ..
        } = d
        {
            *declared_eff = s2_2;
            *proof = Term::let_in(
                Term::const_simple(1),
                Term::const_simple(40),
                Term::app(
                    Term::app(Term::const_with(21, vec![Level::one()], vec![]), Term::const_simple(1)),
                    Term::const_simple(3),
                ),
            );
        }
    });
    let tampered_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn g_atk_3_swapped_ctor_arg_or_binder_order_rejected() {
    let orig = r#"
prelude;
inductive Pair (A B : Type) : Type where
| mk (fst : A) (snd : B) : Pair A B;
theorem pair_ok : DEq (Type 0) (Pair DBool DNat) (Pair DBool DNat) := by {
  rfl;
};
"#;
    let swapped = r#"
prelude;
inductive Pair (A B : Type) : Type where
| mk (fst : B) (snd : A) : Pair A B;
theorem pair_ok : DEq (Type 0) (Pair DBool DNat) (Pair DBool DNat) := by {
  rfl;
};
"#;
    let goal_bytes = encode_goal_bundle(orig).unwrap();
    let (mut swapped_bundle, _) =
        decode_dcert(&encode_goal_bundle(swapped).unwrap(), &mut KernelBudget::default()).unwrap();
    replace_root_decl(&mut swapped_bundle, |d| {
        if let DeclInput::Thm { proof, .. } = d {
            let pair_app = Term::app(
                Term::app(Term::const_simple(40), Term::const_simple(1)),
                Term::const_simple(10),
            );
            *proof = Term::app(
                Term::app(Term::const_with(21, vec![Level::succ(Level::one())], vec![]), Term::type0()),
                pair_app,
            );
        }
    });
    let tampered_bytes = encode_dcert(&swapped_bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn g_atk_4_mutated_universe_constraints_or_guitu_stub_rejected() {
    // Part A: Mutated universe level constraints on root theorem
    let poly_src = r#"
prelude;
theorem poly_u.{u} : DEq.{u + 2} (Sort (u + 1)) (Sort u) (Sort u) := by {
  rfl;
};
"#;
    let goal_bytes = encode_goal_bundle(poly_src).unwrap();
    let (mut bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    replace_root_decl(&mut bundle, |d| {
        if let DeclInput::Thm {
            level_constraints,
            proof,
            ..
        } = d
        {
            level_constraints.push((0, Level::one()));
            *proof = Term::app(
                Term::app(
                    Term::const_with(21, vec![Level::succ(Level::succ(Level::Param(0)))], vec![]),
                    Term::sort(Level::succ(Level::Param(0))),
                ),
                Term::sort(Level::Param(0)),
            );
        }
    });
    let tampered_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");

    // Part B: Mutated 归图 stub signature vs original 归图 goal
    let hilbert = GuituEntry {
        symbol: String::from("Hilbert"),
        kind: GuituKind::DomainStub,
        register: String::from("理"),
        role: String::from("影"),
        dep_tier: String::from("Mathlib"),
        expr: String::from("域桩(内积完备线性空间)"),
        host_lean_only: true,
    };
    let g_src = r#"
prelude;
归图 Hilbert : Type 0 := 域桩("内积完备线性空间");
theorem hilbert_refl : DEq (Type 0) Hilbert Hilbert := by { rfl; };
"#;
    let g_goal = encode_goal_bundle_with_guitu(g_src, &[hilbert.clone()]).unwrap();
    let (mut g_bundle, _) = decode_dcert(&g_goal, &mut KernelBudget::default()).unwrap();
    for d in &mut g_bundle.decls {
        if let DeclInput::Def { name, ty, val, .. } = d {
            if name == "Hilbert" {
                *ty = Term::sort(Level::succ(Level::one()));
                *val = Term::type0();
            }
        }
    }
    replace_root_decl(&mut g_bundle, |d| {
        if let DeclInput::Thm { ty, proof, .. } = d {
            let type1 = Term::sort(Level::succ(Level::one()));
            *ty = Term::app(
                Term::app(
                    Term::app(
                        Term::const_with(20, vec![Level::succ(Level::succ(Level::one()))], vec![]),
                        type1.clone(),
                    ),
                    Term::const_simple(40),
                ),
                Term::const_simple(40),
            );
            *proof = Term::app(
                Term::app(
                    Term::const_with(21, vec![Level::succ(Level::succ(Level::one()))], vec![]),
                    type1,
                ),
                Term::const_simple(40),
            );
        }
    });
    let g_tampered = encode_dcert(&g_bundle, &mut KernelBudget::default()).unwrap();
    let g_err = verify_dcert_against_goal_bundle(
        &g_tampered,
        &g_goal,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(g_err, KernelError::CertRootGoalMismatch);
    assert_eq!(g_err.code(), "E-CERT-ROOT-MISMATCH");

    let bad_empty = encode_goal_bundle("prelude; 归图 Hilbert : Type 0 := 域桩(\"\");");
    assert_eq!(bad_empty.unwrap_err().code, "E-GUITU-UNANCHORED");
    let bad_card = GuituEntry {
        register: String::new(),
        ..hilbert
    };
    assert_eq!(
        encode_goal_bundle_with_guitu("prelude; theorem t : DTrue := DTrue.intro;", &[bad_card])
            .unwrap_err()
            .code,
        "E-GUITU-MISSING"
    );
}

#[test]
fn positive_regression_and_struct_class_syntax() {
    for src in [
        "prelude; def poly_id {A : Type} (x : A) : A := x; theorem poly_id_true : DEq DBool (poly_id btrue) btrue := by { rfl; };",
        "序; 术 恒等 {甲 : Type} (乙 : 甲) : 甲 := 乙; 律 恒等真 [理] : 恒等 btrue 同于 btrue := 证 { 自反 };",
        "prelude; offer shengsheng (id := 1) : \"open\"; def tainted_bool [S2@1] : DBool := btrue; theorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by { exact (let _ := tainted_bool in DEq.refl btrue); };",
        "序; 构 Pair : Type := (fst : DBool) (snd : DNat); 律 pair_fst : DEq DBool (Pair.fst (Pair.mk btrue 0)) btrue := 证 { 自反 };",
        "序; 类 Carrier : Type 1 := (carrier : Type); 律 cls_ok : DEq (Type 0) (Carrier.carrier (Carrier.mk DBool)) DBool := 证 { 自反 };",
    ] {
        let bytes = encode_goal_bundle(src).unwrap_or_else(|e| {
        let lines: Vec<_> = src.lines().collect();
        panic!("err: {:?}, lines={}", e, lines.len());
    });
        let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
        assert!(bundle.root_id >= 40);
    }
}

#[test]
fn challenger_regressions_cap_tactic_def_and_guitu_stubs() {
    use daoli_kernel::Stratum;

    // 1. Finding #2: huge numeric literal hits budget cap cleanly instead of OOM/stack overflow.
    let num_err = encode_goal_bundle("prelude; theorem big : DEq DNat 100000 100000 := by { rfl; };")
        .unwrap_err();
    assert_eq!(num_err.code, "E-LIMIT:MEMORY_BUDGET");

    // 2. Finding #3: non-root `def := by { exact e; }` works, other non-root tactic defs fail cleanly.
    let ok_tactic_def = encode_goal_bundle(
        "prelude; def h : DBool := by { exact btrue; }; theorem t : DEq DBool h btrue := by { rfl; };",
    )
    .unwrap();
    let (td_bundle, _) = decode_dcert(&ok_tactic_def, &mut KernelBudget::default()).unwrap();
    assert!(td_bundle.root_id >= 41);

    let bad_tactic_def = encode_goal_bundle(
        "prelude; def h : DEq DBool btrue btrue := by { rfl; }; theorem t : DTrue := DTrue.intro;",
    )
    .unwrap_err();
    assert_eq!(bad_tactic_def.code, "E-GOAL-NONROOT-TACTIC-DEF");

    // 3. Finding #4: `U`/`公` rejected, `S3`/`S3_EmptyDyn`/`向` keep S3 (never S1), `Type 1` stub works, S1 laundering fails.
    let base_stub = GuituEntry {
        symbol: String::from("Stub"),
        kind: GuituKind::DomainStub,
        register: String::from("理"),
        role: String::from("影"),
        dep_tier: String::from("Mathlib"),
        expr: String::from("域桩(anchor)"),
        host_lean_only: true,
    };
    for (tier, reg) in [("U", "理"), ("Mathlib", "公")] {
        let g = GuituEntry {
            dep_tier: String::from(tier),
            register: String::from(reg),
            ..base_stub.clone()
        };
        let err = encode_goal_bundle_with_guitu("prelude; theorem t : DTrue := DTrue.intro;", &[g])
            .unwrap_err();
        assert_eq!(err.code, "E-READ-IMPORT");
    }

    for (tier, reg) in [("S3", "理"), ("S3_EmptyDyn", "理"), ("Mathlib", "向")] {
        let g = GuituEntry {
            dep_tier: String::from(tier),
            register: String::from(reg),
            ..base_stub.clone()
        };
        let bytes =
            encode_goal_bundle_with_guitu("prelude; theorem t : DTrue := DTrue.intro;", &[g])
                .unwrap();
        let (b, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
        let stub_decl = b
            .decls
            .iter()
            .find(|d| matches!(d, DeclInput::Def { name, .. } if name == "Stub"))
            .expect("Stub installed");
        match stub_decl {
            DeclInput::Def { declared_eff, .. } => assert_eq!(declared_eff.stratum, Stratum::S3),
            _ => unreachable!(),
        }
    }

    let type1_stub = encode_goal_bundle(
        "prelude; 归图 Space1 : Type 1 := 域桩(\"higher\"); theorem t : DEq (Type 1) Space1 Space1 := by { rfl; };",
    )
    .unwrap();
    let (t1b, _) = decode_dcert(&type1_stub, &mut KernelBudget::default()).unwrap();
    assert!(t1b.root_id >= 41);

    let s3_g = GuituEntry {
        dep_tier: String::from("S3"),
        register: String::from("向"),
        ..base_stub
    };
    let launder_err = encode_goal_bundle_with_guitu(
        "prelude; 归图 Stub [S1] : Type 0 := 域桩(\"anchor\"); theorem t : DTrue := DTrue.intro;",
        &[s3_g],
    )
    .unwrap_err();
    assert_eq!(launder_err.code, "E-FW2-TAINT-DROP");
}

#[test]
fn opus_p1_unbalanced_brackets_and_cumulative_alloc_guard() {
    // 1. Unclosed '(' inside theorem body cannot hide later invalid declarations.
    let e1 = encode_goal_bundle(
        "prelude; theorem Y : DTrue := by { exact (DTrue.intro; }; theorem T : DFalse := by { exact magic; };",
    )
    .unwrap_err();
    assert_eq!(e1.code, "E-ELAB-SYNTAX");

    // 2. Unbalanced '(' in offer params cannot hide later declarations.
    let e2 = encode_goal_bundle(
        "prelude; offer p ( ( ); theorem T : DTrue := by { exact DTrue.intro; };",
    )
    .unwrap_err();
    assert_eq!(e2.code, "E-ELAB-SYNTAX");

    // 3. Nested balanced parens in offer params work cleanly.
    let ok = encode_goal_bundle(
        "prelude; offer p (id (1)) : \"ok\"; theorem T : DTrue := DTrue.intro;",
    )
    .unwrap();
    let (b, _) = decode_dcert(&ok, &mut KernelBudget::default()).unwrap();
    assert!(b.root_id >= 40);

    // 4. Many 512 literals hit cumulative KernelBudget allocation limit instead of OOM.
    let mut big_src = String::from("prelude; ");
    for i in 0..550 {
        big_src.push_str(&format!("def n{i} : DNat := 512; "));
    }
    big_src.push_str("theorem t : DTrue := DTrue.intro;");
    let oom_err = encode_goal_bundle(&big_src).unwrap_err();
    assert_eq!(oom_err.code, "E-LIMIT:MEMORY_BUDGET");
}

#[test]
fn route_a_goal_script_boundaries_and_quotes() {
    let ok_quote = encode_goal_bundle(
        "prelude; offer W (id := 1) : 「生生」; def ΔR : DNat := 0; theorem T : DTrue := DTrue.intro;",
    )
    .unwrap();
    let (bundle, _) = decode_dcert(&ok_quote, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= 40);

    let err_unbal = encode_goal_bundle("prelude; offer W (id := 1) : 「生生; theorem T : DTrue := DTrue.intro;")
        .unwrap_err();
    assert_eq!(err_unbal.code, "E-ELAB-SYNTAX");
}

#[test]
fn wen3_classical_syntax_prelude_aliases_domains_qi_and_attacks() {
    // 1. All classical prelude aliases + X之Y + pipe-free 型/构 + 其 + 域 + bare 型 + 为 + 由...至... + multi-binder 凡 + 曰
    let pure_src = r#"
愿 生生 曰 「使未来常敞」。
读 未决之如 曰 「如未兆疑。」。
序。
域 主 客。
型 态 曰 存、亡。
型 文码 曰 铭 (字 为 数)、合 (甲 乙 为 文码)。
构 观界 曰 观 为 由 其 至 数、稳 为 由 其 至 然否。
构 经纬 曰 礼界 为 由 主 至 命、忍余 为 由 客 至 命。
名 恒存 为 态 曰 态之存。
名 零铭 为 文码 曰 文码之铭 数之零。
名 元观阶 为 型 曰 观界 数。
名 无为 为 数 曰 零。
名 以为 为 数 曰 加 无为 (继 零)。
名 布尔值 为 然否 曰 反 (兼 然 然否之否)。
名 π 为 由 数 至 数 曰 函 x => x。
律 礼忍相保 曰 凡 礼 忍 为 命，礼 即 忍 即 礼 证 入 礼 忍 证礼 证忍、确 证礼。
"#;
    let bytes = encode_goal_bundle(pure_src).expect("pure classical Wen in daoli-goal");
    let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= 40);

    // 2. Domain shadowing + selective omission + X之Y on prelude/struct projections
    let dom_src = r#"
序。
域 境。
名 泛用 为 型 曰 境。
型 境 曰 东、西。
名 实境 为 境 曰 境之东。
名 影零 (零 为 数) 为 数 曰 加 零 零。
构 观界 曰 观 为 由 其 至 数、稳 为 由 其 至 然否。
律 稳同 曰 凡 (f 为 由 数 至 数) (g 为 由 数 至 然否),
  同 (观界之稳 («观界.mk» f g) 零) (g 零) 证
  入 f g、自反。
"#;
    let dom_bytes = encode_goal_bundle(dom_src).expect("domain shadowing + struct projections");
    let (dom_bundle, _) = decode_dcert(&dom_bytes, &mut KernelBudget::default()).unwrap();
    assert!(dom_bundle.root_id >= 40);

    // 3. G-ATK: swapping 构 fields (`观` and `稳` swapped) in tampered cert against original goal rejected!
    let g_orig = r#"
序。
构 观界 曰 观 为 由 其 至 数、稳 为 由 其 至 然否。
律 观同 曰 同 型 (观界 数) (观界 数) 证 自反。
"#;
    let g_swap = r#"
序。
构 观界 曰 稳 为 由 其 至 然否、观 为 由 其 至 数。
律 观同 曰 同 型 (观界 数) (观界 数) 证 自反。
"#;
    let goal_bytes = encode_goal_bundle(g_orig).unwrap();
    let (mut swap_bundle, _) =
        decode_dcert(&encode_goal_bundle(g_swap).unwrap(), &mut KernelBudget::default()).unwrap();
    replace_root_decl(&mut swap_bundle, |d| {
        if let DeclInput::Thm { proof, .. } = d {
            let ty_app = Term::app(Term::const_simple(40), Term::const_simple(10));
            *proof = Term::app(
                Term::app(
                    Term::const_with(21, vec![Level::succ(Level::one())], vec![]),
                    Term::type0(),
                ),
                ty_app,
            );
        }
    });
    let tampered = encode_dcert(&swap_bundle, &mut KernelBudget::default()).unwrap();
    let mismatch = verify_dcert_against_goal_bundle(
        &tampered,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(mismatch, KernelError::CertRootGoalMismatch);

    // 4. FW2 / [读] negative controls in classical Wen inside daoli-goal
    let read_err = encode_goal_bundle(
        "序。\n读 未决之如 曰 「如未兆疑。」。\n名 漏读 为 数 曰 未决之如。\n律 终 曰 固 曰 固然。",
    )
    .unwrap_err();
    assert_eq!(read_err.code, "E-READ-IMPORT");

    let fw2_err = encode_goal_bundle(
        "序。\n愿 生生 曰 「使未来常敞」。\n名 高愿 [愿@1] 为 然否 曰 然。\n名 偷渡 [理] 为 然否 曰 令 _ := 高愿、然。\n律 终 曰 固 曰 固然。",
    )
    .unwrap_err();
    assert_eq!(fw2_err.code, "E-FW2-TAINT-DROP");
}

#[test]
fn wen6_m1_daoli_goal_parity_and_g_atk() {
    // 1. Multi-binder implicit `域`, scoped `域 ... 曰 { ... }`, `出域`, `[理×本]`, `≠`, and macros all decode in `daoli-goal`!
    let src = r#"
序。
域 {α 为 型} (β 为 型) (r 为 α → α → 命) 曰 {
  律 闭律 [理×本] 曰 凡 (p : α → 命) (x : α), 闭证 r p → 必 r p x → 观盲 r p p → 极核 r p x → 不蕴 p p 证 自反。
}
域 γ 为 型 曰
  律 域止 曰 凡 (n : γ), n ≠ n 证 自反。
止
域 δ 为 型。
出域。
律 终律 曰 凡 (P : 命), 商裂 (fun (x : 然否) => x) (fun (_ : 然否) => P) → P 证 自反。
"#;
    let bytes = encode_goal_bundle(src).expect("daoli-goal M1 syntax");
    let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= 40);

    // 2. G-ATK: macro semantic tampering (`Closed -> Closed` swapped with `NotEntails -> NotEntails`) rejected by kernel goal match!
    let g_box = r#"
序。
域 {α 为 型} (r 为 α → α → 命)。
律 宏靶 曰 凡 (p : α → 命), 闭证 r p → 闭证 r p 证 入 p h、确 h。
"#;
    let g_not_ent = r#"
序。
域 {α 为 型} (r 为 α → α → 命)。
律 宏靶 曰 凡 (p : α → 命), 不蕴 p p → 不蕴 p p 证 入 p h、确 h。
"#;
    let b1 = encode_goal_bundle(g_box).unwrap();
    let (mut b2, _) = decode_dcert(&encode_goal_bundle(g_not_ent).unwrap(), &mut KernelBudget::default()).unwrap();
    replace_root_decl(&mut b2, |d| {
        if let DeclInput::Thm { ty, proof, .. } = d {
            // `g_not_ent` has binders `({α : Type}, r, p, h : 不蕴 p p)` -> unwrap 3 binders, keep `Var(0)` for `h`!
            fn wrap_n_id(t: &Term, n: usize) -> Term {
                if n == 0 {
                    return Term::Var(0);
                }
                match t {
                    Term::Pi { role, dom_eff, dom, cod, .. } => Term::Lam {
                        role: *role,
                        dom_eff: dom_eff.clone(),
                        capture_eff: daoli_kernel::TaintEffect::clean_s1(),
                        dom: dom.clone(),
                        body: Box::new(wrap_n_id(cod, n - 1)),
                    },
                    _ => Term::Var(0),
                }
            }
            // Wait: `g_not_ent` has `{α : Type}`, `(p : α → 命)`, `(_ : 不蕴 p p)` (3 binders)!
            *proof = wrap_n_id(ty, 3);
        }
    });
    let tampered = encode_dcert(&b2, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(&tampered, &b1, &mut KernelBudget::default()).unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);

    // 3. Domain binder leakage out of scoped `域 ... 曰 { ... }` rejected by `daoli-goal`!
    let leak_err = encode_goal_bundle("序。\n域 γ 为 型 曰 { 律 内 曰 凡 (x : γ), x = x 证 自反。 }\n律 外 曰 凡 (x : γ), x = x 证 自反。").unwrap_err();
    assert_eq!(leak_err.code, "E-ELAB-UNKNOWN-IDENT");
}

#[test]
fn wen6_w2_domain_poly_and_anon_ctor_in_goal() {
    let src = r#"
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
构 Prod.{u,v} (A:Type u) (B:Type v):Type (max u v) 曰 fst:A、snd:B。
律 eq_subst.{u} {A:Type u} (P:A→命) {x y:A} (q:x=y) (hx:P x):P y 证 确 (@同之归.{succ u,0} A x (函 z _=>P z) hx y q)。
律 eq_symm.{u} {A:Type u} {x y:A} (q:x=y):y=x 证 确 (eq_subst (函 z=>z=x) q (自同 x))。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
律 ex_elim.{u} {α:Sort u} {P:α→命} {G:命} (e:Exists P) (k:凡 w:α,P w→G):G 证 确 (Exists.rec.{u} _ P (函 _=>G) k e)。
律 iff_refl (P:命):P↔P 证 确 ⟨(函 h=>h),(函 h=>h)⟩。
域.{u} {S:Type u} (R:S→S→命) 曰 {
  定 Box (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
  定 Closed (P:S→命):命 曰 凡 x:S,P x→Box R P x。
  律 box_mono (P Q:S→命) (s:凡 x:S,P x→Q x) (x:S) (b:Box R P x):Box R Q x 证 确 (函 y r=>s y (b y r))。
  律 box_antitone_rel (R':S→S→命) (f:凡 x y:S,R' x y→R x y) (P:S→命) (x:S) (b:Box R P x):Box R' P x 证 确 (函 y r=>b y (f x y r))。
  律 closed_iff_respects (P:S→命):Closed R P↔(凡 x y:S,R x y→P x→P y) 证 确 ⟨(函 h x y r a=>h x a y r),(函 h x a y r=>h x y r a)⟩。
  律 closed_antitone_rel (R':S→S→命) (f:凡 x y:S,R' x y→R x y) (P:S→命) (c:Closed R P):Closed R' P 证 确 (函 x a y r=>c x a y (f x y r))。
  律 Closed.not_entails (P T:S→命) (c:Closed R P) (e:凡 u:S,P u→T u) (u u0:S) (r:R u u0) (n:~T u0):~P u 证 确 (函 a=>n (e u0 (c u a u0 r)))。
  律 factorizing_cert_iff_closed (P:S→命):Exists (函 (c:S→命)=>Closed R c∧(凡 u:S,c u↔P u))↔Closed R P 证
    确 ⟨(函 e=>ex_elim e (函 c h x a y r=>(fstP (sndP h y)) ((fstP h) x ((sndP (sndP h x)) a) y r))),(函 c=>⟨P,c,(函 u=>iff_refl (P u))⟩)⟩。
  定 MonotoneOp (F:(S→命)→S→命):命 曰 凡 P Q:S→命,(凡 x:S,P x→Q x)→凡 x:S,F P x→F Q x。
  定 PostFixed (F:(S→命)→S→命) (K:S→命):命 曰 凡 x:S,K x→F K x。
  定 Gfp (F:(S→命)→S→命) (x:S):命 曰 Exists (函 (K:S→命)=>PostFixed F K∧K x)。
  律 gfp_greatest (F:(S→命)→S→命) (K:S→命) (p:PostFixed F K):凡 x:S,K x→Gfp F x 证 入 x a、确 ⟨K,p,a⟩。
  律 gfp_postfixed (F:(S→命)→S→命) (m:MonotoneOp F):PostFixed F (Gfp F) 证 入 x g、确 (ex_elim g (函 K h=>m K (Gfp F) (gfp_greatest F K (fstP h)) x ((fstP h) x (sndP h))))。
  定 guardBoxOp (g:S→命) (K:S→命) (x:S):命 曰 g x∧Box R K x。
  律 guardBoxOp_mono (g:S→命):MonotoneOp (guardBoxOp R g) 证 入 P Q s x b、确 ⟨fstP b,box_mono R P Q s x (sndP b)⟩。
  定 Diamond (P:S→命) (x:S):命 曰 Exists (函 (y:S)=>R x y∧P y)。
  律 diamond_mono (P Q:S→命) (s:凡 x:S,P x→Q x) (x:S) (d:Diamond R P x):Diamond R Q x 证 确 (ex_elim d (函 y h=>⟨y,fstP h,s y (sndP h)⟩))。
}
律 ParamIndep.pair_witness.{u,v} {D:Type u} {V:Type v} (l:D→V→命) (d:D) (v:V) (h:l d v):Exists (函 (p:Prod D V)=>l (Prod.fst p) (Prod.snd p)) 证
  确 ⟨⟨d,v⟩,h⟩。
"#;
    let bytes = encode_goal_bundle(src).unwrap();
    let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= 40);

    let nested_src = r#"
序。
域.{u} {S:Type u} (R:S→S→命) 曰 {
  定 Box (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
  定 Closed (P:S→命):命 曰 凡 x:S,P x→Box R P x。
  域 {P Q:S→命} (F:(S→命)→S→命) (K:S→命) 曰 {
    律 box_mono (s:凡 x:S,P x→Q x) (x:S) (b:Box R P x):Box R Q x 证 确 (函 y r=>s y (b y r))。
    域 (R':S→S→命) 曰 {
      律 box_antitone_rel (f:凡 x y:S,R' x y→R x y) (x:S) (b:Box R P x):Box R' P x 证 确 (函 y r=>b y (f x y r))。
      律 closed_antitone_rel (f:凡 x y:S,R' x y→R x y) (c:Closed R P):Closed R' P 证 确 (函 x a y r=>c x a y (f x y r))。
    }
    律 closed_iff_respects:Closed R P↔(凡 x y:S,R x y→P x→P y) 证 确 ⟨函 h x y r a=>h x a y r,函 h x a y r=>h x y r a⟩。
  }
}
"#;
    let nested_bytes = encode_goal_bundle(nested_src).unwrap();
    let (nested_bundle, _) = decode_dcert(&nested_bytes, &mut KernelBudget::default()).unwrap();
    assert!(nested_bundle.root_id >= 40);

    // Domain universe/binder isolation & WEN8 auto-universe rule:
    // - No-`.{...}` `律 outer (A:Type u)` auto-generalizes `u` cleanly in WEN8.
    // - Explicit universe list `律 outer.{v} (A:Type u)` or leaked scoped binder `(x:S)` must STILL reject!
    let auto_u_ok = encode_goal_bundle(
        "序。\n域.{u} (S:Type u) 曰 { 律 inner (x:S):x=x 证 确 自同。 }\n律 outer (A:Type u):A=A 证 确 自同。",
    )
    .expect("no-.{...} declaration should auto-generalize u in WEN8");
    let (auto_u_bundle, _) = decode_dcert(&auto_u_ok, &mut KernelBudget::default()).unwrap();
    assert!(auto_u_bundle.root_id >= 40);

    let leak_u_explicit = encode_goal_bundle(
        "序。\n域.{u} (S:Type u) 曰 { 律 inner (x:S):x=x 证 确 自同。 }\n律 outer.{v} (A:Type u):A=A 证 确 (函 x=>自同)。",
    )
    .unwrap_err();
    assert_eq!(leak_u_explicit.code, "E-ELAB-UNKNOWN-IDENT");

    let leak_binder = encode_goal_bundle(
        "序。\n域.{u} (S:Type u) 曰 { 律 inner (x:S):x=x 证 确 自同。 }\n律 outer2 (x:S):x=x 证 确 自同。",
    )
    .unwrap_err();
    assert_eq!(leak_binder.code, "E-ELAB-UNKNOWN-IDENT");
}

#[test]
fn wen7_encode_goal_graph_diamond_pruning_cycles_taint_and_g_atk() {
    use std::collections::BTreeMap;
    use daoli_goal::{encode_goal_graph, prune_bundle_to_root, USER_ID_FLOOR};

    fn mods(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| (String::from(*k), String::from(*v)))
            .collect()
    }

    // 1. 4-module diamond (`base -> mid_a / mid_b -> entry`) with unused defs/theorems/inductives in `base`,
    //    plus `算`/`化`/`得`/`链` tactics inside `证` proof bodies.
    let diamond = mods(&[
        (
            "base",
            r#"
序。
型 UnusedInd 曰 u0、u1。
定 unused_nat : 数 曰 99。
律 unused_thm : 同 数 1 1 证 算。
定 used_nat : 数 曰 1。
"#,
        ),
        (
            "mid_a",
            r#"
引 base。
定 a_val : 数 曰 继 used_nat。
"#,
        ),
        (
            "mid_b",
            r#"
import base;
定 b_val : 数 曰 加 used_nat used_nat。
律 mid_proof_tactics (x : 数) : 同 数 x x 证 {
  得 h : 同 数 x x := 自同 x;
  链 [ x 同于 x := h; _ 同于 x := 自同 x ];
};
"#,
        ),
        (
            "entry",
            r#"
引 mid_a;
引 mid_b;
律 entry_thm : 同 数 a_val b_val 证 { 化 };
"#,
        ),
    ]);
    let goal_bytes = encode_goal_graph("entry", &diamond).expect("diamond encode_goal_graph");
    let (goal_bundle, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    assert!(goal_bundle.root_id >= USER_ID_FLOOR);

    // Unused declarations in `base` (`UnusedInd`, `unused_nat`, `unused_thm`) and unused prelude decls
    // (`DBool`, `DFalse`, `DTrue`, `DAnd`, `DOr`, `dnot`) must be pruned out!
    let kept_names: Vec<&str> = goal_bundle
        .decls
        .iter()
        .map(|d| match d {
            DeclInput::Def { name, .. } | DeclInput::Thm { name, .. } => name.as_str(),
            DeclInput::Inductive(ind) => ind.name.as_str(),
            _ => "",
        })
        .collect();
    assert!(kept_names.contains(&"DNat"), "{:?}", kept_names);
    assert!(kept_names.contains(&"DEq"), "{:?}", kept_names);
    assert!(kept_names.contains(&"used_nat"), "{:?}", kept_names);
    assert!(kept_names.contains(&"a_val"), "{:?}", kept_names);
    assert!(kept_names.contains(&"b_val"), "{:?}", kept_names);
    assert!(kept_names.contains(&"entry_thm"), "{:?}", kept_names);
    assert!(!kept_names.contains(&"UnusedInd"), "unused inductive must be pruned: {:?}", kept_names);
    assert!(!kept_names.contains(&"unused_nat"), "unused def must be pruned: {:?}", kept_names);
    assert!(!kept_names.contains(&"unused_thm"), "unused thm must be pruned: {:?}", kept_names);
    assert!(!kept_names.contains(&"DBool"), "unused prelude DBool must be pruned: {:?}", kept_names);

    // Standalone `prune_bundle_to_root` preserves topological order and inductive/ctor/rec closure.
    let unpruned_src = r#"
序。
型 Pair (A B : Type) : Type 曰 mk (a : A) (b : B)。
定 unused_fn : DBool := btrue。
定 mk_pair : Pair DNat DNat := Pair.mk DNat DNat 1 2。
律 target : DEq DNat (Pair.rec.{1} DNat DNat (fun (_ : Pair DNat DNat) => DNat) (fun (a : DNat) (_ : DNat) => a) mk_pair) 1 证 { 自反 };
"#;
    let full_goal = encode_goal_bundle(unpruned_src).unwrap();
    let (full_bundle, _) = decode_dcert(&full_goal, &mut KernelBudget::default()).unwrap();
    let pruned = prune_bundle_to_root(full_bundle.root_id, &full_bundle.decls);
    assert!(pruned.len() < full_bundle.decls.len());
    let pruned_names: Vec<&str> = pruned
        .iter()
        .map(|d| match d {
            DeclInput::Def { name, .. } | DeclInput::Thm { name, .. } => name.as_str(),
            DeclInput::Inductive(ind) => ind.name.as_str(),
            _ => "",
        })
        .collect();
    assert!(pruned_names.contains(&"Pair"));
    assert!(pruned_names.contains(&"mk_pair"));
    assert!(pruned_names.contains(&"target"));
    assert!(!pruned_names.contains(&"unused_fn"));

    // 2. Cycle detection (`E-MODULE-CYCLE`).
    let cyc = mods(&[
        ("A", "引 B; prelude; def a : DNat := 0;"),
        ("B", "引 C; def b : DNat := 0;"),
        ("C", "引 A; def c : DNat := 0;"),
    ]);
    let cyc_err = encode_goal_graph("A", &cyc).unwrap_err();
    assert_eq!(cyc_err.code, "E-MODULE-CYCLE");
    assert!(cyc_err.detail.contains("A -> B -> C -> A"), "{}", cyc_err.detail);

    // 3. FW2 `[U]` reading import & taint-drop negative controls (`E-READ-IMPORT`, `E-FW2-TAINT-DROP`).
    let read_m = mods(&[
        ("Obs", "prelude; reading obs (id := 9) : \"trace\"; def o : DBool := btrue;"),
        ("Main", "引 Obs; theorem t : DEq DBool btrue btrue := by { rfl };"),
    ]);
    assert_eq!(encode_goal_graph("Main", &read_m).unwrap_err().code, "E-READ-IMPORT");

    let u_ack_m = mods(&[
        ("Base", "prelude; def x : DBool := btrue;"),
        ("Main", "引 Base [U]; theorem t : DEq DBool x x := by { rfl };"),
    ]);
    assert_eq!(encode_goal_graph("Main", &u_ack_m).unwrap_err().code, "E-READ-IMPORT");

    let drop_m = mods(&[
        ("Tainted", "prelude; offer o (id := 7) : \"x\"; def s3v [S3@7] : DBool := btrue;"),
        ("Main", "引 Tainted [S1]; theorem t : DEq DBool btrue btrue := by { rfl };"),
    ]);
    assert_eq!(encode_goal_graph("Main", &drop_m).unwrap_err().code, "E-FW2-TAINT-DROP");

    // 4. G-ATK: tampered multi-module goal rejected by `verify_dcert_against_goal_bundle` (`E-CERT-ROOT-MISMATCH`).
    let mut tampered_bundle = goal_bundle.clone();
    replace_root_decl(&mut tampered_bundle, |d| {
        if let DeclInput::Thm { ty, proof, .. } = d {
            *ty = Term::pi_clean(
                RoleSlot::Domain,
                Term::prop(),
                Term::pi_clean(RoleSlot::Premise, Term::var(0), Term::var(1)),
            );
            *proof = Term::lam_clean(
                RoleSlot::Domain,
                Term::prop(),
                Term::lam_clean(RoleSlot::Premise, Term::var(0), Term::var(0)),
            );
        }
    });
    let tampered_bytes = encode_dcert(&tampered_bundle, &mut KernelBudget::default()).unwrap();
    let err = verify_dcert_against_goal_bundle(
        &tampered_bytes,
        &goal_bytes,
        &mut KernelBudget::default(),
    )
    .unwrap_err();
    assert_eq!(err, KernelError::CertRootGoalMismatch);
    assert_eq!(err.code(), "E-CERT-ROOT-MISMATCH");
}

#[test]
fn wen8_goal_b0_implicit_universes_and_graph() {
    use daoli_goal::{encode_goal_graph, USER_ID_FLOOR};
    use std::collections::BTreeMap;

    // 1. Implicit universes + `境`/`凡`/`或`/`则`/`而`(Prop ∧ & Type Prod)/`不` + unsplit `不透明`/`不通`/`而且`
    let src = r#"
序。
构 Prod {X : Type u} {Y : Type v} : Type (max u v) 曰 fst : X、snd : Y。
境 (A : Type u) (B : Type v) (不通 : A 则 命) (而且 : A 则 B 则 命) 曰 {
  不透明 定 虚态 (a : A) : 命 曰 不 (不通 a)。
  定 护态 (a : A) (b : B) : 命 曰 不 (不通 a) 而 (而且 a b 或 不 (不通 a))。
  定 配对 (a : A) (b : B) : A 而 B 曰 ⟨a, b⟩。
  律 护律 (a : A) (b : B) (h : 护态 a b) : 护态 a b 证 { 确 h };
}
"#;
    let bytes = encode_goal_bundle(src).expect("WEN8 B0 single-module goal bundle");
    let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= USER_ID_FLOOR);

    // 2. Multi-module goal graph using `境` + implicit universes + `则`/`而`/`不`
    let mut mods = BTreeMap::new();
    mods.insert(
        "Core".to_string(),
        "序。\n境 (S : Type u) (P : S 则 命) 曰 { 定 守 (x : S) : 命 曰 P x 而 不 (P x)。 }".to_string(),
    );
    mods.insert(
        "Main".to_string(),
        "引 Core;\n律 终守 (S : Type u) (P : S 则 命) (x : S) (h : 守 S P x) : 守 S P x 证 { 确 h };"
            .to_string(),
    );
    let gbytes = encode_goal_graph("Main", &mods).expect("WEN8 B0 multi-module goal graph");
    let (gbundle, _) = decode_dcert(&gbytes, &mut KernelBudget::default()).unwrap();
    assert!(gbundle.root_id >= USER_ID_FLOOR);

    // 3. Zero-lexical-ban: `当且仅当` + `当下`/`担当`/`稳当`/`当今` + `欲`/`敢`/`应`/`宜`/`勿`/`莫` compounds compile;
    //    bare unbound `当` yields `E-ELAB-UNKNOWN-IDENT` (not lexical ban) & explicit `.{v}` rejects unbound `u`.
    let iff_goal = encode_goal_bundle(
        "序。\n定 当下 : 命 := DTrue。\n定 当今 : 命 := DTrue。\n定 担当 : 命 := DTrue。\n定 稳当 : 命 := DTrue。\n定 欲行 : 命 := DTrue。\n定 敢为 : 命 := DTrue。\n定 相应 : 命 := DTrue。\n定 适宜 : 命 := DTrue。\n定 勿失 : 命 := DTrue。\n定 莫违 : 命 := DTrue。\n律 当自反 (P : 命) : P 当且仅当 P 证 { 立; 入 ha; 确 ha; 入 hb; 确 hb };",
    )
    .expect("当且仅当 and 当/欲/敢/应/宜/勿/莫 compounds in daoli-goal");
    let (iff_bundle, _) = decode_dcert(&iff_goal, &mut KernelBudget::default()).unwrap();
    assert!(iff_bundle.root_id >= USER_ID_FLOOR);

    let dang_err = encode_goal_bundle("序。\n律 禁当 (P : 命) : 当 证 { 自反 };").unwrap_err();
    assert_eq!(dang_err.code, "E-ELAB-UNKNOWN-IDENT");

    let explicit_u_err =
        encode_goal_bundle("序。\n律 显宇.{v} (A : Type u) : A = A 证 { 自反 };").unwrap_err();
    assert_eq!(explicit_u_err.code, "E-ELAB-UNKNOWN-IDENT");
}

#[test]
fn wen8_goal_showcase_essays_compile() {
    use daoli_goal::{encode_goal_graph, USER_ID_FLOOR};
    use std::collections::BTreeMap;

    let suxu = include_str!("../../../history/wen3-archive/wen-core/素序.wen");
    let essays = [
        ("验界简篇", include_str!("../../../history/wen3-archive/wen-ideal/篇章/验界简篇.wen")),
        ("观盲简篇", include_str!("../../../history/wen3-archive/wen-ideal/篇章/观盲简篇.wen")),
        ("存耗简篇", include_str!("../../../history/wen3-archive/wen-ideal/篇章/存耗简篇.wen")),
        ("合阻简篇", include_str!("../../../history/wen3-archive/wen-ideal/篇章/合阻简篇.wen")),
        ("展开简篇", include_str!("../../../history/wen3-archive/wen-ideal/篇章/展开简篇.wen")),
    ];
    let mut errs = Vec::new();
    for (name, src) in essays {
        let mut mods = BTreeMap::new();
        mods.insert(String::from("素序"), String::from(suxu));
        mods.insert(String::from(name), String::from(src));
        match encode_goal_graph(name, &mods) {
            Ok(gbytes) => {
                let (gbundle, _) = decode_dcert(&gbytes, &mut KernelBudget::default()).unwrap();
                assert!(gbundle.root_id >= USER_ID_FLOOR, "{} root_id", name);
            }
            Err(e) => errs.push(format!("{}: {} ({})", name, e.code, e.detail)),
        }
    }
    assert!(errs.is_empty(), "daoli-goal failures: {:?}", errs);
}

#[test]
fn wen9_goal_dot_proj_and_guitu_parity() {
    use daoli_goal::USER_ID_FLOOR;

    let src = r#"
序。
构 Loop : Type 0 曰 sub : 数、switched : 然否。
构 Wrap : Type 0 曰 inner : Loop。
定 pred (n : 数) : 数 曰 数之归 (函 (_ : 数) => 数) 零 (函 (k _ : 数) => k) n。
归图 Hilbert : Type 0 曰 域桩("内积完备线性空间")。
境 (s : Loop) (w : Wrap) (x : Hilbert) 曰 {
  律 goal_dot : s.sub 同于 (Loop.sub s) 证 { 自反 };
  律 goal_nested : w.inner.sub 同于 (Loop.sub w.inner) 证 { 自反 };
  律 goal_paren : (Wrap.mk s).inner.switched 同于 s.switched 证 { 自反 };
  律 goal_guitu : x 同于 x 证 { 自反 };
}
"#;
    let bytes = encode_goal_bundle(src).expect("WEN9 dot-proj + 归图 goal bundle");
    let (bundle, _) = decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
    assert!(bundle.root_id >= USER_ID_FLOOR);
}
