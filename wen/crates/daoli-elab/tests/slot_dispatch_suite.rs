use std::collections::BTreeMap;

use daoli_elab::bundle::{compile_and_verify, compile_and_verify_detailed};
use daoli_elab::elab::elaborate_module;
use daoli_elab::fiber_ir::StaticFiberKind;
use daoli_elab::module_graph::compile_module_graph;
use daoli_elab::slot_dispatch::{
    analyze_classical_clause, audit_slot_table_disjoint, desugar_classical_wen,
    resolve_glyph_in_slot, resolve_glyph_opt, SlotResolution, SyntacticSlot, ALL_SYNTACTIC_SLOTS,
    GLYPH_POLICIES, SLOT_FIBER_TABLE,
};
use daoli_elab::surface::parse_module;
use daoli_kernel::{
    encode_dcert, verify_dcert_against_goal_bundle, CertBundle, KernelBudget, Stratum,
    TaintEffect,
};

fn kernel_replay(cp: &daoli_elab::CompiledProof) {
    let mut budget = KernelBudget::default();
    let (vc, _) = verify_dcert_against_goal_bundle(&cp.dcert_bytes, &cp.goal_bytes, &mut budget)
        .expect("independent kernel replay must accept DCERT\\x01");
    assert_eq!(vc.sha256, cp.verified.sha256);
    assert!(cp.dcert_bytes.starts_with(b"DCERT\x01"));
}

#[test]
fn slot_atlas_28_glyphs_19_slots_disjoint_and_fw2_audit() {
    let report = audit_slot_table_disjoint().expect("28-glyph slot atlas audit must pass");
    assert_eq!(report.glyph_count, 28);
    assert_eq!(report.slot_count, 19);
    assert_eq!(report.sense_count, 83);
    assert!(report.disjoint_ok);
    assert!(report.fw2_ok);
    assert!(report.rule2_ok);
    assert_eq!(report.meta_fork_glyphs, vec!["当", "常"]);
    assert_eq!(
        report.s3_u_forbidden_sense_ids,
        vec![
            "sheng.norm_shengsheng",
            "dang.mod_ought_s3",
            "dang.norm_ought_s3",
            "chang.mod_conventional_s3",
            "chang.norm_constant_s3",
            "yin.reg_untrusted_quote_u",
        ]
    );
    assert_eq!(GLYPH_POLICIES.len(), 28);
    assert_eq!(ALL_SYNTACTIC_SLOTS.len(), 19);
    assert_eq!(SLOT_FIBER_TABLE.len(), 83);

    for slot in ALL_SYNTACTIC_SLOTS {
        assert_eq!(SyntacticSlot::from_str(slot.as_str()), Some(slot));
    }
    assert_eq!(SyntacticSlot::from_str("NonExistentSlot"), None);
}

#[test]
fn slot_resolution_ru_4_orthogonal_slots_and_bare_rule2_and_metafork() {
    // 1. `如` in its 4 orthogonal S1 slots
    let cases = [
        (SyntacticSlot::CondHead, "ru.cond_suppose", "SupposeHorizon"),
        (SyntacticSlot::RelPred, "ru.rel_sim", "HorizonMorphism"),
        (SyntacticSlot::ExemplarHead, "ru.exemplar_witness", "ExemplarWitness"),
        (SyntacticSlot::AdverbMod, "ru.adverb_fidelity", "FidelityMatch"),
    ];
    for (slot, sense_id, op) in cases {
        match resolve_glyph_in_slot("如", slot) {
            SlotResolution::Resolved(e) => {
                assert_eq!(e.sense_id, sense_id);
                assert_eq!(e.operator, op);
                assert_eq!(e.stratum, Stratum::S1);
                assert!(!e.forbid_lean_anchors);
            }
            other => panic!("expected Resolved for 如 in {:?}, got {:?}", slot, other),
        }
    }

    // 2. Bare `如` (no slot) and mismatched `(如, DeclHead)` preserve Rule 2 `?op_如`
    assert_eq!(
        resolve_glyph_opt("如", None),
        SlotResolution::UnmappedYet {
            glyph: String::from("如"),
            slot: None,
            locus: String::from("?op_如"),
        }
    );
    assert_eq!(
        resolve_glyph_in_slot("如", SyntacticSlot::DeclHead),
        SlotResolution::UnmappedYet {
            glyph: String::from("如"),
            slot: Some(SyntacticSlot::DeclHead),
            locus: String::from("?op_如"),
        }
    );

    // 3. `当` and `常` in AdverbMod yield MetaFork (S1 vs S3)
    for g in ["当", "常"] {
        match resolve_glyph_in_slot(g, SyntacticSlot::AdverbMod) {
            SlotResolution::MetaFork { candidates, .. } => {
                assert_eq!(candidates.len(), 2);
                assert_eq!(candidates[0].stratum, Stratum::S1);
                assert!(!candidates[0].forbid_lean_anchors);
                assert_eq!(candidates[1].stratum, Stratum::S3);
                assert!(candidates[1].forbid_lean_anchors);
            }
            other => panic!("expected MetaFork for {}@AdverbMod, got {:?}", g, other),
        }
    }

    // 4. `引` in RegisterTag is U with forbid_lean_anchors == true (FW2)
    match resolve_glyph_in_slot("引", SyntacticSlot::RegisterTag) {
        SlotResolution::Resolved(e) => {
            assert_eq!(e.sense_id, "yin.reg_untrusted_quote_u");
            assert_eq!(e.stratum, Stratum::U);
            assert!(e.forbid_lean_anchors);
        }
        other => panic!("expected Resolved for 引@RegisterTag, got {:?}", other),
    }
}

#[test]
fn clause_analysis_slotted_s1_vs_rule2_ru_vs_metafork_vs_fw2_and_wall3() {
    // 1. Slotted S1 clauses seal cleanly
    for clause in [
        "如 甲 则 乙",
        "甲 如[观] 乙",
        "器 之 储",
        "可 存 者",
        "以 探 破 盲",
        "表 同 而 里 异",
        "如实观之，不以略代定。",
        "案例甚众，如古松、飞鸟。",
    ] {
        let a = analyze_classical_clause(clause);
        assert_eq!(a.verdict, "SEALABLE_S1", "clause '{}': {:?}", clause, a);
        assert_eq!(a.seal_code, "OK", "clause '{}'", clause);
        assert!(a.unmapped_loci.is_empty(), "clause '{}'", clause);
        assert!(a.meta_forks.is_empty(), "clause '{}'", clause);
        assert!(!a.fw2_taint.forbid_lean_anchors, "clause '{}'", clause);
        assert_eq!(a.fiber_ir.fiber_kind, StaticFiberKind::DingV);
    }

    // Verify exact `如` sense_ids across the 4 slotted forms
    let a_cond = analyze_classical_clause("如 甲 则 乙");
    assert_eq!(a_cond.resolved_operators[0].sense_id, "ru.cond_suppose");
    let a_rel = analyze_classical_clause("甲 如[观] 乙");
    assert_eq!(a_rel.resolved_operators[0].sense_id, "ru.rel_sim");
    let a_adv = analyze_classical_clause("如实观之");
    assert_eq!(a_adv.resolved_operators[0].sense_id, "ru.adverb_fidelity");
    let a_ex = analyze_classical_clause("案例甚众，如古松、飞鸟。");
    assert_eq!(a_ex.resolved_operators[0].sense_id, "ru.exemplar_witness");

    // 2. Rule 2: bare `如` & `假如抓鐵索則穩。` preserve `?op_如` and refuse S1 sealing
    for ru_clause in ["如", "假如抓鐵索則穩。", "如果如此，如何处之？"] {
        let a = analyze_classical_clause(ru_clause);
        assert_eq!(a.verdict, "REFUSED", "clause '{}'", ru_clause);
        assert_eq!(a.seal_code, "E-SEAL-UNMAPPED-RU", "clause '{}'", ru_clause);
        assert!(a.unmapped_loci.contains(&String::from("?op_如")));
        assert_eq!(a.fiber_ir.fiber_kind, StaticFiberKind::QueV);
    }

    // 3. `当` / `常` MetaFork triggers NEEDS_PROBE (`E-OPEN-LOCUS`)
    for mf_clause in ["理当其位", "守常道而不惑"] {
        let a = analyze_classical_clause(mf_clause);
        assert_eq!(a.verdict, "NEEDS_PROBE", "clause '{}': {:?}", mf_clause, a);
        assert_eq!(a.seal_code, "E-OPEN-LOCUS", "clause '{}'", mf_clause);
        assert!(!a.meta_forks.is_empty(), "clause '{}'", mf_clause);
    }

    // 4. FW2: S2 (`用 ▷`), S3 (`生生`, `[S3] 当护生命`), and U (`[U] 引外部文本`) refuse S1 sealing
    let s2 = analyze_classical_clause("用 ▷ 行有穷实测");
    assert_eq!(s2.verdict, "REFUSED");
    assert_eq!(s2.seal_code, "E-SEAL-S2-EMPIRICAL");
    assert!(s2.fw2_taint.has_s2);
    assert!(!s2.fw2_taint.forbid_lean_anchors);

    let s3 = analyze_classical_clause("[S3] 当护生命与未来敞开");
    assert_eq!(s3.verdict, "REFUSED");
    assert_eq!(s3.seal_code, "E-SEAL-S3-NORMATIVE");
    assert!(s3.fw2_taint.has_s3);
    assert!(s3.fw2_taint.forbid_lean_anchors);
    assert!(s3.compounds_preserved.contains(&String::from("生命")));

    let u_only = analyze_classical_clause("[U] 引外部文本");
    assert_eq!(u_only.verdict, "REFUSED");
    assert_eq!(u_only.seal_code, "E-READ-IMPORT");
    assert!(u_only.fw2_taint.has_u);
    assert!(u_only.fw2_taint.forbid_lean_anchors);
    assert!(u_only.fw2_taint.isolated_u);

    // 5. Wall-3 isolation: mixing `[U]` with non-U triggers `E-WALL3-DU-ISOLATED`
    let u_mix = analyze_classical_clause("[U] 引外部文本 而 以 探 破 盲");
    assert_eq!(u_mix.verdict, "REFUSED");
    assert_eq!(u_mix.seal_code, "E-WALL3-DU-ISOLATED");
    assert!(u_mix.fw2_taint.mode_isolation_error.is_some());
}

#[test]
fn classical_wen_ergonomics_ru_slots_zhi_you_er_and_tactics_compile_with_daoli_goal() {
    // 1. Test ALL new ergonomics compiled natively by `surface.rs`/`elab.rs`/`tactic.rs`
    //    AND verified against independent `daoli_goal::encode_goal_bundle(&desugar(src))`
    let raw_src = r#"
序。
型 Exists.{u} {α : Sort u} (P : α → 命) : 命 曰 mk (w : α) (h : P w)。
型 Sigma.{u, v} (α : Type u) (β : α → Type v) : Type (max u v) 曰 mk (fst : α) (snd : β fst)。
构 器 : Type 0 曰 储 : 数、耗 : 数。

定 器储 (物 : 器) : 数 曰 物 之 储。

// 1) `如 P 则 Q` (`CondHead`) + `A 而 B` + atomic `而且`
律 如合 (P Q : 命) (而且 : 命) : 如 (P 而 Q) 则 (Q 而 P) 证 {
  入 hpq;
  拆 hpq 曰 ⟨hp, hq⟩;
  证有 hq hp;
};

// 2) `甲 如[p] 乙` (`RelPred`) + `对称` + `传递 mid` + `x 之 f`
律 观同传称 (a b c : 器) (h1 : a 如[器储] b) (h2 : b 如[器储] c) : c 之 储 = a 之 储 证 {
  对称;
  传递 (b 之 储);
  · 确 h1;
  · 确 h2;
};

// 3) `有 (x : A), B` + `如证 w 曰 pf` (`ExemplarHead`) + `证有 w` on `Exists` & `Sigma` & `DAnd`
律 存在如证 (n : 数) : 有 (k : 数), k = n 证 {
  确 (如证 n 曰 自同 n);
};

律 证有存 (n : 数) : 有 (k : 数), k = n 证 {
  证有 n;
  自反;
};

定 依赖对证 (n : 数) : Sigma 数 (函 (_ : 数) => 数) 证 {
  证有 n;
  确 n;
};
"#;

    // Raw source must parse & elaborate directly in `surface.rs`/`elab.rs`/`tactic.rs` without pre-desugaring
    let raw_module = parse_module(raw_src).expect("surface.rs must parse all WENLI5 ergonomics natively");

    // Desugared source must compile cleanly through `daoli-goal` (`goal_origin == "daoli-goal"`)
    let desugared = desugar_classical_wen(raw_src);
    let cp_goal = compile_and_verify(&desugared, None, true)
        .expect("desugared source must compile & verify through daoli-goal");
    assert_eq!(cp_goal.goal_origin, "daoli-goal");
    assert_eq!(cp_goal.root_eff, TaintEffect::clean_s1());
    let lean = cp_goal.lean4.as_ref().expect("S1 must export Lean 4");
    assert!(lean.contains("#print axioms "));
    kernel_replay(&cp_goal);

    // Raw source MUST elaborate natively and pass independent kernel check against `cp_goal.goal_bytes`!
    let (_raw_state, raw_root_id, raw_decls) = elaborate_module(&raw_module, None, None)
        .expect("raw WENLI5 ergonomics must elaborate directly without pre-desugaring");
    let raw_dcert = encode_dcert(
        &CertBundle {
            root_id: raw_root_id,
            decls: raw_decls,
        },
        &mut KernelBudget::default(),
    )
    .expect("encode raw WENLI5 dcert");
    let (vc_raw, _) = verify_dcert_against_goal_bundle(
        &raw_dcert,
        &cp_goal.goal_bytes,
        &mut KernelBudget::default(),
    )
    .expect("raw WENLI5 DCERT must verify against independent daoli-goal goal bundle");
    assert_eq!(vc_raw.root_eff, TaintEffect::clean_s1());

    // 2. Tactics `证有`, `对称`, `传递` + `A 而 B` in a standalone module with canonical `Exists`
    //    achieve `goal_origin == "daoli-goal"` directly with zero desugaring!
    let direct_src = r#"
序。
型 Exists.{u} {α : Sort u} (P : α → 命) : 命 曰 mk (w : α) (h : P w)。

律 证有对称传递 (a b c : 数) (h1 : a = b) (h2 : b = c) :
    (c = a) 而 (Exists (fun (x : 数) => x = a)) 证 {
  证有;
  · 对称;
    传递 b;
    · 确 h1;
    · 确 h2;
  · 证有 a;
    自反;
};
"#;
    let cp_direct = compile_and_verify(direct_src, None, true)
        .expect("direct tactics + 而 + Exists must pass daoli-goal");
    assert_eq!(cp_direct.goal_origin, "daoli-goal");
    assert_eq!(cp_direct.root_eff, TaintEffect::clean_s1());
    kernel_replay(&cp_direct);

    // 3. Bare `如` in expression position continues to emit `E-OPEN-LOCUS` (`?op_如`)
    let (err_ru, rep_ru) = compile_and_verify_detailed(
        "序。\n律 如洞 (甲 : 命) : 甲 := 如;",
        None,
        false,
    )
    .unwrap_err();
    assert!(err_ru.detail().contains("E-OPEN-LOCUS"));
    let rep = rep_ru.expect("OmissionReport expected for bare 如");
    assert_eq!(rep.needs_guidance[0].code, "E-OPEN-LOCUS");
    assert_eq!(rep.needs_guidance[0].locus, "如");
}

#[test]
fn existing_wen_li_modules_and_self_statement_stay_100_percent_green() {
    let handle = std::thread::Builder::new()
        .name(String::from("wenli5-existing-wen"))
        .stack_size(16 * 1024 * 1024)
        .spawn(|| {
            let four_laws = include_str!("../../../history/wen3-archive/wen-li/文理四律.wen");
            let seven_sons = include_str!("../../../history/wen3-archive/wen-li/文理七子.wen");
            let naming_tree = include_str!("../../../history/wen3-archive/wen-li/文理名树.wen");
            let gluing_bundle = include_str!("../../../history/wen3-archive/wen-li/文理合阻.wen");
            let slot_atlas = include_str!("../../../history/wen3-archive/wen-li/文理多纤.wen");
            let master = include_str!("../../../history/wen3-archive/wen-li/文理总纲.wen");
            let self_stmt =
                include_str!("../../../examples/wen_living_canon/06_wenli_self_statement.wen");

            // Standalone S1 verification with `daoli-goal`
            for (name, src) in [
                ("文理四律", four_laws),
                ("06_wenli_self_statement", self_stmt),
            ] {
                let cp = compile_and_verify(src, None, true)
                    .unwrap_or_else(|e| panic!("{} failed: {:?}", name, e));
                assert_eq!(cp.goal_origin, "daoli-goal", "{}", name);
                assert_eq!(cp.root_eff, TaintEffect::clean_s1(), "{}", name);
                assert!(cp.lean4.as_ref().unwrap().contains("#print axioms "), "{}", name);
                kernel_replay(&cp);
            }

            // Multi-module graph verification with `daoli-goal`
            let mut mods = BTreeMap::new();
            mods.insert(String::from("文理四律"), String::from(four_laws));
            mods.insert(String::from("文理七子"), String::from(seven_sons));
            mods.insert(String::from("文理名树"), String::from(naming_tree));
            mods.insert(String::from("文理合阻"), String::from(gluing_bundle));
            mods.insert(String::from("文理多纤"), String::from(slot_atlas));
            mods.insert(String::from("文理总纲"), String::from(master));

            for entry in ["文理七子", "文理名树", "文理合阻", "文理多纤", "文理总纲"] {
                let gp = compile_module_graph(entry, &mods, &BTreeMap::new(), &[], true)
                    .unwrap_or_else(|e| panic!("module graph '{}' failed: {:?}", entry, e));
                assert_eq!(gp.proof.goal_origin, "daoli-goal", "{}", entry);
                assert_eq!(gp.proof.root_eff, TaintEffect::clean_s1(), "{}", entry);
                assert!(
                    gp.proof.lean4.as_ref().unwrap().contains("#print axioms "),
                    "{}",
                    entry
                );
                kernel_replay(&gp.proof);
            }
        })
        .expect("spawn 16 MiB stack thread");
    handle.join().expect("existing_wen_li_modules thread panicked");
}
