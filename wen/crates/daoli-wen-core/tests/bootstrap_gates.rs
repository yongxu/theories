#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use daoli_kernel_v2::{
    encode_dcert_v2, encode_goal_v2, export_v2_to_lean4, verify_dcert_v2_against_goal, ConstId,
    DeclKindV2, Env, KernelBudget, KernelErrorV2, Sha256, Term, WallTaint,
};
use daoli_wen_core::{
    export_workspace_pure_s1_with_report, format_ratio_x100, parse_module,
    parse_module_with_skin_map, project_module, project_module_pure, verify_coalescence,
    verify_coalescence_strict, verify_keyword_bijection, ElaboratedWorkspace, Elaborator,
    ExclusionReason, Module, Skin, SkinMap, SkinRegistry, WenCoreError,
};

/// Canonical contract IDs, in elaboration order (a topological order of the spec DAG, checked by
/// gate6); each must match one node `id` in `wen/spec/compression_tree_v1.json` (cross-checked by
/// `wen/spec/verify_compression_tree.py`).
const CONTRACT_IDS: [&str; 24] = [
    // 00_c0_bootstrap.wenc
    "C1-LOGIC",
    "C1-NAT",
    "C1-SCALE",
    // 01_c1_four_laws.wenc
    "C2-UNFOLD",
    "C2-HORIZON",
    "C2-PERSIST",
    "C2-SURGERY",
    "C2-COVER",
    "C2-OPEN",
    "C2-FIREWALL",
    "C2-ISO",
    // 02_c2_emergence_and_genesis.wenc
    "C3-ZI",
    "C4-DBLIND",
    "C4-HE",
    "C4-KAIWEI",
    // 03_c3_compression_and_iso.wenc
    "C1-INT-RAT",
    "C3-LIN",
    "C3-TUI",
    "C5-COALIGN",
    "C5-ATTN-COMP",
    "C5-ADAPT",
    "C5-ORGANS",
    // 04_c4_complete_tree.wenc
    "C2-POSET",
    "C3-MING-YU",
];

/// The only declarations that may carry a taint other than pure `S1`: the walled specimens of
/// C2-FIREWALL, a `立封` datum that stands on an observation (`验`) and one that stands on a stance
/// (`愿`), each with one law that cites it. They are specimens for the fail-closed gates, not results.
const WALLED_SPECIMEN_DATA: [&str; 2] = ["observed_verdict_specimen", "stance_target_specimen"];
/// The specimen laws that cite them (and so carry the same wall).
const WALLED_SPECIMEN_LAWS: [&str; 2] =
    ["observed_verdict_specimen_bivalent", "stance_target_specimen_not_entailed"];
/// The two boundary theorems of C2-FIREWALL: theorems about the walls with complete proofs, pure `S1`.
const BOUNDARY_THEOREMS: [&str; 2] = ["finite_prefix_not_entails", "param_indep_not_entails"];

const C0_SRC: &str = include_str!("../../../wen-core/00_c0_bootstrap.wenc");
const C1_SRC: &str = include_str!("../../../wen-core/01_c1_four_laws.wenc");
const C2_SRC: &str = include_str!("../../../wen-core/02_c2_emergence_and_genesis.wenc");
const C3_SRC: &str = include_str!("../../../wen-core/03_c3_compression_and_iso.wenc");
const C4_SRC: &str = include_str!("../../../wen-core/04_c4_complete_tree.wenc");
const SPEC_JSON: &str = include_str!("../../../spec/compression_tree_v1.json");
const SKIN_MAP_JSON: &str = include_str!("../../../wen-core/skin_map.json");

fn parse_zh_modules() -> [Module; 5] {
    [
        parse_module(C0_SRC, Skin::Zh).expect("parse 00_c0_bootstrap.wenc"),
        parse_module(C1_SRC, Skin::Zh).expect("parse 01_c1_four_laws.wenc"),
        parse_module(C2_SRC, Skin::Zh).expect("parse 02_c2_emergence_and_genesis.wenc"),
        parse_module(C3_SRC, Skin::Zh).expect("parse 03_c3_compression_and_iso.wenc"),
        parse_module(C4_SRC, Skin::Zh).expect("parse 04_c4_complete_tree.wenc"),
    ]
}

fn elaborate_zh() -> (ElaboratedWorkspace, KernelBudget) {
    let [m0, m1, m2, m3, m4] = parse_zh_modules();
    let mut budget = KernelBudget::default();
    let ws = Elaborator::elaborate_modules(&[&m0, &m1, &m2, &m3, &m4], &mut budget)
        .unwrap_or_else(|e| panic!("elaborate C0..C4 from empty Env::new(): {}", e));
    (ws, budget)
}

fn verify_theorem(
    ws: &ElaboratedWorkspace,
    name: &str,
    expected_taint: WallTaint,
) -> Vec<u8> {
    let mut budget = KernelBudget::default();
    let id = ws
        .resolve_id(name)
        .unwrap_or_else(|| panic!("missing theorem `{}`", name));
    let (bundle, goal) = ws
        .bundle_and_goal_for(id)
        .unwrap_or_else(|e| panic!("bundle_and_goal_for `{}` failed: {}", name, e));
    let cert_bytes = encode_dcert_v2(&bundle, &mut budget)
        .unwrap_or_else(|e| panic!("encode_dcert_v2 `{}` failed: {}", name, e));
    let verified = verify_dcert_v2_against_goal(&cert_bytes, &goal, &mut budget)
        .unwrap_or_else(|e| panic!("verify_dcert_v2_against_goal `{}` failed: {}", name, e));
    assert_eq!(
        verified.root_taint, expected_taint,
        "unexpected WallTaint for `{}`",
        name
    );
    cert_bytes
}

#[test]
fn gate1_empty_env_bootstrap_and_all_tiers_verified() {
    let (ws, _elab_budget) = elaborate_zh();
    let report = verify_coalescence(&ws).expect("coalesce C0..C4");
    let ids: Vec<&str> = report.nodes.iter().map(|n| n.node_id.as_str()).collect();
    assert_eq!(ids, CONTRACT_IDS);

    let s1 = WallTaint::pure_s1();
    let s2 = WallTaint::s2();
    let s3 = WallTaint::s3();

    // 00_c0_bootstrap.wenc (C1-LOGIC, C1-NAT, C1-SCALE)
    for name in [
        "false_elim_prop",
        "eq_symm",
        "eq_trans",
        "eq_congr_arg",
        "true_ne_false",
        "succ_ne_zero",
        "add_zero_right",
        "add_succ_right",
        "add_comm",
        "le_refl",
        "le_trans",
        "le_add_right",
        "add_le_add",
        "nat_scale_satisfies_laws",
        "bool_ne_neg_self",
        "not_succ_le_self",
    ] {
        verify_theorem(&ws, name, s1);
    }

    // 01_c1_four_laws.wenc (C2-UNFOLD, C2-HORIZON, C2-PERSIST, C2-SURGERY, C2-COVER, C2-OPEN, C2-FIREWALL, C2-ISO)
    for name in [
        "gfp_coind",
        "gfp_unfold",
        "gfp_fold",
        "box_mono",
        "closed_implies_reach_invariant",
        "iterate_is_trace",
        "agree_refutes_closed_cert",
        "widening_refines_separates",
        "h5_sub_closed_meet",
        "h5_sub_closed_neg",
        "h5_join_escapes",
        "closed_implies_gfp",
        "neutral_pair_gfp_viability",
        "scale_add_not_determined_by_order",
        "modular_step_write_isolated",
        "surgical_quotient_sound",
        "passive_closed_not_entails_surgical",
        "total_refutes_crossed_relations",
        "ambient_sidechannel_tear",
        "global_glue_if_compat",
        "cover_twist_holonomy_refutes_glue",
        "bool_three_some_eq",
        "pigeonhole_3_into_2",
        "lawvere_gap_unsaid",
        "wall4_stratified_quote_witness",
        "surgical_quotient_exists_iff",
        "unfolds_keeps_on",
        "unfolds_never_returns",
        "dpi_scale_id",
        "dpi_scale_comp",
        "dpi_scale_iter",
        "nat_pigeonhole_bounded",
        "cyclic_pair_dissipative_invariant",
        "vsim_absorbing_radius_transfer",
        "contractive_sublevel_certifies_gfp",
        "scale_tube_certifies_kernel",
        "no_injective_into_shorter_list",
        "card_lower_bound_of_pairwise_sep",
        "stock_unheld",
        "quot_universal_factor",
        "write_isolated_shu_transfers_closed",
        "unfolds_gap_new",
        "unfolds_gaps_differ",
        "unfolding_unfolds",
        "unfolding_never_returns",
        "finite_prefix_not_entails",
        "param_indep_not_entails",
    ] {
        verify_theorem(&ws, name, s1);
    }
    // The walled specimens of C2-FIREWALL: each cites a 立封 datum that stands on a wall.
    verify_theorem(&ws, "observed_verdict_specimen_bivalent", s2);
    verify_theorem(&ws, "stance_target_specimen_not_entailed", s3);

    // 02_c2_emergence_and_genesis.wenc (C3-ZI, C4-DBLIND, C4-HE, C4-KAIWEI)
    for name in [
        "zi_coherence_iff_yun_no_split",
        "inner_split_penetrates_macro",
        "dynamic_green_shield_absorbs_oscillation",
        "coercive_uniformity_blinds",
        "isolated_silos_fail_shared_base",
        "joint_mirror_restores_shared_base",
        "cross_context_scalar_collapse_refutes_harmony",
        "field_image_never_equals_exhaustive_field",
        "double_blindness_no_omniscient_zi",
        "endogenous_sigma_genesis",
        "field_image_policy_blind",
        "open_generative_rhythm_invariance",
        "endogenous_genesis_separates_split",
    ] {
        verify_theorem(&ws, name, s1);
    }

    // 03_c3_compression_and_iso.wenc (C1-INT-RAT, C3-LIN, C3-TUI, C5-COALIGN, C5-ATTN-COMP, C5-ADAPT, C5-ORGANS, Tier-6 spine)
    for name in [
        "focus_emerges_at_intersection",
        "pow2_pos",
        "lt_pow2",
        "local_compositionality_beats_exponential",
        "symmetry_orbit_collapses_complexity",
        "pure_chain_drains_vs_residual_preserves",
        "tier5_emergence_master",
        "fixed_topology_split_vs_dynamic_gluing",
        "single_head_obstruction_vs_multihead",
        "linear_blind_to_xor_vs_mlp_cut",
        "entangled_surgery_dilemma",
        "frozen_slow_drift_wall_vs_embodied",
        "externalized_scratchpad_lifts_fixed_depth",
        "unbounded_residual_explosion_wall",
        "dissipative_pressure_forces_compression",
        "anchored_coupling_survives_vs_unanchored_stripped",
        "int_add_neg_equiv_zero",
        "int_eq_trans",
        "rat_le_refl",
        "rat_le_of_eq",
        "rat_add_le_add",
        "interval_wf",
        "interval_add_sound",
        "dual_mul_leibniz",
        "dual_const_mul_der",
        "dual_var_mul_const_der",
        "zeno_dyadic_never_zero",
        "rollback_reads_stack",
        "lin_rollback_restores_snapshot",
        "nested_sandbox_preserves_stack",
        "stack_preserving_comp",
        "retire_no_false_contradiction",
        "open_locus_no_silent_upgrade",
        "open_locus_upgrade_needs_new_focus",
        "causal_bisim_step_mono",
        "causal_quotient_refines_equiv",
        "causal_equiv_eval",
        "causal_equiv_step",
        "causal_equiv_do",
        "minimal_causal_quotient_universal",
        "alpha_bijection_invariance",
        "coalescence_leverage_gain_iff",
        "zero_leverage_alias_never_earns",
        "dual_marginal_use_cost",
        "lin_headroom_bounds_rehearsal_depth",
        "lin_crowding_bounds_branch_width",
        "lin_rollback_rehearsal_restores",
        "macro_zi_bounded_rehearsal_section",
        "macro_zi_bounded_rehearsal_section_full",
        "lin_rollback_preserves_viability_and_fork_hygiene",
        "lin_temporary_lens_vs_permanent_shift",
        "ambiguity_overflow_absorbing_and_sound",
        "struct_ming_tracks_macro_xiang",
        "temporary_is_exact_at_epoch",
        "impermanence_breaks_frozen_name",
        "co_align_safe_invariant",
        "human_ai_ecology_trilemma_and_remediation",
        "pigeonhole_forces_lossy_compression",
        "compression_preserves_exact_focus_at_unit_cost",
        "hierarchical_compression_beats_flat",
        "indexed_stock_unheld",
        "no_ultimate_static_codebook",
        "missing_dims_count_lower_bound",
        "no_ultimate_static_codebook_clause7",
        "no_ultimate_static_codebook_full",
        "cached_compression_opens_endogenous_dimension",
        "pareto_frontier_no_global_codebook",
        "crossed_context_no_single_optimal_codebook",
        "zero_uses_never_earn",
        "degenerate_constant_not_faithful",
        "co_cause_correlation_torn_by_surgery",
        "tier6_full_spine_master",
        "monitor_plant_early_saves_vs_blind_collapse",
        "six_unit_seam_loop_plant",
        "cached_compression_induces_automated_inattention",
        "decompression_restores_lost_distinction",
        "orthogonal_slice_refines_focus",
        "all_old_slices_fail_on_novel_split",
        "compression_attention_capacity_wall",
        "srat_mul_inv_equiv_one",
        "srat_le_total",
        "srat_zero_ne_one",
    ] {
        verify_theorem(&ws, name, s1);
    }

    // 04_c4_complete_tree.wenc (C2-POSET, C3-MING-YU)
    for name in [
        "prec_asymm",
        "spacelike_symm",
        "spacelike_disjoint_footprints_commute",
        "cyclic_small_gain_bounded",
        "double_lifts",
        "cyclic_gain_gt_one_escapes",
        "bij_bwd_fwd",
        "bijection_preserves_fiber_split",
        "yu_ledger_complete",
        "yu_beyond_bound_refutes_transfer",
        "proper_time_reverse_triangle",
        "framed_disjoint_footprints_commute",
        "discrete_small_gain_uniform_bound",
        "refines_label_swap_equiv",
        "yu_label_swap_equiv",
    ] {
        verify_theorem(&ws, name, s1);
    }

    // Sweep: every theorem in the workspace round-trips through DCERT, and only the two walled
    // specimen laws carry a taint other than pure S1.
    let mut theorem_count = 0usize;
    for &id in ws.env.decl_order() {
        let d = ws.env.get(id).expect("decl");
        if !matches!(d.kind, DeclKindV2::Theorem { .. }) {
            continue;
        }
        theorem_count += 1;
        let expected = match d.name.as_str() {
            "observed_verdict_specimen_bivalent" => s2,
            "stance_target_specimen_not_entailed" => s3,
            _ => s1,
        };
        verify_theorem(&ws, &d.name, expected);
    }
    println!("GATE1_THEOREMS_VERIFIED={}", theorem_count);
}

#[test]
fn gate2_negative_fail_closed() {
    // (a) Bad proof term rejected by kernel typechecker.
    let bad_proof_src = r#"
        (立型 空|False 空归|False.rec (理) () : 理境)
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立律 伪证|bad_thm (理) () : 空 := 真立)
    "#;
    let m_bad = parse_module(bad_proof_src, Skin::Zh).expect("parse bad_proof_src");
    let mut budget = KernelBudget::default();
    let err = Elaborator::elaborate_modules(&[&m_bad], &mut budget)
        .err()
        .expect("bad proof term must fail");
    assert!(
        matches!(
            err,
            WenCoreError::KernelInDecl {
                err: KernelErrorV2::TypeMismatch { .. },
                ..
            }
        ),
        "expected TypeMismatch, got: {:?}",
        err
    );

    // (b1) Unproved coalescence: missing required law theorem.
    let missing_law_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (凝 [C-MISS : "缺契" | "C-MISS"] (辖 真) (律 不存在之律))
    "#;
    let m_miss = parse_module(missing_law_src, Skin::Zh).expect("parse missing_law_src");
    let ws_miss = Elaborator::elaborate_modules(&[&m_miss], &mut budget).expect("elab missing_law");
    let err_miss = verify_coalescence(&ws_miss).expect_err("missing law must fail coalescence");
    assert!(
        matches!(err_miss, WenCoreError::Coalesce { .. }),
        "expected Coalesce error, got: {:?}",
        err_miss
    );

    // (b2) Unproved coalescence: Def posing as required interface theorem.
    let def_as_law_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立定 伪律|fake_law (理) () : 真 := 真立)
        (凝 [C-DEF : "定契" | "C-DEF"] (辖 真) (律 伪律))
    "#;
    let m_def_law = parse_module(def_as_law_src, Skin::Zh).expect("parse def_as_law_src");
    let ws_def_law =
        Elaborator::elaborate_modules(&[&m_def_law], &mut budget).expect("elab def_as_law");
    let err_def_law = verify_coalescence(&ws_def_law).expect_err("Def as law must fail");
    assert!(
        matches!(err_def_law, WenCoreError::Coalesce { .. }),
        "expected Coalesce error for Def law, got: {:?}",
        err_def_law
    );

    // (c) Walled specimen laws rejected by export_v2_to_lean4; the two boundary theorems, pure,
    // are accepted.
    let (ws, _) = elaborate_zh();
    for tainted_name in WALLED_SPECIMEN_LAWS {
        // A fresh budget per law: the elaboration budget of the whole 00..04 workspace is
        // spent work, not a bound on these checks.
        let mut budget = KernelBudget::default();
        let id = ws.resolve_id(tainted_name).expect("tainted theorem id");
        let (bundle, goal) = ws.bundle_and_goal_for(id).expect("tainted bundle");
        let bytes = encode_dcert_v2(&bundle, &mut budget).expect("encode tainted");
        let verified = verify_dcert_v2_against_goal(&bytes, &goal, &mut budget)
            .expect("verify tainted dcert");
        let export_err = export_v2_to_lean4(&verified.env, id, &mut budget)
            .expect_err("tainted theorem must fail Lean 4 export");
        assert_eq!(export_err.code(), "E-EXPORT-TAINTED");
    }
    for pure_name in BOUNDARY_THEOREMS {
        let mut budget = KernelBudget::default();
        let id = ws.resolve_id(pure_name).expect("boundary theorem id");
        let (bundle, goal) = ws.bundle_and_goal_for(id).expect("boundary bundle");
        let bytes = encode_dcert_v2(&bundle, &mut budget).expect("encode boundary");
        let verified = verify_dcert_v2_against_goal(&bytes, &goal, &mut budget)
            .expect("verify boundary dcert");
        assert!(verified.root_taint.is_pure_s1(), "{} is not pure S1", pure_name);
        let lean = export_v2_to_lean4(&verified.env, id, &mut budget)
            .unwrap_or_else(|e| panic!("boundary theorem {} must export: {:?}", pure_name, e));
        assert!(lean.contains(pure_name), "{} missing from its own export", pure_name);
    }

    // (c2) A `理` declaration citing a walled specimen is refused by the kernel: the wall cannot
    // be dropped by citing (E-FW2-TAINT-DROP for 验, E-FW2-SMUGGLE for 愿).
    for (citer_src, code) in [
        (
            "(立律 洗验|launder_observed (理) () : ((@ 同 1) 然否 验录样 验录样) := ((@ 同反 1) 然否 验录样))",
            "E-FW2-TAINT-DROP",
        ),
        (
            "(立律 洗愿|launder_stance (理) () : (箭 (愿向样 真然) (愿向样 真然)) := (函 ([h : (愿向样 真然)]) h))",
            "E-FW2-SMUGGLE",
        ),
    ] {
        let [m0, m1, m2, m3, m4] = parse_zh_modules();
        let m_cite = parse_module(citer_src, Skin::Zh).expect("parse citer");
        let mut budget = KernelBudget::default();
        match Elaborator::elaborate_modules(&[&m0, &m1, &m2, &m3, &m4, &m_cite], &mut budget) {
            Err(WenCoreError::KernelInDecl { err, .. }) => assert_eq!(err.code(), code),
            other => panic!("a 理 law citing a walled specimen must fail with {}, got: {:?}", code, other.err()),
        }
    }

    // (d) Skin bijection collision rejected.
    verify_keyword_bijection().expect("keyword table must be bijective");
    let collision_src = r#"
        (立型 甲|dup_handle 甲归|dup.rec (理) () : (界 0))
        (立型 乙|dup_handle 乙归|other.rec (理) () : (界 0))
    "#;
    let m_col = parse_module(collision_src, Skin::Zh).expect("parse collision_src");
    let err_col = Elaborator::elaborate_modules(&[&m_col], &mut budget)
        .err()
        .expect("duplicate en handle must collide");
    assert!(
        matches!(err_col, WenCoreError::SkinCollision { .. }),
        "expected SkinCollision, got: {:?}",
        err_col
    );

    // (e) Wall-4 same/reverse-stratum Quote rejected with E-WALL4-STRATA.
    let bad_wall4_src = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立律 客|obj (理) (格 2) () : 真 := 真立)
        (立律 同层述|same_stratum (理) (格 2) () : 真 := (述 2 2 客))
    "#;
    let m_w4 = parse_module(bad_wall4_src, Skin::Zh).expect("parse bad_wall4_src");
    let err_w4 = Elaborator::elaborate_modules(&[&m_w4], &mut budget)
        .err()
        .expect("same-stratum quote must fail");
    match err_w4 {
        WenCoreError::KernelInDecl { err, .. } => {
            assert_eq!(err.code(), "E-WALL4-STRATA");
        }
        other => panic!("expected E-WALL4-STRATA, got: {:?}", other),
    }

    // (h) `立封` (`opaque`, `transparent: false`) is an abstraction barrier: proving a
    // definitional equality by unfolding it via `Eq.refl` is rejected by daoli-kernel-v2, while the
    // same proof against the transparent `立定` twin is accepted.
    const SEAL_BASE: &str = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
        (立型 同|Eq 同归|Eq.rec [u] (理) ([A : (界 u)] [a : A]) : (箭 A 理境)
          (构 同反|Eq.refl () : ((@ 同 u) A a a)))
        (立型 然否|Bool 然归|Bool.rec (理) () : (型 零)
          (构 真然|Bool.true () : 然否)
          (构 假然|Bool.false () : 然否))
    "#;
    let seal_src = format!(
        "{}\n(立封 封真|sealed_true (理) () : 然否 := 真然)\n\
         (立律 拆封|unseal_by_refl (理) () : ((@ 同 1) 然否 封真 真然) := ((@ 同反 1) 然否 真然))",
        SEAL_BASE
    );
    let m_seal = parse_module(&seal_src, Skin::Zh).expect("parse seal_src");
    match Elaborator::elaborate_modules(&[&m_seal], &mut budget) {
        Err(WenCoreError::KernelInDecl {
            decl,
            err: KernelErrorV2::TypeMismatch { .. },
        }) => assert_eq!(decl, "unseal_by_refl"),
        other => panic!("unfolding an opaque must fail with TypeMismatch, got: {:?}", other),
    }
    let open_src = format!(
        "{}\n(立定 开真|open_true (理) () : 然否 := 真然)\n\
         (立律 开证|open_by_refl (理) () : ((@ 同 1) 然否 开真 真然) := ((@ 同反 1) 然否 真然))",
        SEAL_BASE
    );
    let m_open = parse_module(&open_src, Skin::Zh).expect("parse open_src");
    Elaborator::elaborate_modules(&[&m_open], &mut budget)
        .expect("the transparent twin unfolds by delta and is accepted");
}

type ContractSignature = (String, String, String, Vec<ConstId>, Vec<ConstId>);

/// Skin-independent view of every contract: `(node_id, zh_handle, en_handle, owns, laws)`.
fn contract_signatures(ws: &ElaboratedWorkspace) -> Vec<ContractSignature> {
    let ids = |syms: &[String]| -> Vec<ConstId> {
        syms.iter()
            .map(|s| ws.resolve_id(s).unwrap_or_else(|| panic!("unresolved member `{}`", s)))
            .collect()
    };
    ws.coalesces
        .iter()
        .map(|c| {
            (
                c.node_id.clone(),
                c.zh_handle.clone(),
                c.en_handle.clone(),
                ids(&c.owns),
                ids(&c.laws),
            )
        })
        .collect()
}

#[test]
fn gate3_dual_skin_bijective_dcert_sha256_identity() {
    verify_keyword_bijection().expect("keyword bijection");

    let zh = parse_zh_modules();
    let zh_refs: Vec<&Module> = zh.iter().collect();
    let mut budget_zh = KernelBudget::default();
    let ws_zh = Elaborator::elaborate_modules(&zh_refs, &mut budget_zh).expect("elaborate zh");

    // Project zh -> en, parse under the en skin, elaborate.
    let en: Vec<Module> = zh
        .iter()
        .enumerate()
        .map(|(i, m)| {
            let src = project_module(m, &ws_zh.skin_registry, Skin::En);
            parse_module(&src, Skin::En).unwrap_or_else(|e| panic!("parse projected en{}: {}", i, e))
        })
        .collect();
    let en_refs: Vec<&Module> = en.iter().collect();
    let mut budget_en = KernelBudget::default();
    let ws_en = Elaborator::elaborate_modules(&en_refs, &mut budget_en).expect("elaborate en");

    // Round-trip en -> zh -> parse -> elaborate.
    let rt: Vec<Module> = en
        .iter()
        .enumerate()
        .map(|(i, m)| {
            let src = project_module(m, &ws_en.skin_registry, Skin::Zh);
            parse_module(&src, Skin::Zh).unwrap_or_else(|e| panic!("parse roundtrip zh{}: {}", i, e))
        })
        .collect();
    let rt_refs: Vec<&Module> = rt.iter().collect();
    let mut budget_rt = KernelBudget::default();
    let ws_rt = Elaborator::elaborate_modules(&rt_refs, &mut budget_rt).expect("elaborate roundtrip zh");

    // Same contracts (ID, both handles, members resolved to the same ConstIds) and the same
    // declaration order under every skin; member names themselves follow the skin.
    let sig_zh = contract_signatures(&ws_zh);
    assert_eq!(sig_zh.len(), CONTRACT_IDS.len());
    assert_eq!(sig_zh, contract_signatures(&ws_en), "coalescence contracts differ (zh vs en)");
    assert_eq!(sig_zh, contract_signatures(&ws_rt), "coalescence contracts differ (zh vs rt)");
    assert_eq!(ws_zh.coalesces, ws_rt.coalesces, "zh coalescence text differs after zh -> en -> zh");
    assert_eq!(ws_zh.env.decl_order(), ws_en.env.decl_order());
    assert_eq!(ws_zh.env.decl_order(), ws_rt.env.decl_order());

    // Named roots from every module (00..04) and every contract added in Stage B.
    for root in [
        "nat_scale_satisfies_laws",
        "closed_implies_reach_invariant",
        "surgical_quotient_sound",
        "cover_twist_holonomy_refutes_glue",
        "pigeonhole_3_into_2",
        "dynamic_green_shield_absorbs_oscillation",
        "local_compositionality_beats_exponential",
        "symmetry_orbit_collapses_complexity",
        "linear_blind_to_xor_vs_mlp_cut",
        "cyclic_gain_gt_one_escapes",
        "bijection_preserves_fiber_split",
        "yu_beyond_bound_refutes_transfer",
        "double_blindness_no_omniscient_zi",
        "endogenous_sigma_genesis",
        "neutral_pair_gfp_viability",
        "finite_prefix_not_entails",
        "param_indep_not_entails",
        "observed_verdict_specimen_bivalent",
        "stance_target_specimen_not_entailed",
        "zi_coherence_iff_yun_no_split",
        "coercive_uniformity_blinds",
        "tier5_emergence_master",
        "int_add_neg_equiv_zero",
        "rat_add_le_add",
        "interval_add_sound",
        "zeno_dyadic_never_zero",
        "write_isolated_shu_transfers_closed",
        "lin_rollback_restores_snapshot",
        "retire_no_false_contradiction",
        "open_locus_upgrade_needs_new_focus",
        "minimal_causal_quotient_universal",
        "alpha_bijection_invariance",
        "coalescence_leverage_gain_iff",
        "zero_leverage_alias_never_earns",
        "dual_marginal_use_cost",
        // Mother laws of the five completion lanes (one per Lean anchor ported in this round).
        "surgical_quotient_exists_iff",
        "unfolds_keeps_on",
        "unfolds_never_returns",
        "dpi_scale_id",
        "dpi_scale_comp",
        "dpi_scale_iter",
        "nat_pigeonhole_bounded",
        "isolated_silos_fail_shared_base",
        "joint_mirror_restores_shared_base",
        "cross_context_scalar_collapse_refutes_harmony",
        "frozen_slow_drift_wall_vs_embodied",
        "externalized_scratchpad_lifts_fixed_depth",
        "unbounded_residual_explosion_wall",
        "dissipative_pressure_forces_compression",
        "lin_headroom_bounds_rehearsal_depth",
        "lin_crowding_bounds_branch_width",
        "lin_rollback_rehearsal_restores",
        "macro_zi_bounded_rehearsal_section",
        "temporary_is_exact_at_epoch",
        "impermanence_breaks_frozen_name",
        "co_align_safe_invariant",
        "human_ai_ecology_trilemma_and_remediation",
        "pigeonhole_forces_lossy_compression",
        "compression_preserves_exact_focus_at_unit_cost",
        "hierarchical_compression_beats_flat",
        "indexed_stock_unheld",
        "no_ultimate_static_codebook",
        "pareto_frontier_no_global_codebook",
        "crossed_context_no_single_optimal_codebook",
        "zero_uses_never_earn",
        "degenerate_constant_not_faithful",
        "co_cause_correlation_torn_by_surgery",
        "proper_time_reverse_triangle",
        "framed_disjoint_footprints_commute",
        "discrete_small_gain_uniform_bound",
        "refines_label_swap_equiv",
        "yu_label_swap_equiv",
        "field_image_policy_blind",
        "open_generative_rhythm_invariance",
        "tier6_full_spine_master",
    ] {
        assert!(ws_zh.resolve_id(root).is_some(), "missing root `{}`", root);
    }

    // Every theorem: bit-for-bit DCERT, SHA-256 and goal identity across zh -> en -> zh.
    let mut checked = 0usize;
    for &id in ws_zh.env.decl_order() {
        let d = ws_zh.env.get(id).expect("decl");
        if !matches!(d.kind, DeclKindV2::Theorem { .. }) {
            continue;
        }
        let root = d.name.as_str();
        let id_en = ws_en.resolve_id(root).expect("en id");
        let id_rt = ws_rt.resolve_id(root).expect("rt id");
        assert_eq!(id, id_en, "ConstId differs for `{}` (zh vs en)", root);
        assert_eq!(id, id_rt, "ConstId differs for `{}` (zh vs rt)", root);

        let (b_zh, g_zh) = ws_zh.bundle_and_goal_for(id).expect("zh bundle");
        let (b_en, g_en) = ws_en.bundle_and_goal_for(id_en).expect("en bundle");
        let (b_rt, g_rt) = ws_rt.bundle_and_goal_for(id_rt).expect("rt bundle");

        // One fresh traversal budget per theorem and per skin: a shared budget meters the sum over
        // all theorems, which outgrew `KernelBudget::default()` at ~290 theorems; it meters work,
        // not soundness.
        let [mut budget_zh, mut budget_en, mut budget_rt] =
            core::array::from_fn::<KernelBudget, 3, _>(|_| KernelBudget::default());
        let cert_zh = encode_dcert_v2(&b_zh, &mut budget_zh).expect("encode zh cert");
        let cert_en = encode_dcert_v2(&b_en, &mut budget_en).expect("encode en cert");
        let cert_rt = encode_dcert_v2(&b_rt, &mut budget_rt).expect("encode rt cert");

        assert_eq!(cert_zh, cert_en, "DCERT bytes differ for `{}` (zh vs en)", root);
        assert_eq!(cert_zh, cert_rt, "DCERT bytes differ for `{}` (zh vs rt)", root);

        let sha_zh = Sha256::digest(&cert_zh);
        assert_eq!(sha_zh, Sha256::digest(&cert_en), "SHA-256 differs for `{}` (zh vs en)", root);
        assert_eq!(sha_zh, Sha256::digest(&cert_rt), "SHA-256 differs for `{}` (zh vs rt)", root);

        let goal_zh = encode_goal_v2(&g_zh, &mut budget_zh).expect("encode zh goal");
        let goal_en = encode_goal_v2(&g_en, &mut budget_en).expect("encode en goal");
        let goal_rt = encode_goal_v2(&g_rt, &mut budget_rt).expect("encode rt goal");
        assert_eq!(goal_zh, goal_en, "goal differs for `{}` (zh vs en)", root);
        assert_eq!(goal_zh, goal_rt, "goal differs for `{}` (zh vs rt)", root);
        checked += 1;
    }
    println!("GATE3_DCERT_IDENTICAL_THEOREMS={}", checked);

    // --- Pure single-skin projection through the external SkinMap (zero cross-language leak) ---
    let regenerated = SkinMap::from_registry(&ws_zh.skin_registry).expect("registry is bijective");
    if let Some(path) = std::env::var_os("WEN_CORE_WRITE_SKIN_MAP") {
        std::fs::write(&path, regenerated.to_json()).expect("write WEN_CORE_WRITE_SKIN_MAP");
        println!("SKIN_MAP_WRITTEN={}", regenerated.to_json().len());
        return;
    }
    let skin_map = SkinMap::from_json(SKIN_MAP_JSON).expect("wen/wen-core/skin_map.json parses");
    skin_map
        .verify_registry(&ws_zh.skin_registry)
        .expect("skin_map.json agrees with the elaborated registry");
    assert_eq!(
        regenerated.to_json(),
        SKIN_MAP_JSON,
        "wen/wen-core/skin_map.json is stale; regenerate it from SkinMap::from_registry(..).to_json()"
    );
    assert_eq!(skin_map, regenerated);
    let en_globals: Vec<&str> = skin_map
        .symbols()
        .filter(|(zh, en)| zh != en)
        .map(|(_, en)| en)
        .chain(skin_map.coalesces().map(|h| h.en.as_str()))
        .collect();
    let zh_globals: Vec<&str> = skin_map
        .symbols()
        .filter(|(zh, en)| zh != en)
        .map(|(zh, _)| zh)
        .collect();
    let mut binder_registry = SkinRegistry::new();
    binder_registry.register_modules(&zh_refs).expect("registry over zh modules");

    let pure_zh_src: Vec<String> =
        zh.iter().map(|m| project_module_pure(m, &ws_zh.skin_registry, Skin::Zh)).collect();
    let pure_en_src: Vec<String> =
        zh.iter().map(|m| project_module_pure(m, &ws_zh.skin_registry, Skin::En)).collect();
    for (i, (src_zh, src_en)) in pure_zh_src.iter().zip(&pure_en_src).enumerate() {
        let cjk = src_en.chars().filter(|c| ('\u{4E00}'..='\u{9FFF}').contains(c)).count();
        assert_eq!(cjk, 0, "pure En module {} carries {} CJK character(s)", i, cjk);
        assert_eq!(src_zh.matches('|').count(), 0, "pure Zh module {} carries `|`", i);
        let zh_atoms = atoms(src_zh);
        for g in &en_globals {
            assert!(!zh_atoms.contains(g), "pure Zh module {} names English global `{}`", i, g);
        }
        let en_atoms = atoms(src_en);
        for g in &zh_globals {
            assert!(!en_atoms.contains(g), "pure En module {} names Chinese global `{}`", i, g);
        }
    }
    let parse_pure = |srcs: &[String], skin: Skin, what: &str| -> [Module; 5] {
        core::array::from_fn(|i| {
            parse_module_with_skin_map(&srcs[i], skin, &skin_map)
                .unwrap_or_else(|e| panic!("parse {} module {}: {}", what, i, e))
        })
    };
    let elab_pure = |mods: &[Module; 5], what: &str| -> (ElaboratedWorkspace, KernelBudget) {
        let mut budget = KernelBudget::default();
        let refs: Vec<&Module> = mods.iter().collect();
        let ws = Elaborator::elaborate_modules_with_skin_map(&refs, &skin_map, &mut budget)
            .unwrap_or_else(|e| panic!("elaborate {} with SkinMap: {}", what, e));
        (ws, budget)
    };
    let pzh = parse_pure(&pure_zh_src, Skin::Zh, "pure zh");
    let pen = parse_pure(&pure_en_src, Skin::En, "pure en");
    let (ws_pzh, _) = elab_pure(&pzh, "pure zh");
    let (ws_pen, _) = elab_pure(&pen, "pure en");
    let prt_src: Vec<String> =
        pen.iter().map(|m| project_module_pure(m, &ws_pen.skin_registry, Skin::Zh)).collect();
    assert_eq!(prt_src, pure_zh_src, "pure zh -> pure en -> pure zh is not the identity on text");
    let prt = parse_pure(&prt_src, Skin::Zh, "pure rt zh");
    let (ws_prt, _) = elab_pure(&prt, "pure rt zh");
    // Contracts agree up to skin: same node IDs and handles, same owned/law ConstIds.
    for (what, ws) in [("pure zh", &ws_pzh), ("pure en", &ws_pen), ("pure rt zh", &ws_prt)] {
        assert_eq!(contract_signatures(ws), sig_zh, "coalescence contracts differ in {}", what);
        assert_eq!(ws.env.decl_order(), ws_zh.env.decl_order(), "decl order differs in {}", what);
    }
    let mut pure_roots = 0usize;
    // Every theorem (not a named subset): inline zh, pure zh, pure en and pure rt zh agree bit for bit.
    for &id in ws_zh.env.decl_order() {
        let d = ws_zh.env.get(id).expect("decl");
        if !matches!(d.kind, DeclKindV2::Theorem { .. }) {
            continue;
        }
        let root = d.name.as_str();
        for ws in [&ws_pzh, &ws_pen, &ws_prt] {
            assert_eq!(ws.resolve_id(root), Some(id), "`{}` has another ConstId", root);
        }
        let (b0, g0) = ws_zh.bundle_and_goal_for(id).expect("inline zh bundle");
        let (b1, g1) = ws_pzh.bundle_and_goal_for(id).expect("pure zh bundle");
        let (b2, g2) = ws_pen.bundle_and_goal_for(id).expect("pure en bundle");
        let (b3, g3) = ws_prt.bundle_and_goal_for(id).expect("pure rt bundle");
        // One fresh traversal budget per theorem and per route: the inline loop above has already
        // spent a budget on every theorem, and the budget meters work, not soundness.
        let [mut budget_izh, mut budget_pzh, mut budget_pen, mut budget_prt] =
            core::array::from_fn::<KernelBudget, 4, _>(|_| KernelBudget::default());
        let c0 = encode_dcert_v2(&b0, &mut budget_izh).expect("encode inline zh");
        let c1 = encode_dcert_v2(&b1, &mut budget_pzh).expect("encode pure zh");
        let c2 = encode_dcert_v2(&b2, &mut budget_pen).expect("encode pure en");
        let c3 = encode_dcert_v2(&b3, &mut budget_prt).expect("encode pure rt");
        assert!(c1.starts_with(b"DCERT\x02"), "{}: not a DCERT\\x02 certificate", d.name);
        assert_eq!(c1, c2, "DCERT differs for `{}` (pure zh vs pure en)", d.name);
        assert_eq!(c1, c3, "DCERT differs for `{}` (pure zh vs pure rt zh)", d.name);
        assert_eq!(c0, c1, "DCERT differs for `{}` (inline vs pure)", d.name);
        assert_eq!(Sha256::digest(&c1), Sha256::digest(&c2));
        assert_eq!(Sha256::digest(&c1), Sha256::digest(&c3));
        let e0 = encode_goal_v2(&g0, &mut budget_izh).expect("goal inline zh");
        let e1 = encode_goal_v2(&g1, &mut budget_pzh).expect("goal pure zh");
        let e2 = encode_goal_v2(&g2, &mut budget_pen).expect("goal pure en");
        let e3 = encode_goal_v2(&g3, &mut budget_prt).expect("goal pure rt");
        assert!(e1.starts_with(b"DGOAL\x02"), "{}: not a DGOAL\\x02 goal", d.name);
        assert_eq!(e1, e2, "DGOAL differs for `{}` (pure zh vs pure en)", d.name);
        assert_eq!(e1, e3, "DGOAL differs for `{}` (pure zh vs pure rt zh)", d.name);
        assert_eq!(e0, e1, "DGOAL differs for `{}` (inline vs pure)", d.name);
        pure_roots += 1;
    }
    println!(
        "PURE_SKIN_ROUNDTRIP theorems={} symbols={} coalesce_handles={} en_bytes={} zh_bytes={}",
        pure_roots,
        skin_map.symbol_count(),
        skin_map.coalesce_count(),
        pure_en_src.iter().map(String::len).sum::<usize>(),
        pure_zh_src.iter().map(String::len).sum::<usize>()
    );

    // The spine master's certificate fingerprint (identical in every skin, checked above).
    let id = ws_zh.resolve_id("tier6_full_spine_master").expect("master id");
    let (b, _) = ws_zh.bundle_and_goal_for(id).expect("master bundle");
    let cert = encode_dcert_v2(&b, &mut KernelBudget::default()).expect("encode master cert");
    let hex: String = Sha256::digest(&cert).iter().map(|b| format!("{:02x}", b)).collect();
    println!("TIER6_MASTER_DCERT_BYTES={} SHA256={}", cert.len(), hex);
}

/// Atom tokens of a projected source: maximal runs between whitespace and `()[]:|"`; string
/// literals (coalescence handles) are kept whole, so a handle is one atom.
fn atoms(src: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = src;
    while let Some(start) = rest.find(|c: char| !(c.is_whitespace() || "()[]:|".contains(c))) {
        rest = &rest[start..];
        let end = if let Some(stripped) = rest.strip_prefix('"') {
            stripped.find('"').map(|e| e + 2).unwrap_or(rest.len())
        } else {
            rest.find(|c: char| c.is_whitespace() || "()[]:|\"".contains(c))
                .unwrap_or(rest.len())
        };
        out.push(rest[..end].trim_matches('"'));
        rest = &rest[end..];
    }
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Check the leverage identities of every contract (mirrors `EarnsCoalescence` with
/// `c_ref = 1`, `c_drift = 0`).
fn assert_leverage_identities(n: &daoli_wen_core::VerifiedCoalesceNode) {
    assert_eq!(n.def_cost, n.raw_kernel_nodes, "{}: c_def", n.node_id);
    assert_eq!(n.downstream_coalesced_cost, n.def_cost + n.downstream_uses, "{}: coalesced", n.node_id);
    assert_eq!(
        n.earns_leverage,
        n.downstream_coalesced_cost < n.downstream_inline_cost,
        "{}: earns_leverage",
        n.node_id
    );
    assert_eq!(
        n.net_savings,
        n.downstream_inline_cost.saturating_sub(n.downstream_coalesced_cost),
        "{}: net_savings",
        n.node_id
    );
    assert_eq!(n.earns_leverage, n.net_savings > 0, "{}: savings sign", n.node_id);
    assert_eq!(n.is_terminal, n.downstream_uses == 0, "{}: is_terminal", n.node_id);
    assert_eq!(
        n.coalesced_nodes,
        1 + n.owned_ids.len() as u64 + n.law_ids.len() as u64,
        "{}: coalesced_nodes",
        n.node_id
    );
    if n.downstream_coalesced_cost > 0 {
        assert_eq!(
            n.leverage_ratio_x100,
            n.downstream_inline_cost * 100 / n.downstream_coalesced_cost,
            "{}: ratio",
            n.node_id
        );
    }
    if n.downstream_uses <= 1 {
        assert!(!n.earns_leverage, "{}: <= 1 use cannot earn leverage", n.node_id);
        assert_eq!(n.net_savings, 0, "{}: <= 1 use has no savings", n.node_id);
    }
    if n.is_terminal {
        assert_eq!(n.downstream_inline_cost, 0, "{}: terminal inline cost", n.node_id);
    } else {
        // Razor 3 admitted only contracts with some site inlining to more than `c_ref = 1`.
        assert!(
            n.downstream_inline_cost > n.downstream_uses,
            "{}: zero-leverage alias slipped through",
            n.node_id
        );
    }
}

/// Print the leverage report as JSON (the source of `compression_tree_v1.json` `mdl_stats`).
fn print_mdl_json(report: &daoli_wen_core::CoalescenceReport) {
    let mut json = String::from("{\n  \"nodes\": [\n");
    for (idx, n) in report.nodes.iter().enumerate() {
        let comma = if idx + 1 < report.nodes.len() { "," } else { "" };
        json.push_str(&format!(
            "    {{\"node_id\": {}, \"zh_handle\": {}, \"en_handle\": {}, \"owned_const_count\": {}, \"law_count\": {}, \"c_def\": {}, \"uses\": {}, \"inline_total_cost\": {}, \"coalesced_total_cost\": {}, \"net_savings\": {}, \"leverage_ratio\": {}, \"earns_leverage\": {}, \"is_terminal\": {}, \"raw_expanded_nodes\": {}}}{}\n",
            json_escape(&n.node_id),
            json_escape(&n.zh_handle),
            json_escape(&n.en_handle),
            n.owned_ids.len(),
            n.law_ids.len(),
            n.def_cost,
            n.downstream_uses,
            n.downstream_inline_cost,
            n.downstream_coalesced_cost,
            n.net_savings,
            json_escape(&format_ratio_x100(n.leverage_ratio_x100)),
            n.earns_leverage,
            n.is_terminal,
            n.raw_expanded_nodes,
            comma
        ));
    }
    json.push_str(&format!(
        "  ],\n  \"totals\": {{\n    \"node_count\": {},\n    \"earning_node_count\": {},\n    \"terminal_node_count\": {},\n    \"c_def\": {},\n    \"uses\": {},\n    \"inline_total_cost\": {},\n    \"coalesced_total_cost\": {},\n    \"net_savings\": {},\n    \"workspace_kernel_nodes\": {},\n    \"workspace_expanded_nodes\": {},\n    \"workspace_expansion_ratio\": {},\n    \"opaque_barriers\": {}\n  }}\n}}",
        report.nodes.len(),
        report.earning_node_count,
        report.terminal_node_count,
        report.total_def_cost,
        report.total_downstream_uses,
        report.total_downstream_inline_cost,
        report.total_downstream_coalesced_cost,
        report.total_net_savings,
        report.total_kernel_nodes,
        report.total_expanded_nodes,
        json_escape(&format_ratio_x100(report.total_expansion_ratio_x100)),
        report.total_opaque_barriers
    ));
    println!("MDL_JSON_START\n{}\nMDL_JSON_END", json);
}

#[test]
fn gate4_lean4_export_and_mdl_json_report() {
    let (ws, mut budget) = elaborate_zh();

    // --- Workspace-level pure S1 Lean 4 export ---
    let export = export_workspace_pure_s1_with_report(&ws, &mut budget)
        .expect("export workspace pure S1 Lean 4");
    let lean_src = &export.source;
    assert!(lean_src.starts_with("-- Auto-generated by daoli-wen-core"));
    assert!(lean_src.contains("\nimport Init\n"));
    assert!(lean_src.contains("namespace WenCoreExport"));
    assert!(lean_src.trim_end().ends_with("end WenCoreExport"));
    assert!(!lean_src.contains("\naxiom "));
    assert!(!lean_src.contains("sorry"));

    let exported_theorems: Vec<&str> = lean_src
        .lines()
        .filter_map(|line| {
            line.strip_prefix("theorem ").and_then(|rest| {
                rest.split(|c: char| c.is_whitespace() || c == '.' || c == ':').next()
            })
        })
        .collect();

    // The walled specimens and the laws citing them stay out (fail-closed); the two boundary
    // theorems, pure, go in, with every other pure-S1 theorem.
    for tainted in WALLED_SPECIMEN_DATA.iter().chain(WALLED_SPECIMEN_LAWS.iter()).copied() {
        assert!(!exported_theorems.contains(&tainted), "{} exported", tainted);
        assert!(
            export
                .excluded
                .iter()
                .any(|(n, r)| n == tainted && *r == ExclusionReason::Tainted),
            "{} not excluded as tainted",
            tainted
        );
    }
    assert_eq!(
        export.excluded.len(),
        4,
        "only the four walled specimens may be excluded: {:?}",
        export.excluded
    );
    for name in BOUNDARY_THEOREMS {
        assert!(exported_theorems.contains(&name), "boundary theorem {} not exported", name);
    }
    let mut pure_theorem_count = 0usize;
    for &id in ws.env.decl_order() {
        let d = ws.env.get(id).expect("decl");
        if matches!(d.kind, daoli_kernel_v2::DeclKindV2::Theorem { .. }) && d.taint.is_pure_s1() {
            pure_theorem_count += 1;
            assert!(
                exported_theorems.contains(&d.name.as_str()),
                "pure S1 theorem `{}` missing from export",
                d.name
            );
        }
    }
    assert_eq!(exported_theorems.len(), pure_theorem_count);
    for name in [
        "tier6_full_spine_master",
        "tier5_emergence_master",
        "zi_coherence_iff_yun_no_split",
        "interval_add_sound",
        "add_comm",
    ] {
        assert!(exported_theorems.contains(&name), "{} not exported", name);
    }
    println!(
        "EXPORTED_DECLS={} EXPORTED_THEOREMS={} EXCLUDED={:?}",
        export.exported.len(),
        exported_theorems.len(),
        export.excluded
    );

    if let Some(export_path) = std::env::var_os("WEN_CORE_EXPORT_PATH") {
        std::fs::write(&export_path, lean_src).expect("write WEN_CORE_EXPORT_PATH");
        println!("LEAN_EXPORT_WRITTEN={}", lean_src.len());
        // Compiling here would run Lean while Cargo is alive; it is opt-in so the export can be
        // checked separately with `LEAN_NUM_THREADS=1 lean -DwarningAsError=true <file>`.
        if std::env::var_os("WEN_CORE_LEAN_CHECK").is_some() {
            let out = std::process::Command::new("lean")
                .env("LEAN_NUM_THREADS", "1")
                .arg("-DwarningAsError=true")
                .arg(&export_path)
                .output()
                .expect("run lean");
            assert!(
                out.status.success(),
                "lean rejected the export:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            println!("LEAN_CHECK=PASS");
        }
    }

    // --- Leverage-based MDL report ---
    let report = verify_coalescence(&ws).expect("coalesce C0..C4");
    print_mdl_json(&report);
    let ids: Vec<&str> = report.nodes.iter().map(|n| n.node_id.as_str()).collect();
    assert_eq!(ids, CONTRACT_IDS);
    for n in &report.nodes {
        assert_leverage_identities(n);
    }
    // `立封` barriers: `C1-INT-RAT` owns the sealed scale `封量` (`sealed_nat_scale`).
    assert!(report.total_opaque_barriers >= 1, "no 立封 opaque barrier in 00..04");
    assert_eq!(
        report.total_opaque_barriers,
        report.nodes.iter().map(|n| n.opaque_barrier_count).sum::<u64>()
    );
    let sealed = ws.resolve_id("sealed_nat_scale").expect("sealed_nat_scale id");
    assert!(matches!(
        ws.env.get(sealed).map(|d| &d.kind),
        Some(daoli_kernel_v2::DeclKindV2::Def { transparent: false, .. })
    ));
    let int_rat = report.nodes.iter().find(|n| n.node_id == "C1-INT-RAT").expect("C1-INT-RAT");
    assert_eq!(int_rat.opaque_barrier_count, 1);
    assert!(int_rat.owned_ids.contains(&sealed));
    println!(
        "OPAQUE_BARRIERS total={} per_node={:?}",
        report.total_opaque_barriers,
        report
            .nodes
            .iter()
            .filter(|n| n.opaque_barrier_count > 0)
            .map(|n| (n.node_id.as_str(), n.opaque_barrier_count))
            .collect::<Vec<_>>()
    );
    let earning: Vec<&str> = report
        .nodes
        .iter()
        .filter(|n| n.earns_leverage)
        .map(|n| n.node_id.as_str())
        .collect();
    println!("EARNING_NODES={:?}", earning);
    // Honest outcome (measured 11 Dec 2026, after the second-round lanes, the reordering of the
    // contracts into a topological order of the spec DAG, and the third-round fragments): thirteen
    // contracts earn. Ten of them still earn with the Tier-6 spine cut off: logic, Nat, scale,
    // process unfolding, horizon, Gfp, C2-OPEN (Says / Unfolds and the unfolding witness, cited by
    // C5-ATTN-COMP), 归契属, C3-ZI, and C4-KAIWEI (its endogenous Sigma genesis is cited by
    // C5-ATTN-COMP's clause (7) and cached-compression opening; written before it since the
    // reordering).
    //
    // Three more earn only through the spine master (`tier6_full_spine_master`), whose `柱…`
    // pillar defs restate each S1 law's statement written when the spine was built: C1-INT-RAT,
    // C3-TUI and C5-ATTN-COMP (cited but not earning without it; C5-ORGANS now cites
    // C5-ATTN-COMP's clause (1)). Read these as "earning via the spine", not as foundations.
    //
    // Cited but too rarely, or too cheaply per site, to pay for their definitions
    // (c_def + k >= k * c_inline): C2-SURGERY, C2-COVER (its viability family and list
    // pigeonholes raised c_def; C5-ORGANS no longer cites its pigeonhole directly), C4-DBLIND,
    // C4-HE, C3-LIN, C5-COALIGN, C5-ADAPT and C5-ORGANS (the last four, and C4-HE, cited only by the
    // spine). Terminals (k = 0): C2-FIREWALL (its two boundary theorems are pure, but no contract
    // that descends from it cites them; its walled specimens no S1 declaration may cite), and the
    // 04 capstones C2-POSET and C3-MING-YU, which nothing cites.
    assert_eq!(
        earning,
        [
            "C1-LOGIC",
            "C1-NAT",
            "C1-SCALE",
            "C2-UNFOLD",
            "C2-HORIZON",
            "C2-PERSIST",
            "C2-OPEN",
            "C2-ISO",
            "C3-ZI",
            "C4-KAIWEI",
            "C1-INT-RAT",
            "C3-TUI",
            "C5-ATTN-COMP"
        ]
    );
    for unused in ["C2-FIREWALL", "C2-POSET", "C3-MING-YU"] {
        let n = report.nodes.iter().find(|n| n.node_id == unused).expect("node");
        assert!(n.is_terminal, "{} gained outside uses; update the spec", unused);
    }
    for cited in [
        "C2-SURGERY",
        "C2-COVER",
        "C4-DBLIND",
        "C4-HE",
        "C3-LIN",
        "C5-COALIGN",
        "C5-ADAPT",
        "C5-ORGANS",
    ] {
        let n = report.nodes.iter().find(|n| n.node_id == cited).expect("node");
        assert!(!n.is_terminal && !n.earns_leverage, "{} leverage status changed; update the spec", cited);
    }

    // The spec JSON must carry exactly these measurements.
    for n in &report.nodes {
        let id_key = format!("\"id\": \"{}\"", n.node_id);
        let at = SPEC_JSON
            .find(&id_key)
            .unwrap_or_else(|| panic!("{} missing from compression_tree_v1.json", n.node_id));
        let expected = format!(
            "\"mdl_stats\": {{ \"c_def\": {}, \"uses\": {}, \"inline_total_cost\": {}, \"coalesced_total_cost\": {}, \"net_savings\": {}, \"leverage_ratio\": \"{}\", \"earns_leverage\": {}, \"is_terminal\": {}, \"measured\": true }}",
            n.def_cost,
            n.downstream_uses,
            n.downstream_inline_cost,
            n.downstream_coalesced_cost,
            n.net_savings,
            format_ratio_x100(n.leverage_ratio_x100),
            n.earns_leverage,
            n.is_terminal
        );
        let node_text = &SPEC_JSON[at..];
        let node_end = node_text.find("\n    }").unwrap_or(node_text.len());
        assert!(
            node_text[..node_end].contains(&expected),
            "compression_tree_v1.json mdl_stats for {} is stale; expected {}",
            n.node_id,
            expected
        );
    }

    assert_eq!(
        report.total_expansion_ratio_x100,
        report.total_expanded_nodes * 100 / report.total_kernel_nodes
    );
    assert!(report.total_expanded_nodes >= report.total_kernel_nodes);
    assert_eq!(report.earning_node_count as usize, earning.len());
    assert_eq!(
        report.terminal_node_count as usize,
        report.nodes.iter().filter(|n| n.is_terminal).count()
    );

    // ... and exactly these workspace totals.
    let expected_totals = format!(
        "\"totals\": {{\n      \"node_count\": {},\n      \"earning_node_count\": {},\n      \"terminal_node_count\": {},\n      \"c_def\": {},\n      \"uses\": {},\n      \"inline_total_cost\": {},\n      \"coalesced_total_cost\": {},\n      \"net_savings\": {},\n      \"workspace_kernel_nodes\": {},\n      \"workspace_expanded_nodes\": {},\n      \"workspace_expansion_ratio\": \"{}\",\n      \"opaque_barriers\": {}\n    }}",
        report.nodes.len(),
        report.earning_node_count,
        report.terminal_node_count,
        report.total_def_cost,
        report.total_downstream_uses,
        report.total_downstream_inline_cost,
        report.total_downstream_coalesced_cost,
        report.total_net_savings,
        report.total_kernel_nodes,
        report.total_expanded_nodes,
        format_ratio_x100(report.total_expansion_ratio_x100),
        report.total_opaque_barriers
    );
    assert!(
        SPEC_JSON.contains(&expected_totals),
        "compression_tree_v1.json mdl_accounting.totals is stale; expected {}",
        expected_totals
    );
}

/// Razor (`Dao.Core.CausalCompression.zeroLeverageAliasNotOptimal` and `EarnsCoalescence`):
/// (a) a trivial alias whose every use inlines to `c_inline <= c_ref = 1` node is rejected
///     fail-closed, however often it is used (an unused one is a terminal and admitted);
/// (b) a real (non-alias) contract with 0 or 1 outside use never earns:
///     `c_def + k >= Σ c_inline`;
/// (c) the same body reused often enough does earn.
#[test]
fn gate5_zero_leverage_alias_razor() {
    const TRUE_SRC: &str = r#"
        (立型 真|True 真归|True.rec (理) () : 理境
          (构 真立|True.intro () : 真))
    "#;
    let elab = |src: String| {
        let m = parse_module(&src, Skin::Zh).expect("parse razor module");
        let mut budget = KernelBudget::default();
        Elaborator::elaborate_modules(&[&m], &mut budget).expect("elab razor module")
    };

    // (a) Trivial alias: `别名 := 真` and its law's proof is the single node `真立`.
    const ALIAS: &str = r#"
        (立定 别名|alias (理) () : 理境 := 真)
        (立律 别名立|alias_intro (理) () : 别名 := 真立)
        (凝 [C-ALIAS : "别" | "C-ALIAS"] (辖 别名) (律 别名立))
    "#;
    let unused = verify_coalescence(&elab(format!("{}{}", TRUE_SRC, ALIAS)))
        .expect("an unused alias is a terminal, not a defect")
        .nodes[0]
        .clone();
    assert_leverage_identities(&unused);
    assert!(unused.is_terminal);
    assert_eq!(unused.downstream_uses, 0);
    assert!(!unused.earns_leverage);
    for uses in [
        "(立律 用一|use_once (理) () : 真 := 别名立)",
        "(立律 用甲|use_a (理) () : 真 := 别名立)
         (立律 用乙|use_b (理) () : 真 := 别名立)
         (立律 用丙|use_c (理) () : 真 := 别名立)
         (立律 用丁|use_d (理) () : 真 := 别名立)
         (立律 用戊|use_e (理) () : 真 := 别名立)
         (立律 用己|use_f (理) () : 真 := 别名立)",
    ] {
        let ws = elab(format!("{}{}{}", TRUE_SRC, ALIAS, uses));
        match verify_coalescence(&ws) {
            Err(WenCoreError::Coalesce { node_id, msg }) => {
                assert_eq!(node_id, "C-ALIAS");
                assert!(msg.contains("zero-leverage alias"), "unexpected message: {}", msg);
            }
            other => panic!("trivial alias must fail closed, got: {:?}", other),
        }
    }

    // (b), (c) A body worth naming: `大` is a 6-ary arrow, `大立` its 5-binder proof.
    const BIG: &str = r#"
        (立定 大|big (理) () : 理境 := (箭 真 真 真 真 真 真))
        (立律 大立|big_intro (理) () : 大 := (函 ([a : 真] [b : 真] [c : 真] [d : 真] [e : 真]) 真立))
        (凝 [C-BIG : "大契" | "C-BIG"] (辖 大) (律 大立))
    "#;
    let big_with = |uses: &str| {
        let ws = elab(format!("{}{}{}", TRUE_SRC, BIG, uses));
        let n = verify_coalescence(&ws).expect("coalesce big").nodes[0].clone();
        assert_leverage_identities(&n);
        assert!(n.downstream_uses == 0 || n.downstream_inline_cost > n.downstream_uses, "not an alias");
        (ws, n)
    };

    // (b) 0 uses: terminal, no leverage.
    let (_, zero) = big_with("");
    assert!(zero.is_terminal);
    assert_eq!(zero.downstream_uses, 0);
    assert!(!zero.earns_leverage);
    assert_eq!(zero.net_savings, 0);

    // (b) 1 use: c_def + 1 >= c_inline, no leverage; the strict gate rejects it.
    let (ws_once, once) = big_with("(立律 用一|use_once (理) () : (箭 真 真 真 真 真 真) := 大立)");
    assert_eq!(once.downstream_uses, 1);
    assert!(!once.is_terminal);
    assert!(once.def_cost + once.downstream_uses >= once.downstream_inline_cost);
    assert!(!once.earns_leverage);
    assert_eq!(once.net_savings, 0);
    assert!(matches!(
        verify_coalescence_strict(&ws_once),
        Err(WenCoreError::Coalesce { .. })
    ));

    // (c) Reused often enough, the same contract earns.
    let (ws_many, many) = big_with(
        "(立律 用甲|use_a (理) () : (箭 真 真 真 真 真 真) := 大立)
         (立律 用乙|use_b (理) () : (箭 真 真 真 真 真 真) := 大立)
         (立律 用丙|use_c (理) () : (箭 真 真 真 真 真 真) := 大立)
         (立律 用丁|use_d (理) () : (箭 真 真 真 真 真 真) := 大立)
         (立定 甲|ka (理) () : 理境 := (箭 大 大))
         (立定 乙|kb (理) () : 理境 := (箭 大 大 大))",
    );
    assert_eq!(many.downstream_uses, 9);
    assert!(many.earns_leverage, "{:?}", many);
    assert!(many.net_savings > 0);
    assert!(many.def_cost + many.downstream_uses < many.downstream_inline_cost);
    verify_coalescence_strict(&ws_many).expect("an earning contract passes the strict gate");
}

/// Constants cited by a declaration's source (type + body / proof / constructor types).
fn decl_consts(env: &Env, id: ConstId) -> Vec<ConstId> {
    let Some(d) = env.get(id) else {
        return Vec::new();
    };
    let mut terms: Vec<&Term> = vec![&d.ty];
    match &d.kind {
        DeclKindV2::Def { val, .. } => terms.push(val),
        DeclKindV2::Theorem { proof } => terms.push(proof),
        DeclKindV2::Inductive(info) => {
            for &cid in &info.ctor_ids {
                if let Some(cd) = env.get(cid) {
                    terms.push(&cd.ty);
                }
            }
        }
        _ => {}
    }
    let mut out = Vec::new();
    let mut stack = terms;
    while let Some(t) = stack.pop() {
        match t {
            Term::Const(c, _) => out.push(*c),
            Term::Sort(_) | Term::Var(_) => {}
            Term::Pi { dom, cod, .. } => {
                stack.push(dom);
                stack.push(cod);
            }
            Term::Lam { dom, body, .. } => {
                stack.push(dom);
                stack.push(body);
            }
            Term::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            Term::Let { dom, val, body } => {
                stack.push(dom);
                stack.push(val);
                stack.push(body);
            }
            Term::Quote { inner, .. } => stack.push(inner),
        }
    }
    out
}

/// `"predecessors"` of node `id` in `compression_tree_v1.json` (string scan, no JSON crate).
fn spec_predecessors(id: &str) -> Vec<String> {
    let key = format!("\"id\": \"{}\"", id);
    let at = SPEC_JSON
        .find(&key)
        .unwrap_or_else(|| panic!("{} missing from compression_tree_v1.json", id));
    let node = &SPEC_JSON[at..];
    let node = &node[..node.find("\n    }").unwrap_or(node.len())];
    let p = node
        .find("\"predecessors\": [")
        .unwrap_or_else(|| panic!("{} has no predecessors list", id));
    let rest = &node[p + "\"predecessors\": [".len()..];
    rest[..rest.find(']').expect("closing ]")]
        .split(',')
        .map(|x| x.trim().trim_matches('"').to_string())
        .filter(|x| !x.is_empty())
        .collect()
}

/// Every cross-contract dependency of the `.wenc` workspace (through any chain of
/// uncontracted helpers) points to a strict ancestor in the spec DAG, so the contract
/// dependency graph is a sub-order of `compression_tree_v1.json`'s topological order.
/// And the written order is itself a topological order of that DAG: every spec predecessor's
/// `凝` block comes before the node's, and every member of a predecessor is declared before
/// every member of the node (so a successor can always cite what its predecessors own).
#[test]
fn gate6_contract_dependency_dag_matches_spec() {
    let (ws, _) = elaborate_zh();

    // Owner of every member (and every member inductive's ctors/recursor); no double ownership.
    let mut owner: BTreeMap<ConstId, &str> = BTreeMap::new();
    let mut members: BTreeMap<&str, Vec<ConstId>> = BTreeMap::new();
    for c in &ws.coalesces {
        let mut ms = Vec::new();
        for sym in c.owns.iter().chain(c.laws.iter()) {
            let id = ws.resolve_id(sym).expect("member");
            ms.push(id);
            if let Some(DeclKindV2::Inductive(info)) = ws.env.get(id).map(|d| &d.kind) {
                ms.extend(info.ctor_ids.iter().copied());
                ms.push(info.rec_id);
            }
        }
        for &id in &ms {
            if let Some(prev) = owner.insert(id, c.node_id.as_str()) {
                assert_eq!(prev, c.node_id, "ConstId {} owned by both {} and {}", id, prev, c.node_id);
            }
        }
        members.insert(c.node_id.as_str(), ms);
    }

    let mut violations = Vec::new();
    for c in &ws.coalesces {
        let me = c.node_id.as_str();
        let mut deps: BTreeSet<&str> = BTreeSet::new();
        let mut seen: BTreeSet<ConstId> = BTreeSet::new();
        let mut work: Vec<ConstId> = members[me].clone();
        while let Some(id) = work.pop() {
            for target in decl_consts(&ws.env, id) {
                match owner.get(&target) {
                    Some(&o) if o != me => {
                        deps.insert(o);
                    }
                    Some(_) => {}
                    None => {
                        if seen.insert(target) {
                            work.push(target);
                        }
                    }
                }
            }
        }

        let mut ancestors: BTreeSet<String> = BTreeSet::new();
        let mut frontier = spec_predecessors(me);
        while let Some(a) = frontier.pop() {
            if ancestors.insert(a.clone()) {
                frontier.extend(spec_predecessors(&a));
            }
        }
        assert!(!ancestors.contains(me), "{} is its own ancestor in the spec", me);
        for &d in &deps {
            if !ancestors.contains(d) {
                violations.push(format!("{} -> {}", me, d));
            }
        }
        println!("CONTRACT_DEPS {} -> {:?}", me, deps);
        if me == "C4-HE" {
            assert!(
                !deps.contains("C5-ATTN-COMP"),
                "C4-HE must not depend backwards on C5-ATTN-COMP"
            );
        }
    }
    assert!(
        violations.is_empty(),
        "contract dependencies outside the spec DAG's ancestor order: {:?}",
        violations
    );

    // Declaration order against the DAG. Kernel-level predecessors (K0-*) are not written in
    // `.wenc` and are skipped.
    let written: BTreeMap<&str, usize> = ws
        .coalesces
        .iter()
        .enumerate()
        .map(|(i, c)| (c.node_id.as_str(), i))
        .collect();
    let rank: BTreeMap<ConstId, usize> = ws
        .env
        .decl_order()
        .iter()
        .enumerate()
        .map(|(i, &id)| (id, i))
        .collect();
    let first = |n: &str| members[n].iter().filter_map(|id| rank.get(id)).min().copied();
    let last = |n: &str| members[n].iter().filter_map(|id| rank.get(id)).max().copied();
    let mut order_violations = Vec::new();
    for c in &ws.coalesces {
        let me = c.node_id.as_str();
        for p in spec_predecessors(me) {
            let Some(&pi) = written.get(p.as_str()) else {
                continue;
            };
            if pi >= written[me] {
                order_violations.push(format!("{} (predecessor) is written after {}", p, me));
            } else if last(p.as_str()) >= first(me) {
                order_violations.push(format!(
                    "a member of {} (predecessor) is declared after a member of {}",
                    p, me
                ));
            }
        }
    }
    assert!(
        order_violations.is_empty(),
        "declaration order is not a topological order of the spec DAG: {:?}",
        order_violations
    );
}
