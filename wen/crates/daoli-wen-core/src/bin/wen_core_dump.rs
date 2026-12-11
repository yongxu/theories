//! `wen_core_dump --out-dir <DIR>`: Kernel 1 of the Wen-Core 3-kernel gate.
//!
//! Elaborates `00..04.wenc` from an empty `Env::new()`, runs the coalescence gate (fail-closed on
//! zero-leverage aliases; cited-but-not-earning contracts are measured and reported, as in
//! `bootstrap_gates` gate4, since the honest 24-node tree has some), encodes
//! `"DCERT\x02"` / `"DGOAL\x02"` for three roots (the Tier-6 spine master and the `S2` / `S3`
//! walled specimen laws of C2-FIREWALL) and verifies each natively with `daoli_kernel_v2::verify_dcert_v2_against_goal`,
//! exports every pure-`S1` declaration to one `import Init` Lean 4 file, and writes `meta.json`
//! so that Kernel 2 (zero-import WASM) and Kernel 3 (real Lean 4) can re-check the same bytes.
//!
//! Files written into `<DIR>`: `master.{dcert,dgoal}`, `s2_walled_specimen.{dcert,dgoal}`,
//! `s3_walled_specimen.{dcert,dgoal}`, `exported_pure_s1.lean`, `meta.json`.
//!
//! `meta.json` also lists what the pure export left out (`excluded`, with the reason) and the two
//! boundary theorems of C2-FIREWALL, which are pure and must be among the key theorems.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use daoli_kernel_v2::{
    encode_dcert_v2, encode_goal_v2, verify_dcert_v2_against_goal, DeclKindV2, KernelBudget,
    WallTaint,
};
use daoli_wen_core::{
    export_workspace_pure_s1_with_report, parse_module, verify_coalescence,
    ElaboratedWorkspace, Elaborator, Module, Skin, WEN_CORE_EXPORT_NAMESPACE,
};

const C0_SRC: &str = include_str!("../../../../wen-core/00_c0_bootstrap.wenc");
const C1_SRC: &str = include_str!("../../../../wen-core/01_c1_four_laws.wenc");
const C2_SRC: &str = include_str!("../../../../wen-core/02_c2_emergence_and_genesis.wenc");
const C3_SRC: &str = include_str!("../../../../wen-core/03_c3_compression_and_iso.wenc");
const C4_SRC: &str = include_str!("../../../../wen-core/04_c4_complete_tree.wenc");

/// Key pure-`S1` theorems that Kernel 3 must see as `does not depend on any axioms`.
const KEY_THEOREMS: [&str; 136] = [
    "tier6_full_spine_master",
    "tier5_emergence_master",
    "nat_scale_satisfies_laws",
    "zeno_dyadic_never_zero",
    "int_add_neg_equiv_zero",
    "rat_add_le_add",
    "interval_add_sound",
    "quot_universal_factor",
    // The two boundary theorems of C2-FIREWALL: theorems about the walls, with complete proofs.
    "finite_prefix_not_entails",
    "param_indep_not_entails",
    "cover_glued_global_section",
    "cover_mobius_holonomy_refutes_global",
    "dynamic_shield_absorbs_fast_oscillation",
    "micro_zi_composes_to_macro_zi",
    "lin_rollback_preserves_reserve_and_wall",
    "retire_no_false_contradiction",
    "open_locus_no_silent_upgrade",
    "minimal_causal_quotient_universal",
    "alpha_bijection_invariance",
    "coalescence_leverage_gain_iff",
    // Downstream of the `立封` (opaque) barrier `sealed_nat_scale`.
    "sealed_scale_cancel",
    "sealed_scale_unit",
    // The 24/24 compression tree: C2-COVER / C3-ZI / C5-ADAPT twins in 01..02, and the 04 capstones.
    "cover_twist_holonomy_refutes_glue",
    "pigeonhole_3_into_2",
    "dynamic_green_shield_absorbs_oscillation",
    "local_compositionality_beats_exponential",
    "prec_asymm",
    "spacelike_disjoint_footprints_commute",
    "cyclic_gain_gt_one_escapes",
    "bijection_preserves_fiber_split",
    "yu_beyond_bound_refutes_transfer",
    "double_blindness_no_omniscient_zi",
    "endogenous_sigma_genesis",
    // Mother laws of the five completion lanes (C2-SURGERY / C2-OPEN / C2-COVER, C4-HE / C5-ADAPT /
    // C5-ORGANS, C3-LIN / C3-TUI, C5-COALIGN / C5-ATTN-COMP, C2-POSET / C3-MING-YU / C4-DBLIND / C4-KAIWEI).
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
    // Second round: C2-OPEN's unfolding witness and gap laws, C5-COALIGN's two clocks, C5-ATTN-COMP's
    // cached-compression laws, clause (7) of noUltimateStaticCodebook and the full seven-clause law
    // over C4-KAIWEI's endogenous Sigma genesis, and the C1-INT-RAT headline laws.
    "unfolds_gap_new",
    "unfolds_gaps_differ",
    "unfolding_unfolds",
    "unfolding_never_returns",
    "monitor_plant_early_saves_vs_blind_collapse",
    "six_unit_seam_loop_plant",
    "cached_compression_induces_automated_inattention",
    "decompression_restores_lost_distinction",
    "orthogonal_slice_refines_focus",
    "all_old_slices_fail_on_novel_split",
    "compression_attention_capacity_wall",
    "no_ultimate_static_codebook_clause7",
    "no_ultimate_static_codebook_full",
    "endogenous_genesis_separates_split",
    "cached_compression_opens_endogenous_dimension",
    "srat_mul_inv_equiv_one",
    "srat_le_total",
    "srat_zero_ne_one",
    // Third-round fragments: C2-PERSIST / C2-COVER (viability family, list pigeonholes), C3-LIN (M2-M5),
    // C5-ORGANS (anchored coupling) and C5-ATTN-COMP (missing-dimension count).
    "cyclic_pair_dissipative_invariant",
    "contractive_sublevel_certifies_gfp",
    "scale_tube_certifies_kernel",
    "vsim_absorbing_radius_transfer",
    "no_injective_into_shorter_list",
    "card_lower_bound_of_pairwise_sep",
    "stock_unheld",
    "macro_zi_bounded_rehearsal_section_full",
    "lin_rollback_preserves_viability_and_fork_hygiene",
    "lin_temporary_lens_vs_permanent_shift",
    "ambiguity_overflow_absorbing_and_sound",
    "struct_ming_tracks_macro_xiang",
    "anchored_coupling_survives_vs_unanchored_stripped",
    "missing_dims_count_lower_bound",
    // Joint kernels, units, the five-state pool and the stable-list ports.
    "joint_kernel_iff_best_sound",
    "joint_kernel_largest",
    "four_levels",
    "reach_lift_iff_readable_kernels_closed",
    "knows_always_is_joint_iff",
    "joint_kernel_iff_observed_kernel",
    "readable_live_kernels_iff",
    "triple_body_largest",
    "triple_body_iff_outer",
    "pool_runs_forever",
    "pool_body_strict",
    "pool_guard_lost",
    "four_separates",
    "six_separates",
    "local_exact_kernel_iff",
    "labelled_local_exact_kernel_iff",
    "fiber_lift_trace",
    "closed_iff_not_fiber_split",
    "reads_off_iff_fibers",
    "exact_summary_iff_fibers",
    "realized_quotient_exists_iff",
    "least_of_room",
    "optima_lack_iff_bounded",
    "projection_exact_iff",
    "local_exact_iff_trace_exact",
    "kernel_iff_gfp_rel",
    "kernel_iff_cert",
    "param_indep_entails_iff_universal",
    "prefix_factored_closed",
    "param_indep_iff_closed",
    "sound_prefix_monitor_passes_bad",
    "total_safe_iff_nested",
];

/// The two boundary theorems of C2-FIREWALL (pure; also in `KEY_THEOREMS`).
const BOUNDARY_THEOREMS: [&str; 2] = ["finite_prefix_not_entails", "param_indep_not_entails"];

/// Which wall a bundle's root must carry.
#[derive(Clone, Copy)]
enum Wall {
    S1,
    S2,
    S3,
}

impl Wall {
    fn taint(self) -> WallTaint {
        match self {
            Wall::S1 => WallTaint::pure_s1(),
            Wall::S2 => WallTaint::s2(),
            Wall::S3 => WallTaint::s3(),
        }
    }
}

/// `(bundle key, root theorem, expected wall)`.
const BUNDLES: [(&str, &str, Wall); 3] = [
    ("master", "tier6_full_spine_master", Wall::S1),
    // Walled specimens (not results): laws citing a 立封 datum that stands on an observation (验)
    // or on a stance (愿).
    ("s2_walled_specimen", "observed_verdict_specimen_bivalent", Wall::S2),
    ("s3_walled_specimen", "stance_target_specimen_not_entailed", Wall::S3),
];

struct BundleMeta {
    key: &'static str,
    root_name: &'static str,
    sha256_hex: String,
    bytes: usize,
    goal_bytes: usize,
    taint: WallTaint,
    decl_count: usize,
}

fn usage() -> String {
    "usage: wen_core_dump --out-dir <DIR>".to_string()
}

fn parse_out_dir() -> Result<PathBuf, String> {
    let mut args = std::env::args().skip(1);
    let mut out_dir: Option<PathBuf> = None;
    while let Some(a) = args.next() {
        if a == "--out-dir" {
            let v = args.next().ok_or_else(|| format!("--out-dir needs a value\n{}", usage()))?;
            out_dir = Some(PathBuf::from(v));
        } else if let Some(v) = a.strip_prefix("--out-dir=") {
            out_dir = Some(PathBuf::from(v));
        } else if a == "-h" || a == "--help" {
            return Err(usage());
        } else {
            return Err(format!("unknown argument `{}`\n{}", a, usage()));
        }
    }
    out_dir.ok_or_else(usage)
}

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{:02x}", b);
    }
    s
}

fn json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_file(dir: &Path, name: &str, bytes: &[u8]) -> Result<(), String> {
    let p = dir.join(name);
    std::fs::write(&p, bytes).map_err(|e| format!("write {}: {}", p.display(), e))
}

fn elaborate() -> Result<ElaboratedWorkspace, String> {
    let sources = [
        ("00_c0_bootstrap.wenc", C0_SRC),
        ("01_c1_four_laws.wenc", C1_SRC),
        ("02_c2_emergence_and_genesis.wenc", C2_SRC),
        ("03_c3_compression_and_iso.wenc", C3_SRC),
        ("04_c4_complete_tree.wenc", C4_SRC),
    ];
    let mut modules: Vec<Module> = Vec::with_capacity(sources.len());
    for (file, src) in sources {
        modules.push(parse_module(src, Skin::Zh).map_err(|e| format!("parse {}: {}", file, e))?);
    }
    let refs: Vec<&Module> = modules.iter().collect();
    let mut budget = KernelBudget::default();
    // `elaborate_modules` starts from `Elaborator::new()`, i.e. an empty `Env::new()`.
    Elaborator::elaborate_modules(&refs, &mut budget)
        .map_err(|e| format!("elaborate C0..C4 from empty Env::new(): {}", e))
}

fn dump_bundle(
    ws: &ElaboratedWorkspace,
    dir: &Path,
    key: &'static str,
    root_name: &'static str,
    wall: Wall,
) -> Result<BundleMeta, String> {
    let mut budget = KernelBudget::default();
    let id = ws
        .resolve_id(root_name)
        .ok_or_else(|| format!("{}: missing theorem `{}`", key, root_name))?;
    let (bundle, goal) = ws
        .bundle_and_goal_for(id)
        .map_err(|e| format!("{}: bundle_and_goal_for `{}`: {}", key, root_name, e))?;
    let cert = encode_dcert_v2(&bundle, &mut budget)
        .map_err(|e| format!("{}: encode_dcert_v2: {}", key, e))?;
    let goal_bytes = encode_goal_v2(&goal, &mut budget)
        .map_err(|e| format!("{}: encode_goal_v2: {}", key, e))?;
    if !cert.starts_with(b"DCERT\x02") || !goal_bytes.starts_with(b"DGOAL\x02") {
        return Err(format!("{}: wrong wire magic", key));
    }

    // Kernel 1: native Rust `daoli-kernel-v2`, goal-bound.
    let verified = verify_dcert_v2_against_goal(&cert, &goal, &mut budget)
        .map_err(|e| format!("{}: Kernel 1 verify_dcert_v2_against_goal: {}", key, e))?;
    if verified.root_id != id {
        return Err(format!("{}: verified root {} != {}", key, verified.root_id, id));
    }
    if verified.root_taint != wall.taint() {
        return Err(format!(
            "{}: root taint {} != expected {}",
            key,
            verified.root_taint.wall_label(),
            wall.taint().wall_label()
        ));
    }
    if verified.sha256[..] != cert[cert.len() - 32..] {
        return Err(format!("{}: SHA-256 trailer mismatch", key));
    }

    write_file(dir, &format!("{}.dcert", key), &cert)?;
    write_file(dir, &format!("{}.dgoal", key), &goal_bytes)?;
    Ok(BundleMeta {
        key,
        root_name,
        sha256_hex: hex(&verified.sha256),
        bytes: cert.len(),
        goal_bytes: goal_bytes.len(),
        taint: verified.root_taint,
        decl_count: verified.env.len(),
    })
}

fn run() -> Result<(), String> {
    let dir = parse_out_dir()?;
    std::fs::create_dir_all(&dir).map_err(|e| format!("create {}: {}", dir.display(), e))?;

    let ws = elaborate()?;
    let coalescence =
        verify_coalescence(&ws).map_err(|e| format!("coalescence C0..C4: {}", e))?;
    let cited_not_earning: Vec<&str> = coalescence
        .nodes
        .iter()
        .filter(|n| !n.is_terminal && !n.earns_leverage)
        .map(|n| n.node_id.as_str())
        .collect();

    let mut bundles = Vec::with_capacity(BUNDLES.len());
    for (key, root, wall) in BUNDLES {
        bundles.push(dump_bundle(&ws, &dir, key, root, wall)?);
    }

    let mut budget = KernelBudget::default();
    let export = export_workspace_pure_s1_with_report(&ws, &mut budget)
        .map_err(|e| format!("export_workspace_pure_s1_with_report: {}", e))?;
    let theorem_lines: Vec<&str> = export
        .source
        .lines()
        .filter_map(|line| {
            line.strip_prefix("theorem ").and_then(|rest| {
                rest.split(|c: char| c.is_whitespace() || c == '.' || c == ':').next()
            })
        })
        .collect();
    for name in BOUNDARY_THEOREMS {
        if !KEY_THEOREMS.contains(&name) {
            return Err(format!("boundary theorem `{}` is not a key theorem", name));
        }
    }
    for name in KEY_THEOREMS {
        let id = ws
            .resolve_id(name)
            .ok_or_else(|| format!("key theorem `{}` missing from workspace", name))?;
        let decl = ws.env.get(id).ok_or_else(|| format!("key theorem `{}` has no decl", name))?;
        if !matches!(decl.kind, DeclKindV2::Theorem { .. }) || !decl.taint.is_pure_s1() {
            return Err(format!("key theorem `{}` is not a pure-S1 theorem", name));
        }
        if !theorem_lines.contains(&name) {
            return Err(format!("key theorem `{}` missing from the Lean export", name));
        }
    }
    write_file(&dir, "exported_pure_s1.lean", export.source.as_bytes())?;

    let mut meta = String::new();
    meta.push_str("{\n  \"lean_namespace\": ");
    json_str(&mut meta, WEN_CORE_EXPORT_NAMESPACE);
    let _ = write!(
        meta,
        ",\n  \"exported_theorem_count\": {},\n  \"exported_decl_count\": {},\n  \"excluded_count\": {},\n  \"coalescence_nodes\": {},\n  \"earning_nodes\": {},\n  \"terminal_nodes\": {},\n  \"cited_not_earning_nodes\": {},\n  \"opaque_barriers\": {},\n  \"key_theorems\": [",
        theorem_lines.len(),
        export.exported.len(),
        export.excluded.len(),
        coalescence.nodes.len(),
        coalescence.earning_node_count,
        coalescence.terminal_node_count,
        cited_not_earning.len(),
        coalescence.total_opaque_barriers
    );
    for (i, name) in KEY_THEOREMS.iter().enumerate() {
        meta.push_str(if i == 0 { "\n    " } else { ",\n    " });
        json_str(&mut meta, name);
    }
    meta.push_str("\n  ],\n  \"excluded\": [");
    for (i, (name, reason)) in export.excluded.iter().enumerate() {
        meta.push_str(if i == 0 { "\n    " } else { ",\n    " });
        meta.push_str("{ \"name\": ");
        json_str(&mut meta, name);
        meta.push_str(", \"reason\": ");
        json_str(&mut meta, &format!("{:?}", reason));
        meta.push_str(" }");
    }
    meta.push_str("\n  ],\n  \"boundary_theorems\": [");
    for (i, name) in BOUNDARY_THEOREMS.iter().enumerate() {
        meta.push_str(if i == 0 { "\n    " } else { ",\n    " });
        json_str(&mut meta, name);
    }
    meta.push_str("\n  ],\n  \"bundles\": {");
    for (i, b) in bundles.iter().enumerate() {
        meta.push_str(if i == 0 { "\n    " } else { ",\n    " });
        json_str(&mut meta, b.key);
        meta.push_str(": { \"sha256\": ");
        json_str(&mut meta, &b.sha256_hex);
        let _ = write!(meta, ", \"bytes\": {}, \"goal_bytes\": {}, \"root_name\": ", b.bytes, b.goal_bytes);
        json_str(&mut meta, b.root_name);
        let _ = write!(
            meta,
            ", \"pure_s1\": {}, \"has_s2\": {}, \"has_s3\": {}, \"decl_count\": {}, \"wall\": ",
            b.taint.is_pure_s1(),
            b.taint.has_s2,
            b.taint.has_s3,
            b.decl_count
        );
        json_str(&mut meta, b.taint.wall_label());
        meta.push_str(" }");
    }
    meta.push_str("\n  }\n}\n");
    write_file(&dir, "meta.json", meta.as_bytes())?;

    for b in &bundles {
        println!(
            "KERNEL1_VERIFIED {} root={} wall={} bytes={} sha256={}",
            b.key,
            b.root_name,
            b.taint.wall_label(),
            b.bytes,
            b.sha256_hex
        );
    }
    println!(
        "COALESCENCE nodes={} earning={} terminal={} cited_not_earning={:?} opaque_barriers={}",
        coalescence.nodes.len(),
        coalescence.earning_node_count,
        coalescence.terminal_node_count,
        cited_not_earning,
        coalescence.total_opaque_barriers
    );
    println!(
        "EXPORTED_THEOREMS={} EXPORTED_DECLS={} KEY_THEOREMS={}",
        theorem_lines.len(),
        export.exported.len(),
        KEY_THEOREMS.len()
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("wen_core_dump: {}", e);
            ExitCode::FAILURE
        }
    }
}
