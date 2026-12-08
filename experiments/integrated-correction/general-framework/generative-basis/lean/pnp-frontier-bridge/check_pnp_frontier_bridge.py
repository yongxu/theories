#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `PnPFrontierBridge` (3 L1 0-axiom modules + 5 L2 Mathlib modules).

Zero bare `assert` statements; every invariant uses `require(...)`.
Supports:
- `--scan-only`: runs lexical/token/import/naming/anti-drift static gates with zero Lean processes.
- `--with-tampers` (default on full run unless `--skip-tampers` passed): runs tamper suite.
- `--check-only`: verifies live source SHA-256 and Lean kernel audits against committed receipt
  without mutating `utc` or `pnp-frontier-bridge-verification.json`.
"""
from __future__ import annotations

import argparse
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[3]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bset_option\b",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\bprivate\b",
    r"\blemma\b",
    r"\bclass\b",
    r"\binstance\b",
)
MARKET_WORDS = ("cost", "charge", "credit", "pay", "price")
CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "QuantumOperatorLayer",
    "UniversalKernel",
    "OperationalSpace",
    "ProbabilityCore",
    "RealDynamics",
    "ConstructiveSynthesis",
)
PHASE_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer", "UniversalKernel")
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
)

SCOPE = (
    "Constructive P vs NP Frontier Lean 4 bridge under Seeing the Way across three zero-axiom "
    "Init+Becoming.Kernel L1 modules (SpatialPackingWall, MetaComplexityKt, WilliamsBridge) and "
    "five standard-Mathlib L2 modules (CatalyticAndConvexityWalls, WhiteBoxTC0FastCAPP, "
    "SuperlinearWireTC0FastCAPP, WhiteBoxSeamAndDepth3TC0, root PnPFrontierBridge). Per CC2 cross-session "
    "deduplication arbitration (6 Dec 2026), 2D Manhattan physical light-cone geometry "
    "(dist_1 <= T -> Omega(L)) lives authoritatively in OGP1 (OverlapGapGluing). This package covers: "
    "(1) 3D lattice packing radius wall 2^n <= (2*R + 1)^3 and poly-time 1D TM compliance; "
    "(2) Ryan Williams FastCAPP and EasyWitness contradiction for NEXP not subset C plus concrete "
    "GF(2) affine parity #SAT witness; (3) clocked K^t Symmetry-of-Information defect, conditional "
    "Liu-Pass adaptive n-query prefix inversion, and CHOPRS locality barrier vs non-black-box code "
    "access; (4) HJKP convexity ceilings vs Parity_3 (10 > 9), Cook-Mertz ZMod m 3-register "
    "catalytic commutator restoration, collision-bounded randomized gap < 1, and noisy majority-3 "
    "amplification; (5) Tier 1.3 white-box TC^0[s_1 = O(n / log n)] arbitrary-weight LTF "
    "quantile/boundary-refinement FastCAPP wired via WilliamsBridge, Wall 1B budget boundary, and "
    "Theorem A4a-c anti-CHOPRS conservation; (6) Tier 2 (PNP5 / TC0-2) superlinear-width and "
    "superlinear-wire white-box TC^0 FastCAPP breaking PNP4's Wall 1B via Route 1A IS-Collapse, "
    "Route 1B integer-safe Hoeffding freezing + CI-BranchPrune, Route 2 low-rank latent collapse, "
    "and Route 3 Wall 1B-2 dense full-rank expander obstruction; (7) WhiteBoxSeamAndDepth3TC0 "
    "bridging MetaComplexityKt (pK^t / SoI) x Wall 1C SPN de-obfuscation & GAP_2 Murray-Williams "
    "NQP pushdown + fixed-poly vs padded P=NP wall, internalizing quantitative Hoeffding exponential "
    "tails & Berry-Esseen/Gaussian smoothing constants on {0,1}^m, extending IS-Collapse and "
    "Derandomized-RR-CI from depth d=2 to general depth d=3 (s_2 arbitrary via recursive collapse "
    "and two-stage freezing), and proving exact Rademacher characteristic-function cosine-product "
    "factorization, Gram orthogonality/spectral-gap decoupling, and Fourier-smoothing CAPP bounds "
    "probing Wall 1B-2 on concrete Hadamard expanders. Limitations and failure walls: Wall 1B-2 "
    "(dense full-rank regular THR o THR and depth-independent wire exponent for general NEXP not "
    "subset TC^0), Wall 1C (incompressible SPN-obfuscated witnesses without low-pK^t de-obfuscation), "
    "GAP_1 (general P/poly CAPP), GAP_2 (NQP / NEXP lower bounds never entail NP not subset P/poly), "
    "the 4-link OWF-to-NP-completeness missing middle, Finite not-entails Eternal (验 ⊭), Dynamics "
    "not-entails Orientation (独 ⊭), and SpatialPacking not-entails P != NP."
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = (
    "._match_",
    ".match_",
    "._proof_",
    "._simp_",
    "._sunfold",
    "._sparseCasesOn_",
    ".eq_def",
    ".eq_",
)

MODULE_SPECS = [
    {
        "mod": "PnPFrontierBridge.SpatialPackingWall",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/SpatialPackingWall.lean",
        "layer": "L1",
        "expected": frozenset({
            "PnPFrontierBridge.SpatialPackingWall.packing_monotone",
            "PnPFrontierBridge.SpatialPackingWall.exponential_hardware_forces_radius_wall",
            "PnPFrontierBridge.SpatialPackingWall.small_radius_insufficient_for_five_bit_exponential",
            "PnPFrontierBridge.SpatialPackingWall.polytime_1d_tm_obeys_packing_bound",
        }),
    },
    {
        "mod": "PnPFrontierBridge.MetaComplexityKt",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/MetaComplexityKt.lean",
        "layer": "L1",
        "expected": frozenset({
            "PnPFrontierBridge.MetaComplexityKt.bitSize_le_iff",
            "PnPFrontierBridge.MetaComplexityKt.few_bounded_described",
            "PnPFrontierBridge.MetaComplexityKt.not_all_bounded_described",
            "PnPFrontierBridge.MetaComplexityKt.ktAt_sound",
            "PnPFrontierBridge.MetaComplexityKt.fast_inverter_bounds_soi_defect",
            "PnPFrontierBridge.MetaComplexityKt.no_fast_inverter_forces_positive_soi_defect",
            "PnPFrontierBridge.MetaComplexityKt.identity_zero_soi_defect",
            "PnPFrontierBridge.MetaComplexityKt.opaque_bijection_positive_soi_defect",
            "PnPFrontierBridge.MetaComplexityKt.exact_mktp_oracle_breaks_forward_injection",
            "PnPFrontierBridge.MetaComplexityKt.concrete_bit_shift_oracle_inversion",
            "PnPFrontierBridge.MetaComplexityKt.choprs_locality_barrier_refutes_q_local_distinguisher",
            "PnPFrontierBridge.MetaComplexityKt.non_black_box_code_witness_escapes_locality",
        }),
    },
    {
        "mod": "PnPFrontierBridge.WilliamsBridge",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/WilliamsBridge.lean",
        "layer": "L1",
        "expected": frozenset({
            "PnPFrontierBridge.WilliamsBridge.universal_diagonal_separates_family",
            "PnPFrontierBridge.WilliamsBridge.concrete_ntime_hierarchy_witness",
            "PnPFrontierBridge.WilliamsBridge.easyWitness_joins_described",
            "PnPFrontierBridge.WilliamsBridge.williams_algo_to_lb_contradiction",
            "PnPFrontierBridge.WilliamsBridge.williams_dichotomy_of_fast_capp",
            "PnPFrontierBridge.WilliamsBridge.affine_parity_capp_count",
            "PnPFrontierBridge.WilliamsBridge.nexp_lower_bound_never_entails_np_lower_bound",
        }),
    },
    {
        "mod": "PnPFrontierBridge.CatalyticAndConvexityWalls",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/CatalyticAndConvexityWalls.lean",
        "layer": "L2",
        "expected": frozenset({
            "PnPFrontierBridge.CatalyticAndConvexityWalls.hjkp_convexity_linear_ceiling",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.hjkp_quadratic_proxy_ceiling",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.nonconvex_parity3_escapes_quadratic_ceiling",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.cook_mertz_catalytic_commutator",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.catalytic_three_register_exact_restoration",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.catalytic_depth_composition",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.randomized_bgk_collision_upper_bound",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.randomized_bgk_collision_strict_gap",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.noisy_majority3_amplification",
            "PnPFrontierBridge.CatalyticAndConvexityWalls.scalar_dist_from_one_of_strict_gap",
        }),
    },
    {
        "mod": "PnPFrontierBridge.WhiteBoxTC0FastCAPP",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean",
        "layer": "L2",
        "expected": frozenset({
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.evalIntLTF_eq_full_dotInt",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.upper_threshold_kleene_sound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.greedy_quantile_bin_count_le_two_B",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.exact_boundary_refinement_soundness",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_ambig_count_union_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_certified_additive_error",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_capp_promise_iff",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_capp_decides_two_thirds_one_third",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.exponential_weight_ltf_witness",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_subexp_ops_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_linear_saving",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_cube_root_saving",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.tc0_sparse_bottom_williams_separation",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.tc0_sparse_bottom_williams_dichotomy",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.wall_1b_tensor_blowup_above_threshold",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.wall_1b_superlinear_tc0_exceeds_brute_force",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.wall_1b_sharp_phase_dichotomy",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4a_low_deg_poly_zero_advantage",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4a_linf_approx_lower_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4a_sandwiching_gap_lower_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4b_planted_tribe_coupling_tv_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4b_noisy_repetition_hellinger_tv_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4c_dnf_grouping_lower_bound",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4c_magnification_padding_collapse",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.tc0_nexp_separation_never_entails_np_separation",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.sparse_tc0_separation_never_entails_general_tc0_separation",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.sparse_tc0_not_entails_general_tc0",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.whitebox_finite_benchmarks_never_entail_asymptotic_separation",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.whitebox_tc0_bounds_never_entail_orientation",
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.whitebox_tc0_not_entails_orientation",
        }),
    },
    {
        "mod": "PnPFrontierBridge.SuperlinearWireTC0FastCAPP",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/SuperlinearWireTC0FastCAPP.lean",
        "layer": "L2",
        "expected": frozenset({
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.cooccurrence_degree_sum_le_pair_sum",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.cooccurrence_is_turan_lower_bound",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.is_collapse_exact_ltf_equiv",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.is_collapse_exact_sat_soundness",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.is_collapse_subexp_ops_bound",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.is_collapse_breaks_wall_1b_superlinear_width",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.is_collapse_superlinear_balanced_wires",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.concrete_superlinear_width_breaks_pnp4",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.tc0_superlinear_wire_williams_separation",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.tc0_superlinear_wire_williams_dichotomy",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.hoeffdingMargin2_pos",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.hoeffding_disagreement_implies_deviation_ge_margin2",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.hoeffding_freezing_union_bound_soundness",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.ci_branch_prune_certified_error",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.route1b_unbalanced_wire_saving_positive",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.route1b_arbitrary_weights_nine_eighths",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.route1b_general_regular_six_fifths",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.route1b_regular_gap_five_fourths",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.route1b_derandomized_leaf_budget_subexp",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.low_rank_dot_factors_through_latent",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.low_rank_gate_equiv_latent",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.low_rank_circuit_factors_through_latent",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.rank1_exact_latent_collapse",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.rank1_ops_breaks_wall_1b",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.one_sided_tight_partition_soundness",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.const_rank_matousek_breaks_dense_tensor",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.gaussian_moment_sketch_counterexample",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.int_vectors_dependent_of_lt",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.dense_expander_wire_count",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.dense_expander_cooccurrence_complete",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.wall_1b2_is_collapse_forced_singleton",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.wall_1b2_low_rank_forced_full_rank",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.wall_1b2_route1b_single_round_obstruction",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.concrete_wall_1b2_expander_witness",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.superlinear_tc0_nexp_never_entails_np",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.depth2_superlinear_never_entails_general_tc0",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.depth2_superlinear_not_entails_general_tc0",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.superlinear_finite_benchmarks_never_entail_asymptotic_separation",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.superlinear_tc0_bounds_never_entail_orientation",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.superlinear_tc0_not_entails_orientation",
        }),
    },
    {
        "mod": "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxSeamAndDepth3TC0.lean",
        "layer": "L2",
        "expected": frozenset({
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.deobf_is_seam_gives_bounded_described",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_low_pkt_is_deobfuscation_exact_eval",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_low_pkt_rank_deobfuscation_exact_eval",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_deobfuscation_subexp_ops_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_incompressible_spn_resists_low_pkt",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_deobfuscation_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.murray_williams_nqp_pushdown_crossover",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.murray_williams_nqp_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.concrete_murray_williams_nqp_crossover",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fixed_poly_vs_padded_pnp_noncontradiction",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.rademacher_cosh_mgf_le",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fair_bernoulli_weight_mgf_le",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.dotInt_centered_mgf_le",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.hoeffding_upper_tail_bitcube",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.hoeffding_lower_tail_bitcube",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.hoeffding_freezing_disagreement_exp_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.hoeffding_freezing_internalized_union_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.sumListReal_sq_dotInt_centered_eq",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.one_div_sqrt_two_pi_le_half",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.berry_esseen_smoothing_interval_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.evalDepth3_eq_upperThresholdCircuit",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_is_collapse_exact_depth2_equiv",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_recursive_is_collapse_exact_ltf_equiv",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_recursive_is_collapse_exact_sat_soundness",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_recursive_is_collapse_subexp_ops",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_is_collapse_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_ci_branch_prune_certified_error",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_two_stage_freezing_union_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_route1b_two_stage_saving_positive",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_derandomized_leaf_budget_subexp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.charFunCos_eq_prod_cos",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gram_orthogonal_decouples_quad_form",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gram_spectral_gap_sandwiches_quad_form",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fourier_smoothing_capp_certified_error",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fourier_smoothing_decides_capp_promise",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fourier_truncation_subexp_ops_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1b2_fourier_probe_never_entails_general_tc0",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1b2_depth3_and_fourier_not_entails_general_tc0",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_low_pkt_seam_never_entails_unconditional_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_not_entails_unconditional_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap1_structured_capp_never_entails_general_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap1_structured_capp_not_entails_general_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap2_nqp_lower_bound_never_entails_np_lower_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.seam_finite_benchmarks_never_entail_eternal_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.seam_complexity_invariants_never_entail_orientation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.seam_not_entails_orientation",
        }),
    },
    {
        "mod": "PnPFrontierBridge",
        "rel": "pnp-frontier-bridge/PnPFrontierBridge.lean",
        "layer": "L2",
        "expected": frozenset({
            "PnPFrontierBridge.pnp_finite_monitors_never_entail_eternal_premise",
            "PnPFrontierBridge.pnp_complexity_invariants_never_entail_orientation",
            "PnPFrontierBridge.spatial_packing_never_entails_p_ne_np",
        }),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
    # Gate 2/3c & naming hygiene on declarations (no `firewall` substring, no `_h*` binders, no market words)
    decl_pat = re.compile(
        r"(?m)^(?:(?:noncomputable|protected)\s+)*(?:theorem|def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)"
    )
    for dm in decl_pat.finditer(code):
        dname = dm.group(1)
        require("firewall" not in dname.lower(), f"Gate 3c forbidden 'firewall' identifier {dname!r} in {path.name}")
        for mw in MARKET_WORDS:
            require(mw not in dname.lower(), f"Market word {mw!r} in declaration {dname!r} in {path.name}")
    thm_line_pat = re.compile(r"(?m)^theorem\s+([A-Za-z0-9_.']+)((?:[^\n]|\n(?![\n]|(?:theorem|def|abbrev|structure|inductive|end|/--)\b))*?):=")
    for tm in thm_line_pat.finditer(code):
        tname, sig = tm.group(1), tm.group(2)
        if ":=" in sig:
            sig = sig.split(":=", 1)[0]
        bad_binder = re.search(r"[\({]\s*(_[A-Za-z][A-Za-z0-9_']*)\s*:", sig)
        require(bad_binder is None, f"Gate 2 suspicious unused binder {bad_binder and bad_binder.group(1)!r} on {tname}")


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to `.olean` and audit axioms/imports/helpers via Lean kernel."""
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_pnp_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        comp = run_lean_cmd(["-DwarningAsError=true", "-o", str(olean_path), str(source_path)], extra_lean_path=tmp_dir)
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        safe_tag = "_".join(parts)
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=tmp_dir)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp_mod = line.split("\t", 1)[1].strip()
                header_imports.append(imp_mod)
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden direct import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp_mod = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp_mod)
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden transitive import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts_row = line.split("\t")
            require(len(parts_row) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_row
            total_env_constants += 1
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
            axs = sorted([a for a in ax_str.split(",") if a])
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
            if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                extra = set(axs) - set(allowed_compiler)
                require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                compiler_helpers[name] = axs
            else:
                extra = set(axs) - set(allowed_authored)
                require(
                    not extra,
                    f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                )
                if kind == "theorem":
                    authored_theorems[name] = axs
                else:
                    authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "declarations": (
                [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
                + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
            ),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def check_frozen_untouched() -> list[str]:
    proc = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git status failed: {proc.stderr}")
    touched = []
    for line in proc.stdout.splitlines():
        if len(line) >= 4:
            rel = line[3:].strip().split(" -> ")[-1].strip('"')
            for prefix in FROZEN_PREFIXES:
                require(not rel.startswith(prefix), f"Frozen path modified: {rel}")
            touched.append(rel)
    return touched


def run_tampers(static_only: bool = False) -> bool:
    tamper_script = HERE / "test_pnp_frontier_bridge_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    cmd = [sys.executable, "-B", "-O", str(tamper_script), "-v"]
    if static_only:
        cmd.append("--static-only")
    proc = subprocess.run(
        cmd,
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--with-tampers", action="store_true")
    ap.add_argument("--scan-only", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    args = ap.parse_args()

    require(len(SCOPE) >= 200, "Gate 4 SCOPE must be >= 200 characters")
    root_path = HERE / "PnPFrontierBridge.lean"
    contracts_path = HERE / "PnPFrontierBridge" / "HeadlineContracts.lean"
    out_path = HERE / "pnp-frontier-bridge-verification.json"
    require(root_path.exists(), f"Missing {root_path}")
    require(contracts_path.exists(), f"Missing {contracts_path}")
    check_frozen_untouched()
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)
    scan_source(contracts_path, PHASE_FORBIDDEN_IMPORTS)

    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        forb = CORE_FORBIDDEN_IMPORTS if spec["layer"] == "L1" else PHASE_FORBIDDEN_IMPORTS
        scan_source(src_path, forb)

    if args.scan_only:
        tampers_ok = False if args.skip_tampers else run_tampers(static_only=True)
        print(json.dumps({
            "mode": "scan-only",
            "status": "static-ok",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "module_count": len(MODULE_SPECS),
            "scope_len": len(SCOPE),
        }, ensure_ascii=False, indent=2))
        return 0

    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_pnp_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            is_l1 = spec["layer"] == "L1"
            forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset() if is_l1 else STANDARD_AXIOMS,
                allowed_compiler=frozenset({"propext"}) if is_l1 else STANDARD_AXIOMS,
                forbidden_imports=forb,
                expected_theorems=spec["expected"],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-bridges",
                "axiom_policy": (
                    "zero-axiom-authored (Init+Becoming.Kernel; zero transitive Mathlib)"
                    if is_l1
                    else "standard-mathlib"
                ),
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

        contracts_res = run_lean_cmd(["-DwarningAsError=true", str(contracts_path)], extra_lean_path=shared_dir)
        require(
            contracts_res.returncode == 0,
            f"HeadlineContracts check failed:\nSTDOUT:\n{contracts_res.stdout}\nSTDERR:\n{contracts_res.stderr}",
        )

    tampers_ok = False if args.skip_tampers else run_tampers(static_only=False)

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("schema_version") == 3, "Committed receipt schema_version != 3")
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(
            json.dumps(committed.get("modules"), sort_keys=True) == json.dumps(modules_out, sort_keys=True),
            "Committed receipt modules differ from live kernel audit",
        )
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "PnPFrontierBridge",
        "bridge_module": "PnPFrontierBridge",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
