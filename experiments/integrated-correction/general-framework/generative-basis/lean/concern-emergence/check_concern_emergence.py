#!/usr/bin/env python3
"""AI-written (28 November 2026) canonical Tier B verifier for `#26 ConcernEmergence` (`26/26` periphery).

Pure stdlib + repo helpers, safe under `python3 -B -O` (uses explicit `require`, never bare `assert`).
Compiles the full import closure of `#26 ConcernEmergence` cleanly across:
  1. `ConcernEmergence.Core` (`L1`, `Init` + frozen `Becoming.*` + `GenerativeViability.Core` +
     `ScaleIrreducibility.Core` + `OpenOntology.Core`, strictly 0 Mathlib imports & 0 authored axioms),
  2. `ConcernEmergence.ScaleConcern` (`L1`, `Init` + frozen `Becoming.*` + `ConcernEmergence.Core` +
     `OpenOntology.ScaleCondensation`, strictly 0 Mathlib imports & 0 authored axioms),
  3. `ConcernEmergence.ContinuousPhase` (`L2`, whitelisted Mathlib + L2 foundations, strictly 0
     project-L3 direct or transitive imports — enforcing zero imports from `QuantumOperatorLayer`,
     `OpenOntology.OperatorTower`, `ScaleIrreducibility.OperatorBoundary`,
     `GenerativeViability.DynamicSubalgebraBoundary`, `ConcernEmergence.QuantumConcern`,
     `UniversalKernel.Instances`, and `UniversalKernel.PeriodicTable`; note that Mathlib's general
     `Analysis` closure independently includes `Mathlib.Analysis.CStarAlgebra.Basic`),
  4. `ConcernEmergence.CompositionalOpen` (`L2`, coupled Willems handoffs),
  5. `ConcernEmergence.QuantumConcern` (`L3`, whitelisted Mathlib + `QuantumOperatorLayer.*` +
     `OpenOntology.OperatorTower`),
  6. `ConcernEmergence.PeriodicTable` (`L1`–`L3` master table synthesis + 4-dimension `not_entails`),
  7. `ConcernEmergence` (package root import-only barrel, 0 declarations, 0 commands, kernel-audited),
audits kernel environment constants (including inductive constructors and `eqStemIsCtor` on imported
`.congr_simp` lemmas), declaration hygiene (including zero discarded `have _ :=` joins),
`MARKET_WORDS`, pre-built Mathlib whitelist, L1 Mathlib isolation, L2-vs-project-L3 import isolation,
fail-closed frozen Tier A receipt & live Tier A source SHA-256 verification, fail-closed tamper
report schema & SHA-256 validation, and axiom footprints, and writes
`concern-emergence-verification.json` + retained artifacts under `concern-emergence-checks/<utc>/`.
Pass `--with-tampers` to also run the negative semantic tamper suite in
`test_concern_emergence_tampers.py`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

sys.dont_write_bytecode = True

PACKAGE_DIR = Path(__file__).resolve().parent
LEAN_ROOT = PACKAGE_DIR.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402

MANIFEST_FILE = LEAN_ROOT / "periphery-manifest.json"
TOOLCHAIN_FILE = LEAN_ROOT / "lean-toolchain"
TOOLCHAIN = (
    TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    if TOOLCHAIN_FILE.is_file()
    else "leanprover/lean4:v4.30.0-rc2"
)
DEFAULT_MATHLIB_REVISION = (
    json.loads(MANIFEST_FILE.read_text(encoding="utf-8")).get("mathlib_revision", "")
    if MANIFEST_FILE.is_file()
    else "ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa"
)

PACKAGE_MODULES = (
    "ConcernEmergence.Core",
    "ConcernEmergence.ScaleConcern",
    "ConcernEmergence.ContinuousPhase",
    "ConcernEmergence.CompositionalOpen",
    "ConcernEmergence.QuantumConcern",
    "ConcernEmergence.PeriodicTable",
    "ConcernEmergence",
)
PACKAGE_MODULE_SET = frozenset(PACKAGE_MODULES)
CORE_ONLY_MODULES = frozenset({
    "ConcernEmergence.Core",
    "ConcernEmergence.ScaleConcern",
})
L2_NO_L3_MODULES = frozenset({
    "ConcernEmergence.ContinuousPhase",
    "ConcernEmergence.CompositionalOpen",
})
# Forbidden project-L3 module prefixes for L2 modules (`L2_NO_L3_MODULES`).
# This enforces strictly zero project-L3 direct or transitive imports; Mathlib's
# general `Analysis` closure independently pulls in `Mathlib.Analysis.CStarAlgebra.Basic`,
# which is an upstream Mathlib library module rather than a project-L3 module.
PROJECT_L3_MODULE_PREFIXES = (
    "QuantumOperatorLayer",
    "OpenOntology.OperatorTower",
    "ScaleIrreducibility.OperatorBoundary",
    "GenerativeViability.DynamicSubalgebraBoundary",
    "ConcernEmergence.QuantumConcern",
    "UniversalKernel.Instances",
    "UniversalKernel.PeriodicTable",
)
L3_MODULE_PREFIXES = PROJECT_L3_MODULE_PREFIXES
L2_L3_ISOLATION_POLICY = (
    "Enforces zero direct or transitive project-L3 imports "
    "(QuantumOperatorLayer, OpenOntology.OperatorTower, ScaleIrreducibility.OperatorBoundary, "
    "GenerativeViability.DynamicSubalgebraBoundary, ConcernEmergence.QuantumConcern, "
    "UniversalKernel.Instances, UniversalKernel.PeriodicTable) in L2_NO_L3_MODULES; "
    "Mathlib's general Analysis closure independently includes Mathlib.Analysis.CStarAlgebra.Basic."
)
TARGET_MODULE = "ConcernEmergence"
BRIDGE_MODULE = "ConcernEmergence"
PACKAGE_NUMBER = 26
RECEIPT_FILE = PACKAGE_DIR / "concern-emergence-verification.json"
RETAINED_DIR = PACKAGE_DIR / "concern-emergence-checks"
TAMPER_SCRIPT = PACKAGE_DIR / "test_concern_emergence_tampers.py"
REPO_ROOT = LEAN_ROOT.parents[4]
FOUNDATION_FREEZE_FILE = REPO_ROOT / "_process" / "FOUNDATION-FREEZE-v1.json"
FROZEN_CORE_RECEIPT = BECOMING_DIR / "becoming-verification.json"
EXPECTED_CORE_RECEIPT_UTC = "20261128T082552.154214Z"
EXPECTED_CORE_RECEIPT_SHA256 = "d7cec5c6878694a61b973047175fb7eaad1f8327085aac3a6f4fdc9df27e5f24"
EXPECTED_FROZEN_CORE_RECEIPT_UTC = EXPECTED_CORE_RECEIPT_UTC
EXPECTED_FROZEN_CORE_RECEIPT_SHA256 = EXPECTED_CORE_RECEIPT_SHA256
# Only explicitly registered legacy bridge files living under `becoming/Becoming/`
# outside Tier A `becoming-verification.json`, each required to be present on disk
# and verified live against its pinned passed receipt (UTC + SHA-256 + live source hash).
EXPECTED_FALLIBLE_INQUIRY_RECEIPT_UTC = "20261128T085329.552400Z"
EXPECTED_FALLIBLE_INQUIRY_RECEIPT_SHA256 = "4c1cacc646759ddcc1b3dff6b2bd94dbfef6bb690296b6c5d1922e98bfa6f575"
EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED = 472
FROZEN_CORE_LEGACY_BRIDGE_RECEIPTS: dict[str, tuple[str, Path]] = {
    "becoming/Becoming/FallibleInquiry.lean": (
        "Becoming.FallibleInquiry",
        BECOMING_DIR / "fallible-inquiry-verification.json",
    ),
}

# Pinned exact tamper-suite sets & metadata bindings (Astra P0-1 / P1-2 & Opus P2-7):
# validate_tamper_report enforces strict uniqueness, exact set equality, and exact
# per-entry (module, target_decl[, mode]) metadata bindings against these constants.
EXPECTED_MODULE_CONTROLS = frozenset({
    "ConcernEmergence.Core",
    "ConcernEmergence.ScaleConcern",
    "ConcernEmergence.ContinuousPhase",
    "ConcernEmergence.CompositionalOpen",
    "ConcernEmergence.QuantumConcern",
    "ConcernEmergence.PeriodicTable",
})
EXPECTED_PROBE_METADATA: dict[str, tuple[str, str]] = {
    "CM1_countermodel_drop_embed_inj_admits_aliasing": ("ConcernEmergence.Core", "cm1_drop_embed_inj_admits_entity_aliasing"),
    "CM2_countermodel_drop_entity_reserve_le_admits_relabel": ("ConcernEmergence.Core", "cm2_drop_entity_reserve_le_admits_relabel_probeB"),
    "T1_drop_embed_inj_in_aliasing_rejection": ("ConcernEmergence.Core", "anchored_concernHandoff_rejects_entity_aliasing_probe"),
    "T2_drop_entity_reserve_le_in_relabel_rejection": ("ConcernEmergence.Core", "anchored_concernHandoff_rejects_relabel_probe"),
    "T6_drop_stabilization_in_harmBehavRefineEq": ("ConcernEmergence.ScaleConcern", "harmBehavRefineEq_stabilized_congruent_probe"),
    "T7_drop_harm_invariance_in_condensationConcernHandoff": ("ConcernEmergence.ScaleConcern", "condensationConcernHandoff_probe"),
    "T10_relax_w3_micro_exhaustion_careIface": ("ConcernEmergence.ScaleConcern", "w3MicroConeStage_exhausts_at_reserve_5_probe"),
    "T12_weaken_supercritical_assort_strict_ineq": ("ConcernEmergence.ContinuousPhase", "supercritical_wide_concern_invades_probe"),
    "T13_weaken_bistable_tipping_ineq_in_hysteresis": ("ConcernEmergence.ContinuousPhase", "bistable_hysteresis_irreversibility_probe"),
    "T20_coupled_core_rejects_zero_observable": ("ConcernEmergence.PeriodicTable", "coupled_core_nonzero_obs_probe"),
    "T21_coupled_core_rejects_constant_macro_step": ("ConcernEmergence.PeriodicTable", "coupled_core_nonconst_step_probe"),
    "T22_coupled_core_rejects_constant_l3_state": ("ConcernEmergence.PeriodicTable", "coupled_core_state_indexed_l3_probe"),
    "T23_drop_inhabited_witness_on_multi_dim_firewall": ("ConcernEmergence.PeriodicTable", "concernEmergence_multi_dim_firewall_probe"),
    "T24_drop_independent_on_coupled_firewall": ("ConcernEmergence.PeriodicTable", "concernEmergence_coupled_firewall_of_independent_probe"),
    "T25_remove_verified_inflow": ("ConcernEmergence.ContinuousPhase", "verified_inflow_probe"),
    "T31_forget_port_compatibility": ("ConcernEmergence.CompositionalOpen", "network_wiring_probe"),
    "T32_require_unaffordable_micro_for_row": ("ConcernEmergence.PeriodicTable", "dualCoreConstructiveRow_decoder_probe"),
}
EXPECTED_PROBE_CONTROLS = frozenset(EXPECTED_PROBE_METADATA)
EXPECTED_TAMPER_METADATA: dict[str, tuple[str, str, str]] = {
    "T1_drop_embed_inj_in_aliasing_rejection": ("ConcernEmergence.Core", "anchored_concernHandoff_rejects_entity_aliasing_probe", "append_probe_replace"),
    "T2_drop_entity_reserve_le_in_relabel_rejection": ("ConcernEmergence.Core", "anchored_concernHandoff_rejects_relabel_probe", "append_probe_replace"),
    "T3_drop_concerned_premise_in_concern_monotone_obligations": ("ConcernEmergence.Core", "concernHandoff_preserves_concern_obligations", "replace"),
    "T4_flip_non_sealing_to_concern_sealing": ("ConcernEmergence.Core", "open_concern_universal_non_sealing", "replace"),
    "T5_inflate_concern_tower_entity_count": ("ConcernEmergence.Core", "concern_tower_exceeds_every_fixed_circle", "replace"),
    "T6_drop_stabilization_in_harmBehavRefineEq": ("ConcernEmergence.ScaleConcern", "harmBehavRefineEq_stabilized_congruent_probe", "append_probe_replace"),
    "T7_drop_harm_invariance_in_condensationConcernHandoff": ("ConcernEmergence.ScaleConcern", "condensationConcernHandoff_probe", "append_probe_replace"),
    "T8_tighten_w3_sharp_cone_ceiling": ("ConcernEmergence.ScaleConcern", "concern_scale_cone_necessity", "replace"),
    "T9_relax_w3_partition_uniqueness_ceiling": ("ConcernEmergence.ScaleConcern", "concern_unique_viable_partition_of_dom4", "replace"),
    "T10_relax_w3_micro_exhaustion_careIface": ("ConcernEmergence.ScaleConcern", "w3MicroConeStage_exhausts_at_reserve_5_probe", "append_probe_replace"),
    "T11_flip_careField_vulnerable_flag_to_false": ("ConcernEmergence.ScaleConcern", "careField_concern_handoff_admits_vulnerable_and_rejects_predator", "replace"),
    "T12_weaken_supercritical_assort_strict_ineq": ("ConcernEmergence.ContinuousPhase", "supercritical_wide_concern_invades_probe", "append_probe_replace"),
    "T13_weaken_bistable_tipping_ineq_in_hysteresis": ("ConcernEmergence.ContinuousPhase", "bistable_hysteresis_irreversibility_probe", "append_probe_replace"),
    "T14_weaken_discount_threshold_strict_ineq": ("ConcernEmergence.ContinuousPhase", "discount_myopia_phase_threshold_iff", "replace"),
    "T15_tighten_silent_breach_harm_threshold": ("ConcernEmergence.ContinuousPhase", "excess_harm_leakage_breaks_minority_protection_witness", "replace"),
    "T16_tighten_exact_one_eighth_leakage_sharpness": ("ConcernEmergence.ContinuousPhase", "paramLeakyHarmKernel_viability_iff", "replace"),
    "T17_weaken_quantumConcernStage_commutant_d_pos": ("ConcernEmergence.QuantumConcern", "quantumConcernStage_commutant_blind_then_healed", "replace"),
    "T18_flip_quantumConcernStage_noncommuting_harm": ("ConcernEmergence.QuantumConcern", "quantumConcernStage_noncommuting_monitoring_harms_other", "replace"),
    "T19_inflate_bell_chsh_bound_above_tsirelson": ("ConcernEmergence.QuantumConcern", "l3_entangled_relational_concern_wall", "replace"),
    "T20_coupled_core_rejects_zero_observable": ("ConcernEmergence.PeriodicTable", "coupled_core_nonzero_obs_probe", "append_probe_replace"),
    "T21_coupled_core_rejects_constant_macro_step": ("ConcernEmergence.PeriodicTable", "coupled_core_nonconst_step_probe", "append_probe_replace"),
    "T22_coupled_core_rejects_constant_l3_state": ("ConcernEmergence.PeriodicTable", "coupled_core_state_indexed_l3_probe", "append_probe_replace"),
    "T23_drop_inhabited_witness_on_multi_dim_firewall": ("ConcernEmergence.PeriodicTable", "concernEmergence_multi_dim_firewall_probe", "append_probe_replace"),
    "T24_drop_independent_on_coupled_firewall": ("ConcernEmergence.PeriodicTable", "concernEmergence_coupled_firewall_of_independent_probe", "append_probe_replace"),
    "T25_remove_verified_inflow": ("ConcernEmergence.ContinuousPhase", "verified_inflow_probe", "append_probe_replace"),
    "T26_shift_sharp_tube": ("ConcernEmergence.ContinuousPhase", "measured_error_tube_attained", "replace"),
    "T27_reverse_lower_basin_drift": ("ConcernEmergence.ContinuousPhase", "synergyODE_basin_drift", "replace"),
    "T28_put_weight_on_fourth_sector": ("ConcernEmergence.PeriodicTable", "w3_tower_unused_mass", "replace"),
    "T29_merge_ft_with_itself": ("ConcernEmergence.PeriodicTable", "w3_merge_ff_ft_breaks_trace", "replace"),
    "T30_hide_asynchronous_boundary_escape": ("ConcernEmergence.CompositionalOpen", "asynchronous_boundary_step", "replace"),
    "T31_forget_port_compatibility": ("ConcernEmergence.CompositionalOpen", "network_wiring_probe", "append_probe_replace"),
    "T32_require_unaffordable_micro_for_row": ("ConcernEmergence.PeriodicTable", "dualCoreConstructiveRow_decoder_probe", "replace"),
}
EXPECTED_TAMPERS = frozenset(EXPECTED_TAMPER_METADATA)
EXPECTED_RULE9_OWNERS: dict[tuple[str, str], tuple[str, str]] = {
    ("ConcernEmergence.concernHandoff_preserves_concern_obligations", "OpenOntology.admissibleHandoff_preserves_source_obligation"):
        ("ConcernEmergence.Core", "OpenOntology.Core"),
    ("ConcernEmergence.open_concern_universal_non_sealing", "OpenOntology.open_ontology_universal_non_sealing"):
        ("ConcernEmergence.Core", "OpenOntology.Core"),
    ("ConcernEmergence.endogenous_concern_widening_phase_transition", "Becoming.DownstreamConcernAndMediatedReturn.mediated_chain_viable_of_le_two_h"):
        ("ConcernEmergence.Core", "Becoming.DownstreamConcernAndMediatedReturn"),
    ("ConcernEmergence.endogenous_concern_widening_phase_transition", "Becoming.EndogenousOrder.adaptive_order_converges_increasingInOwn"):
        ("ConcernEmergence.Core", "Becoming.EndogenousOrder"),
    ("ConcernEmergence.greedy_multi_entity_concern_barrier", "GenerativeViability.martyrdom_overgiving_crashes_giver_and_dependent"):
        ("ConcernEmergence.Core", "GenerativeViability.LoveField"),
    ("ConcernEmergence.scope_ladder_concern_escalation", "Becoming.EvaluativeIndependence.scope_ladder_strict_separations"):
        ("ConcernEmergence.Core", "Becoming.EvaluativeIndependence"),
    ("ConcernEmergence.ScaleConcern.harmContextEq_core_is_coarsest_harm_lumpable", "Becoming.«定后遍后则核为其内最粗同行之类»"):
        ("ConcernEmergence.ScaleConcern", "Becoming.GrammarLaws"),
    ("ConcernEmergence.ScaleConcern.w2_dynamics_only_minority_erasure_wall", "Becoming.unresolved_fiber_forces_joint_action"):
        ("ConcernEmergence.ScaleConcern", "Becoming.Frame"),
    ("ConcernEmergence.ScaleConcern.w2_dynamics_only_minority_erasure_wall", "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness"):
        ("ConcernEmergence.ScaleConcern", "Becoming.OplaxHistory"),
    ("ConcernEmergence.ScaleConcern.concern_scale_cone_necessity", "GenerativeViability.boundary_sweet_spot_sandwich"):
        ("ConcernEmergence.ScaleConcern", "GenerativeViability.Core"),
    ("ConcernEmergence.ScaleConcern.w3_macro_kernel_lifts_to_micro_closedLoop", "OpenOntology.ScaleCondensation.condensedProcess_kernel_iff"):
        ("ConcernEmergence.ScaleConcern", "OpenOntology.ScaleCondensation"),
    ("ConcernEmergence.ScaleConcern.open_careFieldGate_coalition_phase_transition", "Becoming.ScopeDynamics.reciprocal_coupling_stabilizes_scope"):
        ("ConcernEmergence.ScaleConcern", "Becoming.ScopeDynamics"),
    ("ConcernEmergence.ScaleConcern.careField_concern_handoff_admits_vulnerable_and_rejects_predator", "GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation"):
        ("ConcernEmergence.ScaleConcern", "GenerativeViability.LoveField"),
    ("ConcernEmergence.ContinuousPhase.approxCondensation_minority_harm_tube", "OpenOntology.ContinuousCondensation.approxCondensation_transfers_viability_kernel"):
        ("ConcernEmergence.ContinuousPhase", "OpenOntology.ContinuousCondensation"),
    ("ConcernEmergence.ContinuousPhase.approxCondensation_minority_harm_tube", "ObservationalFidelity.viability_risk_transfer_bound"):
        ("ConcernEmergence.ContinuousPhase", "ObservationalFidelity"),
    ("ConcernEmergence.QuantumConcern.l3_noncommuting_care_disturbance_wall", "OpenOntology.OperatorTower.tower_stage_noncommuting_disturbance_wall"):
        ("ConcernEmergence.QuantumConcern", "OpenOntology.OperatorTower"),
    ("ConcernEmergence.QuantumConcern.l3_entangled_relational_concern_wall", "QuantumOperatorLayer.quantum_local_marginal_cannot_split_bell_action"):
        ("ConcernEmergence.QuantumConcern", "QuantumOperatorLayer.EvaluativeFirewallBridge"),
    ("ConcernEmergence.PeriodicTable.concern_emergence_periodic_table", "UniversalKernel.universal_kernel_periodic_table_synthesis"):
        ("ConcernEmergence.PeriodicTable", "UniversalKernel"),
    ("ConcernEmergence.PeriodicTable.concern_emergence_periodic_table", "OpenOntology.PeriodicTable.open_ontology_periodic_table"):
        ("ConcernEmergence.PeriodicTable", "OpenOntology.PeriodicTable"),
    ("ConcernEmergence.PeriodicTable.concern_emergence_periodic_table", "Becoming.ScaleIrreducibility.PeriodicTable.scale_irreducibility_periodic_table"):
        ("ConcernEmergence.PeriodicTable", "ScaleIrreducibility.PeriodicTable"),
    ("ConcernEmergence.PeriodicTable.openFuture_condensation_iff", "OpenOntology.ScaleCondensation.condensedProcess_trace_lift"):
        ("ConcernEmergence.PeriodicTable", "OpenOntology.ScaleCondensation"),
    ("ConcernEmergence.PeriodicTable.openFuture_condensation_iff", "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff"):
        ("ConcernEmergence.PeriodicTable", "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture"),
    ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "Becoming.Kernel.Modal.exactSummary_iff_fibers"):
        ("ConcernEmergence.PeriodicTable", "Becoming.Kernel.Modal"),
    ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "Becoming.ScaleIrreducibility.ContinuousMargin.approxSummary_zero_recovers_exact"):
        ("ConcernEmergence.PeriodicTable", "ScaleIrreducibility.ContinuousMargin"),
    ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "OperationalSpace.Models.QuantumL3.l3_commutative_recovers_l2"):
        ("ConcernEmergence.PeriodicTable", "OperationalSpace.Models.QuantumL3"),
    ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise"):
        ("ConcernEmergence.PeriodicTable", "Becoming.PremiseRecognition"),
    ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "ConstructiveSynthesis.ReflectiveCapture.openFuture_not_entails_target_choice"):
        ("ConcernEmergence.PeriodicTable", "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture"),
    ("ConcernEmergence.ContinuousPhase.measured_error_tube", "discrete_gronwall_prod_general"):
        ("ConcernEmergence.ContinuousPhase", "Mathlib.Analysis.ODE.DiscreteGronwall"),
    ("ConcernEmergence.ContinuousPhase.replicatorODE_local_exists", "IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt"):
        ("ConcernEmergence.ContinuousPhase", "Mathlib.Analysis.ODE.PicardLindelof"),
    ("ConcernEmergence.ContinuousPhase.storage_antitone_of_supply_nonpos", "antitoneOn_of_deriv_nonpos"):
        ("ConcernEmergence.ContinuousPhase", "Mathlib.Analysis.Calculus.Deriv.MeanValue"),
    ("ConcernEmergence.ContinuousPhase.storage_le_gronwallBound", "le_gronwallBound_of_liminf_deriv_right_le"):
        ("ConcernEmergence.ContinuousPhase", "Mathlib.Analysis.ODE.Gronwall"),
    ("ConcernEmergence.PeriodicTable.w3_post_channel_row", "QuantumOperatorLayer.kernelToKraus_applyDensity_diag"):
        ("ConcernEmergence.PeriodicTable", "QuantumOperatorLayer.QuantumCommutativeBridge"),
    ("ConcernEmergence.CompositionalOpen.network_sublevel_and_components_certify", "OperationalSpace.Willems.CyclicNetwork.sublevel_certifies_kernel"):
        ("ConcernEmergence.CompositionalOpen", "OperationalSpace.WillemsDissipative"),
    ("ConcernEmergence.CompositionalOpen.quadratic_handoff_certifies_kernel", "OperationalSpace.Willems.quadratic_small_gain_certifies_kernel"):
        ("ConcernEmergence.CompositionalOpen", "OperationalSpace.WillemsDissipative"),
    ("ConcernEmergence.CompositionalOpen.asynchronous_small_gain_escape", "OperationalSpace.Willems.small_gain_gt_one_escapes_parametric"):
        ("ConcernEmergence.CompositionalOpen", "OperationalSpace.WillemsDissipative"),
    ("ConcernEmergence.PeriodicTable.w3_tower_label_trace", "QuantumOperatorLayer.centralProj_mul_trace_eq"):
        ("ConcernEmergence.PeriodicTable", "QuantumOperatorLayer.SubalgebraBoundary"),
}
EXPECTED_RULE9_JOINS = frozenset(EXPECTED_RULE9_OWNERS)

EXTERNAL_ROOTS = frozenset({"Init", "Std", "Lean", "Mathlib"})
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ZERO_AXIOMS = frozenset()
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

DISALLOWED_TOKENS = re.compile(
    r"\b(?:lemma|class|opaque|private|sorry|admit|axiom|unsafe|native_decide|implemented_by|run_cmd|elab|elab_rules|macro|macro_rules)\b|debug\.skipKernelTC"
)
UNNAMED_INSTANCE = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:scoped|local)?\s*instance\b(?:\s*[:(\[{])")
DISCARDED_HAVE_JOIN = re.compile(
    r"\bhave\s+_\b\s*(?::=|:(?:(?!\b(?:theorem|def|structure|inductive|abbrev|instance|end)\b)[\s\S])*?:=)"
)

INDUCT_DR_SUFFIXES = mc.STRUCT_DR_SUFFIXES | {
    "ctorElim",
    "below",
    "brecOn",
    "ibelow",
    "binductionOn",
}
INDUCT_AUX_SUFFIXES = mc.STRUCT_AUX_SUFFIXES | {
    "ctorElim",
    "ctorElimType",
    "below",
    "brecOn",
    "brecOn.go",
    "brecOn.eq",
    "ibelow",
    "binductionOn",
}
SIZEOF_AUX_RE = re.compile(r"^_sizeOf_\d+$")


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise RuntimeError(str(msg) if msg else "ConcernEmergence verification check failed")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def is_l3_module(mod_name: str) -> bool:
    return any(
        mod_name == prefix or mod_name.startswith(prefix + ".")
        for prefix in L3_MODULE_PREFIXES
    )


def resolve_lean_binary() -> tuple[list[str], Path, str]:
    env_lean = os.environ.get("LEAN")
    if env_lean:
        cand = Path(env_lean).expanduser().resolve()
        require(cand.is_file(), f"LEAN binary missing: {cand}")
    else:
        which_proc = subprocess.run(
            ["elan", "which", "lean"],
            cwd=str(LEAN_ROOT),
            capture_output=True,
            text=True,
        )
        if which_proc.returncode == 0 and which_proc.stdout.strip():
            cand = Path(which_proc.stdout.strip()).resolve()
        else:
            tc_dir = TOOLCHAIN.replace("/", "--").replace(":", "---")
            cand = (Path.home() / ".elan" / "toolchains" / tc_dir / "bin" / "lean").resolve()
    require(cand.is_file(), f"Lean binary not found: {cand}")
    ver = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=True)
    lean_version = ver.stdout.strip().splitlines()[0]
    short_ver = TOOLCHAIN.split(":v", 1)[-1]
    require(
        re.match(rf"^Lean \(version {re.escape(short_ver)}(?:,|\)|\s|$)", lean_version) is not None,
        f"Lean version mismatch: got {lean_version!r}, expected toolchain {TOOLCHAIN!r}",
    )
    return [str(cand)], cand, lean_version


def resolve_mathlib_project() -> Path:
    env_proj = os.environ.get("SYSTEMS_MATHLIB_PROJECT")
    if env_proj:
        cand = Path(env_proj).expanduser().resolve()
        if (cand / "lake-manifest.json").is_file() and (cand / ".lake/packages/mathlib").is_dir():
            return cand
    if (LEAN_ROOT / "lake-manifest.json").is_file() and (LEAN_ROOT / ".lake/packages/mathlib").is_dir():
        return LEAN_ROOT
    common_proc = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
    )
    if common_proc.returncode == 0 and common_proc.stdout.strip():
        common_git = Path(common_proc.stdout.strip())
        if not common_git.is_absolute():
            common_git = (LEAN_ROOT / common_git).resolve()
        else:
            common_git = common_git.resolve()
        common_lean = common_git.parent / "experiments/integrated-correction/general-framework/generative-basis/lean"
        if (common_lean / "lake-manifest.json").is_file() and (common_lean / ".lake/packages/mathlib").is_dir():
            return common_lean
    fallback = (Path.home() / "repos/生生不息").resolve()
    require(
        (fallback / "lake-manifest.json").is_file() and (fallback / ".lake/packages/mathlib").is_dir(),
        f"Could not resolve Mathlib project containing lake-manifest.json and .lake/packages/mathlib (checked LEAN_ROOT, git-common-dir, {fallback})",
    )
    return fallback


def mathlib_paths(
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
) -> tuple[Path, list[Path]]:
    project = resolve_mathlib_project()
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = project / manifest.get("packagesDir", ".lake/packages")
    ml_rev = next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"]
    require(ml_rev == mathlib_revision, f"Mathlib revision mismatch in lake-manifest.json: {ml_rev} != {mathlib_revision}")
    head_rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True).strip()
    require(head_rev == mathlib_revision, f"Mathlib git HEAD mismatch: {head_rev} != {mathlib_revision}")
    ml_tc = (packages / "mathlib/lean-toolchain").read_text(encoding="utf-8").strip()
    require(ml_tc == toolchain, f"Mathlib lean-toolchain mismatch: {ml_tc} != {toolchain}")
    libs = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if (p / ".lake/build/lib/lean").is_dir()]
    require(libs, f"No prebuilt package .olean dirs found under {packages}")
    return packages, libs


def build_module_index() -> dict[str, list[Path]]:
    index = core.module_index()
    package_roots = (
        LEAN_ROOT / "operational-space",
        LEAN_ROOT / "constructive-synthesis",
        LEAN_ROOT / "universal-kernel",
        LEAN_ROOT / "quantum-operator-layer",
        LEAN_ROOT / "generative-viability",
        LEAN_ROOT / "scale-irreducibility",
        LEAN_ROOT / "open-ontology",
        (LEAN_ROOT.parent.parent.parent.parent / "shared-encounter" / "lean").resolve(),
        PACKAGE_DIR,
    )
    for pkg_root in package_roots:
        if not pkg_root.is_dir():
            continue
        for p in sorted(pkg_root.rglob("*.lean")):
            rel = p.relative_to(pkg_root)
            if any(part.startswith(".") or part.endswith("-checks") for part in rel.parts):
                continue
            mod_name = ".".join(rel.with_suffix("").parts)
            index[mod_name] = [p]
    return index


def resolve_closure(index: dict[str, list[Path]], target: str) -> tuple[list[str], list[str]]:
    order: list[str] = []
    seen: set[str] = set()
    mathlib_imports: set[str] = set()

    def visit(name: str) -> None:
        root = name.split(".")[0]
        if root in EXTERNAL_ROOTS:
            if root == "Mathlib":
                mathlib_imports.add(name)
            return
        if name in seen:
            return
        paths = index.get(name, [])
        require(len(paths) == 1, f"Ambiguous or missing Lean module {name!r}: {[str(p) for p in paths]}")
        seen.add(name)
        for dep in core.imports_of(paths[0].read_bytes()):
            visit(dep)
        order.append(name)

    visit(target)
    return order, sorted(mathlib_imports)


DISALLOWED_MATHLIB_FRAGMENTS = ("Sorry", "sorry", "ExtractGoal", "Testing", "Arbitrary")


def check_mathlib_whitelist(packages_dir: Path, mathlib_imports: list[str]) -> None:
    ml_lib = packages_dir / "mathlib/.lake/build/lib/lean"
    require(ml_lib.is_dir(), f"Missing built Mathlib lib dir: {ml_lib}")
    for mod in mathlib_imports:
        require(
            mod.startswith("Mathlib."),
            f"Unexpected non-Mathlib entry in mathlib_imports: {mod}",
        )
        require(
            not any(frag in mod for frag in DISALLOWED_MATHLIB_FRAGMENTS),
            f"Disallowed Mathlib import: {mod}",
        )
        rel_olean = mod.replace(".", "/") + ".olean"
        require((ml_lib / rel_olean).is_file(), f"Unbuilt Mathlib import (missing .olean): {rel_olean}")


def scan_package_sources(sources: dict[str, bytes]) -> dict[str, list[dict[str, str]]]:
    registries: dict[str, list[dict[str, str]]] = {}
    for mod_name in PACKAGE_MODULES:
        src_text = sources[mod_name].decode("utf-8")
        code = mc.strict_code_only(src_text)
        m_bad = DISALLOWED_TOKENS.search(code)
        require(m_bad is None, f"[{mod_name}] Forbidden Lean token `{m_bad.group(0) if m_bad else ''}` in source")
        require(UNNAMED_INSTANCE.search(code) is None, f"[{mod_name}] Unnamed typeclass instance found")
        m_discard = DISCARDED_HAVE_JOIN.search(code)
        require(
            m_discard is None,
            f"[{mod_name}] Forbidden discarded `have _ :=` join found in source: {(m_discard.group(0) if m_discard else '')!r}",
        )
        if mod_name == TARGET_MODULE:
            # Root re-export barrel must be import-only: zero declarations and zero commands
            for idx, line in enumerate(code.splitlines(), start=1):
                s = line.strip()
                if not s or s.startswith("import "):
                    continue
                raise RuntimeError(
                    f"[{mod_name}] Root re-export module must be import-only with 0 declarations/commands (line {idx}: {s!r})"
                )
            registries[mod_name] = []
        else:
            reg = mc.strict_scan(src_text, mod_name)
            for item in reg:
                bad_words = sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                require(not bad_words, f"[{mod_name}] Market word(s) {bad_words} in declaration {item['name']}")
            require(len(reg) > 0, f"[{mod_name}] Empty declaration registry")
            registries[mod_name] = reg
    return registries


AUX_SUFFIX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+|_unsafe_rec|_sunfold|mutual_\d+)$"
)
# Lean permits Unicode identifiers, including the subscript in smallGainWeight₂.eq_1.
IMPORTED_CONGR_RE = re.compile(r"^([^\W\d][\w']*(?:\.[^\W\d][\w']*)*)\.(?:eq_\d+|eq_def|congr_simp|match_\d+.*)$")


def _ctor_suffixes(parent: str, ctors: set[str]) -> set[str]:
    prefix = parent + "."
    return {c[len(prefix) :] for c in ctors if c.startswith(prefix)}


def _is_ctor_dr_suffix(suf: str, ctor_sufs: set[str]) -> bool:
    if suf in ctor_sufs:
        return True
    for cs in ctor_sufs:
        if suf in (f"{cs}.noConfusion", f"{cs}.elim"):
            return True
    return False


def _is_ctor_aux_suffix(suf: str, ctor_sufs: set[str]) -> bool:
    if _is_ctor_dr_suffix(suf, ctor_sufs):
        return True
    for cs in ctor_sufs:
        if suf in (
            f"{cs}._flat_ctor",
            f"{cs}.inj",
            f"{cs}.injEq",
            f"{cs}.sizeOf_spec",
        ):
            return True
    return False


def audit_concern_emergence_env(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: frozenset[str],
) -> tuple[dict, dict[str, set[str]], dict[str, set[str]]]:
    """Strict kernel environment constant & import audit matching `module_checker` plus inductive constructors, `_unsafe_rec`/`_sunfold`, `eqStemIsCtor` on imported `.congr_simp`, and L3 import tracking."""
    comp_priv_re = mc.compiler_private_re(target)
    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, f"[{target}] Missing ENV_AUDIT_DONE in audit output")
    reported_count = int(done.group(1))
    direct_imports = sorted({m.group(1).strip() for m in re.finditer(r"^ENV_DIRECT_IMPORT\t([^\t\n]+)$", env_output, re.M)})
    all_imports = sorted({m.group(1).strip() for m in re.finditer(r"^ENV_IMPORT\t([^\t\n]+)$", env_output, re.M)})
    require(len(all_imports) > 0, f"[{target}] Missing ENV_IMPORT entries in audit output")
    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {f.strip() for f in sm.group(2).split(",") if f.strip()}
    induct_ctors: dict[str, set[str]] = {}
    for im in re.finditer(r"^ENV_INDUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        induct_ctors[im.group(1).strip()] = {c.strip() for c in im.group(2).split(",") if c.strip()}

    env_consts: dict[str, tuple[list[str], bool, bool, bool, str, bool]] = {}
    all_axioms: set[str] = set()
    compiler_priv_count = 0
    for m in re.finditer(
        r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)\t([^\t\n]*)\t(true|false)$",
        env_output,
        re.M,
    ):
        cname = m.group(1).strip()
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        is_inst, has_dr, eq_stem_imp = m.group(3) == "true", m.group(4) == "true", m.group(5) == "true"
        eq_stem_mod = m.group(6).strip()
        eq_stem_is_ctor = m.group(7) == "true"
        if "._private." in cname or cname.startswith("_private."):
            require(
                comp_priv_re.fullmatch(cname) is not None and not has_dr and not is_inst,
                f"[{target}] Unclassified private constant in environment: {cname}",
            )
            compiler_priv_count += 1
        require(set(axs) <= set(allowed_axioms), f"[{target}] Disallowed axioms in {cname}: {axs}")
        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            cname in core.MARKET_ALLOWED or not bad_words,
            f"[{target}] Market word(s) {bad_words} in environment constant {cname}",
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp, eq_stem_mod, eq_stem_is_ctor)
        all_axioms.update(axs)

    require(
        len(env_consts) == reported_count and reported_count >= len(registry),
        f"[{target}] Environment count mismatch: parsed={len(env_consts)}, reported={reported_count}, registry={len(registry)}",
    )
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, f"[{target}] Registry declarations missing from environment: {missing}")

    reg_kinds = {item["name"]: item["kind"] for item in registry}
    all_imports_set = set(all_imports)
    ctor_suf_map = {
        p: _ctor_suffixes(p, induct_ctors.get(p, set()))
        for p, kind in reg_kinds.items()
        if kind in ("structure", "inductive")
    }
    for cname, (_, is_inst, has_dr, eq_stem_imp, eq_stem_mod, eq_stem_is_ctor) in env_consts.items():
        if is_inst:
            is_size_of = any(
                reg_kinds.get(p) in ("structure", "inductive") and cname == f"{p}._sizeOf_inst"
                for p in reg_kinds
            )
            require(is_size_of or reg_kinds.get(cname) == "instance", f"[{target}] Unnamed instance: {cname}")
        if has_dr and cname not in reg_kinds:
            struct_dr = any(
                reg_kinds.get(p) in ("structure", "inductive")
                and cname.startswith(p + ".")
                and (
                    cname[len(p) + 1 :] in INDUCT_DR_SUFFIXES
                    or cname[len(p) + 1 :] in struct_fields.get(p, set())
                    or _is_ctor_dr_suffix(cname[len(p) + 1 :], ctor_suf_map.get(p, set()))
                )
                for p in reg_kinds
            )
            require(struct_dr, f"[{target}] Authored declaration missing from registry: {cname}")
        if cname in reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1 :]
                if not has_dr and not is_inst and AUX_SUFFIX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive"):
                    local_congr_ok = (
                        not has_dr
                        and not is_inst
                        and suf.endswith(".congr_simp")
                        and (
                            suf[: -len(".congr_simp")] in ctor_suf_map.get(p, set())
                            or suf[: -len(".congr_simp")] in struct_fields.get(p, set())
                            or (
                                kind == "structure"
                                and p in struct_fields
                                and not induct_ctors.get(p)
                                and suf == "mk.congr_simp"
                            )
                        )
                    )
                    enum_to_ctor_ok = (
                        kind == "inductive"
                        and not has_dr
                        and not is_inst
                        and suf == "toCtorIdx"
                    )
                    if (
                        suf in INDUCT_AUX_SUFFIXES
                        or suf in struct_fields.get(p, set())
                        or _is_ctor_aux_suffix(suf, ctor_suf_map.get(p, set()))
                        or local_congr_ok
                        or enum_to_ctor_ok
                        or (not has_dr and SIZEOF_AUX_RE.fullmatch(suf) is not None)
                    ):
                        matched = True
                        break
        if (
            not matched
            and not has_dr
            and not is_inst
            and eq_stem_imp
            and eq_stem_mod != ""
            and eq_stem_mod != target
            and eq_stem_mod in all_imports_set
            and IMPORTED_CONGR_RE.fullmatch(cname)
            and (not cname.endswith(".congr_simp") or eq_stem_is_ctor)
        ):
            matched = True
        require(matched, f"[{target}] Unclassified non-registry constant in environment: {cname}")

    kernel_mathlib_direct = [m for m in direct_imports if m == "Mathlib" or m.startswith("Mathlib.")]
    kernel_mathlib_transitive = [m for m in all_imports if m == "Mathlib" or m.startswith("Mathlib.")]
    kernel_l3_direct = [m for m in direct_imports if is_l3_module(m)]
    kernel_l3_transitive = [m for m in all_imports if is_l3_module(m)]
    return (
        {
            "module_constants": reported_count,
            "source_private_declarations": 0,
            "compiler_private_constants": compiler_priv_count,
            "axioms": sorted(all_axioms),
            "kernel_direct_imports": direct_imports,
            "kernel_transitive_import_count": len(all_imports),
            "kernel_mathlib_direct_imports": kernel_mathlib_direct,
            "kernel_mathlib_transitive_count": len(kernel_mathlib_transitive),
            "kernel_l3_direct_imports": kernel_l3_direct,
            "kernel_l3_transitive_imports": kernel_l3_transitive,
            "kernel_l3_transitive_count": len(kernel_l3_transitive),
        },
        induct_ctors,
        struct_fields,
    )


def run_module_audit(
    mod_name: str,
    registry: list[dict[str, str]],
    command: list[str],
    lean_env: dict[str, str],
    work_dir: Path,
    allowed_axioms: frozenset[str],
    packages_dir: Path,
) -> tuple[dict, str, str, list[dict]]:
    audit_path = work_dir / (mod_name.replace(".", "_") + "_Audit.lean")
    audit_src = f"""import Lean
import {mod_name}
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module"
  let mdata := env.header.moduleData[idx.toNat]!
  for imp in mdata.imports do
    IO.println s!"ENV_DIRECT_IMPORT\\t{{imp.module}}"
  for imp in env.header.imports do
    IO.println s!"ENV_AUDIT_HEADER_IMPORT\\t{{imp.module}}"
  for m in env.allImportedModuleNames do
    IO.println s!"ENV_IMPORT\\t{{m}}"
  let mut count : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      count := count + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      let isInst ← liftCoreM <| Lean.Meta.isInstance n
      let dr ← liftCoreM <| findDeclarationRanges? n
      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false
      let eqStemMod := match env.getModuleIdxFor? n.getPrefix with | some pidx => if pidx != idx then toString (env.header.moduleNames[pidx.toNat]!) else "" | none => ""
      let eqStemIsCtor := match env.find? n.getPrefix with | some (.ctorInfo _) => true | _ => false
      IO.println s!"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\\t{{eqStemMod}}\\t{{eqStemIsCtor}}"
      if let some si := getStructureInfo? env n then
        IO.println s!"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}"
      if let some (.inductInfo iv) := env.find? n then
        IO.println s!"ENV_INDUCT\\t{{n}}\\t{{iv.ctors}}"
  IO.println s!"ENV_AUDIT_DONE COUNT={{count}}"
"""
    audit_path.write_text(audit_src, encoding="utf-8")
    proc = subprocess.run(
        [*command, str(audit_path)],
        env=lean_env,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        timeout=TIMEOUT,
    )
    require(proc.returncode == 0, f"Environment audit failed for {mod_name}:\n{proc.stderr}\n{proc.stdout}")

    audit_allowed = frozenset({"propext"}) if mod_name in CORE_ONLY_MODULES else allowed_axioms
    env_summary, induct_ctors, struct_fields = audit_concern_emergence_env(
        proc.stdout, registry, target=mod_name, allowed_axioms=audit_allowed
    )

    if mod_name == TARGET_MODULE:
        require(
            env_summary["module_constants"] == 0,
            f"[{mod_name}] Root import-only barrel must declare 0 kernel constants; got {env_summary['module_constants']}",
        )

    if mod_name in CORE_ONLY_MODULES:
        require(
            not env_summary["kernel_mathlib_direct_imports"] and env_summary["kernel_mathlib_transitive_count"] == 0,
            f"[{mod_name}] Kernel import audit detected Mathlib in L1 0-axiom module: "
            f"direct={env_summary['kernel_mathlib_direct_imports']}, "
            f"transitive_count={env_summary['kernel_mathlib_transitive_count']}",
        )
        require(
            not env_summary["kernel_l3_direct_imports"] and not env_summary["kernel_l3_transitive_imports"],
            f"[{mod_name}] Kernel import audit detected project-L3 module(s) in L1 0-axiom module: "
            f"direct={env_summary['kernel_l3_direct_imports']}, "
            f"transitive={env_summary['kernel_l3_transitive_imports']}",
        )
    else:
        check_mathlib_whitelist(packages_dir, env_summary["kernel_mathlib_direct_imports"])
        if mod_name in L2_NO_L3_MODULES:
            require(
                not env_summary["kernel_l3_direct_imports"] and not env_summary["kernel_l3_transitive_imports"],
                f"[{mod_name}] Kernel import audit detected project-L3 direct/transitive import(s) in L2 module: "
                f"direct={env_summary['kernel_l3_direct_imports']}, "
                f"transitive={env_summary['kernel_l3_transitive_imports']}",
            )

    decl_rows: list[dict] = []
    axs_map: dict[str, list[str]] = {}
    authored_axioms: set[str] = set()
    gen_axioms: set[str] = set()
    reg_kinds = {item["name"]: item["kind"] for item in registry}
    reg_names = set(reg_kinds)
    struct_inj_eq_propext: list[str] = []
    for raw_line in proc.stdout.splitlines():
        if raw_line.startswith("ENV_CONST\t"):
            _, cname, raw_axs, raw_inst, raw_dr, _, _, _ = raw_line.split("\t")
            axs = sorted(a.strip() for a in raw_axs.strip("[] ").split(",") if a.strip())
            is_inst = raw_inst == "true"
            has_dr = raw_dr == "true"
            axs_map[cname] = axs
            if cname in reg_names:
                authored_axioms.update(axs)
            else:
                gen_axioms.update(axs)
            if mod_name in CORE_ONLY_MODULES and axs:
                require(
                    cname.endswith(".injEq") and cname not in reg_names and not has_dr and not is_inst,
                    f"[{mod_name}] Authored/unexpected axiom in Core constant {cname}: {axs}",
                )
                stem = cname[: -len(".injEq")]
                is_verified_ctor = any(
                    reg_kinds.get(p) in ("structure", "inductive")
                    and (
                        stem in induct_ctors.get(p, set())
                        or (
                            reg_kinds.get(p) == "structure"
                            and p in struct_fields
                            and not induct_ctors.get(p)
                            and stem == f"{p}.mk"
                        )
                    )
                    for p in reg_kinds
                )
                require(
                    axs == ["propext"] and is_verified_ctor,
                    f"[{mod_name}] Core constant {cname} has axiom(s) {axs} not bound to a verified ENV_INDUCT/ENV_STRUCT constructor",
                )
                struct_inj_eq_propext.append(cname)
    for item in registry:
        cname = item["name"]
        axs = axs_map.get(cname, [])
        if mod_name in CORE_ONLY_MODULES:
            require(axs == [], f"[{mod_name}] Core authored declaration {cname} must have 0 axioms; got {axs}")
        decl_rows.append({"name": cname, "kind": item["kind"], "axioms": axs})

    env_summary["authored_axioms"] = sorted(authored_axioms)
    env_summary["compiler_generated_axioms"] = sorted(gen_axioms)
    env_summary["struct_inj_eq_propext"] = sorted(struct_inj_eq_propext)

    require("sorryAx" not in env_summary["axioms"], f"[{mod_name}] Forbidden sorryAx detected")
    if mod_name in CORE_ONLY_MODULES:
        require(
            env_summary["authored_axioms"] == [],
            f"[{mod_name}] Core authored_axioms must be empty; got {env_summary['authored_axioms']}",
        )
        require(
            set(env_summary["compiler_generated_axioms"]) <= {"propext"},
            f"[{mod_name}] Core compiler_generated_axioms must be subset of {{propext}}; got {env_summary['compiler_generated_axioms']}",
        )
    else:
        require(
            set(env_summary["axioms"]) <= STANDARD_AXIOMS,
            f"[{mod_name}] Disallowed axioms: {env_summary['axioms']}",
        )
    return env_summary, audit_src, proc.stdout, decl_rows


def _is_exact_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def verify_frozen_core_receipt() -> dict:
    require(FROZEN_CORE_RECEIPT.is_file(), f"Missing frozen core receipt: {FROZEN_CORE_RECEIPT}")
    require(
        FOUNDATION_FREEZE_FILE.is_file(),
        f"Missing foundation freeze manifest (fail-closed): {FOUNDATION_FREEZE_FILE}",
    )
    require(
        EXPECTED_CORE_RECEIPT_UTC == EXPECTED_FROZEN_CORE_RECEIPT_UTC,
        f"Pinned UTC constant mismatch: {EXPECTED_CORE_RECEIPT_UTC!r} != {EXPECTED_FROZEN_CORE_RECEIPT_UTC!r}",
    )
    require(
        EXPECTED_CORE_RECEIPT_SHA256 == EXPECTED_FROZEN_CORE_RECEIPT_SHA256,
        f"Pinned SHA-256 constant mismatch: {EXPECTED_CORE_RECEIPT_SHA256!r} != {EXPECTED_FROZEN_CORE_RECEIPT_SHA256!r}",
    )
    bv_bytes = FROZEN_CORE_RECEIPT.read_bytes()
    bv = json.loads(bv_bytes.decode("utf-8"))
    require(bv.get("status") == "passed", f"Frozen core receipt status is not 'passed': {bv.get('status')!r}")
    require(
        bv.get("core_compiles_from_prelude") is True,
        f"Frozen core receipt core_compiles_from_prelude is not True: {bv.get('core_compiles_from_prelude')!r}",
    )
    actual_utc = bv.get("utc")
    require(isinstance(actual_utc, str) and bool(actual_utc), f"Frozen core receipt missing utc: {actual_utc!r}")
    actual_sha256 = sha256_bytes(bv_bytes)

    freeze = json.loads(FOUNDATION_FREEZE_FILE.read_text(encoding="utf-8"))
    tier_a: dict | None = None
    for bar in freeze.get("freeze_bar", []):
        if isinstance(bar, dict) and isinstance(bar.get("tier_a"), dict):
            tier_a = bar["tier_a"]
            break
    if tier_a is None and isinstance(freeze.get("tier_a"), dict):
        tier_a = freeze["tier_a"]
    require(
        isinstance(tier_a, dict),
        f"FOUNDATION-FREEZE-v1.json missing tier_a entry: {FOUNDATION_FREEZE_FILE}",
    )
    expected_utc = tier_a.get("expected_core_receipt_utc")
    require(
        isinstance(expected_utc, str) and bool(expected_utc),
        f"FOUNDATION-FREEZE-v1.json missing tier_a.expected_core_receipt_utc: {FOUNDATION_FREEZE_FILE}",
    )
    require(
        expected_utc == EXPECTED_CORE_RECEIPT_UTC,
        f"FOUNDATION-FREEZE-v1.json tier_a.expected_core_receipt_utc mismatch: {expected_utc!r} != pinned {EXPECTED_CORE_RECEIPT_UTC!r}",
    )
    top_utc = freeze.get("core_receipt_utc")
    if top_utc is not None:
        require(
            top_utc == expected_utc,
            f"FOUNDATION-FREEZE-v1.json core_receipt_utc mismatch: {top_utc!r} != {expected_utc!r}",
        )
    require(
        actual_utc == expected_utc,
        f"Frozen core receipt UTC mismatch: {actual_utc!r} != expected {expected_utc!r} ({FOUNDATION_FREEZE_FILE})",
    )
    manifest_sha = tier_a.get("expected_core_receipt_sha256")
    if manifest_sha is not None:
        require(
            isinstance(manifest_sha, str) and manifest_sha == EXPECTED_CORE_RECEIPT_SHA256,
            f"FOUNDATION-FREEZE-v1.json tier_a.expected_core_receipt_sha256 mismatch: {manifest_sha!r} != {EXPECTED_CORE_RECEIPT_SHA256!r}",
        )
    expected_sha256 = EXPECTED_CORE_RECEIPT_SHA256
    require(
        actual_sha256 == expected_sha256,
        f"Frozen core receipt SHA-256 mismatch: {actual_sha256} != expected {expected_sha256}",
    )

    # Astra P1-5: verify EVERY live Tier A source file against the frozen receipt's recorded SHA-256s,
    # and verify EVERY live `.lean` file under `becoming/Becoming/**/*.lean` (including `Becoming/Kernel/*.lean`)
    # plus `becoming/Becoming.lean` is accounted for in the frozen receipt (or an audited legacy bridge receipt).
    bv_source_paths = bv.get("source_paths")
    bv_source_sha256 = bv.get("source_sha256")
    require(
        isinstance(bv_source_paths, dict) and len(bv_source_paths) > 0,
        f"Frozen core receipt missing non-empty source_paths: {FROZEN_CORE_RECEIPT}",
    )
    require(
        isinstance(bv_source_sha256, dict) and set(bv_source_paths.keys()) == set(bv_source_sha256.keys()),
        f"Frozen core receipt source_paths / source_sha256 key mismatch: {FROZEN_CORE_RECEIPT}",
    )
    req_kernel_mods = tier_a.get("required_kernel_modules", [])
    if isinstance(req_kernel_mods, list):
        missing_kernel = [m for m in req_kernel_mods if m not in bv_source_paths]
        require(
            not missing_kernel,
            f"Frozen core receipt missing required_kernel_modules from FOUNDATION-FREEZE-v1.json: {missing_kernel}",
        )

    checked: list[str] = []
    recorded_rel_paths: set[str] = set()
    for mod_name, rel_path in sorted(bv_source_paths.items()):
        require(
            isinstance(rel_path, str) and bool(rel_path),
            f"Frozen core receipt invalid source path for {mod_name!r}: {rel_path!r}",
        )
        expected_mod_sha = bv_source_sha256.get(mod_name)
        require(
            isinstance(expected_mod_sha, str) and len(expected_mod_sha) == 64,
            f"Frozen core receipt invalid SHA-256 for {mod_name!r}: {expected_mod_sha!r}",
        )
        live_path = (LEAN_ROOT / rel_path).resolve()
        require(
            live_path.is_file(),
            f"Live Tier A source file missing on disk: {rel_path} (module {mod_name!r})",
        )
        live_sha = sha256_file(live_path)
        require(
            live_sha == expected_mod_sha,
            f"Live Tier A source file SHA-256 mismatch for {rel_path} ({mod_name}): "
            f"live={live_sha} != frozen={expected_mod_sha}",
        )
        norm_rel = Path(rel_path).as_posix()
        recorded_rel_paths.add(norm_rel)
        checked.append(norm_rel)

    becoming_tree_root = BECOMING_DIR / "Becoming"
    require(becoming_tree_root.is_dir(), f"Missing Tier A Becoming directory: {becoming_tree_root}")
    live_becoming_files: list[Path] = sorted(becoming_tree_root.rglob("*.lean"))
    becoming_root_lean = BECOMING_DIR / "Becoming.lean"
    require(becoming_root_lean.is_file(), f"Missing Tier A root file: {becoming_root_lean}")
    live_becoming_files.append(becoming_root_lean)

    unlisted_files: list[str] = []
    legacy_bridges_verified: list[str] = []
    legacy_bridge_pins: dict[str, tuple[str, str]] = {
        "becoming/Becoming/FallibleInquiry.lean": (
            EXPECTED_FALLIBLE_INQUIRY_RECEIPT_UTC,
            EXPECTED_FALLIBLE_INQUIRY_RECEIPT_SHA256,
        ),
    }
    for live_file in live_becoming_files:
        norm_rel = live_file.relative_to(LEAN_ROOT).as_posix()
        if norm_rel in recorded_rel_paths:
            continue
        if norm_rel in FROZEN_CORE_LEGACY_BRIDGE_RECEIPTS:
            bridge_mod, bridge_receipt_path = FROZEN_CORE_LEGACY_BRIDGE_RECEIPTS[norm_rel]
            require(
                norm_rel in legacy_bridge_pins,
                f"Legacy bridge {norm_rel} lacks pinned receipt UTC/SHA-256",
            )
            expected_bridge_utc, expected_bridge_sha = legacy_bridge_pins[norm_rel]
            require(
                bridge_receipt_path.is_file(),
                f"Missing legacy bridge receipt for {norm_rel}: {bridge_receipt_path}",
            )
            bridge_receipt_bytes = bridge_receipt_path.read_bytes()
            actual_bridge_receipt_sha = sha256_bytes(bridge_receipt_bytes)
            require(
                actual_bridge_receipt_sha == expected_bridge_sha,
                f"Legacy bridge receipt SHA-256 mismatch for {bridge_receipt_path}: "
                f"actual={actual_bridge_receipt_sha} != expected={expected_bridge_sha}",
            )
            bridge_receipt = json.loads(bridge_receipt_bytes.decode("utf-8"))
            require(
                bridge_receipt.get("status") == "passed",
                f"Legacy bridge receipt {bridge_receipt_path} status is not 'passed': {bridge_receipt.get('status')!r}",
            )
            require(
                bridge_receipt.get("utc") == expected_bridge_utc,
                f"Legacy bridge receipt UTC mismatch for {bridge_receipt_path}: "
                f"actual={bridge_receipt.get('utc')!r} != expected={expected_bridge_utc!r}",
            )
            bridge_sha_map = bridge_receipt.get("source_sha256")
            require(
                isinstance(bridge_sha_map, dict) and bridge_mod in bridge_sha_map,
                f"Legacy bridge receipt {bridge_receipt_path} missing source_sha256[{bridge_mod!r}]",
            )
            live_bridge_sha = sha256_file(live_file)
            require(
                live_bridge_sha == bridge_sha_map[bridge_mod],
                f"Live legacy bridge SHA-256 mismatch for {norm_rel}: "
                f"live={live_bridge_sha} != receipt={bridge_sha_map[bridge_mod]}",
            )
            legacy_bridges_verified.append(norm_rel)
        else:
            unlisted_files.append(norm_rel)

    require(
        not unlisted_files,
        f"Unlisted live Tier A Lean file(s) under becoming/Becoming/ not recorded in becoming-verification.json: {unlisted_files}",
    )
    missing_legacy = sorted(set(FROZEN_CORE_LEGACY_BRIDGE_RECEIPTS) - set(legacy_bridges_verified))
    require(
        not missing_legacy,
        f"Expected live legacy bridge file(s) missing from becoming/Becoming/: {missing_legacy}",
    )
    require(
        len(live_becoming_files) == EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED,
        f"Live becoming/Becoming tree file count mismatch: audited={len(live_becoming_files)} != expected={EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED}",
    )
    sorted_legacy = sorted(legacy_bridges_verified)
    require(
        sorted_legacy == ["becoming/Becoming/FallibleInquiry.lean"],
        f"Unexpected verified legacy bridges set: {sorted_legacy}",
    )

    return {
        "frozen_core_receipt_utc": actual_utc,
        "frozen_core_receipt_expected_utc": expected_utc,
        "frozen_core_receipt_expected_sha256": expected_sha256,
        "frozen_core_receipt_verified": True,
        "frozen_core_receipt_sha256": actual_sha256,
        "frozen_core_live_sources_verified": len(checked),
        "frozen_core_becoming_tree_audited": len(live_becoming_files),
        "frozen_core_legacy_bridges_verified": sorted_legacy,
        "frozen_core_legacy_bridge_receipt_utc": EXPECTED_FALLIBLE_INQUIRY_RECEIPT_UTC,
        "frozen_core_legacy_bridge_receipt_sha256": EXPECTED_FALLIBLE_INQUIRY_RECEIPT_SHA256,
    }


def validate_rule9_owners(pair: tuple[str, str], target_module: object, dependency_module: object) -> None:
    require(pair in EXPECTED_RULE9_OWNERS, f"Unexpected Rule 9 join pair: {pair!r}")
    expected = EXPECTED_RULE9_OWNERS[pair]
    actual = (target_module, dependency_module)
    require(actual == expected, f"Rule 9 module ownership mismatch for {pair!r}: expected {expected!r}, got {actual!r}")


def validate_tamper_report(raw_report: object) -> dict:
    """Fail-closed schema validation for `test_concern_emergence_tampers.run_all_tampers` output (Astra P0-1 / P1-4 & Opus P2-7).

    Never accepts `None`, partial dicts, duplicates, or `in_type`-only Rule 9 joins.
    Enforces exact unique set equality against `EXPECTED_MODULE_CONTROLS`,
    `EXPECTED_PROBE_CONTROLS`, `EXPECTED_TAMPERS`, and `EXPECTED_RULE9_JOINS`,
    strict proof-body verification (`in_value is True and in_proof_body is True`),
    zero `foreign_or_unlocated_errors` on every tamper row, `all_diagnostics_localized is True`
    globally and per tamper row, and matching `python_optimize`.
    """
    require(
        isinstance(raw_report, dict),
        f"Tamper suite must return a validated dict (never None); got {type(raw_report).__name__}",
    )
    report: dict = raw_report
    require(
        report.get("status") == "passed",
        f"Tamper report status is not 'passed': {report.get('status')!r}",
    )

    py_opt = report.get("python_optimize")
    require(isinstance(py_opt, bool), f"Tamper report missing boolean `python_optimize`: {py_opt!r}")
    expected_opt = bool(sys.flags.optimize)
    require(
        py_opt == expected_opt,
        f"Tamper report `python_optimize` mismatch: got {py_opt!r}, expected {expected_opt!r}",
    )
    require(
        report.get("all_diagnostics_localized") is True,
        f"Tamper report must certify `all_diagnostics_localized: true`; got {report.get('all_diagnostics_localized')!r}",
    )

    # 1. Module positive controls (exact non-root modules, 0 failed)
    pos_rows = report.get("positive_controls")
    pos_passed = report.get("positive_controls_passed")
    pos_total = report.get("positive_controls_total")
    pos_failed = report.get("positive_controls_failed")
    require(isinstance(pos_rows, list), "Tamper report `positive_controls` must be a list")
    require(
        _is_exact_int(pos_passed) and _is_exact_int(pos_total) and _is_exact_int(pos_failed),
        f"Tamper report positive_controls counts must be exact ints: passed={pos_passed!r}, total={pos_total!r}, failed={pos_failed!r}",
    )
    require(
        pos_passed == len(EXPECTED_MODULE_CONTROLS)
        and pos_total == len(EXPECTED_MODULE_CONTROLS)
        and pos_failed == 0
        and len(pos_rows) == len(EXPECTED_MODULE_CONTROLS),
        f"Tamper report module positive controls must be {len(EXPECTED_MODULE_CONTROLS)}/{len(EXPECTED_MODULE_CONTROLS)} with 0 failed; "
        f"got passed={pos_passed}, total={pos_total}, failed={pos_failed}, rows={len(pos_rows)}",
    )
    seen_pos_mods: set[str] = set()
    for row in pos_rows:
        require(isinstance(row, dict), f"Positive control row must be dict; got {type(row).__name__}")
        require(
            row.get("passed") is True and row.get("exit") == 0 and row.get("clean_output") is True,
            f"Positive control row did not pass cleanly: {row}",
        )
        mod = row.get("module")
        require(isinstance(mod, str) and mod in EXPECTED_MODULE_CONTROLS, f"Unexpected positive control module: {mod!r}")
        require(mod not in seen_pos_mods, f"Duplicate positive control module: {mod!r}")
        seen_pos_mods.add(mod)
    require(
        seen_pos_mods == EXPECTED_MODULE_CONTROLS,
        f"Positive controls set mismatch: expected {sorted(EXPECTED_MODULE_CONTROLS)}, got {sorted(seen_pos_mods)}",
    )

    # 2. Appended-probe & countermodel positive controls (exact named probes, 0 failed)
    probe_rows = report.get("probe_positive_controls")
    probe_passed = report.get("probe_positive_controls_passed")
    probe_total = report.get("probe_positive_controls_total")
    probe_failed = report.get("probe_positive_controls_failed")
    require(isinstance(probe_rows, list), "Tamper report `probe_positive_controls` must be a list")
    require(
        _is_exact_int(probe_passed) and _is_exact_int(probe_total) and _is_exact_int(probe_failed),
        f"Tamper report probe_positive_controls counts must be exact ints: passed={probe_passed!r}, total={probe_total!r}, failed={probe_failed!r}",
    )
    require(
        probe_passed == len(EXPECTED_PROBE_CONTROLS)
        and probe_total == len(EXPECTED_PROBE_CONTROLS)
        and probe_failed == 0
        and len(probe_rows) == len(EXPECTED_PROBE_CONTROLS),
        f"Tamper report probe positive controls must be {len(EXPECTED_PROBE_CONTROLS)}/{len(EXPECTED_PROBE_CONTROLS)} with 0 failed; "
        f"got passed={probe_passed}, total={probe_total}, failed={probe_failed}, rows={len(probe_rows)}",
    )
    seen_probes: set[str] = set()
    for row in probe_rows:
        require(isinstance(row, dict), f"Probe positive control row must be dict; got {type(row).__name__}")
        pname = row.get("name")
        require(isinstance(pname, str) and pname in EXPECTED_PROBE_METADATA, f"Unexpected probe positive control name: {pname!r}")
        require(pname not in seen_probes, f"Duplicate probe positive control name: {pname!r}")
        exp_mod, exp_decl = EXPECTED_PROBE_METADATA[pname]
        require(
            row.get("module") == exp_mod and row.get("target_decl") == exp_decl,
            f"Probe positive control {pname!r} metadata mismatch: "
            f"expected (module={exp_mod!r}, target_decl={exp_decl!r}), "
            f"got (module={row.get('module')!r}, target_decl={row.get('target_decl')!r})",
        )
        require(
            row.get("passed") is True and row.get("exit") == 0 and row.get("clean_output") is True,
            f"Probe positive control row {pname!r} did not pass cleanly: {row}",
        )
        seen_probes.add(pname)
    require(
        seen_probes == EXPECTED_PROBE_CONTROLS,
        f"Probe positive controls set mismatch: missing={sorted(EXPECTED_PROBE_CONTROLS - seen_probes)}, extra={sorted(seen_probes - EXPECTED_PROBE_CONTROLS)}",
    )

    # 3. Localized negative semantic tampers (exact named tampers, exact metadata, 0 failed, ALL diagnostics localized, 0 foreign/unlocated errors)
    tamper_rows = report.get("tampers")
    tampers_passed = report.get("tampers_passed")
    tampers_total = report.get("tampers_total")
    tampers_failed = report.get("tampers_failed")
    require(isinstance(tamper_rows, list), "Tamper report `tampers` must be a list")
    require(
        _is_exact_int(tampers_passed) and _is_exact_int(tampers_total) and _is_exact_int(tampers_failed),
        f"Tamper report tampers counts must be exact ints: passed={tampers_passed!r}, total={tampers_total!r}, failed={tampers_failed!r}",
    )
    require(
        tampers_passed == len(EXPECTED_TAMPERS)
        and tampers_total == len(EXPECTED_TAMPERS)
        and tampers_failed == 0
        and len(tamper_rows) == len(EXPECTED_TAMPERS),
        f"Tamper report tampers must be {len(EXPECTED_TAMPERS)}/{len(EXPECTED_TAMPERS)} with 0 failed; "
        f"got passed={tampers_passed}, total={tampers_total}, failed={tampers_failed}, rows={len(tamper_rows)}",
    )
    seen_tampers: set[str] = set()
    for row in tamper_rows:
        require(isinstance(row, dict), f"Tamper row must be dict; got {type(row).__name__}")
        tname = row.get("name")
        require(isinstance(tname, str) and tname in EXPECTED_TAMPER_METADATA, f"Unexpected tamper name: {tname!r}")
        require(tname not in seen_tampers, f"Duplicate tamper name: {tname!r}")
        exp_mod, exp_decl, exp_mode = EXPECTED_TAMPER_METADATA[tname]
        require(
            row.get("module") == exp_mod
            and row.get("target_decl") == exp_decl
            and row.get("mode") == exp_mode,
            f"Tamper {tname!r} metadata mismatch: "
            f"expected (module={exp_mod!r}, target_decl={exp_decl!r}, mode={exp_mode!r}), "
            f"got (module={row.get('module')!r}, target_decl={row.get('target_decl')!r}, mode={row.get('mode')!r})",
        )
        require(
            row.get("passed") is True
            and _is_exact_int(row.get("exit"))
            and row["exit"] != 0
            and row.get("all_diagnostics_localized") is True,
            f"Tamper row {tname!r} failed validation or lacks `all_diagnostics_localized: true`: {row}",
        )
        foreign_errs = row.get("foreign_or_unlocated_errors", None)
        require(
            isinstance(foreign_errs, list) and foreign_errs == [],
            f"Tamper row {tname!r} has missing or non-empty `foreign_or_unlocated_errors`: {foreign_errs!r}",
        )
        span = row.get("target_line_span")
        require(
            isinstance(span, list)
            and len(span) == 2
            and _is_exact_int(span[0])
            and _is_exact_int(span[1])
            and 1 <= span[0] <= span[1],
            f"Tamper row {tname!r} has invalid target_line_span: {span!r}",
        )
        err_lines = row.get("error_lines")
        require(
            isinstance(err_lines, list)
            and len(err_lines) >= 1
            and all(_is_exact_int(ln) and span[0] <= ln <= span[1] for ln in err_lines),
            f"Tamper row {tname!r} has missing or out-of-span error_lines {err_lines!r} for span {span!r}",
        )
        first_err = row.get("first_error_line")
        require(
            _is_exact_int(first_err) and span[0] <= first_err <= span[1],
            f"Tamper row {tname!r} has invalid or out-of-span first_error_line {first_err!r} for span {span!r}",
        )
        seen_tampers.add(tname)
    require(
        seen_tampers == EXPECTED_TAMPERS,
        f"Tampers set mismatch: missing={sorted(EXPECTED_TAMPERS - seen_tampers)}, extra={sorted(seen_tampers - EXPECTED_TAMPERS)}",
    )

    # 4. Rule 9 proof-body downward joins (exact named (target, dependency) pairs, STRICT proof-body only, 0 failed)
    r9_rows = report.get("rule9_joins")
    r9_passed = report.get("rule9_joins_passed")
    r9_total = report.get("rule9_joins_total")
    r9_failed = report.get("rule9_joins_failed")
    require(isinstance(r9_rows, list), "Tamper report `rule9_joins` must be a list")
    require(
        _is_exact_int(r9_passed) and _is_exact_int(r9_total) and _is_exact_int(r9_failed),
        f"Tamper report rule9_joins counts must be exact ints: passed={r9_passed!r}, total={r9_total!r}, failed={r9_failed!r}",
    )
    require(
        r9_passed == len(EXPECTED_RULE9_JOINS)
        and r9_total == len(EXPECTED_RULE9_JOINS)
        and r9_failed == 0
        and len(r9_rows) == len(EXPECTED_RULE9_JOINS),
        f"Tamper report rule9_joins must be {len(EXPECTED_RULE9_JOINS)}/{len(EXPECTED_RULE9_JOINS)} with 0 failed; "
        f"got passed={r9_passed}, total={r9_total}, failed={r9_failed}, rows={len(r9_rows)}",
    )
    seen_r9: set[tuple[str, str]] = set()
    for row in r9_rows:
        require(isinstance(row, dict), f"Rule 9 row must be dict; got {type(row).__name__}")
        target = row.get("target")
        dep = row.get("dependency")
        require(isinstance(target, str) and isinstance(dep, str), f"Rule 9 row missing string target/dependency: {row}")
        pair = (target, dep)
        validate_rule9_owners(pair, row.get("target_module"), row.get("dependency_module"))
        require(pair not in seen_r9, f"Duplicate Rule 9 join pair: {pair!r}")
        require(
            row.get("passed") is True and row.get("in_value") is True and row.get("in_proof_body") is True,
            f"Rule 9 join {pair!r} must verify passed=True, in_value=True, and in_proof_body=True (no in_type-only fallback): {row}",
        )
        seen_r9.add(pair)
    require(
        seen_r9 == EXPECTED_RULE9_JOINS,
        f"Rule 9 joins set mismatch: missing={sorted(EXPECTED_RULE9_JOINS - seen_r9)}, extra={sorted(seen_r9 - EXPECTED_RULE9_JOINS)}",
    )

    return report


def collect_inherited_receipts(order: list[str], paths: dict[str, Path]) -> list[str]:
    found: set[str] = set()
    if MANIFEST_FILE.is_file():
        manifest = json.loads(MANIFEST_FILE.read_text(encoding="utf-8"))
        entries = manifest.get("modules", [])
        by_source = {entry["source"]: entry["receipt"] for entry in entries}
        by_module = {entry["module"]: entry["receipt"] for entry in entries}
        for mod in order:
            if mod in PACKAGE_MODULE_SET:
                continue
            rel = os.path.relpath(paths[mod], LEAN_ROOT)
            if rel in by_source and (LEAN_ROOT / by_source[rel]).is_file():
                found.add(by_source[rel])
            root_mod = mod.split(".")[0]
            if root_mod in by_module and (LEAN_ROOT / by_module[root_mod]).is_file():
                found.add(by_module[root_mod])
    for mod in order:
        if mod.startswith("Becoming.") or mod in ("GenerativeCore", "RelationalRenewal", "InquirySufficiency"):
            cand = LEAN_ROOT / "becoming/becoming-verification.json"
            if cand.is_file():
                found.add("becoming/becoming-verification.json")
            break
    return sorted(found)


def layer_role_of(mod_name: str) -> str:
    if mod_name == "ConcernEmergence.Core":
        return "L1-zero-axiom-core"
    if mod_name == "ConcernEmergence.ScaleConcern":
        return "L1-zero-axiom-scale-concern"
    if mod_name == "ConcernEmergence.ContinuousPhase":
        return "L2-continuous-phase"
    if mod_name == "ConcernEmergence.CompositionalOpen":
        return "L2-coupled-handoffs"
    if mod_name == "ConcernEmergence.QuantumConcern":
        return "L3-quantum-concern"
    if mod_name == "ConcernEmergence.PeriodicTable":
        return "L1-L3-periodic-table"
    return "package-root"


def run_verification(with_tampers: bool = False) -> dict:
    frozen_core_pre = verify_frozen_core_receipt()
    command, binary, lean_version = resolve_lean_binary()
    packages_dir, ml_libs = mathlib_paths()
    index = build_module_index()
    order, mathlib_imports = resolve_closure(index, TARGET_MODULE)
    for mod_name in PACKAGE_MODULES:
        require(mod_name in order, f"Package module {mod_name!r} missing from import closure of {TARGET_MODULE}")
    for core_mod in sorted(CORE_ONLY_MODULES):
        core_order, core_mathlib = resolve_closure(index, core_mod)
        require(
            not core_mathlib,
            f"[{core_mod}] L1 0-axiom module must not import Mathlib (directly or transitively): {core_mathlib}",
        )
        core_l3 = [m for m in core_order if is_l3_module(m)]
        require(
            not core_l3,
            f"[{core_mod}] L1 0-axiom module must not import project-L3 modules (directly or transitively): {core_l3}",
        )
    for l2_mod in sorted(L2_NO_L3_MODULES):
        l2_order, _ = resolve_closure(index, l2_mod)
        l2_l3 = [m for m in l2_order if is_l3_module(m)]
        require(
            not l2_l3,
            f"[{l2_mod}] L2 module must not import project-L3 modules (directly or transitively): {l2_l3}",
        )
    check_mathlib_whitelist(packages_dir, mathlib_imports)

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    pre_sha = {name: sha256_bytes(sources[name]) for name in order}
    registries = scan_package_sources(sources)

    utc = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT_FILE, RETAINED_DIR)
    retained_run_dir = out_runs / utc
    retained_run_dir.mkdir(parents=True, exist_ok=False)

    t_start = time.monotonic()
    lean_steps: list[dict] = []
    module_summaries: list[dict] = []
    lean_bin_sha = sha256_file(binary)
    upstream_context = [TOOLCHAIN, lean_bin_sha, DEFAULT_MATHLIB_REVISION, "upstream-olean-v1"]
    upstream_keys = core.module_keys(upstream_context, sources, order)
    upstream_runner = sha256_bytes(
        json.dumps(
            {"kind": "concern-emergence-upstream-olean-v1", "toolchain": TOOLCHAIN, "mathlib": DEFAULT_MATHLIB_REVISION},
            sort_keys=True,
        ).encode("utf-8")
    )
    cache_origin = {"utc": utc, "retained": str(retained_run_dir)}

    try:
        with tempfile.TemporaryDirectory() as td:
            build_dir = Path(td)
            core_lean_env = {**os.environ, "LEAN_PATH": str(build_dir)}
            lp_entries = [str(build_dir)] + [str(p) for p in ml_libs]
            lean_env = {**os.environ, "LEAN_PATH": ":".join(lp_entries)}

            needs_map: dict[str, set[str]] = {}
            order_set = set(order)
            for name in order:
                deps = {dep for dep in core.imports_of(sources[name]) if dep in order_set}
                needs_map[name] = deps

            lock = threading.Lock()

            def compile_task(mod_name: str) -> dict:
                src_path = paths[mod_name]
                out_olean = build_dir / (mod_name.replace(".", "/") + ".olean")
                out_olean.parent.mkdir(parents=True, exist_ok=True)
                is_pkg = mod_name in PACKAGE_MODULE_SET
                if not is_pkg and not core.FRESH:
                    key = upstream_keys[mod_name]
                    if core.reuse(key, [out_olean], runner=upstream_runner):
                        step = {
                            "module": mod_name,
                            "seconds": 0.0,
                            "exit": 0,
                            "clean_output": True,
                            "cached": True,
                            "mathlib_isolated": mod_name in CORE_ONLY_MODULES,
                        }
                        with lock:
                            lean_steps.append(step)
                        return step
                mod_root = src_path.parents[len(mod_name.split(".")) - 1]
                run_cwd = PACKAGE_DIR if is_pkg else mod_root
                src_arg = (mod_name.replace(".", "/") + ".lean") if is_pkg else str(src_path.relative_to(mod_root))
                task_env = core_lean_env if mod_name in CORE_ONLY_MODULES else lean_env
                t0 = time.monotonic()
                proc = subprocess.run(
                    [*command, "-o", str(out_olean), src_arg],
                    env=task_env,
                    cwd=str(run_cwd),
                    capture_output=True,
                    text=True,
                    timeout=TIMEOUT,
                )
                dt = round(time.monotonic() - t0, 3)
                combined = (proc.stdout + proc.stderr).strip()
                if is_pkg:
                    require(
                        proc.returncode == 0 and combined == "",
                        f"Lean build failed or emitted warnings for {mod_name} (exit={proc.returncode}):\n{combined}",
                    )
                    (retained_run_dir / f"{mod_name}.lean").write_bytes(sources[mod_name])
                    (retained_run_dir / f"{mod_name}.log").write_text("", encoding="utf-8")
                else:
                    require(
                        proc.returncode == 0 and "error:" not in combined and "warning:" not in combined,
                        f"Upstream Lean build failed for {mod_name} (exit={proc.returncode}):\n{combined}",
                    )
                    if not core.FRESH:
                        core.store(upstream_keys[mod_name], [out_olean], "", cache_origin, dt, runner=upstream_runner)
                step = {
                    "module": mod_name,
                    "seconds": dt,
                    "exit": proc.returncode,
                    "clean_output": True,
                    "mathlib_isolated": mod_name in CORE_ONLY_MODULES,
                }
                with lock:
                    lean_steps.append(step)
                return step

            tasks = {name: (sorted(needs_map[name]), (lambda n=name: compile_task(n))) for name in order}
            core.run_graph(tasks)

            for mod_name in PACKAGE_MODULES:
                reg = registries[mod_name]
                allowed = ZERO_AXIOMS if mod_name in CORE_ONLY_MODULES else STANDARD_AXIOMS
                audit_allowed = frozenset({"propext"}) if mod_name in CORE_ONLY_MODULES else allowed
                audit_env = core_lean_env if mod_name in CORE_ONLY_MODULES else lean_env
                env_summary, audit_src, audit_out, decl_rows = run_module_audit(
                    mod_name, reg, command, audit_env, build_dir, allowed, packages_dir
                )
                stem = mod_name.replace(".", "")
                (retained_run_dir / f"{stem}Audit.lean").write_text(audit_src, encoding="utf-8")
                (retained_run_dir / f"{stem}Audit.log").write_text(audit_out, encoding="utf-8")
                theorems = [r for r in decl_rows if r["kind"] == "theorem"]
                module_summaries.append(
                    {
                        "module": mod_name,
                        "layer_role": layer_role_of(mod_name),
                        "allowed_authored_axioms": sorted(allowed),
                        "allowed_axioms": sorted(audit_allowed),
                        "authored_axioms": env_summary["authored_axioms"],
                        "compiler_generated_axioms": env_summary["compiler_generated_axioms"],
                        "struct_inj_eq_propext": env_summary["struct_inj_eq_propext"],
                        "axioms": env_summary["axioms"],
                        "theorems": len(theorems),
                        "declaration_count": len(decl_rows),
                        "declarations": decl_rows,
                        "environment_audit": env_summary,
                        "kernel_checked": True,
                    }
                )

            tampers_checked = False
            tamper_report: dict | None = None
            tamper_report_sha256: str | None = None
            if with_tampers:
                require(TAMPER_SCRIPT.is_file(), f"Missing tamper suite: {TAMPER_SCRIPT}")
                if str(PACKAGE_DIR) not in sys.path:
                    sys.path.insert(0, str(PACKAGE_DIR))
                import test_concern_emergence_tampers as tamper_suite  # noqa: E402

                raw_report = tamper_suite.run_all_tampers(
                    build_dir=build_dir,
                    lean_command=command,
                    ml_libs=ml_libs,
                )
                tamper_report = validate_tamper_report(raw_report)
                tamper_json_bytes = (json.dumps(tamper_report, indent=2) + "\n").encode("utf-8")
                expected_tamper_sha = sha256_bytes(tamper_json_bytes)
                tamper_report_path = retained_run_dir / "tamper-report.json"
                tamper_report_path.write_bytes(tamper_json_bytes)
                require(
                    tamper_report_path.is_file(),
                    f"Missing written tamper-report.json: {tamper_report_path}",
                )
                actual_tamper_sha = sha256_file(tamper_report_path)
                require(
                    actual_tamper_sha == expected_tamper_sha,
                    f"Written tamper-report.json SHA-256 mismatch: {actual_tamper_sha} != {expected_tamper_sha}",
                )
                tamper_report_sha256 = actual_tamper_sha
                tampers_checked = True
    except Exception:
        shutil.rmtree(retained_run_dir, ignore_errors=True)
        raise

    post_sha = {name: sha256_file(paths[name]) for name in order}
    unchanged = post_sha == pre_sha
    require(unchanged, "Source files changed during verification!")
    frozen_core_info = verify_frozen_core_receipt()
    require(
        frozen_core_info == frozen_core_pre,
        "Frozen Tier A receipt or live Tier A source state changed during verification!",
    )

    head_proc = subprocess.run(["git", "rev-parse", "HEAD"], cwd=str(LEAN_ROOT), capture_output=True, text=True)
    source_commit = head_proc.stdout.strip() if head_proc.returncode == 0 else ""

    checker_path = Path(__file__).resolve()
    (retained_run_dir / checker_path.name).write_bytes(checker_path.read_bytes())
    if TAMPER_SCRIPT.is_file():
        (retained_run_dir / TAMPER_SCRIPT.name).write_bytes(TAMPER_SCRIPT.read_bytes())
    (retained_run_dir / "version.log").write_text(lean_version + "\n", encoding="utf-8")

    artifact_sha = {
        p.name: sha256_file(p)
        for p in sorted(retained_run_dir.iterdir())
        if p.is_file()
    }
    if with_tampers:
        require(
            tampers_checked is True
            and tamper_report is not None
            and tamper_report_sha256 is not None
            and artifact_sha.get("tamper-report.json") == tamper_report_sha256,
            f"Retained tamper-report.json missing or SHA-256 mismatch: "
            f"artifact={artifact_sha.get('tamper-report.json')!r} != expected={tamper_report_sha256!r}",
        )

    shown_run = (
        str(retained_run_dir.relative_to(PACKAGE_DIR))
        if PACKAGE_DIR in retained_run_dir.parents
        else str(retained_run_dir)
    )
    receipt = {
        "status": "passed",
        "package_number": PACKAGE_NUMBER,
        "utc": utc,
        "toolchain": TOOLCHAIN,
        "mathlib_revision": DEFAULT_MATHLIB_REVISION,
        "python_optimize": bool(sys.flags.optimize),
        "retained_run": shown_run,
        "target_module": TARGET_MODULE,
        "bridge_module": BRIDGE_MODULE,
        "package_modules": list(PACKAGE_MODULES),
        "l2_no_l3_modules": sorted(L2_NO_L3_MODULES),
        "l3_module_prefixes": list(PROJECT_L3_MODULE_PREFIXES),
        "project_l3_module_prefixes": list(PROJECT_L3_MODULE_PREFIXES),
        "l2_l3_isolation_policy": L2_L3_ISOLATION_POLICY,
        "discarded_have_joins": 0,
        "compile_order": order,
        "source_paths": {name: os.path.relpath(paths[name], LEAN_ROOT) for name in order},
        "source_sha256": pre_sha,
        "checker_sha256": sha256_file(checker_path),
        "tamper_script_sha256": sha256_file(TAMPER_SCRIPT) if TAMPER_SCRIPT.is_file() else None,
        "tamper_report_sha256": tamper_report_sha256,
        "frozen_core_receipt_utc": frozen_core_info["frozen_core_receipt_utc"],
        "frozen_core_receipt_expected_utc": frozen_core_info["frozen_core_receipt_expected_utc"],
        "frozen_core_receipt_expected_sha256": frozen_core_info["frozen_core_receipt_expected_sha256"],
        "frozen_core_receipt_verified": frozen_core_info["frozen_core_receipt_verified"],
        "frozen_core_receipt_sha256": frozen_core_info["frozen_core_receipt_sha256"],
        "frozen_core_live_sources_verified": frozen_core_info["frozen_core_live_sources_verified"],
        "frozen_core_becoming_tree_audited": frozen_core_info["frozen_core_becoming_tree_audited"],
        "frozen_core_legacy_bridges_verified": frozen_core_info["frozen_core_legacy_bridges_verified"],
        "source_commit": source_commit,
        "scope": "L1-L3-constructive (#26 ConcernEmergence: Core & ScaleConcern strictly 0 authored axioms, Mathlib-isolated compile & kernel import audit; ContinuousPhase and CompositionalOpen strictly L2 with 0 project-L3 direct/transitive imports — Mathlib Analysis transitively includes Mathlib.Analysis.CStarAlgebra.Basic; QuantumConcern & PeriodicTable standard Mathlib axioms)",
        "lean_steps": sorted(lean_steps, key=lambda s: order.index(s["module"])),
        "inherited_receipts": collect_inherited_receipts(order, paths),
        "mathlib_imports": mathlib_imports,
        "lean_binary_sha256": lean_bin_sha,
        "lean_version": lean_version,
        "source_unchanged_during_check": unchanged,
        "modules": module_summaries,
        "tampers_checked": tampers_checked,
        "tamper_report": tamper_report,
        "elapsed_seconds": round(time.monotonic() - t_start, 3),
        "artifact_sha256": artifact_sha,
    }
    core.publish_receipt(out_receipt, retained_run_dir, receipt)
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--with-tampers",
        action="store_true",
        help="Also run the negative semantic tamper checks in test_concern_emergence_tampers.py.",
    )
    args = parser.parse_args()
    receipt = run_verification(with_tampers=args.with_tampers)
    core_row = receipt["modules"][0]
    summary = {
        "status": receipt["status"],
        "package_number": receipt["package_number"],
        "utc": receipt["utc"],
        "target_module": receipt["target_module"],
        "core_theorems": core_row["theorems"],
        "core_authored_axioms": core_row["authored_axioms"],
        "core_axioms": core_row["axioms"],
        "l1_zero_axiom_theorems": sum(m["theorems"] for m in receipt["modules"] if m["module"] in CORE_ONLY_MODULES),
        "l1_authored_axioms": sorted(
            {ax for m in receipt["modules"] if m["module"] in CORE_ONLY_MODULES for ax in m["authored_axioms"]}
        ),
        "l1_generated_injEq_axioms": sorted(
            {ax for m in receipt["modules"] if m["module"] in CORE_ONLY_MODULES for ax in m["compiler_generated_axioms"]}
        ),
        "l2_l3_transitive_imports": sorted(
            {
                imp
                for m in receipt["modules"]
                if m["module"] in L2_NO_L3_MODULES
                for imp in m["environment_audit"]["kernel_l3_transitive_imports"]
            }
        ),
        "discarded_have_joins": receipt["discarded_have_joins"],
        "total_theorems": sum(m["theorems"] for m in receipt["modules"]),
        "total_declarations": sum(len(m["declarations"]) for m in receipt["modules"]),
        "tampers_checked": receipt["tampers_checked"],
        "tamper_report_sha256": receipt["tamper_report_sha256"],
        "frozen_core_receipt_utc": receipt["frozen_core_receipt_utc"],
        "frozen_core_receipt_verified": receipt["frozen_core_receipt_verified"],
        "frozen_core_receipt_sha256": receipt["frozen_core_receipt_sha256"],
        "frozen_core_live_sources_verified": receipt["frozen_core_live_sources_verified"],
        "elapsed_seconds": receipt["elapsed_seconds"],
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
