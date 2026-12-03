#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `SocietalAllostasisCore.lean` (L1, strictly `[]` 0-axiom)
and `SocietalAllostasisDynamics.lean` (L2, standard Mathlib).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
   `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`, `run_elab`, `run_cmd`, `addDecl`,
   `addAndCompile`, `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `notation`,
   `app_unexpander`, `app_delab`).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` with `-DwarningAsError=true`
   (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   **transitive** `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`QuantumOperatorLayer`/
   `UniversalKernel`/`OperationalSpace` anywhere in Core's transitive import closure and
   `QuantumOperatorLayer` anywhere in Dynamics), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   full `DefinitionVal.safety` (`safe` / `partial` / `unsafe` — forbidding ALL `unsafe` constants
   and restricting `partial` strictly to the 4 pinned `._unsafe_rec` definitions in Dynamics), and
   **exact bidirectional** pinned non-ranged generated theorem inventory matching `(mod_name, name,
   parent_user, level_params, readable_pretty_type, normalized_kernel_expr)`.
   The structural encoder walks `ti.type : Lean.Expr` directly, omitting non-semantic binder names
   and `.mdata` payloads while retaining `.mdata` wrappers and every application argument (including
   implicit typeclass instances such as `Real.instAdd`, `Real.instMul`, `Real.instNatCast`), every
   fully qualified constant name (via `Name.toString`), binder info, de Bruijn index, literal,
   projection, `letE` nonDep flag, and universe level. `SocietalAllostasisCore` allows ZERO axioms
   (`[]`) on BOTH authored AND compiler-generated declarations.
5. Frozen-path integrity check against `main` (NUL-delimited paths, including renames and
   `papers/CATALOG.json` / `papers/README.md`).
6. Execution of `test_societal_allostasis_tampers.py` under `-O` with explicit verification of all
   12 named test methods and zero skips unless `--skip-tampers` is passed.
7. `--check-only` validates live sources, kernel audit, tampers, and the existing on-disk receipt
   without overwriting `utc` (`receipt_preserved: true`).
"""
from __future__ import annotations

import argparse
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
    r"\bopaque\b",
    r"\bpartial\b",
    r"\brun_elab\b",
    r"\brun_cmd\b",
    r"\baddDecl\b",
    r"\baddAndCompile\b",
    r"\bmacro_rules\b",
    r"\bmacro\b",
    r"\belab_rules\b",
    r"\belab\b",
    r"\bsyntax\b",
    r"\bnotation\b",
    r"\bapp_unexpander\b",
    r"\bapp_delab\b",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel", "OperationalSpace")
DYNAMICS_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer",)
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/",
    "papers/CATALOG.json",
    "papers/README.md",
)

NON_THM_COMPILER_SUFFIXES = (
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".ctorElim",
    ".ctorElimType",
    ".elim",
    ".ofNat",
    "._sizeOf_1",
    "._sizeOf_inst",
    "._flat_ctor",
    ".below",
    ".brecOn",
    ".binductionOn",
    "._f",
    "._sunfold",
    "._unsafe_rec",
    ".splitter",
)

ALLOWED_PARTIAL_REC_DEFS = frozenset({
    "SocietalAllostasisDynamics.tracker._unsafe_rec",
    "SocietalAllostasisDynamics.scaleError._unsafe_rec",
    "SocietalAllostasisDynamics.reserve._unsafe_rec",
    "SocietalAllostasisDynamics.stageReserve._unsafe_rec",
})

EXPECTED_TAMPER_TESTS = (
    "test_1_rejects_sorry_and_admit_tokens_and_zero_bare_asserts",
    "test_2_rejects_private_axiom_and_native_decide",
    "test_3_rejects_escape_and_delab_tokens",
    "test_4_rejects_line_comment_masking_block_comment",
    "test_5_rejects_forbidden_core_and_dynamics_imports",
    "test_6_rejects_propext_in_strict_zero_axiom_core",
    "test_7_rejects_custom_axiom_in_dynamics",
    "test_8_rejects_missing_expected_theorem_in_core_and_dynamics",
    "test_9_rejects_unclosed_block_comment",
    "test_10_pinned_generated_theorem_inventory_strictness",
    "test_11_rejects_programmatic_run_elab_proof_injection",
    "test_12_rejects_unpinned_partial_missing_pin_and_same_render_swap_live",
)

EXPECTED_CORE_THEOREMS = frozenset({
    'SocietalAllostasis.allostatic_dance_tracks_drifting_viable_band',
    'SocietalAllostasis.clock_progress_open',
    'SocietalAllostasis.complementary_public_witnesses_eliminate_guardian_blindness',
    'SocietalAllostasis.five_axis_dance_each_coordinate_matters',
    'SocietalAllostasis.institutional_rules_arbitraged_without_micro_deblinding',
    'SocietalAllostasis.irrevocable_emergency_guardian_locks_vs_revocable_handoff',
    'SocietalAllostasis.late_turn_exceeds_headroom_and_crashes',
    'SocietalAllostasis.monoculture_efficiency_collapses_on_first_offmodel_shock',
    'SocietalAllostasis.nested_three_scale_necessity_separation',
    'SocietalAllostasis.prescriptive_chain_sound_and_firewall2_honest',
    'SocietalAllostasis.public_infrastructure_firewall1_finite_calm_never_certifies',
    'SocietalAllostasis.public_infrastructure_firewall2_and_shengsheng_boundary_seat',
    'SocietalAllostasis.region_kernel_open',
    'SocietalAllostasis.shock_therapy_crashes_where_staged_revocable_turn_succeeds',
    'SocietalAllostasis.single_guardian_blind_spot_refutes_central_cert',
    'SocietalAllostasis.situational_steering_certifies_both_quadrants',
    'SocietalAllostasis.slogan_fiber_split_across_quadrants',
    'SocietalAllostasis.slogan_split_localizes_situation_axis',
    'SocietalAllostasis.societal_allostasis_core_master_theorem',
    'SocietalAllostasis.staging_without_recovery_can_exhaust_headroom',
    'SocietalAllostasis.static_homeostasis_breaks_under_environment_drift',
    'SocietalAllostasis.static_vs_monoculture_vs_allostatic_dance_trichotomy',
    'SocietalAllostasis.three_scale_aligned_coupling_preserves_kernel_and_open_future',
    'SocietalAllostasis.top_down_moral_preaching_alienated_by_meso_amplifier',
})

EXPECTED_DYNAMICS_THEOREMS = frozenset({
    'SocietalAllostasisDynamics.ai_speedup_horizon_compression',
    'SocietalAllostasisDynamics.ai_speedup_reactive_failure_vs_precommit_separation',
    'SocietalAllostasisDynamics.allostatic_tracker_lag_closed_form',
    'SocietalAllostasisDynamics.allostatic_viable_band_dichotomy',
    'SocietalAllostasisDynamics.anticipatory_allostasis_tightens_lag',
    'SocietalAllostasisDynamics.big_bang_vs_staged_reform_dichotomy',
    'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
    'SocietalAllostasisDynamics.guardian_free_active_probe_and_ville_safety',
    'SocietalAllostasisDynamics.meso_amplifier_exponential_runaway_breaches_any_reserve',
    'SocietalAllostasisDynamics.safe_stage_count_exists',
    'SocietalAllostasisDynamics.societal_allostasis_dynamics_master_synthesis',
    'SocietalAllostasisDynamics.static_homeostasis_unbounded_drift',
    'SocietalAllostasisDynamics.three_scale_contraction_preserves_macro_floor',
    'SocietalAllostasisDynamics.tracker_lag_identity',
})

# Independently reviewed exact non-ranged generated theorem inventory for both frozen modules:
#   mod_name -> {full_const_name: (parent_user, level_params_csv, readable_pretty_type, kernel_expr_encoding)}
# Every non-ranged theorem (`._proof_*`, `._simp_*`, `.eq_*`, `.eq_def`, `.sizeOf_spec`, `.ofNat_ctorIdx`)
# must match this reviewed inventory on BOTH readable review text and lossless alpha-canonical kernel `Expr`.
PINNED_GENERATED_THEOREM_INVENTORY: dict[str, dict[str, tuple[str, str, str, str]]] = {
    'SocietalAllostasisCore': {
        'SocietalAllostasis.Environment.mk.sizeOf_spec': (
            'SocietalAllostasis.Environment.mk',
            '',
            '∀ (base drift bandRadius floor : Nat) (shock : Nat → Nat), Eq.{1} (sizeOf.{1} { base := base, drift := drift, bandRadius := bandRadius, floor := floor, shock := shock }) (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 (sizeOf.{1} base)) (sizeOf.{1} drift)) (sizeOf.{1} bandRadius)) (sizeOf.{1} floor))',
            'Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,Pi(d,C("Nat",[]),C("Nat",[])),A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.Environment",[])),C("SocietalAllostasis.Environment._sizeOf_inst",[])),A(A(A(A(A(C("SocietalAllostasis.Environment.mk",[]),B(4)),B(3)),B(2)),B(1)),B(0)))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(4)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(3)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(2)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(1)))))))))',
        ),
        'SocietalAllostasis.NestedSociety.mk.sizeOf_spec': (
            'SocietalAllostasis.NestedSociety.mk',
            '',
            '∀ (microGrounded : Bool) (mesoRegime macroSub : Nat), Eq.{1} (sizeOf.{1} { microGrounded := microGrounded, mesoRegime := mesoRegime, macroSub := macroSub }) (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 (sizeOf.{1} microGrounded)) (sizeOf.{1} mesoRegime)) (sizeOf.{1} macroSub))',
            'Pi(d,C("Bool",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.NestedSociety",[])),C("SocietalAllostasis.NestedSociety._sizeOf_inst",[])),A(A(A(C("SocietalAllostasis.NestedSociety.mk",[]),B(2)),B(1)),B(0)))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Bool",[])),C("Bool._sizeOf_inst",[])),B(2)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(1)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(0)))))))',
        ),
        'SocietalAllostasis.SituationQuad.balanced.sizeOf_spec': (
            'SocietalAllostasis.SituationQuad.balanced',
            '',
            'Eq.{1} (sizeOf.{1} SocietalAllostasis.SituationQuad.balanced) 1',
            'A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.SituationQuad",[])),C("SocietalAllostasis.SituationQuad._sizeOf_inst",[])),C("SocietalAllostasis.SituationQuad.balanced",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1)))))',
        ),
        'SocietalAllostasis.SituationQuad.fragmented.sizeOf_spec': (
            'SocietalAllostasis.SituationQuad.fragmented',
            '',
            'Eq.{1} (sizeOf.{1} SocietalAllostasis.SituationQuad.fragmented) 1',
            'A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.SituationQuad",[])),C("SocietalAllostasis.SituationQuad._sizeOf_inst",[])),C("SocietalAllostasis.SituationQuad.fragmented",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1)))))',
        ),
        'SocietalAllostasis.SituationQuad.ofNat_ctorIdx': (
            'SocietalAllostasis.SituationQuad',
            '',
            '∀ (x : SocietalAllostasis.SituationQuad), Eq.{1} (SocietalAllostasis.SituationQuad.ofNat (SocietalAllostasis.SituationQuad.ctorIdx x)) x',
            'Pi(d,C("SocietalAllostasis.SituationQuad",[]),A(A(A(C("Eq",[S(Z)]),C("SocietalAllostasis.SituationQuad",[])),A(C("SocietalAllostasis.SituationQuad.ofNat",[]),A(C("SocietalAllostasis.SituationQuad.ctorIdx",[]),B(0)))),B(0)))',
        ),
        'SocietalAllostasis.SituationQuad.rigid.sizeOf_spec': (
            'SocietalAllostasis.SituationQuad.rigid',
            '',
            'Eq.{1} (sizeOf.{1} SocietalAllostasis.SituationQuad.rigid) 1',
            'A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.SituationQuad",[])),C("SocietalAllostasis.SituationQuad._sizeOf_inst",[])),C("SocietalAllostasis.SituationQuad.rigid",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1)))))',
        ),
        'SocietalAllostasis.SocState.mk.sizeOf_spec': (
            'SocietalAllostasis.SocState.mk',
            '',
            '∀ (red coup hor mFloor voice res : Nat), Eq.{1} (sizeOf.{1} { red := red, coup := coup, hor := hor, mFloor := mFloor, voice := voice, res := res }) (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 (sizeOf.{1} red)) (sizeOf.{1} coup)) (sizeOf.{1} hor)) (sizeOf.{1} mFloor)) (sizeOf.{1} voice)) (sizeOf.{1} res))',
            'Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.SocState",[])),C("SocietalAllostasis.SocState._sizeOf_inst",[])),A(A(A(A(A(A(C("SocietalAllostasis.SocState.mk",[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0)))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(5)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(4)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(3)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(2)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(1)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(0))))))))))',
        ),
        'SocietalAllostasis.TrackingState.mk.sizeOf_spec': (
            'SocietalAllostasis.TrackingState.mk',
            '',
            '∀ (clock position reserve : Nat), Eq.{1} (sizeOf.{1} { clock := clock, position := position, reserve := reserve }) (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 (sizeOf.{1} clock)) (sizeOf.{1} position)) (sizeOf.{1} reserve))',
            'Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("SocietalAllostasis.TrackingState",[])),C("SocietalAllostasis.TrackingState._sizeOf_inst",[])),A(A(A(C("SocietalAllostasis.TrackingState.mk",[]),B(2)),B(1)),B(0)))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(2)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(1)))),A(A(A(C("SizeOf.sizeOf",[S(Z)]),C("Nat",[])),C("instSizeOfNat",[])),B(0)))))))',
        ),
        'SocietalAllostasis.action._proof_1': (
            'SocietalAllostasis.action',
            '',
            '∀ (x : Prod.{0, 0} SocietalAllostasis.SocState Nat), ProjectionAudit.ReasoningStep.post.{0} SocietalAllostasis.audited x → And (SocietalAllostasis.CivicSuccess (SocietalAllostasis.directedSteer (Prod.fst.{0, 0} x) (Prod.snd.{0, 0} x))) (Eq.{1} (SocietalAllostasis.SocState.voice (SocietalAllostasis.directedSteer (Prod.fst.{0, 0} x) (Prod.snd.{0, 0} x))) 1)',
            'Pi(d,A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),Pi(d,A(A(A(C("ProjectionAudit.ReasoningStep.post",[Z]),A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[]))),C("SocietalAllostasis.audited",[])),B(0)),A(A(C("And",[]),A(C("SocietalAllostasis.CivicSuccess",[]),A(A(C("SocietalAllostasis.directedSteer",[]),A(A(A(C("Prod.fst",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))),A(A(A(C("Prod.snd",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))))),A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(C("SocietalAllostasis.SocState.voice",[]),A(A(C("SocietalAllostasis.directedSteer",[]),A(A(A(C("Prod.fst",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))),A(A(A(C("Prod.snd",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))))',
        ),
        'SocietalAllostasis.audited._proof_1': (
            'SocietalAllostasis.audited',
            '',
            '∀ (x : Prod.{0, 0} SocietalAllostasis.SocState Nat), ProjectionAudit.ReasoningStep.post.{0} SocietalAllostasis.protectedStep x → And (SocietalAllostasis.InDance (SocietalAllostasis.directedSteer (Prod.fst.{0, 0} x) (Prod.snd.{0, 0} x))) (ConstructiveSynthesis.ReflectiveCapture.OpenFuture.{0, 0} SocietalAllostasis.civicProcess SocietalAllostasis.civicTargets (SocietalAllostasis.directedSteer (Prod.fst.{0, 0} x) (Prod.snd.{0, 0} x)))',
            'Pi(d,A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),Pi(d,A(A(A(C("ProjectionAudit.ReasoningStep.post",[Z]),A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[]))),C("SocietalAllostasis.protectedStep",[])),B(0)),A(A(C("And",[]),A(C("SocietalAllostasis.InDance",[]),A(A(C("SocietalAllostasis.directedSteer",[]),A(A(A(C("Prod.fst",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))),A(A(A(C("Prod.snd",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))))),A(A(A(A(A(C("ConstructiveSynthesis.ReflectiveCapture.OpenFuture",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Unit",[])),C("SocietalAllostasis.civicProcess",[])),C("SocietalAllostasis.civicTargets",[])),A(A(C("SocietalAllostasis.directedSteer",[]),A(A(A(C("Prod.fst",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))),A(A(A(C("Prod.snd",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1)))))))',
        ),
        'SocietalAllostasis.diagnosed._proof_1': (
            'SocietalAllostasis.diagnosed',
            '',
            '∀ (p : Prod.{0, 0} SocietalAllostasis.SocState Nat), SocietalAllostasis.Prescription p → And (SocietalAllostasis.InDance (SocietalAllostasis.steer (Prod.fst.{0, 0} p))) (SocietalAllostasis.ShengSheng (Prod.snd.{0, 0} p))',
            'Pi(d,A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),Pi(d,A(C("SocietalAllostasis.Prescription",[]),B(0)),A(A(C("And",[]),A(C("SocietalAllostasis.InDance",[]),A(C("SocietalAllostasis.steer",[]),A(A(A(C("Prod.fst",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))))),A(C("SocietalAllostasis.ShengSheng",[]),A(A(A(C("Prod.snd",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))))))',
        ),
        'SocietalAllostasis.instDecidableEqSituationQuad._proof_1': (
            'SocietalAllostasis.instDecidableEqSituationQuad',
            '',
            '∀ (x y : SocietalAllostasis.SituationQuad), Eq.{1} (SocietalAllostasis.SituationQuad.ctorIdx x) (SocietalAllostasis.SituationQuad.ctorIdx y) → Eq.{1} x y',
            'Pi(d,C("SocietalAllostasis.SituationQuad",[]),Pi(d,C("SocietalAllostasis.SituationQuad",[]),Pi(d,A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(C("SocietalAllostasis.SituationQuad.ctorIdx",[]),B(1))),A(C("SocietalAllostasis.SituationQuad.ctorIdx",[]),B(0))),A(A(A(C("Eq",[S(Z)]),C("SocietalAllostasis.SituationQuad",[])),B(2)),B(1)))))',
        ),
        'SocietalAllostasis.instDecidableEqSituationQuad._proof_2': (
            'SocietalAllostasis.instDecidableEqSituationQuad',
            '',
            '∀ (x y : SocietalAllostasis.SituationQuad), Not (Eq.{1} (SocietalAllostasis.SituationQuad.ctorIdx x) (SocietalAllostasis.SituationQuad.ctorIdx y)) → Eq.{1} x y → False',
            'Pi(d,C("SocietalAllostasis.SituationQuad",[]),Pi(d,C("SocietalAllostasis.SituationQuad",[]),Pi(d,A(C("Not",[]),A(A(A(C("Eq",[S(Z)]),C("Nat",[])),A(C("SocietalAllostasis.SituationQuad.ctorIdx",[]),B(1))),A(C("SocietalAllostasis.SituationQuad.ctorIdx",[]),B(0)))),Pi(d,A(A(A(C("Eq",[S(Z)]),C("SocietalAllostasis.SituationQuad",[])),B(2)),B(1)),C("False",[])))))',
        ),
        'SocietalAllostasis.protectedStep._proof_1': (
            'SocietalAllostasis.protectedStep',
            '',
            '∀ (x : Prod.{0, 0} SocietalAllostasis.SocState Nat), ProjectionAudit.ReasoningStep.post.{0} SocietalAllostasis.diagnosed x → SocietalAllostasis.CivicSuccess (SocietalAllostasis.directedSteer (Prod.fst.{0, 0} x) (Prod.snd.{0, 0} x))',
            'Pi(d,A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),Pi(d,A(A(A(C("ProjectionAudit.ReasoningStep.post",[Z]),A(A(C("Prod",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[]))),C("SocietalAllostasis.diagnosed",[])),B(0)),A(C("SocietalAllostasis.CivicSuccess",[]),A(A(C("SocietalAllostasis.directedSteer",[]),A(A(A(C("Prod.fst",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))),A(A(A(C("Prod.snd",[Z,Z]),C("SocietalAllostasis.SocState",[])),C("Nat",[])),B(1))))))',
        ),
    },
    'SocietalAllostasisDynamics': {
        'SocietalAllostasisDynamics.ActiveProbeSeparation._proof_1': (
            'SocietalAllostasisDynamics.ActiveProbeSeparation',
            '',
            'Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 3 1)',
            'A(C("Nat.AtLeastTwo",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(3))),A(C("instOfNatNat",[]),Lit(N(3))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))',
        ),
        'SocietalAllostasisDynamics.AnytimeProbeSafety._proof_1': (
            'SocietalAllostasisDynamics.AnytimeProbeSafety',
            '',
            'Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 1 1)',
            'A(C("Nat.AtLeastTwo",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))',
        ),
        'SocietalAllostasisDynamics.AnytimeProbeSafety._proof_2': (
            'SocietalAllostasisDynamics.AnytimeProbeSafety',
            '',
            'Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 9 1)',
            'A(C("Nat.AtLeastTwo",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(9))),A(C("instOfNatNat",[]),Lit(N(9))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_10': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_1',
            '∀ {M₀ : Type u_1} [inst : Mul.{u_1} M₀] [inst_1 : Zero.{u_1} M₀] [NoZeroDivisors.{u_1} M₀] {a b : M₀}, Ne.{u_1 + 1} a 0 → Ne.{u_1 + 1} b 0 → Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False',
            'Pi(i,Sort(S(P("u_1"))),Pi(c,A(C("Mul",[P("u_1")]),B(0)),Pi(c,A(C("Zero",[P("u_1")]),B(1)),Pi(c,A(A(A(C("NoZeroDivisors",[P("u_1")]),B(2)),B(1)),B(0)),Pi(i,B(3),Pi(i,B(4),Pi(d,A(A(A(C("Ne",[S(P("u_1"))]),B(5)),B(1)),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(5)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_1")]),B(5)),B(3)))),Pi(d,A(A(A(C("Ne",[S(P("u_1"))]),B(6)),B(1)),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(6)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_1")]),B(6)),B(4)))),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_1"))]),B(7)),A(A(A(A(A(A(C("HMul.hMul",[P("u_1"),P("u_1"),P("u_1")]),B(7)),B(7)),B(7)),A(A(C("instHMul",[P("u_1")]),B(7)),B(6))),B(3)),B(2))),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(7)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_1")]),B(7)),B(5))))),C("False",[]))))))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_11': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_1',
            '∀ {M₀ : Type u_1} [inst : MonoidWithZero.{u_1} M₀] {a : M₀} [IsReduced.{u_1} M₀] (n : Nat), Ne.{u_1 + 1} a 0 → Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False',
            'Pi(i,Sort(S(P("u_1"))),Pi(c,A(C("MonoidWithZero",[P("u_1")]),B(0)),Pi(i,B(1),Pi(c,A(A(A(C("IsReduced",[P("u_1")]),B(2)),A(A(C("MulZeroClass.toZero",[P("u_1")]),B(2)),A(A(C("MulZeroOneClass.toMulZeroClass",[P("u_1")]),B(2)),A(A(C("MonoidWithZero.toMulZeroOneClass",[P("u_1")]),B(2)),B(1))))),A(A(C("Monoid.toPow",[P("u_1")]),B(2)),A(A(C("MonoidWithZero.toMonoid",[P("u_1")]),B(2)),B(1)))),Pi(d,C("Nat",[]),Pi(d,A(A(A(C("Ne",[S(P("u_1"))]),B(4)),B(2)),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(4)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_1")]),B(4)),A(A(C("MulZeroClass.toZero",[P("u_1")]),B(4)),A(A(C("MulZeroOneClass.toMulZeroClass",[P("u_1")]),B(4)),A(A(C("MonoidWithZero.toMulZeroOneClass",[P("u_1")]),B(4)),B(3))))))),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_1"))]),B(5)),A(A(A(A(A(A(C("HPow.hPow",[P("u_1"),Z,P("u_1")]),B(5)),C("Nat",[])),B(5)),A(A(A(C("instHPow",[P("u_1"),Z]),B(5)),C("Nat",[])),A(A(C("Monoid.toPow",[P("u_1")]),B(5)),A(A(C("MonoidWithZero.toMonoid",[P("u_1")]),B(5)),B(4))))),B(3)),B(1))),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(5)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_1")]),B(5)),A(A(C("MulZeroClass.toZero",[P("u_1")]),B(5)),A(A(C("MulZeroOneClass.toMulZeroClass",[P("u_1")]),B(5)),A(A(C("MonoidWithZero.toMulZeroOneClass",[P("u_1")]),B(5)),B(4)))))))),C("False",[]))))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_12': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_3',
            '∀ {G₀ : Type u_3} [inst : GroupWithZero.{u_3} G₀] {a : G₀} (n : Int), Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False',
            'Pi(i,Sort(S(P("u_3"))),Pi(c,A(C("GroupWithZero",[P("u_3")]),B(0)),Pi(i,B(1),Pi(d,C("Int",[]),Pi(d,A(A(A(C("Ne",[S(P("u_3"))]),B(3)),B(1)),A(A(A(C("OfNat.ofNat",[P("u_3")]),B(3)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_3")]),B(3)),A(A(C("MulZeroClass.toZero",[P("u_3")]),B(3)),A(A(C("MulZeroOneClass.toMulZeroClass",[P("u_3")]),B(3)),A(A(C("MonoidWithZero.toMulZeroOneClass",[P("u_3")]),B(3)),A(A(C("GroupWithZero.toMonoidWithZero",[P("u_3")]),B(3)),B(2)))))))),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_3"))]),B(4)),A(A(A(A(A(A(C("HPow.hPow",[P("u_3"),Z,P("u_3")]),B(4)),C("Int",[])),B(4)),A(A(A(C("instHPow",[P("u_3"),Z]),B(4)),C("Int",[])),A(A(C("DivInvMonoid.toZPow",[P("u_3")]),B(4)),A(A(C("GroupWithZero.toDivInvMonoid",[P("u_3")]),B(4)),B(3))))),B(2)),B(1))),A(A(A(C("OfNat.ofNat",[P("u_3")]),B(4)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_3")]),B(4)),A(A(C("MulZeroClass.toZero",[P("u_3")]),B(4)),A(A(C("MulZeroOneClass.toMulZeroClass",[P("u_3")]),B(4)),A(A(C("MonoidWithZero.toMulZeroOneClass",[P("u_3")]),B(4)),A(A(C("GroupWithZero.toMonoidWithZero",[P("u_3")]),B(4)),B(3))))))))),C("False",[])))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_13': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_1',
            '∀ {R : Type u_1} [inst : AddMonoidWithOne.{u_1} R] [CharZero.{u_1} R] (n : Nat), Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False',
            'Pi(i,Sort(S(P("u_1"))),Pi(c,A(C("AddMonoidWithOne",[P("u_1")]),B(0)),Pi(c,A(A(C("CharZero",[P("u_1")]),B(1)),B(0)),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_1"))]),B(3)),A(A(A(A(A(A(C("HAdd.hAdd",[P("u_1"),P("u_1"),P("u_1")]),B(3)),B(3)),B(3)),A(A(C("instHAdd",[P("u_1")]),B(3)),A(A(C("AddSemigroup.toAdd",[P("u_1")]),B(3)),A(A(C("AddMonoid.toAddSemigroup",[P("u_1")]),B(3)),A(A(C("AddMonoidWithOne.toAddMonoid",[P("u_1")]),B(3)),B(2)))))),A(A(A(C("Nat.cast",[P("u_1")]),B(3)),A(A(C("AddMonoidWithOne.toNatCast",[P("u_1")]),B(3)),B(2))),B(0))),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(3)),Lit(N(1))),A(A(C("One.toOfNat1",[P("u_1")]),B(3)),A(A(C("AddMonoidWithOne.toOne",[P("u_1")]),B(3)),B(2)))))),A(A(A(C("OfNat.ofNat",[P("u_1")]),B(3)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_1")]),B(3)),A(A(C("AddZero.toZero",[P("u_1")]),B(3)),A(A(C("AddZeroClass.toAddZero",[P("u_1")]),B(3)),A(A(C("AddMonoid.toAddZeroClass",[P("u_1")]),B(3)),A(A(C("AddMonoidWithOne.toAddMonoid",[P("u_1")]),B(3)),B(2))))))))),C("False",[]))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_7': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_2',
            '∀ {α : Type u_2} [inst : Zero.{u_2} α] [inst_1 : OfNat.{u_2} α 2] [NeZero.{u_2} 2], Eq.{1} (Eq.{u_2 + 1} 2 0) False',
            'Pi(i,Sort(S(P("u_2"))),Pi(c,A(C("Zero",[P("u_2")]),B(0)),Pi(c,A(A(C("OfNat",[P("u_2")]),B(1)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(2))),A(C("instOfNatNat",[]),Lit(N(2))))),Pi(c,A(A(A(C("NeZero",[P("u_2")]),B(2)),B(1)),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(2)),Lit(N(2))),B(0))),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_2"))]),B(3)),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(3)),Lit(N(2))),B(1))),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(3)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_2")]),B(3)),B(2))))),C("False",[]))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_8': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_2',
            '∀ {α : Type u_2} [inst : Zero.{u_2} α] [inst_1 : OfNat.{u_2} α 3] [NeZero.{u_2} 3], Eq.{1} (Eq.{u_2 + 1} 3 0) False',
            'Pi(i,Sort(S(P("u_2"))),Pi(c,A(C("Zero",[P("u_2")]),B(0)),Pi(c,A(A(C("OfNat",[P("u_2")]),B(1)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(3))),A(C("instOfNatNat",[]),Lit(N(3))))),Pi(c,A(A(A(C("NeZero",[P("u_2")]),B(2)),B(1)),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(2)),Lit(N(3))),B(0))),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_2"))]),B(3)),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(3)),Lit(N(3))),B(1))),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(3)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_2")]),B(3)),B(2))))),C("False",[]))))))',
        ),
        'SocietalAllostasisDynamics.coupled_recurrence_closed_forms._simp_1_9': (
            'SocietalAllostasisDynamics.coupled_recurrence_closed_forms',
            'u_2',
            '∀ {α : Type u_2} [inst : Zero.{u_2} α] [inst_1 : OfNat.{u_2} α 4] [NeZero.{u_2} 4], Eq.{1} (Eq.{u_2 + 1} 4 0) False',
            'Pi(i,Sort(S(P("u_2"))),Pi(c,A(C("Zero",[P("u_2")]),B(0)),Pi(c,A(A(C("OfNat",[P("u_2")]),B(1)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(4))),A(C("instOfNatNat",[]),Lit(N(4))))),Pi(c,A(A(A(C("NeZero",[P("u_2")]),B(2)),B(1)),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(2)),Lit(N(4))),B(0))),A(A(A(C("Eq",[S(Z)]),Sort(Z)),A(A(A(C("Eq",[S(P("u_2"))]),B(3)),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(3)),Lit(N(4))),B(1))),A(A(A(C("OfNat.ofNat",[P("u_2")]),B(3)),Lit(N(0))),A(A(C("Zero.toOfNat0",[P("u_2")]),B(3)),B(2))))),C("False",[]))))))',
        ),
        'SocietalAllostasisDynamics.movingTarget.eq_1': (
            'SocietalAllostasisDynamics.movingTarget',
            '',
            '∀ (w₀ v : Real) (t : Nat), Eq.{1} (SocietalAllostasisDynamics.movingTarget w₀ v t) (HAdd.hAdd.{0, 0, 0} w₀ (HMul.hMul.{0, 0, 0} v ↑t))',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(C("SocietalAllostasisDynamics.movingTarget",[]),B(2)),B(1)),B(0))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),B(2)),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),B(1)),A(A(A(C("Nat.cast",[Z]),C("Real",[])),C("Real.instNatCast",[])),B(0))))))))',
        ),
        'SocietalAllostasisDynamics.reserve.eq_1': (
            'SocietalAllostasisDynamics.reserve',
            '',
            '∀ (r₀ e₀ gain : Real), Eq.{1} (SocietalAllostasisDynamics.reserve r₀ e₀ gain 0) r₀',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("SocietalAllostasisDynamics.reserve",[]),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),B(2)))))',
        ),
        'SocietalAllostasisDynamics.reserve.eq_2': (
            'SocietalAllostasisDynamics.reserve',
            '',
            '∀ (r₀ e₀ gain : Real) (t : Nat), Eq.{1} (SocietalAllostasisDynamics.reserve r₀ e₀ gain (Nat.succ t)) (HSub.hSub.{0, 0, 0} (SocietalAllostasisDynamics.reserve r₀ e₀ gain t) (SocietalAllostasisDynamics.scaleError e₀ gain t))',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("SocietalAllostasisDynamics.reserve",[]),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(A(C("SocietalAllostasisDynamics.reserve",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(2)),B(1)),B(0))))))))',
        ),
        'SocietalAllostasisDynamics.reserve.eq_def': (
            'SocietalAllostasisDynamics.reserve',
            '',
            '∀ (r₀ e₀ gain : Real) (x : Nat), Eq.{1} (SocietalAllostasisDynamics.reserve r₀ e₀ gain x) (SocietalAllostasisDynamics.tracker.match_1.{1} (fun x => Real) x (fun _ => r₀) fun t => HSub.hSub.{0, 0, 0} (SocietalAllostasisDynamics.reserve r₀ e₀ gain t) (SocietalAllostasisDynamics.scaleError e₀ gain t))',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("SocietalAllostasisDynamics.reserve",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("SocietalAllostasisDynamics.tracker.match_1",[S(Z)]),Lam(d,C("Nat",[]),C("Real",[]))),B(0)),Lam(d,C("Unit",[]),B(4))),Lam(d,C("Nat",[]),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(A(C("SocietalAllostasisDynamics.reserve",[]),B(4)),B(3)),B(2)),B(0))),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(3)),B(2)),B(0))))))))))',
        ),
        'SocietalAllostasisDynamics.scaleError.eq_1': (
            'SocietalAllostasisDynamics.scaleError',
            '',
            '∀ (e₀ gain : Real), Eq.{1} (SocietalAllostasisDynamics.scaleError e₀ gain 0) e₀',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),B(1))))',
        ),
        'SocietalAllostasisDynamics.scaleError.eq_2': (
            'SocietalAllostasisDynamics.scaleError',
            '',
            '∀ (e₀ gain : Real) (t : Nat), Eq.{1} (SocietalAllostasisDynamics.scaleError e₀ gain (Nat.succ t)) (HMul.hMul.{0, 0, 0} gain (SocietalAllostasisDynamics.scaleError e₀ gain t))',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),B(1)),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(2)),B(1)),B(0)))))))',
        ),
        'SocietalAllostasisDynamics.scaleError.eq_def': (
            'SocietalAllostasisDynamics.scaleError',
            '',
            '∀ (e₀ gain : Real) (x : Nat), Eq.{1} (SocietalAllostasisDynamics.scaleError e₀ gain x) (SocietalAllostasisDynamics.tracker.match_1.{1} (fun x => Real) x (fun _ => e₀) fun t => HMul.hMul.{0, 0, 0} gain (SocietalAllostasisDynamics.scaleError e₀ gain t))',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(2)),B(1)),B(0))),A(A(A(A(C("SocietalAllostasisDynamics.tracker.match_1",[S(Z)]),Lam(d,C("Nat",[]),C("Real",[]))),B(0)),Lam(d,C("Unit",[]),B(3))),Lam(d,C("Nat",[]),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),B(2)),A(A(A(C("SocietalAllostasisDynamics.scaleError",[]),B(3)),B(2)),B(0)))))))))',
        ),
        'SocietalAllostasisDynamics.stageReserve.eq_1': (
            'SocietalAllostasisDynamics.stageReserve',
            '',
            '∀ (r₀ shock recovery : Real), Eq.{1} (SocietalAllostasisDynamics.stageReserve r₀ shock recovery 0) r₀',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("SocietalAllostasisDynamics.stageReserve",[]),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),B(2)))))',
        ),
        'SocietalAllostasisDynamics.stageReserve.eq_2': (
            'SocietalAllostasisDynamics.stageReserve',
            '',
            '∀ (r₀ shock recovery : Real) (t : Nat), Eq.{1} (SocietalAllostasisDynamics.stageReserve r₀ shock recovery (Nat.succ t)) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} (SocietalAllostasisDynamics.stageReserve r₀ shock recovery t) shock) recovery)',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("SocietalAllostasisDynamics.stageReserve",[]),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(A(C("SocietalAllostasisDynamics.stageReserve",[]),B(3)),B(2)),B(1)),B(0))),B(2))),B(1)))))))',
        ),
        'SocietalAllostasisDynamics.stageReserve.eq_def': (
            'SocietalAllostasisDynamics.stageReserve',
            '',
            '∀ (r₀ shock recovery : Real) (x : Nat), Eq.{1} (SocietalAllostasisDynamics.stageReserve r₀ shock recovery x) (SocietalAllostasisDynamics.tracker.match_1.{1} (fun x => Real) x (fun _ => r₀) fun k => HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} (SocietalAllostasisDynamics.stageReserve r₀ shock recovery k) shock) recovery)',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("SocietalAllostasisDynamics.stageReserve",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("SocietalAllostasisDynamics.tracker.match_1",[S(Z)]),Lam(d,C("Nat",[]),C("Real",[]))),B(0)),Lam(d,C("Unit",[]),B(4))),Lam(d,C("Nat",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(A(C("SocietalAllostasisDynamics.stageReserve",[]),B(4)),B(3)),B(2)),B(0))),B(3))),B(2)))))))))',
        ),
        'SocietalAllostasisDynamics.tracker.eq_1': (
            'SocietalAllostasisDynamics.tracker',
            '',
            '∀ (w₀ v η anticipation : Real), Eq.{1} (SocietalAllostasisDynamics.tracker w₀ v η anticipation 0) w₀',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(3)),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),B(3))))))',
        ),
        'SocietalAllostasisDynamics.tracker.eq_2': (
            'SocietalAllostasisDynamics.tracker',
            '',
            '∀ (w₀ v η anticipation : Real) (t : Nat), Eq.{1} (SocietalAllostasisDynamics.tracker w₀ v η anticipation (Nat.succ t)) (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (SocietalAllostasisDynamics.tracker w₀ v η anticipation t) (HMul.hMul.{0, 0, 0} η (HSub.hSub.{0, 0, 0} (SocietalAllostasisDynamics.movingTarget w₀ v t) (SocietalAllostasisDynamics.tracker w₀ v η anticipation t)))) anticipation)',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(4)),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),B(2)),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("SocietalAllostasisDynamics.movingTarget",[]),B(4)),B(3)),B(0))),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(4)),B(3)),B(2)),B(1)),B(0)))))),B(1))))))))',
        ),
        'SocietalAllostasisDynamics.tracker.eq_def': (
            'SocietalAllostasisDynamics.tracker',
            '',
            '∀ (w₀ v η anticipation : Real) (x : Nat), Eq.{1} (SocietalAllostasisDynamics.tracker w₀ v η anticipation x) (SocietalAllostasisDynamics.tracker.match_1.{1} (fun x => Real) x (fun _ => w₀) fun t => HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (SocietalAllostasisDynamics.tracker w₀ v η anticipation t) (HMul.hMul.{0, 0, 0} η (HSub.hSub.{0, 0, 0} (SocietalAllostasisDynamics.movingTarget w₀ v t) (SocietalAllostasisDynamics.tracker w₀ v η anticipation t)))) anticipation)',
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("SocietalAllostasisDynamics.tracker.match_1",[S(Z)]),Lam(d,C("Nat",[]),C("Real",[]))),B(0)),Lam(d,C("Unit",[]),B(5))),Lam(d,C("Nat",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(5)),B(4)),B(3)),B(2)),B(0))),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),B(3)),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("SocietalAllostasisDynamics.movingTarget",[]),B(5)),B(4)),B(0))),A(A(A(A(A(C("SocietalAllostasisDynamics.tracker",[]),B(5)),B(4)),B(3)),B(2)),B(0)))))),B(2))))))))))',
        ),
        '_private.SocietalAllostasisDynamics.0.SocietalAllostasisDynamics.tracker.match_1.eq_1': (
            'SocietalAllostasisDynamics.tracker.match_1',
            'u_1',
            '∀ (motive : Nat → Sort u_1) (h_1 : Unit → motive 0) (h_2 : (t : Nat) → motive (Nat.succ t)), Eq.{u_1} (SocietalAllostasisDynamics.tracker.match_1.{u_1} motive 0 h_1 h_2) (h_1 Unit.unit)',
            'Pi(d,Pi(d,C("Nat",[]),Sort(P("u_1"))),Pi(d,Pi(d,C("Unit",[]),A(B(1),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),Pi(d,Pi(d,C("Nat",[]),A(B(2),A(C("Nat.succ",[]),B(0)))),A(A(A(C("Eq",[P("u_1")]),A(B(2),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),A(A(A(A(C("SocietalAllostasisDynamics.tracker.match_1",[P("u_1")]),B(2)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0))))),B(1)),B(0))),A(B(1),C("Unit.unit",[]))))))',
        ),
        '_private.SocietalAllostasisDynamics.0.SocietalAllostasisDynamics.tracker.match_1.eq_2': (
            'SocietalAllostasisDynamics.tracker.match_1',
            'u_1',
            '∀ (motive : Nat → Sort u_1) (t : Nat) (h_1 : Unit → motive 0) (h_2 : (t : Nat) → motive (Nat.succ t)), Eq.{u_1} (SocietalAllostasisDynamics.tracker.match_1.{u_1} motive (Nat.succ t) h_1 h_2) (h_2 t)',
            'Pi(d,Pi(d,C("Nat",[]),Sort(P("u_1"))),Pi(d,C("Nat",[]),Pi(d,Pi(d,C("Unit",[]),A(B(2),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),Pi(d,Pi(d,C("Nat",[]),A(B(3),A(C("Nat.succ",[]),B(0)))),A(A(A(C("Eq",[P("u_1")]),A(B(3),A(C("Nat.succ",[]),B(2)))),A(A(A(A(C("SocietalAllostasisDynamics.tracker.match_1",[P("u_1")]),B(3)),A(C("Nat.succ",[]),B(2))),B(1)),B(0))),A(B(0),B(2)))))))',
        ),
    },
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines in both comments and strings."""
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
                out.append("  ")
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                out.append("  ")
                block_depth -= 1
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                out.append(" ")
                in_string = False
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                out.append("  ")
                block_depth = 1
                i += 2
            elif ch == '"':
                out.append(" ")
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string in Lean source")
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


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean -j1 "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", "-j1", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def ensure_projection_audit_available(tmp_dir: Path) -> Path | None:
    """If ProjectionAudit.olean is absent in `.lake`, compile it into `tmp_dir` without writing `.lake`."""
    pa_olean = LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "ProjectionAudit.olean"
    if pa_olean.exists():
        return None
    pa_root = LEAN_ROOT / "projection-audit"
    for rel in (
        "ProjectionAudit/Core.lean",
        "ProjectionAudit/SeamAndTurn.lean",
        "ProjectionAudit/TwoProjections.lean",
        "ProjectionAudit/Instances.lean",
        "ProjectionAudit.lean",
    ):
        src = pa_root / rel
        out = tmp_dir / Path(rel).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        res = run_lean_cmd(["-R", str(pa_root), "-o", str(out), str(src)], extra_lean_path=tmp_dir)
        require(res.returncode == 0, f"Bootstrap compile failed for {rel}:\n{res.stdout}\n{res.stderr}")
    return tmp_dir


def is_compiler_helper(
    name: str,
    kind: str,
    has_decl_range: bool,
    parent_is_induct: bool,
    parent_is_def: bool,
    mod_name: str = "",
    parent_user: str = "",
    level_params: str = "",
    pretty_type: str = "",
    kernel_expr: str = "",
) -> bool:
    """Strict non-source-ranged compiler helper classifier.
    - Every range-free `theorem` MUST match an exact reviewed entry in
      `PINNED_GENERATED_THEOREM_INVENTORY[mod_name]` on `(parent_user, level_params,
      normalized_pretty_type, lossless_kernel_expr_encoding)`. Zero unpinned theorem exemptions.
    - Range-free `ctor`/`recursor` and standard inductive/matcher `def` helpers are classified
      only when range-free and still obey module axiom and safety policies."""
    if has_decl_range:
        return False
    if kind == "theorem":
        expected = PINNED_GENERATED_THEOREM_INVENTORY.get(mod_name, {}).get(name)
        if expected is None:
            return False
        return (parent_user, level_params, " ".join(pretty_type.split()), kernel_expr) == expected
    if kind in ("ctor", "recursor"):
        return True
    if kind == "def":
        if parent_is_induct and name.endswith(NON_THM_COMPILER_SUFFIXES):
            return True
        if parent_is_def and name.endswith(NON_THM_COMPILER_SUFFIXES):
            return True
        if re.search(r"\.match_\d+(?:_\d+)?$", name) is not None:
            return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    allow_partial_rec_def: bool = False,
    require_exact_pinned_generated: bool = False,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` with `-DwarningAsError=true`, then
    audit direct + transitive imports and every constant registered to `mod_name` via the kernel."""
    with tempfile.TemporaryDirectory(prefix="_sa1_olean_") as td:
        tmp_dir = Path(td)
        extra_pa = ensure_projection_audit_available(tmp_dir)
        olean_path = tmp_dir / f"{mod_name}.olean"
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-R", str(source_path.parent), "-o", str(olean_path), str(source_path)],
            extra_lean_path=extra_pa,
        )
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        audit_driver = tmp_dir / f"{mod_name}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command Meta

private def encodeLevel : Level → String
  | .zero => "Z"
  | .succ u => s!"S({{encodeLevel u}})"
  | .max u v => s!"Max({{encodeLevel u}},{{encodeLevel v}})"
  | .imax u v => s!"IMax({{encodeLevel u}},{{encodeLevel v}})"
  | .param n => s!"P({{reprStr n.toString}})"
  | .mvar id => s!"LM({{reprStr id.name.toString}})"

private def encodeBI : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

private def encodeLit : Literal → String
  | .natVal n => s!"N({{n}})"
  | .strVal s => s!"S({{reprStr s}})"

private def encodeExpr : Expr → String
  | .bvar i => s!"B({{i}})"
  | .fvar id => s!"F({{reprStr id.name.toString}})"
  | .mvar id => s!"M({{reprStr id.name.toString}})"
  | .sort u => s!"Sort({{encodeLevel u}})"
  | .const n us => s!"C({{reprStr n.toString}},[{{String.intercalate "," (us.map encodeLevel)}}])"
  | .app f a => s!"A({{encodeExpr f}},{{encodeExpr a}})"
  | .lam _ t b bi => s!"Lam({{encodeBI bi}},{{encodeExpr t}},{{encodeExpr b}})"
  | .forallE _ t b bi => s!"Pi({{encodeBI bi}},{{encodeExpr t}},{{encodeExpr b}})"
  | .letE _ t v b nd => s!"Let({{nd}},{{encodeExpr t}},{{encodeExpr v}},{{encodeExpr b}})"
  | .lit l => s!"Lit({{encodeLit l}})"
  | .proj tn idx s => s!"Proj({{reprStr tn.toString}},{{idx}},{{encodeExpr s}})"
  | .mdata _ e => s!"MD({{encodeExpr e}})"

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
  if hmod : idx.toNat < env.header.moduleData.size then
    for name in (env.header.moduleData[idx.toNat]'hmod).constNames do
      if let some cinfo := env.find? name then
        if env.getModuleIdxFor? name == some idx then
          let axs ← liftCoreM <| Lean.collectAxioms name
          let dr ← liftCoreM <| findDeclarationRangesCore? name
          let parent := name.getPrefix
          let parentUser := Lean.privateToUserName parent
          let sameModule := fun n => env.getModuleIdxFor? n == some idx
          let parentIsInductSameMod := sameModule parent && (match env.find? parent with
            | some (.inductInfo _) => true
            | some (.ctorInfo c) => c.induct == parent.getPrefix && sameModule c.induct
            | _ => false)
          let isDefInMod := fun n => sameModule n && (match env.find? n with
            | some (.defnInfo _) => true
            | _ => false)
          let parentIsDef := isDefInMod parent || isDefInMod parentUser
          let isExt := Lean.isExtern env name
          let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
          let safetyStr := match cinfo with
            | .defnInfo d => match d.safety with
              | .safe => "safe"
              | .partial => "partial"
              | .unsafe => "unsafe"
            | _ => if cinfo.isUnsafe then "unsafe" else "safe"
          let axStr := String.intercalate "," (axs.toList.map Name.toString)
          let (lpsStr, flatType, kernelExpr) ← match cinfo with
            | .thmInfo ti =>
              let lps := String.intercalate "," (ti.levelParams.map Name.toString)
              let fmt ← liftTermElabM <| withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr ti.type
              let s := ((fmt.pretty 100000).replace "\\t" " ").replace "\\n" " "
              pure (lps, s, encodeExpr ti.type)
            | _ => pure ("", "", "")
          let kind := match cinfo with
            | .thmInfo _ => "theorem"
            | .defnInfo _ => "def"
            | .inductInfo _ => "inductive"
            | .ctorInfo _ => "ctor"
            | .recInfo _ => "recursor"
            | .axiomInfo _ => "axiom"
            | .opaqueInfo _ => "opaque"
            | .quotInfo _ => "quot"
          IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInductSameMod}}\\t{{parentIsDef}}\\t{{isExt}}\\t{{isImpl}}\\t{{safetyStr}}\\t{{parentUser}}\\t{{lpsStr}}\\t{{axStr}}\\t{{flatType}}\\t{{kernelExpr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd(["-R", str(tmp_dir), str(audit_driver)], extra_lean_path=tmp_dir)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        require(
            "warning:" not in (proc.stdout + proc.stderr).lower(),
            f"Unexpected Lean warning in audit of {source_path.name}:\n{proc.stdout}\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        observed_pinned_generated: set[str] = set()
        observed_partial_rec_defs: set[str] = set()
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
            parts = line.split("\t")
            require(len(parts) == 14, f"Malformed AUDIT_CONST line: {line!r}")
            (_, kind, name, has_dr_str, parent_ind_str, parent_def_str,
             is_ext_str, is_impl_str, safety_str,
             parent_user, level_params, ax_str, pretty_type, kernel_expr) = parts
            total_env_constants += 1
            require(all(flag in ("true", "false") for flag in parts[3:8]), f"Malformed audit flags: {line!r}")
            require(safety_str in ("safe", "partial", "unsafe"), f"Malformed safety classification: {line!r}")
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            parent_is_def = parent_def_str == "true"
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
            require(safety_str != "unsafe", f"Forbidden unsafe constant {name} in {source_path.name}")
            if safety_str == "partial":
                is_allowed_partial_rec = (
                    allow_partial_rec_def
                    and mod_name == "SocietalAllostasisDynamics"
                    and kind == "def"
                    and not has_dr
                    and parent_is_def
                    and name in ALLOWED_PARTIAL_REC_DEFS
                )
                require(
                    is_allowed_partial_rec,
                    f"Forbidden partial constant {name} in {source_path.name}",
                )
                observed_partial_rec_defs.add(name)
            axs = sorted([a for a in ax_str.split(",") if a])
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
            if kind == "theorem" and not has_dr:
                extra = set(axs) - set(allowed_compiler)
                require(not extra, f"Disallowed axioms {sorted(extra)} on range-free theorem {name}")
                require(
                    is_compiler_helper(
                        name,
                        kind,
                        has_dr,
                        parent_is_induct,
                        parent_is_def,
                        mod_name=mod_name,
                        parent_user=parent_user,
                        level_params=level_params,
                        pretty_type=pretty_type,
                        kernel_expr=kernel_expr,
                    ),
                    f"Unpinned range-free theorem {name} in {source_path.name} (missing source declaration range)",
                )
                compiler_helpers[name] = axs
                observed_pinned_generated.add(name)
            elif is_compiler_helper(
                name,
                kind,
                has_dr,
                parent_is_induct,
                parent_is_def,
                mod_name=mod_name,
                parent_user=parent_user,
                level_params=level_params,
                pretty_type=pretty_type,
                kernel_expr=kernel_expr,
            ):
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
                    require(
                        has_dr,
                        f"Authored theorem {name} in {source_path.name} lacks a source declaration range",
                    )
                    authored_theorems[name] = axs
                else:
                    authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")
        unexpected = set(authored_theorems) - expected_theorems
        require(not unexpected, f"Unexpected authored theorems in {source_path.name}: {sorted(unexpected)}")
        if require_exact_pinned_generated:
            expected_pinned = set(PINNED_GENERATED_THEOREM_INVENTORY.get(mod_name, {}).keys())
            missing_pinned = expected_pinned - observed_pinned_generated
            require(
                not missing_pinned,
                f"Pinned generated theorems missing from environment in {source_path.name}: {sorted(missing_pinned)}",
            )
            extra_pinned = observed_pinned_generated - expected_pinned
            require(
                not extra_pinned,
                f"Unexpected pinned generated theorems in {source_path.name}: {sorted(extra_pinned)}",
            )
            if allow_partial_rec_def and mod_name == "SocietalAllostasisDynamics":
                missing_partial = set(ALLOWED_PARTIAL_REC_DEFS) - observed_partial_rec_defs
                require(
                    not missing_partial,
                    f"Pinned partial helper defs missing from environment in {source_path.name}: {sorted(missing_partial)}",
                )

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "pinned_generated_theorem_count": len(observed_pinned_generated),
            "pinned_generated_theorems": sorted(observed_pinned_generated),
            "pinned_partial_rec_defs": sorted(observed_partial_rec_defs),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def check_frozen_untouched() -> list[str]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", "--no-renames", "-z", "main...HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git diff failed: {proc.stderr}")
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain=v1", "-z", "--untracked-files=all"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = {path for path in proc.stdout.split("\0") if path}
    records = iter(proc_wt.stdout.split("\0"))
    for record in records:
        if not record:
            continue
        require(len(record) >= 4 and record[2] == " ", f"Malformed git status record: {record!r}")
        changed.add(record[3:])
        if "R" in record[:2] or "C" in record[:2]:
            original = next(records, "")
            require(bool(original), "Missing original path in git rename/copy record")
            changed.add(original)
    violations = [p for p in sorted(changed) if any(p.startswith(pref) for pref in FROZEN_PREFIXES)]
    require(not violations, f"Frozen paths modified: {violations}")
    return sorted(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_societal_allostasis_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    runner_code = (
        "import io, json, sys, unittest\n"
        "sys.path.insert(0, sys.argv[1])\n"
        "import test_societal_allostasis_tampers as mod\n"
        "class RecordingResult(unittest.TextTestResult):\n"
        "    def __init__(self, *a, **kw):\n"
        "        super().__init__(*a, **kw)\n"
        "        self.passed_methods = []\n"
        "    def addSuccess(self, test):\n"
        "        super().addSuccess(test)\n"
        "        self.passed_methods.append(test._testMethodName)\n"
        "suite = unittest.defaultTestLoader.loadTestsFromModule(mod)\n"
        "buf = io.StringIO()\n"
        "runner = unittest.TextTestRunner(stream=buf, verbosity=2, resultclass=RecordingResult)\n"
        "res = runner.run(suite)\n"
        "payload = {\n"
        "    'was_successful': res.wasSuccessful(),\n"
        "    'tests_run': res.testsRun,\n"
        "    'passed_methods': sorted(res.passed_methods),\n"
        "    'failures': len(res.failures),\n"
        "    'errors': len(res.errors),\n"
        "    'skipped': len(res.skipped),\n"
        "    'expected_failures': len(res.expectedFailures),\n"
        "    'unexpected_successes': len(res.unexpectedSuccesses),\n"
        "    'log': buf.getvalue(),\n"
        "}\n"
        "print(json.dumps(payload))\n"
        "sys.exit(0 if res.wasSuccessful() else 1)\n"
    )
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-c", runner_code, str(HERE)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    stdout_lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    require(bool(stdout_lines), f"Tamper runner produced no structured report:\nSTDERR:\n{proc.stderr}")
    try:
        report = json.loads(stdout_lines[-1])
    except Exception as exc:
        raise RuntimeError(
            f"VERIFICATION FAILURE: Malformed tamper runner JSON report: {exc}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        ) from exc
    require(report.get("was_successful") is True, f"Tamper runner reported unsuccessful run: {report}")
    require(report.get("failures") == 0 and report.get("errors") == 0, f"Tamper failures/errors: {report}")
    require(report.get("skipped") == 0, f"Skipped tamper tests are forbidden: {report}")
    require(report.get("expected_failures") == 0, f"Expected-failure tamper tests are forbidden: {report}")
    require(report.get("unexpected_successes") == 0, f"Unexpected-success tamper tests are forbidden: {report}")
    require(
        report.get("tests_run") == len(EXPECTED_TAMPER_TESTS),
        f"Unexpected tamper test count {report.get('tests_run')} (expected {len(EXPECTED_TAMPER_TESTS)})",
    )
    passed = report.get("passed_methods", [])
    require(
        isinstance(passed, list)
        and len(passed) == len(EXPECTED_TAMPER_TESTS)
        and set(passed) == set(EXPECTED_TAMPER_TESTS),
        f"Passed tamper methods mismatch: observed={passed}, expected={sorted(EXPECTED_TAMPER_TESTS)}",
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution (marks tampers_checked=false)")
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify live sources, kernel audit, tampers, and existing on-disk receipt match without overwriting receipt UTC",
    )
    args = ap.parse_args()
    require(not (args.check_only and args.skip_tampers), "--check-only requires running tampers")

    core_path = HERE / "SocietalAllostasisCore.lean"
    dyn_path = HERE / "SocietalAllostasisDynamics.lean"
    out_path = HERE / "societal-allostasis-verification.json"
    require(core_path.exists(), f"Missing {core_path}")
    require(dyn_path.exists(), f"Missing {dyn_path}")
    source_hashes = {path: sha256_file(path) for path in (core_path, dyn_path)}
    preserved_receipt = out_path.read_bytes() if args.check_only and out_path.exists() else None

    check_frozen_untouched()
    scan_source(core_path, CORE_FORBIDDEN_IMPORTS)
    scan_source(dyn_path, DYNAMICS_FORBIDDEN_IMPORTS)

    core_audit = compile_and_audit_module(
        core_path,
        "SocietalAllostasisCore",
        allowed_authored=frozenset(),
        allowed_compiler=frozenset(),
        forbidden_imports=CORE_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_CORE_THEOREMS,
        allow_partial_rec_def=False,
        require_exact_pinned_generated=True,
    )
    dyn_audit = compile_and_audit_module(
        dyn_path,
        "SocietalAllostasisDynamics",
        allowed_authored=STANDARD_AXIOMS,
        allowed_compiler=STANDARD_AXIOMS,
        forbidden_imports=DYNAMICS_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_DYNAMICS_THEOREMS,
        allow_partial_rec_def=True,
        require_exact_pinned_generated=True,
    )

    tampers_ok = False if args.skip_tampers else run_tampers()
    require(
        all(sha256_file(path) == digest for path, digest in source_hashes.items()),
        "Lean sources changed during verification",
    )
    check_frozen_untouched()

    new_modules = {
        "SocietalAllostasisCore": {
            "file": "societal-allostasis/SocietalAllostasisCore.lean",
            "sha256": sha256_file(core_path),
            "axiom_policy": "strict-zero-axiom-all-declarations (authored=[] and compiler=[]; zero Mathlib/QuantumOperatorLayer/UniversalKernel/OperationalSpace)",
            **core_audit,
        },
        "SocietalAllostasisDynamics": {
            "file": "societal-allostasis/SocietalAllostasisDynamics.lean",
            "sha256": sha256_file(dyn_path),
            "axiom_policy": "standard-mathlib (zero QuantumOperatorLayer)",
            **dyn_audit,
        },
    }

    receipt = {
        "schema_version": 3,
        "package": "SocietalAllostasis",
        "row": "SA1",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "modules": new_modules,
        "total_authored_theorems": core_audit["authored_theorem_count"] + dyn_audit["authored_theorem_count"],
        "total_authored_declarations": (
            core_audit["authored_theorem_count"]
            + core_audit["authored_def_and_type_count"]
            + dyn_audit["authored_theorem_count"]
            + dyn_audit["authored_def_and_type_count"]
        ),
    }
    if args.check_only:
        require(preserved_receipt is not None, f"--check-only requires existing on-disk receipt {out_path}")
        existing = json.loads(preserved_receipt)
        require(isinstance(existing, dict), "Existing on-disk receipt must be a JSON object")
        require(
            isinstance(existing.get("utc"), str)
            and re.fullmatch(r"\d{8}T\d{6}\.\d{6}Z", existing["utc"]) is not None,
            "Existing on-disk receipt UTC missing or malformed",
        )
        receipt["utc"] = existing["utc"]
        require(existing == receipt, "Existing on-disk receipt differs from live sources, kernel audit, tampers, or metadata")
        require(out_path.read_bytes() == preserved_receipt, "On-disk receipt changed during --check-only")
    else:
        out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "check-only" if args.check_only else "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "core_authored_theorems": core_audit["authored_theorem_count"],
        "core_authored_axioms": core_audit["authored_union_axioms"],
        "core_compiler_helpers_with_axioms": core_audit["compiler_helpers_with_axioms"],
        "dynamics_authored_theorems": dyn_audit["authored_theorem_count"],
        "dynamics_authored_axioms": dyn_audit["authored_union_axioms"],
        "total_authored_theorems": receipt["total_authored_theorems"],
        "receipt": str(out_path),
        "receipt_sha256": sha256_file(out_path),
        **({"receipt_preserved": True} if args.check_only else {}),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
