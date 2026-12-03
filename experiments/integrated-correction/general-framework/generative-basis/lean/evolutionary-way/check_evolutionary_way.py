#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `EvolutionaryWayCore.lean` (L1, 0-axiom)
and `EvolutionaryWayDynamics.lean` (L2, standard Mathlib).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (no `sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`,
   `run_elab`, `run_cmd`, `addDecl`, `addAndCompile`, `macro*`, `elab*`, `syntax`,
   `notation`, `app_unexpander`, `app_delab`).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-j2`, 0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   and a traversal of the direct and transitive imports against Core's allowed roots and
   each module's forbidden imports. Every constant is checked for unsafe implementations,
   externs, and implemented-by attributes. Authored theorems have exact axiom sets.
   Four inventories pin equation helpers, extracted proofs, structure field projections,
   and Core's eight compiler-generated `.mk.injEq` helpers that may use `propext`.
   Each pin checks the parent, level parameters, normalized pretty type, structural kernel
   `Expr` encoding, and axioms. The encoding serializes `Name` structurally and compares
   expressions modulo alpha-equivalence (omitting non-semantic binder names) and `.mdata`
   payloads. It retains `.mdata` wrappers (0 such nodes appear in the 16 pinned types), implicit
   arguments, binder info, de Bruijn indices, literals, projections, let flags, and levels.
5. Frozen-path and ES1 allowlist checks against `main` and the working tree, including renames.
6. Execution of `test_evolutionary_way_tampers.py` under `-O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against the committed receipt WITHOUT overwriting
   `utc` (keeping `verify_citations.py`'s `receipt_sha256` invariant intact across reproduction runs).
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
CORE_ALLOWED_IMPORT_ROOTS = frozenset({
    "Becoming", "ConstructiveSynthesis", "GenerativeCore", "Init", "InquirySufficiency",
    "RelationalRenewal", "Std",
})
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
DYNAMICS_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer",)
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/",
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "papers/README.md",
)

ALLOWED_ES1_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/evolutionary-way/",
    "papers/evolution-selecting-the-way-and-conscience/",
)

INDUCT_COMPILER_SUFFIXES = (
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
)

DEF_EQ_SUFFIXES = (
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

EXPECTED_CORE_PUBLIC_THEOREMS = frozenset({
    "EvolutionaryWay.det_orbit_shift",
    "EvolutionaryWay.det_orbit_add",
    "EvolutionaryWay.reach_det_iff_orbit",
    "EvolutionaryWay.keystone_orbit_closed_form",
    "EvolutionaryWay.short_horizon_favors_extractor",
    "EvolutionaryWay.long_horizon_eliminates_extractor",
    "EvolutionaryWay.horizon_crossover_phase_flip",
    "EvolutionaryWay.diverse_keystone_survives_changing_shocks_vs_monoculture",
    "EvolutionaryWay.join_evolution_selection_and_interdependence",
    "EvolutionaryWay.reactive_post_hoc_selection_dies_on_single_biosphere",
    "EvolutionaryWay.parallel_ensemble_vs_single_biosphere_separation",
    "EvolutionaryWay.anticipatory_jiandao_preserves_single_biosphere",
    "EvolutionaryWay.join_mediated_latency_overshoot_wall",
    "EvolutionaryWay.infinite_horizon_selection_retains_clearer_over_dweller",
    "EvolutionaryWay.retired_feeder_excluded_by_dynamic_dependence",
    "EvolutionaryWay.evolutionary_screening_paramIndep_of_uncoupled_stranger",
    "EvolutionaryWay.boundaries_decompose_exact_step_to_shengsheng",
    "EvolutionaryWay.evolved_conscience_internalizes_long_horizon_viability",
    "EvolutionaryWay.conscience_selection_across_generations",
    "EvolutionaryWay.substrate_universal_conscience_simulation",
    "EvolutionaryWay.alienation_by_proxy_override_reopens_collapse",
    "EvolutionaryWay.alienation_by_scale_mismatch_blinds_ancestral_conscience",
    "EvolutionaryWay.alienation_by_sealed_feedback_silences_conscience",
    "EvolutionaryWay.three_way_alienation_and_de_alienation_dichotomy",
    "EvolutionaryWay.de_alienation_recovery_requires_headroom",
    "EvolutionaryWay.evolutionary_firewall1_finite_calm_never_certifies",
    "EvolutionaryWay.evolutionary_firewall2_conscience_selection_never_entails_transcendent_universality",
    "EvolutionaryWay.evolutionary_way_core_master_theorem",
})

EXPECTED_CORE_PRIVATE_THEOREMS = frozenset({
    "_private.EvolutionaryWayCore.0.EvolutionaryWay.nat_sub_add_eq",
    "_private.EvolutionaryWayCore.0.EvolutionaryWay.nat_add_sub_assoc",
    "_private.EvolutionaryWayCore.0.EvolutionaryWay.nat_add_sub_eq_sub_sub",
    "_private.EvolutionaryWayCore.0.EvolutionaryWay.nat_add_lt_add_of_le_of_lt",
    "_private.EvolutionaryWayCore.0.EvolutionaryWay.nat_mul_lt_mul_left",
    "_private.EvolutionaryWayCore.0.EvolutionaryWay.configMode_keystone_iff",
})

EXPECTED_CORE_THEOREMS = EXPECTED_CORE_PUBLIC_THEOREMS | EXPECTED_CORE_PRIVATE_THEOREMS

EXPECTED_DYNAMICS_THEOREMS = frozenset({
    "EvolutionaryWayDynamics.geometric_sum_identity",
    "EvolutionaryWayDynamics.horizon_discounted_fitness_crossover",
    "EvolutionaryWayDynamics.concrete_horizon_crossover_witness",
    "EvolutionaryWayDynamics.monoculture_vs_diverse_keystone_multiplicative_viability",
    "EvolutionaryWayDynamics.precommit_reserve_closed_form",
    "EvolutionaryWayDynamics.fast_iteration_latency_overshoot_wall",
    "EvolutionaryWayDynamics.conscience_horizon_compression_bound",
    "EvolutionaryWayDynamics.quantitative_alienation_threshold_dichotomy",
    "EvolutionaryWayDynamics.de_alienation_continuous_headroom_window",
    "EvolutionaryWayDynamics.anytime_alienation_monitoring_bridge",
    "EvolutionaryWayDynamics.evolutionary_way_dynamics_master_synthesis",
})

# Reviewed pins, keyed by module and declaration name. Each entry holds the parent,
# level parameters, normalized pretty type, structural Expr encoding, and sorted axioms.
PINNED_EQ_HELPER_INVENTORY = {
    'EvolutionaryWayCore': {
    },
    'EvolutionaryWayDynamics': {
        'EvolutionaryWayDynamics.V_ext.eq_1': ('EvolutionaryWayDynamics.V_ext', '', '∀ (γ : Real) (T : Nat) (gExt : Real), Eq.{1} (EvolutionaryWayDynamics.V_ext γ T gExt) (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} gExt (HSub.hSub.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} γ T))) (HSub.hSub.{0, 0, 0} 1 γ))', 'Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Real"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Real"),[])),A(A(A(C(S(S(A,"EvolutionaryWayDynamics"),"V_ext"),[]),B(2)),B(1)),B(0))),A(A(A(A(A(A(C(S(S(A,"HDiv"),"hDiv"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHDiv"),[Z]),C(S(A,"Real"),[])),A(A(C(S(S(A,"DivInvMonoid"),"toDiv"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instDivInvMonoid"),[])))),A(A(A(A(A(A(C(S(S(A,"HMul"),"hMul"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHMul"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instMul"),[]))),B(0)),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Real"),[])),Lit(N(1))),A(A(C(S(S(A,"One"),"toOfNat1"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instOne"),[])))),A(A(A(A(A(A(C(S(S(A,"HPow"),"hPow"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Nat"),[])),C(S(A,"Real"),[])),A(A(A(C(S(A,"instHPow"),[Z,Z]),C(S(A,"Real"),[])),C(S(A,"Nat"),[])),A(A(C(S(S(A,"Monoid"),"toPow"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instMonoid"),[])))),B(2)),B(1))))),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Real"),[])),Lit(N(1))),A(A(C(S(S(A,"One"),"toOfNat1"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instOne"),[])))),B(2)))))))', ['Classical.choice', 'Quot.sound', 'propext']),
        'EvolutionaryWayDynamics.V_key.eq_1': ('EvolutionaryWayDynamics.V_key', '', '∀ (γ gKey : Real), Eq.{1} (EvolutionaryWayDynamics.V_key γ gKey) (HDiv.hDiv.{0, 0, 0} gKey (HSub.hSub.{0, 0, 0} 1 γ))', 'Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Real"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Real"),[])),A(A(C(S(S(A,"EvolutionaryWayDynamics"),"V_key"),[]),B(1)),B(0))),A(A(A(A(A(A(C(S(S(A,"HDiv"),"hDiv"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHDiv"),[Z]),C(S(A,"Real"),[])),A(A(C(S(S(A,"DivInvMonoid"),"toDiv"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instDivInvMonoid"),[])))),B(0)),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Real"),[])),Lit(N(1))),A(A(C(S(S(A,"One"),"toOfNat1"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instOne"),[])))),B(1))))))', ['Classical.choice', 'Quot.sound', 'propext']),
        'EvolutionaryWayDynamics.recoveryReserve.eq_1': ('EvolutionaryWayDynamics.recoveryReserve', '', '∀ (r₀ renew dExt dKey tTurn t : Real), Eq.{1} (EvolutionaryWayDynamics.recoveryReserve r₀ renew dExt dKey tTurn t) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} r₀ (HMul.hMul.{0, 0, 0} (min.{0} t tTurn) (HSub.hSub.{0, 0, 0} dExt renew))) (HMul.hMul.{0, 0, 0} (max.{0} (HSub.hSub.{0, 0, 0} t tTurn) 0) (HSub.hSub.{0, 0, 0} renew dKey)))', 'Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Real"),[]),Pi(d,C(S(A,"Real"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Real"),[])),A(A(A(A(A(A(C(S(S(A,"EvolutionaryWayDynamics"),"recoveryReserve"),[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(A(A(C(S(S(A,"HAdd"),"hAdd"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHAdd"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instAdd"),[]))),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),B(5)),A(A(A(A(A(A(C(S(S(A,"HMul"),"hMul"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHMul"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instMul"),[]))),A(A(A(A(C(S(S(A,"Min"),"min"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instMin"),[])),B(0)),B(1))),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),B(3)),B(4))))),A(A(A(A(A(A(C(S(S(A,"HMul"),"hMul"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHMul"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instMul"),[]))),A(A(A(A(C(S(S(A,"Max"),"max"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instMax"),[])),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),B(0)),B(1))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Real"),[])),Lit(N(0))),A(A(C(S(S(A,"Zero"),"toOfNat0"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instZero"),[]))))),A(A(A(A(A(A(C(S(S(A,"HSub"),"hSub"),[Z,Z,Z]),C(S(A,"Real"),[])),C(S(A,"Real"),[])),C(S(A,"Real"),[])),A(A(C(S(A,"instHSub"),[Z]),C(S(A,"Real"),[])),C(S(S(A,"Real"),"instSub"),[]))),B(4)),B(2)))))))))))', ['Classical.choice', 'Quot.sound', 'propext']),
    },
}

PINNED_AUX_PROOF_INVENTORY = {
    'EvolutionaryWayCore': {
    },
    'EvolutionaryWayDynamics': {
        'EvolutionaryWayDynamics.AnytimeBound._proof_1': ('EvolutionaryWayDynamics.AnytimeBound', '', 'Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 1 1)', 'A(C(S(S(A,"Nat"),"AtLeastTwo"),[]),A(A(A(A(A(A(C(S(S(A,"HAdd"),"hAdd"),[Z,Z,Z]),C(S(A,"Nat"),[])),C(S(A,"Nat"),[])),C(S(A,"Nat"),[])),A(A(C(S(A,"instHAdd"),[Z]),C(S(A,"Nat"),[])),C(S(A,"instAddNat"),[]))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Nat"),[])),Lit(N(1))),A(C(S(A,"instOfNatNat"),[]),Lit(N(1))))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Nat"),[])),Lit(N(1))),A(C(S(A,"instOfNatNat"),[]),Lit(N(1))))))', ['propext']),
        'EvolutionaryWayDynamics.AnytimeBound._proof_2': ('EvolutionaryWayDynamics.AnytimeBound', '', 'Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 9 1)', 'A(C(S(S(A,"Nat"),"AtLeastTwo"),[]),A(A(A(A(A(A(C(S(S(A,"HAdd"),"hAdd"),[Z,Z,Z]),C(S(A,"Nat"),[])),C(S(A,"Nat"),[])),C(S(A,"Nat"),[])),A(A(C(S(A,"instHAdd"),[Z]),C(S(A,"Nat"),[])),C(S(A,"instAddNat"),[]))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Nat"),[])),Lit(N(9))),A(C(S(A,"instOfNatNat"),[]),Lit(N(9))))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Nat"),[])),Lit(N(1))),A(C(S(A,"instOfNatNat"),[]),Lit(N(1))))))', ['propext']),
        'EvolutionaryWayDynamics.ProbeSeparation._proof_1': ('EvolutionaryWayDynamics.ProbeSeparation', '', 'Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 3 1)', 'A(C(S(S(A,"Nat"),"AtLeastTwo"),[]),A(A(A(A(A(A(C(S(S(A,"HAdd"),"hAdd"),[Z,Z,Z]),C(S(A,"Nat"),[])),C(S(A,"Nat"),[])),C(S(A,"Nat"),[])),A(A(C(S(A,"instHAdd"),[Z]),C(S(A,"Nat"),[])),C(S(A,"instAddNat"),[]))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Nat"),[])),Lit(N(3))),A(C(S(A,"instOfNatNat"),[]),Lit(N(3))))),A(A(A(C(S(S(A,"OfNat"),"ofNat"),[Z]),C(S(A,"Nat"),[])),Lit(N(1))),A(C(S(A,"instOfNatNat"),[]),Lit(N(1))))))', ['propext']),
    },
}

PINNED_STRUCT_PROJ_INVENTORY = {
    'EvolutionaryWayCore': {
        'EvolutionaryWay.SubstrateMorphism.comm': ('EvolutionaryWay.SubstrateMorphism', '', '∀ {S₁ S₂ : Type} {step₁ : S₁ → S₁} {V₁ : S₁ → Prop} {step₂ : S₂ → S₂} {V₂ : S₂ → Prop} (self : EvolutionaryWay.SubstrateMorphism step₁ V₁ step₂ V₂) (s : S₁), Eq.{1} (EvolutionaryWay.SubstrateMorphism.map self (step₁ s)) (step₂ (EvolutionaryWay.SubstrateMorphism.map self s))', 'Pi(i,Sort(S(Z)),Pi(i,Sort(S(Z)),Pi(i,Pi(d,B(1),B(2)),Pi(i,Pi(d,B(2),Sort(Z)),Pi(i,Pi(d,B(2),B(3)),Pi(i,Pi(d,B(3),Sort(Z)),Pi(d,A(A(A(A(A(A(C(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0)),Pi(d,B(6),A(A(A(C(S(A,"Eq"),[S(Z)]),B(6)),A(A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),"map"),[]),B(7)),B(6)),B(5)),B(4)),B(3)),B(2)),B(1)),A(B(5),B(0)))),A(B(3),A(A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),"map"),[]),B(7)),B(6)),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))))))))))))', []),
        'EvolutionaryWay.SubstrateMorphism.viable_iff': ('EvolutionaryWay.SubstrateMorphism', '', '∀ {S₁ S₂ : Type} {step₁ : S₁ → S₁} {V₁ : S₁ → Prop} {step₂ : S₂ → S₂} {V₂ : S₂ → Prop} (self : EvolutionaryWay.SubstrateMorphism step₁ V₁ step₂ V₂) (s : S₁), Iff (V₁ s) (V₂ (EvolutionaryWay.SubstrateMorphism.map self s))', 'Pi(i,Sort(S(Z)),Pi(i,Sort(S(Z)),Pi(i,Pi(d,B(1),B(2)),Pi(i,Pi(d,B(2),Sort(Z)),Pi(i,Pi(d,B(2),B(3)),Pi(i,Pi(d,B(3),Sort(Z)),Pi(d,A(A(A(A(A(A(C(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0)),Pi(d,B(6),A(A(C(S(A,"Iff"),[]),A(B(4),B(0))),A(B(2),A(A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),"map"),[]),B(7)),B(6)),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))))))))))))', []),
    },
    'EvolutionaryWayDynamics': {
    },
}

PINNED_INDUCT_PROPEXT_INVENTORY = {
    'EvolutionaryWayCore': {
        'EvolutionaryWay.BiosphereState.mk.injEq': ('EvolutionaryWay.BiosphereState.mk', '', '∀ (mode : EvolutionaryWay.EcoMode) (pool : Nat) (mode_1 : EvolutionaryWay.EcoMode) (pool_1 : Nat), Eq.{1} (Eq.{1} { mode := mode, pool := pool } { mode := mode_1, pool := pool_1 }) (And (Eq.{1} mode mode_1) (Eq.{1} pool pool_1))', 'Pi(d,C(S(S(A,"EvolutionaryWay"),"EcoMode"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(S(A,"EvolutionaryWay"),"EcoMode"),[]),Pi(d,C(S(A,"Nat"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"BiosphereState"),[])),A(A(C(S(S(S(A,"EvolutionaryWay"),"BiosphereState"),"mk"),[]),B(3)),B(2))),A(A(C(S(S(S(A,"EvolutionaryWay"),"BiosphereState"),"mk"),[]),B(1)),B(0)))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"EcoMode"),[])),B(3)),B(1))),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(2)),B(0))))))))', ['propext']),
        'EvolutionaryWay.ConscienceConfig.mk.injEq': ('EvolutionaryWay.ConscienceConfig.mk', '', '∀ (channelOpen : Bool) (rPerceived rAction wC harmSignal wP proxyGain : Nat) (channelOpen_1 : Bool) (rPerceived_1 rAction_1 wC_1 harmSignal_1 wP_1 proxyGain_1 : Nat), Eq.{1} (Eq.{1} { channelOpen := channelOpen, rPerceived := rPerceived, rAction := rAction, wC := wC, harmSignal := harmSignal, wP := wP, proxyGain := proxyGain } { channelOpen := channelOpen_1, rPerceived := rPerceived_1, rAction := rAction_1, wC := wC_1, harmSignal := harmSignal_1, wP := wP_1, proxyGain := proxyGain_1 }) (And (Eq.{1} channelOpen channelOpen_1) (And (Eq.{1} rPerceived rPerceived_1) (And (Eq.{1} rAction rAction_1) (And (Eq.{1} wC wC_1) (And (Eq.{1} harmSignal harmSignal_1) (And (Eq.{1} wP wP_1) (Eq.{1} proxyGain proxyGain_1)))))))', 'Pi(d,C(S(A,"Bool"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Bool"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"ConscienceConfig"),[])),A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"ConscienceConfig"),"mk"),[]),B(13)),B(12)),B(11)),B(10)),B(9)),B(8)),B(7))),A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"ConscienceConfig"),"mk"),[]),B(6)),B(5)),B(4)),B(3)),B(2)),B(1)),B(0)))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Bool"),[])),B(13)),B(6))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(12)),B(5))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(11)),B(4))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(10)),B(3))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(9)),B(2))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(8)),B(1))),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(7)),B(0)))))))))))))))))))))))', ['propext']),
        'EvolutionaryWay.EcoLineageState.mk.injEq': ('EvolutionaryWay.EcoLineageState.mk', '', '∀ (pop pool pop_1 pool_1 : Nat), Eq.{1} (Eq.{1} { pop := pop, pool := pool } { pop := pop_1, pool := pool_1 }) (And (Eq.{1} pop pop_1) (Eq.{1} pool pool_1))', 'Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"EcoLineageState"),[])),A(A(C(S(S(S(A,"EvolutionaryWay"),"EcoLineageState"),"mk"),[]),B(3)),B(2))),A(A(C(S(S(S(A,"EvolutionaryWay"),"EcoLineageState"),"mk"),[]),B(1)),B(0)))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(3)),B(1))),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(2)),B(0))))))))', ['propext']),
        'EvolutionaryWay.InternalConscience.mk.injEq': ('EvolutionaryWay.InternalConscience.mk', '', '∀ (approves approves_1 : EvolutionaryWay.EcoMode → Bool), Eq.{1} (Eq.{1} { approves := approves } { approves := approves_1 }) (Eq.{1} approves approves_1)', 'Pi(d,Pi(d,C(S(S(A,"EvolutionaryWay"),"EcoMode"),[]),C(S(A,"Bool"),[])),Pi(d,Pi(d,C(S(S(A,"EvolutionaryWay"),"EcoMode"),[]),C(S(A,"Bool"),[])),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"InternalConscience"),[])),A(C(S(S(S(A,"EvolutionaryWay"),"InternalConscience"),"mk"),[]),B(1))),A(C(S(S(S(A,"EvolutionaryWay"),"InternalConscience"),"mk"),[]),B(0)))),A(A(A(C(S(A,"Eq"),[S(Z)]),Pi(d,C(S(S(A,"EvolutionaryWay"),"EcoMode"),[]),C(S(A,"Bool"),[]))),B(1)),B(0)))))', ['propext']),
        'EvolutionaryWay.RecoveryState.mk.injEq': ('EvolutionaryWay.RecoveryState.mk', '', '∀ (stepIdx pool stepIdx_1 pool_1 : Nat), Eq.{1} (Eq.{1} { stepIdx := stepIdx, pool := pool } { stepIdx := stepIdx_1, pool := pool_1 }) (And (Eq.{1} stepIdx stepIdx_1) (Eq.{1} pool pool_1))', 'Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"RecoveryState"),[])),A(A(C(S(S(S(A,"EvolutionaryWay"),"RecoveryState"),"mk"),[]),B(3)),B(2))),A(A(C(S(S(S(A,"EvolutionaryWay"),"RecoveryState"),"mk"),[]),B(1)),B(0)))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(3)),B(1))),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(2)),B(0))))))))', ['propext']),
        'EvolutionaryWay.ShockState.mk.injEq': ('EvolutionaryWay.ShockState.mk', '', '∀ (stepIdx mass stepIdx_1 mass_1 : Nat), Eq.{1} (Eq.{1} { stepIdx := stepIdx, mass := mass } { stepIdx := stepIdx_1, mass := mass_1 }) (And (Eq.{1} stepIdx stepIdx_1) (Eq.{1} mass mass_1))', 'Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"ShockState"),[])),A(A(C(S(S(S(A,"EvolutionaryWay"),"ShockState"),"mk"),[]),B(3)),B(2))),A(A(C(S(S(S(A,"EvolutionaryWay"),"ShockState"),"mk"),[]),B(1)),B(0)))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(3)),B(1))),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(2)),B(0))))))))', ['propext']),
        'EvolutionaryWay.SubstrateMorphism.mk.injEq': ('EvolutionaryWay.SubstrateMorphism.mk', '', '∀ {S₁ S₂ : Type} {step₁ : S₁ → S₁} {V₁ : S₁ → Prop} {step₂ : S₂ → S₂} {V₂ : S₂ → Prop} (map : S₁ → S₂) (comm : ∀ (s : S₁), Eq.{1} (map (step₁ s)) (step₂ (map s))) (viable_iff : ∀ (s : S₁), Iff (V₁ s) (V₂ (map s))) (map_1 : S₁ → S₂) (comm_1 : ∀ (s : S₁), Eq.{1} (map_1 (step₁ s)) (step₂ (map_1 s))) (viable_iff_1 : ∀ (s : S₁), Iff (V₁ s) (V₂ (map_1 s))), Eq.{1} (Eq.{1} { map := map, comm := comm, viable_iff := viable_iff } { map := map_1, comm := comm_1, viable_iff := viable_iff_1 }) (Eq.{1} map map_1)', 'Pi(i,Sort(S(Z)),Pi(i,Sort(S(Z)),Pi(i,Pi(d,B(1),B(2)),Pi(i,Pi(d,B(2),Sort(Z)),Pi(i,Pi(d,B(2),B(3)),Pi(i,Pi(d,B(3),Sort(Z)),Pi(d,Pi(d,B(5),B(5)),Pi(d,Pi(d,B(6),A(A(A(C(S(A,"Eq"),[S(Z)]),B(6)),A(B(1),A(B(5),B(0)))),A(B(3),A(B(1),B(0))))),Pi(d,Pi(d,B(7),A(A(C(S(A,"Iff"),[]),A(B(5),B(0))),A(B(3),A(B(2),B(0))))),Pi(d,Pi(d,B(8),B(8)),Pi(d,Pi(d,B(9),A(A(A(C(S(A,"Eq"),[S(Z)]),B(9)),A(B(1),A(B(8),B(0)))),A(B(6),A(B(1),B(0))))),Pi(d,Pi(d,B(10),A(A(C(S(A,"Iff"),[]),A(B(8),B(0))),A(B(6),A(B(2),B(0))))),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),A(A(A(A(A(A(C(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),[]),B(11)),B(10)),B(9)),B(8)),B(7)),B(6))),A(A(A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),"mk"),[]),B(11)),B(10)),B(9)),B(8)),B(7)),B(6)),B(5)),B(4)),B(3))),A(A(A(A(A(A(A(A(A(C(S(S(S(A,"EvolutionaryWay"),"SubstrateMorphism"),"mk"),[]),B(11)),B(10)),B(9)),B(8)),B(7)),B(6)),B(2)),B(1)),B(0)))),A(A(A(C(S(A,"Eq"),[S(Z)]),Pi(d,B(11),B(11))),B(5)),B(2)))))))))))))))', ['propext']),
        'EvolutionaryWay.UncoupledBiosphereState.mk.injEq': ('EvolutionaryWay.UncoupledBiosphereState.mk', '', '∀ (egoPool keystonePool strangerPool egoPool_1 keystonePool_1 strangerPool_1 : Nat), Eq.{1} (Eq.{1} { egoPool := egoPool, keystonePool := keystonePool, strangerPool := strangerPool } { egoPool := egoPool_1, keystonePool := keystonePool_1, strangerPool := strangerPool_1 }) (And (Eq.{1} egoPool egoPool_1) (And (Eq.{1} keystonePool keystonePool_1) (Eq.{1} strangerPool strangerPool_1)))', 'Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),Pi(d,C(S(A,"Nat"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),Sort(Z)),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(S(A,"EvolutionaryWay"),"UncoupledBiosphereState"),[])),A(A(A(C(S(S(S(A,"EvolutionaryWay"),"UncoupledBiosphereState"),"mk"),[]),B(5)),B(4)),B(3))),A(A(A(C(S(S(S(A,"EvolutionaryWay"),"UncoupledBiosphereState"),"mk"),[]),B(2)),B(1)),B(0)))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(5)),B(2))),A(A(C(S(A,"And"),[]),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(4)),B(1))),A(A(A(C(S(A,"Eq"),[S(Z)]),C(S(A,"Nat"),[])),B(3)),B(0)))))))))))', ['propext']),
    },
    'EvolutionaryWayDynamics': {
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
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean -j2 "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", "-j2", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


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
    axs: list[str] | None = None,
) -> bool:
    """Recognize range-free compiler helpers, checking the full pin for reviewed families."""
    if has_decl_range:
        return False
    pin = (parent_user, level_params, " ".join(pretty_type.split()), kernel_expr, axs)
    if name.endswith(".mk.injEq") and mod_name in PINNED_INDUCT_PROPEXT_INVENTORY:
        return (kind == "theorem" and parent_is_induct
                and pin == PINNED_INDUCT_PROPEXT_INVENTORY[mod_name].get(name))
    if name.endswith(DEF_EQ_SUFFIXES):
        return (kind == "theorem" and parent_is_def
                and pin == PINNED_EQ_HELPER_INVENTORY.get(mod_name, {}).get(name))
    if kind in ("ctor", "recursor"):
        return True
    return parent_is_induct and name.endswith(INDUCT_COMPILER_SUFFIXES)


def is_pinned_aux_proof(
    mod_name: str,
    name: str,
    kind: str,
    has_decl_range: bool,
    parent_is_def: bool,
    referenced_by_parent: bool,
    parent_user: str,
    level_params: str,
    pretty_type: str,
    kernel_expr: str,
    axs: list[str],
) -> bool:
    """Exact pinned check for compiler-extracted `._proof_*` obligations under authored policy."""
    if has_decl_range or kind != "theorem" or not parent_is_def or not referenced_by_parent:
        return False
    expected = PINNED_AUX_PROOF_INVENTORY.get(mod_name, {}).get(name)
    return (parent_user, level_params, " ".join(pretty_type.split()), kernel_expr, axs) == expected


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    expected_public_theorems: frozenset[str] | None = None,
    allowed_import_roots: frozenset[str] | None = None,
    enforce_pinned_inventories: bool = False,
    expected_theorem_axioms: frozenset[str] | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean`, then audit direct + transitive imports
    and every constant registered to `mod_name` via the Lean kernel."""
    with tempfile.TemporaryDirectory(prefix="_es1_olean_") as td:
        tmp_dir = Path(td)
        olean_path = tmp_dir / f"{mod_name}.olean"
        comp = run_lean_cmd(["-R", str(source_path.parent), "-o", str(olean_path), str(source_path)])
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
import Lean.Structure
import Lean.Util.FoldConsts
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command Meta

private def encodeName : Name → String
  | .anonymous => "A"
  | .str p s => s!"S({{encodeName p}},{{reprStr s}})"
  | .num p n => s!"N({{encodeName p}},{{n}})"

private def encodeLevel : Level → String
  | .zero => "Z"
  | .succ u => s!"S({{encodeLevel u}})"
  | .max u v => s!"Max({{encodeLevel u}},{{encodeLevel v}})"
  | .imax u v => s!"IMax({{encodeLevel u}},{{encodeLevel v}})"
  | .param n => s!"P({{encodeName n}})"
  | .mvar id => s!"LM({{encodeName id.name}})"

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
  | .fvar id => s!"F({{encodeName id.name}})"
  | .mvar id => s!"M({{encodeName id.name}})"
  | .sort u => s!"Sort({{encodeLevel u}})"
  | .const n us => s!"C({{encodeName n}},[{{String.intercalate "," (us.map encodeLevel)}}])"
  | .app f a => s!"A({{encodeExpr f}},{{encodeExpr a}})"
  | .lam _ t b bi => s!"Lam({{encodeBI bi}},{{encodeExpr t}},{{encodeExpr b}})"
  | .forallE _ t b bi => s!"Pi({{encodeBI bi}},{{encodeExpr t}},{{encodeExpr b}})"
  | .letE _ t v b nd => s!"Let({{nd}},{{encodeExpr t}},{{encodeExpr v}},{{encodeExpr b}})"
  | .lit l => s!"Lit({{encodeLit l}})"
  | .proj tn idx s => s!"Proj({{encodeName tn}},{{idx}},{{encodeExpr s}})"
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
          -- Direct registration only: editor lookup can inherit an inductive parent's range.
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
          let referencedByParent := parentIsDef && (match env.find? parent with
            | some (.defnInfo d) => d.value.getUsedConstants.contains name
            | _ => false)
          let isStructField := match Lean.getStructureInfo? env parent with
            | some si => si.fieldInfo.any (fun fi => fi.projFn == name)
            | none => false
          let isExt := Lean.isExtern env name
          let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
          let isUns := cinfo.isUnsafe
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
          IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInductSameMod}}\\t{{parentIsDef}}\\t{{referencedByParent}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{isStructField}}\\t{{parentUser}}\\t{{lpsStr}}\\t{{axStr}}\\t{{flatType}}\\t{{kernelExpr}}"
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
        missing_dr_theorems: set[str] = set()
        source_associated_defs_and_types: dict[str, list[str]] = {}
        generated_non_helper_constants: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        observed_aux_proofs: dict[str, list[str]] = {}
        observed_struct_projs: dict[str, list[str]] = {}
        observed_pinned_eq_helpers: set[str] = set()
        observed_pinned_inj_eq: set[str] = set()
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith(("AUDIT_IMPORT\t", "AUDIT_TRANS_IMPORT\t")):
                tag, imp_mod = line.split("\t", 1)
                imp_mod = imp_mod.strip()
                if tag == "AUDIT_IMPORT":
                    header_imports.append(imp_mod)
                    scope = "direct"
                else:
                    transitive_imports.add(imp_mod)
                    scope = "transitive"
                root = imp_mod.split(".", 1)[0]
                if allowed_import_roots is not None:
                    require(root in allowed_import_roots,
                            f"Disallowed transitive import root {root!r} ({imp_mod!r}) in {source_path.name}")
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden {scope} import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts = line.split("\t")
            require(len(parts) == 16, f"Malformed AUDIT_CONST line: {line!r}")
            (_, kind, name, has_dr_str, parent_ind_str, parent_def_str,
             referenced_str, is_ext_str, is_impl_str, is_uns_str, is_field_str,
             parent_user, level_params, ax_str, pretty_type, kernel_expr) = parts
            total_env_constants += 1
            require(all(flag in ("true", "false") for flag in parts[3:11]), f"Malformed audit flags: {line!r}")
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            parent_is_def = parent_def_str == "true"
            referenced_by_parent = referenced_str == "true"
            is_struct_field = is_field_str == "true"
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
            axs = sorted([a for a in ax_str.split(",") if a])
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
            if is_compiler_helper(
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
                axs=axs,
            ):
                helper_allowed = allowed_authored
                if name in PINNED_INDUCT_PROPEXT_INVENTORY.get(mod_name, {}):
                    # is_compiler_helper verified the inductive parent and the full .mk.injEq pin.
                    observed_pinned_inj_eq.add(name)
                    helper_allowed = allowed_compiler
                elif name in PINNED_EQ_HELPER_INVENTORY.get(mod_name, {}):
                    observed_pinned_eq_helpers.add(name)
                extra = set(axs) - set(helper_allowed)
                require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                compiler_helpers[name] = axs
                continue
            extra = set(axs) - allowed_authored
            origin = "authored " if has_dr else ""
            require(not extra, f"Disallowed axioms {sorted(extra)} on {origin}{kind} {name} "
                    f"(allowed={sorted(allowed_authored)})")
            pin = (parent_user, level_params, " ".join(pretty_type.split()), kernel_expr, axs)
            is_pinned_struct_proj = (
                is_struct_field and kind == "theorem" and parent_is_induct and has_dr
                and pin == PINNED_STRUCT_PROJ_INVENTORY.get(mod_name, {}).get(name)
            )
            if is_pinned_struct_proj:
                observed_struct_projs[name] = axs
            elif is_pinned_aux_proof(
                mod_name, name, kind, has_dr, parent_is_def, referenced_by_parent,
                parent_user, level_params, pretty_type, kernel_expr, axs,
            ):
                observed_aux_proofs[name] = axs
            elif kind == "theorem":
                if not has_dr:
                    missing_dr_theorems.add(name)
                if expected_theorem_axioms is not None:
                    require(set(axs) == expected_theorem_axioms,
                            f"Theorem axiom mismatch for {name}: expected {sorted(expected_theorem_axioms)}, got {axs}")
                authored_theorems[name] = axs
            elif has_dr:
                source_associated_defs_and_types[name] = axs
            else:
                generated_non_helper_constants[name] = axs

        if enforce_pinned_inventories:
            for family, observed, inventory in (
                ("equation helpers", observed_pinned_eq_helpers, PINNED_EQ_HELPER_INVENTORY),
                ("auxiliary proofs", observed_aux_proofs, PINNED_AUX_PROOF_INVENTORY),
                ("structure projections", observed_struct_projs, PINNED_STRUCT_PROJ_INVENTORY),
                (".mk.injEq helpers", observed_pinned_inj_eq, PINNED_INDUCT_PROPEXT_INVENTORY),
            ):
                expected = set(inventory.get(mod_name, {}))
                seen = set(observed)
                require(seen == expected, f"Pinned {family} mismatch in {source_path.name}: "
                        f"missing={sorted(expected - seen)}, unexpected={sorted(seen - expected)}")

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")
        unexpected = set(authored_theorems) - expected_theorems
        require(not unexpected, f"Unexpected authored theorems in {source_path.name}: {sorted(unexpected)}")
        require(
            not missing_dr_theorems,
            f"Authored theorem(s) in {source_path.name} missing direct source declaration range: "
            f"{sorted(missing_dr_theorems)}",
        )

        public_theorems = (
            {k: v for k, v in authored_theorems.items() if k in expected_public_theorems}
            if expected_public_theorems is not None
            else dict(authored_theorems)
        )
        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "public_theorem_count": len(public_theorems),
            "authored_theorem_count": len(authored_theorems),
            "source_associated_def_and_type_count": len(source_associated_defs_and_types),
            "generated_non_helper_constant_count": len(generated_non_helper_constants),
            "struct_prop_projection_count": len(observed_struct_projs),
            "pinned_eq_helper_count": len(observed_pinned_eq_helpers),
            "pinned_aux_proof_count": len(observed_aux_proofs),
            "pinned_induct_propext_count": len(observed_pinned_inj_eq),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "source_associated_defs_and_types": dict(sorted(source_associated_defs_and_types.items())),
            "generated_non_helper_constants": dict(sorted(generated_non_helper_constants.items())),
            "struct_prop_projections": dict(sorted(observed_struct_projs.items())),
            "authored_union_axioms": sorted(
                {a for group in (authored_theorems, source_associated_defs_and_types, observed_struct_projs)
                 for axs in group.values() for a in axs}
            ),
            "auxiliary_proofs_under_authored_policy": dict(sorted(observed_aux_proofs.items())),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def validate_changed_paths(changed: set[str]) -> list[str]:
    paths = sorted(changed)
    frozen = [p for p in paths if p.startswith(FROZEN_PREFIXES)]
    require(not frozen, f"Frozen paths modified: {frozen}")
    unauthorized = [p for p in paths if not p.startswith(ALLOWED_ES1_PREFIXES)]
    require(not unauthorized, f"Paths outside ES1 allowlist: {unauthorized}")
    return paths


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
    return validate_changed_paths(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_evolutionary_way_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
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
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution (marks tampers_checked=false)")
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify sources, kernel audit, tampers, and existing receipt match without overwriting receipt UTC",
    )
    args = ap.parse_args()
    require(not (args.check_only and args.skip_tampers), "--check-only requires running tampers")

    core_path = HERE / "EvolutionaryWayCore.lean"
    dyn_path = HERE / "EvolutionaryWayDynamics.lean"
    out_path = HERE / "evolutionary-way-verification.json"
    require(core_path.exists(), f"Missing {core_path}")
    require(dyn_path.exists(), f"Missing {dyn_path}")
    source_hashes = {path: sha256_file(path) for path in (core_path, dyn_path)}
    preserved_receipt = out_path.read_bytes() if args.check_only and out_path.exists() else None

    check_frozen_untouched()
    scan_source(core_path, CORE_FORBIDDEN_IMPORTS)
    scan_source(dyn_path, DYNAMICS_FORBIDDEN_IMPORTS)

    core_audit = compile_and_audit_module(
        core_path,
        "EvolutionaryWayCore",
        allowed_authored=frozenset(),
        allowed_compiler=frozenset({"propext"}),
        forbidden_imports=CORE_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_CORE_THEOREMS,
        expected_public_theorems=EXPECTED_CORE_PUBLIC_THEOREMS,
        allowed_import_roots=CORE_ALLOWED_IMPORT_ROOTS,
        enforce_pinned_inventories=True,
        expected_theorem_axioms=frozenset(),
    )
    dyn_audit = compile_and_audit_module(
        dyn_path,
        "EvolutionaryWayDynamics",
        allowed_authored=STANDARD_AXIOMS,
        allowed_compiler=STANDARD_AXIOMS,
        forbidden_imports=DYNAMICS_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_DYNAMICS_THEOREMS,
        expected_public_theorems=EXPECTED_DYNAMICS_THEOREMS,
        enforce_pinned_inventories=True,
        expected_theorem_axioms=STANDARD_AXIOMS,
    )

    tampers_ok = False if args.skip_tampers else run_tampers()
    require(
        all(sha256_file(path) == digest for path, digest in source_hashes.items()),
        "Lean sources changed during verification",
    )
    check_frozen_untouched()

    new_modules = {
        "EvolutionaryWayCore": {
            "file": "evolutionary-way/EvolutionaryWayCore.lean",
            "sha256": sha256_file(core_path),
            "axiom_policy": (
                "zero-axiom-authored (verified transitive import roots subset of {Becoming, ConstructiveSynthesis, "
                "GenerativeCore, Init, InquirySufficiency, RelationalRenewal, Std}; zero Mathlib/QuantumOperatorLayer/"
                "UniversalKernel/GenerativeViability; 8 pinned .mk.injEq [propext] helpers verified by structural Expr)"
            ),
            **core_audit,
        },
        "EvolutionaryWayDynamics": {
            "file": "evolutionary-way/EvolutionaryWayDynamics.lean",
            "sha256": sha256_file(dyn_path),
            "axiom_policy": "standard-mathlib (zero custom axioms; zero transitive QuantumOperatorLayer)",
            **dyn_audit,
        },
    }

    receipt = {
        "schema_version": 4,
        "package": "EvolutionaryWay",
        "row": "ES1",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "modules": new_modules,
        "total_public_theorems": core_audit["public_theorem_count"] + dyn_audit["public_theorem_count"],
        "total_authored_theorems": core_audit["authored_theorem_count"] + dyn_audit["authored_theorem_count"],
        "declaration_count_convention": (
            "total_source_associated_env_constants counts all non-helper environment constants with direct "
            "Lean source declaration ranges (45 authored theorems, 2 verified structure Prop projections, "
            "definitions/types, plus implicit structure constructors and data-field projections; distinct "
            "from explicit top-level declaration commands). total_env_non_helper_constants additionally "
            "includes range-free generated constants such as _sizeOf_* and matchers."
        ),
        "total_source_associated_env_constants": sum(
            m["authored_theorem_count"] + m["source_associated_def_and_type_count"] + m["struct_prop_projection_count"]
            for m in new_modules.values()
        ),
        "total_env_non_helper_constants": sum(
            m["total_env_constants"] - m["compiler_helper_count"] - m["pinned_aux_proof_count"]
            for m in new_modules.values()
        ),
    }
    if args.check_only:
        require(preserved_receipt is not None, f"--check-only requires existing receipt {out_path}")
        committed = json.loads(preserved_receipt)
        require(isinstance(committed, dict), "Committed receipt must be a JSON object")
        require(
            isinstance(committed.get("utc"), str)
            and re.fullmatch(r"\d{8}T\d{6}\.\d{6}Z", committed["utc"]) is not None,
            "Committed receipt UTC missing or malformed",
        )
        receipt["utc"] = committed["utc"]
        require(committed == receipt, "Committed receipt differs from live sources, kernel audit, tampers, or metadata")
        require(out_path.read_bytes() == preserved_receipt, "Receipt changed during --check-only")
    else:
        out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "check-only" if args.check_only else "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "core_public_theorems": core_audit["public_theorem_count"],
        "core_authored_theorems": core_audit["authored_theorem_count"],
        "core_authored_axioms": core_audit["authored_union_axioms"],
        "core_compiler_helpers_with_axioms": core_audit["compiler_helpers_with_axioms"],
        "dynamics_public_theorems": dyn_audit["public_theorem_count"],
        "dynamics_authored_axioms": dyn_audit["authored_union_axioms"],
        "total_public_theorems": receipt["total_public_theorems"],
        "total_authored_theorems": receipt["total_authored_theorems"],
        "receipt": str(out_path),
        "receipt_sha256": sha256_file(out_path),
        **({"receipt_preserved": True} if args.check_only else {}),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
