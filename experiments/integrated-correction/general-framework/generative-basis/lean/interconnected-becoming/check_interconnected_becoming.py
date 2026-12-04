#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `InterconnectedBecomingCore.lean` (L1, 0-axiom)
and `InterconnectedBecomingPhaseTransitions.lean` (L2, standard Mathlib).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (no `sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`,
   `run_elab`, `run_cmd`, `addDecl`, `addAndCompile`, `macro_rules`, `macro`, `elab_rules`,
   `elab`, `syntax`, `notation`, `app_unexpander`, `app_delab`).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` with `-DwarningAsError=true`
   (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   **transitive** `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`QuantumOperatorLayer`/
   `UniversalKernel` anywhere in Core's transitive import closure!), `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and strict non-source-ranged inductive-parent /
   independently reviewed pinned equation-helper inventory matching `(mod_name, name, parent_user,
   level_params, readable_pretty_type, structural_kernel_expr_encoding)` where `encodeExpr` walks
   `ti.type : Lean.Expr` directly (alpha-canonical over de Bruijn indices `B(i)`, retaining every
   application argument including implicit typeclass instances, fully qualified constant names,
   binder info, projections, literals, `letE` nonDep flags, universe levels, and `.mdata` wrappers
   while omitting metadata payloads; never relying on `Meta.getEqnsFor?`/`getUnfoldEqnFor?` or
   pretty-printed text alone, never granting helper allowance to any source-ranged declaration,
   enforcing bidirectional completeness `observed_pinned_eq_helpers == PINNED_EQ_HELPER_INVENTORY[mod]`,
   and restricting Core's `[propext]` helper allowance strictly to `parent_is_induct` + `.mk.injEq`).
5. Frozen-path integrity check against `main` (NUL-delimited paths, including renames).
6. Execution of `test_interconnected_becoming_tampers.py` under `-O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against the committed receipt WITHOUT overwriting
   `utc` (keeping `receipt_sha256` intact across reproduction runs).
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
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
PHASE_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer",)
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/",
    "papers/CATALOG.json",
    "papers/README.md",
    "_process/architecture/FOUNDATION-FREEZE-v1.json",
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

EXPECTED_CORE_THEOREMS = frozenset({
    "InterconnectedBecoming.alternatingEnv_double",
    "InterconnectedBecoming.alternatingEnv_double_succ",
    "InterconnectedBecoming.causal_dependence_three_way_exhaustive_partition",
    "InterconnectedBecoming.cognitive_boundary_covers_feeders_and_refutes_blindspot",
    "InterconnectedBecoming.collapse_never_living_dance",
    "InterconnectedBecoming.collapse_stasis_dance_three_way_separation",
    "InterconnectedBecoming.coupled_cooperation_preserves_joint_viability_and_open_future",
    "InterconnectedBecoming.coupled_extractive_destroys_own_viability_and_open_future",
    "InterconnectedBecoming.decoupled_extractive_firewall_witness",
    "InterconnectedBecoming.det_orbit_add",
    "InterconnectedBecoming.det_orbit_shift",
    "InterconnectedBecoming.diverse_dance_survives_arbitrary_env_shifts",
    "InterconnectedBecoming.exact_seat_of_shengsheng_boundary_invariance",
    "InterconnectedBecoming.frozen_monoculture_fails_dance_and_crashes_on_shift",
    "InterconnectedBecoming.interconnected_becoming_complete_picture_master_theorem",
    "InterconnectedBecoming.local_tom_vs_causal_interdependence_duality",
    "InterconnectedBecoming.natMin_le_right",
    "InterconnectedBecoming.non_self_boundary_relativity_and_whole_collapse",
    "InterconnectedBecoming.reach_det_iff_orbit",
    "InterconnectedBecoming.reexam_costless_envy_sabotage_backfires_under_interdependence",
    "InterconnectedBecoming.reexam_joy_static_sufficiency_vs_generative_dance",
    "InterconnectedBecoming.reexam_nonself_preserves_dancer_vs_unbounded_transfer_collapse",
    "InterconnectedBecoming.reexam_closed_channel_severs_dance_synchronization",
    "InterconnectedBecoming.regime3_uncoupled_and_retired_feeder_limit",
    "InterconnectedBecoming.regime4_finite_uncoupling_never_certifies_irrelevance",
    "InterconnectedBecoming.stasis_never_living_dance",
    "InterconnectedBecoming.sub_natMin_eq_sub",
    "InterconnectedBecoming.widening_boundary_meets_unrestricted_on_connected_whole",
})

EXPECTED_PHASE_THEOREMS = frozenset({
    "InterconnectedBecomingDynamics.continuous_downstream_firewall_not_entails",
    "InterconnectedBecomingDynamics.coupledRealOrbit_ego_upper_bound",
    "InterconnectedBecomingDynamics.coupledRealOrbit_partner_closed_form",
    "InterconnectedBecomingDynamics.coupled_extraction_initial_gain_then_delayed_ego_collapse",
    "InterconnectedBecomingDynamics.coupled_extraction_vs_cooperation_dichotomy",
    "InterconnectedBecomingDynamics.diverse_dance_closed_form_and_headroom",
    "InterconnectedBecomingDynamics.horizon_discount_phase_boundary_iff",
    "InterconnectedBecomingDynamics.interconnected_becoming_phase_transitions_master_synthesis",
    "InterconnectedBecomingDynamics.monoculture_cycle_closed_form_and_collapse",
    "InterconnectedBecomingDynamics.monoculture_vs_diverse_dance_phase_transition",
})

# Independently reviewed exact equation-helper inventory for the two frozen modules:
#   mod_name -> {full_const_name: (parent_user_name, level_params_csv, readable_pretty_type, kernel_expr_encoding)}
PINNED_EQ_HELPER_INVENTORY: dict[str, dict[str, tuple[str, str, str, str]]] = {
    "InterconnectedBecomingCore": {},
    "InterconnectedBecomingPhaseTransitions": {
        "InterconnectedBecomingDynamics.contDownstreamOrbit.eq_1": (
            "InterconnectedBecomingDynamics.contDownstreamOrbit",
            "",
            "∀ (g_hi u_div d_down r₀ rDown₀ : Real), Eq.{1} (InterconnectedBecomingDynamics.contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ 0) (Prod.mk.{0, 0} (Prod.mk.{0, 0} r₀ false) rDown₀)",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[]))),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamOrbit",[]),B(4)),B(3)),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),A(A(A(A(C("Prod.mk",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Bool",[])),B(1)),C("Bool.false",[]))),B(0))))))))',
        ),
        "InterconnectedBecomingDynamics.contDownstreamOrbit.eq_2": (
            "InterconnectedBecomingDynamics.contDownstreamOrbit",
            "",
            "∀ (g_hi u_div d_down r₀ rDown₀ : Real) (t : Nat), Eq.{1} (InterconnectedBecomingDynamics.contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ (Nat.succ t)) (InterconnectedBecomingDynamics.contDownstreamStep g_hi u_div d_down (InterconnectedBecomingDynamics.contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[]))),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamStep",[]),B(5)),B(4)),B(3)),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))))))))))',
        ),
        "InterconnectedBecomingDynamics.contDownstreamOrbit.eq_def": (
            "InterconnectedBecomingDynamics.contDownstreamOrbit",
            "",
            "∀ (g_hi u_div d_down r₀ rDown₀ : Real) (x : Nat), Eq.{1} (InterconnectedBecomingDynamics.contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ x) (InterconnectedBecomingDynamics.coupledRealOrbit.match_1.{1} (fun x => Prod.{0, 0} (Prod.{0, 0} Real Bool) Real) x (fun _ => Prod.mk.{0, 0} (Prod.mk.{0, 0} r₀ false) rDown₀) fun t => InterconnectedBecomingDynamics.contDownstreamStep g_hi u_div d_down (InterconnectedBecomingDynamics.contDownstreamOrbit g_hi u_div d_down r₀ rDown₀ t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[]))),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit.match_1",[S(Z)]),Lam(d,C("Nat",[]),A(A(C("Prod",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])))),B(0)),Lam(d,C("Unit",[]),A(A(A(A(C("Prod.mk",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Bool",[])),B(3)),C("Bool.false",[]))),B(2)))),Lam(d,C("Nat",[]),A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamStep",[]),B(6)),B(5)),B(4)),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamOrbit",[]),B(6)),B(5)),B(4)),B(3)),B(2)),B(0))))))))))))',
        ),
        "InterconnectedBecomingDynamics.contDownstreamStep.eq_1": (
            "InterconnectedBecomingDynamics.contDownstreamStep",
            "",
            "∀ (g_hi u_div d_down : Real) (s : Prod.{0, 0} (Prod.{0, 0} Real Bool) Real), Eq.{1} (InterconnectedBecomingDynamics.contDownstreamStep g_hi u_div d_down s) (Prod.mk.{0, 0} (InterconnectedBecomingDynamics.diverseDanceStep g_hi u_div s.1) (HSub.hSub.{0, 0, 0} s.2 d_down))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,A(A(C("Prod",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[]))),A(A(A(A(C("InterconnectedBecomingDynamics.contDownstreamStep",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("Prod.mk",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])),A(A(A(C("InterconnectedBecomingDynamics.diverseDanceStep",[]),B(3)),B(2)),A(A(A(C("Prod.fst",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])),B(0)))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("Prod.snd",[Z,Z]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),C("Real",[])),B(0))),B(1))))))))',
        ),
        "InterconnectedBecomingDynamics.coupledRealOrbit.eq_1": (
            "InterconnectedBecomingDynamics.coupledRealOrbit",
            "",
            "∀ (floor upkeep extract r₀A r₀B : Real), Eq.{1} (InterconnectedBecomingDynamics.coupledRealOrbit floor upkeep extract r₀A r₀B 0) (Prod.mk.{0, 0} r₀A r₀B)",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[]))),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit",[]),B(4)),B(3)),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Real",[])),B(1)),B(0))))))))',
        ),
        "InterconnectedBecomingDynamics.coupledRealOrbit.eq_2": (
            "InterconnectedBecomingDynamics.coupledRealOrbit",
            "",
            "∀ (floor upkeep extract r₀A r₀B : Real) (t : Nat), Eq.{1} (InterconnectedBecomingDynamics.coupledRealOrbit floor upkeep extract r₀A r₀B (Nat.succ t)) (InterconnectedBecomingDynamics.coupledRealStep floor upkeep extract (InterconnectedBecomingDynamics.coupledRealOrbit floor upkeep extract r₀A r₀B t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[]))),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealStep",[]),B(5)),B(4)),B(3)),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))))))))))',
        ),
        "InterconnectedBecomingDynamics.coupledRealOrbit.eq_def": (
            "InterconnectedBecomingDynamics.coupledRealOrbit",
            "",
            "∀ (floor upkeep extract r₀A r₀B : Real) (x : Nat), Eq.{1} (InterconnectedBecomingDynamics.coupledRealOrbit floor upkeep extract r₀A r₀B x) (InterconnectedBecomingDynamics.coupledRealOrbit.match_1.{1} (fun x => Prod.{0, 0} Real Real) x (fun _ => Prod.mk.{0, 0} r₀A r₀B) fun t => InterconnectedBecomingDynamics.coupledRealStep floor upkeep extract (InterconnectedBecomingDynamics.coupledRealOrbit floor upkeep extract r₀A r₀B t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[]))),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit.match_1",[S(Z)]),Lam(d,C("Nat",[]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[])))),B(0)),Lam(d,C("Unit",[]),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Real",[])),B(3)),B(2)))),Lam(d,C("Nat",[]),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealStep",[]),B(6)),B(5)),B(4)),A(A(A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit",[]),B(6)),B(5)),B(4)),B(3)),B(2)),B(0))))))))))))',
        ),
        "InterconnectedBecomingDynamics.coupledRealStep.eq_1": (
            "InterconnectedBecomingDynamics.coupledRealStep",
            "",
            "∀ (floor upkeep extract : Real) (s : Prod.{0, 0} Real Real), Eq.{1} (InterconnectedBecomingDynamics.coupledRealStep floor upkeep extract s) (ite.{1} (LE.le.{0} floor s.2) (Prod.mk.{0, 0} (HAdd.hAdd.{0, 0, 0} s.1 extract) (HSub.hSub.{0, 0, 0} s.2 extract)) (Prod.mk.{0, 0} (HSub.hSub.{0, 0, 0} s.1 upkeep) (HSub.hSub.{0, 0, 0} s.2 extract)))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[])),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[]))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealStep",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(A(A(C("ite",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Real",[]))),A(A(A(A(C("LE.le",[Z]),C("Real",[])),C("Real.instLE",[])),B(3)),A(A(A(C("Prod.snd",[Z,Z]),C("Real",[])),C("Real",[])),B(0)))),A(A(C("Real.decidableLE",[]),B(3)),A(A(A(C("Prod.snd",[Z,Z]),C("Real",[])),C("Real",[])),B(0)))),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Real",[])),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(C("Prod.fst",[Z,Z]),C("Real",[])),C("Real",[])),B(0))),B(1))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("Prod.snd",[Z,Z]),C("Real",[])),C("Real",[])),B(0))),B(1)))),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Real",[])),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("Prod.fst",[Z,Z]),C("Real",[])),C("Real",[])),B(0))),B(2))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("Prod.snd",[Z,Z]),C("Real",[])),C("Real",[])),B(0))),B(1)))))))))',
        ),
        "InterconnectedBecomingDynamics.diverseDanceOrbit.eq_1": (
            "InterconnectedBecomingDynamics.diverseDanceOrbit",
            "",
            "∀ (g_hi u_div r₀ : Real), Eq.{1} (InterconnectedBecomingDynamics.diverseDanceOrbit g_hi u_div r₀ 0) (Prod.mk.{0, 0} r₀ false)",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),A(A(A(A(C("InterconnectedBecomingDynamics.diverseDanceOrbit",[]),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Bool",[])),B(0)),C("Bool.false",[]))))))',
        ),
        "InterconnectedBecomingDynamics.diverseDanceOrbit.eq_2": (
            "InterconnectedBecomingDynamics.diverseDanceOrbit",
            "",
            "∀ (g_hi u_div r₀ : Real) (t : Nat), Eq.{1} (InterconnectedBecomingDynamics.diverseDanceOrbit g_hi u_div r₀ (Nat.succ t)) (InterconnectedBecomingDynamics.diverseDanceStep g_hi u_div (InterconnectedBecomingDynamics.diverseDanceOrbit g_hi u_div r₀ t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),A(A(A(A(C("InterconnectedBecomingDynamics.diverseDanceOrbit",[]),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(C("InterconnectedBecomingDynamics.diverseDanceStep",[]),B(3)),B(2)),A(A(A(A(C("InterconnectedBecomingDynamics.diverseDanceOrbit",[]),B(3)),B(2)),B(1)),B(0))))))))',
        ),
        "InterconnectedBecomingDynamics.diverseDanceOrbit.eq_def": (
            "InterconnectedBecomingDynamics.diverseDanceOrbit",
            "",
            "∀ (g_hi u_div r₀ : Real) (x : Nat), Eq.{1} (InterconnectedBecomingDynamics.diverseDanceOrbit g_hi u_div r₀ x) (InterconnectedBecomingDynamics.coupledRealOrbit.match_1.{1} (fun x => Prod.{0, 0} Real Bool) x (fun _ => Prod.mk.{0, 0} r₀ false) fun t => InterconnectedBecomingDynamics.diverseDanceStep g_hi u_div (InterconnectedBecomingDynamics.diverseDanceOrbit g_hi u_div r₀ t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),A(A(A(A(C("InterconnectedBecomingDynamics.diverseDanceOrbit",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit.match_1",[S(Z)]),Lam(d,C("Nat",[]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[])))),B(0)),Lam(d,C("Unit",[]),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Bool",[])),B(2)),C("Bool.false",[])))),Lam(d,C("Nat",[]),A(A(A(C("InterconnectedBecomingDynamics.diverseDanceStep",[]),B(4)),B(3)),A(A(A(A(C("InterconnectedBecomingDynamics.diverseDanceOrbit",[]),B(4)),B(3)),B(2)),B(0))))))))))',
        ),
        "InterconnectedBecomingDynamics.diverseDanceStep.eq_1": (
            "InterconnectedBecomingDynamics.diverseDanceStep",
            "",
            "∀ (g_hi u_div : Real) (s : Prod.{0, 0} Real Bool), Eq.{1} (InterconnectedBecomingDynamics.diverseDanceStep g_hi u_div s) (Prod.mk.{0, 0} (HAdd.hAdd.{0, 0, 0} s.1 (HSub.hSub.{0, 0, 0} g_hi u_div)) (not s.2))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[])),A(A(A(C("Eq",[S(Z)]),A(A(C("Prod",[Z,Z]),C("Real",[])),C("Bool",[]))),A(A(A(C("InterconnectedBecomingDynamics.diverseDanceStep",[]),B(2)),B(1)),B(0))),A(A(A(A(C("Prod.mk",[Z,Z]),C("Real",[])),C("Bool",[])),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(C("Prod.fst",[Z,Z]),C("Real",[])),C("Bool",[])),B(0))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(2)),B(1)))),A(C("Bool.not",[]),A(A(A(C("Prod.snd",[Z,Z]),C("Real",[])),C("Bool",[])),B(0))))))))',
        ),
        "InterconnectedBecomingDynamics.monocultureCycleOrbit.eq_1": (
            "InterconnectedBecomingDynamics.monocultureCycleOrbit",
            "",
            "∀ (g_hi g_lo upkeep r₀ : Real), Eq.{1} (InterconnectedBecomingDynamics.monocultureCycleOrbit g_hi g_lo upkeep r₀ 0) r₀",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleOrbit",[]),B(3)),B(2)),B(1)),B(0)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),B(0))))))',
        ),
        "InterconnectedBecomingDynamics.monocultureCycleOrbit.eq_2": (
            "InterconnectedBecomingDynamics.monocultureCycleOrbit",
            "",
            "∀ (g_hi g_lo upkeep r₀ : Real) (t : Nat), Eq.{1} (InterconnectedBecomingDynamics.monocultureCycleOrbit g_hi g_lo upkeep r₀ (Nat.succ t)) (InterconnectedBecomingDynamics.monocultureCycleStep g_hi g_lo upkeep (InterconnectedBecomingDynamics.monocultureCycleOrbit g_hi g_lo upkeep r₀ t))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleOrbit",[]),B(4)),B(3)),B(2)),B(1)),A(C("Nat.succ",[]),B(0)))),A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleStep",[]),B(4)),B(3)),B(2)),A(A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleOrbit",[]),B(4)),B(3)),B(2)),B(1)),B(0)))))))))',
        ),
        "InterconnectedBecomingDynamics.monocultureCycleOrbit.eq_def": (
            "InterconnectedBecomingDynamics.monocultureCycleOrbit",
            "",
            "∀ (g_hi g_lo upkeep r₀ : Real) (x : Nat), Eq.{1} (InterconnectedBecomingDynamics.monocultureCycleOrbit g_hi g_lo upkeep r₀ x) (InterconnectedBecomingDynamics.coupledRealOrbit.match_1.{1} (fun x => Real) x (fun _ => r₀) fun k => InterconnectedBecomingDynamics.monocultureCycleStep g_hi g_lo upkeep (InterconnectedBecomingDynamics.monocultureCycleOrbit g_hi g_lo upkeep r₀ k))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Nat",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleOrbit",[]),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit.match_1",[S(Z)]),Lam(d,C("Nat",[]),C("Real",[]))),B(0)),Lam(d,C("Unit",[]),B(2))),Lam(d,C("Nat",[]),A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleStep",[]),B(5)),B(4)),B(3)),A(A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleOrbit",[]),B(5)),B(4)),B(3)),B(2)),B(0)))))))))))',
        ),
        "InterconnectedBecomingDynamics.monocultureCycleStep.eq_1": (
            "InterconnectedBecomingDynamics.monocultureCycleStep",
            "",
            "∀ (g_hi g_lo upkeep r : Real), Eq.{1} (InterconnectedBecomingDynamics.monocultureCycleStep g_hi g_lo upkeep r) (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} r (HSub.hSub.{0, 0, 0} g_hi upkeep)) (HSub.hSub.{0, 0, 0} g_lo upkeep))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(C("InterconnectedBecomingDynamics.monocultureCycleStep",[]),B(3)),B(2)),B(1)),B(0))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),B(0)),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(3)),B(1)))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(2)),B(1))))))))',
        ),
        "_private.InterconnectedBecomingPhaseTransitions.0.InterconnectedBecomingDynamics.coupledRealOrbit.match_1.eq_1": (
            "InterconnectedBecomingDynamics.coupledRealOrbit.match_1",
            "u_1",
            "∀ (motive : Nat → Sort u_1) (h_1 : Unit → motive 0) (h_2 : (t : Nat) → motive (Nat.succ t)), Eq.{u_1} (InterconnectedBecomingDynamics.coupledRealOrbit.match_1.{u_1} motive 0 h_1 h_2) (h_1 Unit.unit)",
            'Pi(d,Pi(d,C("Nat",[]),Sort(P("u_1"))),Pi(d,Pi(d,C("Unit",[]),A(B(1),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),Pi(d,Pi(d,C("Nat",[]),A(B(2),A(C("Nat.succ",[]),B(0)))),A(A(A(C("Eq",[P("u_1")]),A(B(2),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit.match_1",[P("u_1")]),B(2)),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0))))),B(1)),B(0))),A(B(1),C("Unit.unit",[]))))))',
        ),
        "_private.InterconnectedBecomingPhaseTransitions.0.InterconnectedBecomingDynamics.coupledRealOrbit.match_1.eq_2": (
            "InterconnectedBecomingDynamics.coupledRealOrbit.match_1",
            "u_1",
            "∀ (motive : Nat → Sort u_1) (t : Nat) (h_1 : Unit → motive 0) (h_2 : (t : Nat) → motive (Nat.succ t)), Eq.{u_1} (InterconnectedBecomingDynamics.coupledRealOrbit.match_1.{u_1} motive (Nat.succ t) h_1 h_2) (h_2 t)",
            'Pi(d,Pi(d,C("Nat",[]),Sort(P("u_1"))),Pi(d,C("Nat",[]),Pi(d,Pi(d,C("Unit",[]),A(B(2),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(0))),A(C("instOfNatNat",[]),Lit(N(0)))))),Pi(d,Pi(d,C("Nat",[]),A(B(3),A(C("Nat.succ",[]),B(0)))),A(A(A(C("Eq",[P("u_1")]),A(B(3),A(C("Nat.succ",[]),B(2)))),A(A(A(A(C("InterconnectedBecomingDynamics.coupledRealOrbit.match_1",[P("u_1")]),B(3)),A(C("Nat.succ",[]),B(2))),B(1)),B(0))),A(B(0),B(2)))))))',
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
) -> bool:
    """Only range-free kernel constructors/recursors, same-module inductive companions, and
    independently reviewed pinned equation helpers matching `(mod_name, name, parent_user,
    level_params, readable_pretty_type, structural_kernel_expr_encoding)`."""
    if has_decl_range:
        return False
    if kind in ("ctor", "recursor"):
        return True
    if parent_is_induct and name.endswith(INDUCT_COMPILER_SUFFIXES):
        return True
    if not (kind == "theorem" and parent_is_def and name.endswith(DEF_EQ_SUFFIXES)):
        return False
    expected = PINNED_EQ_HELPER_INVENTORY.get(mod_name, {}).get(name)
    if expected is None:
        return False
    return (parent_user, level_params, " ".join(pretty_type.split()), kernel_expr) == expected


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    require_all_pinned_eq_helpers: bool = True,
) -> dict:
    """Compile unmodified `source_path` with `-DwarningAsError=true` to a temp `.olean`, then audit
    direct + transitive imports and every constant registered to `mod_name` via the Lean kernel."""
    with tempfile.TemporaryDirectory(prefix="_ea3_olean_") as td:
        tmp_dir = Path(td)
        olean_path = tmp_dir / f"{mod_name}.olean"
        comp = run_lean_cmd([
            "-DwarningAsError=true",
            "-R", str(source_path.parent),
            "-o", str(olean_path),
            str(source_path),
        ])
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
          let isUns := cinfo.isUnsafe
          let axStr := String.intercalate "," (axs.toList.map Name.toString)
          let (lpsStr, flatType, kernelExpr) ← match cinfo with
            | .thmInfo ti =>
              let sname := name.toString
              let isEqCand := !dr.isSome && parentIsDef && (sname.endsWith ".eq_1" || sname.endsWith ".eq_2" || sname.endsWith ".eq_3" || sname.endsWith ".eq_4" || sname.endsWith ".eq_5" || sname.endsWith ".eq_6" || sname.endsWith ".eq_7" || sname.endsWith ".eq_8" || sname.endsWith ".eq_def")
              if isEqCand then
                let lps := String.intercalate "," (ti.levelParams.map Name.toString)
                let fmt ← liftTermElabM <| withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.universes true) <| Meta.ppExpr ti.type
                let s := ((fmt.pretty 100000).replace "\\t" " ").replace "\\n" " "
                pure (lps, s, encodeExpr ti.type)
              else
                pure ("", "", "")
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
          IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInductSameMod}}\\t{{parentIsDef}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{parentUser}}\\t{{lpsStr}}\\t{{axStr}}\\t{{flatType}}\\t{{kernelExpr}}"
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

        header_imports: set[str] = set()
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_generated_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        observed_pinned_eq_helpers: set[str] = set()
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp_mod = line.split("\t", 1)[1].strip()
                header_imports.add(imp_mod)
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
             is_ext_str, is_impl_str, is_uns_str,
             parent_user, level_params, ax_str, pretty_type, kernel_expr) = parts
            total_env_constants += 1
            require(all(flag in ("true", "false") for flag in parts[3:9]), f"Malformed audit flags: {line!r}")
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            parent_is_def = parent_def_str == "true"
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
            ):
                helper_allowed = (
                    allowed_compiler
                    if (parent_is_induct and name.endswith(".mk.injEq"))
                    else allowed_authored
                )
                extra = set(axs) - set(helper_allowed)
                require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                compiler_helpers[name] = axs
                if kind == "theorem" and parent_is_def and name.endswith(DEF_EQ_SUFFIXES):
                    observed_pinned_eq_helpers.add(name)
            else:
                extra = set(axs) - set(allowed_authored)
                require(
                    not extra,
                    f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                )
                if kind == "theorem":
                    authored_theorems[name] = axs
                elif has_dr:
                    authored_defs[name] = axs
                else:
                    compiler_generated_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")
        unexpected = set(authored_theorems) - expected_theorems
        require(not unexpected, f"Unexpected authored theorems in {source_path.name}: {sorted(unexpected)}")
        if require_all_pinned_eq_helpers:
            expected_pinned = set(PINNED_EQ_HELPER_INVENTORY.get(mod_name, {}).keys())
            missing_pinned = expected_pinned - observed_pinned_eq_helpers
            require(
                not missing_pinned,
                f"Missing pinned equation helpers in {source_path.name}: {sorted(missing_pinned)}",
            )

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "transitive_root_namespaces": sorted({m.split(".")[0] for m in transitive_imports}),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_generated_def_count": len(compiler_generated_defs),
            "compiler_helper_count": len(compiler_helpers),
            "pinned_eq_helper_count": len(observed_pinned_eq_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "compiler_generated_defs": dict(sorted(compiler_generated_defs.items())),
            "authored_union_axioms": sorted(
                {
                    a
                    for axs in (
                        list(authored_theorems.values())
                        + list(authored_defs.values())
                        + list(compiler_generated_defs.values())
                    )
                    for a in axs
                }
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
    tamper_script = HERE / "test_interconnected_becoming_tampers.py"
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
    m = re.search(r"Ran (\d+) tests? in ", proc.stderr)
    require(
        m is not None and int(m.group(1)) >= 13,
        f"Unexpected tamper discovery count (expected >= 13):\nSTDERR:\n{proc.stderr}",
    )
    require(
        "skipped" not in proc.stderr.lower(),
        f"Unexpected skipped tamper tests:\nSTDERR:\n{proc.stderr}",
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

    core_path = HERE / "InterconnectedBecomingCore.lean"
    phase_path = HERE / "InterconnectedBecomingPhaseTransitions.lean"
    out_path = HERE / "interconnected-becoming-verification.json"
    require(core_path.exists(), f"Missing {core_path}")
    require(phase_path.exists(), f"Missing {phase_path}")
    source_hashes = {path: sha256_file(path) for path in (core_path, phase_path)}
    preserved_receipt = out_path.read_bytes() if args.check_only and out_path.exists() else None

    check_frozen_untouched()
    scan_source(core_path, CORE_FORBIDDEN_IMPORTS)
    scan_source(phase_path, PHASE_FORBIDDEN_IMPORTS)

    core_audit = compile_and_audit_module(
        core_path,
        "InterconnectedBecomingCore",
        allowed_authored=frozenset(),
        allowed_compiler=frozenset({"propext"}),
        forbidden_imports=CORE_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_CORE_THEOREMS,
    )
    phase_audit = compile_and_audit_module(
        phase_path,
        "InterconnectedBecomingPhaseTransitions",
        allowed_authored=STANDARD_AXIOMS,
        allowed_compiler=STANDARD_AXIOMS,
        forbidden_imports=PHASE_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_PHASE_THEOREMS,
    )

    tampers_ok = False if args.skip_tampers else run_tampers()
    require(
        all(sha256_file(path) == digest for path, digest in source_hashes.items()),
        "Lean sources changed during verification",
    )
    check_frozen_untouched()

    new_modules = {
        "InterconnectedBecomingCore": {
            "file": "interconnected-becoming/InterconnectedBecomingCore.lean",
            "sha256": sha256_file(core_path),
            "axiom_policy": "zero-axiom-authored (enforced denylist: zero transitive Mathlib/QuantumOperatorLayer/UniversalKernel; observed transitive_root_namespaces recorded in receipt; compiler .mk.injEq reported transparently)",
            **core_audit,
        },
        "InterconnectedBecomingPhaseTransitions": {
            "file": "interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean",
            "sha256": sha256_file(phase_path),
            "axiom_policy": "standard-mathlib (upper-bound subset of {Classical.choice, Quot.sound, propext}; zero transitive QuantumOperatorLayer)",
            **phase_audit,
        },
    }

    receipt = {
        "schema_version": 3,
        "package": "InterconnectedBecoming",
        "row": "EA3",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "modules": new_modules,
        "total_authored_theorems": core_audit["authored_theorem_count"] + phase_audit["authored_theorem_count"],
        "total_authored_declarations": (
            core_audit["authored_theorem_count"]
            + core_audit["authored_def_and_type_count"]
            + phase_audit["authored_theorem_count"]
            + phase_audit["authored_def_and_type_count"]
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
        "core_authored_theorems": core_audit["authored_theorem_count"],
        "core_authored_axioms": core_audit["authored_union_axioms"],
        "core_compiler_helpers_with_axioms": core_audit["compiler_helpers_with_axioms"],
        "phase_authored_theorems": phase_audit["authored_theorem_count"],
        "phase_authored_axioms": phase_audit["authored_union_axioms"],
        "total_authored_theorems": receipt["total_authored_theorems"],
        "receipt": str(out_path),
        "receipt_sha256": sha256_file(out_path),
        **({"receipt_preserved": True} if args.check_only else {}),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
