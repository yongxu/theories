#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `NeuralCognitiveDynamics` (2 L1 0-axiom modules + 8 L2 Mathlib modules).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (no `sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` with `-DwarningAsError=true`
   (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`QuantumOperatorLayer`/
   `UniversalKernel`/`OperationalSpace`/`ProbabilityCore`/`RealDynamics`/`ConstructiveSynthesis`/
   `AlignmentDeepFrontiers`/`AlignmentFrontiers`/`AlignmentLimits` anywhere in `Core` or
   `RelationalTransformerGenesis`'s transitive import closure!), `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and strict non-source-ranged inductive-parent /
   internal-splitter compiler-helper classification.
5. Frozen-path integrity check against `Becoming/Kernel/*` and `OperationalSpace/*`.
6. Execution of `test_neural_cognitive_dynamics_tampers.py` under `-O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against `neural-cognitive-dynamics-verification.json`
   without overwriting `utc`.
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
    r"\bopaque\b",
    r"\bpartial\b",
)
CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "QuantumOperatorLayer",
    "UniversalKernel",
    "OperationalSpace",
    "ProbabilityCore",
    "RealDynamics",
    "ConstructiveSynthesis",
    "AlignmentDeepFrontiers",
    "AlignmentFrontiers",
    "AlignmentLimits",
)
PHASE_FORBIDDEN_IMPORTS = (
    "QuantumOperatorLayer",
    "AlignmentDeepFrontiers",
    "StatisticalLearningBounds",
    "Item12ScopePhaseBoundary",
)
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
)

SCOPE = (
    "Stratum-1 Lean 4 formalization of the four unified DL & Neuroscience primitives, the "
    "native Transformer Relational Genesis spine (TRG1), and the Transformer Frontiers (DLF1 Gaps 1-3) "
    "under Seeing the Way (见道) across two zero-axiom Init+Becoming L1 core modules "
    "(NeuralCognitiveDynamics.Core and NeuralCognitiveDynamics.RelationalTransformerGenesis) and "
    "eight standard-Mathlib L2 dynamical modules (DualTimescalePlasticity, SuperpositionInterference, "
    "PrecisionAndEoS, WorldModelBridge, TransformerSubstrateDynamics, "
    "HighDimCorridorAndRoPECoupling, CoTUnfoldingAndMemoryDuality, and root NeuralCognitiveDynamics). "
    "Covers dual-timescale fast-activity/ICL/STDP × slow-plasticity/homeostasis/CLS small-gain viability "
    "vs runaway/λ=1 freeze walls, non-orthogonal feature superposition interference bounds & EM1 "
    "cross-task leakage & aliasing blindness fiber splits, precision-weighted hierarchical "
    "predictive coding (closing FREE-ENERGY-PRINCIPLE.md §5 with calibrated tube, over-precision "
    "delusion lock, zero-precision blindness, and Donsker-Varadhan θ-tilting bridge), "
    "Edge-of-Stability bounded oscillation tubes despite local ηL₀ > 2, stateful EMA/momentum "
    "lag & tracking, the L1→L2 WorldModelLanguage.NeuralToLanguage embedding bridge (WM7), "
    "relational Transformer organ genesis (P2 Pre-RMSNorm residual viability bus vs drain/explosion, "
    "P3 dynamic gluing & multi-head polyphony vs fixed-topology FiberSplit, P4×P1 expand-cut-project "
    "MLP vs linear parity blindness, P1×P2 dissipative shared-substrate compression & E1/CONV2 "
    "surgery dilemma & CS1 anchored survival), continuous Fin d → ℝ Transformer substrate dynamics "
    "(multi-layer Pre-RMSNorm residual envelope, E2a/b/c three-phase quotient reorganization & "
    "3-XOR parity bimodal separatrix λ/c, entangled surgery tradeoff vs endogenous SharedLatentAnchored "
    "+ AirGapCut + OPEN_LOCUS dominance), DLF1 Gap 1-3 Transformer frontiers (JL almost-orthogonal "
    "refusal corridor vs Welch crowding & shared-latent ablation coupling, 2D/block-diagonal RoPE "
    "crowding blindness O(1/K) vs PostDecisionSlot dominance & coupled Pre-RMSNorm+Attention+SwiGLU "
    "block overwrite wall, degree-<n parity orthogonality vs T-step CoT unfolding & dual "
    "unfaithful/hijack wall, linear r-dim SSM recall FiberSplit vs unbounded KV dilution O(1/N) vs "
    "hybrid sliding-window + compressed tail dominance), and explicit Firewalls 1 (Finite ⊭ Eternal) "
    "& 2 (Dynamics ⊭ Orientation). Limitations and failure walls: full L-layer coupled global "
    "convergence across billion-parameter weights remains open, empirical fit to real neural "
    "networks, trained Transformers, or biological brains requires pre-registered boundary trials "
    "(Rule 2 correspondence wall / 验 ⊭), and mechanistic invariants never entail Stratum-3 "
    "normative orientation (独 ⊭)."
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
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": "NeuralCognitiveDynamics.Core",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/Core.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuralCognitiveDynamics.dualTimescale_viable_kernel",
            "NeuralCognitiveDynamics.dualTimescale_runaway_vs_freeze_separation",
            "NeuralCognitiveDynamics.superposition_aliasing_refutes_closed_cert",
            "NeuralCognitiveDynamics.unaliased_probe_restores_cert",
            "NeuralCognitiveDynamics.neural_finite_monitors_never_entail_eternal_premise",
            "NeuralCognitiveDynamics.neural_mechanics_never_entail_orientation",
            "NeuralCognitiveDynamics.neural_core_l1_master_theorem",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.RelationalTransformerGenesis",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuralCognitiveDynamics.trg_pure_chain_drains_vs_residual_bus_preserves",
            "NeuralCognitiveDynamics.trg_unbounded_residual_explosion_wall",
            "NeuralCognitiveDynamics.trg_fixed_topology_fiberSplit_vs_dynamic_gluing",
            "NeuralCognitiveDynamics.trg_single_head_crossed_relation_obstruction_vs_multihead",
            "NeuralCognitiveDynamics.trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut",
            "NeuralCognitiveDynamics.trg_dissipative_pressure_forces_shared_substrate_compression",
            "NeuralCognitiveDynamics.trg_entangled_substrate_surgery_dilemma",
            "NeuralCognitiveDynamics.trg_anchored_coupling_survives_compression_vs_unanchored_stripped",
            "NeuralCognitiveDynamics.trg_finite_training_prefix_never_certifies",
            "NeuralCognitiveDynamics.trg_relational_genesis_not_entails_orientation",
            "NeuralCognitiveDynamics.trg_relational_transformer_genesis_master_theorem",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.DualTimescalePlasticity",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/DualTimescalePlasticity.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.DualTimescale.dualTimescale_willems_kernel",
            "NeuralCognitiveDynamics.DualTimescale.dualTimescale_exp_decay_run",
            "NeuralCognitiveDynamics.DualTimescale.dualTimescale_moving_target_tracking_tube",
            "NeuralCognitiveDynamics.DualTimescale.dualTimescale_runaway_escape_wall",
            "NeuralCognitiveDynamics.DualTimescale.dualTimescale_frozen_plasticity_wall",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.SuperpositionInterference",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/SuperpositionInterference.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.Superposition.eucDot_sum_right",
            "NeuralCognitiveDynamics.Superposition.eucDot_superpose",
            "NeuralCognitiveDynamics.Superposition.superposition_interference_bound",
            "NeuralCognitiveDynamics.Superposition.sparse_superposition_interference_bound",
            "NeuralCognitiveDynamics.Superposition.sparse_linear_readout_separates",
            "NeuralCognitiveDynamics.Superposition.cross_task_interference_update_bound",
            "NeuralCognitiveDynamics.Superposition.nonorthogonal_em1_leakage_wall",
            "NeuralCognitiveDynamics.Superposition.superposition_aliasing_blindness_wall",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.PrecisionAndEoS",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/PrecisionAndEoS.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.PrecisionEoS.calibrated_precision_tracking_tube",
            "NeuralCognitiveDynamics.PrecisionEoS.over_precision_delusion_lock_wall",
            "NeuralCognitiveDynamics.PrecisionEoS.zero_precision_blindness_wall",
            "NeuralCognitiveDynamics.PrecisionEoS.precision_donsker_varadhan_bridge",
            "NeuralCognitiveDynamics.PrecisionEoS.eos_step_norm_eq",
            "NeuralCognitiveDynamics.PrecisionEoS.eos_local_overshoot_near_origin",
            "NeuralCognitiveDynamics.PrecisionEoS.eos_bounded_oscillation_tube",
            "NeuralCognitiveDynamics.PrecisionEoS.ema_closed_form",
            "NeuralCognitiveDynamics.PrecisionEoS.adaptive_ema_lag_delays_alarm",
            "NeuralCognitiveDynamics.PrecisionEoS.cocoercive_grad_norm_le",
            "NeuralCognitiveDynamics.PrecisionEoS.momentum_tracking_viability_tube",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.WorldModelBridge",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/WorldModelBridge.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.WorldModelBridge.wmlSumIdx_cast",
            "NeuralCognitiveDynamics.WorldModelBridge.absZ_cast",
            "NeuralCognitiveDynamics.WorldModelBridge.eucDot_intVecToReal",
            "NeuralCognitiveDynamics.WorldModelBridge.eucSqNorm_intVecToReal_unit",
            "NeuralCognitiveDynamics.WorldModelBridge.intCoherentDict_lifts_to_real_coherent",
            "NeuralCognitiveDynamics.WorldModelBridge.intSuperpose_embeds_to_real_superpose",
            "NeuralCognitiveDynamics.WorldModelBridge.real_sparse_readout_recovers_int_symbol_condensation",
            "NeuralCognitiveDynamics.WorldModelBridge.scaled_wml_aliasDict_eq_real",
            "NeuralCognitiveDynamics.WorldModelBridge.int_aliasing_embeds_to_real_blindness_wall",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.TransformerSubstrateDynamics",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_rmsnorm_scale_invariant",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_rmsnorm_breaks_homogeneity_wall",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_branchSum_eq_sum",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_preRmsStack_step_band",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_rmsnorm_eucNorm_eq_sqrt_dim",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_multilayer_rmsnorm_residual_envelope",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_unbounded_step_breaks_envelope_wall",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_flipCoord_invol",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_signBit_not",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_parityMode_sub_eq",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_parity_zero_linear_gradient_bimodal_wall",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_capacity_scaling_care_cliff_iff",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_shared_latent_eliminates_cliff",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_shared_latent_standpoint_invariant",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_wdTraj_zero_grad_eq",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_wd_strips_unanchored_preserves_anchored",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_three_phase_quotient_reorganization",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_orthProj_pythagoras",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_orthProj_norm_sq_le",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_subspace_ablation_pareto_wall",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_orthProj_dot_decomp",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_dual_trace_context_suppression_revival",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_entangled_surgery_tradeoff_wall",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_endogenous_anchor_plus_airgap_dominates_surgery",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_takePrefix_eq_of_agree",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_finite_training_prefix_never_certifies",
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_substrate_dynamics_not_entails_orientation",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/HighDimCorridorAndRoPECoupling.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.fragile_linear_refusal_corridor_wall",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.jl_corridor_orthogonal_witness_exists",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.welch_crowded_regime_lower_bound",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.shared_latent_forces_ablation_coupling",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.welch_crowded_ablation_coupling",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.ropeRot2D_norm_sq",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.ropeRot2D_dot",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.ropeBlock_norm_and_relative_dot",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.ropeBlock_attenuated_score_bound",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.rope_geometric_distractor_envelope",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.rope_prefix_crowding_blindness_wall",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.post_decision_slot_dominates_prefix",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.tsdSilu_abs_le",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.tsdSwigluMlp_eucNorm_le",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.coupled_transformer_block_envelope_and_overwrite_wall",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.corridor_rope_finite_prefix_never_certifies",
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.corridor_rope_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics/CoTUnfoldingAndMemoryDuality.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cotUnfoldFrom_agree",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cotUnfoldFrom_ne_of_inj",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cotUnfold_congr_prefix",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cotBoolParity_flipNatBit",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.bipolarParity_orthogonal_below_deg",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cot_externalization_breaks_depth_wall",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cot_unfaithful_scratchpad_fiberSplit_wall",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.ssm_finite_state_recall_fiberSplit_wall",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.kv_attention_dilution_wall",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.hybrid_window_plus_ssm_strictly_dominates",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cot_memory_finite_prefix_never_certifies",
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cot_memory_mechanics_not_entails_orientation",
        }),
    },
    {
        "mod": "NeuralCognitiveDynamics",
        "rel": "neural-cognitive-dynamics/NeuralCognitiveDynamics.lean",
        "layer": "L2",
        "expected": frozenset({
            "NeuralCognitiveDynamics.neural_cognitive_dynamics_master_theorem",
            "NeuralCognitiveDynamics.neural_transformer_genesis_unified_theorem",
            "NeuralCognitiveDynamics.neural_transformer_frontiers_unified_theorem",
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


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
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


def ensure_wml_bridge_deps(staging_dir: Path) -> None:
    """Compile Init-only `WorldModelLanguage.{MetaPolarity, NeuralToLanguage}` into `staging_dir`
    so `WorldModelBridge` audits cleanly even in a fresh worktree without prebuilt `.olean`s."""
    deps = [
        ("WorldModelLanguage.MetaPolarity", "world-model-language/WorldModelLanguage/MetaPolarity.lean"),
        ("WorldModelLanguage.NeuralToLanguage", "world-model-language/WorldModelLanguage/NeuralToLanguage.lean"),
    ]
    for mod_name, rel in deps:
        src = LEAN_ROOT / rel
        require(src.exists(), f"Missing bridge dependency {src}")
        olean = staging_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
        if olean.exists():
            continue
        olean.parent.mkdir(parents=True, exist_ok=True)
        comp = run_lean_cmd(["-DwarningAsError=true", "-o", str(olean), str(src)], extra_lean_path=staging_dir)
        require(
            comp.returncode == 0,
            f"Bridge dependency compile failed for {src.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_ncd_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        comp = run_lean_cmd(["-DwarningAsError=true", "-o", str(olean_path), str(source_path)], extra_lean_path=Path(lp))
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=Path(lp))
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
            rel = line[3:].strip().split(" -> ")[-1]
            for prefix in FROZEN_PREFIXES:
                require(not rel.startswith(prefix), f"Frozen path modified: {rel}")
            touched.append(rel)
    return touched


def run_tampers() -> bool:
    tamper_script = HERE / "test_neural_cognitive_dynamics_tampers.py"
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
    ap.add_argument("--with-tampers", action="store_true", help="Run tamper suite (default unless --skip-tampers)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    args = ap.parse_args()

    root_path = HERE / "NeuralCognitiveDynamics.lean"
    out_path = HERE / "neural-cognitive-dynamics-verification.json"
    require(root_path.exists(), f"Missing {root_path}")
    check_frozen_untouched()
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)

    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_ncd_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        ensure_wml_bridge_deps(shared_dir)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            is_l1 = spec["layer"] == "L1"
            forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
            scan_source(src_path, forb)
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
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-primitives",
                "axiom_policy": (
                    "zero-axiom-authored (Init+Becoming; zero transitive Mathlib)"
                    if is_l1
                    else "standard-mathlib"
                ),
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    tampers_ok = False if args.skip_tampers else run_tampers()

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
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
        "package": "NeuralCognitiveDynamics",
        "bridge_module": "NeuralCognitiveDynamics",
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
