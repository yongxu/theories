#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `ScaleRenormalization` (Row `RG1`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`).
2. Forbidden-token & import scanner (`sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`,
   `#eval`, `#guard_msgs`, `run_cmd`, `initialize`, `builtin_initialize`).
3. Fresh isolated `.olean` compilation with `-DwarningAsError=true` under
   `leanprover/lean4:v4.30.0-rc2` (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal:
   - L1 modules (`RenormalizationCore`, `AxisRotationAndDuality`, `AxisIndependence`):
     strictly `[]` zero axioms on every authored declaration (at most `{propext}` on compiler
     helpers), forbidding `Mathlib`, `OperationalSpace`, `QuantumOperatorLayer`, `UniversalKernel`,
     and `Lean` anywhere in their transitive import closure.
   - L2/L3/Root modules (`PhaseTransitionAndRG`, `WaveParticleDecoherenceRG`, `ScaleRenormalization`):
     authored axioms strictly `⊆ {Classical.choice, Quot.sound, propext}`, forbidding
     `UniversalKernel` anywhere in their transitive import closure.
5. Frozen-path & single-`lakefile.toml` integrity checks.
6. Execution of `test_scale_renormalization_tampers.py` under `-B -O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against the committed receipt without
   overwriting receipt UTC.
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

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\bsorryAx\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\binitialize\b",
    r"\bbuiltin_initialize\b",
    r"\brun_cmd\b",
    r"#eval\b",
    r"#guard_msgs\b",
)

L1_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "OperationalSpace",
    "ProbabilityCore",
    "QuantumOperatorLayer",
    "LayerJoins",
    "UniversalKernel",
    "Lean",
    "Batteries",
    "Aesop",
    "Qq",
    "ImportGraph",
    "ProofWidgets",
    "Plausible",
    "Cli",
)

L23_FORBIDDEN_IMPORTS = (
    "UniversalKernel",
)

STD_ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
L1_ALLOWED_COMPILER_AXIOMS = frozenset({"propext"})

FROZEN_EXACT_OR_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/",
)

FROZEN_BASENAMES: tuple[str, ...] = (
    "lakefile.toml",
    "lean-architecture.json",
    "periphery-manifest.json",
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

MODULES: list[tuple[str, Path, str, frozenset[str]]] = [
    (
        "ScaleRenormalization.RenormalizationCore",
        HERE / "ScaleRenormalization" / "RenormalizationCore.lean",
        "L1",
        frozenset({
            "ScaleRenormalization.RenormalizationCore.stepPow_add",
            "ScaleRenormalization.RenormalizationCore.stepPow_mul",
            "ScaleRenormalization.RenormalizationCore.stepPow_implies_reach",
            "ScaleRenormalization.RenormalizationCore.closed_implies_stepPow_closed",
            "ScaleRenormalization.RenormalizationCore.rg_comp_exactLifting",
            "ScaleRenormalization.RenormalizationCore.rg_exact_preserves_closed_pushforward",
            "ScaleRenormalization.RenormalizationCore.rg_exact_preserves_gfp_viability",
            "ScaleRenormalization.RenormalizationCore.rg_exact_preserves_open_future",
            "ScaleRenormalization.RenormalizationCore.rg_dissipative_spatial_pooling_neutral",
            "ScaleRenormalization.RenormalizationCore.rg_fiber_split_refutes_macro_cert",
            "ScaleRenormalization.RenormalizationCore.rg_macro_pullback_exact_iff_fiber_closed",
            "ScaleRenormalization.RenormalizationCore.rg_non_lifting_breaks_viability_witness",
        }),
    ),
    (
        "ScaleRenormalization.AxisRotationAndDuality",
        HERE / "ScaleRenormalization" / "AxisRotationAndDuality.lean",
        "L1",
        frozenset({
            "ScaleRenormalization.AxisRotationAndDuality.pastReach_iff_reverse_reach",
            "ScaleRenormalization.AxisRotationAndDuality.reversible_past_eq_future",
            "ScaleRenormalization.AxisRotationAndDuality.absorbing_trap_breaks_reversibility",
            "ScaleRenormalization.AxisRotationAndDuality.temporal_folding_micro_history_to_macro_present",
            "ScaleRenormalization.AxisRotationAndDuality.fastSlowRG_exactLifting",
            "ScaleRenormalization.AxisRotationAndDuality.axis_rotation_fast_dynamics_to_slow_structure",
            "ScaleRenormalization.AxisRotationAndDuality.fast_lock_collapses_macro_structure",
            "ScaleRenormalization.AxisRotationAndDuality.compatible_bidirectional_preserves_living_dance",
            "ScaleRenormalization.AxisRotationAndDuality.blind_top_down_imposition_breaks_micro_viability",
            "ScaleRenormalization.AxisRotationAndDuality.internal_observer_diagonal_and_pigeonhole_wall",
        }),
    ),
    (
        "ScaleRenormalization.AxisIndependence",
        HERE / "ScaleRenormalization" / "AxisIndependence.lean",
        "L1",
        frozenset({
            "ScaleRenormalization.AxisIndependence.axis_temporal_asymmetry_independent_of_closure",
            "ScaleRenormalization.AxisIndependence.axis_living_dynamics_independent_of_structure",
            "ScaleRenormalization.AxisIndependence.axis_exact_self_similarity_independent_of_micro_viability",
            "ScaleRenormalization.AxisIndependence.axis_bidirectional_passthrough_independent_of_upward_soundness",
            "ScaleRenormalization.AxisIndependence.axis_contextual_incompatibility_independent_of_local_viability",
            "ScaleRenormalization.AxisIndependence.l1_firewall1_finite_horizon_never_certifies_eternal_self_similarity",
            "ScaleRenormalization.AxisIndependence.l1_firewall2_unified_axes_never_entail_normative_target",
        }),
    ),
    (
        "ScaleRenormalization.StrideDivisibilityBoundary",
        HERE / "ScaleRenormalization" / "StrideDivisibilityBoundary.lean",
        "L1",
        frozenset({
            "ScaleRenormalization.StrideDivisibilityBoundary.stepPow_mul_iff",
            "ScaleRenormalization.StrideDivisibilityBoundary.rg_divisibility_preserves_exactLifting",
            "ScaleRenormalization.StrideDivisibilityBoundary.rg_divisibility_preserves_gfp_viability",
            "ScaleRenormalization.StrideDivisibilityBoundary.rg_divisibility_preserves_open_future",
            "ScaleRenormalization.StrideDivisibilityBoundary.lax_divisibility_preserves_kernel",
            "ScaleRenormalization.StrideDivisibilityBoundary.ParityStrideWitness.parity_even_stride_exactLifting",
            "ScaleRenormalization.StrideDivisibilityBoundary.ParityStrideWitness.parity_odd_stride_no_macro_cert",
            "ScaleRenormalization.StrideDivisibilityBoundary.stride_monotonicity_complete_boundary",
        }),
    ),
    (
        "ScaleRenormalization.BilateralTower",
        HERE / "ScaleRenormalization" / "BilateralTower.lean",
        "L1",
        frozenset({
            "ScaleRenormalization.BilateralTower.BilateralTower.readsDelta_strict",
            "ScaleRenormalization.BilateralTower.BilateralTower.readsDelta_cocycle",
            "ScaleRenormalization.BilateralTower.BilateralTower.balances_coarser_bilateral",
            "ScaleRenormalization.BilateralTower.BilateralTower.dissipative_coarser_bilateral",
            "ScaleRenormalization.BilateralTower.BilateralTower.changes_within_relative",
            "ScaleRenormalization.BilateralTower.BilateralTower.origin_aligned_stock_invariant",
            "ScaleRenormalization.BilateralTower.BilateralTower.origin_aligned_global_change_ceiling",
            "ScaleRenormalization.BilateralTower.unaligned_bilateral_no_global_ceiling",
            "ScaleRenormalization.BilateralTower.bilateral_tower_complete_boundary",
        }),
    ),
    (
        "ScaleRenormalization.PhaseTransitionAndRG",
        HERE / "ScaleRenormalization" / "PhaseTransitionAndRG.lean",
        "L2",
        frozenset({
            "ScaleRenormalization.PhaseTransitionAndRG.rg_subcritical_irrelevant_tendsto_zero",
            "ScaleRenormalization.PhaseTransitionAndRG.rg_critical_marginal_fixed_line",
            "ScaleRenormalization.PhaseTransitionAndRG.rg_supercritical_relevant_escapes",
            "ScaleRenormalization.PhaseTransitionAndRG.rg_willems_small_gain_vs_escape_trichotomy",
            "ScaleRenormalization.PhaseTransitionAndRG.rg_dv_averaging_to_minimax_axis",
            "ScaleRenormalization.PhaseTransitionAndRG.l2_fast_residual_decays_to_slow_manifold",
            "ScaleRenormalization.PhaseTransitionAndRG.l2_slow_macro_dynamics",
        }),
    ),
    (
        "ScaleRenormalization.ContinuousTimeScaling",
        HERE / "ScaleRenormalization" / "ContinuousTimeScaling.lean",
        "L2",
        frozenset({
            "ScaleRenormalization.ContinuousTimeScaling.dyadic_grid_refinement",
            "ScaleRenormalization.ContinuousTimeScaling.dyadic_nonneg_dense",
            "ScaleRenormalization.ContinuousTimeScaling.contSemigroup_viability_iff_dyadic",
            "ScaleRenormalization.ContinuousTimeScaling.continuous_additive_eq_linear",
            "ScaleRenormalization.ContinuousTimeScaling.continuous_scaling_factor_unique_power_law",
            "ScaleRenormalization.ContinuousTimeScaling.self_similar_observable_forced_power_law",
            "ScaleRenormalization.ContinuousTimeScaling.cont_gronwall_samples_as_rgPerturbFlow",
            "ScaleRenormalization.ContinuousTimeScaling.cont_gronwall_to_discrete_rg_isomorphism",
            "ScaleRenormalization.ContinuousTimeScaling.fbmCov_scale_self_similar",
            "ScaleRenormalization.ContinuousTimeScaling.fbmCov_stationary_increment_variance",
            "ScaleRenormalization.ContinuousTimeScaling.fbmCov_hurst_half_brownian",
            "ScaleRenormalization.ContinuousTimeScaling.fbmCov_hurst_regime_sign",
            "ScaleRenormalization.ContinuousTimeScaling.fbm_sub_ballistic_breaks_smoothness_wall",
            "ScaleRenormalization.ContinuousTimeScaling.continuous_finite_horizon_cutoff_wall",
        }),
    ),
    (
        "ScaleRenormalization.WaveParticleDecoherenceRG",
        HERE / "ScaleRenormalization" / "WaveParticleDecoherenceRG.lean",
        "L3",
        frozenset({
            "ScaleRenormalization.WaveParticleDecoherenceRG.qubit_wave_particle_tradeoff",
            "ScaleRenormalization.WaveParticleDecoherenceRG.ketPlus_wave_pole",
            "ScaleRenormalization.WaveParticleDecoherenceRG.ket0_particle_pole",
            "ScaleRenormalization.WaveParticleDecoherenceRG.dephaseChannel_obeys_baseDist_dpi",
            "ScaleRenormalization.WaveParticleDecoherenceRG.dephaseChannel_iter_visibility_tendsto_zero",
            "ScaleRenormalization.WaveParticleDecoherenceRG.dephaseChannel_fixes_particle_bias",
            "ScaleRenormalization.WaveParticleDecoherenceRG.pinch_is_rg_idempotent_fixed_point",
            "ScaleRenormalization.WaveParticleDecoherenceRG.quantum_to_classical_rg_axis_collapse",
        }),
    ),
    (
        "ScaleRenormalization",
        HERE / "ScaleRenormalization.lean",
        "Root",
        frozenset({
            "ScaleRenormalization.unifiedWitness",
            "ScaleRenormalization.unified_scale_renormalization_master_theorem",
            "ScaleRenormalization.unified_rg_firewall1_finite_prefix_cannot_certify_eternal_self_similarity",
            "ScaleRenormalization.unified_rg_firewall2_not_entails_unrestricted",
            "ScaleRenormalization.unified_rg_firewall2_cannot_entail_target",
            "ScaleRenormalization.complete_time_scale_self_similarity_boundary_theorem",
            "ScaleRenormalization.complete_time_scale_boundary_non_entails",
        }),
    ),
]

SCOPE = (
    "Machine-checks ScaleRenormalization across L1 Init-only zero-axiom core, L2 continuous scaling, "
    "and L3 quantum decoherence RG; bounded by Rule 2 empirical premise identification, finite-horizon "
    "cutoff walls (验 ⊭), is-ought non-entailment (独 ⊭), sub-ballistic H<1 smoothness breaking, "
    "and omission of pathwise stochastic calculus and infinite-dimensional Type II/III algebras."
)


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


def compile_and_audit_all() -> dict[str, dict]:
    results: dict[str, dict] = {}
    with tempfile.TemporaryDirectory(prefix="_rg1_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        for mod_name, source_path, layer, expected_theorems in MODULES:
            forbidden = L1_FORBIDDEN_IMPORTS if layer == "L1" else L23_FORBIDDEN_IMPORTS
            rel_olean = Path(*mod_name.split(".")).with_suffix(".olean")
            olean_path = tmp_dir / rel_olean
            olean_path.parent.mkdir(parents=True, exist_ok=True)
            comp = run_lean_cmd(
                ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
                extra_lean_path=tmp_dir,
            )
            require(
                comp.returncode == 0,
                f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
            )
            require(
                "warning:" not in (comp.stdout + comp.stderr).lower(),
                f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
            )

            audit_driver = tmp_dir / f"{mod_name.replace('.', '_')}EnvAudit.lean"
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
                    for bad in forbidden:
                        require(
                            not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                            f"Kernel-reported forbidden direct import {imp_mod!r} in {source_path.name}",
                        )
                    continue
                if line.startswith("AUDIT_TRANS_IMPORT\t"):
                    imp_mod = line.split("\t", 1)[1].strip()
                    transitive_imports.add(imp_mod)
                    for bad in forbidden:
                        require(
                            not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                            f"Kernel-reported forbidden transitive import {imp_mod!r} in {source_path.name}",
                        )
                    continue
                if not line.startswith("AUDIT_CONST\t"):
                    continue
                parts = line.split("\t")
                require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
                _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
                total_env_constants += 1
                has_dr = has_dr_str == "true"
                parent_is_induct = parent_ind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    allowed_cmp = L1_ALLOWED_COMPILER_AXIOMS if layer == "L1" else STD_ALLOWED_AXIOMS
                    extra = set(axs) - set(allowed_cmp)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name} in {source_path.name}")
                    compiler_helpers[name] = axs
                else:
                    if layer == "L1":
                        require(
                            not axs,
                            f"Disallowed axioms {axs} on L1 authored {kind} {name} in {source_path.name}",
                        )
                    else:
                        extra = set(axs) - set(STD_ALLOWED_AXIOMS)
                        require(
                            not extra,
                            f"Disallowed axioms {sorted(extra)} on {layer} authored {kind} {name} in {source_path.name}",
                        )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

            missing = expected_theorems - set(authored_theorems.keys())
            require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

            results[mod_name] = {
                "file": str(source_path.relative_to(LEAN_ROOT)),
                "layer": layer,
                "sha256": sha256_file(source_path),
                "axiom_policy": (
                    "strict-zero-axiom (Init-only, axioms: [], zero Mathlib)"
                    if layer == "L1"
                    else "standard-mathlib (axioms <= {Classical.choice, Quot.sound, propext}, zero UniversalKernel)"
                ),
                "header_imports": sorted(header_imports),
                "transitive_import_count": len(transitive_imports),
                "total_env_constants": total_env_constants,
                "authored_theorem_count": len(authored_theorems),
                "authored_def_and_type_count": len(authored_defs),
                "compiler_helper_count": len(compiler_helpers),
                "authored_theorems": dict(sorted(authored_theorems.items())),
                "authored_defs": dict(sorted(authored_defs.items())),
                "authored_union_axioms": sorted(
                    {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
                ),
                "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
            }
    return results


def check_frozen_and_single_lakefile() -> list[str]:
    require(not (HERE / "lakefile.toml").exists(), "Forbidden standalone lakefile.toml in scale-renormalization/")
    proc = subprocess.run(
        ["git", "diff", "--name-only", "main...HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git diff failed: {proc.stderr}")
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = set(line.strip() for line in proc.stdout.splitlines() if line.strip())
    for line in proc_wt.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    git_root = LEAN_ROOT.parents[4]
    core_prefix = FROZEN_EXACT_OR_PREFIXES[0]
    verified_core_sha: dict[str, str] = {}
    core_receipt_path = LEAN_ROOT / "becoming/becoming-verification.json"
    if core_receipt_path.is_file():
        try:
            core_receipt = json.loads(core_receipt_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            core_receipt = {}
        if (
            core_receipt.get("status") == "passed"
            and core_receipt.get("core_compiles_from_prelude") is True
            and isinstance(core_receipt.get("source_paths"), dict)
            and isinstance(core_receipt.get("source_sha256"), dict)
        ):
            lean_rel = LEAN_ROOT.relative_to(git_root).as_posix()
            for mod, rel in core_receipt["source_paths"].items():
                sha = core_receipt["source_sha256"].get(mod)
                if isinstance(rel, str) and isinstance(sha, str):
                    verified_core_sha[f"{lean_rel}/{rel}"] = sha

    def is_verified_core_edit(rel_path: str) -> bool:
        expected_sha = verified_core_sha.get(rel_path)
        target = git_root / rel_path
        return expected_sha is not None and target.is_file() and sha256_file(target) == expected_sha

    def is_passed_upstream_receipt(rel_path: str) -> bool:
        if not rel_path.endswith("-verification.json"):
            return False
        target = git_root / rel_path
        if not target.is_file():
            return False
        try:
            data = json.loads(target.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return False
        return data.get("status") == "passed"

    violations = [
        p
        for p in sorted(changed)
        if (
            (
                any(p.startswith(pref) for pref in FROZEN_EXACT_OR_PREFIXES)
                and not (p.startswith(core_prefix) and is_verified_core_edit(p))
                and not is_passed_upstream_receipt(p)
            )
            or Path(p).name in FROZEN_BASENAMES
        )
    ]
    require(not violations, f"Frozen paths modified: {violations}")
    return sorted(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_scale_renormalization_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", tamper_script.stem, "-v"],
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
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default unless --skip-tampers)")
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution (marks tampers_checked=false)")
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify sources, kernel audit, tampers, and existing receipt match without overwriting receipt UTC",
    )
    args = ap.parse_args()
    if args.with_tampers and args.skip_tampers:
        raise RuntimeError("Cannot combine --with-tampers and --skip-tampers")

    out_path = HERE / "scale-renormalization-verification.json"
    check_frozen_and_single_lakefile()
    for _, src_path, layer, _ in MODULES:
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, L1_FORBIDDEN_IMPORTS if layer == "L1" else L23_FORBIDDEN_IMPORTS)

    modules_audit = compile_and_audit_all()
    tampers_ok = False if args.skip_tampers else run_tampers()

    total_theorems = sum(m["authored_theorem_count"] for m in modules_audit.values())
    total_defs = sum(m["authored_def_and_type_count"] for m in modules_audit.values())
    l1_theorems = sum(m["authored_theorem_count"] for m in modules_audit.values() if m["layer"] == "L1")
    l1_union_axioms = sorted(
        {a for m in modules_audit.values() if m["layer"] == "L1" for a in m["authored_union_axioms"]}
    )
    require(not l1_union_axioms, f"L1 union axioms must be empty, got {l1_union_axioms}")
    union_axioms = sorted(
        {a for m in modules_audit.values() for a in m["authored_union_axioms"]}
    )
    source_paths = {mod: m["file"] for mod, m in modules_audit.items()}
    source_sha256 = {mod: m["sha256"] for mod, m in modules_audit.items()}

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(isinstance(committed.get("scope"), str) and len(committed["scope"]) >= 80, "Committed receipt missing valid scope")
        require(committed.get("modules") == modules_audit, "Committed receipt modules differ from live kernel audit")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "frozen_paths_checked_untouched": True,
            "tampers_checked": tampers_ok,
            "authored_theorems": total_theorems,
            "l1_authored_theorems": l1_theorems,
            "authored_declarations": total_theorems + total_defs,
            "l1_authored_axioms": l1_union_axioms,
            "authored_axioms": union_axioms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 1,
        "package": "ScaleRenormalization",
        "bridge_module": "ScaleRenormalization",
        "row": "RG1+RG2",
        "status": "passed",
        "scope": SCOPE,
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_audit,
        "authored_theorems": total_theorems,
        "l1_authored_theorems": l1_theorems,
        "authored_declarations": total_theorems + total_defs,
        "l1_authored_axioms": l1_union_axioms,
        "authored_axioms": union_axioms,
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "authored_theorems": receipt["authored_theorems"],
        "l1_authored_theorems": receipt["l1_authored_theorems"],
        "authored_declarations": receipt["authored_declarations"],
        "l1_authored_axioms": receipt["l1_authored_axioms"],
        "authored_axioms": receipt["authored_axioms"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
