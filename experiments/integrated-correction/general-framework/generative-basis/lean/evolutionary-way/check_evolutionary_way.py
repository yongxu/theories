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
   **transitive** `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`QuantumOperatorLayer`/
   `UniversalKernel` anywhere in Core's transitive import closure; forbidding `QuantumOperatorLayer`
   anywhere in Dynamics's closure), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`, `isUnsafe`,
   and strict non-source-ranged inductive-parent / independently reviewed pinned equation-helper and
   auxiliary-proof inventories matching `(mod_name, name, parent_user, level_params,
   readable_pretty_type, alpha_canonical_kernel_expr_encoding)`. The structural encoding walks
   `ti.type : Lean.Expr` directly, retaining every application argument (including implicit
   typeclass instances such as `Real.instAdd`, `Real.instSub`, `Real.instDivInvMonoid`), fully
   qualified constant name, binder info, de Bruijn index, literal, projection, `letE` nonDep flag,
   metadata wrapper (omitting payload), and universe level. Core restricts `[propext]` compiler
   allowance strictly to `parent_is_induct` + `.mk.injEq`.
5. Frozen-path integrity check against `main` (NUL-delimited paths, including renames).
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
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
DYNAMICS_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer",)
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/",
    "papers/CATALOG.json",
    "papers/README.md",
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
    "EvolutionaryWay.substrate_universal_conscience_isomorphism",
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

# Prop-valued structure field projections (strictly obey authored `[]` axiom policy; never counted as paper theorems).
EXPECTED_STRUCT_PROP_PROJECTIONS: dict[str, frozenset[str]] = {
    "EvolutionaryWayCore": frozenset({
        "EvolutionaryWay.SubstrateMorphism.comm",
        "EvolutionaryWay.SubstrateMorphism.viable_iff",
    }),
    "EvolutionaryWayDynamics": frozenset(),
}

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

# Independently reviewed exact equation-helper inventory:
#   mod_name -> {full_const_name: (parent_user_name, level_params_csv, readable_pretty_type, kernel_expr_encoding)}
PINNED_EQ_HELPER_INVENTORY: dict[str, dict[str, tuple[str, str, str, str]]] = {
    "EvolutionaryWayCore": {},
    "EvolutionaryWayDynamics": {
        "EvolutionaryWayDynamics.V_ext.eq_1": (
            "EvolutionaryWayDynamics.V_ext",
            "",
            "∀ (γ : Real) (T : Nat) (gExt : Real), Eq.{1} (EvolutionaryWayDynamics.V_ext γ T gExt) (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} gExt (HSub.hSub.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} γ T))) (HSub.hSub.{0, 0, 0} 1 γ))",
            'Pi(d,C("Real",[]),Pi(d,C("Nat",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(C("EvolutionaryWayDynamics.V_ext",[]),B(2)),B(1)),B(0))),A(A(A(A(A(A(C("HDiv.hDiv",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHDiv",[Z]),C("Real",[])),A(A(C("DivInvMonoid.toDiv",[Z]),C("Real",[])),C("Real.instDivInvMonoid",[])))),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),B(0)),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Real",[])),Lit(N(1))),A(A(C("One.toOfNat1",[Z]),C("Real",[])),C("Real.instOne",[])))),A(A(A(A(A(A(C("HPow.hPow",[Z,Z,Z]),C("Real",[])),C("Nat",[])),C("Real",[])),A(A(A(C("instHPow",[Z,Z]),C("Real",[])),C("Nat",[])),A(A(C("Monoid.toPow",[Z]),C("Real",[])),C("Real.instMonoid",[])))),B(2)),B(1))))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Real",[])),Lit(N(1))),A(A(C("One.toOfNat1",[Z]),C("Real",[])),C("Real.instOne",[])))),B(2)))))))',
        ),
        "EvolutionaryWayDynamics.V_key.eq_1": (
            "EvolutionaryWayDynamics.V_key",
            "",
            "∀ (γ gKey : Real), Eq.{1} (EvolutionaryWayDynamics.V_key γ gKey) (HDiv.hDiv.{0, 0, 0} gKey (HSub.hSub.{0, 0, 0} 1 γ))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(C("EvolutionaryWayDynamics.V_key",[]),B(1)),B(0))),A(A(A(A(A(A(C("HDiv.hDiv",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHDiv",[Z]),C("Real",[])),A(A(C("DivInvMonoid.toDiv",[Z]),C("Real",[])),C("Real.instDivInvMonoid",[])))),B(0)),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Real",[])),Lit(N(1))),A(A(C("One.toOfNat1",[Z]),C("Real",[])),C("Real.instOne",[])))),B(1))))))',
        ),
        "EvolutionaryWayDynamics.recoveryReserve.eq_1": (
            "EvolutionaryWayDynamics.recoveryReserve",
            "",
            "∀ (r₀ renew dExt dKey tTurn t : Real), Eq.{1} (EvolutionaryWayDynamics.recoveryReserve r₀ renew dExt dKey tTurn t) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} r₀ (HMul.hMul.{0, 0, 0} (min.{0} t tTurn) (HSub.hSub.{0, 0, 0} dExt renew))) (HMul.hMul.{0, 0, 0} (max.{0} (HSub.hSub.{0, 0, 0} t tTurn) 0) (HSub.hSub.{0, 0, 0} renew dKey)))",
            'Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),Pi(d,C("Real",[]),A(A(A(C("Eq",[S(Z)]),C("Real",[])),A(A(A(A(A(A(C("EvolutionaryWayDynamics.recoveryReserve",[]),B(5)),B(4)),B(3)),B(2)),B(1)),B(0))),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHAdd",[Z]),C("Real",[])),C("Real.instAdd",[]))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(5)),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),A(A(A(A(C("Min.min",[Z]),C("Real",[])),C("Real.instMin",[])),B(0)),B(1))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(3)),B(4))))),A(A(A(A(A(A(C("HMul.hMul",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHMul",[Z]),C("Real",[])),C("Real.instMul",[]))),A(A(A(A(C("Max.max",[Z]),C("Real",[])),C("Real.instMax",[])),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(0)),B(1))),A(A(A(C("OfNat.ofNat",[Z]),C("Real",[])),Lit(N(0))),A(A(C("Zero.toOfNat0",[Z]),C("Real",[])),C("Real.instZero",[]))))),A(A(A(A(A(A(C("HSub.hSub",[Z,Z,Z]),C("Real",[])),C("Real",[])),C("Real",[])),A(A(C("instHSub",[Z]),C("Real",[])),C("Real.instSub",[]))),B(4)),B(2)))))))))))',
        ),
    },
}

# Independently reviewed exact auxiliary-proof inventory (routed strictly under authored axiom policy,
# NEVER granted compiler axiom allowance and NEVER counted as paper theorems):
#   mod_name -> {full_const_name: (parent_user_name, level_params_csv, readable_pretty_type, kernel_expr_encoding, expected_axioms)}
PINNED_AUX_PROOF_INVENTORY: dict[str, dict[str, tuple[str, str, str, str, list[str]]]] = {
    "EvolutionaryWayCore": {},
    "EvolutionaryWayDynamics": {
        "EvolutionaryWayDynamics.AnytimeBound._proof_1": (
            "EvolutionaryWayDynamics.AnytimeBound",
            "",
            "Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 1 1)",
            'A(C("Nat.AtLeastTwo",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))',
            ["propext"],
        ),
        "EvolutionaryWayDynamics.AnytimeBound._proof_2": (
            "EvolutionaryWayDynamics.AnytimeBound",
            "",
            "Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 9 1)",
            'A(C("Nat.AtLeastTwo",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(9))),A(C("instOfNatNat",[]),Lit(N(9))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))',
            ["propext"],
        ),
        "EvolutionaryWayDynamics.ProbeSeparation._proof_1": (
            "EvolutionaryWayDynamics.ProbeSeparation",
            "",
            "Nat.AtLeastTwo (HAdd.hAdd.{0, 0, 0} 3 1)",
            'A(C("Nat.AtLeastTwo",[]),A(A(A(A(A(A(C("HAdd.hAdd",[Z,Z,Z]),C("Nat",[])),C("Nat",[])),C("Nat",[])),A(A(C("instHAdd",[Z]),C("Nat",[])),C("instAddNat",[]))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(3))),A(C("instOfNatNat",[]),Lit(N(3))))),A(A(A(C("OfNat.ofNat",[Z]),C("Nat",[])),Lit(N(1))),A(C("instOfNatNat",[]),Lit(N(1))))))',
            ["propext"],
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
    level_params, readable_pretty_type, alpha_canonical_kernel_expr_encoding)`."""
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
    if expected is None:
        return False
    exp_parent, exp_lps, exp_pretty, exp_kexpr, exp_axs = expected
    return (
        (parent_user, level_params, " ".join(pretty_type.split()), kernel_expr)
        == (exp_parent, exp_lps, exp_pretty, exp_kexpr)
        and axs == exp_axs
    )


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    expected_public_theorems: frozenset[str] | None = None,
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
          IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInductSameMod}}\\t{{parentIsDef}}\\t{{referencedByParent}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{parentUser}}\\t{{lpsStr}}\\t{{axStr}}\\t{{flatType}}\\t{{kernelExpr}}"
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
        auxiliary_proofs: dict[str, list[str]] = {}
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
            require(len(parts) == 15, f"Malformed AUDIT_CONST line: {line!r}")
            (_, kind, name, has_dr_str, parent_ind_str, parent_def_str,
             referenced_str, is_ext_str, is_impl_str, is_uns_str,
             parent_user, level_params, ax_str, pretty_type, kernel_expr) = parts
            total_env_constants += 1
            require(all(flag in ("true", "false") for flag in parts[3:10]), f"Malformed audit flags: {line!r}")
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
            parent_is_def = parent_def_str == "true"
            referenced_by_parent = referenced_str == "true"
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
            else:
                extra = set(axs) - set(allowed_authored)
                require(
                    not extra,
                    f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                )
                if is_pinned_aux_proof(
                    mod_name, name, kind, has_dr, parent_is_def, referenced_by_parent,
                    parent_user, level_params, pretty_type, kernel_expr, axs,
                ):
                    auxiliary_proofs[name] = axs
                elif (
                    kind == "theorem"
                    and parent_is_induct
                    and name in EXPECTED_STRUCT_PROP_PROJECTIONS.get(mod_name, frozenset())
                ):
                    authored_defs[name] = axs
                elif kind == "theorem":
                    authored_theorems[name] = axs
                else:
                    authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")
        unexpected = set(authored_theorems) - expected_theorems
        require(not unexpected, f"Unexpected authored theorems in {source_path.name}: {sorted(unexpected)}")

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
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) + list(auxiliary_proofs.values()) for a in axs}
            ),
            "auxiliary_proofs_under_authored_policy": dict(sorted(auxiliary_proofs.items())),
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
    )
    dyn_audit = compile_and_audit_module(
        dyn_path,
        "EvolutionaryWayDynamics",
        allowed_authored=STANDARD_AXIOMS,
        allowed_compiler=STANDARD_AXIOMS,
        forbidden_imports=DYNAMICS_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_DYNAMICS_THEOREMS,
        expected_public_theorems=EXPECTED_DYNAMICS_THEOREMS,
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
            "axiom_policy": "zero-axiom-authored (Init+Becoming transitive closure; compiler .mk.injEq reported transparently; zero transitive Mathlib/QuantumOperatorLayer/UniversalKernel)",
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
        "schema_version": 3,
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
        "total_authored_declarations": (
            core_audit["authored_theorem_count"]
            + core_audit["authored_def_and_type_count"]
            + dyn_audit["authored_theorem_count"]
            + dyn_audit["authored_def_and_type_count"]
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
