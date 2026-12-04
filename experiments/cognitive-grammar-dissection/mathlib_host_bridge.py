#!/usr/bin/env python3
"""Dual-Mode Automated Mathlib Host Bridge & Obligation Auditor (CGG v4.0).

Must run cleanly under `python3 -B -O` with ZERO `assert` statements.

Two strictly verified modes (zero swap-heavy Mathlib rebuilds):
  - Mode A (`LIVE_LEAN_COMPILE`):
      Compiles lightweight `lean-host-bridge/HostBridge.lean` directly against
      already-prebuilt `.olean`s (`OperationalSpace.RealScale`, `FiniteProbKrylov`,
      `KolmogorovCodes`, `CognitiveSubstrate`, `KernelUnification`) via `lean -j1`,
      and runs `Lean.collectAxioms` in a live Lean process (`5` `ZERO_AXIOM` obligations
      + `4` `LIVE_LEAN_COMPILE` Mathlib obligations + all `HostBridge.*` decls).
  - Mode B (`SEALED_RECEIPT_SHA256_VERIFIED`):
      Cryptographically verifies the remaining `35` Ring 2 & Ring 3 Mathlib
      obligations against `becoming-workspace`'s sealed `*-verification.json`
      receipts (`status == "passed"`, `toolchain == v4.30.0-rc2`, live `.lean`
      file SHA-256 == pinned receipt SHA-256, constant present in audited
      declarations, and per-constant `axioms <= {propext, Classical.choice, Quot.sound}`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
MAIN_REPO_ROOT = Path("/Users/ren/theories")
BECOMING_WS = MAIN_REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
LEAN_BIN = str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean")

STD3_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN = re.compile(
    r"(?<![\w'])\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)(?![\w'])"
    r"|#\s*(?:eval|print)(?![\w'])|\brun_cmd\b|\binitialize\b"
)

# 5 ZERO_AXIOM obligations + 39 Ring 2/3 Mathlib obligations (6 Mode A + 33 Mode B)
DEFAULT_OBLIGATIONS: list[dict[str, Any]] = [
    # --- Mode A: Representative ZERO_AXIOM obligations ---
    {"global_index": None, "mode": "LIVE_LEAN_COMPILE", "budget": "ZERO_AXIOM", "family": "CognitiveSubstrate", "constant": "CognitiveSubstrate.fieldFiber_eliminate_coef", "bridge_witness": "KernelUnification.unified_substrate_synthesis"},
    {"global_index": None, "mode": "LIVE_LEAN_COMPILE", "budget": "ZERO_AXIOM", "family": "CognitiveSubstrate", "constant": "CognitiveSubstrate.paced_margin_rises_strictly", "bridge_witness": "KernelUnification.unified_substrate_synthesis"},
    {"global_index": None, "mode": "LIVE_LEAN_COMPILE", "budget": "ZERO_AXIOM", "family": "CognitiveSubstrate", "constant": "CognitiveSubstrate.chaitin_sound_certifier_wall", "bridge_witness": "KernelUnification.unified_substrate_synthesis"},
    {"global_index": None, "mode": "LIVE_LEAN_COMPILE", "budget": "ZERO_AXIOM", "family": "CognitiveSubstrate", "constant": "CognitiveSubstrate.newman_confluence", "bridge_witness": "KernelUnification.unified_substrate_synthesis"},
    {"global_index": None, "mode": "LIVE_LEAN_COMPILE", "budget": "ZERO_AXIOM", "family": "KernelUnification", "constant": "KernelUnification.unified_substrate_synthesis", "bridge_witness": "KernelUnification.unified_substrate_synthesis"},
    # --- Mode A: Prebuilt Ring 2 Mathlib obligations (#048-#050, #061-#062, #088) ---
    {"global_index": 48, "mode": "LIVE_LEAN_COMPILE", "budget": "MATHLIB_STD3", "family": "FiniteProbKrylov", "constant": "FiniteProb.FinDist.ext", "bridge_witness": "HostBridge.discharge_finite_prob_krylov"},
    {"global_index": 49, "mode": "LIVE_LEAN_COMPILE", "budget": "MATHLIB_STD3", "family": "FiniteProbKrylov", "constant": "FiniteProb.tvDist_pushforward_le", "bridge_witness": "HostBridge.pushforward_satisfies_cgg_vdpi"},
    {"global_index": 50, "mode": "LIVE_LEAN_COMPILE", "budget": "MATHLIB_STD3", "family": "FiniteProbKrylov", "constant": "FiniteKrylov.krylovSub_stabilizes_from", "bridge_witness": "HostBridge.discharge_finite_prob_krylov"},
    {"global_index": 61, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "QuantumOperatorLayer", "module": "QuantumOperatorLayer.IncompatibleObservables", "receipt": "quantum-operator-layer/quantum-operator-layer-verification.json", "constant": "QuantumOperatorLayer.comm_def"},
    {"global_index": 62, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "QuantumOperatorLayer", "module": "QuantumOperatorLayer.IncompatibleObservables", "receipt": "quantum-operator-layer/quantum-operator-layer-verification.json", "constant": "QuantumOperatorLayer.plusState_mat_eq"},
    {"global_index": 88, "mode": "LIVE_LEAN_COMPILE", "budget": "MATHLIB_STD3", "family": "KolmogorovCodes", "constant": "KolmogorovCodes.exists_universal_of", "bridge_witness": "HostBridge.kolmogorov_universal_in_cgg_fiber"},
    # --- Mode B: OperationalSpace (#037-#039, #067-#068) ---
    {"global_index": 37, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "OperationalSpace", "module": "OperationalSpace.Base", "receipt": "operational-space/operational-space-verification.json", "constant": "OperationalSpace.BaseNormSpace.splitSet_nonempty"},
    {"global_index": 38, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "OperationalSpace", "module": "OperationalSpace.Base", "receipt": "operational-space/operational-space-verification.json", "constant": "OperationalSpace.BaseNormSpace.baseNorm_sub_le"},
    {"global_index": 39, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "OperationalSpace", "module": "OperationalSpace.Base", "receipt": "operational-space/operational-space-verification.json", "constant": "OperationalSpace.BaseNormSpace.baseDist_triangle"},
    {"global_index": 67, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "OperationalSpace", "module": "OperationalSpace.Base", "receipt": "operational-space/operational-space-verification.json", "constant": "OperationalSpace.ContractiveTube.toViabilityInvariant"},
    {"global_index": 68, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "OperationalSpace", "module": "OperationalSpace.Base", "receipt": "operational-space/operational-space-verification.json", "constant": "OperationalSpace.ContractiveTube.certifies_kernel"},
    # --- Mode B: LayerJoins (#040-#047) ---
    {"global_index": 40, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.fin2_real_isPosSemidef"},
    {"global_index": 41, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.pauliPlane_psd"},
    {"global_index": 42, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.unsharpTableAt_isPosSemidef"},
    {"global_index": 43, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.unsharpTableAt_row"},
    {"global_index": 44, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.unsharpTableAt_col"},
    {"global_index": 45, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.cell_trace_bound"},
    {"global_index": 46, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.PauliCompatibility", "receipt": "layer-joins/pauli-compatibility-verification.json", "constant": "LayerJoins.unsharp_xz_joint_iff"},
    {"global_index": 47, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "LayerJoins", "module": "LayerJoins.Dephasing", "receipt": "layer-joins/dephasing-verification.json", "constant": "LayerJoins.pinch_apply"},
    # --- Mode B: MovingFeatureCone (#051-#053) ---
    {"global_index": 51, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "MovingFeatureCone", "module": "MovingFeatureCone", "receipt": "moving-feature-cone/moving-feature-cone-verification.json", "constant": "Becoming.MovingFeatureCone.ep_implies_fp"},
    {"global_index": 52, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "MovingFeatureCone", "module": "MovingFeatureCone", "receipt": "moving-feature-cone/moving-feature-cone-verification.json", "constant": "Becoming.MovingFeatureCone.top_cone_iff"},
    {"global_index": 53, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "MovingFeatureCone", "module": "MovingFeatureCone", "receipt": "moving-feature-cone/moving-feature-cone-verification.json", "constant": "Becoming.MovingFeatureCone.fp_sandwich"},
    # --- Mode B: ProbabilisticLearning (#054-#058) ---
    {"global_index": 54, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "ProbabilisticLearning", "module": "ProbabilisticLearning.Hedge", "receipt": "probabilistic-learning/hedge-verification.json", "constant": "ProbabilisticLearning.Hedge.finite_log_moment_le"},
    {"global_index": 55, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "ProbabilisticLearning", "module": "ProbabilisticLearning.Hedge", "receipt": "probabilistic-learning/hedge-verification.json", "constant": "ProbabilisticLearning.Hedge.expertLaw_prior"},
    {"global_index": 56, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "ProbabilisticLearning", "module": "ProbabilisticLearning.Hedge", "receipt": "probabilistic-learning/hedge-verification.json", "constant": "ProbabilisticLearning.Hedge.comparator_le"},
    {"global_index": 57, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "ProbabilisticLearning", "module": "ProbabilisticLearning.Hedge", "receipt": "probabilistic-learning/hedge-verification.json", "constant": "ProbabilisticLearning.Hedge.rate_minimum"},
    {"global_index": 58, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "ProbabilisticLearning", "module": "ProbabilisticLearning.Hedge", "receipt": "probabilistic-learning/hedge-verification.json", "constant": "ProbabilisticLearning.Hedge.expected_next_loss"},
    # --- Mode B: PassThrough (#059-#060) ---
    {"global_index": 59, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "PassThrough", "module": "PassThrough.OperationalDichotomy", "receipt": "pass-through/pass-through-verification.json", "constant": "PassThrough.residualChannel_apply"},
    {"global_index": 60, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "PassThrough", "module": "PassThrough.OperationalDichotomy", "receipt": "pass-through/pass-through-verification.json", "constant": "PassThrough.prod_one_sub_ge_one_sub_sum"},
    # --- Mode B: UmegakiDPI (#063-#064) ---
    {"global_index": 63, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "UmegakiDPI", "module": "UmegakiDPI.Core", "receipt": "umegaki-dpi/umegaki-dpi-verification.json", "constant": "QuantumOperatorLayer.complex_norm_sq_eq_mul_star"},
    {"global_index": 64, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "UmegakiDPI", "module": "UmegakiDPI.Core", "receipt": "umegaki-dpi/umegaki-dpi-verification.json", "constant": "UmegakiDPI.supportLe_self"},
    # --- Mode B: FreeEnergy & PerronGap (#082-#083, #085-#086) ---
    {"global_index": 82, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "FreeEnergy", "module": "FreeEnergyReals", "receipt": "free-energy/free-energy-reals-verification.json", "constant": "Becoming.FreeEnergy.freeEnergy_eq_divergence"},
    {"global_index": 83, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "FreeEnergy", "module": "FreeEnergyReals", "receipt": "free-energy/free-energy-reals-verification.json", "constant": "Becoming.FreeEnergy.freeEnergy_eq_energy_sub_entropy"},
    {"global_index": 85, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "PerronGap", "module": "Representation.PerronGap", "receipt": "representation/perron-gap-verification.json", "constant": "Becoming.Representation.PerronGap.card_mul_le_one"},
    {"global_index": 86, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "PerronGap", "module": "Representation.PerronGap", "receipt": "representation/perron-gap-verification.json", "constant": "Becoming.Representation.PerronGap.exists_left_eigen"},
    # --- Mode B: Ring 3 Physics (#106, #110, #111, #122) ---
    {"global_index": 106, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "CausalSpaceProjection", "module": "CausalSpaceProjection", "receipt": "causal-space-projection/causal-space-projection-verification.json", "constant": "CausalSpaceProjection.causalSpaceProjectionLaw_inhabited"},
    {"global_index": 110, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "InevitableLaws", "module": "InevitableLaws", "receipt": "inevitable-laws/inevitable-laws-verification.json", "constant": "InevitableLaws.mean_energy_readout_situational_for_entropy"},
    {"global_index": 111, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "InevitableLaws", "module": "InevitableLaws", "receipt": "inevitable-laws/inevitable-laws-verification.json", "constant": "InevitableLaws.validReducedStateLaw_hold"},
    {"global_index": 122, "mode": "SEALED_RECEIPT_SHA256_VERIFIED", "budget": "MATHLIB_STD3", "family": "CausalFlowPhysics", "module": "CausalFlowPhysics", "receipt": "causal-flow-physics/causal-flow-physics-verification.json", "constant": "CausalFlowPhysics.mixedTrace_isolated"},
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def strip_comments(source: str) -> str:
    pieces: list[str] = []
    i = 0
    depth = 0
    in_str = False
    while i < len(source):
        pair = source[i : i + 2]
        ch = source[i]
        if depth > 0:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    pieces.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < len(source):
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if pair == "--":
            nl = source.find("\n", i)
            i = len(source) if nl == -1 else nl
            continue
        if pair == "/-":
            depth = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        pieces.append(ch)
        i += 1
    return "".join(pieces)


def build_host_lean_path(extra_paths: list[Path] | None = None) -> list[Path]:
    pkgs = BECOMING_WS / ".lake/packages"
    candidates = [
        *(extra_paths or []),
        HERE / "lean-host-bridge/build/lib/lean",
        HERE / "lean-unification/build/lib/lean",
        HERE / "lean/.lake/build/lib/lean",
        BECOMING_WS / "cognitive-grammar/.lake/build/lib/lean",
        MAIN_REPO_ROOT / "experiments/cognitive-grammar-alignment/lean/.lake/build/lib/lean",
        BECOMING_WS / ".lake/build/lib/lean",
    ]
    if pkgs.exists():
        for pkg in sorted(pkgs.iterdir()):
            lib = pkg / ".lake/build/lib/lean"
            if lib.exists():
                candidates.append(lib)
    return [p for p in candidates if p.exists()]


def build_host_bridge_olean(
    src_path: Path,
    out_dir: Path,
    extra_lean_paths: list[Path] | None = None,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    if not src_path.exists():
        return False, [f"Missing Lean source {src_path}"]
    stripped = strip_comments(src_path.read_text(encoding="utf-8"))
    bad = FORBIDDEN.search(stripped)
    if bad:
        return False, [f"Forbidden token '{bad.group(0)}' in {src_path.name}"]

    mod_name = src_path.stem
    lib_dir = out_dir / "lib" / "lean"
    lib_dir.mkdir(parents=True, exist_ok=True)
    olean = lib_dir / f"{mod_name}.olean"
    ilean = lib_dir / f"{mod_name}.ilean"

    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(str(p) for p in build_host_lean_path([lib_dir, *(extra_lean_paths or [])]))
    comp = subprocess.run(
        [LEAN_BIN, "-j1", "-DwarningAsError=true", "-o", str(olean), "-i", str(ilean), str(src_path)],
        cwd=src_path.parent,
        env=env,
        capture_output=True,
        text=True,
    )
    if comp.returncode != 0:
        return False, [f"Lean compile failed for {src_path.name}:\n{comp.stdout}\n{comp.stderr}"]
    return True, []


def audit_mode_a_live(
    import_modules: list[str],
    obligations: list[dict[str, Any]],
    extra_lean_paths: list[Path] | None = None,
    audit_root_module: str | None = "HostBridge",
) -> tuple[bool, dict[str, Any]]:
    errors: list[str] = []
    targets = sorted(
        {item["constant"] for item in obligations}
        | {item["bridge_witness"] for item in obligations if item.get("bridge_witness")}
    )
    lean_script_lines = [
        f"import {m}"
        for m in ["Lean.Elab.Command", "Lean.Util.CollectAxioms", "Lean.Data.Json", *import_modules]
    ]
    target_lits = ", ".join("`" + t for t in targets)
    lean_script_lines.extend(["open Lean in", "run_cmd do", "  let env ← getEnv"])
    if audit_root_module:
        lean_script_lines.extend([
            "  for i in [:env.header.moduleNames.size] do",
            "    let mod := env.header.moduleNames[i]!",
            f"    unless mod.getRoot == `{audit_root_module} do continue",
            "    if h : i < env.header.moduleData.size then",
            "      for name in env.header.moduleData[i].constNames do",
            "        let some cinfo := env.find? name | throwError \"missing constant: {name}\"",
            "        if cinfo.isUnsafe then throwError \"unsafe declaration: {name}\"",
            "        let axs ← collectAxioms name",
            "        let row := Json.arr #[toJson mod.toString, toJson name.toString, toJson (axs.map Name.toString)]",
            "        IO.println (\"HOSTDECL \" ++ row.compress)",
        ])
    lean_script_lines.extend([
        f"  let targets : List Name := [{target_lits}]",
        "  for n in targets do",
        "    match env.find? n with",
        "    | none =>",
        "      let row := Json.arr #[toJson n.toString, toJson false, Json.arr #[]]",
        "      IO.println (\"TARGET \" ++ row.compress)",
        "    | some cinfo =>",
        "      let axs ← collectAxioms n",
        "      let row := Json.arr #[toJson n.toString, toJson (!cinfo.isUnsafe), toJson (axs.map Name.toString)]",
        "      IO.println (\"TARGET \" ++ row.compress)",
    ])
    lean_script = "\n".join(lean_script_lines) + "\n"

    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(str(p) for p in build_host_lean_path(extra_lean_paths))
    res = subprocess.run(
        [LEAN_BIN, "--stdin"],
        cwd=HERE,
        env=env,
        input=lean_script,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        return False, {"status": "FAIL", "errors": [f"Lean stdin audit failed:\n{res.stdout}\n{res.stderr}"]}

    host_decls: list[dict[str, Any]] = []
    target_info: dict[str, dict[str, Any]] = {}
    host_axiom_violations: list[dict[str, Any]] = []

    for line in res.stdout.splitlines():
        if line.startswith("HOSTDECL "):
            mod, name, axs = json.loads(line[9:])
            host_decls.append({"module": mod, "name": name, "axioms": axs})
            bad_ax = [a for a in axs if a not in STD3_AXIOMS]
            if bad_ax:
                host_axiom_violations.append({"name": name, "bad_axioms": bad_ax, "axioms": axs})
        elif line.startswith("TARGET "):
            name, safe_found, axs = json.loads(line[7:])
            target_info[name] = {"safe_found": bool(safe_found), "axioms": axs}

    if host_axiom_violations:
        errors.append(f"Host declarations exceed Std 3 axioms: {host_axiom_violations[:5]}")

    receipts: list[dict[str, Any]] = []
    for ob in obligations:
        cname = ob["constant"]
        wname = ob.get("bridge_witness")
        budget = ob["budget"]
        c_res = target_info.get(cname, {"safe_found": False, "axioms": []})
        w_res = target_info.get(wname, {"safe_found": False, "axioms": []}) if wname else {"safe_found": True, "axioms": []}

        ob_errors: list[str] = []
        if not c_res["safe_found"]:
            ob_errors.append(f"Constant missing or unsafe: {cname}")
        if wname and not w_res["safe_found"]:
            ob_errors.append(f"Bridge witness missing or unsafe: {wname}")

        axs = c_res["axioms"]
        w_axs = w_res["axioms"]
        if budget == "ZERO_AXIOM":
            if axs:
                ob_errors.append(f"ZERO_AXIOM violated on {cname}: {axs}")
            if wname and w_axs:
                ob_errors.append(f"ZERO_AXIOM violated on witness {wname}: {w_axs}")
        elif budget == "MATHLIB_STD3":
            bad_c = [a for a in axs if a not in STD3_AXIOMS]
            bad_w = [a for a in w_axs if a not in STD3_AXIOMS]
            if bad_c:
                ob_errors.append(f"STD3 violated on {cname}: {bad_c}")
            if wname and bad_w:
                ob_errors.append(f"STD3 violated on witness {wname}: {bad_w}")
        else:
            ob_errors.append(f"Unknown budget {budget}")

        if ob_errors:
            errors.extend(ob_errors)
        receipts.append({
            "global_index": ob.get("global_index"),
            "family": ob.get("family"),
            "verification_mode": "LIVE_LEAN_COMPILE",
            "constant": cname,
            "bridge_witness": wname,
            "budget": budget,
            "axioms": axs,
            "witness_axioms": w_axs if wname else None,
            "status": "VERIFIED" if not ob_errors else "REJECTED",
            "errors": ob_errors,
        })

    return (len(errors) == 0), {
        "host_declarations_count": len(host_decls),
        "host_axiom_violations": host_axiom_violations,
        "obligations": receipts,
        "errors": errors,
    }


def _resolve_bw_source_path(raw_path: str, receipt_dir: Path | None = None) -> Path:
    p = Path(raw_path)
    if p.is_absolute():
        return p
    if (BECOMING_WS / p).is_file():
        return BECOMING_WS / p
    if receipt_dir is not None and (receipt_dir / p).is_file():
        return receipt_dir / p
    return BECOMING_WS / p


def verify_mode_b_obligation(
    ob: dict[str, Any],
    receipt_cache: dict[Path, dict[str, Any]],
    source_override: Path | None = None,
) -> dict[str, Any]:
    """Verify a Mode B obligation against a sealed becoming-workspace verification JSON + live SHA-256."""
    rel_receipt = ob["receipt"]
    rpath = BECOMING_WS / rel_receipt
    mod_name = ob["module"]
    cname = ob["constant"]
    ob_errors: list[str] = []
    axs: list[str] = []
    src_sha_live = ""
    src_sha_pinned = ""

    if not rpath.is_file():
        ob_errors.append(f"Missing sealed receipt: {rel_receipt}")
    else:
        if rpath not in receipt_cache:
            receipt_cache[rpath] = json.loads(rpath.read_text(encoding="utf-8"))
        rec = receipt_cache[rpath]
        if rec.get("status") != "passed":
            ob_errors.append(f"Sealed receipt {rel_receipt} status={rec.get('status')!r} != 'passed'")
        if rec.get("toolchain") != TOOLCHAIN:
            ob_errors.append(f"Sealed receipt {rel_receipt} toolchain={rec.get('toolchain')!r} != {TOOLCHAIN!r}")

        modules_field = rec.get("modules")
        raw_src = None
        if isinstance(modules_field, list):
            src_sha_pinned = (rec.get("source_sha256") or {}).get(mod_name, "")
            raw_src = (rec.get("source_paths") or {}).get(mod_name)
            match = [m for m in modules_field if m.get("module") == mod_name]
            if not match:
                ob_errors.append(f"Module {mod_name} missing from {rel_receipt} modules list")
            else:
                mrec = match[0]
                ax_map = mrec.get("axiom_dependencies") or {}
                if cname not in ax_map:
                    ob_errors.append(f"Constant {cname} missing from axiom_dependencies in {rel_receipt}")
                else:
                    axs = list(ax_map[cname])
        elif isinstance(modules_field, dict):
            mrec = modules_field.get(mod_name)
            if not mrec:
                ob_errors.append(f"Module {mod_name} missing from {rel_receipt} modules dict")
            else:
                src_sha_pinned = mrec.get("sha256") or (rec.get("source_sha256") or {}).get(mod_name, "")
                raw_src = mrec.get("file") or (rec.get("source_paths") or {}).get(mod_name)
                authored = mrec.get("authored") or {}
                if cname not in authored:
                    ob_errors.append(f"Constant {cname} missing from authored dict in {rel_receipt}")
                else:
                    axs = list(authored[cname].get("axioms") or [])
        else:
            ob_errors.append(f"Unexpected modules format in {rel_receipt}")

        src_path = source_override if source_override is not None else (
            _resolve_bw_source_path(raw_src, rpath.parent) if raw_src else None
        )
        if src_path is None or not src_path.is_file():
            ob_errors.append(f"Missing live source file for {mod_name}: {src_path}")
        elif not src_sha_pinned:
            ob_errors.append(f"Missing pinned SHA-256 for {mod_name} in {rel_receipt}")
        else:
            src_sha_live = sha256_file(src_path)
            if src_sha_live != src_sha_pinned:
                ob_errors.append(
                    f"Source SHA-256 drift on {mod_name}: live={src_sha_live[:12]} != receipt={src_sha_pinned[:12]}"
                )

        bad_ax = [a for a in axs if a not in STD3_AXIOMS]
        if bad_ax:
            ob_errors.append(f"STD3 axiom budget violated on {cname}: {bad_ax}")

    return {
        "global_index": ob.get("global_index"),
        "family": ob.get("family"),
        "verification_mode": "SEALED_RECEIPT_SHA256_VERIFIED",
        "module": mod_name,
        "receipt_path": f"experiments/integrated-correction/general-framework/generative-basis/lean/{rel_receipt}",
        "constant": cname,
        "bridge_witness": None,
        "budget": ob["budget"],
        "axioms": axs,
        "source_sha256_verified": (bool(src_sha_live) and src_sha_live == src_sha_pinned),
        "source_sha256": src_sha_live or None,
        "status": "VERIFIED" if not ob_errors else "REJECTED",
        "errors": ob_errors,
    }


def run_host_bridge(write_receipt: bool = False, skip_compile: bool = False) -> tuple[bool, dict[str, Any]]:
    host_src = HERE / "lean-host-bridge" / "HostBridge.lean"
    host_out = HERE / "lean-host-bridge" / "build"
    olean = host_out / "lib" / "lean" / f"{host_src.stem}.olean"

    need_compile = not skip_compile or not olean.exists()
    if skip_compile and olean.exists():
        if olean.stat().st_mtime < host_src.stat().st_mtime:
            need_compile = True

    if need_compile:
        ok_comp, comp_errors = build_host_bridge_olean(host_src, host_out)
    else:
        if not host_src.exists():
            ok_comp, comp_errors = False, [f"Missing Lean source {host_src}"]
        else:
            stripped = strip_comments(host_src.read_text(encoding="utf-8"))
            bad = FORBIDDEN.search(stripped)
            if bad:
                ok_comp, comp_errors = False, [f"Forbidden token '{bad.group(0)}' in {host_src.name}"]
            else:
                ok_comp, comp_errors = True, []
    if not ok_comp:
        return False, {
            "schema_version": "1.0.0",
            "bridge": "DualModeMathlibHostBridge",
            "toolchain": TOOLCHAIN,
            "status": "FAIL",
            "firewall1_status": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "errors": comp_errors,
        }

    mode_a_obs = [ob for ob in DEFAULT_OBLIGATIONS if ob["mode"] == "LIVE_LEAN_COMPILE"]
    mode_b_obs = [ob for ob in DEFAULT_OBLIGATIONS if ob["mode"] == "SEALED_RECEIPT_SHA256_VERIFIED"]

    ok_a, data_a = audit_mode_a_live(
        import_modules=["HostBridge"],
        obligations=mode_a_obs,
        extra_lean_paths=[host_out / "lib" / "lean"],
        audit_root_module="HostBridge",
    )

    receipt_cache: dict[Path, dict[str, Any]] = {}
    mode_b_results = [verify_mode_b_obligation(ob, receipt_cache) for ob in mode_b_obs]
    errors_b = [err for res in mode_b_results for err in res["errors"]]

    all_obs = data_a.get("obligations", []) + mode_b_results
    all_errors = list(data_a.get("errors", [])) + errors_b
    ok_all = ok_a and (len(errors_b) == 0)
    status = "PASS" if ok_all else "FAIL"

    live_mathlib = sum(
        1 for r in all_obs
        if r["status"] == "VERIFIED" and r["budget"] == "MATHLIB_STD3" and r["verification_mode"] == "LIVE_LEAN_COMPILE"
    )
    sealed_mathlib = sum(
        1 for r in all_obs
        if r["status"] == "VERIFIED" and r["budget"] == "MATHLIB_STD3" and r["verification_mode"] == "SEALED_RECEIPT_SHA256_VERIFIED"
    )
    zero_ax_cnt = sum(
        1 for r in all_obs if r["status"] == "VERIFIED" and r["budget"] == "ZERO_AXIOM"
    )

    receipt = {
        "schema_version": "1.0.0",
        "bridge": "DualModeMathlibHostBridge",
        "toolchain": TOOLCHAIN,
        "status": status,
        "firewall1_status": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "firewall2_status": "PARAM_INDEP_PRESERVED",
        "host_declarations_count": data_a.get("host_declarations_count", 0),
        "host_axiom_violations": data_a.get("host_axiom_violations", []),
        "obligations_total": len(all_obs),
        "obligations_verified": sum(1 for r in all_obs if r["status"] == "VERIFIED"),
        "live_lean_compiled_mathlib_count": live_mathlib,
        "sealed_receipt_verified_mathlib_count": sealed_mathlib,
        "mathlib_discharged_count": live_mathlib + sealed_mathlib,
        "zero_axiom_verified_count": zero_ax_cnt,
        "sha256": {
            "lean-host-bridge/HostBridge.lean": sha256_file(host_src),
        },
        "obligations": all_obs,
        "errors": all_errors,
    }
    if write_receipt and status == "PASS":
        (HERE / "host_bridge_receipt.json").write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    return ok_all, receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Dual-Mode Mathlib Host Bridge verification.")
    parser.add_argument("--write-receipt", action="store_true")
    parser.add_argument("--skip-compile", action="store_true")
    args = parser.parse_args(argv)
    ok, receipt = run_host_bridge(write_receipt=args.write_receipt, skip_compile=args.skip_compile)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
