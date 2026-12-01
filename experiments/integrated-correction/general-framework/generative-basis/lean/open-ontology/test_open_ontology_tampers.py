#!/usr/bin/env python3
"""AI-written (28 November 2026) unified positive-control, probe-positive-control, axiom, hygiene,
proof-body Rule 9 join, and localized 20-tamper audit suite for `#23 OpenOntology`.

Pure stdlib + repo helpers, safe under `python3 -B -O` (uses explicit RuntimeError checks, never assert).
Runs all module positive controls, appended-probe positive controls, axiom checks, Rule 9 proof-body
checks, and 20 negative tamper compilations in isolated temporary directories without modifying
`PACKAGE_DIR/.build`. Returns a structured JSON-serializable report dict persisted by
`check_open_ontology.py`.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

PACKAGE_DIR = Path(__file__).resolve().parent
LEAN_WS = PACKAGE_DIR.parent
BECOMING_DIR = LEAN_WS / "becoming"
if str(PACKAGE_DIR) not in sys.path:
    sys.path.insert(0, str(PACKAGE_DIR))
if str(LEAN_WS) not in sys.path:
    sys.path.insert(0, str(LEAN_WS))
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402
import check_open_ontology as checker  # noqa: E402

PKG_SRC_DIR = PACKAGE_DIR / "OpenOntology"
MODULES = (
    ("OpenOntology.Core", PKG_SRC_DIR / "Core.lean"),
    ("OpenOntology.ScaleCondensation", PKG_SRC_DIR / "ScaleCondensation.lean"),
    ("OpenOntology.ContinuousCondensation", PKG_SRC_DIR / "ContinuousCondensation.lean"),
    ("OpenOntology.OperatorTower", PKG_SRC_DIR / "OperatorTower.lean"),
    ("OpenOntology.CrossLayerCondensation", PKG_SRC_DIR / "CrossLayerCondensation.lean"),
    ("OpenOntology", PACKAGE_DIR / "OpenOntology.lean"),
)
NON_ROOT_MODULES = MODULES[:5]
CORE_ONLY_MODULES = frozenset({
    "OpenOntology.Core",
    "OpenOntology.ScaleCondensation",
})
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise RuntimeError(str(msg) if msg else "OpenOntology tamper/hygiene check failed")


def scan_source_hygiene(label: str, src: str) -> None:
    stripped = mc.strict_code_only(src)
    for kw in (
        "sorry",
        "admit",
        "native_decide",
        "private",
        "lemma",
        "class",
        "axiom",
        "opaque",
        "unsafe",
        "implemented_by",
        "run_cmd",
        "elab",
        "elab_rules",
        "macro",
        "macro_rules",
    ):
        require(not re.search(rf"\b{kw}\b", stripped), f"[{label}] Forbidden Lean keyword `{kw}` found")
    require("debug.skipKernelTC" not in stripped, f"[{label}] Forbidden `debug.skipKernelTC` found")
    require(
        not re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:scoped|local)?\s*instance\b(?:\s*[:(\[{])", stripped),
        f"[{label}] Unnamed `instance` found",
    )
    if label == "OpenOntology":
        for idx, line in enumerate(stripped.splitlines(), start=1):
            s = line.strip()
            if not s or s.startswith("import "):
                continue
            require(False, f"[{label}] Root barrel must be import-only (line {idx}: {s!r})")
        return
    reg = mc.strict_scan(src, label)
    bad_decls = [
        item["name"]
        for item in reg
        if any(word in core.MARKET_WORDS for word in core.name_words(item["name"]))
    ]
    require(not bad_decls, f"[{label}] Forbidden market words in declaration names: {bad_decls}")


def run_positive_control(
    mod_name: str,
    src_path: Path,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> dict:
    """Compile the UNMUTATED module copy in the exact same temp-file harness used by tampers."""
    src = src_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as td:
        ctrl_file = Path(td) / src_path.name
        ctrl_file.write_text(src, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(ctrl_file)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    combined = (res.stdout + "\n" + res.stderr).strip()
    require(
        res.returncode == 0 and combined == "",
        f"Positive control FAILED for unmutated {mod_name} (exit={res.returncode}):\n{combined}",
    )
    return {
        "module": mod_name,
        "source": src_path.name,
        "exit": res.returncode,
        "clean_output": True,
        "passed": True,
    }


def append_before_end_marker(src: str, end_marker: str, snippet: str, label: str) -> str:
    require(end_marker in src, f"End marker missing for {label}: {end_marker!r}")
    idx = src.rfind(end_marker)
    return src[:idx] + "\n" + snippet.strip() + "\n\n" + src[idx:]


def run_probe_positive_control(
    spec: dict,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> dict:
    """Verify the UNMUTATED appended probe compiles cleanly (exit == 0, empty output) before tampering."""
    name = spec["name"]
    mod_name = spec["module"]
    src_path: Path = spec["src_path"]
    target_decl = spec["target_decl"]
    src = src_path.read_text(encoding="utf-8")
    probe_src = append_before_end_marker(src, spec["end_marker"], spec["positive_snippet"], name)
    line_min, line_max = locate_decl_line_span(probe_src, target_decl)
    with tempfile.TemporaryDirectory() as td:
        ctrl_file = Path(td) / src_path.name
        ctrl_file.write_text(probe_src, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(ctrl_file)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    combined = (res.stdout + "\n" + res.stderr).strip()
    require(
        res.returncode == 0 and combined == "",
        f"Appended-probe positive control FAILED for {name} (`{target_decl}`, exit={res.returncode}):\n{combined}",
    )
    return {
        "name": name,
        "module": mod_name,
        "target_decl": target_decl,
        "target_line_span": [line_min, line_max],
        "exit": res.returncode,
        "clean_output": True,
        "passed": True,
    }


def audit_module_axioms_exact(
    mod_name: str,
    src: str,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> dict:
    if mod_name == "OpenOntology":
        return {"theorems": 0, "declarations": 0, "with_axioms": {}}
    reg = mc.strict_scan(src, mod_name)
    full_names: list[tuple[str, str]] = [(item["kind"], item["name"]) for item in reg]
    items_lit = ", ".join(f'("{kind}", `{fqn})' for kind, fqn in full_names)
    audit_lines = [
        "import Lean",
        f"import {mod_name}",
        "open Lean Elab Command",
        f"def auditItems : Array (String × Name) := #[{items_lit}]",
        "#eval show CommandElabM Unit from do",
        "  for (kind, fqn) in auditItems do",
        "    let axs ← liftCoreM <| Lean.collectAxioms fqn",
        '    IO.println s!"AXIOM_ROW\\t{kind}\\t{fqn}\\t{axs.toList}"',
    ]

    with tempfile.TemporaryDirectory() as td:
        audit_file = Path(td) / (mod_name.replace(".", "_") + "_AxiomAudit.lean")
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(audit_file)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    require(res.returncode == 0, f"Axiom audit failed for {mod_name}:\n{res.stderr}\n{res.stdout}")

    found_rows: dict[str, tuple[str, list[str]]] = {}
    for line in res.stdout.splitlines():
        if not line.startswith("AXIOM_ROW\t"):
            continue
        _, kind, fqn, raw_axs = line.split("\t", 3)
        axs = [a.strip() for a in raw_axs.strip("[] ").split(",") if a.strip()]
        found_rows[fqn] = (kind, axs)

    require(
        len(found_rows) == len(full_names),
        f"[{mod_name}] AXIOM_ROW count mismatch: expected {len(full_names)}, got {len(found_rows)}",
    )
    thms = 0
    with_axioms: dict[str, list[str]] = {}
    for _, fqn in full_names:
        kind, axs = found_rows[fqn]
        if kind == "theorem":
            thms += 1
        if axs:
            with_axioms[fqn] = axs
        if mod_name in CORE_ONLY_MODULES:
            require(not axs, f"[{mod_name}] L1 Core authored decl {fqn} must have 0 axioms; got {axs}")
        else:
            require(set(axs).issubset(STANDARD_AXIOMS), f"[{mod_name}] Non-standard axioms in {fqn}: {axs}")

    return {"theorems": thms, "declarations": len(full_names), "with_axioms": with_axioms}


def locate_decl_line_span(src: str, decl_name: str) -> tuple[int, int]:
    """Return 1-based inclusive (start_line, end_line) of top-level declaration `decl_name` in `src`."""
    lines = src.splitlines()
    decl_pat = re.compile(
        rf"^\s*(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|inductive|instance)\s+{re.escape(decl_name)}\b"
    )
    next_decl_pat = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|inductive|instance|end\s+|/-!)"
    )
    start: int | None = None
    for idx, line in enumerate(lines, start=1):
        if decl_pat.search(line):
            start = idx
            break
    if start is None:
        raise RuntimeError(f"Could not locate target declaration `{decl_name}` in mutated source")
    end = len(lines)
    for idx in range(start + 1, len(lines) + 1):
        if next_decl_pat.match(lines[idx - 1]):
            end = idx - 1
            break
    return start, end


def run_negative_tamper(
    spec: dict,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> dict:
    name = spec["name"]
    mod_name = spec["module"]
    src_path: Path = spec["src_path"]
    target_decl = spec["target_decl"]
    mode = spec["mode"]
    src = src_path.read_text(encoding="utf-8")

    if mode == "replace":
        target = spec["target"]
        replacement = spec["replacement"]
        require(target in src, f"Tamper target missing for {name} in {src_path.name}: {target!r}")
        mutated = src.replace(target, replacement, 1)
        require(mutated != src, f"Tamper replacement was a no-op for {name}")
        line_min, line_max = locate_decl_line_span(mutated, target_decl)
    elif mode == "append_probe_replace":
        pos_snippet = spec["positive_snippet"]
        target = spec["target"]
        replacement = spec["replacement"]
        require(target in pos_snippet, f"Probe tamper target missing for {name}: {target!r}")
        mut_snippet = pos_snippet.replace(target, replacement, 1)
        require(mut_snippet != pos_snippet, f"Probe tamper replacement was a no-op for {name}")
        mutated = append_before_end_marker(src, spec["end_marker"], mut_snippet, name)
        line_min, line_max = locate_decl_line_span(mutated, target_decl)
    else:
        raise RuntimeError(f"Unknown tamper mode for {name}: {mode!r}")

    with tempfile.TemporaryDirectory() as td:
        mut_file = Path(td) / src_path.name
        mut_file.write_text(mutated, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(mut_file)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    combined = res.stdout + "\n" + res.stderr
    require(res.returncode != 0, f"Tamper {name} unexpectedly compiled cleanly!")
    # Match both plain `error:` and Lean 4 named errors like `error(lean.unknownIdentifier):`
    err_matches = list(
        re.finditer(
            rf"{re.escape(mut_file.name)}:(\d+):(\d+):\s*(error(?:\([^)]*\))?:[^\n]*)",
            combined,
        )
    )
    require(
        len(err_matches) > 0,
        f"Tamper {name} failed without a Lean diagnostic inside {mut_file.name}:\n{combined}",
    )
    for infra_err in (
        "unknown module prefix",
        "bad import",
        "no such file or directory",
        "file not found",
        "cannot evaluate",
        "environment already contains",
        "Traceback",
    ):
        require(
            infra_err.lower() not in combined.lower(),
            f"Tamper {name} failed due to infra error ({infra_err}):\n{combined}",
        )
    first_match = err_matches[0]
    first_err_line = int(first_match.group(1))
    first_err_col = int(first_match.group(2))
    first_err_full = first_match.group(3).strip()
    require(
        line_min <= first_err_line <= line_max,
        f"Tamper {name} failed OUTSIDE target `{target_decl}` (lines {line_min}-{line_max}): "
        f"first error at line {first_err_line}:{first_err_col}: {first_err_full}\n{combined}",
    )
    return {
        "name": name,
        "module": mod_name,
        "target_decl": target_decl,
        "mode": mode,
        "mutation_summary": spec["mutation_summary"],
        "target_line_span": [line_min, line_max],
        "first_error_line": first_err_line,
        "first_diagnostic": f"{mut_file.name}:{first_err_line}:{first_err_col}: {first_err_full}",
        "exit": res.returncode,
        "passed": True,
    }


def tamper_specs() -> list[dict]:
    path_core = MODULES[0][1]
    path_cond = MODULES[1][1]
    path_cont = MODULES[2][1]
    path_op = MODULES[3][1]
    path_pt = MODULES[4][1]
    return [
        # T1-T6: OpenOntology/Core.lean
        {
            "name": "T1_drop_proj_source_in_source_obligation",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "append_probe_replace",
            "end_marker": "end OpenOntology",
            "target_decl": "admissibleHandoff_preserves_source_obligation_probe",
            "mutation_summary": "Drop proj_source (pullback.projState s₂ = s₁) inside positive-controlled admissibleHandoff_preserves_source_obligation_probe",
            "positive_snippet": """
theorem admissibleHandoff_preserves_source_obligation_probe
    {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {s₁ : O₁.State} {s₂ : O₂.State} {switchDraw : Nat}
    (pullback : AnchorPullback O₁ O₂)
    (proj_source : pullback.projState s₂ = s₁)
    (afford_switch : O₁.floor s₁ + switchDraw ≤ O₁.reserve s₁)
    (reserve_after_switch : switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁)
    (headroom_cone : ∃ a₂ : O₂.Act, O₂.floor s₂ + O₂.stepDraw s₂ a₂ + O₂.ifaceDraw s₂ ≤ O₂.reserve s₂)
    (target_cert : ∃ K₂ : O₂.State → Prop, K₂ s₂ ∧ Viability.Certificate O₂.proc O₂.fullGuard K₂) :
    O₁.floor s₁ ≤ O₂.floor s₂ ∧
    O₂.floor s₂ ≤ O₂.reserve s₂ ∧
    O₁.floor s₁ ≤ O₂.reserve s₂ ∧
    switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁ ∧
    O₁.floor s₁ + switchDraw ≤ O₁.reserve s₁ ∧
    O₁.anchorGuard s₁ :=
  admissibleHandoff_preserves_source_obligation
    { pullback := pullback
      proj_source := proj_source
      afford_switch := afford_switch
      reserve_after_switch := reserve_after_switch
      headroom_cone := headroom_cone
      target_cert := target_cert }
""",
            "target": "(proj_source : pullback.projState s₂ = s₁)",
            "replacement": "(proj_source : True)",
        },
        {
            "name": "T2_drop_headroom_cone_in_handoff_derivation",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "headroom_handoff_derives_kernel",
            "mutation_summary": "Drop hCone premise in headroom_handoff_derives_kernel",
            "target": "(hCone : ∃ a₂ : O₂.Act, O₂.floor s₂ + O₂.stepDraw s₂ a₂ + O₂.ifaceDraw s₂ ≤ O₂.reserve s₂)",
            "replacement": "(hCone : True)",
        },
        {
            "name": "T3_flip_non_sealing_to_sealing",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "open_ontology_universal_non_sealing",
            "mutation_summary": "Flip ¬ SealingConstraint ext to SealingConstraint ext in open_ontology_universal_non_sealing",
            "target": "      h.pullback = ext.pullback ∧\n      ¬ SealingConstraint ext ∧",
            "replacement": "      h.pullback = ext.pullback ∧\n      SealingConstraint ext ∧",
        },
        {
            "name": "T4_drop_diagonal_negation_in_guard_split",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "diagonal_guard_relevant_extension",
            "mutation_summary": "Drop ¬ vocab s₁ s₁ antidiagonal premise in diagonal_guard_relevant_extension",
            "target": "(hDiag1 : ¬ vocab s₁ s₁) (hDiag2 : vocab s₂ s₂) :",
            "replacement": "(hDiag1 : True) (hDiag2 : vocab s₂ s₂) :",
        },
        {
            "name": "T5_inflate_sharp_carrier_count",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "open_ontology_tower_exceeds_every_fixed_carrier",
            "mutation_summary": "Inflate sharp towerLiveStates length from B + 1 to B + 2 in open_ontology_tower_exceeds_every_fixed_carrier",
            "target": "(towerLiveStates B).length = B + 1) ∧",
            "replacement": "(towerLiveStates B).length = B + 2) ∧",
        },
        {
            "name": "T6_drop_anchor_flag_in_epoch_adapter",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "epochHandoff_to_admissibleHandoff",
            "mutation_summary": "Weaken anchored := true to false in epochHandoff_to_admissibleHandoff",
            "target": "(gate : OpenEndedComposition.SwitchoverHandoffGate F AllowUpgrade switchDraw true x e₁ e₂ p₂) :",
            "replacement": "(gate : OpenEndedComposition.SwitchoverHandoffGate F AllowUpgrade switchDraw false x e₁ e₂ p₂) :",
        },
        # T7-T10: OpenOntology/ScaleCondensation.lean
        {
            "name": "T7_drop_micro_congruence",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "replace",
            "target_decl": "condense_commutes_macroNext",
            "mutation_summary": "Drop MicroCongruent next eqB premise in condense_commutes_macroNext",
            "target": "(next : S → Act → S) (hCong : MicroCongruent next eqB) :",
            "replacement": "(next : S → Act → S) (hCong : True) :",
        },
        {
            "name": "T8_drop_guard_invariance_in_kernel_iff",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "replace",
            "target_decl": "condensedProcess_kernel_iff",
            "mutation_summary": "Drop eqB-guard invariance hGuardResp in condensedProcess_kernel_iff",
            "target": "(P : Process S Act) (hConst : MicroConstant P eqB)\n"
                      "    (guard : S → Prop) (hGuardResp : ∀ x y, eqB x y = true → guard x → guard y) (s : S) :",
            "replacement": "(P : Process S Act) (hConst : MicroConstant P eqB)\n"
                           "    (guard : S → Prop) (hGuardResp : True) (s : S) :",
        },
        {
            "name": "T9_drop_bool_equiv_in_canonRep",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "replace",
            "target_decl": "canonRep_eq_iff",
            "mutation_summary": "Drop BoolEquiv eqB premise in canonRep_eq_iff",
            "target": "theorem canonRep_eq_iff {S : Type} {dom : List S} {eqB : S → S → Bool} (hEq : BoolEquiv eqB)",
            "replacement": "theorem canonRep_eq_iff {S : Type} {dom : List S} {eqB : S → S → Bool} (hEq : True)",
        },
        {
            "name": "T10_tighten_w1_sharp_cone_ceiling",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "replace",
            "target_decl": "condensation_two_wall_necessity_cone",
            "mutation_summary": "Tighten sharp W1 worstTotalBurden ceiling from .fin 3 to .fin 2 in condensation_two_wall_necessity_cone",
            "target": "(GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOCond) = .fin 3 ∧",
            "replacement": "(GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOCond) = .fin 2 ∧",
        },
        # T11-T12: OpenOntology/ContinuousCondensation.lean
        {
            "name": "T11_weaken_fast_contraction_in_decay",
            "module": "OpenOntology.ContinuousCondensation",
            "src_path": path_cont,
            "mode": "append_probe_replace",
            "end_marker": "end OpenOntology.ContinuousCondensation",
            "target_decl": "fastSlow_exact_decay_to_manifold_probe",
            "mutation_summary": "Weaken lamFast < 1 to lamFast ≤ 1 inside positive-controlled fastSlow_exact_decay_to_manifold_probe",
            "positive_snippet": """
theorem fastSlow_exact_decay_to_manifold_probe {Macro Fast : Type*}
    (dFast : Distinguishability Fast)
    (slowStep : Macro → Fast → Macro)
    (fastStep : Macro → Fast → Fast)
    (manifold : Macro → Fast)
    (lamFast : ℝ)
    (hLamFastNonneg : 0 ≤ lamFast)
    (hLamFastLtOne : lamFast < 1)
    (hFastContract : ∀ x y,
      dFast.dist (fastStep x y) (manifold (slowStep x y)) ≤
        lamFast * dFast.dist y (manifold x))
    (x₀ : Macro) (y₀ : Fast) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      dFast.dist
        (Nat.iterate (fun s : Macro × Fast => (slowStep s.1 s.2, fastStep s.1 s.2)) n (x₀, y₀)).2
        (manifold (Nat.iterate (fun s : Macro × Fast => (slowStep s.1 s.2, fastStep s.1 s.2)) n (x₀, y₀)).1) < ε := by
  let M : FastSlowManifold Macro Fast :=
    { dMacro :=
        { dist := fun _ _ => 0
          dist_nonneg := fun _ _ => le_rfl
          dist_self := fun _ => rfl
          dist_symm := fun _ _ => rfl
          dist_triangle := fun _ _ _ => by norm_num }
      dFast := dFast
      slowStep := slowStep
      fastStep := fastStep
      condMacroStep := fun x => x
      manifold := manifold
      macroRef := fun x => x
      lamFast := lamFast
      δFast := 0
      lamSlow := 0
      δSlow := 0
      lipCouple := 0
      lipRef := 0
      hLamFastNonneg := hLamFastNonneg
      hLamFastLtOne := hLamFastLtOne
      hDeltaFastNonneg := le_rfl
      hLamSlowNonneg := le_rfl
      hLamSlowLtOne := by norm_num
      hDeltaSlowNonneg := le_rfl
      hLipCoupleNonneg := le_rfl
      hLipRefNonneg := le_rfl
      hFastContract := fun x y => by rw [add_zero]; exact hFastContract x y
      hSlowCouple := fun _ _ => by simp
      hCondContract := fun _ => by simp
      hRefLip := fun _ _ => by simp }
  have hOrb : ∀ n : ℕ,
      M.coupledOrbit x₀ y₀ n =
        Nat.iterate (fun s : Macro × Fast => (slowStep s.1 s.2, fastStep s.1 s.2)) n (x₀, y₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [FastSlowManifold.coupledOrbit, Function.iterate_succ_apply', ih]
      rfl
  intro ε hε
  obtain ⟨N, hN⟩ := (fastSlow_exact_decay_to_manifold M rfl x₀ y₀).2 ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [← hOrb n]
  exact hN n hn
""",
            "target": "(hLamFastLtOne : lamFast < 1)",
            "replacement": "(hLamFastLtOne : lamFast ≤ 1)",
        },
        {
            "name": "T12_relax_leakage_slack_bound",
            "module": "OpenOntology.ContinuousCondensation",
            "src_path": path_cont,
            "mode": "replace",
            "target_decl": "approxCondensation_transfers_viability_kernel",
            "mutation_summary": "Relax leakage slack C.δ ≤ (1 - C.lamMacro) * Δ by + 1 in approxCondensation_transfers_viability_kernel",
            "target": "(hSlack : C.δ ≤ (1 - C.lamMacro) * Δ)",
            "replacement": "(hSlack : C.δ ≤ (1 - C.lamMacro) * Δ + 1)",
        },
        # T13-T14: OpenOntology/OperatorTower.lean
        {
            "name": "T13_weaken_tower_native_disturbance_scale",
            "module": "OpenOntology.OperatorTower",
            "src_path": path_op,
            "mode": "replace",
            "target_decl": "tower_stage_noncommuting_disturbance_wall",
            "mutation_summary": "Weaken 1 ≤ scale to 0 ≤ scale in tower-native tower_stage_noncommuting_disturbance_wall",
            "target": "theorem tower_stage_noncommuting_disturbance_wall (k scale : ℕ) (hScale : 1 ≤ scale) :",
            "replacement": "theorem tower_stage_noncommuting_disturbance_wall (k scale : ℕ) (hScale : 0 ≤ scale) :",
        },
        {
            "name": "T14_weaken_l3_center_growth_branching",
            "module": "OpenOntology.OperatorTower",
            "src_path": path_op,
            "mode": "replace",
            "target_decl": "l3_inductive_typeI_center_growth",
            "mutation_summary": "Weaken 1 ≤ m to 0 ≤ m in l3_inductive_typeI_center_growth",
            "target": "theorem l3_inductive_typeI_center_growth (m k : ℕ) (hm : 1 ≤ m) :",
            "replacement": "theorem l3_inductive_typeI_center_growth (m k : ℕ) (hm : 0 ≤ m) :",
        },
        # T15-T16: OpenOntology/CrossLayerCondensation.lean (retargeted on 30 November 2026, row NPF:
        # the per-package firewalls were retired, so the probes apply the core schemas directly)
        {
            "name": "T15_drop_inhabited_witness_on_not_entails_schema",
            "module": "OpenOntology.CrossLayerCondensation",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end OpenOntology.CrossLayerCondensation",
            "target_decl": "openOntology_witness_not_entails_probe",
            "mutation_summary": "Drop (hInhab : ∃ w, law w) inside positive-controlled openOntology_witness_not_entails_probe, which applies the core schema EvaluativeIndependence.independent_of_dynamics … .cannot_entail to an inhabited predicate on open-ontology witnesses",
            "positive_snippet": """
theorem openOntology_witness_not_entails_probe
    {Pos F : Type} (p : Pos) (f : F)
    (law : OpenOntologyWitness → Prop)
    (hInhab : ∃ w, law w) :
    ¬ (∀ (w : OpenOntologyWitness) (sig : Pos → Nat → F → Prop),
        law w → Unrestricted sig) := by
  rcases hInhab with ⟨w₀, hw₀⟩
  exact (EvaluativeIndependence.independent_of_dynamics
      (D := OpenOntologyWitness) (V := Pos → Nat → F → Prop) law).cannot_entail
      (Target := Unrestricted) (v := fun _ _ _ => True) hw₀
      (v₀ := fun _ _ _ => False) (fun u => u (p, 0, f))
""",
            "target": "(hInhab : ∃ w, law w)",
            "replacement": "(hInhab : True)",
        },
        {
            "name": "T16_drop_independent_on_cannot_entail_schema",
            "module": "OpenOntology.CrossLayerCondensation",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end OpenOntology.CrossLayerCondensation",
            "target_decl": "openOntology_independent_cannot_entail_probe",
            "mutation_summary": "Drop (hInd : EvaluativeIndependence.Independent law) inside positive-controlled openOntology_independent_cannot_entail_probe, which applies the core schema EvaluativeIndependence.Independent.cannot_entail",
            "positive_snippet": """
theorem openOntology_independent_cannot_entail_probe
    {Pos F : Type} (p : Pos) (f : F)
    (law : OpenOntologyWitness → (Pos → Nat → F → Prop) → Prop)
    (hInd : EvaluativeIndependence.Independent law)
    (hInhab : ∃ w sig, law w sig) :
    ¬ (∀ w sig, law w sig → Unrestricted sig) := by
  rcases hInhab with ⟨w₀, sig₀, hHold⟩
  exact hInd.cannot_entail (Target := Unrestricted) hHold
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
""",
            "target": "(hInd : EvaluativeIndependence.Independent law)",
            "replacement": "(hInd : True)",
        },
        # T17-T20: Additional localized semantic tampers covering all-partition uniqueness,
        # endogenous refinement stabilization, additive overdraft rejection, & scarce ifaceDraw wall
        {
            "name": "T17_relax_w1_partition_uniqueness_ceiling",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "replace",
            "target_decl": "condensation_unique_viable_partition_of_dom4",
            "mutation_summary": "Relax sharp ceiling .fin 3 to .fin 6 in condensation_unique_viable_partition_of_dom4 (where 4-class micro partition also fits)",
            "target": "        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)\n"
                      "          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)))\n"
                      "        (.fin 3)) :",
            "replacement": "        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)\n"
                           "          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)))\n"
                           "        (.fin 6)) :",
        },
        {
            "name": "T18_drop_stabilization_in_behavRefineEq",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "replace",
            "target_decl": "behavRefineEq_stabilized_congruent",
            "mutation_summary": "Drop stabilization premise hStab in behavRefineEq_stabilized_congruent",
            "target": "(hStab : ∀ x y, x ∈ dom → y ∈ dom →\n"
                      "      behavRefineEq acts guardB debitB next k x y = true →\n"
                      "      behavRefineEq acts guardB debitB next (k + 1) x y = true) :",
            "replacement": "(hStab : True) :",
        },
        {
            "name": "T19_drop_reserve_after_switch_in_overdraft",
            "module": "OpenOntology.Core",
            "src_path": path_core,
            "mode": "append_probe_replace",
            "end_marker": "end OpenOntology",
            "target_decl": "switchover_overdraft_rejected_probe",
            "mutation_summary": "Replace additive reserve_after_switch (4 + O₂.reserve s₂ ≤ 3) with saturating subtraction (O₂.reserve s₂ ≤ 3 - 4) inside positive-controlled probe",
            "positive_snippet": """
theorem switchover_overdraft_rejected_probe
    (O₂ : OntologyStage.{0}) (s₂ : O₂.State)
    (hAfter : 4 + O₂.reserve s₂ ≤ 3) : False := by
  have hLe : 4 ≤ 3 := Nat.le_trans (Nat.le_add_right 4 (O₂.reserve s₂)) hAfter
  exact Nat.not_succ_le_zero 0
    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe)))
""",
            "target": "(hAfter : 4 + O₂.reserve s₂ ≤ 3)",
            "replacement": "(hAfter : O₂.reserve s₂ ≤ 3 - 4)",
        },
        {
            "name": "T20_relax_micro_exhaustion_iface_draw",
            "module": "OpenOntology.ScaleCondensation",
            "src_path": path_cond,
            "mode": "append_probe_replace",
            "end_marker": "end OpenOntology.ScaleCondensation",
            "target_decl": "microConeStage_exhausts_at_reserve_3_probe",
            "mutation_summary": "Relax micro interface draw from iDraw = 4 to condensed iDraw = 1 inside positive-controlled microConeStage_exhausts_at_reserve_3_probe",
            "positive_snippet": """
theorem microConeStage_exhausts_at_reserve_3_probe
    (iDraw : Nat) (hDraw : iDraw = 4) :
    ∀ x : Bool × Bool, ∀ a : Bool,
      (coneReserveStep iDraw (x, 3) a).2 = 0 ∧
      ¬ (1 ≤ (coneReserveStep iDraw (x, 3) a).2) := by
  subst hDraw
  exact microConeStage_exhausts_at_reserve_3.1
""",
            "target": "(hDraw : iDraw = 4)",
            "replacement": "(hDraw : iDraw = 1)",
        },
    ]


def run_rule9_kernel_dependency_check(lean_command: list[str], lean_env: dict[str, str]) -> list[dict]:
    """Verify genuine downward proof-body joins from `OpenOntology.*` onto upstream packages.

    Inspects `ci.value? (allowOpaque := true)` (proof body) and `ci.type` separately via
    `Expr.getUsedConstantsAsSet`, requiring `in_proof_body = True`, caller owned by `OpenOntology.*`,
    and callee owned by an upstream package (zero upstream-to-upstream, zero same-file, zero type-only).
    """
    joins: list[tuple[str, str]] = [
        ("OpenOntology.diagonal_context_extension_escapes_any_fixed_vocabulary", "Becoming.Diagonal.claims_gap"),
        ("OpenOntology.diagonal_obs_extension_escapes_any_internal_probe", "Becoming.Diagonal.gap_unsaid"),
        ("OpenOntology.diagonal_guard_relevant_extension", "Becoming.agree_refutes_factorizing_cert"),
        ("OpenOntology.stageOfEpoch_kernel_of_cert", "Becoming.OpenEndedComposition.switchoverChain_viability_kernel_on_K"),
        ("OpenOntology.unitEpoch_recovers_openChain", "Becoming.OpenEndedComposition.unitEpochFamily"),
        ("OpenOntology.ScaleCondensation.contextEq_core_is_coarsest_lumpable_class", "Becoming.«定后遍后则核为其内最粗同行之类»"),
        ("OpenOntology.ScaleCondensation.condense_commutes_macroNext", "Becoming.ProjectedLaws.reduced_law_exists_iff"),
        ("OpenOntology.ScaleCondensation.condensation_two_wall_necessity_cone", "GenerativeViability.boundary_sweet_spot_sandwich"),
        ("OpenOntology.open_ontology_tower_exceeds_every_fixed_carrier", "Becoming.ScaleIrreducibility.exactSummary_card_lower_bound"),
        ("OpenOntology.CrossLayerCondensation.openOntology_l2_metricLaxSim_tube", "ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim"),
        ("OpenOntology.ContinuousCondensation.approxCondensation_transfers_viability_kernel", "GenerativeViability.viable_kernel_via_slack_refinement"),
        ("OpenOntology.ContinuousCondensation.fastSlow_induces_macro_contractive_tube", "UniversalKernel.ContractiveTube.certifies_kernel"),
        ("OpenOntology.OperatorTower.tower_stage_commutant_blindness_and_widening", "QuantumOperatorLayer.widening_subalgebra_heals_blindness"),
    ]
    for caller, callee in joins:
        require(caller.startswith("OpenOntology."), f"Rule 9 caller must be in OpenOntology.*: {caller}")
        require(not callee.startswith("OpenOntology."), f"Rule 9 callee must be upstream: {callee}")

    pair_lits = ",\n    ".join(f"(`{c}, `{d})" for c, d in joins)
    snippet_src = f"""import Lean
import OpenOntology

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let checks : List (Name × Name) := [
    {pair_lits}
  ]
  for (caller, callee) in checks do
    let some ci := env.find? caller
      | throwError "missing caller {{caller}}"
    let some val := ci.value? (allowOpaque := true)
      | throwError "caller {{caller}} has no proof/value body"
    let bodyConsts := val.getUsedConstantsAsSet
    let typeConsts := ci.type.getUsedConstantsAsSet
    let inBody := bodyConsts.contains callee
    let inType := typeConsts.contains callee
    let callerMod := match env.getModuleIdxFor? caller with
      | some idx => env.header.moduleNames[idx]!
      | none => `unknown
    let calleeMod := match env.getModuleIdxFor? callee with
      | some idx => env.header.moduleNames[idx]!
      | none => `unknown
    unless inBody do
      throwError "Rule 9 violation: {{caller}} proof body does not reference {{callee}} (inType={{inType}})"
    IO.println s!"RULE9_ROW\\t{{caller}}\\t{{callerMod}}\\t{{callee}}\\t{{calleeMod}}\\t{{inBody}}\\t{{inType}}"
  let some glIdx := env.getModuleIdx? `Becoming.GrammarLaws
    | throwError "missing module Becoming.GrammarLaws"
  unless env.getModuleIdxFor? `Becoming.«定后遍后则核为其内最粗同行之类» == some glIdx do
    throwError "Rule 9 violation: grammar-core theorem not owned by Becoming.GrammarLaws"
  IO.println "OPEN_ONTOLOGY_RULE9_OK"
"""
    with tempfile.TemporaryDirectory() as td:
        snippet = Path(td) / "OpenOntologyRule9Check.lean"
        snippet.write_text(snippet_src, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(snippet)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    require(
        res.returncode == 0 and "OPEN_ONTOLOGY_RULE9_OK" in res.stdout,
        f"OpenOntology Rule 9 proof-body kernel join check failed:\n{res.stdout}\n{res.stderr}",
    )
    rows: list[dict] = []
    for line in res.stdout.splitlines():
        if not line.startswith("RULE9_ROW\t"):
            continue
        _, caller, caller_mod, callee, callee_mod, in_body, in_type = line.split("\t", 6)
        require(caller_mod.startswith("OpenOntology"), f"Unexpected caller module: {caller_mod}")
        require(not callee_mod.startswith("OpenOntology"), f"Callee must be upstream: {callee_mod}")
        require(in_body == "true", f"Expected proof-body reference for {caller} -> {callee}")
        rows.append({
            "target": caller,
            "target_module": caller_mod,
            "dependency": callee,
            "dependency_module": callee_mod,
            "in_proof_body": True,
            "in_type": in_type == "true",
            "passed": True,
        })
    require(len(rows) == len(joins), f"Rule 9 row count mismatch: expected {len(joins)}, got {len(rows)}")
    print(f"[PASS] OpenOntology Rule 9 proof-body downward joins verified ({len(rows)}/{len(joins)}).", flush=True)
    return rows


def run_all_tampers(build_dir: Path, lean_command: list[str], ml_libs: list[Path]) -> dict:
    core_only_libs = [p for p in ml_libs if ".lake/packages/" not in str(p)]
    core_lean_env = {**os.environ, "LEAN_PATH": ":".join([str(build_dir)] + [str(p) for p in core_only_libs])}
    full_lean_env = {**os.environ, "LEAN_PATH": ":".join([str(build_dir)] + [str(p) for p in ml_libs])}

    mod_srcs = [(mod_name, path.read_text(encoding="utf-8")) for mod_name, path in MODULES]
    for mod_name, src in mod_srcs:
        scan_source_hygiene(mod_name, src)

    workers = max(1, min(4, os.cpu_count() or 2))
    specs = tamper_specs()
    require(len(specs) == 20, f"Expected 20 tamper specs, found {len(specs)}")
    probe_specs = [spec for spec in specs if spec["mode"] == "append_probe_replace"]
    require(len(probe_specs) > 0, "Expected appended-probe tamper specs")

    # 1. Mandatory module positive controls + appended-probe positive controls
    with ThreadPoolExecutor(max_workers=workers) as pool:
        ctrl_futs = [
            pool.submit(
                run_positive_control,
                mod_name,
                path,
                lean_command,
                core_lean_env if mod_name in CORE_ONLY_MODULES else full_lean_env,
            )
            for mod_name, path in NON_ROOT_MODULES
        ]
        probe_ctrl_futs = [
            pool.submit(
                run_probe_positive_control,
                spec,
                lean_command,
                core_lean_env if spec["module"] in CORE_ONLY_MODULES else full_lean_env,
            )
            for spec in probe_specs
        ]
        positive_controls = [fut.result() for fut in ctrl_futs]
        probe_positive_controls = [fut.result() for fut in probe_ctrl_futs]
    print(
        f"[PASS] Module positive controls ({len(positive_controls)}/{len(NON_ROOT_MODULES)}) and "
        f"appended-probe positive controls ({len(probe_positive_controls)}/{len(probe_specs)}) compiled cleanly.",
        flush=True,
    )

    # 2. Exact per-declaration axiom audit + proof-body Rule 9 downward join check
    with ThreadPoolExecutor(max_workers=workers) as pool:
        axiom_futs = [
            pool.submit(
                audit_module_axioms_exact,
                mod_name,
                src,
                lean_command,
                core_lean_env if mod_name in CORE_ONLY_MODULES else full_lean_env,
            )
            for mod_name, src in mod_srcs
        ]
        rule9_fut = pool.submit(run_rule9_kernel_dependency_check, lean_command, full_lean_env)
        for fut in axiom_futs:
            fut.result()
        rule9_joins = rule9_fut.result()

    # 3. 20 localized negative semantic tampers
    with ThreadPoolExecutor(max_workers=workers) as pool:
        tamper_futs = [
            pool.submit(
                run_negative_tamper,
                spec,
                lean_command,
                core_lean_env if spec["module"] in CORE_ONLY_MODULES else full_lean_env,
            )
            for spec in specs
        ]
        tamper_results: list[dict] = []
        for fut in tamper_futs:
            rec = fut.result()
            tamper_results.append(rec)
            print(
                f"[PASS] {rec['name']} rejected inside `{rec['target_decl']}` "
                f"(line {rec['first_error_line']} in {rec['target_line_span'][0]}..{rec['target_line_span'][1]}, exit={rec['exit']})",
                flush=True,
            )
    print(f"[PASS] All {len(tamper_results)} localized negative semantic tampers rejected cleanly.", flush=True)

    return {
        "status": "passed",
        "positive_controls_passed": len(positive_controls),
        "positive_controls_total": len(NON_ROOT_MODULES),
        "positive_controls": positive_controls,
        "probe_positive_controls_passed": len(probe_positive_controls),
        "probe_positive_controls_total": len(probe_specs),
        "probe_positive_controls": probe_positive_controls,
        "tampers_passed": len(tamper_results),
        "tampers_total": len(specs),
        "tampers": tamper_results,
        "rule9_joins_passed": len(rule9_joins),
        "rule9_joins_total": len(rule9_joins),
        "rule9_joins": rule9_joins,
    }


def main() -> int:
    command, _, _ = checker.resolve_lean_binary()
    packages_dir, ml_libs = checker.mathlib_paths()
    index = checker.build_module_index()
    order, mathlib_imports = checker.resolve_closure(index, checker.TARGET_MODULE)
    checker.check_mathlib_whitelist(packages_dir, mathlib_imports)
    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}

    local_lib = LEAN_WS / ".lake/build/lib/lean"
    prebuilt_lib = local_lib if local_lib.is_dir() else (checker.resolve_mathlib_project() / ".lake/build/lib/lean")
    if prebuilt_lib.is_dir():
        compile_targets = [name for name in order if name.startswith("OpenOntology")]
        extra_libs = [prebuilt_lib, *ml_libs]
    else:
        compile_targets = order
        extra_libs = list(ml_libs)

    with tempfile.TemporaryDirectory() as td:
        build_dir = Path(td)
        core_lean_env = {**os.environ, "LEAN_PATH": str(build_dir)}
        if prebuilt_lib.is_dir():
            core_lean_env = {**os.environ, "LEAN_PATH": f"{build_dir}:{prebuilt_lib}"}
        full_lean_env = {**os.environ, "LEAN_PATH": ":".join([str(build_dir)] + [str(p) for p in extra_libs])}
        target_set = set(compile_targets)
        needs_map = {
            name: sorted(dep for dep in core.imports_of(sources[name]) if dep in target_set)
            for name in compile_targets
        }

        def compile_mod(mod_name: str) -> None:
            out_olean = build_dir / (mod_name.replace(".", "/") + ".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            is_pkg = mod_name.startswith("OpenOntology")
            mod_root = paths[mod_name].parents[len(mod_name.split(".")) - 1]
            run_cwd = PACKAGE_DIR if is_pkg else mod_root
            src_arg = (mod_name.replace(".", "/") + ".lean") if is_pkg else str(paths[mod_name].relative_to(mod_root))
            mod_env = core_lean_env if mod_name in CORE_ONLY_MODULES else full_lean_env
            res = subprocess.run(
                [*command, "-o", str(out_olean), src_arg],
                env=mod_env,
                cwd=str(run_cwd),
                capture_output=True,
                text=True,
            )
            combined = (res.stdout + "\n" + res.stderr).strip()
            if is_pkg:
                require(
                    res.returncode == 0 and not combined,
                    f"Clean build for {mod_name} failed or emitted output (exit={res.returncode}):\n{combined}",
                )
            else:
                require(
                    res.returncode == 0 and "error:" not in combined and "warning:" not in combined,
                    f"Upstream build for {mod_name} failed (exit={res.returncode}):\n{combined}",
                )

        tasks = {name: (needs_map[name], (lambda n=name: compile_mod(n))) for name in compile_targets}
        core.run_graph(tasks)
        report = run_all_tampers(build_dir, command, extra_libs)
        print(json.dumps({
            "status": report["status"],
            "positive_controls": f"{report['positive_controls_passed']}/{report['positive_controls_total']}",
            "probe_positive_controls": f"{report['probe_positive_controls_passed']}/{report['probe_positive_controls_total']}",
            "tampers": f"{report['tampers_passed']}/{report['tampers_total']}",
            "rule9_joins": f"{report['rule9_joins_passed']}/{report['rule9_joins_total']}",
        }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
