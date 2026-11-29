#!/usr/bin/env python3
"""AI-written. Compile the #26 modules and their semantic controls under optimized Python.
Every tamper must fail inside its named declaration. Check the axioms of every declaration
and inspect kernel proof bodies for the pinned dependencies. The package checker validates
the resulting report against independent module, probe, tamper and dependency registries.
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
import check_concern_emergence as checker  # noqa: E402

PKG_SRC_DIR = PACKAGE_DIR / "ConcernEmergence"
MODULES = (
    ("ConcernEmergence.Core", PKG_SRC_DIR / "Core.lean"),
    ("ConcernEmergence.ScaleConcern", PKG_SRC_DIR / "ScaleConcern.lean"),
    ("ConcernEmergence.ContinuousPhase", PKG_SRC_DIR / "ContinuousPhase.lean"),
    ("ConcernEmergence.QuantumConcern", PKG_SRC_DIR / "QuantumConcern.lean"),
    ("ConcernEmergence.PeriodicTable", PKG_SRC_DIR / "PeriodicTable.lean"),
    ("ConcernEmergence.CompositionalOpen", PKG_SRC_DIR / "CompositionalOpen.lean"),
    ("ConcernEmergence", PACKAGE_DIR / "ConcernEmergence.lean"),
)
NON_ROOT_MODULES = MODULES[:-1]
CORE_ONLY_MODULES = frozenset({
    "ConcernEmergence.Core",
    "ConcernEmergence.ScaleConcern",
})
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DISCARDED_HAVE_JOIN = checker.DISCARDED_HAVE_JOIN


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise RuntimeError(str(msg) if msg else "ConcernEmergence tamper/hygiene check failed")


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
    require(
        DISCARDED_HAVE_JOIN.search(stripped) is None,
        f"[{label}] Forbidden discarded `have _ :=` join found",
    )
    if label == "ConcernEmergence":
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


def run_probe_positive_control(
    spec: dict,
    lean_command: list[str],
    lean_env: dict[str, str],
) -> dict:
    """Verify an unmutated appended probe (or standalone semantic countermodel) compiles cleanly."""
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
        "kind": spec.get("probe_kind", "tamper_probe"),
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
    if mod_name == "ConcernEmergence":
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


def classify_tamper_diagnostics(
    combined: str,
    mut_file: Path,
    cwd: Path,
) -> tuple[list[tuple[int, int, str]], list[str]]:
    """Classify EVERY error diagnostic line across full stdout+stderr by strict resolved path equality.

    Located errors whose resolved path equals `mut_file.resolve()` go into `local_errors`;
    located errors in ANY other path (even with the same basename, e.g. `/elsewhere/Core.lean`)
    or any unlocated error line go into `foreign_or_unlocated_errors`.
    """
    located_diag_re = re.compile(
        r"^(.+?):(\d+):(\d+):\s*(error(?:\([^)]*\))?|warning(?:\([^)]*\))?|info(?:\([^)]*\))?):(.*)$"
    )
    unlocated_err_re = re.compile(r"^\s*(?:[^:\n]+:\s*)?error(?:\([^)]*\))?:")
    resolved_mut = mut_file.resolve()
    local_errors: list[tuple[int, int, str]] = []
    foreign_or_unlocated_errors: list[str] = []
    for raw_line in combined.splitlines():
        m_loc = located_diag_re.match(raw_line)
        if m_loc:
            diag_file, ln_s, col_s, sev, msg = (
                m_loc.group(1).strip(),
                m_loc.group(2),
                m_loc.group(3),
                m_loc.group(4),
                m_loc.group(5),
            )
            if sev.startswith("error"):
                diag_path = Path(diag_file)
                resolved_diag = (
                    diag_path.resolve()
                    if diag_path.is_absolute()
                    else (cwd / diag_path).resolve()
                )
                if resolved_diag == resolved_mut:
                    local_errors.append((int(ln_s), int(col_s), f"{sev}:{msg}".strip()))
                else:
                    foreign_or_unlocated_errors.append(raw_line.strip())
        elif unlocated_err_re.match(raw_line):
            foreign_or_unlocated_errors.append(raw_line.strip())
    return local_errors, foreign_or_unlocated_errors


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
        if "positive_snippet" in spec:
            # Change the producer and compile the same independent consumer in both runs.
            mutated = append_before_end_marker(mutated, spec["end_marker"], spec["positive_snippet"], name)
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
        # Inspect EVERY error diagnostic line across full stdout+stderr by strict resolved path equality (Astra P1-3 / P1-7)
        local_errors, foreign_or_unlocated_errors = classify_tamper_diagnostics(
            combined, mut_file, LEAN_WS
        )
    require(
        len(local_errors) > 0,
        f"Tamper {name} failed without a Lean diagnostic inside {mut_file.resolve()}:\n{combined}",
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
    error_lines = [ln for ln, _, _ in local_errors]
    out_of_span = [ln for ln in error_lines if not (line_min <= ln <= line_max)]
    all_localized = (
        len(error_lines) >= 1
        and len(foreign_or_unlocated_errors) == 0
        and len(out_of_span) == 0
    )
    first_err_line, first_err_col, first_err_full = local_errors[0]
    require(
        all_localized,
        f"Tamper {name} emitted diagnostic(s) OUTSIDE target `{target_decl}` (lines {line_min}-{line_max}) "
        f"or foreign/unlocated errors: error_lines={error_lines}, out_of_span={out_of_span}, "
        f"foreign_or_unlocated_errors={foreign_or_unlocated_errors}\n{combined}",
    )
    return {
        "name": name,
        "module": mod_name,
        "target_decl": target_decl,
        "mode": mode,
        "mutation_summary": spec["mutation_summary"],
        "target_line_span": [line_min, line_max],
        "error_lines": error_lines,
        "foreign_or_unlocated_errors": foreign_or_unlocated_errors,
        "all_diagnostics_localized": True,
        "first_error_line": first_err_line,
        "first_diagnostic": f"{mut_file.name}:{first_err_line}:{first_err_col}: {first_err_full}",
        "exit": res.returncode,
        "passed": True,
    }


def countermodel_probe_specs() -> list[dict]:
    """Standalone semantic countermodel positive controls proving strict independence of
    `ConcernPullback.embed_inj` (CM1) and `ConcernPullback.entity_reserve_le` (CM2)."""
    path_core = MODULES[0][1]
    return [
        {
            "name": "CM1_countermodel_drop_embed_inj_admits_aliasing",
            "probe_kind": "semantic_countermodel",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "end_marker": "end ConcernEmergence",
            "target_decl": "cm1_drop_embed_inj_admits_entity_aliasing",
            "positive_snippet": """
structure ConcernPullbackNoInj (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v}) : Type (max u v) where
  basePullback : AnchorPullback C₁.base C₂.base
  embedEntity : C₁.Entity → C₂.Entity
  concern_monotone : ∀ e, C₁.concerned e → C₂.concerned (embedEntity e)
  entity_floor_le : ∀ s₂ e,
    C₁.entityFloor (basePullback.projState s₂) e ≤ C₂.entityFloor s₂ (embedEntity e)
  entity_reserve_le : ∀ s₂ e,
    C₂.entityReserve s₂ (embedEntity e) ≤ C₁.entityReserve (basePullback.projState s₂) e
  harm_pullback : ∀ s₂ e,
    (∃ a₁ : C₁.base.Act, C₁.harm (basePullback.projState s₂) a₁ e) →
    ∃ a₂ : C₂.base.Act, C₂.harm s₂ a₂ (embedEntity e)

structure ConcernHandoffNoInj (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v})
    (s₁ : C₁.base.State) (s₂ : C₂.base.State) (switchDraw : Nat) : Type (max u v) where
  baseHandoff : AdmissibleHandoff C₁.base C₂.base s₁ s₂ switchDraw
  pullback : ConcernPullbackNoInj C₁ C₂
  pullback_agree : pullback.basePullback = baseHandoff.pullback

theorem cm1_drop_embed_inj_admits_entity_aliasing :
    Nonempty (ConcernHandoffNoInj w1BaseStage w1AliasCollapseStage (4, 4) (4, 4) 0) ∧
    (ConcernHandoff w1BaseStage w1AliasCollapseStage (4, 4) (4, 4) 0 → False) :=
  ⟨⟨{ baseHandoff :=
        { pullback := AnchorPullback.refl w1BaseStage.base
          proj_source := rfl
          afford_switch := Nat.le_succ_of_le (Nat.le_succ 2)
          reserve_after_switch := Nat.le_refl 4
          headroom_cone := ⟨.careBoth, Nat.le_refl 4⟩
          target_cert := Viability.kernel_iff_certificate.mp w1BaseStage_kernel.2 }
      pullback :=
        { basePullback := AnchorPullback.refl w1BaseStage.base
          embedEntity := fun _ => PUnit.unit
          concern_monotone := fun _ _ => trivial
          entity_floor_le := fun _ _ => Nat.le_refl 2
          entity_reserve_le := fun s e =>
            match e with
            | .selfEntity => natMin_le_left s.1 s.2
            | .depEntity => natMin_le_right s.1 s.2
          harm_pullback := fun _ e ⟨a₁, hH⟩ =>
            match e with
            | .selfEntity => ⟨a₁, .inl hH⟩
            | .depEntity => ⟨a₁, .inr hH⟩ }
      pullback_agree := rfl }⟩,
   anchored_concernHandoff_rejects_entity_aliasing.2⟩
""",
        },
        {
            "name": "CM2_countermodel_drop_entity_reserve_le_admits_relabel",
            "probe_kind": "semantic_countermodel",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "end_marker": "end ConcernEmergence",
            "target_decl": "cm2_drop_entity_reserve_le_admits_relabel_probeB",
            "positive_snippet": """
structure ConcernPullbackNoResLe (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v}) : Type (max u v) where
  basePullback : AnchorPullback C₁.base C₂.base
  embedEntity : C₁.Entity → C₂.Entity
  embed_inj : ∀ e e', embedEntity e = embedEntity e' → e = e'
  concern_monotone : ∀ e, C₁.concerned e → C₂.concerned (embedEntity e)
  entity_floor_le : ∀ s₂ e,
    C₁.entityFloor (basePullback.projState s₂) e ≤ C₂.entityFloor s₂ (embedEntity e)
  harm_pullback : ∀ s₂ e,
    (∃ a₁ : C₁.base.Act, C₁.harm (basePullback.projState s₂) a₁ e) →
    ∃ a₂ : C₂.base.Act, C₂.harm s₂ a₂ (embedEntity e)

structure ConcernHandoffNoResLe (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v})
    (s₁ : C₁.base.State) (s₂ : C₂.base.State) (switchDraw : Nat) : Type (max u v) where
  baseHandoff : AdmissibleHandoff C₁.base C₂.base s₁ s₂ switchDraw
  pullback : ConcernPullbackNoResLe C₁ C₂
  pullback_agree : pullback.basePullback = baseHandoff.pullback

theorem cm2_drop_entity_reserve_le_admits_relabel_probeB :
    Nonempty (ConcernHandoffNoResLe w1BaseStage w1RelabelProbeBStage (4, 4) (5, 4) 0) ∧
    (ConcernHandoff w1BaseStage w1RelabelProbeBStage (4, 4) (5, 4) 0 → False) := by
  rcases w1RelabelProbeB_admissible_baseHandoff with ⟨baseH⟩
  exact ⟨⟨{ baseHandoff := baseH
            pullback :=
              { basePullback := baseH.pullback
                embedEntity := id
                embed_inj := fun _ _ h => h
                concern_monotone := fun _ _ => trivial
                entity_floor_le := fun _ _ => Nat.le_refl 2
                harm_pullback := fun _ _ ⟨a₁, hH⟩ => ⟨a₁, hH⟩ }
            pullback_agree := rfl }⟩,
         anchored_concernHandoff_rejects_relabel_probeB⟩
""",
        },
    ]


def tamper_specs() -> list[dict]:
    path_core = MODULES[0][1]
    path_scale = MODULES[1][1]
    path_cont = MODULES[2][1]
    path_quant = MODULES[3][1]
    path_pt = MODULES[4][1]
    path_open = MODULES[5][1]
    return [
        # T1-T5: ConcernEmergence/Core.lean
        {
            "name": "T1_drop_embed_inj_in_aliasing_rejection",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence",
            "target_decl": "anchored_concernHandoff_rejects_entity_aliasing_probe",
            "mutation_summary": "Drop anti-aliasing embed_inj on w1AliasCollapseStage (where all 4 other ConcernPullback obligations hold) inside positive-controlled probe",
            "positive_snippet": """
theorem anchored_concernHandoff_rejects_entity_aliasing_probe
    (baseHandoff : AdmissibleHandoff w1BaseStage.base w1AliasCollapseStage.base (4, 4) (4, 4) 0)
    (embedEntity : W1Entity → PUnit.{1})
    (embed_inj : ∀ e e', embedEntity e = embedEntity e' → e = e')
    (concern_monotone : ∀ e, w1BaseStage.concerned e → w1AliasCollapseStage.concerned (embedEntity e))
    (entity_floor_le : ∀ s₂ e,
      w1BaseStage.entityFloor (baseHandoff.pullback.projState s₂) e ≤
        w1AliasCollapseStage.entityFloor s₂ (embedEntity e))
    (entity_reserve_le : ∀ s₂ e,
      w1AliasCollapseStage.entityReserve s₂ (embedEntity e) ≤
        w1BaseStage.entityReserve (baseHandoff.pullback.projState s₂) e)
    (harm_pullback : ∀ s₂ e,
      (∃ a₁ : W1Act, w1BaseStage.harm (baseHandoff.pullback.projState s₂) a₁ e) →
      ∃ a₂ : W1Act, w1AliasCollapseStage.harm s₂ a₂ (embedEntity e)) : False :=
  anchored_concernHandoff_rejects_entity_aliasing.2
    { baseHandoff := baseHandoff
      pullback :=
        { basePullback := baseHandoff.pullback
          embedEntity := embedEntity
          embed_inj := embed_inj
          concern_monotone := concern_monotone
          entity_floor_le := entity_floor_le
          entity_reserve_le := entity_reserve_le
          harm_pullback := harm_pullback }
      pullback_agree := rfl }
""",
            "target": "(embed_inj : ∀ e e', embedEntity e = embedEntity e' → e = e')",
            "replacement": "(embed_inj : True)",
        },
        {
            "name": "T2_drop_entity_reserve_le_in_relabel_rejection",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence",
            "target_decl": "anchored_concernHandoff_rejects_relabel_probe",
            "mutation_summary": "Drop entity_reserve_le on non-vacuous w1RelabelProbeBStage at (4,4) -> (5,4) (where base AdmissibleHandoff succeeds) inside positive-controlled probe",
            "positive_snippet": """
theorem anchored_concernHandoff_rejects_relabel_probe
    (baseHandoff : AdmissibleHandoff w1BaseStage.base w1RelabelProbeBStage.base (4, 4) (5, 4) 0)
    (embedEntity : W1Entity → W1Entity)
    (embed_inj : ∀ e e', embedEntity e = embedEntity e' → e = e')
    (concern_monotone : ∀ e, w1BaseStage.concerned e → w1RelabelProbeBStage.concerned (embedEntity e))
    (entity_floor_le : ∀ s₂ e,
      w1BaseStage.entityFloor (baseHandoff.pullback.projState s₂) e ≤
        w1RelabelProbeBStage.entityFloor s₂ (embedEntity e))
    (entity_reserve_le : ∀ s₂ e,
      w1RelabelProbeBStage.entityReserve s₂ (embedEntity e) ≤
        w1BaseStage.entityReserve (baseHandoff.pullback.projState s₂) e)
    (harm_pullback : ∀ s₂ e,
      (∃ a₁ : W1Act, w1BaseStage.harm (baseHandoff.pullback.projState s₂) a₁ e) →
      ∃ a₂ : W1Act, w1RelabelProbeBStage.harm s₂ a₂ (embedEntity e)) : False :=
  anchored_concernHandoff_rejects_relabel_probeB
    { baseHandoff := baseHandoff
      pullback :=
        { basePullback := baseHandoff.pullback
          embedEntity := embedEntity
          embed_inj := embed_inj
          concern_monotone := concern_monotone
          entity_floor_le := entity_floor_le
          entity_reserve_le := entity_reserve_le
          harm_pullback := harm_pullback }
      pullback_agree := rfl }
""",
            "target": "(entity_reserve_le : ∀ s₂ e,\n      w1RelabelProbeBStage.entityReserve s₂ (embedEntity e) ≤\n        w1BaseStage.entityReserve (baseHandoff.pullback.projState s₂) e)",
            "replacement": "(entity_reserve_le : True)",
        },
        {
            "name": "T3_drop_concerned_premise_in_concern_monotone_obligations",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "concernHandoff_preserves_concern_obligations",
            "mutation_summary": "Drop C₁.concerned e premise (replacing with True) in concernHandoff_preserves_concern_obligations",
            "target": "    (∀ e : C₁.Entity, C₁.concerned e →\n      C₂.concerned (h.pullback.embedEntity e) ∧",
            "replacement": "    (∀ e : C₁.Entity, True →\n      C₂.concerned (h.pullback.embedEntity e) ∧",
        },
        {
            "name": "T4_flip_non_sealing_to_concern_sealing",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "open_concern_universal_non_sealing",
            "mutation_summary": "Flip ¬ ConcernSealing h.pullback to ConcernSealing h.pullback in open_concern_universal_non_sealing",
            "target": "      ¬ SealingConstraint ext ∧\n      ¬ ConcernSealing h.pullback ∧",
            "replacement": "      ¬ SealingConstraint ext ∧\n      ConcernSealing h.pullback ∧",
        },
        {
            "name": "T5_inflate_concern_tower_entity_count",
            "module": "ConcernEmergence.Core",
            "src_path": path_core,
            "mode": "replace",
            "target_decl": "concern_tower_exceeds_every_fixed_circle",
            "mutation_summary": "Inflate sharp towerStates length from B + 1 to B + 2 in concern_tower_exceeds_every_fixed_circle",
            "target": "     (OpenOntology.towerStates B).length = B + 1 ∧",
            "replacement": "     (OpenOntology.towerStates B).length = B + 2 ∧",
        },
        # T6-T11: ConcernEmergence/ScaleConcern.lean
        {
            "name": "T6_drop_stabilization_in_harmBehavRefineEq",
            "module": "ConcernEmergence.ScaleConcern",
            "src_path": path_scale,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.ScaleConcern",
            "target_decl": "harmBehavRefineEq_stabilized_congruent_probe",
            "mutation_summary": "Drop stabilization premise hStab inside positive-controlled harmBehavRefineEq_stabilized_congruent_probe (0 downstream spill)",
            "positive_snippet": """
theorem harmBehavRefineEq_stabilized_congruent_probe
    {S Act : Type} (dom : List S) (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool) (next : S → Act → S)
    (k : Nat)
    (hStab : ∀ x y, x ∈ dom → y ∈ dom →
      harmBehavRefineEq acts guardB debitB harmB next k x y = true →
      harmBehavRefineEq acts guardB debitB harmB next (k + 1) x y = true)
    (hCover : ∀ x, x ∈ dom) (hActs : ∀ a, a ∈ acts) :
    MicroCongruent next (harmBehavRefineEq acts guardB debitB harmB next k) :=
  (harmBehavRefineEq_stabilized_congruent dom acts guardB debitB harmB next k hStab).2.2.2.2 hCover hActs
""",
            "target": "(hStab : ∀ x y, x ∈ dom → y ∈ dom →\n"
                      "      harmBehavRefineEq acts guardB debitB harmB next k x y = true →\n"
                      "      harmBehavRefineEq acts guardB debitB harmB next (k + 1) x y = true)",
            "replacement": "(hStab : True)",
        },
        {
            "name": "T7_drop_harm_invariance_in_condensationConcernHandoff",
            "module": "ConcernEmergence.ScaleConcern",
            "src_path": path_scale,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.ScaleConcern",
            "target_decl": "condensationConcernHandoff_probe",
            "mutation_summary": "Drop intra-fiber harm invariance premise hHarmResp inside positive-controlled condensationConcernHandoff_probe (0 downstream spill)",
            "positive_snippet": """
def condensationConcernHandoff_probe (C : ConcernStage.{0}) (dom : List C.base.State)
    (eqB : C.base.State → C.base.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat)
    (hConst : MicroConstant C.base.proc eqB)
    (hAnchorResp : ∀ x y, eqB x y = true → C.base.anchorGuard x → C.base.anchorGuard y)
    (hLocalResp : ∀ x y, eqB x y = true → C.base.localGuard x → C.base.localGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → C.base.floor x = C.base.floor y)
    (hResAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → C.base.reserve x = C.base.reserve y)
    (hDrawAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → ∀ a, C.base.stepDraw x a = C.base.stepDraw y a)
    (hEntFloorAgree : ∀ x y, eqB x y = true → ∀ e, C.entityFloor x e = C.entityFloor y e)
    (hEntResAgree : ∀ x y, eqB x y = true → ∀ e, C.entityReserve x e = C.entityReserve y e)
    (hHarmResp : ∀ x y, eqB x y = true → ∀ a e, C.harm x a e → C.harm y a e)
    (s₁ : C.base.State) (switchDraw : Nat)
    (hAfford : C.base.floor s₁ + switchDraw ≤ C.base.reserve s₁)
    (hRes : switchDraw + C.base.reserve s₁ ≤ C.base.reserve s₁)
    (hCone : ∃ a : C.base.Act,
      C.base.floor s₁ + C.base.stepDraw s₁ a + macroIface (condense dom eqB hEq hCover s₁) ≤ C.base.reserve s₁)
    (hKern : Viability.Kernel C.base.proc C.base.fullGuard s₁) :
    ConcernHandoff C (condensedConcernStage C dom eqB hEq hCover macroIface)
      s₁ (condense dom eqB hEq hCover s₁) switchDraw :=
  condensationConcernHandoff C dom eqB hEq hCover macroIface hConst hAnchorResp hLocalResp
    hFloorAgree hResAgree hDrawAgree hEntFloorAgree hEntResAgree hHarmResp
    s₁ switchDraw hAfford hRes hCone hKern
""",
            "target": "(hHarmResp : ∀ x y, eqB x y = true → ∀ a e, C.harm x a e → C.harm y a e)",
            "replacement": "(hHarmResp : True)",
        },
        {
            "name": "T8_tighten_w3_sharp_cone_ceiling",
            "module": "ConcernEmergence.ScaleConcern",
            "src_path": path_scale,
            "mode": "replace",
            "target_decl": "concern_scale_cone_necessity",
            "mutation_summary": "Tighten sharp W3 worstTotalBurden ceiling from .fin 5 to .fin 4 in concern_scale_cone_necessity",
            "target": "    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)\n"
                      "      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OHarmCond) = .fin 5 ∧",
            "replacement": "    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)\n"
                           "      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OHarmCond) = .fin 4 ∧",
        },
        {
            "name": "T9_relax_w3_partition_uniqueness_ceiling",
            "module": "ConcernEmergence.ScaleConcern",
            "src_path": path_scale,
            "mode": "replace",
            "target_decl": "concern_unique_viable_partition_of_dom4",
            "mutation_summary": "Relax sharp ceiling .fin 5 to .fin 10 in concern_unique_viable_partition_of_dom4 (where 4-class micro partition also fits)",
            "target": "        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)\n"
                      "          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)))\n"
                      "        (.fin 5)) :",
            "replacement": "        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)\n"
                           "          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)))\n"
                           "        (.fin 10)) :",
        },
        {
            "name": "T10_relax_w3_micro_exhaustion_careIface",
            "module": "ConcernEmergence.ScaleConcern",
            "src_path": path_scale,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.ScaleConcern",
            "target_decl": "w3MicroConeStage_exhausts_at_reserve_5_probe",
            "mutation_summary": "Relax micro care-interface draw from iDraw = 7 to condensed iDraw = 2 inside positive-controlled w3MicroConeStage_exhausts_at_reserve_5_probe",
            "positive_snippet": """
theorem w3MicroConeStage_exhausts_at_reserve_5_probe
    (iDraw : Nat) (hDraw : iDraw = 7) :
    ∀ x : Bool × Bool, ∀ a : W3Act,
      (w3PairStep iDraw (x, (5, 3)) a).2.1 = 0 ∧
      ¬ w3MicroConeStage.base.anchorGuard (w3PairStep iDraw (x, (5, 3)) a) := by
  subst hDraw
  exact w3MicroConeStage_exhausts_at_reserve_5.1
""",
            "target": "(hDraw : iDraw = 7)",
            "replacement": "(hDraw : iDraw = 2)",
        },
        {
            "name": "T11_flip_careField_vulnerable_flag_to_false",
            "module": "ConcernEmergence.ScaleConcern",
            "src_path": path_scale,
            "mode": "replace",
            "target_decl": "careField_concern_handoff_admits_vulnerable_and_rejects_predator",
            "mutation_summary": "Flip vulnerable flag true -> false on Cvuln in careField_concern_handoff_admits_vulnerable_and_rejects_predator",
            "target": "    let Cvuln := careFieldCoalitionStage floor R₀ Y dBase vulnCap dV cV true",
            "replacement": "    let Cvuln := careFieldCoalitionStage floor R₀ Y dBase vulnCap dV cV false",
        },
        # T12-T16: ConcernEmergence/ContinuousPhase.lean
        {
            "name": "T12_weaken_supercritical_assort_strict_ineq",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.ContinuousPhase",
            "target_decl": "supercritical_wide_concern_invades_probe",
            "mutation_summary": "Weaken strict supercritical inequality c < effectiveCoupling * b to ≤ inside positive-controlled supercritical_wide_concern_invades_probe",
            "positive_snippet": """
theorem supercritical_wide_concern_invades_probe
    (P : AssortmentParams) {x₀ : ℝ}
    (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (hSuper : P.c < effectiveCoupling P * P.b) :
    Becoming.Viability.Kernel (detProcess (assortStep P)) (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      (∀ n : ℕ, assortOrbit P x₀ n < 1 ∧ 1 - assortOrbit P x₀ n ≤ σ ^ n * ((1 - x₀) / x₀)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < assortOrbit P x₀ n) :=
  supercritical_wide_concern_invades_and_persists P hx0 hx1 hSuper
""",
            "target": "(hSuper : P.c < effectiveCoupling P * P.b)",
            "replacement": "(hSuper : P.c ≤ effectiveCoupling P * P.b)",
        },
        {
            "name": "T13_weaken_bistable_tipping_ineq_in_hysteresis",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.ContinuousPhase",
            "target_decl": "bistable_hysteresis_irreversibility_probe",
            "mutation_summary": "Weaken strict basin separation tippingPoint S_low < x_init to ≤ inside positive-controlled bistable_hysteresis_irreversibility_probe (0 downstream spill)",
            "positive_snippet": """
theorem bistable_hysteresis_irreversibility_probe
    (S_low S_high : BistableSynergyParams)
    {x_init : ℝ} (hLow : tippingPoint S_low < x_init) (hHigh : x_init < tippingPoint S_high) :
    ∃ T_shock : ℕ,
      let x_mid := synergyOrbit S_high x_init T_shock
      0 < x_mid ∧ x_mid < tippingPoint S_low ∧
      Becoming.Viability.Kernel (detProcess (synergyStep S_low)) (fun x => 0 < x ∧ x ≤ x_mid) x_mid ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → synergyOrbit S_low x_mid n < ε) :=
  (bistable_hysteresis_irreversibility S_low S_high hLow hHigh).1
""",
            "target": "(hLow : tippingPoint S_low < x_init)",
            "replacement": "(hLow : tippingPoint S_low ≤ x_init)",
        },
        {
            "name": "T14_weaken_discount_threshold_strict_ineq",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "replace",
            "target_decl": "discount_myopia_phase_threshold_iff",
            "mutation_summary": "Weaken discountCrit D.b D.c < γ to ≤ in finite-horizon dominance clause of discount_myopia_phase_threshold_iff",
            "target": "    (discountCrit D.b D.c < γ →\n"
                      "      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → D.c < finiteGeometricStreamValue γ D.b N) := by",
            "replacement": "    (discountCrit D.b D.c ≤ γ →\n"
                           "      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → D.c < finiteGeometricStreamValue γ D.b N) := by",
        },
        {
            "name": "T15_tighten_silent_breach_harm_threshold",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "replace",
            "target_decl": "excess_harm_leakage_breaks_minority_protection_witness",
            "mutation_summary": "Tighten safeHarmApproxCondensation slack threshold 1/4 -> 1/6 (below 2 * δ = 1/5) in excess_harm_leakage_breaks_minority_protection_witness",
            "target": "    safeHarmApproxCondensation.δ ≤ (1 - safeHarmApproxCondensation.lamMacro) * (1 / 4 : ℝ) ∧",
            "replacement": "    safeHarmApproxCondensation.δ ≤ (1 - safeHarmApproxCondensation.lamMacro) * (1 / 6 : ℝ) ∧",
        },
        {
            "name": "T16_tighten_exact_one_eighth_leakage_sharpness",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "replace",
            "target_decl": "paramLeakyHarmKernel_viability_iff",
            "mutation_summary": "Shift exact 1/8 sharpness boundary to 1/9 in paramLeakyHarmKernel_viability_iff (testing harm_leakage_threshold_sharp_iff)",
            "target": "    Becoming.Viability.Kernel (detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))\n"
                      "      (minoritySafe (1 / 4)) (diracDist false) ↔ δ ≤ 1 / 8 := by",
            "replacement": "    Becoming.Viability.Kernel (detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))\n"
                           "      (minoritySafe (1 / 4)) (diracDist false) ↔ δ ≤ 1 / 9 := by",
        },
        # T17-T19: ConcernEmergence/QuantumConcern.lean
        {
            "name": "T17_weaken_quantumConcernStage_commutant_d_pos",
            "module": "ConcernEmergence.QuantumConcern",
            "src_path": path_quant,
            "mode": "replace",
            "target_decl": "quantumConcernStage_commutant_blind_then_healed",
            "mutation_summary": "Weaken strict headroom positivity (hd : 0 < d) to (hd : 0 ≤ d) in native L3 quantumConcernStage_commutant_blind_then_healed",
            "target": "    (hScale : 1 ≤ scale) (hd : 0 < d) :",
            "replacement": "    (hScale : 1 ≤ scale) (hd : 0 ≤ d) :",
        },
        {
            "name": "T18_flip_quantumConcernStage_noncommuting_harm",
            "module": "ConcernEmergence.QuantumConcern",
            "src_path": path_quant,
            "mode": "replace",
            "target_decl": "quantumConcernStage_noncommuting_monitoring_harms_other",
            "mutation_summary": "Flip ¬ S.safeState ρZ to S.safeState ρZ in native L3 quantumConcernStage_noncommuting_monitoring_harms_other",
            "target": "    (S.harmExpect false ρZ = 1 / 2 ∧ S.harmExpect true ρZ = 1) ∧\n    ¬ S.safeState ρZ ∧",
            "replacement": "    (S.harmExpect false ρZ = 1 / 2 ∧ S.harmExpect true ρZ = 1) ∧\n    S.safeState ρZ ∧",
        },
        {
            "name": "T19_inflate_bell_chsh_bound_above_tsirelson",
            "module": "ConcernEmergence.QuantumConcern",
            "src_path": path_quant,
            "mode": "replace",
            "target_decl": "l3_entangled_relational_concern_wall",
            "mutation_summary": "Inflate Bell CHSH lower bound from (2 : ℝ) < to (3 : ℝ) < (above Tsirelson 2√2) in l3_entangled_relational_concern_wall",
            "target": "    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧\n    ¬ IsSeparable bellPhiPlus ∧\n    ¬ IsSeparable bellPhiMinus ∧\n    ¬ UniversalBellLocality",
            "replacement": "    (3 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧\n    ¬ IsSeparable bellPhiPlus ∧\n    ¬ IsSeparable bellPhiMinus ∧\n    ¬ UniversalBellLocality",
        },
        # T20-T24: ConcernEmergence/PeriodicTable.lean
        {
            "name": "T20_coupled_core_rejects_zero_observable",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.PeriodicTable",
            "target_decl": "coupled_core_nonzero_obs_probe",
            "mutation_summary": "Set l1MacroConcernObs := fun _ => 0 on CoupledThreeLayerCoreWitness (verifying CoupledThreeLayerCoreLaw kills the 0-observable loophole)",
            "positive_snippet": """
theorem coupled_core_nonzero_obs_probe :
    let obs : MacroBlock dom4 eqLeft → ℂ := w2ToggleMacroConcernObs
    CoupledThreeLayerCoreLaw
      { canonicalCoupledThreeLayerCoreWitness with
        l1MacroConcernObs := obs
        l3CentralConcernObs := fun α => obs (w1StageSectorEquiv α) } :=
  coupledThreeLayerCoreLaw_inhabited
""",
            "target": "let obs : MacroBlock dom4 eqLeft → ℂ := w2ToggleMacroConcernObs",
            "replacement": "let obs : MacroBlock dom4 eqLeft → ℂ := fun _ => 0",
        },
        {
            "name": "T21_coupled_core_rejects_constant_macro_step",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.PeriodicTable",
            "target_decl": "coupled_core_nonconst_step_probe",
            "mutation_summary": "Replace w2ToggleMacroStep with constant fun _ => macroBlockFalse (verifying CoupledThreeLayerCoreLaw rejects constant macro dynamics)",
            "positive_snippet": """
theorem coupled_core_nonconst_step_probe :
    let step : MacroBlock dom4 eqLeft → MacroBlock dom4 eqLeft := w2ToggleMacroStep
    ∃ s₁ s₂ : Bool × Bool,
      step (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₁) ≠
        step (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₂) :=
  coupledThreeLayerCoreLaw_inhabited.1.1
""",
            "target": "let step : MacroBlock dom4 eqLeft → MacroBlock dom4 eqLeft := w2ToggleMacroStep",
            "replacement": "let step : MacroBlock dom4 eqLeft → MacroBlock dom4 eqLeft := fun _ => macroBlockFalse",
        },
        {
            "name": "T22_coupled_core_rejects_constant_l3_state",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.PeriodicTable",
            "target_decl": "coupled_core_state_indexed_l3_probe",
            "mutation_summary": "Replace state-indexed l3StateOf with constant fun _ => towerPlusState 2 (verifying CoupledThreeLayerCoreLaw rejects broken L3 state agreement)",
            "positive_snippet": """
theorem coupled_core_state_indexed_l3_probe :
    let stateOf : MacroBlock dom4 eqLeft → DensityState (StageIdx 2) := w2ToggleL3StateOf
    CoupledThreeLayerCoreLaw
      { canonicalCoupledThreeLayerCoreWitness with l3StateOf := stateOf } :=
  coupledThreeLayerCoreLaw_inhabited
""",
            "target": "let stateOf : MacroBlock dom4 eqLeft → DensityState (StageIdx 2) := w2ToggleL3StateOf",
            "replacement": "let stateOf : MacroBlock dom4 eqLeft → DensityState (StageIdx 2) := fun _ => towerPlusState 2",
        },
        {
            "name": "T23_drop_inhabited_witness_on_multi_dim_firewall",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.PeriodicTable",
            "target_decl": "concernEmergence_multi_dim_firewall_probe",
            "mutation_summary": "Drop (hInhab : ∃ w, law w) inside positive-controlled concernEmergence_multi_dim_firewall_probe (0 downstream spill)",
            "positive_snippet": """
theorem concernEmergence_multi_dim_firewall_probe
    {Pos F : Type} (p : Pos) (f : F)
    (law : ConcernEmergenceWitness → Prop)
    (towerLaw : Nat → Prop)
    (hInhab : ∃ w, law w)
    (hTowerInhab : ∃ B, towerLaw B)
    (T N K : Nat) (Kr : ℝ) (hKr : 0 < Kr) (P : DiscountParams) :
    ¬ (∀ (w : ConcernEmergenceWitness) (sig : Pos → Nat → F → Prop),
        law w → Unrestricted sig) :=
  (concernEmergence_multi_dim_firewall p f law towerLaw hInhab hTowerInhab T N K Kr hKr P).1.1
""",
            "target": "(hInhab : ∃ w, law w)",
            "replacement": "(hInhab : True)",
        },
        {
            "name": "T24_drop_independent_on_coupled_firewall",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.PeriodicTable",
            "target_decl": "concernEmergence_coupled_firewall_of_independent_probe",
            "mutation_summary": "Drop (hInd : EvaluativeIndependence.Independent law) inside positive-controlled concernEmergence_coupled_firewall_of_independent_probe (0 downstream spill)",
            "positive_snippet": """
theorem concernEmergence_coupled_firewall_of_independent_probe
    {Pos F : Type} (p : Pos) (f : F)
    (law : ConcernEmergenceWitness → (Pos → Nat → F → Prop) → Prop)
    (hInd : EvaluativeIndependence.Independent law)
    (hInhab : ∃ w sig, law w sig) :
    ¬ (∀ w sig, law w sig → Unrestricted sig) :=
  (concernEmergence_coupled_firewall_of_independent p f law hInd hInhab).2.1
""",
            "target": "(hInd : EvaluativeIndependence.Independent law)",
            "replacement": "(hInd : True)",
        },
        {
            "name": "T25_remove_verified_inflow",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.ContinuousPhase",
            "target_decl": "verified_inflow_probe",
            "positive_snippet": """
theorem verified_inflow_probe (r : ℝ) :
    MeasuredReserveHandoff r (r + 1) (r + 1) 2 1 0 ∧ r < r + 1 :=
  verified_inflow_allows_reserve_growth r
""",
            "mutation_summary": "Remove the physical inflow while retaining both the switch debit and reserve growth.",
            "target": 'MeasuredReserveHandoff r (r + 1) (r + 1) 2 1 0 ∧ r < r + 1',
            "replacement": 'MeasuredReserveHandoff r (r + 1) (r + 1) 0 1 0 ∧ r < r + 1',
        },
        {
            "name": "T26_shift_sharp_tube",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "replace",
            "target_decl": "measured_error_tube_attained",
            "mutation_summary": "Raise every attained product bound by one, including at the measured initial time.",
            "target": '∀ n, E n = reserveErrorBound initial factor defect n',
            "replacement": '∀ n, E n = reserveErrorBound initial factor defect n + 1',
        },
        {
            "name": "T27_reverse_lower_basin_drift",
            "module": "ConcernEmergence.ContinuousPhase",
            "src_path": path_cont,
            "mode": "replace",
            "target_decl": "synergyODE_basin_drift",
            "mutation_summary": "Reverse the direction of drift throughout the lower basin.",
            "target": 'MapsTo x (Icc a b) (Icc 0 (tippingPoint S)) ∧ AntitoneOn x (Icc a b)',
            "replacement": 'MapsTo x (Icc a b) (Icc 0 (tippingPoint S)) ∧ MonotoneOn x (Icc a b)',
        },
        {
            "name": "T28_put_weight_on_fourth_sector",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "replace",
            "target_decl": "w3_tower_unused_mass",
            "mutation_summary": "Give the unused fourth stage-2 sector unit mass.",
            "target": '(w3TowerState μ)).w (fun _ => true) = 0 := by',
            "replacement": '(w3TowerState μ)).w (fun _ => true) = 1 := by',
        },
        {
            "name": "T29_merge_ft_with_itself",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "replace",
            "target_decl": "w3_merge_ff_ft_breaks_trace",
            "mutation_summary": "Remove the identification of FF with FT needed to refute exact trace decoding.",
            "target": '(obs : Fin 3 → O) (merge : obs 0 = obs 1)',
            "replacement": '(obs : Fin 3 → O) (merge : obs 1 = obs 1)',
        },
        {
            "name": "T30_hide_asynchronous_boundary_escape",
            "module": "ConcernEmergence.CompositionalOpen",
            "src_path": path_open,
            "mode": "replace",
            "target_decl": "asynchronous_boundary_step",
            "mutation_summary": "Replace the reached energy 16 by the original boundary energy 1 at the first mixed-mode step.",
            "target": 'storage (4, 0) = 16',
            "replacement": 'storage (4, 0) = 1',
        },
        {
            "name": "T31_forget_port_compatibility",
            "module": "ConcernEmergence.CompositionalOpen",
            "src_path": path_open,
            "mode": "append_probe_replace",
            "end_marker": "end ConcernEmergence.CompositionalOpen",
            "target_decl": "network_wiring_probe",
            "mutation_summary": "Require only local port matching when lifting a harm witness to the joint process.",
            "positive_snippet": """
def network_wiring_probe (S : ConcernInterpretation N) (T : ConcernInterpretation M)
    (p : ∀ i, ConcernPullback (S.stage i) (T.stage i))
    (extend : ∀ (x : ∀ j, M.X j) (i : ι) (e : (T.stage i).Entity) (a : (T.stage i).base.Act),
      (T.stage i).harm (T.state i (x i)) a e →
        ∃ b : ∀ j, M.U j, M.Allowed x b ∧ T.port i (b i) = a) :
    ConcernPullback (networkStage S) (networkStage T) :=
  networkConcernPullback S T p extend
""",
            "target": "M.Allowed x b ∧ T.port i (b i) = a",
            "replacement": "T.port i (b i) = a",
        },
        {
            "name": "T32_require_unaffordable_micro_for_row",
            "module": "ConcernEmergence.PeriodicTable",
            "src_path": path_pt,
            "mode": "replace",
            "end_marker": "end ConcernEmergence.PeriodicTable",
            "target_decl": "dualCoreConstructiveRow_decoder_probe",
            "mutation_summary": "Condition the row theorem on affordability of the full micro partition. The proof body still checks. The original consumer can no longer project the decoder using the stated affordability premise alone.",
            "target": "theorem dualCoreConstructiveRow_holds : dualCoreConstructiveRow.Holds",
            "replacement": "theorem dualCoreConstructiveRow_holds (_micro : w3FitsReserve w3OMicro) : dualCoreConstructiveRow.Holds",
            "positive_snippet": """
theorem dualCoreConstructiveRow_decoder_probe (O : GenerativeViability.Partition (Bool × Bool))
    (fit : w3FitsReserve O) :
    let q := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4
    let P := Assurance.ofMap (fun s (_ : Unit) => w3ClosedMicroStep s)
    ApproxSummary (indMargin (fun targets => OpenFuture P (liftTargets q targets))) O.obs 0 :=
  dualCoreConstructiveRow_holds.2.1.2 O fit
""",
        },
    ]


def run_rule9_kernel_dependency_check(lean_command: list[str], lean_env: dict[str, str]) -> list[dict]:
    """Verify the pinned downward proof-body joins from `ConcernEmergence.*` onto upstream packages.

    Inspects `ci.value? (allowOpaque := true)` (proof body) and `ci.type` separately via
    `Expr.getUsedConstantsAsSet`, requiring `in_value = True` (`in_proof_body = True`), caller owned
    by `ConcernEmergence.*`, and callee owned by an upstream package (zero upstream-to-upstream,
    zero same-file, zero type-only).
    """
    joins: list[tuple[str, str]] = [
        ("ConcernEmergence.concernHandoff_preserves_concern_obligations", "OpenOntology.admissibleHandoff_preserves_source_obligation"),
        ("ConcernEmergence.open_concern_universal_non_sealing", "OpenOntology.open_ontology_universal_non_sealing"),
        ("ConcernEmergence.endogenous_concern_widening_phase_transition", "Becoming.DownstreamConcernAndMediatedReturn.mediated_chain_viable_of_le_two_h"),
        ("ConcernEmergence.endogenous_concern_widening_phase_transition", "Becoming.EndogenousOrder.adaptive_order_converges_increasingInOwn"),
        ("ConcernEmergence.greedy_multi_entity_concern_barrier", "GenerativeViability.martyrdom_overgiving_crashes_giver_and_dependent"),
        ("ConcernEmergence.scope_ladder_concern_escalation", "Becoming.EvaluativeIndependence.scope_ladder_strict_separations"),
        ("ConcernEmergence.ScaleConcern.harmContextEq_core_is_coarsest_harm_lumpable", "Becoming.«定后遍后则核为其内最粗同行之类»"),
        ("ConcernEmergence.ScaleConcern.w2_dynamics_only_minority_erasure_wall", "Becoming.unresolved_fiber_forces_joint_action"),
        ("ConcernEmergence.ScaleConcern.w2_dynamics_only_minority_erasure_wall", "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness"),
        ("ConcernEmergence.ScaleConcern.concern_scale_cone_necessity", "GenerativeViability.boundary_sweet_spot_sandwich"),
        ("ConcernEmergence.ScaleConcern.w3_macro_kernel_lifts_to_micro_closedLoop", "OpenOntology.ScaleCondensation.condensedProcess_kernel_iff"),
        ("ConcernEmergence.ScaleConcern.open_careFieldGate_coalition_phase_transition", "Becoming.ScopeDynamics.reciprocal_coupling_stabilizes_scope"),
        ("ConcernEmergence.ScaleConcern.careField_concern_handoff_admits_vulnerable_and_rejects_predator", "GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation"),
        ("ConcernEmergence.ContinuousPhase.approxCondensation_minority_harm_tube", "OpenOntology.ContinuousCondensation.approxCondensation_transfers_viability_kernel"),
        ("ConcernEmergence.ContinuousPhase.approxCondensation_minority_harm_tube", "ObservationalFidelity.viability_risk_transfer_bound"),
        ("ConcernEmergence.QuantumConcern.l3_noncommuting_care_disturbance_wall", "OpenOntology.OperatorTower.tower_stage_noncommuting_disturbance_wall"),
        ("ConcernEmergence.QuantumConcern.l3_entangled_relational_concern_wall", "QuantumOperatorLayer.quantum_local_marginal_cannot_split_bell_action"),
        ("ConcernEmergence.PeriodicTable.concern_emergence_periodic_table", "UniversalKernel.universal_kernel_periodic_table_synthesis"),
        ("ConcernEmergence.PeriodicTable.concern_emergence_periodic_table", "OpenOntology.PeriodicTable.open_ontology_periodic_table"),
        ("ConcernEmergence.PeriodicTable.concern_emergence_periodic_table", "Becoming.ScaleIrreducibility.PeriodicTable.scale_irreducibility_periodic_table"),
        ("ConcernEmergence.PeriodicTable.openFuture_condensation_iff", "OpenOntology.ScaleCondensation.condensedProcess_trace_lift"),
        ("ConcernEmergence.PeriodicTable.openFuture_condensation_iff", "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff"),
        ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "Becoming.Kernel.Modal.exactSummary_iff_fibers"),
        ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "Becoming.ScaleIrreducibility.ContinuousMargin.approxSummary_zero_recovers_exact"),
        ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "OperationalSpace.Models.QuantumL3.l3_commutative_recovers_l2"),
        ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise"),
        ("ConcernEmergence.PeriodicTable.dualCoreConstructiveRow_holds", "ConstructiveSynthesis.ReflectiveCapture.openFuture_not_entails_target_choice"),
        ("ConcernEmergence.ContinuousPhase.measured_error_tube", "discrete_gronwall_prod_general"),
        ("ConcernEmergence.ContinuousPhase.replicatorODE_local_exists", "IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt"),
        ("ConcernEmergence.ContinuousPhase.storage_antitone_of_supply_nonpos", "antitoneOn_of_deriv_nonpos"),
        ("ConcernEmergence.ContinuousPhase.storage_le_gronwallBound", "le_gronwallBound_of_liminf_deriv_right_le"),
        ("ConcernEmergence.PeriodicTable.w3_post_channel_row", "QuantumOperatorLayer.kernelToKraus_applyDensity_diag"),
        ("ConcernEmergence.CompositionalOpen.network_sublevel_and_components_certify", "OperationalSpace.Willems.CyclicNetwork.sublevel_certifies_kernel"),
        ("ConcernEmergence.CompositionalOpen.quadratic_handoff_certifies_kernel", "OperationalSpace.Willems.quadratic_small_gain_certifies_kernel"),
        ("ConcernEmergence.CompositionalOpen.asynchronous_small_gain_escape", "OperationalSpace.Willems.small_gain_gt_one_escapes_parametric"),
        ("ConcernEmergence.PeriodicTable.w3_tower_label_trace", "QuantumOperatorLayer.centralProj_mul_trace_eq"),
    ]
    require(set(joins) == checker.EXPECTED_RULE9_JOINS, "Rule 9 dependency registry mismatch")
    for caller, callee in joins:
        require(caller.startswith("ConcernEmergence."), f"Rule 9 caller must be in ConcernEmergence.*: {caller}")
        require(not callee.startswith("ConcernEmergence."), f"Rule 9 callee must be upstream: {callee}")

    pair_lits = ",\n    ".join(f"(`{c}, `{d})" for c, d in joins)
    snippet_src = f"""import Lean
import ConcernEmergence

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
  IO.println "CONCERN_EMERGENCE_RULE9_OK"
"""
    with tempfile.TemporaryDirectory() as td:
        snippet = Path(td) / "ConcernEmergenceRule9Check.lean"
        snippet.write_text(snippet_src, encoding="utf-8")
        res = subprocess.run(
            [*lean_command, str(snippet)],
            env=lean_env,
            cwd=str(LEAN_WS),
            capture_output=True,
            text=True,
        )
    require(
        res.returncode == 0 and "CONCERN_EMERGENCE_RULE9_OK" in res.stdout,
        f"ConcernEmergence Rule 9 proof-body kernel join check failed:\n{res.stdout}\n{res.stderr}",
    )
    rows: list[dict] = []
    for line in res.stdout.splitlines():
        if not line.startswith("RULE9_ROW\t"):
            continue
        _, caller, caller_mod, callee, callee_mod, in_body, in_type = line.split("\t", 6)
        checker.validate_rule9_owners((caller, callee), caller_mod, callee_mod)
        require(in_body == "true", f"Expected proof-body reference for {caller} -> {callee}")
        rows.append({
            "target": caller,
            "target_module": caller_mod,
            "dependency": callee,
            "dependency_module": callee_mod,
            "in_value": True,
            "in_proof_body": True,
            "in_type": in_type == "true",
            "passed": True,
        })
    require(len(rows) == len(joins), f"Rule 9 row count mismatch: expected {len(joins)}, got {len(rows)}")
    print(f"[PASS] ConcernEmergence Rule 9 proof-body downward joins verified ({len(rows)}/{len(joins)}).", flush=True)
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
    require({spec["name"] for spec in specs} == checker.EXPECTED_TAMPERS, "Tamper registry mismatch")
    cm_specs = countermodel_probe_specs()
    require(len(cm_specs) == 2, f"Expected 2 standalone countermodel specs, found {len(cm_specs)}")
    tamper_probe_specs = [spec for spec in specs if "positive_snippet" in spec]
    all_probe_specs = [*cm_specs, *tamper_probe_specs]
    require({spec["name"] for spec in all_probe_specs} == checker.EXPECTED_PROBE_CONTROLS, "Probe registry mismatch")

    # 1. Mandatory module positive controls + countermodel & appended-probe positive controls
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
            for spec in all_probe_specs
        ]
        positive_controls = [fut.result() for fut in ctrl_futs]
        probe_positive_controls = [fut.result() for fut in probe_ctrl_futs]
    print(
        f"[PASS] Module positive controls ({len(positive_controls)}/{len(NON_ROOT_MODULES)}) and "
        f"countermodel/probe positive controls ({len(probe_positive_controls)}/{len(all_probe_specs)}) compiled cleanly.",
        flush=True,
    )

    # 2. Exact per-declaration axiom audits
    axioms_by_module: dict[str, dict] = {}
    for mod_name, src in mod_srcs:
        env = core_lean_env if mod_name in CORE_ONLY_MODULES else full_lean_env
        axioms_by_module[mod_name] = audit_module_axioms_exact(mod_name, src, lean_command, env)
    print(
        f"[PASS] Exact per-declaration axiom audits verified across all {len(MODULES)} ConcernEmergence modules "
        "(0 authored axioms in Core & ScaleConcern).",
        flush=True,
    )

    # 3. Proof-body Rule 9 kernel downward join checks
    rule9_joins = run_rule9_kernel_dependency_check(lean_command, full_lean_env)

    # 4. Negative semantic tampers
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(
                run_negative_tamper,
                spec,
                lean_command,
                core_lean_env if spec["module"] in CORE_ONLY_MODULES else full_lean_env,
            )
            for spec in specs
        ]
        tampers = [fut.result() for fut in futs]

    all_diag_loc = all(row.get("all_diagnostics_localized") is True for row in tampers)
    require(all_diag_loc, "Not all tamper diagnostics were strictly localized inside target_line_span")

    print(
        f"[PASS] All {len(tampers)}/{len(specs)} ConcernEmergence negative semantic tampers rejected "
        f"with 100% ALL-diagnostic localization!",
        flush=True,
    )
    return {
        "package": "ConcernEmergence",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "all_diagnostics_localized": all_diag_loc,
        "positive_controls_passed": len(positive_controls),
        "positive_controls_total": len(NON_ROOT_MODULES),
        "positive_controls_failed": 0,
        "positive_controls": positive_controls,
        "probe_positive_controls_passed": len(probe_positive_controls),
        "probe_positive_controls_total": len(all_probe_specs),
        "probe_positive_controls_failed": 0,
        "probe_positive_controls": probe_positive_controls,
        "tampers_passed": len(tampers),
        "tampers_total": len(specs),
        "tampers_failed": 0,
        "tampers": tampers,
        "rule9_joins_passed": len(rule9_joins),
        "rule9_joins_total": len(rule9_joins),
        "rule9_joins_failed": 0,
        "rule9_joins": rule9_joins,
        "axioms_by_module": axioms_by_module,
    }


def main() -> int:
    lean_command, _, lean_version = checker.resolve_lean_binary()
    _, ml_libs = checker.mathlib_paths()
    lake_lib = LEAN_WS / ".lake/build/lib/lean"
    if (lake_lib / "ConcernEmergence.olean").is_file():
        report = run_all_tampers(lake_lib, lean_command, ml_libs)
        report["lean_version"] = lean_version
        print(json.dumps(report, indent=2))
        return 0
    index = checker.build_module_index()
    order, mathlib_imports = checker.resolve_closure(index, checker.TARGET_MODULE)
    with tempfile.TemporaryDirectory() as td:
        build_dir = Path(td) / "build"
        build_dir.mkdir(parents=True, exist_ok=True)
        for mod in order:
            mod_path = index[mod][0]
            out_dir = build_dir / Path(*mod.split(".")).parent
            out_dir.mkdir(parents=True, exist_ok=True)
            olean = build_dir / (mod.replace(".", "/") + ".olean")
            env_libs = [p for p in ml_libs if ".lake/packages/" not in str(p)] if mod in CORE_ONLY_MODULES else ml_libs
            env = {**os.environ, "LEAN_PATH": ":".join([str(build_dir)] + [str(p) for p in env_libs])}
            res = subprocess.run(
                [*lean_command, "-o", str(olean), str(mod_path)],
                env=env,
                cwd=str(LEAN_WS),
                capture_output=True,
                text=True,
            )
            require(res.returncode == 0, f"Standalone build failed for {mod}:\n{res.stderr}\n{res.stdout}")
        report = run_all_tampers(build_dir, lean_command, ml_libs)
        report["lean_version"] = lean_version
        report["mathlib_imports_count"] = len(mathlib_imports)
        print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
