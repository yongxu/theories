#!/usr/bin/env python3
"""Rule-9 Tier-1 Caller-Rewire Audit & Patch Plan (`EX1-PUB` -> Slot 5).

Audits all downstream Lean callers and checker/manifest references for the two
referenced zero-declaration compatibility shells on local `main`:
  1. `ObservationalFidelity` -> `ObservationalChannels.ObservationalFidelity`
  2. `FiniteProbKrylov` -> `ProbabilityCore.FiniteProbKrylov`

Strictly read-only against `lean/` (`EXACT_LEAN=0`). Generates deterministic
unified diffs, an ordered solo `-j 1` Slot 5 verification plan, and a tempdir
rewire simulation without mutating the repository checkout.
"""
from __future__ import annotations

import argparse
import difflib
import json
import re
import shutil
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

LEAN_REL_ROOT = Path("experiments/integrated-correction/general-framework/generative-basis/lean")
DEFAULT_JSON_REL = Path("experiments/external-review-kit/results/tier1_rewire_plan.json")


@dataclass(frozen=True)
class ShellSpec:
    """Specification of a single Tier-1 compat-alias shell and its canonical target."""

    shell_module: str
    canonical_import: str
    shell_rel_path: str
    canonical_rel_path: str
    expected_namespaces: tuple[str, ...]
    expected_caller_packages: tuple[str, ...]
    expected_import_files: tuple[str, ...]


SHELL_SPECS: tuple[ShellSpec, ...] = (
    ShellSpec(
        shell_module="ObservationalFidelity",
        canonical_import="ObservationalChannels.ObservationalFidelity",
        shell_rel_path="observational-fidelity/ObservationalFidelity.lean",
        canonical_rel_path="observational-channels/ObservationalChannels/ObservationalFidelity.lean",
        expected_namespaces=("ObservationalFidelity",),
        expected_caller_packages=(
            "CryptoClosure",
            "PolyTimeOversight",
            "ProbabilityClosure",
            "QuantitativeTransfer",
        ),
        expected_import_files=(
            "crypto-closure/CryptoClosure/ComputationalIndistinguishability.lean",
            "crypto-closure/CryptoClosure/ThresholdAndAPSBridge.lean",
            "polytime-oversight/PolyTimeOversight/AsymptoticIndistinguishability.lean",
            "polytime-oversight/PolyTimeOversight/OversightBlindnessAndDelegation.lean",
            "probability-closure/ProbabilityClosure/CausalSCM.lean",
            "probability-closure/ProbabilityClosure/DriftCoupling.lean",
            "probability-closure/ProbabilityClosure/SequentialDetection.lean",
            "quantitative-transfer/QuantitativeTransfer.lean",
        ),
    ),
    ShellSpec(
        shell_module="FiniteProbKrylov",
        canonical_import="ProbabilityCore.FiniteProbKrylov",
        shell_rel_path="finite-prob-krylov/FiniteProbKrylov.lean",
        canonical_rel_path="probability-core/ProbabilityCore/FiniteProbKrylov.lean",
        expected_namespaces=("FiniteProb", "FiniteKrylov", "ProbabilityCore"),
        expected_caller_packages=(
            "DaoliL2",
            "EndogenousDiscovery",
            "SurvivalDistinguishability",
        ),
        expected_import_files=(
            "daoli-l2/DaoliL2HostBridge.lean",
            "endogenous-discovery/EndogenousDiscovery/DistributionalWall.lean",
            "survival-distinguishability/SurvivalDistinguishability.lean",
        ),
    ),
)

PACKAGE_DIR_TO_NAME: dict[str, str] = {
    "crypto-closure": "CryptoClosure",
    "polytime-oversight": "PolyTimeOversight",
    "probability-closure": "ProbabilityClosure",
    "quantitative-transfer": "QuantitativeTransfer",
    "daoli-l2": "DaoliL2",
    "endogenous-discovery": "EndogenousDiscovery",
    "survival-distinguishability": "SurvivalDistinguishability",
}

SLOT5_PACKAGE_CHECKERS: tuple[dict[str, Any], ...] = (
    {
        "package": "CryptoClosure",
        "lake_target": "CryptoClosure",
        "checker": "crypto-closure/check_crypto_closure.py",
        "args": ["--with-tampers"],
    },
    {
        "package": "PolyTimeOversight",
        "lake_target": "PolyTimeOversight",
        "checker": "polytime-oversight/check_polytime_oversight.py",
        "args": ["--with-tampers"],
    },
    {
        "package": "ProbabilityClosure",
        "lake_target": "ProbabilityClosure",
        "checker": "probability-closure/check_probability_closure.py",
        "args": ["--with-tampers"],
    },
    {
        "package": "QuantitativeTransfer",
        "lake_target": "QuantitativeTransfer",
        "checker": "quantitative-transfer/check_quantitative_transfer.py",
        "args": [],
    },
    {
        "package": "DaoliL2",
        "lake_target": "DaoliL2",
        "checker": "daoli-l2/check_daoli_native.py",
        "args": [],
    },
    {
        "package": "EndogenousDiscovery",
        "lake_target": "EndogenousDiscovery",
        "checker": "endogenous-discovery/check_endogenous_discovery.py",
        "args": ["--with-tampers"],
    },
    {
        "package": "SurvivalDistinguishability",
        "lake_target": "SurvivalDistinguishability",
        "checker": "survival-distinguishability/check_survival_distinguishability.py",
        "args": [],
    },
)


def find_repo_root(start: Path | None = None) -> Path:
    """Resolve repository root relative to this script without hardcoded home paths."""
    base = (start or Path(__file__)).resolve()
    for candidate in (base, *base.parents):
        if (candidate / LEAN_REL_ROOT / "periphery-manifest.json").is_file():
            return candidate
    raise RuntimeError("Could not locate repository root containing periphery-manifest.json")


def _package_of_rel(rel_path: str) -> str:
    top_dir = rel_path.split("/", 1)[0]
    return PACKAGE_DIR_TO_NAME.get(top_dir, top_dir)


def _strip_lean_comments(text: str) -> str:
    """Remove block and line comments for accurate import/namespace scanning."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _scan_shell_metadata(lean_root: Path, spec: ShellSpec) -> dict[str, Any]:
    shell_path = lean_root / spec.shell_rel_path
    canonical_path = lean_root / spec.canonical_rel_path
    if not canonical_path.is_file():
        raise RuntimeError(f"Missing canonical target Lean file: {spec.canonical_rel_path}")

    canonical_text = canonical_path.read_text(encoding="utf-8")
    canonical_ns = re.findall(r"^\s*namespace\s+(\S+)", canonical_text, re.MULTILINE)
    missing_ns = [ns for ns in spec.expected_namespaces if ns not in canonical_ns]
    if missing_ns:
        raise RuntimeError(
            f"Canonical target {spec.canonical_rel_path} missing expected namespaces: {missing_ns}"
        )

    if not shell_path.is_file():
        return {
            "shell_module": spec.shell_module,
            "canonical_import": spec.canonical_import,
            "shell_rel_path": (LEAN_REL_ROOT / spec.shell_rel_path).as_posix(),
            "canonical_rel_path": (LEAN_REL_ROOT / spec.canonical_rel_path).as_posix(),
            "shell_retired_in_m5": True,
            "shell_file_exists": False,
            "shell_declaration_count": 0,
            "canonical_namespaces_verified": list(spec.expected_namespaces),
            "open_namespaces_preserved": True,
        }

    shell_text = shell_path.read_text(encoding="utf-8")
    stripped_shell = _strip_lean_comments(shell_text)
    shell_decl_hits = re.findall(
        r"^\s*(?:theorem|lemma|def|structure|inductive|class|abbrev)\b",
        stripped_shell,
        re.MULTILINE,
    )
    if shell_decl_hits:
        raise RuntimeError(
            f"Shell {spec.shell_rel_path} is expected to hold 0 declarations, found {len(shell_decl_hits)}"
        )

    expected_forward = f"import {spec.canonical_import}"
    if expected_forward not in stripped_shell:
        raise RuntimeError(
            f"Shell {spec.shell_rel_path} does not forward to `{expected_forward}`"
        )

    return {
        "shell_module": spec.shell_module,
        "canonical_import": spec.canonical_import,
        "shell_rel_path": (LEAN_REL_ROOT / spec.shell_rel_path).as_posix(),
        "canonical_rel_path": (LEAN_REL_ROOT / spec.canonical_rel_path).as_posix(),
        "shell_retired_in_m5": False,
        "shell_file_exists": True,
        "shell_declaration_count": len(shell_decl_hits),
        "canonical_namespaces_verified": list(spec.expected_namespaces),
        "open_namespaces_preserved": True,
    }


def _strip_comments_keep_lines(text: str) -> str:
    """Remove block and line comments for accurate import/namespace scanning."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _scan_import_callers(lean_root: Path, spec: ShellSpec) -> tuple[list[dict[str, Any]], str]:
    pattern = re.compile(rf"^(\s*import\s+){re.escape(spec.shell_module)}(\s*(?:--.*)?)$")
    hits: list[dict[str, Any]] = []

    for lean_file in sorted(lean_root.rglob("*.lean")):
        if ".lake" in lean_file.parts:
            continue
        rel = lean_file.relative_to(lean_root).as_posix()
        orig_text = lean_file.read_text(encoding="utf-8")
        lines = orig_text.splitlines(keepends=True)
        stripped_lines = _strip_comments_keep_lines(orig_text).splitlines()
        for lineno, stripped_nl in enumerate(stripped_lines, 1):
            m = pattern.match(stripped_nl)
            if m:
                raw_line = lines[lineno - 1]
                raw_no_nl = raw_line.rstrip("\r\n")
                newline = raw_line[len(raw_no_nl) :]
                replacement = f"{m.group(1)}{spec.canonical_import}{m.group(2)}{newline}"
                hits.append(
                    {
                        "package": _package_of_rel(rel),
                        "lean_rel_path": rel,
                        "repo_rel_path": (LEAN_REL_ROOT / rel).as_posix(),
                        "line": lineno,
                        "old_line": raw_no_nl,
                        "new_line": replacement.rstrip("\r\n"),
                    }
                )

    found_files = tuple(sorted(h["lean_rel_path"] for h in hits))
    expected_files = tuple(sorted(spec.expected_import_files))
    if found_files == expected_files:
        found_pkgs = tuple(sorted({h["package"] for h in hits}))
        expected_pkgs = tuple(sorted(spec.expected_caller_packages))
        if found_pkgs != expected_pkgs:
            raise RuntimeError(
                f"Package mismatch for {spec.shell_module}: found={found_pkgs}, expected={expected_pkgs}"
            )
        return hits, "pending_rewire"

    if found_files == ():
        canonical_pat = re.compile(rf"^\s*import\s+{re.escape(spec.canonical_import)}(?:\s|$)")
        missing_canonical: list[str] = []
        for rel in expected_files:
            fp = lean_root / rel
            if not fp.is_file():
                missing_canonical.append(f"{rel} (missing)")
                continue
            stripped_lines = _strip_comments_keep_lines(fp.read_text(encoding="utf-8")).splitlines()
            if not any(canonical_pat.match(ln) for ln in stripped_lines):
                missing_canonical.append(rel)
        if missing_canonical:
            raise RuntimeError(
                f"Zero legacy imports for {spec.shell_module}, but canonical import `{spec.canonical_import}` missing in: {missing_canonical}"
            )
        return [], "fulfilled_zero_remaining_callers"

    raise RuntimeError(
        f"Partial/unexpected caller state for {spec.shell_module}: found={found_files}, expected={expected_files}"
    )


def _scan_secondary_references(lean_root: Path, manifest: dict[str, Any], state: str) -> dict[str, Any]:
    shell_names = {s.shell_module for s in SHELL_SPECS}
    manifest_shells: list[dict[str, Any]] = []
    for mod in manifest.get("modules", []):
        name = mod.get("module")
        if name in shell_names:
            manifest_shells.append(
                {
                    "module": name,
                    "role": mod.get("role"),
                    "layer": mod.get("layer"),
                    "source": mod.get("source"),
                    "receipt": mod.get("receipt"),
                    "checker": mod.get("checker"),
                }
            )
    if state == "shells_retired":
        if manifest_shells:
            raise RuntimeError(f"Expected 0 compat-alias shell entries in manifest post-M5, got: {manifest_shells}")
    elif len(manifest_shells) != 2 or any(m.get("role") != "compat-alias" for m in manifest_shells):
        raise RuntimeError(f"Expected 2 compat-alias shell entries in manifest, got: {manifest_shells}")

    checker_updates: list[dict[str, Any]] = []
    # Check exact known secondary coupling in package checkers & tamper suites
    ed_rule = (
        (
            "endogenous-discovery/check_endogenous_discovery.py",
            '"FiniteProbKrylov"',
            "rewire_required",
            'Update L2_ALLOWED_IMPORTS entry "FiniteProbKrylov" -> "ProbabilityCore.FiniteProbKrylov"',
        )
        if state == "pending_rewire"
        else (
            "endogenous-discovery/check_endogenous_discovery.py",
            '"ProbabilityCore.FiniteProbKrylov"',
            "rewire_fulfilled",
            'L2_ALLOWED_IMPORTS updated to canonical "ProbabilityCore.FiniteProbKrylov" (UFOLD1)',
        )
    )
    if state == "shells_retired":
        cc_text = (lean_root / "crypto-closure/check_crypto_closure.py").read_text(encoding="utf-8")
        if "observational-fidelity/ObservationalFidelity.lean" in cc_text or "layer-joins/LayerJoins" in cc_text:
            raise RuntimeError("Retired shell paths still present in crypto-closure/check_crypto_closure.py FROZEN list")
        pc_tamp_text = (lean_root / "probability-closure/test_probability_closure_tampers.py").read_text(encoding="utf-8")
        if r"AUDIT_IMPORT\tObservationalFidelity" in pc_tamp_text:
            raise RuntimeError("Legacy AUDIT_IMPORT\\tObservationalFidelity mock still present in test_probability_closure_tampers.py")
        rules: tuple[tuple[str, str, str, str], ...] = (
            ed_rule,
            (
                "probability-closure/check_probability_closure.py",
                '"ObservationalFidelity"',
                "keep_denylist_entry",
                "L1_FORBIDDEN_IMPORTS continues to block both ObservationalFidelity and ObservationalChannels (UFOLD1-4)",
            ),
            (
                "probability-closure/test_probability_closure_tampers.py",
                r"AUDIT_IMPORT\tObservationalChannels.ObservationalFidelity",
                "rewired_audit_tamper_post_m5",
                "Mock audit import updated to canonical ObservationalChannels.ObservationalFidelity in M5",
            ),
            (
                "endogenous-discovery/test_endogenous_discovery_tampers.py",
                "import ObservationalFidelity",
                "keep_denylist_tamper",
                "L1 negative tamper test for forbidden L2 import kept intact post-M5 (UFOLD1-4)",
            ),
            (
                "daoli-l2/check_daoli_native.py",
                "_root_.ObservationalFidelity.FinDist",
                "no_change_namespace_preserved",
                "References kernel namespace _root_.ObservationalFidelity.FinDist, preserved identically by ObservationalChannels.ObservationalFidelity",
            ),
            (
                "quantitative-transfer/check_quantitative_transfer.py",
                "ObservationalFidelity",
                "docstring_only_optional",
                "Prose/SCOPE mention only; namespace ObservationalFidelity preserved identically",
            ),
        )
    else:
        rules = (
            ed_rule,
            (
                "crypto-closure/check_crypto_closure.py",
                "observational-fidelity/ObservationalFidelity.lean",
                "keep_during_rewire_update_on_shell_retire",
                "FROZEN list names shell path; keep during caller rewire, drop/update only on atomic M5 shell retirement",
            ),
            (
                "probability-closure/check_probability_closure.py",
                '"ObservationalFidelity"',
                "keep_denylist_entry",
                "L1_FORBIDDEN_IMPORTS already blocks both ObservationalFidelity and ObservationalChannels; keep both",
            ),
            (
                "probability-closure/test_probability_closure_tampers.py",
                r"AUDIT_IMPORT\tObservationalFidelity",
                "rewire_or_keep_audit_tamper",
                "Update tamper fixture if shell is retired; until M5 retirement, keep/verify against ObservationalChannels.ObservationalFidelity",
            ),
            (
                "endogenous-discovery/test_endogenous_discovery_tampers.py",
                "import ObservationalFidelity",
                "keep_denylist_tamper",
                "L1 negative tamper test for forbidden L2 import; keep intact",
            ),
            (
                "daoli-l2/check_daoli_native.py",
                "_root_.ObservationalFidelity.FinDist",
                "no_change_namespace_preserved",
                "References kernel namespace _root_.ObservationalFidelity.FinDist, preserved identically by ObservationalChannels.ObservationalFidelity",
            ),
            (
                "quantitative-transfer/check_quantitative_transfer.py",
                "ObservationalFidelity",
                "docstring_only_optional",
                "Prose/SCOPE mention only; namespace ObservationalFidelity preserved identically",
            ),
        )

    if state in ("fulfilled_zero_remaining_callers", "shells_retired"):
        ed_text = (lean_root / "endogenous-discovery/check_endogenous_discovery.py").read_text(encoding="utf-8")
        if '"FiniteProbKrylov"' in ed_text:
            raise RuntimeError('Stale `"FiniteProbKrylov"` allowlist entry still present in check_endogenous_discovery.py')

    for rel_py, needle, action, note in rules:
        fp = lean_root / rel_py
        if not fp.is_file():
            raise RuntimeError(f"Expected checker/tamper file missing: {rel_py}")
        lines = fp.read_text(encoding="utf-8").splitlines()
        matched_lines = [i + 1 for i, ln in enumerate(lines) if needle in ln]
        if not matched_lines:
            raise RuntimeError(f"Expected needle `{needle}` not found in {rel_py}")
        checker_updates.append(
            {
                "repo_rel_path": (LEAN_REL_ROOT / rel_py).as_posix(),
                "needle": needle,
                "lines": matched_lines,
                "action": action,
                "note": note,
            }
        )

    return {
        "manifest_shells": manifest_shells,
        "checker_and_tamper_references": checker_updates,
        "m5_atomic_shell_retirement_targets": [
            (LEAN_REL_ROOT / "lakefile.toml").as_posix(),
            (LEAN_REL_ROOT / "periphery-manifest.json").as_posix(),
            (LEAN_REL_ROOT / "lean-architecture.json").as_posix(),
            (LEAN_REL_ROOT / "observational-fidelity/ObservationalFidelity.lean").as_posix(),
            (LEAN_REL_ROOT / "finite-prob-krylov/FiniteProbKrylov.lean").as_posix(),
        ],
    }


def _build_unified_diffs(lean_root: Path, hits: list[dict[str, Any]]) -> list[dict[str, str]]:
    by_rel: dict[str, list[dict[str, Any]]] = {}
    for hit in hits:
        by_rel.setdefault(hit["lean_rel_path"], []).append(hit)

    patches: list[dict[str, str]] = []
    for rel, file_hits in sorted(by_rel.items()):
        fp = lean_root / rel
        orig_lines = fp.read_text(encoding="utf-8").splitlines(keepends=True)
        new_lines = list(orig_lines)
        for hit in file_hits:
            idx = hit["line"] - 1
            raw = orig_lines[idx]
            stripped_nl = raw.rstrip("\r\n")
            newline = raw[len(stripped_nl) :]
            new_lines[idx] = f"{hit['new_line']}{newline}"
        repo_rel = (LEAN_REL_ROOT / rel).as_posix()
        diff_text = "".join(
            difflib.unified_diff(
                orig_lines,
                new_lines,
                fromfile=f"a/{repo_rel}",
                tofile=f"b/{repo_rel}",
            )
        )
        patches.append(
            {
                "repo_rel_path": repo_rel,
                "package": file_hits[0]["package"],
                "unified_diff": diff_text,
            }
        )
    return patches


def simulate_rewire_in_tempdir(repo_root: Path, hits: list[dict[str, Any]]) -> dict[str, Any]:
    """Copy the 11 caller files + 1 required checker into a tempdir, apply the rewire, and verify 0 shell imports remain."""
    lean_root = repo_root / LEAN_REL_ROOT
    with tempfile.TemporaryDirectory(prefix="ex1_pub_rewire_sim_") as tmp:
        tmp_root = Path(tmp)
        copied: list[str] = []
        for rel in sorted({h["lean_rel_path"] for h in hits}):
            src = lean_root / rel
            dst = tmp_root / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            copied.append(rel)

        # Apply rewire on temp copies only
        for hit in hits:
            dst = tmp_root / hit["lean_rel_path"]
            lines = dst.read_text(encoding="utf-8").splitlines(keepends=True)
            idx = hit["line"] - 1
            raw = lines[idx]
            stripped_nl = raw.rstrip("\r\n")
            newline = raw[len(stripped_nl) :]
            if stripped_nl != hit["old_line"]:
                raise RuntimeError(f"Tempdir simulation line mismatch in {hit['lean_rel_path']}:{hit['line']}")
            lines[idx] = f"{hit['new_line']}{newline}"
            dst.write_text("".join(lines), encoding="utf-8")

        # Simulate EndogenousDiscovery checker allowlist update on temp copy
        ed_src = lean_root / "endogenous-discovery/check_endogenous_discovery.py"
        ed_dst = tmp_root / "endogenous-discovery/check_endogenous_discovery.py"
        ed_dst.parent.mkdir(parents=True, exist_ok=True)
        ed_text = ed_src.read_text(encoding="utf-8").replace(
            '"FiniteProbKrylov"', '"ProbabilityCore.FiniteProbKrylov"'
        )
        ed_dst.write_text(ed_text, encoding="utf-8")

        # Verify 0 legacy shell imports remain in any simulated file
        leftover_imports: list[str] = []
        legacy_pat = re.compile(r"^\s*import\s+(?:ObservationalFidelity|FiniteProbKrylov)\s*$")
        for rel in copied:
            for lineno, line in enumerate((tmp_root / rel).read_text(encoding="utf-8").splitlines(), 1):
                if legacy_pat.match(line):
                    leftover_imports.append(f"{rel}:{lineno}")

        if leftover_imports:
            raise RuntimeError(f"Leftover legacy shell imports after simulation: {leftover_imports}")

        return {
            "simulated_lean_files": len(copied),
            "rewired_import_lines": len(hits),
            "leftover_legacy_shell_imports": 0,
            "simulated_checker_allowlist_updated": "ProbabilityCore.FiniteProbKrylov" in ed_text,
            "repo_working_tree_untouched": True,
        }


def build_plan(repo_root: Path, run_simulation: bool = True) -> dict[str, Any]:
    """Build or verify completion of the Rule-9 Tier-1 rewire audit and Slot 7 execution plan."""
    lean_root = repo_root / LEAN_REL_ROOT
    manifest = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))

    shells_summary: list[dict[str, Any]] = []
    all_hits: list[dict[str, Any]] = []
    states: set[str] = set()
    for spec in SHELL_SPECS:
        shells_summary.append(_scan_shell_metadata(lean_root, spec))
        hits, spec_state = _scan_import_callers(lean_root, spec)
        all_hits.extend(hits)
        states.add(spec_state)

    if len(states) != 1:
        raise RuntimeError(f"Inconsistent shell rewire state across specs: {sorted(states)}")
    caller_state = next(iter(states))

    retired_flags = {bool(s["shell_retired_in_m5"]) for s in shells_summary}
    if len(retired_flags) != 1:
        raise RuntimeError(f"Partial shell retirement state across Tier-1 specs: {shells_summary}")
    shells_retired = next(iter(retired_flags))
    if shells_retired:
        if caller_state != "fulfilled_zero_remaining_callers":
            raise RuntimeError(
                f"Shell files retired on disk while callers remain unrewired: state={caller_state}"
            )
        state = "shells_retired"
    else:
        state = caller_state

    secondary = _scan_secondary_references(lean_root, manifest, state)

    if state == "pending_rewire":
        patches = _build_unified_diffs(lean_root, all_hits)
        simulation = simulate_rewire_in_tempdir(repo_root, all_hits) if run_simulation else None
        caller_packages = sorted({h["package"] for h in all_hits})
        if len(caller_packages) != 7 or len(all_hits) != 11:
            raise RuntimeError(
                f"Unexpected Tier-1 caller inventory: packages={len(caller_packages)}, lines={len(all_hits)}"
            )
        summary_block: dict[str, Any] = {
            "compat_shells_targeted": len(SHELL_SPECS),
            "caller_packages_count": len(caller_packages),
            "caller_packages": caller_packages,
            "lean_files_to_rewire": len(patches),
            "import_lines_to_rewire": len(all_hits),
            "observational_fidelity_packages": list(SHELL_SPECS[0].expected_caller_packages),
            "observational_fidelity_files": len(SHELL_SPECS[0].expected_import_files),
            "finite_prob_krylov_packages": list(SHELL_SPECS[1].expected_caller_packages),
            "finite_prob_krylov_files": len(SHELL_SPECS[1].expected_import_files),
        }
    else:
        patches = []
        sim_status = "skipped_shells_retired_in_m5" if state == "shells_retired" else "skipped_already_fulfilled"
        simulation = (
            {
                "status": sim_status,
                "simulated_lean_files": 0,
                "rewired_import_lines": 0,
                "leftover_legacy_shell_imports": 0,
                "simulated_checker_allowlist_updated": True,
                "repo_working_tree_untouched": True,
            }
            if run_simulation
            else None
        )
        canonical_packages = sorted({p for s in SHELL_SPECS for p in s.expected_caller_packages})
        canonical_files_count = sum(len(s.expected_import_files) for s in SHELL_SPECS)
        summary_block = {
            "compat_shells_targeted": len(SHELL_SPECS),
            "remaining_caller_packages_count": 0,
            "remaining_caller_packages": [],
            "remaining_lean_files": 0,
            "remaining_import_lines": 0,
            "canonical_verified_packages_count": len(canonical_packages),
            "canonical_verified_packages": canonical_packages,
            "canonical_verified_files": canonical_files_count,
            "observational_fidelity_remaining_files": 0,
            "finite_prob_krylov_remaining_files": 0,
            "observational_fidelity_canonical_files": len(SHELL_SPECS[0].expected_import_files),
            "finite_prob_krylov_canonical_files": len(SHELL_SPECS[1].expected_import_files),
        }

    slot7_commands = [
        f"PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 lake +leanprover/lean4:v4.30.0-rc2 build {entry['lake_target']}"
        for entry in SLOT5_PACKAGE_CHECKERS
    ] + [
        f"PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 python3 -B -O { (LEAN_REL_ROOT / entry['checker']).as_posix() } {' '.join(entry['args'])}".rstrip()
        for entry in SLOT5_PACKAGE_CHECKERS
    ] + [
        f"PYTHONDONTWRITEBYTECODE=1 python3 -B -O {(LEAN_REL_ROOT / 'check_periphery.py').as_posix()} --check-stale --check-tampers",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools.research.tests.test_anti_drift_gates tools.research.tests.test_lean_manifest_sync -v",
    ]

    report: dict[str, Any] = {
        "schema_version": 2,
        "task": "EX1-PUB_Rule9_Tier1_Caller_Rewire_Plan",
        "status": state,
        "slot_target": "Slot 7 (UFOLD1)",
        "execution_mode": "EXACT_LEAN=0_static_audit",
        "summary": summary_block,
        "shells": shells_summary,
        "import_rewires": all_hits,
        "patches": patches,
        "secondary_references": secondary,
        "slot5_ordered_verification_commands": slot7_commands,
        "tempdir_simulation": simulation,
    }

    serialized = json.dumps(report, indent=2, ensure_ascii=False)
    forbidden_prefix = "/" + "Users/"
    if forbidden_prefix in serialized:
        raise RuntimeError("Forbidden absolute home path detected in serialized Tier-1 rewire plan")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit & stage Rule-9 Tier-1 7-caller rewire plan (EXACT_LEAN=0).")
    parser.add_argument("--check-only", action="store_true", help="Verify live callers match expected 7-package inventory and exit.")
    parser.add_argument("--json", action="store_true", help="Print full JSON plan to stdout.")
    parser.add_argument("--diff", action="store_true", help="Print unified diffs for all 11 Lean files.")
    parser.add_argument("--write-json", action="store_true", help="Write deterministic JSON plan to results/tier1_rewire_plan.json.")
    args = parser.parse_args(argv)

    repo_root = find_repo_root()
    plan = build_plan(repo_root, run_simulation=True)

    if args.write_json:
        out_path = repo_root / DEFAULT_JSON_REL
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.diff:
        for patch in plan["patches"]:
            sys.stdout.write(patch["unified_diff"])
        return 0

    if args.json:
        sys.stdout.write(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
        return 0

    summary = plan["summary"]
    if plan["status"] == "pending_rewire":
        sys.stdout.write(
            "TIER1_REWIRE_PLAN_OK "
            f"shells={summary['compat_shells_targeted']} "
            f"packages={summary['caller_packages_count']} "
            f"files={summary['lean_files_to_rewire']} "
            f"lines={summary['import_lines_to_rewire']} "
            f"sim_leftover={plan['tempdir_simulation']['leftover_legacy_shell_imports']}\n"
        )
    elif plan["status"] == "shells_retired":
        sys.stdout.write(
            "TIER1_REWIRE_SHELLS_RETIRED "
            f"shells={summary['compat_shells_targeted']} "
            f"remaining_packages={summary['remaining_caller_packages_count']} "
            f"remaining_files={summary['remaining_lean_files']} "
            f"remaining_lines={summary['remaining_import_lines']} "
            f"canonical_verified_files={summary['canonical_verified_files']}\n"
        )
    else:
        sys.stdout.write(
            "TIER1_REWIRE_FULFILLED "
            f"shells={summary['compat_shells_targeted']} "
            f"remaining_packages={summary['remaining_caller_packages_count']} "
            f"remaining_files={summary['remaining_lean_files']} "
            f"remaining_lines={summary['remaining_import_lines']} "
            f"canonical_verified_files={summary['canonical_verified_files']}\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
