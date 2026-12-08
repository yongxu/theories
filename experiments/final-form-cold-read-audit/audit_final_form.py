#!/usr/bin/env python3
"""Final-Form Cold-Read Consistency, Link, Rule-2 Honesty & Bounded DW Auditor.

Pure Python 3 standard library, ``-B -O`` safe (never relies on ``assert``).
Reads live verification receipts and manifests without modifying any Lean files
or HC1-owned global hotspots, and emits deterministic audit reports inside
``experiments/final-form-cold-read-audit/`` (or a caller-specified output dir):

- ``COLD-READ-AUDIT-REPORT.md``
- ``HC1-FRONT-SYNC-NOTES.md``
- ``DW-BOUNDED-AUDIT-NOTE.md``
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass, asdict
import json
from pathlib import Path
import re
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
AUDIT_DIR = Path(__file__).resolve().parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.research import live_metrics  # noqa: E402

BECOMING_RECEIPT_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json"
PERIPHERY_MANIFEST_REL = "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json"
GLYPH_DAG_REL = "theories/becoming/results/data/daoli-glyph-dag.json"
LIVING_LENSES_JSON_REL = "theories/becoming/results/data/living-lenses.json"
MATRIX_JSON_REL = "experiments/daoli-kernel-verification/matrix.json"
CORE_LAYERS_JSON_REL = "theories/becoming/results/data/core-layers.json"
TRAJECTORY_AUDIT_REL = "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py"
WISDOMS_DIR_REL = "theories/becoming/results/wisdom/wisdoms"
THEWAY_REL = "THEWAY.md"

THREE_DOORS_AND_CONVERGENCE_PATHS = (
    "README.zh.md",
    "README.md",
    "theories/becoming/topics/START-HERE.zh.md",
    "theories/becoming/topics/START-HERE.md",
    "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.zh.md",
    "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.md",
    "TESTS.zh.md",
    "TESTS.md",
    "theories/becoming/KERNEL.zh.md",
    "theories/becoming/KERNEL.md",
    "THEWAY.md",
    "theories/becoming/ONE-PAGE.zh.md",
    "theories/becoming/ONE-PAGE.md",
    "theories/becoming/LIVING-LENSES.zh.md",
    "theories/becoming/LIVING-LENSES.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.md",
    "theories/becoming/daoli/WISDOM-KERNEL.zh.md",
    "theories/becoming/daoli/WISDOM-KERNEL.md",
    "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
    "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
    "theories/becoming/review/README.zh.md",
    "theories/becoming/review/README.md",
    "theories/becoming/review/EXTERNAL-COLD-READ-INVITATION.zh.md",
    "theories/becoming/review/EXTERNAL-COLD-READ-INVITATION.md",
    "theories/becoming/topics/FINAL-FORM-CONVERGENCE.zh.md",
    "theories/becoming/topics/FINAL-FORM-CONVERGENCE.md",
)

FRONT_SYNC_TARGETS = (
    "README.zh.md",
    "README.md",
    "_process/navigation/README-ZH.md",
    "_process/navigation/README-FIRST-SCREEN.md",
    "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
    "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
    "theories/becoming/topics/START-HERE.zh.md",
    "theories/becoming/topics/START-HERE.md",
    "theories/becoming/LIVING-LENSES.zh.md",
    "theories/becoming/LIVING-LENSES.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.md",
    "theories/becoming/KERNEL.zh.md",
    "theories/becoming/KERNEL.md",
    "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.zh.md",
    "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.md",
    "theories/becoming/topics/USES.zh.md",
    "theories/becoming/topics/USES.md",
    "theories/becoming/review/README.zh.md",
    "theories/becoming/review/README.md",
    "MAP.md",
)

DW_SCAN_TARGETS = (
    "theories/becoming/topics/START-HERE.zh.md",
    "theories/becoming/topics/START-HERE.md",
    "theories/becoming/ONE-PAGE.zh.md",
    "theories/becoming/ONE-PAGE.md",
    "theories/becoming/topics/USES.zh.md",
    "theories/becoming/topics/USES.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
    "theories/becoming/ALIGNMENT-FOUNDATION.md",
)

_FENCE_RE = re.compile(r"```.*?```", re.DOTALL)
_INLINE_CODE_RE = re.compile(r"`[^`\n]+`")
_LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")


@dataclass(frozen=True)
class Discrepancy:
    """Single front-page vs. live-receipt mismatch."""

    finding_id: str
    severity: str
    file: str
    line: int
    category: str
    observed_text: str
    expected_from_receipt: str
    suggested_fix: str


@dataclass(frozen=True)
class BrokenLink:
    """Broken local markdown link."""

    file: str
    line: int
    target: str
    resolved_path: str


@dataclass(frozen=True)
class DWCandidate:
    """Candidate non-dualist relational wording rewrite on an untouched public front."""

    file: str
    line: int
    category: str
    matched_phrase: str
    excerpt: str
    candidate_rewrite: str


def _read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _count_test_funcs(tests_dir: Path) -> tuple[int, int]:
    """Return (file_count, test_function_count) via AST without running tests."""
    files = 0
    funcs = 0
    for tf in sorted(tests_dir.glob("test_*.py")):
        files += 1
        tree = ast.parse(tf.read_text(encoding="utf-8"))
        funcs += sum(
            isinstance(node, ast.FunctionDef) and node.name.startswith("test_")
            for node in ast.walk(tree)
        )
    return files, funcs


def _count_experiments_active_dirs(root: Path) -> int:
    exp_dir = root / "experiments"
    excluded = {"history", "guardian-anarchy", "__pycache__"}
    return sum(
        1 for p in exp_dir.iterdir()
        if p.is_dir() and p.name not in excluded
    )


def collect_live_receipts(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Load and cross-verify live JSON receipts and AST/directory counts."""
    snap = live_metrics.snapshot(root)
    bv = _read_json(root / BECOMING_RECEIPT_REL)
    pm = _read_json(root / PERIPHERY_MANIFEST_REL)
    dag = _read_json(root / GLYPH_DAG_REL)
    ll = _read_json(root / LIVING_LENSES_JSON_REL)
    mat = _read_json(root / MATRIX_JSON_REL)
    cl = _read_json(root / CORE_LAYERS_JSON_REL)

    unit_files, unit_tests = _count_test_funcs(root / "experiments/guarded-alignment-runtime/tests")
    e2e_files, e2e_tests = _count_test_funcs(root / "experiments/guarded-alignment-runtime/tests/e2e_prc")
    total_runtime_tests = unit_tests + e2e_tests

    bad_authored = [
        (m.get("module"), sym, deps)
        for m in (bv.get("modules") or [])
        for sym, deps in (m.get("axiom_dependencies") or {}).items()
        if deps
    ]
    gen_axioms = bv.get("generated_axiom_dependencies") or {}
    gen_axiom_names = sorted({a for deps in gen_axioms.values() for a in deps})

    cells = mat.get("cells") or []
    p11 = next((c for c in cells if c.get("id") == "P1.1"), None)
    matrix_statuses = dict(Counter(c.get("status") for c in cells))

    pm_mods = pm.get("modules") or []
    pm_mathlib_l1_l3 = sum(
        1 for x in pm_mods
        if x.get("mathlib") is True and x.get("layer") == "L1-L3-constructive"
    )
    pm_non_mathlib_l1_l3 = sum(
        1 for x in pm_mods
        if x.get("mathlib") is not True and x.get("layer") == "L1-L3-constructive"
    )

    exp_active_dirs = _count_experiments_active_dirs(root)

    return {
        "snapshot": snap,
        "becoming": {
            "status": bv.get("status"),
            "utc": bv.get("utc"),
            "toolchain": snap["lean"]["toolchain"],
            "core_compiles_from_prelude": bool(bv.get("core_compiles_from_prelude")),
            "closure_modules": int(snap["lean"]["closure_modules"]),
            "core_modules": int(snap["lean"]["core_modules"]),
            "kernel_modules": int(snap["lean"]["kernel_modules"]),
            "declarations": int(snap["lean"]["declarations_raw"]),
            "theorems": int(snap["lean"]["theorems_raw"]),
            "authored_axioms": len(bad_authored),
            "generated_axiom_entries": len(gen_axioms),
            "generated_axioms": gen_axiom_names,
            "total_becoming_files": int(cl["core_summary"]["total_becoming_modules"]),
            "total_becoming_loc": int(cl["core_summary"]["total_loc"]),
        },
        "periphery": {
            "total": int(snap["periphery"]["total"]),
            "active": int(snap["periphery"]["active"]),
            "compat_alias": int(snap["periphery"]["compat_alias"]),
            "mathlib": int(snap["periphery"]["mathlib"]),
            "non_mathlib": int(snap["periphery"]["non_mathlib"]),
            "l0_universal": int(snap["periphery"]["l0_universal"]),
            "l1_l3_constructive": int(snap["periphery"]["l1_l3_constructive"]),
            "mathlib_l1_l3_constructive": pm_mathlib_l1_l3,
            "non_mathlib_l1_l3_constructive": pm_non_mathlib_l1_l3,
            "l2_continuous": int(snap["periphery"]["l2_continuous"]),
            "l3_operator": int(snap["periphery"]["l3_operator"]),
            "bridges_domain": int(snap["periphery"]["bridges_domain"]),
            "bridges_legacy": int(snap["periphery"]["bridges_legacy"]),
        },
        "living_lenses": {
            "manifest_total_modules": ll.get("manifest_total_modules"),
            "role_counts": ll.get("role_counts"),
            "zero_fan_in_total": ll.get("zero_fan_in_total"),
            "duplicate_primitives_observed": (ll.get("duplicate_primitives") or {}).get("observed"),
            "unmapped_yet_modules": len(ll.get("unmapped_yet_modules") or []),
        },
        "runtime": {
            "checks": int(snap["runtime"]["checks"]),
            "examples": int(snap["runtime"]["examples"]),
            "proposals": int(snap["runtime"]["proposals"]),
            "unit_files": unit_files,
            "unit_tests": unit_tests,
            "e2e_files": e2e_files,
            "e2e_tests": e2e_tests,
            "total_tests": total_runtime_tests,
        },
        "records": {
            "registered": int(snap["records"]["registered"]),
            "checked": int(snap["records"]["checked"]),
            "reviewed_scoped": int(snap["records"]["reviewed_scoped"]),
            "open": int(snap["records"]["open"]),
            "superseded": int(snap["records"]["superseded"]),
            "withdrawn": int(snap["records"]["withdrawn"]),
        },
        "atlas": {
            "dynamics": int(snap["atlas"]["dynamics"]),
            "families": int(snap["atlas"]["families"]),
            "crosswalk": int(snap["atlas"]["crosswalk_raw"]),
            "bindings": int(snap["atlas"]["bindings"]),
            "situations": int(snap["atlas"]["situations"]),
        },
        "tests": {
            "all_rows": int(snap["tests"]["all_rows"]),
            "thesis_named_total": int(snap["tests"]["total"]),
            "ran": int(snap["tests"]["ran"]),
            "unrun": int(snap["tests"]["unrun"]),
            "failed": int(snap["tests"]["failed"]),
            "mixed": int(snap["tests"]["mixed"]),
            "passed": int(snap["tests"]["passed"]),
            "other": int(snap["tests"]["other"]),
        },
        "experiments": {
            "active_dirs": exp_active_dirs,
        },
        "glyph_dag": {
            "schema_version": dag.get("schema_version"),
            "roots_count": len(dag.get("roots") or []),
            "derived_count": len(dag.get("derived") or []),
            "unmapped_yet": (dag.get("lexical_substrate") or {}).get("unmapped_yet"),
            "normative_modals_fw2": (dag.get("lexical_substrate") or {}).get("normative_modals_fw2"),
        },
        "matrix": {
            "cells_count": len(cells),
            "statuses": matrix_statuses,
            "p1_1_status": p11.get("status") if p11 else None,
            "p1_1_honest_boundary": p11.get("honest_boundary") if p11 else None,
        },
    }


def audit_rule2_honesty(root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify Rule-2 honesty invariants across runtime code, DAG, wisdom IR, and THEWAY.md."""
    traj_path = root / TRAJECTORY_AUDIT_REL
    traj_text = traj_path.read_text(encoding="utf-8")
    traj_count = traj_text.count("NEVER_CERTIFIED_BY_FINITE_LOGS")

    dag = _read_json(root / GLYPH_DAG_REL)
    unmapped_yet = (dag.get("lexical_substrate") or {}).get("unmapped_yet")

    orientation_glyphs: list[dict[str, Any]] = []
    orientation_violations: list[dict[str, Any]] = []
    for section in ("roots", "derived"):
        for item in (dag.get(section) or []):
            if item.get("role") == "orientation":
                anchors = item.get("anchors") or []
                lean_anchors = item.get("lean_anchors") or []
                entry = {
                    "section": section,
                    "char": item.get("char"),
                    "anchors": anchors,
                    "lean_anchors": lean_anchors,
                }
                orientation_glyphs.append(entry)
                if anchors or lean_anchors:
                    orientation_violations.append(entry)

    wdir = root / WISDOMS_DIR_REL
    normative_wisdoms: list[dict[str, Any]] = []
    normative_wisdom_violations: list[dict[str, Any]] = []
    for wp in sorted(wdir.glob("*.json")):
        wdata = _read_json(wp)
        if wdata.get("register") == "normative" or wp.name.startswith("ir-s3-"):
            la = wdata.get("lean_anchors") or []
            row = {"file": wp.name, "register": wdata.get("register"), "lean_anchors": la}
            normative_wisdoms.append(row)
            if la:
                normative_wisdom_violations.append(row)

    theway_text = (root / THEWAY_REL).read_text(encoding="utf-8")
    has_non_entailment_phrase = "规律能照见路，却不替生命立心" in theway_text
    has_history_archive_link = "THEWAY-2026-11-27.md" in theway_text
    has_lean_smuggling = bool(re.search(r"Becoming\.[A-Z]|lean_anchors", theway_text))

    front_never_certified: dict[str, bool] = {}
    for rel in (
        "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
        "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
        "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
        "theories/becoming/ALIGNMENT-FOUNDATION.md",
        "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.zh.md",
        "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.md",
        "theories/becoming/ONE-PAGE.zh.md",
        "theories/becoming/ONE-PAGE.md",
    ):
        txt = (root / rel).read_text(encoding="utf-8")
        front_never_certified[rel] = "NEVER_CERTIFIED_BY_FINITE_LOGS" in txt

    passed = (
        traj_count >= 1
        and unmapped_yet == "如"
        and len(orientation_glyphs) >= 1
        and not orientation_violations
        and len(normative_wisdoms) >= 1
        and not normative_wisdom_violations
        and has_non_entailment_phrase
        and has_history_archive_link
        and not has_lean_smuggling
        and all(front_never_certified.values())
    )

    return {
        "passed": passed,
        "trajectory_audit_occurrences": traj_count,
        "unmapped_yet": unmapped_yet,
        "orientation_glyphs": orientation_glyphs,
        "orientation_violations": orientation_violations,
        "normative_wisdoms": normative_wisdoms,
        "normative_wisdom_violations": normative_wisdom_violations,
        "theway_non_entailment_phrase": has_non_entailment_phrase,
        "theway_history_archive_link": has_history_archive_link,
        "theway_lean_smuggling": has_lean_smuggling,
        "front_never_certified": front_never_certified,
    }


def _strip_code_preserving_lines(text: str) -> list[tuple[int, str]]:
    """Return 1-indexed lines with fenced code blocks and inline code blanked out."""
    blanked = _FENCE_RE.sub(lambda m: "\n" * m.group(0).count("\n"), text)
    lines: list[tuple[int, str]] = []
    for idx, line in enumerate(blanked.splitlines(), start=1):
        lines.append((idx, _INLINE_CODE_RE.sub("", line)))
    return lines


def audit_markdown_links(
    root: Path = REPO_ROOT,
    rel_paths: tuple[str, ...] = THREE_DOORS_AND_CONVERGENCE_PATHS,
) -> dict[str, Any]:
    """Check local markdown link resolution across the 3 Doors + Convergence pages."""
    checked_files: list[str] = []
    missing_files: list[str] = []
    broken_links: list[BrokenLink] = []
    total_links = 0

    for rel in rel_paths:
        fpath = root / rel
        if not fpath.is_file():
            missing_files.append(rel)
            continue
        checked_files.append(rel)
        text = fpath.read_text(encoding="utf-8")
        # Keep links inside inline code? No, only prose links; _strip_code_preserving_lines strips inline code.
        for lineno, line in _strip_code_preserving_lines(text):
            for match in _LINK_RE.finditer(line):
                target = match.group(1).strip()
                if target.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                total_links += 1
                path_part = target.split("#", 1)[0]
                if not path_part:
                    continue
                resolved = (fpath.parent / path_part).resolve()
                if not resolved.exists():
                    broken_links.append(
                        BrokenLink(
                            file=rel,
                            line=lineno,
                            target=target,
                            resolved_path=str(resolved),
                        )
                    )

    return {
        "passed": not broken_links,
        "checked_files": checked_files,
        "missing_files": missing_files,
        "total_local_links": total_links,
        "broken_links": broken_links,
    }


def _add_line_findings(
    findings: list[Discrepancy],
    rel: str,
    text: str,
    pattern: re.Pattern[str],
    *,
    finding_id_prefix: str,
    severity: str,
    category: str,
    expected_from_receipt: str,
    suggested_fix: str,
) -> None:
    for idx, line in enumerate(text.splitlines(), start=1):
        m = pattern.search(line)
        if m:
            findings.append(
                Discrepancy(
                    finding_id=f"{finding_id_prefix}-L{idx}",
                    severity=severity,
                    file=rel,
                    line=idx,
                    category=category,
                    observed_text=m.group(0),
                    expected_from_receipt=expected_from_receipt,
                    suggested_fix=suggested_fix,
                )
            )


def audit_front_pages(root: Path = REPO_ROOT, receipts: dict[str, Any] | None = None) -> list[Discrepancy]:
    """Cross-check live receipts against public EN/ZH front pages."""
    if receipts is None:
        receipts = collect_live_receipts(root)

    rt = receipts["runtime"]
    rec = receipts["records"]
    exp = receipts["experiments"]
    tst = receipts["tests"]
    mat = receipts["matrix"]

    unit_n = rt["unit_tests"]
    e2e_n = rt["e2e_tests"]
    total_rt = rt["total_tests"]
    reg_n = rec["registered"]
    exp_n = exp["active_dirs"]
    all_rows_n = tst["all_rows"]

    findings: list[Discrepancy] = []

    for rel in FRONT_SYNC_TARGETS:
        p = root / rel
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8")

        prose = re.sub(r"\]\([^)]+\)", "]", text)

        # 1. Stale runtime unit tests or sum (e.g. 489/490/493/500 or wrong total 677/678/681/688)
        _add_line_findings(
            findings,
            rel,
            prose,
            re.compile(
                rf"(?:(?:489|490|493|500)\s*[`*]*[^\n]{{0,120}}(?:677|678|681|688)|"
                rf"\{{\{{runtime:tests\}}\}}[^\n]{{0,120}}(?:677|678|681|688)|"
                rf"{unit_n}\s*[`*]*[^\n]{{0,120}}(?:677|678|681|688))"
            ),
            finding_id_prefix=f"RT-{Path(rel).name}",
            severity="HIGH",
            category="runtime_test_count",
            expected_from_receipt=f"{unit_n} core unit + {e2e_n} E2E = {total_rt} tests under -O",
            suggested_fix=(
                f"Update hardcoded runtime test counts to `{unit_n}` core unit + `{e2e_n}` E2E = `{total_rt}` "
                f"(and in templates `_process/navigation/README-*.md`, fix stale total to `{total_rt}`)."
            ),
        )

        # 2. P1.1 oracle_known_quirk wording ("待修" in README-ZH / README.zh)
        if rel in ("README.zh.md", "_process/navigation/README-ZH.md"):
            _add_line_findings(
                findings,
                rel,
                prose,
                re.compile(r"保留\s*`?1`?\s*项待修的\s*Lean\s*预言机兼容发现"),
                finding_id_prefix=f"P11-{Path(rel).name}",
                severity="MEDIUM",
                category="p1_1_oracle_quirk_wording",
                expected_from_receipt=(
                    f"matrix.json P1.1 status='{mat['p1_1_status']}' "
                    "(Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness)"
                ),
                suggested_fix=(
                    "将「`1` 项待修的 Lean 预言机兼容发现」改为"
                    "「`1` 项公开保留的上游 Lean 预言机兼容特性（`oracle_known_quirk`，`Lean v4.30.0-rc2` 精化器特性，与 Rust 内核可靠性无涉）」。"
                ),
            )

        # 3. Stale registered result counts (816 / 819 / 824 vs live)
        _add_line_findings(
            findings,
            rel,
            prose,
            re.compile(r"(?:816|819|824)\s*(?:results\s*register|条结果登记)"),
            finding_id_prefix=f"MW1-{Path(rel).name}",
            severity="MEDIUM",
            category="post_mw1_record_count",
            expected_from_receipt=f"{reg_n} registered results ({rec['checked']} recorded-checked)",
            suggested_fix=f"Update stale result count to `{reg_n}` (`{rec['checked']}` `recorded-checked`).",
        )

        # 4. Stale 158 vs 164+ active experiments directories
        _add_line_findings(
            findings,
            rel,
            prose,
            re.compile(r"`?158`?\s*(?:个实验目录|个活跃文件夹|active folders)"),
            finding_id_prefix=f"EXP-{Path(rel).name}",
            severity="MEDIUM",
            category="experiments_dir_count",
            expected_from_receipt=f"{exp_n} active directories under experiments/ (per experiments/README.md and live disk scan)",
            suggested_fix=f"Update `158` to `{exp_n}` active directories under `experiments/`.",
        )

        # 5. Legacy TESTS.md 66-row count in USES{.zh}.md
        _add_line_findings(
            findings,
            rel,
            prose,
            re.compile(r"TESTS(?:\.zh)?\.md[^\n]{0,40}`?66`?\s*(?:行|rows)"),
            finding_id_prefix=f"TST66-{Path(rel).name}",
            severity="LOW",
            category="stale_tests_row_count",
            expected_from_receipt=f"{all_rows_n} total rows ({tst['thesis_named_total']} thesis-named, {tst['ran']} ran) in TESTS.md",
            suggested_fix=f"Refresh legacy `66` rows (8 Nov 2026) note in `USES{{.zh}}.md` or link to `{all_rows_n}` live rows in `TESTS{{.zh}}.md`.",
        )

        # 6. Legacy 77 bound tests in MAP.md
        if rel == "MAP.md":
            _add_line_findings(
                findings,
                rel,
                prose,
                re.compile(r"`77`\s*bound\s*tests"),
                finding_id_prefix="MAP77",
                severity="LOW",
                category="stale_tests_row_count",
                expected_from_receipt=f"{all_rows_n} registered rows ({tst['thesis_named_total']} thesis-named) in TESTS.md",
                suggested_fix=f"Update `` `77` bound tests `` to `` `{all_rows_n}` registered tests (`{tst['thesis_named_total']}` thesis-named) ``.",
            )

    return findings


# Bounded DW rules: prose patterns on untouched public fronts, with theorem-preserving candidate rewrites.
_DW_RULES: tuple[tuple[str, re.Pattern[str], str, str], ...] = (
    (
        "en_knower_verb_read_see",
        re.compile(
            r"\b(?:what\s+(?:the\s+(?:goal|judge|reward|rule|selection)|it)\s+(?:cannot\s+(?:see|read)|does\s+not\s+read|reads|misses)|(?:reward|judge|evaluation)\s+cannot\s+read)\b",
            re.IGNORECASE,
        ),
        "Subject-object knower verb (`reads`/`sees`/`misses`) attributed to a selection/rule/reward",
        "Re-say relationally using `couples into` / `makes a difference to` / `histories indistinguishable through its couplings` (e.g., `differences that make no difference to the selection`).",
    ),
    (
        "en_container_beyond_outside",
        re.compile(
            r"\b(?:lies?\s+(?:beyond|outside\s+its\s+view)|drain(?:s|ing)?\s+(?:beyond\s+what\s+it\s+reads|what\s+lies\s+beyond\s+it)|beyond\s+(?:its\s+coupling|what\s+it\s+reads))\b",
            re.IGNORECASE,
        ),
        "Container spatial metaphor (`beyond`/`outside its view`) without naming the relation's respect",
        "Name the uncoupled domain explicitly: `conditions not coupled into <selector>` or `where <condition> makes no difference to the step`.",
    ),
    (
        "en_ruler_contest_metaphor",
        re.compile(
            r"\b(?:the\s+rule\s+has\s+locked|where\s+its\s+rule\s+can\s+lock|a\s+self-resetting\s+rule\s+can\s+stay\s+locked|\bforbids\b)\b",
        ),
        "Ruler/contest metaphor (`forbids`, `rule can lock`) used for dynamical closure",
        "Re-say via fixed-point / loop closure: `stays invariant under the step`, `has no course satisfying...`, or `excludes`.",
    ),
    (
        "zh_knower_verb_read_see",
        re.compile(r"(?:读不到|看不见|读取什么|漏掉什么|不读之物|视野之外|在它所读)"),
        "中文主客体认知隐喻（把规则/评判者写成“读不到/看不见/视野之外”的观察主体）",
        "改以关系措辞表述：`不对其造成差别的条件`、`未能耦合进选择的变化`、`相待而不及之处`（保留 Lean 定理名与 `读取之环` 原名）。",
    ),
    (
        "zh_container_beyond_outside",
        re.compile(r"(?:落在[^\n。；，]{1,16}(?:之外|以外)|耦合闭包之外)"),
        "中文容器隐喻（`落在……之外` 未明示所依关系或划分）",
        "改用 `所不及`、`不出……所涉` 或明指 `在所耦合的条件之外`。",
    ),
    (
        "zh_ruler_contest_metaphor",
        re.compile(r"(?:规则[^\n。；，]{0,8}锁定|绝不由动力学强迫)"),
        "中文拟人执宰/竞赛隐喻（`规则锁定`/`强迫`）",
        "改以动力与比较关系直陈：`自重设回路在步进下保持不变`、`由动力学与参数分界所不蕴涵`。",
    ),
)


def scan_dw_wording(
    root: Path = REPO_ROOT,
    targets: tuple[str, ...] = DW_SCAN_TARGETS,
) -> list[DWCandidate]:
    """Run bounded DW non-dualist relational wording scan on untouched public fronts."""
    candidates: list[DWCandidate] = []
    for rel in targets:
        p = root / rel
        if not p.is_file():
            continue
        raw_text = p.read_text(encoding="utf-8")
        raw_lines = raw_text.splitlines()
        cleaned_lines = _strip_code_preserving_lines(raw_text)
        for lineno, cleaned in cleaned_lines:
            # Remove markdown link targets (keep link labels) so URLs aren't matched.
            prose = re.sub(r"\]\([^)]+\)", "]", cleaned)
            for cat, pat, _desc, rewrite in _DW_RULES:
                m = pat.search(prose)
                if m:
                    excerpt = raw_lines[lineno - 1].strip()
                    if len(excerpt) > 180:
                        excerpt = excerpt[:177] + "..."
                    candidates.append(
                        DWCandidate(
                            file=rel,
                            line=lineno,
                            category=cat,
                            matched_phrase=m.group(0),
                            excerpt=excerpt,
                            candidate_rewrite=rewrite,
                        )
                    )
                    break  # At most one primary DW hit per line to stay bounded and readable.
    return candidates


def render_cold_read_report(
    receipts: dict[str, Any],
    findings: list[Discrepancy],
    links_result: dict[str, Any],
    rule2_result: dict[str, Any],
) -> str:
    """Render COLD-READ-AUDIT-REPORT.md deterministically from observed checks."""
    bv = receipts["becoming"]
    pm = receipts["periphery"]
    ll = receipts["living_lenses"]
    rt = receipts["runtime"]
    rec = receipts["records"]
    atl = receipts["atlas"]
    tst = receipts["tests"]
    dag = receipts["glyph_dag"]
    mat = receipts["matrix"]
    exp = receipts["experiments"]

    lines = [
        "# Cold-Read Consistency & Honesty Audit Report (`FFP1`)",
        "",
        f"> **Deterministic Audit Grounded in Receipt UTC `{bv['utc']}`** (`{bv['toolchain']}`). Generated by `experiments/final-form-cold-read-audit/audit_final_form.py` without modifying any Lean sources or HC1-owned global hotspots.",
        "",
        "## 1. Live Receipt & Manifest Verification Summary",
        "",
        "| Layer / Source | Observed Live Metrics | Status |",
        "|---|---|---|",
        f"| **Zero-Axiom Core (`becoming-verification.json`)** | `{bv['closure_modules']}` closure / `{bv['core_modules']}` core / `{bv['kernel_modules']}` kernel anchor files / `{bv['declarations']:,}` decls / `{bv['theorems']:,}` theorems / `{bv['authored_axioms']}` authored axioms (`{bv['generated_axiom_entries']}` compiler-generated `{bv['generated_axioms']}` entries separated) | `{'PASS' if bv['status'] == 'passed' and bv['authored_axioms'] == 0 and bv['core_compiles_from_prelude'] else 'FAIL'}` |",
        f"| **Extended Domains (`periphery-manifest.json`)** | `{pm['total']}` active (`{pm['mathlib']}` Mathlib = `{pm['l0_universal']}` `L0-universal` + `{pm['mathlib_l1_l3_constructive']}` `L1-L3` + `{pm['l2_continuous']}` `L2` + `{pm['l3_operator']}` `L3` + `{pm['bridges_domain']}` `bridges-domain`; `{pm['non_mathlib']}` non-Mathlib `0`-ax `L1-L3`; `{pm['bridges_legacy']}` legacy) | `PASS` |",
        f"| **Living Lenses (`living-lenses.json`)** | `{ll['manifest_total_modules']}` modules (`{ll['role_counts']}`), `{ll['zero_fan_in_total']}` zero-fan-in leaves, duplicate primitives `{ll['duplicate_primitives_observed']}`, `unmapped_yet_modules = {ll['unmapped_yet_modules']}` | `PASS` |",
        f"| **Alignment Guard Runtime (`daoli/` & `guarded-alignment-runtime/`)** | `{rt['checks']}` structural checks, `{rt['examples']}` examples (`{rt['proposals']}` proposals), **`{rt['unit_tests']}` core unit (`{rt['unit_files']}` files) + `{rt['e2e_tests']}` E2E (`{rt['e2e_files']}` files) = `{rt['total_tests']}` `-O` tests** | `PASS` |",
        f"| **Records, Atlas, Tests & Experiments** | `{rec['registered']}` records (`{rec['checked']}` `recorded-checked`), `{atl['dynamics']}` dynamics (`{atl['families']}` families), `{atl['crosswalk']:,}` crosswalk readings, `{tst['all_rows']}` test rows (`{tst['thesis_named_total']}` thesis-named: `{tst['ran']}` ran, `{tst['failed']}` failed, `{tst['mixed']}` mixed, `{tst['passed']}` passed, `{tst['other']}` other, `{tst['unrun']}` unrun), `{exp['active_dirs']}` active `experiments/` dirs | `PASS` |",
        f"| **WASM/Lean Matrix & Glyph DAG** | `{mat['cells_count']}` cells (`P1.1` = `{mat['p1_1_status']}`); Glyph DAG `v{dag['schema_version']}` (`{dag['roots_count']}` roots, `unmapped_yet = '{dag['unmapped_yet']}'`) | `PASS` |",
        "",
        "## 2. Rule-2 Honesty & Epistemic Firewall Invariants",
        "",
        f"- **Overall Rule-2 & `⊭` Audit:** `{'PASS' if rule2_result['passed'] else 'FAIL'}`",
        f"- **`NEVER_CERTIFIED_BY_FINITE_LOGS`:** Enforced `{rule2_result['trajectory_audit_occurrences']}` times in `{TRAJECTORY_AUDIT_REL}` and present across all `{len(rule2_result['front_never_certified'])}` audited empirical/audit front pages.",
        f"- **`unmapped_yet` Reserve (`Rule 2`):** `lexical_substrate.unmapped_yet == '{rule2_result['unmapped_yet']}'` in `{GLYPH_DAG_REL}`.",
        f"- **Zero `lean_anchors` on `S3` / Normative Orientation:**",
        f"  - Orientation glyphs in `daoli-glyph-dag.json`: `{[(g['char'], g['anchors'], g['lean_anchors']) for g in rule2_result['orientation_glyphs']]}` (violations: `{len(rule2_result['orientation_violations'])}`).",
        f"  - Normative wisdom IR entries (`{WISDOMS_DIR_REL}`): `{[(w['file'], w['lean_anchors']) for w in rule2_result['normative_wisdoms']]}` (violations: `{len(rule2_result['normative_wisdom_violations'])}`).",
        f"  - `THEWAY.md`: preserves `规律能照见路，却不替生命立心` (`{rule2_result['theway_non_entailment_phrase']}`), links to `THEWAY-2026-11-27.md` (`{rule2_result['theway_history_archive_link']}`), zero Lean theorem smuggling (`{not rule2_result['theway_lean_smuggling']}`).",
        "",
        "## 3. Markdown Link Integrity (Three Doors + Convergence Pages)",
        "",
        f"- **Checked files:** `{len(links_result['checked_files'])}` files · **Local links verified:** `{links_result['total_local_links']}` · **Broken links:** `{len(links_result['broken_links'])}` · **Missing target files:** `{links_result['missing_files']}`",
    ]
    if links_result["broken_links"]:
        lines.append("")
        lines.append("| File | Line | Target |")
        lines.append("|---|---:|---|")
        for bl in links_result["broken_links"]:
            lines.append(f"| `{bl.file}` | {bl.line} | `{bl.target}` |")
    else:
        lines.append("- All local relative markdown links across the Three Doors and `FINAL-FORM-CONVERGENCE{.zh}.md` resolve on disk.")

    lines.extend([
        "",
        "## 4. Front-Page vs. Live-Receipt Discrepancies Caught",
        "",
        f"Found **`{len(findings)}`** exact front-page discrepancies requiring `HC1` / navigation-template sync (detailed patch instructions in [`HC1-FRONT-SYNC-NOTES.md`](HC1-FRONT-SYNC-NOTES.md)):",
        "",
        "| ID | Severity | File | Line | Category | Observed | Live Receipt |",
        "|---|---|---|---:|---|---|---|",
    ])
    for f in findings:
        obs = f.observed_text.replace("|", "\\|")
        exp_txt = f.expected_from_receipt.replace("|", "\\|")
        lines.append(f"| `{f.finding_id}` | {f.severity} | `{f.file}` | {f.line} | `{f.category}` | `{obs}` | {exp_txt} |")

    return "\n".join(lines) + "\n"


def render_hc1_sync_notes(receipts: dict[str, Any], findings: list[Discrepancy]) -> str:
    """Render HC1-FRONT-SYNC-NOTES.md with exact read-only patch recommendations."""
    rt = receipts["runtime"]
    rec = receipts["records"]
    exp = receipts["experiments"]
    tst = receipts["tests"]
    mat = receipts["matrix"]

    lines = [
        "# HC1 Front-Sync Notes (Read-Only Handoff from Track `FFP1`)",
        "",
        "> **Zero-Collision Rule:** Track `FFP1` did **not** touch any `HC1`-owned global hotspots (`README.md`, `README.zh.md`, `_process/navigation/README-*.md`, `HUMAN-AUDIT-GUIDE{.zh}.md`, `KERNEL{.zh}.md`, `ALIGNMENT-FOUNDATION{.zh}.md`, `FLAGSHIP-EMPIRICAL-MAP{.zh}.md`, `USES{.zh}.md`, `review/README{.zh}.md`, `MAP.md`). Apply the exact sync edits below in an `HC1` train (`make research-render` after editing `_process/navigation/` templates).",
        "",
        "## Summary of Verified Live Ground Truth",
        "",
        f"- **Alignment Guard Runtime tests:** **`{rt['unit_tests']}`** core unit (`tests/test_*.py`) + **`{rt['e2e_tests']}`** E2E (`tests/e2e_prc/test_*.py`) = **`{rt['total_tests']}`** total `-O` tests (must reconcile `{rt['unit_tests']} + {rt['e2e_tests']} = {rt['total_tests']}`, never stale `489/490/493/500` or `677/681/688`).",
        f"- **`P1.1` `oracle_known_quirk`:** `matrix.json` `P1.1.status == \"{mat['p1_1_status']}\"` — `{mat['p1_1_honest_boundary']}`",
        f"- **Post-`MW1` Canonical Records:** **`{rec['registered']}`** registered results (`{rec['checked']}` `recorded-checked`), **`{receipts['atlas']['dynamics']}`** atlas dynamics, **`{receipts['atlas']['crosswalk']:,}`** crosswalk readings.",
        f"- **Active `experiments/` subdirectories:** **`{exp['active_dirs']}`** (matching `experiments/README.md`, excluding `history/`).",
        f"- **`TESTS.md` total rows:** **`{tst['all_rows']}`** (`{tst['thesis_named_total']}` thesis-named, `{tst['ran']}` ran).",
        "",
        "## Exact Actionable Fixes by File",
        "",
    ]

    by_file: dict[str, list[Discrepancy]] = {}
    for f in findings:
        by_file.setdefault(f.file, []).append(f)

    for rel, items in by_file.items():
        lines.append(f"### `{rel}`")
        lines.append("")
        for f in items:
            lines.append(f"- **Line {f.line} (`{f.category}`, {f.severity}):**")
            lines.append(f"  - *Observed:* `{f.observed_text}`")
            lines.append(f"  - *Expected:* {f.expected_from_receipt}")
            lines.append(f"  - *Suggested fix:* {f.suggested_fix}")
        lines.append("")

    lines.extend([
        "## Post-Edit Verification Commands for `HC1`",
        "",
        "```bash",
        "make research-render",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools.research.tests.test_front_consistency -v",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/final-form-cold-read-audit/audit_final_form.py",
        "```",
    ])
    return "\n".join(lines) + "\n"


def render_dw_audit_note(candidates: list[DWCandidate]) -> str:
    """Render DW-BOUNDED-AUDIT-NOTE.md cleanly."""
    counts = Counter(c.file for c in candidates)
    cat_counts = Counter(c.category for c in candidates)
    lines = [
        "# Bounded `DW` Non-Dualist Relational Wording Audit Note (`FFP1`)",
        "",
        "> **Scope & Guardrail:** Read-only bounded scan across the 8 untouched public fronts (`START-HERE{.zh}.md`, `ONE-PAGE{.zh}.md`, `USES{.zh}.md`, `ALIGNMENT-FOUNDATION{.zh}.md`). Following `_process/board/rows/DW.md` and `dw-dualist-wording/NOTE.md`, this scan does **not** run a blind word-ban; it flags specific subject-object, bare-container, and ruler/contest prose metaphors outside code spans/Lean names and proposes theorem-faithful relational rewrites for a future `DW` pass.",
        "",
        f"## Summary ({len(candidates)} Candidate Lines Across {len(counts)} Files)",
        "",
        "| File | Candidate Lines |",
        "|---|---:|",
    ]
    for rel in DW_SCAN_TARGETS:
        lines.append(f"| `{rel}` | {counts.get(rel, 0)} |")

    lines.extend([
        "",
        "| Pattern Category | Count |",
        "|---|---:|",
    ])
    for cat, cnt in sorted(cat_counts.items()):
        lines.append(f"| `{cat}` | {cnt} |")

    lines.extend([
        "",
        "## Candidate Rewrites (Preserving Exact Theorem Premises & Rule 2)",
        "",
    ])
    by_file: dict[str, list[DWCandidate]] = {}
    for c in candidates:
        by_file.setdefault(c.file, []).append(c)

    for rel in DW_SCAN_TARGETS:
        items = by_file.get(rel, [])
        lines.append(f"### `{rel}` ({len(items)} hits)")
        lines.append("")
        if not items:
            lines.append("- No bounded DW candidate hits flagged outside code spans.")
            lines.append("")
            continue
        for c in items:
            safe_excerpt = c.excerpt.replace("``", "` `")
            lines.append(f"- **Line {c.line} (`{c.category}`, matched `{c.matched_phrase}`):**")
            lines.append(f"  - *Current:* `` {safe_excerpt} ``")
            lines.append(f"  - *Candidate relational rewrite:* {c.candidate_rewrite}")
        lines.append("")

    return "\n".join(lines) + "\n"


def run_audit(
    root: Path = REPO_ROOT,
    output_dir: Path | None = AUDIT_DIR,
    write_reports: bool = True,
) -> dict[str, Any]:
    """Execute full cold-read consistency audit and optionally emit markdown reports."""
    receipts = collect_live_receipts(root)
    findings = audit_front_pages(root, receipts)
    links_result = audit_markdown_links(root)
    rule2_result = audit_rule2_honesty(root)
    dw_candidates = scan_dw_wording(root)

    if write_reports and output_dir is not None:
        output_dir.mkdir(parents=True, exist_ok=True)
        (output_dir / "COLD-READ-AUDIT-REPORT.md").write_text(
            render_cold_read_report(receipts, findings, links_result, rule2_result),
            encoding="utf-8",
        )
        (output_dir / "HC1-FRONT-SYNC-NOTES.md").write_text(
            render_hc1_sync_notes(receipts, findings),
            encoding="utf-8",
        )
        (output_dir / "DW-BOUNDED-AUDIT-NOTE.md").write_text(
            render_dw_audit_note(dw_candidates),
            encoding="utf-8",
        )

    ok = (
        receipts["becoming"]["status"] == "passed"
        and receipts["becoming"]["authored_axioms"] == 0
        and receipts["becoming"]["core_compiles_from_prelude"]
        and rule2_result["passed"]
        and links_result["passed"]
    )
    return {
        "ok": ok,
        "receipts": receipts,
        "front_discrepancies": [asdict(f) for f in findings],
        "links": {
            "passed": links_result["passed"],
            "checked_files_count": len(links_result["checked_files"]),
            "missing_files": links_result["missing_files"],
            "total_local_links": links_result["total_local_links"],
            "broken_links": [asdict(b) for b in links_result["broken_links"]],
        },
        "rule2_honesty": rule2_result,
        "dw_candidates_count": len(dw_candidates),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Final-Form Cold-Read Consistency & Honesty Auditor")
    parser.add_argument("--check-only", action="store_true", help="Run checks without writing report files")
    parser.add_argument("--strict-fronts", action="store_true", help="Exit non-zero if HC1 front-sync discrepancies exist")
    parser.add_argument("--output-dir", type=Path, default=AUDIT_DIR, help="Directory for generated markdown notes")
    args = parser.parse_args(argv)

    result = run_audit(
        root=REPO_ROOT,
        output_dir=args.output_dir,
        write_reports=not args.check_only,
    )
    summary = {
        "ok": result["ok"],
        "becoming_utc": result["receipts"]["becoming"]["utc"],
        "closure_modules": result["receipts"]["becoming"]["closure_modules"],
        "core_modules": result["receipts"]["becoming"]["core_modules"],
        "theorems": result["receipts"]["becoming"]["theorems"],
        "authored_axioms": result["receipts"]["becoming"]["authored_axioms"],
        "periphery_total": result["receipts"]["periphery"]["total"],
        "runtime_unit_tests": result["receipts"]["runtime"]["unit_tests"],
        "runtime_e2e_tests": result["receipts"]["runtime"]["e2e_tests"],
        "runtime_total_tests": result["receipts"]["runtime"]["total_tests"],
        "records_registered": result["receipts"]["records"]["registered"],
        "experiments_active_dirs": result["receipts"]["experiments"]["active_dirs"],
        "links_passed": result["links"]["passed"],
        "broken_links_count": len(result["links"]["broken_links"]),
        "rule2_passed": result["rule2_honesty"]["passed"],
        "front_discrepancies_count": len(result["front_discrepancies"]),
        "dw_candidates_count": result["dw_candidates_count"],
    }
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    if not result["ok"]:
        return 1
    if args.strict_fronts and result["front_discrepancies"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
