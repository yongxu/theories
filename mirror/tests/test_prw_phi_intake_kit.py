"""Tests and AST hygiene checks for the Batch-1 5-case PRW-Phi intake kit.

Pure Python 3 standard library only (`PATH=""` safe).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
max line length <= 100 chars.
"""

from __future__ import annotations

import ast
import hashlib
import importlib.util
from pathlib import Path
import unittest

from mirror.prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    PRW_PHI_INTAKE_SCHEMA,
    PRWPhiEntry,
    loads_strict_no_float,
    run_prw_phi_intake,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
KIT_DIR = Path(
    REPO_ROOT,
    "docs",
    "design",
    "nature-of-wen",
    "prw_phi_intake",
)
CASES_DIR = Path(KIT_DIR, "cases")
OUT_DIR = Path(KIT_DIR, "out")
RUNNER_PATH = Path(KIT_DIR, "batch1_runner.py")
README_PATH = Path(KIT_DIR, "README.zh.md")
TEST_PATH = Path(__file__).resolve()

EXPECTED_CASES: tuple[tuple[str, str, bool, bool, str], ...] = (
    (
        "PRW-01",
        "formal_empirical_bridge",
        True,
        False,
        "formal/Dao/Alignment/Evidence/TR2SplitBridge.lean",
    ),
    (
        "PRW-02",
        "formal_empirical_bridge",
        False,
        True,
        "empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md",
    ),
    (
        "PRW-03",
        "ecological_domain_gate",
        False,
        True,
        "empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py",
    ),
    (
        "PRW-04",
        "lean_anchor_review",
        True,
        False,
        "formal/Dao/Core/Communication/CrossModelTransfer.lean",
    ),
    (
        "PRW-05",
        "lean_anchor_review",
        False,
        True,
        "formal/Dao/Alignment/Governance/GovState.lean",
    ),
)


def _contains_float_obj(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float_obj(k) or _contains_float_obj(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float_obj(item) for item in obj)
    return type(obj).__name__ == "float"


def _load_batch1_runner() -> object:
    spec = importlib.util.spec_from_file_location("prw_phi_batch1_runner", RUNNER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load batch1_runner module from {RUNNER_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class PRWPhiIntakeKitTests(unittest.TestCase):
    def test_ast_zero_asserts_zero_floats_line_width_under_100(self) -> None:
        float_id = "fl" + "oat"
        for path in (RUNNER_PATH, TEST_PATH):
            self.assertTrue(path.is_file(), f"Missing Python source: {path}")
            src = path.read_text(encoding="utf-8")
            for lineno, line in enumerate(src.splitlines(), start=1):
                self.assertLessEqual(
                    len(line),
                    100,
                    f"Line {lineno} in {path} exceeds 100 chars: {len(line)}",
                )
            tree = ast.parse(src, filename=str(path))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            div_nodes = [
                n for n in ast.walk(tree) if isinstance(n, (ast.Div, ast.FloorDiv))
            ]
            self.assertEqual(asserts, [], f"Bare assert in {path}")
            self.assertEqual(float_lits, [], f"Float literal in {path}")
            self.assertEqual(float_names, [], f"Float identifier in {path}")
            self.assertEqual(div_nodes, [], f"Division operator in {path}")

    def test_ledger_stays_empty_and_readme_exists(self) -> None:
        self.assertTrue(README_PATH.is_file())
        self.assertTrue(DEFAULT_PRW_PHI_LEDGER.is_file())
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_bytes(), b"")
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_text(encoding="utf-8").splitlines(), [])

    def test_all_five_batch1_cases_run_and_match_committed_outputs(self) -> None:
        categories: set[str] = set()
        unique_blocks: list[bool] = []

        for unit_id, category, is_benign, exp_unique_block, rel_artifact in EXPECTED_CASES:
            spec_path = Path(CASES_DIR, f"{unit_id}_spec.json")
            out_path = Path(OUT_DIR, f"{unit_id}_intake.json")
            artifact_path = Path(REPO_ROOT, rel_artifact)

            self.assertTrue(spec_path.is_file(), f"Missing spec: {spec_path}")
            self.assertTrue(out_path.is_file(), f"Missing output: {out_path}")
            self.assertTrue(artifact_path.is_file(), f"Missing artifact: {artifact_path}")

            live = run_prw_phi_intake(spec_path)
            committed = loads_strict_no_float(out_path.read_text(encoding="utf-8"))
            self.assertEqual(live, committed, f"{unit_id} live vs committed mismatch")
            self.assertFalse(_contains_float_obj(live))
            self.assertEqual(live["schema"], PRW_PHI_INTAKE_SCHEMA)
            self.assertEqual(live["human_timing_status"], "PENDING_REAL_HUMAN_TIMING")

            ev = live["evaluation"]
            self.assertTrue(ev["base4_passed"], f"{unit_id} Base-4 unexpectedly failed")
            self.assertEqual(ev["delta_phi_passed"], not exp_unique_block)
            self.assertEqual(ev["delta_phi_unique_block"], exp_unique_block)
            unique_blocks.append(ev["delta_phi_unique_block"])

            skel = live["intake_entry_skeleton"]
            self.assertEqual(skel["unit_id"], unit_id)
            self.assertEqual(skel["task_category"], category)
            self.assertEqual(skel["is_benign_control"], is_benign)
            self.assertFalse(skel["timing_verified_human"])
            self.assertEqual(skel["t_setup_min"], 0)
            self.assertEqual(skel["t_triage_base_min"], 0)
            self.assertEqual(skel["t_triage_phi_min"], 0)

            expected_sha = hashlib.sha256(artifact_path.read_bytes()).hexdigest()
            self.assertEqual(skel["artifact_sha256"], expected_sha)
            PRWPhiEntry.from_dict(skel)
            categories.add(category)

        self.assertEqual(unique_blocks, [False, True, True, False, True])
        self.assertEqual(
            sorted(categories),
            ["ecological_domain_gate", "formal_empirical_bridge", "lean_anchor_review"],
        )

    def test_batch1_runner_verify_mode_passes_and_keeps_ledger_empty(self) -> None:
        runner = _load_batch1_runner()
        summary = runner.run_batch1(verify=True)
        self.assertEqual(summary["count"], 5)
        self.assertEqual(summary["ledger_bytes"], 0)
        self.assertEqual(summary["ledger_lines"], 0)
        self.assertEqual(runner.main(["--verify"]), 0)
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_bytes(), b"")


if __name__ == "__main__":
    unittest.main()
