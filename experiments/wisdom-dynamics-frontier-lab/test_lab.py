"""Unit, freeze-integrity, and held-out reproducibility tests for the FM3 Wisdom Dynamics Frontier Lab.

Run: `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/wisdom-dynamics-frontier-lab/test_lab.py`
Strictly `-B -O` safe: zero bare `assert` statements, zero absolute home paths.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

PYTHON_FILES = ("sim.py", "run_lab.py", "test_lab.py")
ALL_TEXT_FILES = ("FREEZE-SPEC.json", "PROTOCOL.md", "RESULTS.md", "results.json", *PYTHON_FILES)


class FreezeAndHygieneTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = run_lab.load_spec()

    def test_freeze_spec_matches_all_frozen_files_and_seeds(self) -> None:
        run_lab.verify_freeze(self.spec)
        self.assertEqual(len(sim.DEV_SEEDS), 20)
        self.assertEqual(len(sim.HELD_OUT_SEEDS), 80)

    def test_zero_bare_asserts_and_zero_home_paths(self) -> None:
        needle = "/" + "Users" + "/"
        for fname in PYTHON_FILES:
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {fname}: {bare_asserts}")
        for fname in ALL_TEXT_FILES:
            p = HERE / fname
            if p.is_file():
                self.assertNotIn(needle, p.read_text(encoding="utf-8"), f"Home path literal in {fname}")

    def test_heldout_results_match_committed_results_json(self) -> None:
        committed = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        live = run_lab.evaluate_suite(sim.HELD_OUT_SEEDS)
        live["freeze_spec_sha256"] = run_lab.sha256_of(run_lab.SPEC_PATH)
        live["frozen_file_sha256"] = self.spec["frozen_file_sha256"]
        self.assertEqual(committed, live)
        self.assertEqual(committed["criteria_passed"], 5)
        self.assertEqual(committed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")


if __name__ == "__main__":
    unittest.main()
