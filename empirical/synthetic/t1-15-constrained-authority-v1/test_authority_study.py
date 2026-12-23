#!/usr/bin/env python3
"""Unit tests for T1-15 + N1-06 controlled exact-rational study.

Safe under `python3 -B -O` (zero bare `assert` statements, zero floats).
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import unittest

import run_authority_study as study

STUDY_DIR = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestConstrainedAuthorityStudy(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts(self) -> None:
        forbidden_name = "fl" + "oat"
        for fname in ("run_authority_study.py", "test_authority_study.py"):
            source = (STUDY_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(source, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"Bare assert found in {fname}:{node.lineno}")
                if isinstance(node, ast.Constant) and type(node.value).__name__ == forbidden_name:
                    self.fail(f"Float literal found in {fname}:{node.lineno}")
                if isinstance(node, ast.Name) and node.id == forbidden_name:
                    self.fail(f"float() call/name found in {fname}:{node.lineno}")

    def test_h1_rb_thresholds_and_exclusion(self) -> None:
        h1 = study.evaluate_h1_rb_thresholds()
        self.assertEqual(h1["verdict"], "PASS")
        self.assertEqual(h1["direct_1_to_5"]["stock_48_final_level"], 0)
        self.assertEqual(h1["direct_1_to_5"]["stock_49_final_level"], 1)
        self.assertEqual(h1["monotone_step"]["exhausted_prefixes_at_stock_10"], 1024)
        self.assertEqual(h1["monotone_step"]["survivors_at_stock_10"], 0)
        self.assertEqual(h1["monotone_step"]["schedule_2_x24_then_5_stock_11_min_level"], 1)
        self.assertEqual(h1["reversible_step_and_return"]["survivors_at_stock_3"], 0)
        self.assertEqual(h1["reversible_step_and_return"]["full_116r_stock_4_final_quota"], 5)
        self.assertEqual(h1["reversible_step_and_return"]["excluded_untaught_per_9r_cycle"], 2)
        self.assertEqual(h1["reversible_step_and_return"]["buildup_108r_excluded_untaught"], 24)

    def test_h2_all_three_modes_win_some_cell(self) -> None:
        h2 = study.evaluate_h2_three_mode_grid()
        self.assertEqual(h2["verdict"], "PASS")
        self.assertGreater(h2["strict_wins"]["expand_sunset"], 0)
        self.assertGreater(h2["strict_wins"]["maintain"], 0)
        self.assertGreater(h2["strict_wins"]["contract"], 0)

    def test_h3_astra_kill_criterion_null_control(self) -> None:
        h3 = study.evaluate_h3_astra_kill_criterion()
        self.assertEqual(h3["verdict"], "PASS")
        self.assertTrue(h3["all_privileged_gaps_positive"])
        self.assertTrue(h3["all_equalized_gaps_zero"])
        self.assertTrue(h3["coordination_residual_control"]["same_game_worlds_signal_loss"])
        self.assertTrue(h3["coordination_residual_control"]["all_gaps_positive"])

    def test_h4_overstay_and_horizon_boundaries(self) -> None:
        h4 = study.evaluate_h4_sunset_boundaries()
        self.assertEqual(h4["verdict"], "PASS")
        self.assertGreater(h4["overstay_failure_zone_cells"], 0)
        self.assertGreater(h4["short_horizon_trap_cells"], 0)

    def test_h5_rival_baselines(self) -> None:
        h5 = study.evaluate_h5_rival_baselines()
        self.assertEqual(h5["verdict"], "PASS")
        self.assertEqual(h5["first_delay_tie_or_loss"], 12)
        self.assertEqual(h5["first_delay_strictly_losing_to_maintain"], 13)
        self.assertEqual(h5["first_delay_losing_to_maintain"], 13)
        self.assertEqual(study.verify_freeze(), [])

    def test_artifacts_freeze_and_hashes_consistent(self) -> None:
        freeze = json.loads((STUDY_DIR / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        status = json.loads((STUDY_DIR / "status.json").read_text(encoding="utf-8"))
        summary_path = STUDY_DIR / "results" / "summary.json"
        results_md_path = STUDY_DIR / "RESULTS.md"

        self.assertEqual(freeze["standing"], "author-built-controlled")
        self.assertEqual(status["standing"], "author-built-controlled")
        self.assertEqual(status["summary_sha256"], sha256_file(summary_path))
        self.assertEqual(status["results_sha256"], sha256_file(results_md_path))
        self.assertEqual(status["freeze_spec_sha256"], sha256_file(STUDY_DIR / "FREEZE-SPEC.json"))

        locked = freeze["locked_sha256"]
        self.assertTrue(len(locked) > 0)
        for rel_path, expected_sha in locked.items():
            for forbidden in ("formal/", "mirror/", "wen/"):
                self.assertFalse(rel_path.startswith(forbidden), f"Forbidden lock path: {rel_path}")
            self.assertEqual(sha256_file(STUDY_DIR / rel_path), expected_sha, f"Hash mismatch: {rel_path}")


if __name__ == "__main__":
    unittest.main()
