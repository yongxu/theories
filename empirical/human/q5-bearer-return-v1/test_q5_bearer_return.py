#!/usr/bin/env python3
"""Stdlib unittest suite for Q5-BR-1 (run_q5_bearer_return.py).

Verifies:
1. AST hygiene: zero bare `assert`s, zero float literals, zero user-home path leaks.
2. FREEZE-SPEC.json SHA-256 manifest integrity & tamper rejection.
3. Exact Fraction McNemar and Wilcoxon signed-rank helpers.
4. Exact offline replay of Leg A, Leg B, and Leg C verdicts matching results/q5_bearer_return_report.json.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_q5_bearer_return as q5  # noqa: E402


class TestQ5BearerReturn(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_zero_path_leaks(self) -> None:
        user_prefix = "/" + "Users" + "/"
        home_prefix = "/" + "home" + "/"
        for path in (HERE / "run_q5_bearer_return.py", Path(__file__)):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, text, str(path))
            self.assertNotIn(home_prefix, text, str(path))
            tree = ast.parse(text)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_freeze_manifest_integrity_and_tamper_rejection(self) -> None:
        manifest = q5.verify_freeze_manifest()
        self.assertEqual(manifest["schema"], "Q5-BEARER-RETURN-V1-FREEZE-SPEC")
        self.assertEqual(len(manifest["locked_files_sha256"]), 21)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            (tmp_path / "data").mkdir(parents=True, exist_ok=True)
            shutil.copy2(HERE / "PROTOCOL.md", tmp_path / "PROTOCOL.md")
            shutil.copytree(HERE / "data", tmp_path / "data", dirs_exist_ok=True)
            bad_manifest = dict(manifest)
            bad_locked = dict(manifest["locked_files_sha256"])
            bad_locked["PROTOCOL.md"] = "0" * 64
            bad_manifest["locked_files_sha256"] = bad_locked
            bad_freeze = tmp_path / "FREEZE-SPEC.json"
            bad_freeze.write_text(json.dumps(bad_manifest), encoding="utf-8")
            with self.assertRaises(ValueError):
                q5.verify_freeze_manifest(bad_freeze)

    def test_exact_mcnemar_and_wilcoxon(self) -> None:
        self.assertEqual(q5.exact_mcnemar_two_sided(8, 0), Fraction(1, 128))
        self.assertEqual(q5.exact_mcnemar_two_sided(0, 18), Fraction(1, 131072))
        self.assertEqual(q5.exact_mcnemar_two_sided(8, 18), Fraction(2533987, 33554432))

        wx = q5.exact_wilcoxon_signed_rank([Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1)])
        self.assertEqual(wx["direction"], "positive")
        self.assertEqual(wx["p"], Fraction(1, 8))

    def test_offline_replay_matches_report_and_honest_verdicts(self) -> None:
        report = q5.run_evaluation()

        # Leg A
        leg_a = report["leg_a_macro_labour_oot"]
        self.assertEqual(leg_a["panel_coverage"]["n_countries"], 57)
        self.assertEqual(leg_a["sub_test_i_prefix_blindness"]["verdict"], "PASS")
        self.assertEqual(leg_a["sub_test_i_prefix_blindness"]["n_splitting_pairs_within_3pp"], 7)
        self.assertEqual(leg_a["sub_test_i_prefix_blindness"]["held_out_draining_missed_by_sound_alarm"], 16)
        self.assertEqual(leg_a["sub_test_ii_oot_alarm"]["verdict"], "DEFEATED")
        self.assertIn("a1_false_alarm_rate_strictly_higher", leg_a["sub_test_ii_oot_alarm"]["k1_triggers"])
        self.assertEqual(leg_a["sub_test_ii_oot_alarm"]["held_out_2018_2023"]["n_total"], 285)
        self.assertEqual(leg_a["verdict"], "DEFEATED")

        # Leg B
        leg_b = report["leg_b_github_oss_maintainer"]
        self.assertEqual(leg_b["n_repos"], 16)
        self.assertEqual(leg_b["verdict"], "MIXED")
        self.assertEqual(leg_b["n_aggregate_blind_overload"], 5)
        self.assertEqual(leg_b["n_matched_throughput_splitting_pairs"], 9)
        self.assertEqual(
            leg_b["paired_wilcoxon_2026_vs_2021_2022"]["unmerged_triage_share"]["p_value_exact"],
            "25/32768",
        )
        self.assertEqual(
            leg_b["paired_wilcoxon_2026_vs_2021_2022"]["open_30d_rate"]["p_value_exact"],
            "83/4096",
        )

        # Leg C
        leg_c = report["leg_c_mir_hw_p1_bearer_gate"]
        self.assertEqual(leg_c["human_execution_status"], "PENDING_HUMAN_RUNS")
        self.assertEqual(leg_c["recorded_human_trials"], 0)

        # Exact equality with on-disk report and --check CLI
        self.assertTrue(q5.REPORT_PATH.is_file())
        on_disk = json.loads(q5.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(on_disk, report)
        self.assertEqual(q5.main(["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
