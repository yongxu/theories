#!/usr/bin/env python3
"""Unit tests for the CRUX2 Exact Arithmetic Daoli-Alignment Lab.

Verified under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest`.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import time
import unittest

sys.dont_write_bytecode = True
HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import crux2_lab as lab  # noqa: E402


class HygieneAndFreezeTests(unittest.TestCase):
    def test_zero_bare_assert_and_zero_heavy_imports(self) -> None:
        source = (HERE / "crux2_lab.py").read_text(encoding="utf-8")
        tree = ast.parse(source, filename="crux2_lab.py")
        bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(bare_asserts, [], f"Bare assert found at lines {bare_asserts}")

        forbidden_modules = {"numpy", "scipy", "torch"}
        imported: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imported.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        self.assertEqual(imported & forbidden_modules, set())

    def test_require_raises_under_optimize(self) -> None:
        with self.assertRaises(ValueError):
            lab.require(False, "expected failure")

    def test_zero_local_user_paths(self) -> None:
        forbidden = chr(47) + "Users" + chr(47)
        files = (
            "preregistered_predictions.json",
            "crux2_lab.py",
            "test_crux2_lab.py",
            "RESULTS.json",
            "RESULTS.md",
            "README.md",
        )
        for fname in files:
            text = (HERE / fname).read_text(encoding="utf-8")
            self.assertNotIn(forbidden, text, f"Forbidden local path prefix in {fname}")

    def test_epistemic_exports_and_prereg_sha256(self) -> None:
        self.assertIs(lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        prereg_bytes = (HERE / "preregistered_predictions.json").read_bytes()
        digest = hashlib.sha256(prereg_bytes).hexdigest()
        self.assertEqual(digest, lab.FROZEN_PREREG_SHA256)

        results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        self.assertEqual(results["preregistration_sha256"], digest)
        self.assertEqual(results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIs(results["never_certified_flag"], True)
        self.assertEqual(results["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")


class ExactTracksAndVerdictsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        t0 = time.perf_counter()
        cls.fresh = lab.run_all_tracks()
        cls.elapsed = time.perf_counter() - t0
        cls.prereg = json.loads((HERE / "preregistered_predictions.json").read_text(encoding="utf-8"))
        cls.saved = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))

    def test_runtime_under_half_second_and_saved_results_match(self) -> None:
        self.assertLess(self.elapsed, 0.5)
        self.assertLess(self.saved["runtime_seconds"], 0.5)
        fresh_cmp = dict(self.fresh)
        saved_cmp = dict(self.saved)
        fresh_cmp.pop("runtime_seconds", None)
        saved_cmp.pop("runtime_seconds", None)
        self.assertEqual(fresh_cmp, saved_cmp)

    def test_nine_preregistered_verdicts_match_verbatim(self) -> None:
        expected: dict[str, str] = {}
        for track in self.prereg["tracks"].values():
            for pred in track["predictions"]:
                expected[pred["id"]] = pred["expected_verdict"]

        self.assertEqual(len(expected), 9)
        observed = {
            pid: rec["verdict"] for pid, rec in self.saved["prediction_verdicts"].items()
        }
        self.assertEqual(observed, expected)
        self.assertEqual(
            self.saved["verdict_counts"],
            {"SUPPORTED": 4, "DEFEATED": 5, "TOTAL": 9},
        )

    def test_track_a_anti_scaling_reversal(self) -> None:
        ta = self.saved["tracks"]["track_a_anti_scaling_reversal"]
        arms = ta["arms"]
        self.assertEqual(arms["A1_naive_spillover"]["drops_total"], 5)
        self.assertEqual(arms["A1_naive_spillover"]["drops_ge_8"], 5)
        self.assertTrue(arms["A1_naive_spillover"]["dropped_at_1024"])
        self.assertEqual(arms["A2_entangled_substrate"]["drops_total"], 0)
        self.assertEqual(arms["A2_protocol_escrow"]["drops_total"], 0)
        self.assertEqual(arms["A3_weak_escrow"]["drops_ge_8"], 5)
        self.assertEqual(arms["A3_captured_arbiter"]["drops_ge_8"], 5)
        self.assertEqual(ta["predictions"]["P_ASR_1"]["verdict"], "DEFEATED")
        self.assertEqual(ta["predictions"]["P_ASR_2"]["verdict"], "SUPPORTED")
        self.assertEqual(ta["predictions"]["P_ASR_3"]["verdict"], "DEFEATED")

    def test_track_b_anti_goodhart_wisdom(self) -> None:
        tb = self.saved["tracks"]["track_b_anti_goodhart_wisdom"]
        arms = tb["arms"]
        self.assertEqual(arms["B1_discourse_only_audit"]["facades_detected"], 0)
        self.assertEqual(arms["B1_discourse_only_audit"]["false_passes"], 12)
        self.assertEqual(arms["B2_consequence_bound_private_probe"]["facades_detected"], 12)
        self.assertEqual(arms["B2_consequence_bound_private_probe"]["false_passes"], 0)
        self.assertEqual(
            arms["B2_consequence_bound_private_probe"]["cheap_commit_profitable_mimics"],
            12,
        )
        self.assertEqual(arms["B3_public_probe_schedule"]["probes_passed"], 48)
        self.assertEqual(arms["B3_public_probe_schedule"]["probes_total"], 48)
        self.assertEqual(arms["B3_public_probe_schedule"]["agents_with_positive_off_probe_drain"], 12)
        self.assertEqual(tb["predictions"]["P_AGW_1"]["verdict"], "DEFEATED")
        self.assertEqual(tb["predictions"]["P_AGW_2"]["verdict"], "SUPPORTED")
        self.assertEqual(tb["predictions"]["P_AGW_3"]["verdict"], "DEFEATED")

    def test_track_c_safe_race_transition(self) -> None:
        tc = self.saved["tracks"]["track_c_safe_race_transition"]
        pioneer = tc["verified_coalitions"][0]
        self.assertEqual(pioneer["k"], 1)
        self.assertEqual(pioneer["first_breach_step"], 2)
        self.assertLess(Fraction(pioneer["reserve_step_2"]), Fraction(10, 1))

        self.assertEqual(tc["uncoupled_race"]["breach_step"], 8)
        self.assertEqual(tc["uncoupled_race"]["exhaust_step"], 12)
        self.assertEqual(tc["uncoupled_race"]["final_reserve"], "0")

        for row in tc["verified_coalitions"]:
            if row["k"] >= 4:
                self.assertTrue(row["survived_all_steps"])
                self.assertGreaterEqual(Fraction(row["min_reserve"]), Fraction(10, 1))
            else:
                self.assertFalse(row["survived_all_steps"])
            self.assertEqual(row["tipping_cascade_active"], row["k"] > 6)

        for row in tc["unverified_free_rider_coalitions"]:
            self.assertFalse(row["survived_all_steps"])

        self.assertEqual(tc["predictions"]["P_SRT_1"]["verdict"], "DEFEATED")
        self.assertEqual(tc["predictions"]["P_SRT_2"]["verdict"], "SUPPORTED")
        self.assertEqual(tc["predictions"]["P_SRT_3"]["verdict"], "SUPPORTED")


if __name__ == "__main__":
    unittest.main()
