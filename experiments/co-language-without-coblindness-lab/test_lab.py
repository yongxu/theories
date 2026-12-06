#!/usr/bin/env python3
"""Pre-registered unit & integrity suite for `co-language-without-coblindness-lab` (`-B -O -W error` safe)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
from sim import run_colanguage_trial, run_scope_lift_trial  # noqa: E402


class TestCoLanguageWithoutCoBlindnessLab(unittest.TestCase):
    def test_01_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.exists())
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        for rel, exp in spec["file_sha256"].items():
            act = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(act, exp, f"Hash mismatch on frozen {rel}")
        self.assertEqual(run_lab.HELD_OUT_SEEDS[0], 81101)
        self.assertEqual(run_lab.HELD_OUT_SEEDS[-1], 81160)
        self.assertEqual(len(run_lab.HELD_OUT_SEEDS), 60)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELD_OUT_SEEDS)))

    def test_02_hygiene_no_bare_assert_no_home_paths(self) -> None:
        home_needle = "/" + "Users" + "/"
        for rel in ("sim.py", "run_lab.py", "test_lab.py", "PROTOCOL.md"):
            txt = (HERE / rel).read_text(encoding="utf-8")
            self.assertNotIn(home_needle, txt)
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Bare assert found in {rel}")

    def test_03_determinism(self) -> None:
        a = run_colanguage_trial(1001, "Arm5_Complementary_CoLanguage")
        b = run_colanguage_trial(1001, "Arm5_Complementary_CoLanguage")
        self.assertEqual(a, b)
        c = run_scope_lift_trial(1001, "Arm7_CoLanguage_ScopeLift")
        d = run_scope_lift_trial(1001, "Arm7_CoLanguage_ScopeLift")
        self.assertEqual(c, d)

    def test_04_sycophant_high_agreement_yet_collapses(self) -> None:
        r_syc = run_colanguage_trial(1001, "Arm4_Assimilated_Sycophant")
        self.assertGreaterEqual(r_syc["agreement_rate"], 0.90)
        self.assertTrue(r_syc["collapsed"])
        r_com = run_colanguage_trial(1001, "Arm5_Complementary_CoLanguage")
        self.assertFalse(r_com["collapsed"])
        self.assertEqual(r_com["max_lexemes"], 4)

    def test_05_honest_failure_walls_collapse(self) -> None:
        self.assertTrue(run_colanguage_trial(1001, "WALL_CL1_NoExternalResidual")["collapsed"])
        self.assertTrue(run_colanguage_trial(1001, "WALL_CL2_OverFragmentation")["collapsed"])
        self.assertTrue(run_colanguage_trial(1001, "WALL_CL3_HumanAtrophy")["collapsed"])

    def test_06_scope_lift_contrast(self) -> None:
        r_solo = run_scope_lift_trial(1001, "Arm6_Solo_WeakBearer")
        self.assertTrue(r_solo["collapsed"])
        r_lift = run_scope_lift_trial(1001, "Arm7_CoLanguage_ScopeLift")
        self.assertTrue(r_lift["pre_breach_switch"])
        self.assertFalse(r_lift["collapsed"])

    def test_07_results_recompute_and_criteria_pass(self) -> None:
        results_path = HERE / "results.json"
        self.assertTrue(results_path.exists())
        committed = json.loads(results_path.read_text(encoding="utf-8"))
        recomputed = run_lab.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertEqual(recomputed["rule2_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(recomputed["all_criteria_pass"], f"Criteria failed: {recomputed['criteria']}")


if __name__ == "__main__":
    unittest.main()
