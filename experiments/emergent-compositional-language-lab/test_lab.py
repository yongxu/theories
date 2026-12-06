#!/usr/bin/env python3
"""`-B -O -W error`-safe unit tests for `emergent-compositional-language-lab` (`WM3` Direction A).

Zero bare `assert` statements; all checks use `unittest.TestCase`.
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

HOME_NEEDLE = "/" + "Users" + "/"


class EmergentCompositionalLabTests(unittest.TestCase):
    def test_01_freeze_integrity_and_disjoint_seeds(self) -> None:
        spec = run_lab.verify_freeze()
        self.assertEqual(spec["protocol_version"], "WM3-COMPOSITIONAL-BOTTLENECK-v1")
        self.assertEqual(len(spec["heldout_seeds"]), 20)
        self.assertFalse(set(spec["dev_seeds"]) & set(spec["heldout_seeds"]))

    def test_02_python_hygiene_no_bare_assert_no_home_paths(self) -> None:
        for path in sorted(HERE.iterdir()):
            if path.suffix in (".py", ".md", ".json"):
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(HOME_NEEDLE, text, f"Absolute home path leaked in {path.name}")
                if path.suffix == ".py":
                    tree = ast.parse(text, filename=str(path))
                    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                    self.assertEqual(asserts, [], f"Bare assert found in {path.name}")

    def test_03_determinism_and_world_disjointness(self) -> None:
        x1, y1, tr1, te1 = run_lab.make_world(20001)
        x2, y2, tr2, te2 = run_lab.make_world(20001)
        self.assertEqual(tr1, tr2)
        self.assertEqual(te1, te2)
        self.assertEqual(x1[(0, 0)], x2[(0, 0)])
        self.assertEqual(y1[(0, 0)], y2[(0, 0)])
        self.assertFalse(set(tr1) & set(te1))
        self.assertEqual(len(tr1) + len(te1), 25)
        self.assertEqual(len(x1[(0, 0)]), 10)
        self.assertEqual(len(y1[(0, 0)]), 16)

    def test_04_heldout_suite_arms_and_honest_defeated_verdict(self) -> None:
        out = run_lab.summarize_suite(run_lab.HELDOUT_SEEDS)
        self.assertEqual(out["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertLess(out["elapsed_seconds"], 15.0)
        v = out["verdicts"]
        self.assertEqual(v["H1_wide_holistic_memorizes_fails_zeroshot"]["verdict"], "PASS")
        self.assertEqual(v["H2_narrow_channel_aliasing_wall"]["verdict"], "PASS")
        self.assertEqual(v["H3_factorized_bottleneck_zeroshot_emergence"]["verdict"], "PASS")
        self.assertEqual(v["H4_misaligned_coupling_wall"]["verdict"], "PASS")
        self.assertEqual(v["H5_minimal_spanning_tree_zeroshot_90pct"]["verdict"], "DEFEATED")
        self.assertGreaterEqual(out["summary"]["Arm2_FactorizedBottleneck"]["mean_test_acc"], 0.90)
        self.assertLessEqual(out["summary"]["Arm0_WideHolistic"]["mean_test_acc"], 0.05)
        self.assertLessEqual(out["summary"]["Arm1_TooNarrow"]["mean_train_acc"], 0.35)
        self.assertLessEqual(out["summary"]["Arm3_MisalignedOrNoisyChannel"]["mean_test_acc"], 0.05)

    def test_05_saved_artifacts_match_protocol_and_certification(self) -> None:
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")
        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        self.assertEqual(entry["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(entry["outcome"], "mixed")
        self.assertIn("DEFEATED", entry["quote"])
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", results_md)
        self.assertIn("DEFEATED", results_md)

    def test_06_exact_sign_test_sanity(self) -> None:
        self.assertEqual(run_lab.exact_one_sided_sign_p(0, 0), 1.0)
        self.assertAlmostEqual(run_lab.exact_one_sided_sign_p(20, 0), 2.0 ** -20, places=12)


if __name__ == "__main__":
    unittest.main()
