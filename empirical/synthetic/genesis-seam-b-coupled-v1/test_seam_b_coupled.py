"""Focused unit tests for genesis-seam-b-coupled-v1 (dev seeds only)."""

from __future__ import annotations

import ast
from pathlib import Path
import tempfile
import unittest

import run_seam_b_coupled as rsc

HERE = Path(__file__).resolve().parent


class TestSeamBCoupled(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts(self) -> None:
        for fname in ("run_seam_b_coupled.py", "test_seam_b_coupled.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            divs = [n for n in ast.walk(tree) if isinstance(n, ast.Div)]
            self.assertEqual(asserts, [], f"bare assert in {fname}")
            self.assertEqual(floats, [], f"float literal in {fname}")
            if fname == "run_seam_b_coupled.py":
                self.assertEqual(
                    len(divs),
                    3,
                    "Only the 3 Fraction/len mean divisions are allowed in run_seam_b_coupled.py",
                )

    def test_zero_immediate_reward_audit(self) -> None:
        audit = rsc.verify_zero_immediate_reward()
        self.assertTrue(audit["ok"])
        self.assertEqual(len(audit["arms"]), 6)
        for row in audit["arms"]:
            self.assertEqual(row["direct_immediate_calm_reward"], 0)
            self.assertLess(row["net_direct_calm_effect"], 0)

    def test_dev_seeds_deterministic_and_append_only(self) -> None:
        r1 = rsc.run_suite(rsc.DEV_SEEDS)
        r2 = rsc.run_suite(rsc.DEV_SEEDS)
        self.assertEqual(r1, r2)
        self.assertEqual(r1["n_seeds"], 3)
        self.assertIn(r1["overall_verdict"], ("PASS", "MIXED", "DEFEATED"))
        with tempfile.TemporaryDirectory() as tmp:
            rc1 = rsc.main(["--mode", "dev", "--output-dir", tmp, "--allow-unfrozen-dev"])
            self.assertEqual(rc1, 0)
            rc2 = rsc.main(["--mode", "dev", "--output-dir", tmp, "--allow-unfrozen-dev"])
            self.assertEqual(rc2, 2)

    def test_heldout_refuses_allow_unfrozen_dev(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            rc = rsc.main(["--mode", "heldout", "--output-dir", tmp, "--allow-unfrozen-dev"])
            self.assertEqual(rc, 2)

    def test_dev_mechanisms_sanity(self) -> None:
        r = rsc.run_suite(rsc.DEV_SEEDS)
        # In dev seeds: calm window strictly favors dropping, uncoupled keep pays reserve tax,
        # and unaffordable upkeep fails solvency wall.
        self.assertEqual(r["hypotheses"]["H3_calm_window_illusion_favors_drop"]["wins"], 3)
        self.assertEqual(r["hypotheses"]["H4_unaffordable_coupling_solvency_wall"]["wins"], 3)
        self.assertEqual(r["hypotheses"]["H5_uncoupled_null_control_pays_tax"]["wins"], 3)
        self.assertEqual(
            r["hypotheses"]["H5_uncoupled_null_control_pays_tax"]["solv_keep_gt_drop_seeds"],
            0,
        )


if __name__ == "__main__":
    unittest.main()
