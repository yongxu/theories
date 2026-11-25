#!/usr/bin/env python3
"""Unit tests for P3 shadow-optimizer online transfer study (-O safe)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_p3_shadow as mod  # noqa: E402


class TestP3Shadow(unittest.TestCase):
    def test_zero_lr_has_zero_kl_and_tv(self) -> None:
        r = mod.analyze_exact_regime(0.0)
        self.assertAlmostEqual(r["exact_kl_full"], 0.0, places=12)
        self.assertAlmostEqual(r["exact_kl_chain"], 0.0, places=12)
        self.assertAlmostEqual(r["exact_tv"], 0.0, places=12)
        self.assertAlmostEqual(r["exact_delta_collapse"], 0.0, places=12)

    def test_chain_rule_and_f1_coupling_small_lr(self) -> None:
        r = mod.analyze_exact_regime(0.10)
        self.assertLess(r["exact_kl_chain_diff"], 1e-11)
        self.assertGreater(r["theta_1_a1_o1_vs_a0_o1_diff"], 0.1)
        self.assertLessEqual(abs(r["exact_delta_collapse"]), r["exact_tv"] + 1e-12)
        self.assertLessEqual(r["exact_tv"], r["pinsker_expected_kl"] + 1e-12)

    def test_sha_mismatch_raises(self) -> None:
        mod.cmd_predict()
        with self.assertRaises(ValueError):
            mod.cmd_evaluate("0" * 64)


if __name__ == "__main__":
    unittest.main()
