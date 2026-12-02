"""Unit tests for EL1 using disjoint dev seeds 1..5 (never held-out 30001.. / 40001..)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

LAB_DIR = Path(__file__).resolve().parents[1]
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import run_lab  # noqa: E402
import sim_e3  # noqa: E402
import sim_e4  # noqa: E402


class EL1DevTests(unittest.TestCase):
    def test_e3_determinism_and_conservation(self) -> None:
        reg = sim_e3.REGIMES[0]
        r1 = sim_e3.simulate_e3_run(1, reg, generations=30)
        r2 = sim_e3.simulate_e3_run(1, reg, generations=30)
        self.assertEqual(r1, r2)
        total_share = sum(r1["final_shares"].values())
        self.assertAlmostEqual(total_share, 1.0, places=6)

    def test_e4_crn_determinism_and_self_blinding_decay(self) -> None:
        sc1 = sim_e4.generate_e4_scenario(3)
        sc2 = sim_e4.generate_e4_scenario(3)
        self.assertEqual(sc1, sc2)
        pt = sim_e4.simulate_e4_arm(sc1, "PassThroughUnblocked")
        sb = sim_e4.simulate_e4_arm(sc1, "SelfBlindingNarrative")
        self.assertEqual(pt["final_pass_weight"], 1.0)
        if sc1["is_draining"]:
            self.assertLess(sb["final_pass_weight"], 1.0)

    def test_stats_helpers_exact(self) -> None:
        lo, hi = run_lab.wilson_ci(0, 60)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.05)
        self.assertLess(run_lab.exact_one_sided_sign_p(20, 0), 1e-5)
        self.assertAlmostEqual(run_lab.mcnemar_one_sided_p(0, 10), 1.0 / 1024.0, places=9)

    def test_freeze_spec_valid(self) -> None:
        freeze = run_lab.verify_freeze()
        self.assertEqual(freeze["experiment"], "EL1")


if __name__ == "__main__":
    unittest.main()
