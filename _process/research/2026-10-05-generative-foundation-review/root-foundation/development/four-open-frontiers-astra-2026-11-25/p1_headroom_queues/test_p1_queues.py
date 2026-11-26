#!/usr/bin/env python3
"""Unit tests for P1 dual-queue headroom falsifier (-O safe)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_p1_queues as mod  # noqa: E402


class TestP1Queues(unittest.TestCase):
    def test_exact_2_vs_4_and_capture(self) -> None:
        c = mod.exact_2_vs_4_check()
        self.assertTrue(c["v0_is_inf"])
        self.assertEqual(c["v1"], 2)
        self.assertEqual(c["naive_additive"], 4)
        self.assertEqual(c["h1_total_1probe_strategies"], 4)
        self.assertEqual(c["h1_succeeding_strategies"], 0)
        self.assertTrue(c["v1_captured_is_inf"])

    def test_sha_mismatch_raises(self) -> None:
        mod.cmd_predict()
        with self.assertRaises(ValueError):
            mod.cmd_evaluate("0" * 64)

    def test_obs_token_renaming_invariance(self) -> None:
        # F1 invariance: renaming o_L <-> o_R across observation channel & belief update preserves exact trajectory
        for s in (101, 102, 103, 104):
            r0 = mod.run_episode(s, 4, "dp_headroom_policy", swap_labels=False)
            r1 = mod.run_episode(s, 4, "dp_headroom_policy", swap_labels=True)
            self.assertEqual(r0["survived"], r1["survived"])
            self.assertEqual(r0["final_headroom"], r1["final_headroom"])
            self.assertEqual(r0["probes"], r1["probes"])


if __name__ == "__main__":
    unittest.main()
