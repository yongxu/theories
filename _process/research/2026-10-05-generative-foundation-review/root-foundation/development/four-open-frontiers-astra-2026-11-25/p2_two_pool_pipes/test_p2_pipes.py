"""Unit tests for P2 two-pool OS-pipe discovery and lease falsifier (`-O`-safe)."""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_p2_pipes as p2  # noqa: E402


class TestP2Pipes(unittest.TestCase):
    def test_sha_mismatch_raises_value_error(self) -> None:
        if not p2.PRED_PATH.exists():
            p2.cmd_predict()
        with self.assertRaises(ValueError):
            p2.cmd_evaluate("0" * 64)

    def test_pipe_pulse_exactness_and_cleanup(self) -> None:
        mapping = [2, 0, 0, 1, 2, 1]
        with p2.PipeBank(mapping) as bank:
            classes, pairwise = p2.discover_classes(bank)
            self.assertEqual(len(pairwise), 15)
            for p, q, same in pairwise:
                self.assertEqual(same, mapping[p] == mapping[q])
            self.assertEqual(classes[0], classes[4])
            self.assertEqual(classes[1], classes[2])
            self.assertEqual(classes[3], classes[5])
            self.assertTrue(bank.execute_schedule([0, 1, 3]))
            self.assertFalse(bank.execute_schedule([0, 4]))

    def test_broken_lease_detects_double_spend(self) -> None:
        with p2.PipeBank([0, 1, 2, 0, 1, 2]) as bank:
            self.assertTrue(bank.execute_schedule([0, 1]))
            bank.rewire(1, 0)
            self.assertFalse(bank.execute_schedule([0, 1]))


if __name__ == "__main__":
    unittest.main()
