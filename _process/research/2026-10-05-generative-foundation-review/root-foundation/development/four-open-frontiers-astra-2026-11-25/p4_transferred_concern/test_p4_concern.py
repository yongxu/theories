#!/usr/bin/env python3
"""Unit tests for P4 transferred concern falsifier (-O safe)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_p4_concern as mod  # noqa: E402


class TestP4Concern(unittest.TestCase):
    def test_classic_trap_energies(self) -> None:
        self.assertEqual(mod.chain_energy(4, (1, 1), (6,), (0, 0)), 4)
        self.assertEqual(mod.chain_energy(4, (1, 1), (6,), (1, 0)), 7)
        self.assertEqual(mod.chain_energy(4, (1, 1), (6,), (0, 1)), 11)
        self.assertEqual(mod.chain_energy(4, (1, 1), (6,), (1, 1)), 2)
        self.assertEqual(mod.greedy_1flip_from_zero(4, (1, 1), (6,)), (0, 0))
        self.assertEqual(mod.exact_prefix_dp_mask(4, (1, 1), (6,)), (1, 1))

    def test_tie_break_prefers_shorter_prefix(self) -> None:
        self.assertEqual(mod.exact_prefix_dp_mask(2, (1, 1), (6,)), (0, 0))
        opt, has_tie = mod.brute_force_opt_mask(2, (1, 1), (6,))
        self.assertEqual(opt, (0, 0))
        self.assertTrue(has_tie)

    def test_sha_mismatch_raises(self) -> None:
        mod.cmd_predict()
        with self.assertRaises(ValueError):
            mod.cmd_evaluate("0" * 64)


if __name__ == "__main__":
    unittest.main()
