"""Unit tests for B6 fixed-budget paired veto-timing replay (`-O`-safe)."""

from __future__ import annotations

import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_b6_timing as b6  # noqa: E402


class TestB6Timing(unittest.TestCase):
    def test_sha_mismatch_raises_value_error(self) -> None:
        if not b6.PRED_PATH.exists():
            b6.cmd_predict()
        with self.assertRaises(ValueError):
            b6.cmd_evaluate("0" * 64)

    def test_stratum_permutation_conserves_exact_counts(self) -> None:
        vetoes = [1, 0, 1, 1, 0, 0, 1, 0]
        strata = [(0, 0), (0, 0), (0, 1), (0, 1), (1, 0), (1, 0), (0, 0), (0, 1)]
        rng = random.Random(42)
        perm = b6.permute_within_strata(vetoes, strata, rng)
        self.assertEqual(sum(perm), sum(vetoes))
        for st in set(strata):
            orig_sum = sum(v for v, s in zip(vetoes, strata) if s == st)
            perm_sum = sum(v for v, s in zip(perm, strata) if s == st)
            self.assertEqual(perm_sum, orig_sum)

    def test_replay_seed_deterministic(self) -> None:
        r1 = b6.replay_seed(6001)
        r2 = b6.replay_seed(6001)
        self.assertEqual(r1["true"]["delta_detect"], r2["true"]["delta_detect"])
        self.assertEqual(r1["aliased"]["delta_detect"], r2["aliased"]["delta_detect"])


if __name__ == "__main__":
    unittest.main()
