#!/usr/bin/env python3
"""-O-safe unit test suite for Round-2 `MC3-R2` (`experiments/multi-level-codes-lab/`)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_core_r2  # noqa: E402


class TestMultiLevelCodesLabR2(unittest.TestCase):
    """Verify freeze-spec integrity, determinism, and untouched Round-1 artifacts."""

    def test_round2_results_and_freeze_sha_match(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC-R2.json"
        results_path = HERE / "results_r2.json"
        md_path = HERE / "RESULTS-R2.md"
        self.assertTrue(freeze_path.is_file())
        self.assertTrue(results_path.is_file())
        self.assertTrue(md_path.is_file())

        freeze_sha = hashlib.sha256(freeze_path.read_bytes()).hexdigest()
        data = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(data["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(len(data["prediction_verdicts"]), 8)
        self.assertIn("exp_b2_primer", data)
        self.assertIn("exp_c2_probe_regimes", data)

    def test_determinism_and_shared_nucleus_pooling(self) -> None:
        r1 = sim_core_r2._run_iterated_mode(
            mode="comp_shared_primer", seed=42, depth_k=3, alph_size=3,
            generations=20, sample_cap=9, primer_words=[(0, 0, 0), (1, 1, 1), (2, 2, 2)],
            noise_rate=0.05,
        )
        r2 = sim_core_r2._run_iterated_mode(
            mode="comp_shared_primer", seed=42, depth_k=3, alph_size=3,
            generations=20, sample_cap=9, primer_words=[(0, 0, 0), (1, 1, 1), (2, 2, 2)],
            noise_rate=0.05,
        )
        self.assertEqual(r1, r2)

    def test_round1_untouched_verbatim(self) -> None:
        r1_spec_sha = hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest()
        r1_data = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(r1_data["freeze_spec_sha256"], r1_spec_sha)
        self.assertEqual(len(r1_data["prediction_verdicts"]), 9)
        self.assertEqual(sum(1 for v in r1_data["prediction_verdicts"] if v["pass"]), 5)


if __name__ == "__main__":
    unittest.main()
