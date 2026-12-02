#!/usr/bin/env python3
"""-O-safe integrity and determinism tests for Row MC4."""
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

import mc4_core  # noqa: E402
import run_mc4_interventions  # noqa: E402


class TestMC4Interventions(unittest.TestCase):
    def test_freeze_spec_and_results_parity(self) -> None:
        freeze_path = HERE / "MC4-FREEZE-SPEC.json"
        res_path = HERE / "mc4_results.json"
        self.assertTrue(freeze_path.is_file())
        self.assertTrue(res_path.is_file())
        freeze_sha = hashlib.sha256(freeze_path.read_bytes()).hexdigest()
        data = json.loads(res_path.read_text(encoding="utf-8"))
        self.assertEqual(data["freeze_spec_sha256"], freeze_sha)
        recomputed = run_mc4_interventions.evaluate_predictions(
            data["exp_b_coverage_intervention"],
            data["exp_c_probe_sweep_and_escape"],
            data["real_bio_genetic_code"],
            data["real_unicode_cjk_quotient"],
            data["real_ai_rl_compositional"],
            data["real_ai_rl_biased_cheaptalk"],
        )
        self.assertEqual(recomputed, data["prediction_verdicts"])

    def test_deterministic_interventions(self) -> None:
        r1 = mc4_core.simulate_covered_iterated_learning(
            seed=99, depth_k=3, alph_size=3, generations=10, sample_cap=9,
            canonical_anchors=[(0, 0, 0), (1, 1, 1), (2, 2, 2)], noise_rate=0.0,
        )
        r2 = mc4_core.simulate_covered_iterated_learning(
            seed=99, depth_k=3, alph_size=3, generations=10, sample_cap=9,
            canonical_anchors=[(0, 0, 0), (1, 1, 1), (2, 2, 2)], noise_rate=0.0,
        )
        self.assertEqual(r1, r2)
        self.assertEqual(r1["comp_full_acc"], 1.0)


if __name__ == "__main__":
    unittest.main()
