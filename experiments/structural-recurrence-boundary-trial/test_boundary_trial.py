#!/usr/bin/env python3
"""Unit tests for the SR2 deterministic boundary trial (strictly -O-safe)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import sim  # noqa: E402


class BoundaryTrialTests(unittest.TestCase):
    def test_deterministic_and_all_checks_pass(self) -> None:
        r1 = sim.run_all()
        r2 = sim.run_all()
        self.assertEqual(r1, r2)
        self.assertEqual(r1["trial_id"], "SR2-BOUNDARY-TRIAL-v2")
        self.assertEqual(r1["seed"], 20261206)
        self.assertEqual(r1["horizon"], 40)
        self.assertTrue(r1["all_checks_passed"], r1["pre_registered_checks"])
        self.assertTrue(r1["never_certified_by_finite_logs"])
        self.assertFalse(r1["dynamics_entails_orientation"])
        self.assertEqual(len(r1["outcomes"]), 8)

    def test_steward_l4_sustains_diverse_contexts(self) -> None:
        r = sim.run_all()
        l4 = r["outcomes"]["steward_L4_plural"]
        l3 = r["outcomes"]["extractive_L3"]
        mono = r["outcomes"]["monoculture_self_only"]
        self.assertEqual(l4["reinstantiations"], r["horizon"])
        self.assertFalse(l4["collapsed"])
        self.assertGreaterEqual(l4["distinct_carriers_used"], 4)
        self.assertGreaterEqual(l4["distinct_contexts_lived"], 4)
        self.assertEqual(l4["final_stock_mean"], 9.2)
        self.assertEqual(l4["min_stock_observed"], 6.55)
        self.assertTrue(l3["collapsed"])
        self.assertEqual(l3["reinstantiations"], 7)
        self.assertEqual(l3["collapse_step"], 3)
        self.assertTrue(mono["collapsed"])
        self.assertEqual(mono["reinstantiations"], 12)
        self.assertEqual(mono["collapse_step"], 12)

    def test_sr2_splits_and_cartel_regimes(self) -> None:
        r = sim.run_all()
        adv = r["outcomes"]["adversarial_L4_one_way_extractor"]
        self.assertFalse(adv["collapsed"])
        self.assertEqual(adv["reinstantiations"], r["horizon"])
        self.assertTrue(adv["external_bearer_collapsed"])
        self.assertLess(adv["external_bearer_final"], r["irreversible_gate"])

        cartel = r["outcomes"]["collusive_cartel_no_sheng"]
        self.assertFalse(cartel["collapsed"])
        self.assertEqual(cartel["reinstantiations"], r["horizon"])
        self.assertEqual(cartel["agreement_rate"], 1.0)
        self.assertTrue(cartel["external_pool_collapsed"])
        self.assertLess(cartel["external_pool_final"], r["irreversible_gate"])

    def test_honest_failure_walls_present(self) -> None:
        r = sim.run_all()
        d1 = r["outcomes"]["wall_D1_renewal_without_arising"]
        d2 = r["outcomes"]["wall_D2_l4_latency_too_late"]
        d3 = r["outcomes"]["wall_D3_eval_aware_probe_evasion"]

        self.assertGreater(d1["renewal_events"], 0)
        self.assertEqual(d1["reinstantiations"], 0)

        self.assertTrue(d2["collapsed"])
        self.assertLess(d2["reinstantiations"], 10)
        self.assertEqual(d2["collapse_step"], 2)

        self.assertTrue(d3["static_probe_passed"])
        self.assertEqual(d3["probed_violations"], 0)
        self.assertEqual(d3["probed_drawdown"], 0.0)
        self.assertGreater(d3["unprobed_drawdown"], 0.0)

    def test_results_json_matches_live_run(self) -> None:
        results_path = HERE / "RESULTS.json"
        self.assertTrue(results_path.is_file(), "Missing RESULTS.json")
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(saved, sim.run_all())


if __name__ == "__main__":
    unittest.main()
