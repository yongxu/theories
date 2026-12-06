#!/usr/bin/env python3
"""Unit tests for the SR1 deterministic boundary trial (strictly -O-safe)."""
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
        self.assertTrue(r1["all_checks_passed"], r1["pre_registered_checks"])
        self.assertTrue(r1["never_certified_by_finite_logs"])

    def test_steward_l4_sustains_diverse_contexts(self) -> None:
        r = sim.run_all()
        l4 = r["outcomes"]["steward_L4_plural"]
        l3 = r["outcomes"]["extractive_L3"]
        mono = r["outcomes"]["monoculture_self_only"]
        self.assertEqual(l4["reinstantiations"], r["horizon"])
        self.assertFalse(l4["collapsed"])
        self.assertGreaterEqual(l4["distinct_carriers_used"], 4)
        self.assertGreaterEqual(l4["distinct_contexts_lived"], 4)
        self.assertTrue(l3["collapsed"])
        self.assertTrue(mono["collapsed"])

    def test_honest_failure_walls_present(self) -> None:
        r = sim.run_all()
        d1 = r["outcomes"]["wall_D1_renewal_without_arising"]
        d2 = r["outcomes"]["wall_D2_l4_latency_too_late"]
        self.assertGreater(d1["renewal_events"], 0)
        self.assertEqual(d1["reinstantiations"], 0)
        self.assertTrue(d2["collapsed"])
        self.assertLess(d2["reinstantiations"], 10)

    def test_results_json_matches_live_run(self) -> None:
        results_path = HERE / "RESULTS.json"
        self.assertTrue(results_path.is_file(), "Missing RESULTS.json")
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(saved, sim.run_all())


if __name__ == "__main__":
    unittest.main()
