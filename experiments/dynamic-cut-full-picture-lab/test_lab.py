#!/usr/bin/env python3
"""Unit tests for the UF2 DynamicCutCore & Domains 1-5 empirical lab (-B -O -W error safe)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import run_lab as lab  # noqa: E402


class DynamicCutFullPictureLabTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.payload = lab.run_all()

    def test_epistemic_locks_and_prereg_sha(self) -> None:
        self.assertEqual(self.payload["row"], "UF2")
        self.assertTrue(self.payload["deterministic"])
        self.assertTrue(self.payload["never_certified_by_finite_logs"])
        self.assertEqual(self.payload["eternal_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(self.payload["dynamics_entails_external_stance"])
        self.assertEqual(self.payload["orientation_status"], "DYNAMICS_GUARDED_ORIENTATION_OPEN")
        expected_sha = lab.sha256_file(HERE / "preregistered_predictions.json")
        self.assertEqual(self.payload["preregistration_sha256"], expected_sha)

    def test_verdict_summary_and_honest_defeat_gates(self) -> None:
        summary = self.payload["summary"]
        self.assertEqual(summary["total_predictions"], 16)
        self.assertEqual(summary["supported"], 13)
        self.assertEqual(summary["defeated"], 3)
        self.assertTrue(summary["positive_predictions_all_supported"])
        self.assertTrue(summary["honest_defeat_gates_recorded_verbatim"])

        by_id = {v["id"]: v for v in self.payload["verdicts"]}
        self.assertEqual(by_id["P1_d_defeat_naive_satisfaction_monitor"]["status"], "DEFEATED")
        self.assertEqual(by_id["P5_d_defeat_fisheries_sufficiency"]["status"], "DEFEATED")
        self.assertEqual(by_id["P5_f_defeat_tribolium_t2_sign"]["status"], "DEFEATED")

    def test_dynamic_cut_core_four_pillars(self) -> None:
        s0 = self.payload["suites"]["DynamicCutCore"]
        self.assertEqual(s0["pillars_verified"], 4)
        self.assertTrue(s0["p1_fiber_split"])
        self.assertTrue(s0["p2_viable_in_cutAt"])
        self.assertTrue(s0["p2_breach_past_cutAt"])
        self.assertTrue(s0["p3_anti_scalar_cycle"])
        self.assertTrue(s0["p4_diagonal_outside"])
        self.assertGreater(s0["novelty_gain"], 0.1)
        self.assertGreater(s0["soil_erosion"], 0.4)

    def test_suite1_domain1_continuous_corridor_and_holonomy(self) -> None:
        s1 = self.payload["suites"]["Suite1_Domain1"]
        self.assertGreaterEqual(s1["corridor_summary"]["corridor_min_survival"], 0.9)
        self.assertLessEqual(s1["corridor_summary"]["too_slow_max_survival"], 0.2)
        self.assertLessEqual(s1["corridor_summary"]["too_fast_max_survival"], 0.2)
        self.assertLessEqual(s1["three_agent_holonomy"]["even_mean_late_vel_rms"], 0.01)
        self.assertGreaterEqual(s1["three_agent_holonomy"]["odd_mean_late_vel_rms"], 0.15)
        self.assertEqual(s1["human_ai_narrowing"]["frictionless"]["naive_pre_shift_alarm_rate"], 0.0)
        self.assertGreaterEqual(s1["human_ai_narrowing"]["grounded"]["post_shift_viable_frac"], 0.9)

    def test_suite2_domain2_metabolic_renewal_and_hysteresis(self) -> None:
        s2 = self.payload["suites"]["Suite2_Domain2"]
        self.assertEqual(s2["ecology"]["immortal_locked_gfp"]["max_takeovers"], 0)
        self.assertGreaterEqual(s2["ecology"]["graceful_apoptosis_handoff"]["min_takeovers"], 4)
        self.assertLessEqual(s2["hysteresis_and_forgetting"]["max_observable_gap"], 1e-8)
        self.assertGreaterEqual(s2["hysteresis_and_forgetting"]["mean_future_divergence"], 0.45)
        self.assertTrue(s2["hysteresis_and_forgetting"]["dead_pointer_overflow"])
        self.assertTrue(s2["hysteresis_and_forgetting"]["scar_forgetting_within_capacity"])

    def test_suite3_domain3_spatial_lattice_vs_zero_distance(self) -> None:
        s3 = self.payload["suites"]["Suite3_Domain3"]
        self.assertEqual(s3["grid_size"], 16)
        self.assertGreaterEqual(s3["semi_permeable_damping"]["refugium_survival_frac"], 0.8)
        self.assertLessEqual(s3["zero_permeability"]["refugium_survival_frac"], 0.05)
        self.assertLessEqual(s3["over_permeable_flood"]["refugium_survival_frac"], 0.25)
        self.assertEqual(s3["zero_distance_global_collapse"]["mean_turnaround_margin"], 0.0)
        self.assertLessEqual(s3["zero_distance_global_collapse"]["mean_collapse_step"], 10.0)

    def test_suite4_domain4_power_custodians_and_knife_edge(self) -> None:
        s4 = self.payload["suites"]["Suite4_Domain4"]
        cc = s4["coercion_and_custodians"]
        self.assertLessEqual(cc["naive_escape_rate"], 0.15)
        self.assertGreaterEqual(cc["deterred_escape_rate"], 0.8)
        self.assertGreaterEqual(cc["static_custodian"]["capture_rate"], 0.85)
        self.assertLessEqual(cc["rotated_custodian"]["capture_rate"], 0.15)
        ke = s4["enforcement_knife_edge"]
        self.assertLessEqual(ke["weak_max_viable_rate"], 0.15)
        self.assertGreaterEqual(ke["corridor_min_viable_rate"], 0.85)
        self.assertLessEqual(ke["takeover_max_viable_rate"], 0.15)

    def test_suite5_domain5_16d_and_real_repo_data(self) -> None:
        s5s = self.payload["suites"]["Suite5_Domain5_Synthetic"]
        self.assertGreaterEqual(s5s["discovery_16d"]["mean_oos_mse_reduction"], 0.6)
        self.assertEqual(s5s["three_nfl_walls"]["stealth_detection_rate"], 0.0)
        self.assertEqual(s5s["three_nfl_walls"]["noise_budget_exhausted_rate"], 1.0)
        self.assertLessEqual(s5s["three_nfl_walls"]["drift_mean_stale_oos_gain"], 0.05)

        s5r = self.payload["suites"]["Suite5_Domain5_RealData"]
        fish = s5r["ram_legacy_fisheries"]
        self.assertEqual(fish["calibration_split"]["episodes"], 396)
        self.assertEqual(fish["held_out_primary"]["episodes"], 754)
        self.assertEqual(fish["calibration_split"]["selected_seam"], "fr_falls")
        self.assertLess(fish["held_out_primary"]["evaluations"]["fr_falls"]["p_fell_given_true"], 0.8)

        trib = s5r["tribolium_desharnais"]
        self.assertEqual(trib["cells"], 10)
        self.assertGreaterEqual(trib["median_x_W"], 0.5)
        self.assertLess(trib["sign_rules_differ_cells"], 6)

    def test_cli_verify_and_reproducibility(self) -> None:
        with tempfile.TemporaryDirectory(prefix="uf2_lab_") as tmp:
            out_json = Path(tmp) / "RESULTS.json"
            out_md = Path(tmp) / "RESULTS.md"
            rc = lab.main(["--out-json", str(out_json), "--out-md", str(out_md)])
            self.assertEqual(rc, 0)
            written = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(written, self.payload)
        self.assertEqual(lab.main(["--verify"]), 0)
        committed = HERE / "RESULTS.json"
        if committed.is_file():
            self.assertEqual(json.loads(committed.read_text(encoding="utf-8")), self.payload)


if __name__ == "__main__":
    unittest.main()
