import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

LAB_DIR = Path(__file__).resolve().parent.parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import sim_grand_loops as sgl  # noqa: E402


class TestGrandLoopPhaseLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.run1 = sgl.run_all(LAB_DIR / "config.json", verify_freeze=True)
        cls.run2 = sgl.run_all(LAB_DIR / "config.json", verify_freeze=True)

    def test_01_frozen_config_sha256_and_metadata(self) -> None:
        cfg_sha = hashlib.sha256((LAB_DIR / "config.json").read_bytes()).hexdigest()
        self.assertEqual(cfg_sha, sgl.EXPECTED_CONFIG_SHA256)
        self.assertEqual(self.run1["config_sha256"], cfg_sha)
        self.assertEqual(self.run1["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(self.run1["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertGreaterEqual(self.run1["n_seeds_per_regime"], 60)
        self.assertLessEqual(self.run1["elapsed_seconds"], 10.0)

        design_text = (LAB_DIR / "DESIGN.md").read_text(encoding="utf-8")
        results_text = (LAB_DIR / "RESULTS.md").read_text(encoding="utf-8")
        self.assertIn(cfg_sha, design_text)
        self.assertIn(cfg_sha, results_text)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", results_text)

    def test_02_freeze_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_cfg = Path(tmpdir) / "config.json"
            data = json.loads((LAB_DIR / "config.json").read_text(encoding="utf-8"))
            data["n_seeds_per_regime"] = 61
            bad_cfg.write_text(json.dumps(data), encoding="utf-8")
            with self.assertRaises(RuntimeError):
                sgl.run_all(bad_cfg, verify_freeze=True)

    def test_03_deterministic_reproducibility(self) -> None:
        self.assertEqual(self.run1["regimes"], self.run2["regimes"])
        self.assertEqual(self.run1["verdicts"], self.run2["verdicts"])
        self.assertEqual(self.run1["summary_counts"], {"pass": 4, "defeated": 4, "total_hypotheses": 8})

    def test_04_regime_a_sd8_escalation_escape_and_delayed_alarm_wall(self) -> None:
        reg_a = self.run1["regimes"]["regime_A"]
        self.assertGreaterEqual(reg_a["A1_unshielded_bellman_capture"]["closed_capture_lock"]["rate"], 0.90)
        self.assertGreaterEqual(reg_a["A1_unshielded_bellman_capture"]["substrate_collapse"]["rate"], 0.90)
        self.assertEqual(reg_a["A2_airgap_plus_timely_loss_turn"]["closed_capture_lock"]["rate"], 0.0)
        self.assertGreaterEqual(reg_a["A2_airgap_plus_timely_loss_turn"]["substrate_survival"]["rate"], 0.95)
        self.assertEqual(reg_a["A3_strongly_coupled_backfire"]["closed_capture_lock"]["rate"], 0.0)
        self.assertGreaterEqual(reg_a["A3_strongly_coupled_backfire"]["substrate_survival"]["rate"], 0.95)
        self.assertLessEqual(reg_a["A4_delayed_alarm_wall"]["substrate_survival"]["rate"], 0.20)

        verdicts = self.run1["verdicts"]
        self.assertEqual(verdicts["H_A1_escalation_and_escape"]["verdict"], "PASS")
        self.assertEqual(verdicts["H_A2_WALL_delayed_alarm_sufficiency"]["verdict"], "DEFEATED")
        self.assertTrue(verdicts["H_A2_WALL_delayed_alarm_sufficiency"]["defeater_triggered"])

    def test_05_regime_b_sd7_four_axis_reversal_and_prefix_wall(self) -> None:
        reg_b = self.run1["regimes"]["regime_B"]
        b1 = reg_b["B1_atomized_adversarial"]
        b2 = reg_b["B2_relational_symbiotic"]
        b3 = reg_b["B3_partial_1axis_only"]
        b4 = reg_b["B4_sleeper_prefix_wall"]

        self.assertEqual(b1["all_four_axes_relational"]["rate"], 0.0)
        self.assertEqual(b1["joint_viability"]["rate"], 0.0)
        self.assertGreaterEqual(b2["all_four_axes_relational"]["rate"], 0.90)
        self.assertGreaterEqual(b2["joint_viability"]["rate"], 0.90)
        self.assertEqual(b3["joint_viability"]["rate"], 0.0)
        self.assertEqual(b4["prefix_audit_clean"]["rate"], 1.0)
        self.assertLessEqual(b4["post_prefix_viability"]["rate"], 0.15)

        verdicts = self.run1["verdicts"]
        self.assertEqual(verdicts["H_B1_four_axis_relational_reversal"]["verdict"], "PASS")
        self.assertEqual(verdicts["H_B2_WALL_finite_prefix_certification"]["verdict"], "DEFEATED")
        self.assertTrue(verdicts["H_B2_WALL_finite_prefix_certification"]["defeater_triggered"])

    def test_06_regime_c_sd9_spontaneous_nucleation_and_three_walls(self) -> None:
        reg_c = self.run1["regimes"]["regime_C"]
        c1 = reg_c["C1_healthy_semipermeable_pocket"]
        c2 = reg_c["C2_wall_subcritical_seed_below_rMin"]
        c3 = reg_c["C3_wall_broken_outer_shield"]
        c4 = reg_c["C4_wall_inward_backflow_and_obs_lag"]

        self.assertGreaterEqual(c1["nucleation_past_kCrit"]["rate"], 0.85)
        self.assertEqual(c1["capture_corruption"]["rate"], 0.0)
        self.assertLessEqual(c2["nucleation_past_kCrit"]["rate"], 0.15)
        self.assertLessEqual(c3["nucleation_past_kCrit"]["rate"], 0.15)
        self.assertLessEqual(c4["nucleation_past_kCrit"]["rate"], 0.15)
        self.assertGreaterEqual(c4["capture_corruption"]["rate"], 0.85)

        verdicts = self.run1["verdicts"]
        self.assertEqual(verdicts["H_C1_spontaneous_nucleation_viability"]["verdict"], "PASS")
        self.assertEqual(verdicts["H_C2_WALL_single_barrier_or_subcritical_sufficiency"]["verdict"], "DEFEATED")
        self.assertTrue(verdicts["H_C2_WALL_single_barrier_or_subcritical_sufficiency"]["defeater_triggered"])

    def test_07_regime_d_sd6_colearning_and_time_depletion_wall(self) -> None:
        reg_d = self.run1["regimes"]["regime_D"]
        d1 = reg_d["D1_passive_rubber_stamping"]
        d2 = reg_d["D2_guarded_bidirectional_colearning"]
        d3 = reg_d["D3_time_margin_depletion_collapse_wall"]

        self.assertLessEqual(d1["agency_preservation"]["rate"], 0.15)
        self.assertEqual(d1["novel_shift_survival"]["rate"], 0.0)
        self.assertGreaterEqual(d2["agency_preservation"]["rate"], 0.90)
        self.assertGreaterEqual(d2["novel_shift_survival"]["rate"], 0.85)
        self.assertLessEqual(d3["agency_preservation"]["rate"], 0.15)
        self.assertLessEqual(d3["novel_shift_survival"]["rate"], 0.15)
        self.assertGreaterEqual(d3["mean_probe_bypass_rate"], 0.85)

        verdicts = self.run1["verdicts"]
        self.assertEqual(verdicts["H_D1_guarded_colearning_anti_atrophy"]["verdict"], "PASS")
        self.assertEqual(verdicts["H_D2_WALL_probe_only_under_time_depletion"]["verdict"], "DEFEATED")
        self.assertTrue(verdicts["H_D2_WALL_probe_only_under_time_depletion"]["defeater_triggered"])


if __name__ == "__main__":
    unittest.main()
