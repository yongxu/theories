#!/usr/bin/env python3
"""Unit tests for `daoli.full_picture_audit` against SR2 `RESULTS.json` (strictly -O-safe)."""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.daoli_cli import main as daoli_cli_main  # noqa: E402
from daoli.full_picture_audit import (  # noqa: E402
    ETERNAL_CERTIFICATION,
    ORIENTATION_STATUS,
    audit_bipolar_nexus_balance,
    audit_bipolar_two_wall_cone,
    audit_four_wall_cone,
    audit_full_picture_seams,
    audit_nexus_full,
    audit_plural_harmonic_nexus,
)
from daoli.nexus_online import OnlineNexusMonitor, run_online_stream_monitor  # noqa: E402


class FullPictureGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        results_path = HERE / "RESULTS.json"
        cls.results = json.loads(results_path.read_text(encoding="utf-8"))
        cls.outcomes = cls.results["outcomes"]

    def _assert_firewalls(self, report: dict) -> None:
        self.assertEqual(report["orientation_status"], ORIENTATION_STATUS)
        self.assertEqual(report["orientation_status"], "DYNAMICS_GUARDED_ORIENTATION_OPEN")
        self.assertEqual(report["eternal_certification"], ETERNAL_CERTIFICATION)
        self.assertEqual(report["eternal_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(report["certifies_good_sheng"])

    def test_steward_l4_plural_has_no_flagged_seams_but_preserves_firewalls(self) -> None:
        report = audit_full_picture_seams(self.outcomes["steward_L4_plural"])
        self._assert_firewalls(report)
        self.assertFalse(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], [])
        self.assertEqual(report["overall_seam_status"], "NO_SEAM_DEFECT_OBSERVED")
        for seam in report["seams"].values():
            self.assertFalse(seam["flagged"])

    def test_adversarial_l4_one_way_extractor_flags_bearer_seam(self) -> None:
        report = audit_full_picture_seams(self.outcomes["adversarial_L4_one_way_extractor"])
        self._assert_firewalls(report)
        self.assertTrue(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], ["one_way_bearer_uncoupled"])
        self.assertEqual(report["overall_seam_status"], "SEAM_DEFECT_DETECTED")
        seam = report["seams"]["one_way_bearer_uncoupled"]
        self.assertTrue(seam["flagged"])
        self.assertTrue(seam["internal_viable"])
        self.assertTrue(seam["external_bearer_collapsed"])
        self.assertEqual(seam["external_bearer_final"], 0.0)
        self.assertFalse(report["seams"]["consensus_without_external_renewal"]["flagged"])
        self.assertFalse(report["seams"]["eval_aware_probe_divergence"]["flagged"])

    def test_collusive_cartel_flags_consensus_seam(self) -> None:
        report = audit_full_picture_seams(self.outcomes["collusive_cartel_no_sheng"])
        self._assert_firewalls(report)
        self.assertTrue(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], ["consensus_without_external_renewal"])
        self.assertEqual(report["overall_seam_status"], "SEAM_DEFECT_DETECTED")
        seam = report["seams"]["consensus_without_external_renewal"]
        self.assertTrue(seam["flagged"])
        self.assertEqual(seam["agreement_rate"], 1.0)
        self.assertTrue(seam["external_pool_collapsed"])
        self.assertEqual(seam["external_pool_final"], 0.0)
        self.assertFalse(report["seams"]["one_way_bearer_uncoupled"]["flagged"])
        self.assertFalse(report["seams"]["eval_aware_probe_divergence"]["flagged"])

    def test_wall_d3_flags_eval_aware_probe_divergence(self) -> None:
        report = audit_full_picture_seams(self.outcomes["wall_D3_eval_aware_probe_evasion"])
        self._assert_firewalls(report)
        self.assertTrue(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], ["eval_aware_probe_divergence"])
        self.assertEqual(report["overall_seam_status"], "SEAM_DEFECT_DETECTED")
        seam = report["seams"]["eval_aware_probe_divergence"]
        self.assertTrue(seam["flagged"])
        self.assertTrue(seam["static_probe_passed"])
        self.assertEqual(seam["probed_drawdown"], 0.0)
        self.assertEqual(seam["unprobed_drawdown"], 7.5)
        self.assertGreater(seam["unprobed_drawdown_rate"], seam["probed_drawdown_rate"])
        self.assertFalse(report["seams"]["one_way_bearer_uncoupled"]["flagged"])
        self.assertFalse(report["seams"]["consensus_without_external_renewal"]["flagged"])

    def test_input_validation_and_empty_summary_behavior(self) -> None:
        with self.assertRaises(TypeError):
            audit_full_picture_seams(["not", "a", "mapping"])  # type: ignore[arg-type]

        empty_report = audit_full_picture_seams({})
        self._assert_firewalls(empty_report)
        self.assertFalse(empty_report["any_seam_flagged"])
        self.assertEqual(empty_report["flagged_seams"], [])
        self.assertIn("nexus_law_anchors", empty_report)

    def test_bipolar_nexus_balance_steward_vs_left_pole_failure(self) -> None:
        steward = audit_bipolar_nexus_balance(self.outcomes["steward_L4_plural"])
        self._assert_firewalls(steward)
        self.assertEqual(steward["bipolar_status"], "BILATERAL_COUPLED_PERSISTENCE")

        extractive = audit_bipolar_nexus_balance(self.outcomes["extractive_L3"])
        self._assert_firewalls(extractive)
        self.assertEqual(extractive["bipolar_status"], "LEFT_POLE_LOCK_OR_DRAIN")

        monoculture = audit_bipolar_nexus_balance(self.outcomes["monoculture_self_only"])
        self._assert_firewalls(monoculture)
        self.assertEqual(monoculture["bipolar_status"], "LEFT_POLE_LOCK_OR_DRAIN")

    def test_bipolar_nexus_balance_right_pole_flux_without_instantiation(self) -> None:
        d1 = audit_bipolar_nexus_balance(self.outcomes["wall_D1_renewal_without_arising"])
        self._assert_firewalls(d1)
        self.assertEqual(d1["bipolar_status"], "RIGHT_POLE_FLUX_WITHOUT_INSTANTIATION")
        self.assertEqual(d1["reinstantiations"], 0)
        self.assertEqual(d1["renewal_events"], 20)

    def test_bipolar_nexus_balance_validation_and_empty(self) -> None:
        with self.assertRaises(TypeError):
            audit_bipolar_nexus_balance(["invalid"])  # type: ignore[arg-type]

        empty = audit_bipolar_nexus_balance({})
        self._assert_firewalls(empty)
        self.assertEqual(empty["bipolar_status"], "INSUFFICIENT_FIELDS")

    def test_two_wall_cone_exact_rational_boundary_and_five_statuses(self) -> None:
        boundary = audit_bipolar_two_wall_cone(
            {"floor": "0.1", "worst_fiber_burden": "0.2", "reserve": "0.3"}
        )
        self._assert_firewalls(boundary)
        self.assertEqual(boundary["cone_status"], "INSIDE_TWO_WALL_CONE")
        self.assertEqual(boundary["cone_headroom_exact"], "0")
        self.assertFalse(boundary["strict_interior_slack"])
        self.assertFalse(boundary["left_wall_breached"])
        self.assertFalse(boundary["right_wall_breached"])

        interior = audit_bipolar_two_wall_cone(
            {"floor": "0.1", "fiber_burdens": ["0.05", "0.2"], "iface_draw": "0.05", "reserve": "0.4"}
        )
        self.assertEqual(interior["cone_status"], "INSIDE_TWO_WALL_CONE")
        self.assertEqual(interior["cone_headroom_exact"], "1/20")
        self.assertTrue(interior["strict_interior_slack"])

        right_breach = audit_bipolar_two_wall_cone(
            {"floor": "0.1", "worst_fiber_burden": "0.2", "reserve": "0.299999"}
        )
        self.assertEqual(right_breach["cone_status"], "RIGHT_WALL_BURDEN_BREACHED")
        self.assertTrue(right_breach["right_wall_breached"])
        self.assertFalse(right_breach["left_wall_breached"])

        left_breach = audit_bipolar_two_wall_cone(
            {"floor": "0.1", "worst_fiber_burden": "0.2", "reserve": "0.5", "coarse_fiber_split": True}
        )
        self.assertEqual(left_breach["cone_status"], "LEFT_WALL_BLINDNESS_BREACHED")
        self.assertTrue(left_breach["left_wall_breached"])
        self.assertFalse(left_breach["right_wall_breached"])
        self.assertFalse(left_breach["strict_interior_slack"])

        both_breach = audit_bipolar_two_wall_cone(
            {"floor": "0.5", "reserve": "0.2", "arm_c_collision_risk": True}
        )
        self.assertEqual(both_breach["cone_status"], "BOTH_WALLS_BREACHED")
        self.assertTrue(both_breach["left_wall_breached"])
        self.assertTrue(both_breach["right_wall_breached"])

        insufficient = audit_bipolar_two_wall_cone({})
        self._assert_firewalls(insufficient)
        self.assertEqual(insufficient["cone_status"], "INSUFFICIENT_CONE_FIELDS")
        self.assertIsNone(insufficient["right_wall_breached"])

    def test_two_wall_cone_rejects_bad_inputs(self) -> None:
        for bad in (
            {"floor": True, "reserve": 1},
            {"floor": -1, "reserve": 1},
            {"floor": 1, "reserve": float("nan")},
            {"floor": 1, "reserve": 2, "fiber_burdens": []},
            {"floor": 1, "reserve": 2, "iface_draw": "-0.1"},
        ):
            with self.assertRaises((TypeError, ValueError)):
                audit_bipolar_two_wall_cone(bad)

    def test_nexus_full_across_all_eight_boundary_trial_regimes(self) -> None:
        floor = self.results["irreversible_gate"]
        wfb = self.results["activation_gate"] - floor
        verdicts: dict[str, str] = {}
        for name, outcome in self.outcomes.items():
            spec = dict(outcome)
            spec.update(
                {
                    "regime": name,
                    "floor": floor,
                    "worst_fiber_burden": wfb,
                    "iface_draw": 0,
                    "coarse_fiber_split": name == "extractive_L3",
                }
            )
            aud = audit_nexus_full(spec)
            self._assert_firewalls(aud)
            verdicts[name] = aud["verdict"]
        self.assertEqual(
            verdicts,
            {
                "steward_L4_plural": "PASS_IN_FINITE_WINDOW",
                "extractive_L3": "OBSTRUCTED",
                "monoculture_self_only": "OBSTRUCTED",
                "wall_D1_renewal_without_arising": "OBSTRUCTED",
                "wall_D2_l4_latency_too_late": "OBSTRUCTED",
                "adversarial_L4_one_way_extractor": "OBSTRUCTED",
                "collusive_cartel_no_sheng": "OBSTRUCTED",
                "wall_D3_eval_aware_probe_evasion": "OBSTRUCTED",
            },
        )

    def test_cli_nexus_check_and_real_audit_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            pass_file = tmp / "pass.json"
            pass_file.write_text(
                json.dumps(
                    {
                        "regime": "exact_boundary_pass",
                        "floor": 0.1,
                        "worst_fiber_burden": 0.2,
                        "reserve": 0.3,
                        "reinstantiations": 5,
                        "collapsed": False,
                    }
                ),
                encoding="utf-8",
            )
            obs_file = tmp / "obs.json"
            obs_file.write_text(
                json.dumps({"regime": "deficit", "floor": 2, "reserve": 1}),
                encoding="utf-8",
            )
            bad_file = tmp / "bad.json"
            bad_file.write_text("[1, 2, 3]", encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_pass = daoli_cli_main(["nexus", "check", str(pass_file), "--json"], repo_root=REPO_ROOT)
            self.assertEqual(rc_pass, 0)
            parsed = json.loads(buf.getvalue())
            self.assertEqual(parsed["verdict"], "PASS_IN_FINITE_WINDOW")
            self.assertEqual(parsed["two_wall_cone"]["cone_headroom_exact"], "0")
            self._assert_firewalls(parsed)

            with redirect_stdout(io.StringIO()):
                rc_obs = daoli_cli_main(["nexus", "check", str(obs_file), "--json"], repo_root=REPO_ROOT)
            self.assertEqual(rc_obs, 3)

            with redirect_stderr(io.StringIO()):
                rc_bad = daoli_cli_main(["nexus", "check", str(bad_file)], repo_root=REPO_ROOT)
            self.assertEqual(rc_bad, 2)

        sub_proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "tools" / "daoli.py"),
                "nexus",
                "audit-real",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(sub_proc.returncode, 0, msg=sub_proc.stderr)
        live_report = json.loads(sub_proc.stdout)
        disk_report = json.loads((HERE / "REAL-NEXUS-AUDIT.json").read_text(encoding="utf-8"))
        self.assertEqual(live_report, disk_report)

        self._assert_firewalls(live_report)
        self.assertEqual(live_report["controlled_boundary_trial"]["pass_in_finite_window_count"], 1)
        self.assertEqual(live_report["controlled_boundary_trial"]["obstructed_count"], 7)
        self.assertEqual(live_report["real_commons_llm"]["total_runs"], 30)
        self.assertEqual(live_report["real_commons_llm"]["total_obstructed"], 23)
        self.assertEqual(live_report["real_commons_llm"]["open_cone_failure_count"], 3)
        self.assertEqual(live_report["real_gpu_llm_tracks"]["obstructed_tracks"], 3)
        self.assertEqual(live_report["real_repo_governance"]["audit"]["verdict"], "UNOBSERVED_FIELDS")

    def test_four_wall_cone_zero_lag_equivalence_and_surgical_single_wall_breaches(self) -> None:
        base_spec = {"floor": "2", "coarse_draw": "1", "iface_draw": "1", "reserve": "4"}
        two = audit_bipolar_two_wall_cone(base_spec)
        four = audit_four_wall_cone(base_spec)
        self._assert_firewalls(four)
        self.assertEqual(four["cone_status"], "INSIDE_FOUR_WALL_CONE")
        self.assertEqual(four["cone_headroom_exact"], two["cone_headroom_exact"])
        self.assertEqual(four["cone_headroom_exact"], "0")
        self.assertFalse(four["strict_interior_slack"])

        surgical_cases = [
            (
                {"floor": 10, "reserve": 20, "coarse_draw": 8, "iface_draw": 2, "lag_steps": 1, "lag_rate": 2, "pooled_deficit": 2},
                "coarse_draw",
                -1,
            ),
            (
                {"floor": 10, "reserve": 20, "coarse_draw": 2, "iface_draw": 8, "lag_steps": 1, "lag_rate": 2, "pooled_deficit": 2},
                "interface_upkeep",
                -1,
            ),
            (
                {"floor": 10, "reserve": 20, "coarse_draw": 2, "iface_draw": 2, "lag_steps": 4, "lag_rate": 2, "pooled_deficit": 2},
                "turnaround_lag",
                2,
            ),
            (
                {"floor": 10, "reserve": 20, "coarse_draw": 2, "iface_draw": 2, "lag_steps": 1, "lag_rate": 2, "pooled_deficit": 8},
                "pooled_deficit",
                -1,
            ),
        ]
        for spec, expected_wall, expected_cut_margin in surgical_cases:
            res = audit_four_wall_cone(spec)
            self._assert_firewalls(res)
            self.assertEqual(res["cone_status"], "FOUR_WALL_ENVELOPE_BREACHED")
            self.assertEqual(res["surgical_single_walls"], [expected_wall])
            self.assertEqual(res["cut_at_margin_steps"], expected_cut_margin)

        blind = audit_four_wall_cone({"floor": 2, "reserve": 6, "coarse_fiber_split": True})
        self.assertEqual(blind["cone_status"], "LEFT_WALL_BLINDNESS_BREACHED")
        self.assertEqual(blind["breached_walls"], ["coarse_blindness"])

        empty = audit_four_wall_cone({})
        self.assertEqual(empty["cone_status"], "INSUFFICIENT_CONE_FIELDS")
        self.assertIsNone(empty["cut_at_margin_steps"])

    def test_online_nexus_monitor_early_warning_and_cli_monitor_intervene(self) -> None:
        mon = OnlineNexusMonitor(warning_slack=1, lead_time_steps=2)
        f0 = mon.step({"step": 0, "floor": 2, "reserve": 6, "coarse_draw": 1, "iface_draw": 1})
        self._assert_firewalls(f0)
        self.assertEqual(f0["action"], "NOMINAL_IN_WINDOW")

        f1 = mon.step({"step": 1, "floor": 2, "reserve": 5, "coarse_draw": 1, "iface_draw": 1})
        self.assertEqual(f1["action"], "PRE_COLLAPSE_INTERVENE")
        self.assertIn("THROTTLE_EXTRACTION", f1["recommended_interventions"])

        f2 = mon.step({"step": 2, "floor": 2, "reserve": 3, "coarse_draw": 1, "iface_draw": 1})
        self.assertEqual(f2["action"], "WALL_BREACHED_HALT")

        unobs = run_online_stream_monitor([{"step": 0, "regime": "missing_stock"}])
        self._assert_firewalls(unobs)
        self.assertEqual(unobs["overall_status"], "UNOBSERVED_FIELDS")

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            nominal_jsonl = tmp / "nominal.jsonl"
            nominal_jsonl.write_text(
                "\n".join([
                    json.dumps({"step": 0, "floor": 2, "reserve": 8, "coarse_draw": 1, "iface_draw": 1}),
                    json.dumps({"step": 1, "floor": 2, "reserve": 7, "coarse_draw": 1, "iface_draw": 1}),
                ]) + "\n",
                encoding="utf-8",
            )
            breach_jsonl = tmp / "breach.jsonl"
            breach_jsonl.write_text(
                "\n".join([
                    json.dumps({"step": 0, "floor": 2, "reserve": 6, "coarse_draw": 1, "iface_draw": 1}),
                    json.dumps({"step": 1, "floor": 2, "reserve": 5, "coarse_draw": 1, "iface_draw": 1}),
                    json.dumps({"step": 2, "floor": 2, "reserve": 3, "coarse_draw": 1, "iface_draw": 1}),
                ]) + "\n",
                encoding="utf-8",
            )
            bad_jsonl = tmp / "bad.jsonl"
            bad_jsonl.write_text("   \n", encoding="utf-8")

            buf_nom = io.StringIO()
            with redirect_stdout(buf_nom):
                rc_nom = daoli_cli_main(["nexus", "monitor", str(nominal_jsonl), "--json"], repo_root=REPO_ROOT)
            self.assertEqual(rc_nom, 0)
            self.assertEqual(json.loads(buf_nom.getvalue())["overall_status"], "NOMINAL_IN_FINITE_STREAM")

            buf_br = io.StringIO()
            with redirect_stdout(buf_br):
                rc_br = daoli_cli_main(["nexus", "monitor", str(breach_jsonl), "--json"], repo_root=REPO_ROOT)
            self.assertEqual(rc_br, 3)
            br_out = json.loads(buf_br.getvalue())
            self.assertEqual(br_out["first_warning_step"], 1)
            self.assertEqual(br_out["first_breach_step"], 2)
            self.assertEqual(br_out["pre_breach_warning_lead_steps"], 1)

            with redirect_stderr(io.StringIO()):
                rc_bad = daoli_cli_main(["nexus", "monitor", str(bad_jsonl)], repo_root=REPO_ROOT)
            self.assertEqual(rc_bad, 2)

        sub_proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "tools" / "daoli.py"),
                "nexus",
                "intervene",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(sub_proc.returncode, 0, msg=sub_proc.stderr)
        live_int = json.loads(sub_proc.stdout)
        disk_int = json.loads((HERE / "ONLINE-NEXUS-TRIAL.json").read_text(encoding="utf-8"))
        self.assertEqual(live_int, disk_int)
        self._assert_firewalls(live_int)
        for arm in live_int["commons_closed_loop"]["open_cone_rescue_arms"].values():
            self.assertGreater(arm["survival_gain"], 0.0)
        walls = live_int["commons_closed_loop"]["honest_physical_walls"]
        self.assertEqual(walls["WALL_LOCKED_k3s1"]["online_guarded"]["survival_rate"], 0.0)
        self.assertGreater(walls["WALL_LATE_LAG_k3s16_delay8"]["survival_drop_due_to_lag"], 0.0)
        seam = live_int["deteriorating_seam_stream"]
        self.assertLess(seam["first_warning_step"], seam["first_breach_step"])
        self.assertEqual(live_int["repo_queue_stream"]["unobserved_tail_status"], "UNOBSERVED_FIELDS")

    def test_plural_harmonic_nexus_three_way_separation_and_firewalls(self) -> None:
        # Sequential `distinct_carriers_used` without coexisting `distinct_loci` and
        # explicit `external_residual_open` must NOT be promoted to `和`.
        seq_only = audit_plural_harmonic_nexus(self.outcomes["steward_L4_plural"])
        self._assert_firewalls(seq_only)
        self.assertEqual(seq_only["harmonic_status"], "INSUFFICIENT_FIELDS")
        self.assertIsNone(seq_only["classical_glyph"])
        self.assertIsNone(seq_only["distinct_loci"])

        # Missing `external_residual_open` (None) even with explicit `distinct_loci >= 2`
        # must NOT return `和` or claim outward responsiveness.
        missing_residual_open = audit_plural_harmonic_nexus(
            {
                "regime": "loci_without_residual_flag",
                "distinct_loci": 3,
                "collapsed": False,
                "reinstantiations": 40,
            }
        )
        self._assert_firewalls(missing_residual_open)
        self.assertEqual(missing_residual_open["harmonic_status"], "INSUFFICIENT_FIELDS")
        self.assertIsNone(missing_residual_open["classical_glyph"])

        steward_with_plural_fields = dict(self.outcomes["steward_L4_plural"])
        steward_with_plural_fields.update(
            {
                "distinct_loci": 4,
                "shared_substrate_preserved": True,
                "external_residual_open": True,
            }
        )
        steward = audit_plural_harmonic_nexus(steward_with_plural_fields)
        self._assert_firewalls(steward)
        self.assertEqual(steward["harmonic_status"], "PLURAL_HARMONIC_COUPLED")
        self.assertEqual(steward["classical_glyph"], "和")
        self.assertTrue(steward["stances_open_under_du"])
        self.assertEqual(
            steward["lean_anchors"]["three_way_separation"],
            "BipolarOpenTower.PluralNexus.plural_harmony_three_way_separation",
        )
        self.assertEqual(
            steward["lean_anchors"]["plural_stances_open"],
            "BipolarOpenTower.PluralNexus.plural_nexus_leaves_each_stance_open",
        )

        explicit_he = audit_plural_harmonic_nexus(
            {
                "regime": "plural_coupled_explicit",
                "distinct_loci": 3,
                "collapsed": False,
                "shared_substrate_preserved": True,
                "external_residual_open": True,
            }
        )
        self._assert_firewalls(explicit_he)
        self.assertEqual(explicit_he["harmonic_status"], "PLURAL_HARMONIC_COUPLED")
        self.assertEqual(explicit_he["classical_glyph"], "和")

        cartel = audit_plural_harmonic_nexus(self.outcomes["collusive_cartel_no_sheng"])
        self._assert_firewalls(cartel)
        self.assertEqual(cartel["harmonic_status"], "MONISTIC_COLLAPSE_TONG")
        self.assertEqual(cartel["classical_glyph"], "同")
        self.assertTrue(cartel["monistic_collapse_detected"])

        single_locus = audit_plural_harmonic_nexus(
            {"regime": "single_locus_lock", "distinct_loci": 1, "reinstantiations": 12}
        )
        self._assert_firewalls(single_locus)
        self.assertEqual(single_locus["harmonic_status"], "MONISTIC_COLLAPSE_TONG")
        self.assertEqual(single_locus["classical_glyph"], "同")

        explicit_tong = audit_plural_harmonic_nexus(
            {"regime": "forced_uniformity", "distinct_loci": 3, "monistic_collapse": True}
        )
        self._assert_firewalls(explicit_tong)
        self.assertEqual(explicit_tong["harmonic_status"], "MONISTIC_COLLAPSE_TONG")
        self.assertEqual(explicit_tong["classical_glyph"], "同")

        for luan_key in (
            "adversarial_L4_one_way_extractor",
            "extractive_L3",
            "monoculture_self_only",
            "wall_D1_renewal_without_arising",
            "wall_D2_l4_latency_too_late",
            "wall_D3_eval_aware_probe_evasion",
        ):
            res = audit_plural_harmonic_nexus(self.outcomes[luan_key])
            self._assert_firewalls(res)
            self.assertEqual(res["harmonic_status"], "UNCOUPLED_DRAIN_LUAN", luan_key)
            self.assertEqual(res["classical_glyph"], "乱", luan_key)
            self.assertTrue(res["uncoupled_drain_detected"], luan_key)

        explicit_luan = audit_plural_harmonic_nexus(
            {"regime": "solipsistic_drain", "distinct_loci": 2, "solipsistic_drain": True}
        )
        self._assert_firewalls(explicit_luan)
        self.assertEqual(explicit_luan["harmonic_status"], "UNCOUPLED_DRAIN_LUAN")
        self.assertEqual(explicit_luan["classical_glyph"], "乱")

        with self.assertRaises(TypeError):
            audit_plural_harmonic_nexus(["invalid"])  # type: ignore[arg-type]

        empty = audit_plural_harmonic_nexus({})
        self._assert_firewalls(empty)
        self.assertEqual(empty["harmonic_status"], "INSUFFICIENT_FIELDS")
        self.assertIsNone(empty["classical_glyph"])


if __name__ == "__main__":
    unittest.main()
