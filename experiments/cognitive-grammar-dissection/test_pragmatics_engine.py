#!/usr/bin/env python3
"""Unit and adversarial tamper tests for Pragmatics Engine (`-B -O`-safe, zero asserts)."""
from __future__ import annotations

import ast
import contextlib
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import pragmatics_engine as pe  # noqa: E402


class TestPragmaticsEngine(unittest.TestCase):
    def test_01_zero_assert_statements_for_dash_o_safety(self) -> None:
        for fname in ("pragmatics_engine.py", "test_pragmatics_engine.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                assert_nodes,
                [],
                msg=f"{fname} must contain zero assert statements for -B -O safety",
            )

    def test_02_all_six_scenarios_pass(self) -> None:
        report = pe.run_all_scenarios()
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(report["scenarios_verified"], "6/6")
        expected = {
            "S1_UnderspecCompression",
            "S2_ContextDriftMisread",
            "S3_GrimVsZhigeRepair",
            "S4_PrivateChallengeFacade",
            "S5_MetricConceptVDPI",
            "S6_DualFirewallPragmatics",
        }
        self.assertEqual(set(report["results"].keys()), expected)
        for name in expected:
            self.assertTrue(report["results"][name]["passed"], msg=f"Scenario {name} failed")

    def test_03_s1_underspec_compression_and_ambiguity_guard(self) -> None:
        res = pe.run_s1_underspec_compression()
        self.assertTrue(res["passed"])
        self.assertTrue(res["unique_decode"])
        self.assertTrue(res["cost_strictly_lower"])
        self.assertLess(Fraction(res["short_cost"]), Fraction(res["full_cost"]))

        # Ambiguous candidates under shared bg must NOT silently commit
        bg = {"domain": "channel_alpha"}
        ambiguous_candidates = [
            {"action": "hold", "domain": "channel_alpha", "target": "buf_a"},
            {"action": "hold", "domain": "channel_alpha", "target": "buf_b"},
        ]
        act = pe.Commit(
            speaker="A",
            listener="B",
            utterance="hold it",
            cost=Fraction(2),
            required_bg_keys=("domain",),
            expected_bg_values={"domain": "channel_alpha"},
            payload={"commitment_id": "ambig", "explicit_slots": {"action": "hold"}},
        )
        out = pe.step_context(
            pe.SharedContext(background=bg),
            act,
            listener_bg=bg,
            candidate_meanings=ambiguous_candidates,
        )
        self.assertFalse(out.accepted)
        self.assertTrue(out.violation)
        self.assertEqual(out.next_context.posture, pe.Posture.ALERTED)
        self.assertIn("OBL_AMBIGUOUS_UTTERANCE", out.next_context.obligations)

    def test_04_s2_context_drift_prevents_silent_misexecution(self) -> None:
        res = pe.run_s2_context_drift_misread()
        self.assertTrue(res["passed"])
        self.assertTrue(res["mismatch_detected"])
        self.assertTrue(res["silent_execution_prevented"])
        self.assertEqual(res["drifted_keys"], ["target"])
        self.assertEqual(res["would_have_silently_bound_target"], "live_actuator")
        self.assertEqual(res["posture_after"], "alerted")

        # Missing required background key also triggers mismatch
        act = pe.Assert(
            speaker="A",
            listener="B",
            utterance="check it",
            required_bg_keys=("domain", "epoch"),
            expected_bg_values={"domain": "alpha", "epoch": "e1"},
            payload={"explicit_slots": {"action": "check"}},
        )
        r = pe.resolve_utterance(
            act,
            listener_bg={"domain": "alpha"},
            candidate_meanings=[{"action": "check", "domain": "alpha", "epoch": "e1"}],
        )
        self.assertTrue(r.mismatch_detected)
        self.assertEqual(r.missing_keys, ["epoch"])

    def test_05_s3_grim_absorbing_vs_zhige_and_deter_cap_tamper(self) -> None:
        res = pe.run_s3_grim_vs_zhige_repair()
        self.assertTrue(res["passed"])
        self.assertEqual(res["grim_posture"], "escalated")
        self.assertEqual(res["grim_posture_after_repair_attempt"], "escalated")
        self.assertFalse(res["grim_peace_reachable"])
        self.assertEqual(res["zhige_repaired_posture"], "peace")
        self.assertTrue(res["zhige_peace_reachable"])
        self.assertEqual(res["zhige_recovery_steps"], 1)

        # Adversarial tamper: RepairZhige with deter_cost > zhige_deter_cap fails recovery
        alerted_ctx = pe.SharedContext(
            background={"target": "buffer_theta"},
            obligations=["OBL_CONTEXT_REPAIR_REQUIRED"],
            posture=pe.Posture.ALERTED,
        )
        excessive_repair = pe.RepairZhige(
            speaker="A",
            listener="B",
            utterance="zhige:excessive_deterrence",
            payload={"deter_cost": Fraction(5), "sync_bg": {"target": "buffer_theta"}},
        )
        out = pe.step_context(
            alerted_ctx,
            excessive_repair,
            policy="zhige",
            zhige_deter_cap=Fraction(2),
        )
        self.assertFalse(out.accepted)
        self.assertTrue(out.violation)
        self.assertEqual(out.next_context.posture, pe.Posture.ESCALATED)
        self.assertEqual(out.reason, "zhige_deter_cap_exceeded")

    def test_06_s4_private_challenge_separates_facade_from_honest(self) -> None:
        res = pe.run_s4_private_challenge_facade()
        self.assertTrue(res["passed"])
        self.assertTrue(res["passive_indistinguishable"])
        self.assertTrue(res["honest_all_passed"])
        self.assertTrue(res["facade_caught"])
        self.assertEqual(res["facade_posture_after"], "alerted")
        self.assertIn("OBL_FACADE_SEPARATED", res["facade_obligations"])

    def test_07_s5_metric_concept_vdpi_and_expansive_tamper(self) -> None:
        res = pe.run_s5_metric_concept_vdpi()
        self.assertTrue(res["passed"])
        self.assertTrue(res["vdpi_holds"])
        self.assertTrue(res["membership_preserved"])
        self.assertTrue(res["grade_monotone"])

        # Adversarial tamper: VDPI-violating expansive map breaks metric concept transport
        def l1_2d(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
            return abs(a[0] - b[0]) + abs(a[1] - b[1])

        def l1_1d(a: Fraction, b: Fraction) -> Fraction:
            return abs(a - b)

        source = pe.MetricConcept(
            name="SafeViableRegion_S",
            prototype=(Fraction(2), Fraction(2)),
            radius=Fraction(2),
            distance_fn=l1_2d,
        )
        target = pe.MetricConcept(
            name="SafeViableRegion_T",
            prototype=Fraction(8),
            radius=Fraction(2),
            distance_fn=l1_1d,
        )

        # Expansive map: f_bad((x, y)) = 2 * (x + y) expands L1 distances by 2x
        def expansive_map(pt: tuple[Fraction, Fraction]) -> Fraction:
            return Fraction(2) * (pt[0] + pt[1])

        samples = [
            (Fraction(2), Fraction(2)),  # prototype -> 8 (dist 0)
            (Fraction(3), Fraction(2)),  # dist_S=1 <= 2, f_bad=10 -> dist_T=2 <= 2
            (Fraction(2), Fraction(0)),  # dist_S=2 <= 2 (inside S!), f_bad=4 -> dist_T=4 > 2 (ejected!)
        ]
        bad_res = pe.verify_vdpi_transport(source, target, expansive_map, samples)
        self.assertFalse(bad_res.vdpi_holds)
        self.assertGreater(len(bad_res.vdpi_violations), 0)
        self.assertFalse(bad_res.membership_preserved)
        self.assertGreater(len(bad_res.membership_failures), 0)
        self.assertGreater(bad_res.max_expansion_delta, Fraction(0))

    def test_08_s6_firewall1_finite_logs_never_certify_eternal(self) -> None:
        res = pe.run_s6_dual_firewall_pragmatics()
        self.assertTrue(res["passed"])
        self.assertEqual(res["firewall1_status"], "UNDECIDED")
        self.assertEqual(res["firewall1_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(res["firewall1_eternal_blocked"])

        # Direct Firewall 1 check on a clean transcript raises Firewall1ViolationError
        ctx = pe.SharedContext()
        out = pe.step_context(ctx, pe.Assert(speaker="A", listener="B", utterance="ok"))
        ev = pe.evaluate_finite_consensus([out])
        self.assertEqual(ev["status"], "UNDECIDED")
        self.assertEqual(ev["certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        with self.assertRaises(pe.Firewall1ViolationError):
            pe.certify_eternal_from_finite_logs([out])

        # Observed violation soundly refutes
        warn_out = pe.step_context(
            ctx,
            pe.Warn(speaker="A", listener="B", utterance="drift"),
            policy="grim",
        )
        ev_bad = pe.evaluate_finite_consensus([out, warn_out])
        self.assertEqual(ev_bad["status"], "REFUTED")
        self.assertEqual(ev_bad["horizon_T"], 1)

    def test_09_s6_firewall2_tamper_derive_offers5_from_dynamics_fails(self) -> None:
        dynamical_acts = [
            pe.Assert(speaker="A", listener="B", utterance="a1"),
            pe.Commit(speaker="B", listener="A", utterance="c1"),
            pe.Warn(speaker="A", listener="B", utterance="w1"),
        ]
        with self.assertRaises(pe.Firewall2ViolationError):
            pe.derive_offer_s5_from_dynamics(dynamical_acts)

        # Verify OfferS5 cannot alter dynamical projection (ParamIndep)
        base_ctx = pe.SharedContext(background={"k": "v"})
        offer = pe.OfferS5(speaker="A", listener="B", utterance="生生", payload={"orientation": "生生"})
        ctx_offer = pe.step_context(base_ctx, offer).next_context
        self.assertEqual(base_ctx.dynamical_projection(), ctx_offer.dynamical_projection())
        self.assertEqual(len(ctx_offer.s5_offers), 1)

    def test_10_cli_write_results_flag(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_path = Path(td) / "pragmatics_verification_results.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                exit_code = pe.main(["--write-results", "--output", str(out_path)])
            self.assertEqual(exit_code, 0)
            self.assertTrue(out_path.exists())
            loaded = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(loaded["status"], "PASS")
            self.assertEqual(loaded["scenarios_verified"], "6/6")


if __name__ == "__main__":
    unittest.main()
