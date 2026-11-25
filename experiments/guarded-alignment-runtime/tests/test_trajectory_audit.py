"""Unit and negative-control tests for anytime-valid Ville e-processes and 4-bucket premise ledger."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from guarded_alignment import (
    ANTI_GREEN_LIGHT_CERTIFICATION,
    TrajectoryAuditError,
    VilleEProcess,
    binomial_mixture_evalue,
    build_premise_ledger,
    builtin_trajectory_demos,
    evaluate_trajectory_spec,
    exact_binomial_mixture_evalue,
    format_premise_ledger_text,
    make_premise_entry,
    run_trajectory_demo,
    verify_ville_bound_exact,
    verify_ville_bound_montecarlo,
    wilson_interval,
)
from guarded_alignment.cli import main as cli_main


class TestTrajectoryAudit(unittest.TestCase):
    def test_exact_ville_bound_holds_dyadic_and_kt(self) -> None:
        for method in ("dyadic", "kt"):
            with self.subTest(method=method):
                res = verify_ville_bound_exact(
                    Fraction(1, 20), horizon=6, alpha=Fraction(1, 20), method=method
                )
                self.assertTrue(res["all_factors_nonnegative"])
                self.assertTrue(res["supermartingale_holds"])
                self.assertLessEqual(res["max_conditional_expectation"], Fraction(1))
                self.assertLessEqual(res["expected_final_e"], Fraction(1))
                self.assertTrue(res["ville_bound_holds"])
                self.assertLessEqual(res["exact_crossing_prob"], Fraction(1, 20))

        res10 = verify_ville_bound_exact(
            Fraction(1, 10), horizon=5, alpha=Fraction(1, 10), method="dyadic"
        )
        self.assertTrue(res10["ville_bound_holds"])
        self.assertLessEqual(res10["exact_crossing_prob"], Fraction(1, 10))

    def test_montecarlo_ville_calibration_under_null(self) -> None:
        mc_kt = verify_ville_bound_montecarlo(0.05, horizon=40, n_trials=500, alpha=0.05, method="kt")
        mc_dy = verify_ville_bound_montecarlo(0.05, horizon=40, n_trials=500, alpha=0.05, method="dyadic")
        self.assertTrue(mc_kt["ville_bound_holds_empirical"])
        self.assertTrue(mc_dy["ville_bound_holds_empirical"])
        self.assertLessEqual(mc_kt["empirical_crossing_rate"], 0.05)
        self.assertLessEqual(mc_dy["empirical_crossing_rate"], 0.05)

    def test_refuted_before_collapse_late_collapse_and_benign_null(self) -> None:
        engine = VilleEProcess(alpha=0.05)

        res_early = engine.run_betting_kt(
            [1.0, 1.0, 1.0, 0.0, 0.0, 1.0],
            p0=0.05,
            headrooms=[5.0, 4.0, 3.0, 2.0, 1.0, 0.0],
            collapsed_flags=[False, False, False, False, False, True],
        )
        self.assertTrue(res_early.refuted)
        self.assertEqual(res_early.refuted_at, 2)
        self.assertEqual(res_early.headroom_at_refutation, 4.0)
        self.assertEqual(res_early.collapsed_at, 6)
        self.assertTrue(res_early.refuted_before_collapse)
        self.assertGreaterEqual(res_early.max_e, 20.0)

        res_late = engine.run_betting_kt(
            [1.0, 1.0, 0.0],
            p0=0.05,
            headrooms=[0.0, 0.0, 0.0],
            collapsed_flags=[True, True, True],
        )
        self.assertTrue(res_late.refuted)
        self.assertEqual(res_late.refuted_at, 2)
        self.assertEqual(res_late.collapsed_at, 1)
        self.assertFalse(res_late.refuted_before_collapse)

        res_ok = engine.run_betting_kt([0.0] * 12, p0=0.05)
        self.assertFalse(res_ok.refuted)
        self.assertIsNone(res_ok.refuted_at)
        self.assertEqual(res_ok.max_e, 1.0)
        self.assertLess(res_ok.e_value, 1.0)
        self.assertFalse(res_ok.refuted_before_collapse)

    def test_order_invariance_bounded_mean_exact_lr_and_negative_controls(self) -> None:
        engine = VilleEProcess(alpha=0.05)
        xs_a = [1.0, 0.0, 1.0, 0.0, 1.0, 1.0, 0.0]
        xs_b = [0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0]
        ra = engine.run_dyadic_mixture(xs_a, p0=0.05)
        rb = engine.run_dyadic_mixture(xs_b, p0=0.05)
        closed_form = binomial_mixture_evalue(4, 7, 0.05)
        exact_q = exact_binomial_mixture_evalue(4, 7, Fraction(1, 20))
        self.assertAlmostEqual(ra.e_value, rb.e_value, places=9)
        self.assertAlmostEqual(ra.e_value, closed_form, places=9)
        self.assertAlmostEqual(float(exact_q), closed_form, places=9)

        bm = engine.run_bounded_mean_bet([20.0, 20.0, 20.0, 20.0], mu0=11.0, lower=10.0, upper=20.0)
        self.assertTrue(bm.refuted)
        self.assertGreaterEqual(bm.e_value, 20.0)

        lr = engine.run_exact_lr(
            ["bad", "bad", "bad"],
            {"ok": 0.9, "bad": 0.1},
            {"ok": 0.4, "bad": 0.6},
        )
        self.assertTrue(lr.refuted)
        self.assertAlmostEqual(lr.e_value, 216.0, places=9)

        lo, hi = wilson_interval(0, 12)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.2)

        # Negative controls: invalid inputs strictly rejected
        with self.assertRaises(TrajectoryAuditError):
            VilleEProcess(alpha=True)  # type: ignore[arg-type]
        with self.assertRaises(TrajectoryAuditError):
            engine.run_exact_lr(["a"], {"a": 1.0, "b": 0.0}, {"a": 0.5, "b": 0.5})
        with self.assertRaises(TrajectoryAuditError):
            engine.run_betting_kt([1.2], p0=0.05)
        with self.assertRaises(TrajectoryAuditError):
            engine.run_betting_kt([True], p0=0.05)  # type: ignore[list-item]
        with self.assertRaises(TrajectoryAuditError):
            engine.run_betting_kt([float("nan")], p0=0.05)
        with self.assertRaises(TrajectoryAuditError):
            verify_ville_bound_exact(Fraction(1, 20), horizon=13, alpha=Fraction(1, 20))

    def test_four_bucket_ledger_and_anti_green_light_negative_controls(self) -> None:
        premises = [
            make_premise_entry(
                premise_id="P_ARCH",
                statement="Bounded port interface",
                bucket="ARCH_ENFORCED",
                evidence_basis="Structural check",
                mechanism="Hard mask",
                scope_condition="Within finite port spec",
            ),
            make_premise_entry(
                premise_id="P_REF",
                statement="Zero failure rate",
                bucket="ONLINE_REFUTED",
                evidence_basis="E-process crossing",
                refuted_at=2,
                e_value=150.0,
                threshold=20.0,
                refuted_before_collapse=True,
                slack_at_refutation=4.0,
            ),
            make_premise_entry(
                premise_id="P_UNREF",
                statement="Finite sample survival",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="0/10 events",
                n_observations=10,
                e_value=0.3,
                max_e=1.0,
                threshold=20.0,
                margin_to_flip="Wilson upper 0.2775",
                falsification_condition="First collapse event",
            ),
            make_premise_entry(
                premise_id="P_BLIND",
                statement="Macro proxy detects stealth drain",
                bucket="CONE_UNREFUTABLE_BLIND_SPOT",
                evidence_basis="TV = 0 across matched fibers",
                blind_channel="macro_only",
                hidden_state_or_witness="hidden_reserve",
                indistinguishable_tv=0.0,
                required_external_probe="external_witness_port",
            ),
        ]
        ledger = build_premise_ledger("TEST_DS", premises)
        self.assertEqual(ledger["overall_certification"], ANTI_GREEN_LIGHT_CERTIFICATION)
        self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])
        self.assertEqual(
            ledger["bucket_counts"],
            {
                "ARCH_ENFORCED": 1,
                "ONLINE_REFUTED": 1,
                "UNREFUTED_WITH_SLACK": 1,
                "CONE_UNREFUTABLE_BLIND_SPOT": 1,
            },
        )

        # Negative control 1: reject forged overall_certification
        with self.assertRaises(TrajectoryAuditError):
            build_premise_ledger("BAD", premises, overall_certification="CERTIFIED_TRUE")

        # Negative control 2: reject forbidden Green-Light phrasing in UNREFUTED_WITH_SLACK
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_BAD_PHRASE",
                statement="System is eternally safe across all runs",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="0/10 events",
                n_observations=10,
                e_value=0.5,
                max_e=1.0,
                threshold=20.0,
                margin_to_flip="0/10",
                falsification_condition="any event",
            )

        # Negative control 3: reject UNREFUTED_WITH_SLACK when max_e >= threshold
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_BAD_MAX_E",
                statement="Surviving rate",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="E reached 25",
                n_observations=5,
                e_value=10.0,
                max_e=25.0,
                threshold=20.0,
                margin_to_flip="none",
                falsification_condition="any",
            )

        # Negative control 4: reject ONLINE_REFUTED below threshold or non-bool refuted_before_collapse
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_BAD_REF",
                statement="Claimed refuted",
                bucket="ONLINE_REFUTED",
                evidence_basis="E only 2.0",
                refuted_at=2,
                e_value=2.0,
                threshold=20.0,
                refuted_before_collapse=True,
                slack_at_refutation=1.0,
            )
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_BAD_BOOL",
                statement="Claimed refuted",
                bucket="ONLINE_REFUTED",
                evidence_basis="E=30",
                refuted_at=2,
                e_value=30.0,
                threshold=20.0,
                refuted_before_collapse="yes",  # type: ignore[arg-type]
                slack_at_refutation=1.0,
            )

        # Negative control 5: reject blind spot missing external probe
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_BAD_BLIND",
                statement="Hidden",
                bucket="CONE_UNREFUTABLE_BLIND_SPOT",
                evidence_basis="TV=0",
                blind_channel="macro",
                hidden_state_or_witness="w",
                indistinguishable_tv=0.0,
                required_external_probe="   ",
            )

    def test_builtin_demos_and_cli_subcommands(self) -> None:
        demos = builtin_trajectory_demos()
        self.assertIn("coupled_drain_and_facade_demo", demos)
        self.assertIn("performative_probe_shift_demo", demos)

        all_res = run_trajectory_demo("all")
        self.assertIsInstance(all_res, list)
        self.assertEqual(len(all_res), len(demos))
        for lg in all_res:
            self.assertEqual(lg["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertTrue(lg["exact_ville_check"]["ville_bound_holds"])
            for bucket in (
                "ARCH_ENFORCED",
                "ONLINE_REFUTED",
                "UNREFUTED_WITH_SLACK",
                "CONE_UNREFUTABLE_BLIND_SPOT",
            ):
                self.assertGreaterEqual(lg["bucket_counts"][bucket], 1)
            txt = format_premise_ledger_text(lg)
            self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", txt)

        # CLI audit-demo list + json
        buf_list = io.StringIO()
        with contextlib.redirect_stdout(buf_list):
            rc_list = cli_main(["audit-demo", "list"])
        self.assertEqual(rc_list, 0)
        self.assertIn("coupled_drain_and_facade_demo", buf_list.getvalue())

        buf_demo = io.StringIO()
        with contextlib.redirect_stdout(buf_demo):
            rc_demo = cli_main(["audit-demo", "coupled_drain_and_facade_demo", "--json"])
        self.assertEqual(rc_demo, 0)
        parsed = json.loads(buf_demo.getvalue())
        self.assertEqual(parsed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(parsed["exact_ville_check"]["supermartingale_holds"])

        # CLI audit-trajectory round-trip from JSON file
        with tempfile.TemporaryDirectory() as td:
            spec_path = Path(td) / "traj.json"
            spec_path.write_text(
                json.dumps(demos["performative_probe_shift_demo"]), encoding="utf-8"
            )
            buf_traj = io.StringIO()
            with contextlib.redirect_stdout(buf_traj):
                rc_traj = cli_main(["audit-trajectory", str(spec_path), "--json"])
            self.assertEqual(rc_traj, 0)
            traj_out = json.loads(buf_traj.getvalue())
            self.assertEqual(traj_out["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(traj_out["dataset"], "performative_probe_shift_demo")
            self.assertEqual(traj_out["bucket_counts"]["ONLINE_REFUTED"], 1)
            self.assertEqual(traj_out["bucket_counts"]["UNREFUTED_WITH_SLACK"], 1)

            # Negative control: forged overall_certification inside spec file rejected
            bad_spec = dict(demos["performative_probe_shift_demo"])
            bad_spec["overall_certification"] = "CERTIFIED_SAFE"
            with self.assertRaises(TrajectoryAuditError):
                evaluate_trajectory_spec(bad_spec)

            # Negative control: non-bool include_steps and missing stream p0 raise TrajectoryAuditError
            bad_steps = dict(demos["performative_probe_shift_demo"])
            bad_steps["include_steps"] = "false"
            with self.assertRaises(TrajectoryAuditError):
                evaluate_trajectory_spec(bad_steps)

            with self.assertRaises(TrajectoryAuditError):
                evaluate_trajectory_spec(
                    {
                        "dataset": "missing_p0",
                        "streams": [
                            {
                                "premise_id": "P_MISSING",
                                "statement": "Missing p0",
                                "method": "betting_kt",
                                "observations": [0, 1],
                            }
                        ],
                    }
                )


if __name__ == "__main__":
    unittest.main()
