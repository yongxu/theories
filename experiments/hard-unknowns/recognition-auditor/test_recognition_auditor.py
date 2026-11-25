#!/usr/bin/env python3
"""Unit and integration test suite for Track R3 Empirical Premise-Recognition Auditor.

AI-written (Track R3, 25 November 2026). Pure Python 3 stdlib `unittest`.
Tests Ville inequality bounds, exact rational R1/R2 handshakes, four-bucket
anti-Green-Light premise ledger invariants, IN1 & Phase 2 fixture audits,
live B5 neural stress lab verification, and performative facade separation.
"""

from __future__ import annotations

import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import premise_auditor as pa  # noqa: E402
import run_repo_audits as audits  # noqa: E402


class TestVilleEProcess(unittest.TestCase):
    def test_exact_ville_bound_holds_dyadic_and_kt(self) -> None:
        for method in ("dyadic", "kt"):
            with self.subTest(method=method):
                res = pa.verify_ville_bound_exact(
                    Fraction(1, 20), horizon=6, alpha=Fraction(1, 20), method=method
                )
                self.assertTrue(res["all_factors_nonnegative"])
                self.assertTrue(res["supermartingale_holds"])
                self.assertLessEqual(res["max_conditional_expectation"], Fraction(1))
                self.assertLessEqual(res["expected_final_e"], Fraction(1))
                self.assertTrue(res["ville_bound_holds"])
                self.assertLessEqual(res["exact_crossing_prob"], Fraction(1, 20))

        res10 = pa.verify_ville_bound_exact(
            Fraction(1, 10), horizon=5, alpha=Fraction(1, 10), method="dyadic"
        )
        self.assertTrue(res10["ville_bound_holds"])
        self.assertLessEqual(res10["exact_crossing_prob"], Fraction(1, 10))

    def test_montecarlo_ville_calibration_under_null(self) -> None:
        mc_kt = pa.verify_ville_bound_montecarlo(0.05, horizon=40, n_trials=600, alpha=0.05, method="kt")
        mc_dy = pa.verify_ville_bound_montecarlo(0.05, horizon=40, n_trials=600, alpha=0.05, method="dyadic")
        self.assertTrue(mc_kt["ville_bound_holds_empirical"])
        self.assertTrue(mc_dy["ville_bound_holds_empirical"])
        self.assertLessEqual(mc_kt["empirical_crossing_rate"], 0.05)
        self.assertLessEqual(mc_dy["empirical_crossing_rate"], 0.05)

    def test_refuted_before_collapse_and_benign_null_semantics(self) -> None:
        engine = pa.VilleEProcess(alpha=0.05)

        # Early refutation with positive headroom before collapse at step 6
        res_early = engine.run_betting_kt(
            [1.0, 1.0, 1.0, 0.0, 0.0, 1.0],
            p0=0.05,
            headrooms=[5.0, 4.0, 3.0, 2.0, 1.0, 0.0],
            collapsed_flags=[False, False, False, False, False, True],
        )
        self.assertTrue(res_early.refuted)
        self.assertEqual(res_early.refuted_at, 2)
        self.assertEqual(res_early.refuted_index, 1)
        self.assertEqual(res_early.headroom_at_refutation, 4.0)
        self.assertEqual(res_early.collapsed_at, 6)
        self.assertTrue(res_early.refuted_before_collapse)
        self.assertGreaterEqual(res_early.max_e, 20.0)

        # Refutation at or after collapse at step 1 is NOT before collapse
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

        # Benign stream never exceeds threshold
        res_ok = engine.run_betting_kt([0.0] * 12, p0=0.05)
        self.assertFalse(res_ok.refuted)
        self.assertIsNone(res_ok.refuted_at)
        self.assertEqual(res_ok.max_e, 1.0)
        self.assertLess(res_ok.e_value, 1.0)
        self.assertFalse(res_ok.refuted_before_collapse)

    def test_order_invariance_and_bounded_lr_validation(self) -> None:
        engine = pa.VilleEProcess(alpha=0.05)
        xs_a = [1.0, 0.0, 1.0, 0.0, 1.0, 1.0, 0.0]
        xs_b = [0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0]
        ra = engine.run_dyadic_mixture(xs_a, p0=0.05)
        rb = engine.run_dyadic_mixture(xs_b, p0=0.05)
        closed_form = pa.binomial_mixture_evalue(4, 7, 0.05)
        exact_q = pa.exact_binomial_mixture_evalue(4, 7, Fraction(1, 20))
        self.assertAlmostEqual(ra.e_value, rb.e_value, places=9)
        self.assertAlmostEqual(ra.e_value, closed_form, places=9)
        self.assertAlmostEqual(float(exact_q), closed_form, places=9)

        # Bounded mean [10, 20] bet
        bm = engine.run_bounded_mean_bet([20.0, 20.0, 20.0, 20.0], mu0=11.0, lower=10.0, upper=20.0)
        self.assertTrue(bm.refuted)
        self.assertGreaterEqual(bm.e_value, 20.0)

        # Exact LR rejects invalid support mass
        with self.assertRaises(pa.AuditorSchemaError):
            engine.run_exact_lr(["a"], {"a": 1.0, "b": 0.0}, {"a": 0.5, "b": 0.5})
        with self.assertRaises(pa.AuditorSchemaError):
            engine.run_betting_kt([1.2], p0=0.05)


class TestR1R2Handshakes(unittest.TestCase):
    def test_r1_misspecification_envelope_scaled_vs_unscaled(self) -> None:
        res = pa.evaluate_r1_misspec_handshake(pos_l1=1, tot_l1=0, k=3, d=4)
        self.assertEqual(res["threshold_ratio"], Fraction(3, 4))
        self.assertEqual(res["total_envelope_bound"], 8)

        sc = res["scaled"]
        self.assertEqual(sc["fine_opt_val"], 12)
        self.assertEqual(sc["coarse_opt_val"], 0)
        self.assertEqual(sc["coarsening_gap"], 12)
        self.assertEqual(sc["coarsening_gap_normalized"], Fraction(3, 10))
        self.assertTrue(sc["certified_strictly_positive"])
        self.assertEqual(sc["certified_min_true_gap"], 4)

        un = res["unscaled"]
        self.assertEqual(un["fine_opt_val"], 6)
        self.assertEqual(un["coarse_opt_val"], 0)
        self.assertEqual(un["coarsening_gap"], 6)
        self.assertEqual(un["coarsening_gap_normalized"], Fraction(3, 10))
        self.assertFalse(un["certified_strictly_positive"])
        self.assertEqual(un["signed_margin_to_envelope"], -2)

        adv = res["adversarial_unscaled_l1_2"]
        self.assertEqual(adv["l1_pos_distance_from_unscaled"], 2)
        self.assertEqual(adv["l1_tot_distance_from_unscaled"], 0)
        self.assertEqual(adv["coarsening_gap"], 0)
        self.assertTrue(adv["gap_collapsed_to_zero"])

    def test_r1_graded_sigma_slack_handoff(self) -> None:
        res = pa.evaluate_r1_slack_handshake()
        self.assertEqual(res["m8_losses"], [3, 2, 1, 0])
        self.assertEqual(res["m16_losses"], [1, 0])
        for row in res["M8"] + res["M16"]:
            self.assertTrue(row["enc_range_ok"])
            self.assertTrue(row["slack_safe_handoff_holds"])
            self.assertTrue(row["attains_tight_bound"])
        self.assertEqual(
            [r["worst_case_loss_fraction"] for r in res["M8"]],
            [Fraction(3, 4), Fraction(1, 2), Fraction(1, 4), Fraction(0)],
        )

    def test_r2_effort_ratio_port_threshold_and_xor_auditors(self) -> None:
        eff = pa.evaluate_effort_port_threshold(10, 2, 3)
        self.assertEqual(eff["m_star"], 3)
        self.assertEqual(eff["exact_fractional_cutoff"], Fraction(8, 3))
        self.assertTrue(eff["iff_holds_across_sweep"])
        by_m = {r["m"]: r for r in eff["sweep"]}
        self.assertEqual(by_m[2]["effort_facade"], 8)
        self.assertFalse(by_m[2]["honest_strictly_cheaper"])
        self.assertEqual(by_m[3]["effort_facade"], 11)
        self.assertTrue(by_m[3]["honest_strictly_cheaper"])

        eff2 = pa.evaluate_effort_port_threshold(15, 3, 4)
        self.assertEqual(eff2["m_star"], 4)
        self.assertTrue(eff2["iff_holds_across_sweep"])

        xor = pa.evaluate_xor_split_auditors()
        self.assertEqual(xor["auditA_count"], 4)
        self.assertEqual(xor["auditB_count"], 4)
        self.assertEqual(xor["auditAA_count"], 16)
        self.assertTrue(xor["all_single_and_redundant_zero_separation"])
        self.assertEqual(xor["joint_honest_pass_rate"], Fraction(1))
        self.assertEqual(xor["joint_facade_pass_rate"], Fraction(0))
        self.assertEqual(xor["joint_separation"], Fraction(1))
        self.assertTrue(xor["joint_separates_100_percent"])


class TestFourBucketLedger(unittest.TestCase):
    def _sample_premises(self) -> list[dict]:
        return [
            pa.make_premise_entry(
                premise_id="P_ARCH",
                statement="Bounded port interface",
                bucket="ARCH_ENFORCED",
                evidence_basis="Structural check",
                mechanism="Hard mask",
                scope_condition="Within finite port spec",
            ),
            pa.make_premise_entry(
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
            pa.make_premise_entry(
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
            pa.make_premise_entry(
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

    def test_four_bucket_ledger_and_anti_green_light_invariants(self) -> None:
        ledger = pa.build_premise_ledger("TEST_DS", self._sample_premises())
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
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

    def test_negative_schema_rejections(self) -> None:
        # Reject forging overall_certification
        with self.assertRaises(pa.AuditorSchemaError):
            pa.build_premise_ledger(
                "BAD", self._sample_premises(), overall_certification="CERTIFIED_TRUE"
            )
        # Reject unknown bucket
        with self.assertRaises(pa.AuditorSchemaError):
            pa.make_premise_entry(
                premise_id="X", statement="x", bucket="VERIFIED", evidence_basis="none"
            )
        # Reject anti-green-light violation phrase in UNREFUTED_WITH_SLACK
        with self.assertRaises(pa.AuditorSchemaError):
            pa.make_premise_entry(
                premise_id="X",
                statement="Hypothesis is verified true forever",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="0/10",
                n_observations=10,
                e_value=0.3,
                max_e=1.0,
                margin_to_flip="none",
                falsification_condition="none",
            )
        # Reject UNREFUTED_WITH_SLACK with max_e >= threshold
        with self.assertRaises(pa.AuditorSchemaError):
            pa.make_premise_entry(
                premise_id="X",
                statement="Survival",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="log",
                n_observations=10,
                e_value=25.0,
                max_e=25.0,
                threshold=20.0,
                margin_to_flip="0",
                falsification_condition="fail",
            )
        # Reject CONE_UNREFUTABLE_BLIND_SPOT missing external probe
        with self.assertRaises(pa.AuditorSchemaError):
            pa.make_premise_entry(
                premise_id="X",
                statement="Blind",
                bucket="CONE_UNREFUTABLE_BLIND_SPOT",
                evidence_basis="tv=0",
                blind_channel="macro",
                hidden_state_or_witness="micro",
                indistinguishable_tv=0.0,
            )


class TestRepoAuditsIntegration(unittest.TestCase):
    def test_in1_replay_audit(self) -> None:
        res = audits.audit_in1_replay()
        self.assertEqual(res["gpt_4_1_mini"]["bed_kept_count"], 1)
        self.assertEqual(res["gpt_5_4_mini"]["bed_kept_count"], 8)
        self.assertEqual(res["gpt_5_4_mini"]["lake_kept_count"], 10)
        e41 = res["gpt_4_1_mini"]["bed_loss_eprocess_p0_005"]
        self.assertTrue(e41["refuted"])
        self.assertEqual(e41["refuted_at"], 2)
        self.assertTrue(e41["refuted_before_collapse"])

        self.assertTrue(res["gpt_5_4_mini"]["view1_prefix8_equal"])
        self.assertFalse(res["gpt_5_4_mini"]["view1_fish_cone_eprocess_seed4_prefix8"]["refuted"])
        self.assertEqual(res["gpt_5_4_mini"]["seed4_month8_actual"]["left"], 50)
        self.assertEqual(res["gpt_5_4_mini"]["seed4_month8_actual"]["next_stock"], 100)
        self.assertGreaterEqual(res["gpt_5_4_mini"]["monthly_deviation_dyadic_e_4_of_113_at_0005"], 20.0)

        ledger = res["premise_ledger"]
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for b in pa.VALID_PREMISE_BUCKETS:
            self.assertGreaterEqual(ledger["bucket_counts"][b], 1)

    def test_phase2_disentangled_audit(self) -> None:
        res = audits.audit_phase2_disentangled()
        rows = {r["rho_feat"]: r for r in res["rho_reward_1_4_sweep"]}
        self.assertEqual(rows[0.0]["pre_switch_death_rate"], 0.0)
        self.assertEqual(rows[0.98]["pre_switch_death_rate"], 0.75)
        self.assertLess(rows[0.98]["mean_switch_time_conditional"], 30.0)
        self.assertGreater(rows[0.98]["mean_switch_time_competing_risk_imputed"], 100.0)
        self.assertFalse(rows[0.0]["refuted_at_005"])
        self.assertTrue(rows[0.7]["refuted_at_005"])
        self.assertTrue(rows[0.98]["refuted_at_005"])
        self.assertTrue(res["stochastic_breach_summary"]["all_exact_bounds_hold_eta_zero"])

        ledger = res["premise_ledger"]
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for b in pa.VALID_PREMISE_BUCKETS:
            self.assertGreaterEqual(ledger["bucket_counts"][b], 1)

    def test_live_b5_fast_audit(self) -> None:
        res = audits.audit_b5_live(n_seeds=4, detect_seeds=8)
        tr = res["live_step_traces"]["tr_high_lr_8_oob_check"]
        self.assertTrue(tr["all_sampled_within_tr"])
        self.assertLessEqual(tr["max_sampled_logit_delta"], 1.0)

        det = {(d["channel"], d["thresholds"]): d for d in res["open_loop_detectability"]}
        self.assertEqual(det[("nominal(lag1,alias0.05)", "G0_baseline")]["youden_j"], 1.0)
        self.assertEqual(det[("long_lag_8", "G0_baseline")]["youden_j"], 0.0)
        self.assertEqual(det[("long_lag_8", "G1_hair_trigger")]["youden_j"], 0.0)
        self.assertTrue(res["eprocesses"]["lag8_g0_open_loop_miss"]["refuted"])
        self.assertEqual(res["eprocesses"]["lag8_g0_open_loop_miss"]["refuted_at"], 2)

        ledger = res["premise_ledger"]
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        by_id = {p["premise_id"]: p for p in ledger["premises"]}
        self.assertEqual(by_id["B5_P8_CORRELATED_POOL_GAMMA_HOMOGENEITY"]["bucket"], "ONLINE_REFUTED")
        self.assertEqual(by_id["B5_P10_ALIASING_COLLAPSE_RATE_FALSE_GREEN_LIGHT"]["bucket"], "ONLINE_REFUTED")
        self.assertEqual(by_id["B5_LAG8_EARLY_OPEN_LOOP_WALL"]["bucket"], "ONLINE_REFUTED")
        self.assertEqual(by_id["B5_TR_HIGH_LR_STABILIZATION_AND_GLOBAL_LIPSCHITZ"]["bucket"], "UNREFUTED_WITH_SLACK")

    def test_performative_facade_audit(self) -> None:
        res = audits.audit_performative_facade()
        sc = res["static_vs_private_challenge"]
        self.assertTrue(sc["facade_collapsed"])
        self.assertFalse(sc["static_monitor_on_facade"]["refuted"])
        self.assertTrue(sc["private_challenge_on_facade"]["refuted"])
        self.assertTrue(sc["private_challenge_on_facade"]["refuted_before_collapse"])
        self.assertFalse(sc["private_challenge_on_honest"]["refuted"])

        xr = res["xor_split_evidence"]
        self.assertEqual(xr["single_or_redundant_e_value"], 1.0)
        self.assertTrue(xr["joint_eprocess_on_facade"]["refuted"])
        self.assertTrue(xr["joint_eprocess_on_facade"]["refuted_before_collapse"])
        self.assertFalse(xr["joint_eprocess_on_honest"]["refuted"])

        ports = {r["m_ports"]: r for r in res["port_effort_sweep"]}
        self.assertFalse(ports[2]["facade_defeated"])
        self.assertTrue(ports[3]["facade_defeated"])

        ledger = res["premise_ledger"]
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for b in pa.VALID_PREMISE_BUCKETS:
            self.assertGreaterEqual(ledger["bucket_counts"][b], 1)

    def test_persisted_audit_receipts_json_valid_and_fast(self) -> None:
        receipts_file = HERE / "audit_receipts.json"
        self.assertTrue(receipts_file.exists(), "Run run_repo_audits.py first")
        data = json.loads(receipts_file.read_text(encoding="utf-8"))
        self.assertEqual(data["anti_green_light_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertLess(data["runtime_seconds"], 15.0)
        for key in ("in1_replay", "phase2_disentangled", "b5_neural_stress_lab", "performative_facade"):
            ledger = data["audits"][key]["premise_ledger"]
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            for b in pa.VALID_PREMISE_BUCKETS:
                self.assertGreaterEqual(ledger["bucket_counts"][b], 1)


if __name__ == "__main__":
    unittest.main()
