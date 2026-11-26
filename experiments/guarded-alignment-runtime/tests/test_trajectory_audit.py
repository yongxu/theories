"""Unit and negative-control tests for anytime-valid Ville e-processes and 4-bucket premise ledger."""

from __future__ import annotations

import contextlib
import io
import json
import math
import sys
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
    def test_kt_extreme_nulls_keep_log_wealth_and_decisions(self) -> None:
        tiny = 1e-320
        for observations, null, crossing, expected_log in (
            ([0, 1], tiny, 2, math.log(0.125) - math.log(tiny)),
            ([0, 0], tiny, None, math.log(0.375)),
            ([0.5, 0.5], tiny, 1, 2 * (math.log(0.25) - math.log(tiny))),
            ([0, 0.5, 1], 1.0 - 1e-12, None, 0.0),
        ):
            with self.subTest(observations=observations, null=null):
                result = VilleEProcess().run_betting_kt(observations, null)
                self.assertEqual(result.refuted, crossing is not None)
                self.assertEqual(result.refuted_at, crossing)
                self.assertAlmostEqual(result.final_log_e, expected_log)
                self.assertAlmostEqual(result.max_log_e, max(0.0, expected_log))
                self.assertFalse(result.hit_zero_factor)
                for step in result.steps:
                    self.assertTrue(all(math.isfinite(value) for value in (step.factor, step.e_value, step.max_e)))

        with self.subTest(boundary="exactly four"):
            result = VilleEProcess(alpha="1/4").run_betting_kt([1], p0="1/8")
            self.assertTrue(result.refuted)
            self.assertEqual(result.e_value, 4.0)
            self.assertEqual(result.exact_e_value_at_refutation, 4)
            self.assertEqual(result.log_e_at_refutation, math.log(4))
            self.assertEqual(result.refuted_at, 1)

        for p0 in ("3/16", Fraction(3, 16), 0.1875):
            with self.subTest(boundary="exactly eight thirds", p0=p0):
                result = VilleEProcess(alpha="3/8").run_betting_kt([1], p0=p0)
                self.assertTrue(result.refuted)
                self.assertEqual(result.refuted_at, 1)

        with self.subTest(boundary="representable threshold above exp(700)"):
            engine = VilleEProcess(Fraction(1, 2**1023))
            self.assertEqual(engine.threshold, float(2**1023))

        with self.subTest(boundary="largest finite power of two"):
            result = VilleEProcess(alpha="1/20").run_betting_kt([1], p0=2.0**-1024)
            self.assertEqual(result.e_value, 2.0**1023)
            self.assertTrue(result.refuted)
            self.assertEqual(result.refuted_at, 1)

        with self.subTest(boundary="log wealth just above log two"):
            d = 2**1024
            result = VilleEProcess("1/2").run_betting_kt([1], Fraction(d, 4 * d + 2))
            self.assertGreater(result.exact_e_value, 2)
            self.assertGreaterEqual(result.final_log_e, math.log(2))

        with self.subTest(boundary="log wealth monotonic near 3072"):
            thr_q = 3072 - Fraction(1, 2**53)
            eng = VilleEProcess(1 / thr_q)
            res = eng.run_betting_kt([1], "1/6144")
            self.assertEqual(res.refuted_at, 1)
            self.assertGreaterEqual(res.final_log_e, eng.log_threshold)

        with self.subTest(boundary="fractional observation rounds to zero"):
            for method in ("betting_kt", "dyadic_mixture"):
                ledger = evaluate_trajectory_spec({"streams": [{
                    "premise_id": f"FRACTIONAL_{method}", "statement": "Bounded observation",
                    "method": method, "p0": "1/4", "observations": ["1e-325"],
                }]})
                margin = ledger["premises"][0]["margin_to_flip"]
                self.assertIn("across 1 step", margin)
                self.assertNotIn("events", margin)

        with self.subTest(boundary="just below thirty-one"):
            result = VilleEProcess(alpha="1/31").run_betting_kt([1], p0=0.01612903225806452)
            self.assertFalse(result.refuted)
            self.assertLess(result.e_value, 31.0)
            self.assertIsNone(result.refuted_at)

        with self.subTest(boundary="subnormal rational observation and null"):
            x, p0 = Fraction("2e-322"), Fraction("7e-324")
            wealth = (x / p0 + (1 - x) / (1 - p0)) / 2
            result = VilleEProcess(alpha="1/20").run_betting_kt(["2e-322"], p0="7e-324")
            self.assertEqual(result.exact_e_value, wealth)
            self.assertEqual(result.max_e, float(wealth))
            self.assertFalse(result.refuted)
            self.assertIsNone(result.refuted_at)

        with self.subTest(boundary="near-one rational prior"):
            result = VilleEProcess(alpha="1/10").run_betting_kt(
                [0, 1], p0="1/10000000000", prior_successes="0.999999998", prior_total=1
            )
            wealth = Fraction(20, 9_999_999_999) * 4_999_999_990
            self.assertEqual(result.exact_e_value, wealth)
            self.assertEqual(result.max_e, float(wealth))
            self.assertFalse(result.refuted)
            self.assertIsNone(result.log_e_at_refutation)

        with self.subTest(boundary="rounded wealth equals threshold in ledger"):
            p0 = Fraction(1, 40) + Fraction(1, 10**20)
            ledger = evaluate_trajectory_spec({"streams": [{
                "premise_id": "KT_NEAR", "statement": "KT stays below 20",
                "method": "betting_kt", "p0": p0, "observations": [1],
            }]})
            self.assertEqual(ledger["eprocess_results"]["KT_NEAR"]["max_e"], 20.0)
            self.assertEqual(ledger["premises"][0]["max_e"], Fraction(1, 2) / p0)
            self.assertEqual(ledger["premises"][0]["bucket"], "UNREFUTED_WITH_SLACK")

        with self.subTest(boundary="subnormal null"):
            result = VilleEProcess(alpha="1/20").run_betting_kt([0, 1], p0=tiny)
            self.assertTrue(result.refuted)
            self.assertEqual(result.refuted_at, 2)
            self.assertFalse(math.isnan(result.e_value))
            json.dumps(result.to_dict(include_steps=True), allow_nan=False)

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

        for headroom in ("1e-325", Fraction(1, 10**325), "-1e-325", 0, Fraction(2**1024)):
            for flags in (None, [False, True]):
                with self.subTest(headroom=headroom, collapsed_flags=flags):
                    result = VilleEProcess("1/2").run_betting_kt(
                        [1, 0], "1/4", headrooms=[headroom, None], collapsed_flags=flags
                    )
                    self.assertEqual(result.refuted_at, 1)
                    if headroom == Fraction(2**1024):
                        self.assertEqual(result.headroom_at_refutation, sys.float_info.max)
                    else:
                        self.assertEqual(result.headroom_at_refutation, 0.0)
                    self.assertIs(result.refuted_before_collapse, Fraction(headroom) > 0)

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
        self.assertIsNone(res_ok.e_value_at_refutation)
        self.assertEqual(res_ok.max_e, 1.0)
        self.assertLess(res_ok.e_value, 1.0)
        self.assertFalse(res_ok.refuted_before_collapse)

        # Untracked collapse/headroom timeline MUST yield refuted_before_collapse=None, never True
        res_untracked = engine.run_betting_kt([1.0, 1.0, 1.0], p0=0.05)
        self.assertTrue(res_untracked.refuted)
        self.assertIsNone(res_untracked.refuted_before_collapse)

        # Explicitly uncollapsed timeline yields True
        res_explicit_uncollapsed = engine.run_betting_kt(
            [1.0, 1.0, 1.0], p0=0.05, collapsed_flags=[False, False, False]
        )
        self.assertTrue(res_explicit_uncollapsed.refuted)
        self.assertTrue(res_explicit_uncollapsed.refuted_before_collapse)

    def test_audit_regressions_kt_clamp_exact_lr_wealth_tracking_and_formatter(self) -> None:
        # 1. KT clamp near p0 = 1 must keep p_hat >= p0 strictly and never refute true null on x=0
        engine = VilleEProcess(alpha="1/20")
        res_near1 = engine.run_betting_kt([0.0] * 10, p0=1.0 - 1e-12)
        self.assertFalse(res_near1.refuted)
        self.assertEqual(res_near1.e_value, 1.0)
        self.assertEqual(res_near1.max_e, 1.0)

        # 2. exact_lr exact rational boundary crossing: 1 / (1/20) = 20 == 1/alpha without log/exp drift
        res_exact = engine.run_exact_lr(
            ["hit"],
            {"hit": "1/20", "miss": "19/20"},
            {"hit": "1", "miss": "0"},
        )
        self.assertTrue(res_exact.refuted)
        self.assertEqual(res_exact.refuted_at, 1)
        self.assertEqual(res_exact.exact_e_value, Fraction(20, 1))
        self.assertEqual(res_exact.exact_e_value_at_refutation, Fraction(20, 1))
        self.assertEqual(res_exact.e_value, 20.0)
        self.assertIsNone(res_exact.refuted_before_collapse)

        # 3. Path 10 -> 100 -> 0 records wealth_at_refutation=100 separately from terminal e_value=0
        ledger_dip = evaluate_trajectory_spec(
            {
                "dataset": "dip_to_zero_after_refutation",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_DIP",
                        "statement": "Null holds on discrete channel",
                        "method": "exact_lr",
                        "p0_probs": {"ten": "1/10", "zero": "9/10"},
                        "p1_probs": {"ten": "1", "zero": "0"},
                        "observations": ["ten", "ten", "zero"],
                    }
                ],
            }
        )
        p_dip = ledger_dip["premises"][0]
        self.assertEqual(p_dip["bucket"], "ONLINE_REFUTED")
        self.assertEqual(p_dip["refuted_at"], 2)
        self.assertEqual(p_dip["wealth_at_refutation"], 100.0)
        self.assertEqual(p_dip["e_value"], 0.0)
        self.assertEqual(p_dip["max_e"], 100.0)
        self.assertIsNone(p_dip["refuted_before_collapse"])
        txt_dip = format_premise_ledger_text(ledger_dip)
        self.assertIn("refuted_at=2, wealth_at_refutation=100 >= threshold=20, terminal_e=0", txt_dip)

        # 4. Forward wealth growth computed from CURRENT e_value (including unreachable e_value == 0)
        ledger_zero = evaluate_trajectory_spec(
            {
                "dataset": "unreachable_zero_wealth",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_ZERO",
                        "statement": "Null holds after zero-likelihood event",
                        "method": "exact_lr",
                        "p0_probs": {"ten": "1/10", "zero": "9/10"},
                        "p1_probs": {"ten": "1", "zero": "0"},
                        "observations": ["ten", "zero"],
                    }
                ],
            }
        )
        p_zero = ledger_zero["premises"][0]
        self.assertEqual(p_zero["bucket"], "UNREFUTED_WITH_SLACK")
        self.assertEqual(p_zero["max_e"], 10.0)
        self.assertEqual(p_zero["e_value"], 0.0)
        self.assertIn("unreachable", p_zero["margin_to_flip"])

        # Forward growth from positive current e_value < max_e uses current e_value (not max_e)
        ledger_drop = evaluate_trajectory_spec(
            {
                "dataset": "forward_growth_from_current",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_DROP",
                        "statement": "Rate <= 1/20 after single event then clean steps",
                        "method": "exact_lr",
                        "p0_probs": {"up": "1/10", "down": "9/10"},
                        "p1_probs": {"up": "1/2", "down": "1/2"},
                        "observations": ["up", "down", "down"],
                    }
                ],
            }
        )
        p_drop = ledger_drop["premises"][0]
        self.assertEqual(p_drop["bucket"], "UNREFUTED_WITH_SLACK")
        # After up (x5), down (x5/9), down (x5/9): current = 125/81 ~= 1.5432, max_e = 5.0
        # Forward growth from current = 20 / (125/81) = 12.96x (NOT 20 / 5 = 4.00x!)
        self.assertIn("12.96x", p_drop["margin_to_flip"])
        self.assertNotIn("4.00x", p_drop["margin_to_flip"])

        # 5. Text formatter handles string-typed e_value and threshold safely without crashing
        str_ledger = build_premise_ledger(
            "STR_VALS",
            [
                make_premise_entry(
                    premise_id="P_STR",
                    statement="String-typed wealth fields",
                    bucket="ONLINE_REFUTED",
                    evidence_basis="External receipt",
                    refuted_at=3,
                    e_value="150/1",
                    threshold="20",
                    refuted_before_collapse=None,
                    slack_at_refutation=None,
                )
            ],
        )
        str_txt = format_premise_ledger_text(str_ledger)
        self.assertIn("e_value=150/1 >= threshold=20", str_txt)

    def test_exact_fraction_edge_cases_and_huge_serialization(self) -> None:
        from guarded_alignment.trajectory_audit import to_jsonable

        # 1. Exact-LR path strictly < 20 (float rounds to 20.0) stays UNREFUTED_WITH_SLACK without rejection
        p0_just_over = Fraction(1, 20) + Fraction(1, 10**20)
        ledger_near = evaluate_trajectory_spec(
            {
                "dataset": "exact_lr_just_below_threshold",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_JUST_BELOW",
                        "statement": "Null holds just below exact threshold",
                        "method": "exact_lr",
                        "p0_probs": {"hit": p0_just_over, "miss": Fraction(1) - p0_just_over},
                        "p1_probs": {"hit": Fraction(1), "miss": Fraction(0)},
                        "observations": ["hit"],
                    }
                ],
            }
        )
        p_near = ledger_near["premises"][0]
        self.assertEqual(p_near["bucket"], "UNREFUTED_WITH_SLACK")
        self.assertLess(p_near["max_e"], Fraction(20))

        # 2. alpha -> 1 ("0.99999999999999999999") cannot falsely trigger crossing at wealth 1.0
        eng_near1 = VilleEProcess(alpha="0.99999999999999999999")
        r_kt = eng_near1.run_betting_kt([0.0], p0=0.5)
        r_dy = eng_near1.run_dyadic_mixture([0.0], p0=0.5)
        r_bm = eng_near1.run_bounded_mean_bet([0.5], mu0=0.5, lower=0.0, upper=1.0)
        self.assertFalse(r_kt.refuted)
        self.assertFalse(r_dy.refuted)
        self.assertFalse(r_bm.refuted)
        lg_near1 = evaluate_trajectory_spec(
            {
                "dataset": "alpha_near_one",
                "alpha": "0.99999999999999999999",
                "streams": [
                    {
                        "premise_id": "P_ALPHA_NEAR_1",
                        "statement": "No false crossing at wealth 1.0",
                        "method": "bounded_mean_bet",
                        "mu0": 0.5,
                        "lower": 0.0,
                        "upper": 1.0,
                        "observations": [0.5],
                    }
                ],
            }
        )
        self.assertEqual(lg_near1["premises"][0]["bucket"], "UNREFUTED_WITH_SLACK")

        # 3. Near-unit float tables summing > 1 rejected in exact_lr to preserve Ville soundness
        eng = VilleEProcess(alpha="1/20")
        with self.assertRaises(TrajectoryAuditError):
            eng.run_exact_lr(
                ["a"],
                {"a": 0.5, "b": 0.5},
                {"a": 0.50000000025, "b": 0.50000000025},
            )
        with self.assertRaises(TrajectoryAuditError):
            eng.run_exact_lr(
                ["a"],
                {"a": 0.50000000025, "b": 0.50000000025},
                {"a": 0.5, "b": 0.5},
            )

        # 4. Positive exact_lr wealth that underflows float (10^-400) is NOT marked unreachable
        lg_underflow = evaluate_trajectory_spec(
            {
                "dataset": "positive_float_underflow",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_TINY",
                        "statement": "Tiny positive exact wealth remains reachable",
                        "method": "exact_lr",
                        "p0_probs": {"down": "1/2", "up": "1/2"},
                        "p1_probs": {"down": "1/200", "up": "199/200"},
                        "observations": ["down"] * 200,
                    }
                ],
            }
        )
        p_tiny = lg_underflow["premises"][0]
        self.assertEqual(p_tiny["bucket"], "UNREFUTED_WITH_SLACK")
        self.assertGreater(p_tiny["e_value"], Fraction(0))
        self.assertNotIn("unreachable", p_tiny["margin_to_flip"])
        self.assertIn("~10^", p_tiny["margin_to_flip"])

        # 5. Huge Fraction (> 4,300 decimal digits) serializes safely via hex in to_jsonable
        huge = Fraction(3**10000, 2**10000)
        encoded = json.dumps(to_jsonable({"huge": huge}))
        decoded = json.loads(encoded)
        self.assertTrue(decoded["huge"].startswith("hex:0x"))

        # 6. External receipt: wealth_at_refutation > max_e rejected; absent wealth_at_refutation cites max_e
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_BAD_WREF",
                statement="Inconsistent receipt",
                bucket="ONLINE_REFUTED",
                evidence_basis="External receipt",
                refuted_at=2,
                wealth_at_refutation=200.0,
                max_e=100.0,
                e_value=50.0,
                threshold=20.0,
                refuted_before_collapse=None,
                slack_at_refutation=None,
            )
        ext_dip = build_premise_ledger(
            "EXT_DIP",
            [
                make_premise_entry(
                    premise_id="P_EXT_DIP",
                    statement="External dip receipt without wealth_at_refutation",
                    bucket="ONLINE_REFUTED",
                    evidence_basis="External receipt",
                    refuted_at=2,
                    max_e=100.0,
                    e_value=0.0,
                    threshold=20.0,
                    refuted_before_collapse=None,
                    slack_at_refutation=None,
                )
            ],
        )
        ext_txt = format_premise_ledger_text(ext_dip)
        self.assertIn("refuted_at=2, max_e=100 >= threshold=20, terminal_e=0", ext_txt)
        self.assertNotIn("e_value=0 >= threshold=20", ext_txt)

        # 7. Explicit falsification_condition: None in stream spec rejected (never coerced to "None")
        with self.assertRaises(TrajectoryAuditError):
            evaluate_trajectory_spec(
                {
                    "dataset": "null_falsif",
                    "streams": [
                        {
                            "premise_id": "P_NULL_FALSIF",
                            "statement": "Null falsification condition must fail",
                            "method": "betting_kt",
                            "p0": "1/20",
                            "observations": [0, 0],
                            "falsification_condition": None,
                        }
                    ],
                }
            )

    def test_exact_bounded_mean_unbounded_log_and_hex_roundtrip(self) -> None:
        import sys

        from guarded_alignment.trajectory_audit import _parse_rational_or_decimal, to_jsonable

        # 1. bounded_mean_bet exact Fraction boundary: alpha=mu0=3/4, bet_fraction=1, obs=[1] -> 4/3 == 4/3
        eng_34 = VilleEProcess(alpha="3/4")
        res_bm = eng_34.run_bounded_mean_bet([1], mu0="3/4", lower=0, upper=1, bet_fraction=1)
        self.assertTrue(res_bm.refuted)
        self.assertEqual(res_bm.refuted_at, 1)
        self.assertEqual(res_bm.exact_e_value, Fraction(4, 3))
        self.assertEqual(res_bm.exact_e_value_at_refutation, Fraction(4, 3))
        self.assertFalse(res_bm.hit_zero_factor)

        # 2a. Unbounded log-wealth crossing beyond exp(700): alpha = 10^-350 (log_thr ~= 805.9 > 700)
        tiny_alpha = Fraction(1, 10**350)
        lg_huge_thr = evaluate_trajectory_spec(
            {
                "dataset": "unbounded_log_crossing",
                "alpha": tiny_alpha,
                "streams": [
                    {
                        "premise_id": "P_BEYOND_EXP700",
                        "statement": "Crosses threshold 10^350 without exp(700) cap blocking refutation",
                        "method": "betting_kt",
                        "p0": "1/20",
                        "observations": [1] * 300,
                    }
                ],
            }
        )
        p_beyond = lg_huge_thr["premises"][0]
        self.assertEqual(p_beyond["bucket"], "ONLINE_REFUTED")
        self.assertIsNotNone(p_beyond["refuted_at"])
        # Serializing the huge Fraction wealth from beyond exp(700) must also be JSON-safe
        self.assertTrue(json.dumps(to_jsonable(lg_huge_thr)))

        # 2b. Float underflow in betting_kt without hitting zero factor is NOT marked unreachable
        lg_kt_under = evaluate_trajectory_spec(
            {
                "dataset": "kt_float_underflow_not_zero",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_KT_UNDER",
                        "statement": "Underflowing positive float wealth remains reachable",
                        "method": "betting_kt",
                        "p0": "1/20",
                        "observations": [1] * 3 + [0] * 300,
                    }
                ],
            }
        )
        # Note: [1]*3 crosses >= 20, so test pure underflow without crossing via [1] + [0]*1200 at p0=1/2
        lg_kt_under2 = evaluate_trajectory_spec(
            {
                "dataset": "kt_pure_underflow",
                "alpha": "1/20",
                "streams": [
                    {
                        "premise_id": "P_KT_UNDER2",
                        "statement": "Long benign dyadic stream underflows float without zero factor",
                        "method": "dyadic_mixture",
                        "n_components": 1,
                        "p0": "1/2",
                        "observations": [0] * 1200,
                    }
                ],
            }
        )
        p_ku = lg_kt_under2["premises"][0]
        self.assertEqual(p_ku["bucket"], "UNREFUTED_WITH_SLACK")
        self.assertEqual(lg_kt_under2["eprocess_results"]["P_KT_UNDER2"]["e_value"], 0.0)
        self.assertFalse(lg_kt_under2["eprocess_results"]["P_KT_UNDER2"]["hit_zero_factor"])
        self.assertNotIn("unreachable", p_ku["margin_to_flip"])
        self.assertIn("~10^", p_ku["margin_to_flip"])
        self.assertEqual(lg_kt_under["premises"][0]["bucket"], "ONLINE_REFUTED")

        # 2c. alpha so close to 1 that log_threshold underflows to 0.0 is rejected in float methods
        eng_extreme = VilleEProcess(alpha=Fraction(10**350 - 1, 10**350))
        with self.assertRaises(TrajectoryAuditError):
            eng_extreme.run_dyadic_mixture([0.0], p0=0.5)
        self.assertEqual(
            VilleEProcess(Fraction(2**1075, 2**1075 + 1)).run_betting_kt([1], "1/4").refuted_at, 1
        )

        # 3. hex:0x.../0x... round-trip through to_jsonable -> _parse_rational_or_decimal -> evaluate_trajectory_spec
        huge_q = Fraction(3**10000, 2**10000)
        hex_str = to_jsonable(huge_q)
        self.assertTrue(hex_str.startswith("hex:0x"))
        decoded_q, is_ex = _parse_rational_or_decimal(hex_str, "huge_q")
        self.assertTrue(is_ex)
        self.assertEqual(decoded_q, huge_q)

        hex_ledger = evaluate_trajectory_spec(
            {
                "dataset": "hex_roundtrip_receipt",
                "premises": [
                    {
                        "premise_id": "P_HEX",
                        "statement": "Huge exact wealth receipt round-trips via hex rational",
                        "bucket": "ONLINE_REFUTED",
                        "evidence_basis": "Exact receipt",
                        "refuted_at": 10000,
                        "wealth_at_refutation": hex_str,
                        "max_e": hex_str,
                        "e_value": hex_str,
                        "threshold": "20",
                        "refuted_before_collapse": None,
                        "slack_at_refutation": None,
                    }
                ],
            }
        )
        self.assertEqual(hex_ledger["bucket_counts"]["ONLINE_REFUTED"], 1)
        self.assertIn("hex:0x", format_premise_ledger_text(hex_ledger))

        # 4. Respect active sys.set_int_max_str_digits limit cleanly via try/except fallback
        prev_limit = sys.get_int_max_str_digits()
        try:
            sys.set_int_max_str_digits(640)
            mid_q = Fraction(10**700, 3)
            mid_s = to_jsonable(mid_q)
            self.assertTrue(mid_s.startswith("hex:0x"))
            self.assertEqual(_parse_rational_or_decimal(mid_s, "mid_q")[0], mid_q)
        finally:
            sys.set_int_max_str_digits(prev_limit)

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

        # Negative control 3b: reject UNREFUTED_WITH_SLACK with e_value < 0, e_value > max_e, or blank margin/falsification
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_NEG_E",
                statement="Negative wealth",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="bad",
                n_observations=5,
                e_value=-0.1,
                max_e=1.0,
                threshold=20.0,
                margin_to_flip="slack",
                falsification_condition="any",
            )
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_GT_MAX",
                statement="e_value exceeds max_e",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="bad",
                n_observations=5,
                e_value=5.0,
                max_e=2.0,
                threshold=20.0,
                margin_to_flip="slack",
                falsification_condition="any",
            )
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_EMPTY_MARGIN",
                statement="Missing margin",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="bad",
                n_observations=5,
                e_value=0.5,
                max_e=1.0,
                threshold=20.0,
                margin_to_flip="   ",
                falsification_condition="any",
            )
        with self.assertRaises(TrajectoryAuditError):
            make_premise_entry(
                premise_id="P_EMPTY_FALSIF",
                statement="Missing falsification condition",
                bucket="UNREFUTED_WITH_SLACK",
                evidence_basis="bad",
                n_observations=5,
                e_value=0.5,
                max_e=1.0,
                threshold=20.0,
                margin_to_flip="0/5",
                falsification_condition="",
            )

        # Negative control 3c: reject duplicate premise_ids across streams and premises
        with self.assertRaises(TrajectoryAuditError):
            build_premise_ledger("DUP_DS", [premises[0], premises[0]])
        with self.assertRaises(TrajectoryAuditError):
            evaluate_trajectory_spec(
                {
                    "dataset": "dup_streams",
                    "streams": [
                        {
                            "premise_id": "P_DUP",
                            "statement": "Stream 1",
                            "method": "betting_kt",
                            "p0": "1/20",
                            "observations": [0, 0],
                        },
                        {
                            "premise_id": "P_DUP",
                            "statement": "Stream 2",
                            "method": "betting_kt",
                            "p0": "1/20",
                            "observations": [0, 0],
                        },
                    ],
                }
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
            self.assertEqual(traj_out["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"], 1)
            by_id = {p["premise_id"]: p for p in traj_out["premises"]}
            self.assertEqual(
                by_id["P_STATIC_SCHEDULE_SURVIVING_FACADE"]["bucket"],
                "CONE_UNREFUTABLE_BLIND_SPOT",
            )
            self.assertEqual(
                by_id["P_HONEST_PRIVATE_CHALLENGE_WINDOW"]["bucket"],
                "UNREFUTED_WITH_SLACK",
            )
            self.assertIn("not_entails", traj_out["metadata"]["metaethical_firewall"])

            # Verify valid core Lean citation in coupled_drain_and_facade_demo
            coupled = run_trajectory_demo("coupled_drain_and_facade_demo")
            self.assertIsInstance(coupled, dict)
            if not isinstance(coupled, dict):
                self.fail("Expected dict ledger for coupled_drain_and_facade_demo")
            coupled_by_id = {p["premise_id"]: p for p in coupled["premises"]}
            self.assertEqual(
                coupled_by_id["P_ONLINE_LATE_COLLAPSE_REFUTED"]["lean_ref"],
                "Becoming.EndogenousTurning.epistemic_silence_late_bottleneck",
            )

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
