#!/usr/bin/env python3
"""Offline unit tests for TRACK4A-LONGITUDINAL-V1 (zero network, zero real-data peeking)."""
from __future__ import annotations

import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_track4a as t4  # noqa: E402


def _has_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_has_float(v) for v in obj)
    return False


class TestExactMath(unittest.TestCase):
    def test_exact_ols_1d(self) -> None:
        xs = [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
        ys = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5)]
        a, b = t4.exact_ols_1d(xs, ys)
        self.assertEqual(a, Fraction(1, 5))
        self.assertEqual(b, Fraction(1, 5))

    def test_exact_ols_2d(self) -> None:
        x1s = [Fraction(1), Fraction(2), Fraction(3), Fraction(1), Fraction(4)]
        x2s = [Fraction(2), Fraction(1), Fraction(0), Fraction(5), Fraction(3)]
        ys = [Fraction(1, 2) + Fraction(1, 3) * a - Fraction(1, 4) * b for a, b in zip(x1s, x2s)]
        a, b1, b2 = t4.exact_ols_2d(x1s, x2s, ys)
        self.assertEqual(a, Fraction(1, 2))
        self.assertEqual(b1, Fraction(1, 3))
        self.assertEqual(b2, Fraction(-1, 4))

    def test_sign_test_ties_as_nonwins(self) -> None:
        # For n=14: 11/14 wins -> 235/8192 <= 1/20; 10/14 wins -> 1471/16384 > 1/20
        self.assertEqual(t4.exact_sign_test_one_sided(11, 14), Fraction(235, 8192))
        self.assertLessEqual(t4.exact_sign_test_one_sided(11, 14), Fraction(1, 20))
        self.assertEqual(t4.exact_sign_test_one_sided(10, 14), Fraction(1471, 16384))
        self.assertGreater(t4.exact_sign_test_one_sided(10, 14), Fraction(1, 20))

        actual = [Fraction(0)] * 14
        # 10 strict wins, 4 ties -> conservative test counts ties as non-wins (fails 1/20)
        pred_m = [Fraction(1)] * 10 + [Fraction(2)] * 4
        pred_b = [Fraction(3)] * 10 + [Fraction(2)] * 4
        st = t4.compare_errors_sign_test(actual, pred_m, pred_b)
        self.assertEqual(st["wins"], 10)
        self.assertEqual(st["ties"], 4)
        self.assertEqual(st["losses"], 0)
        self.assertFalse(st["passes_1_in_20"])
        self.assertEqual(st["p_one_sided_drop_ties_descriptive"], "1/1024")


class TestNonTautologyAndGuards(unittest.TestCase):
    def test_strictly_lagged_capacity_excludes_current_quarter(self) -> None:
        reqs = [
            {"id": 1, "team_id": 1972, "time": "2014-02-01T00:00:00Z", "deadline": "2014-02-15"},
            {"id": 2, "team_id": 1972, "time": "2014-05-01T00:00:00Z", "deadline": "2014-05-15"},
            {"id": 3, "team_id": 1972, "time": "2015-01-10T00:00:00Z", "deadline": "2015-01-24"},
            {"id": 4, "team_id": 1972, "time": "2015-01-12T00:00:00Z", "deadline": "2015-01-10"},  # neg window
        ]
        assigns = [
            # Warm-up 2014Q1 & 2014Q2: 2 unique reviewers, incl. rejected/withdrawn states!
            {"id": 10, "rr_id": 1, "reviewer_hash": "rev:a", "assigned_on": "2014-02-02T00:00:00Z", "completed_on": None, "state": "rejected"},
            {"id": 11, "rr_id": 2, "reviewer_hash": "rev:b", "assigned_on": "2014-05-02T00:00:00Z", "completed_on": None, "state": "withdrawn"},
            # Same-quarter 2015Q1 reviewer rev:c MUST NOT enter C_{2015Q1}
            {"id": 12, "rr_id": 3, "reviewer_hash": "rev:c", "assigned_on": "2015-01-11T00:00:00Z", "completed_on": "2015-01-28T00:00:00Z", "state": "completed"},
            # Assignment linked to negative-window request 4 must be dropped from Y_t
            {"id": 13, "rr_id": 4, "reviewer_hash": "rev:d", "assigned_on": "2015-01-13T00:00:00Z", "completed_on": "2015-01-20T00:00:00Z", "state": "completed"},
        ]
        series, diag = t4.build_quarterly_panel(reqs, assigns, frozenset({1972}), (2015, 1), (2015, 1))
        row = series[0]
        # K_t counts ALL requests in 2015Q1 ex-ante (both id=3 and id=4)
        self.assertEqual(row["K_t"], 2)
        # C_t counts ONLY rev:a and rev:b from [2014Q1, 2014Q4], NOT rev:c or rev:d
        self.assertEqual(row["C_t"], 2)
        # Y_t counts only valid request 3 (late: Jan 28 > Jan 24 -> 1/1)
        self.assertEqual(row["evaluable_n"], 1)
        self.assertEqual(row["breach_n"], 1)
        self.assertEqual(row["Y_t"], Fraction(1, 1))
        self.assertEqual(row["dropped_neg_deadline"], 1)
        self.assertEqual(diag["assignments_dropped_neg_deadline"], 1)

    def test_g0_fails_on_zero_or_constant_capacity(self) -> None:
        base_series = []
        for i in range(28):
            yq = t4.quarter_from_index(t4.quarter_index((2015, 1)) + i)
            base_series.append(
                {
                    "t": i,
                    "quarter": t4.quarter_label(yq),
                    "K_t": 100 + i,
                    "C_t": 20,  # constant!
                    "X_t": Fraction(100 + i, 20),
                    "Y_t": Fraction(1, 5),
                }
            )
        res = t4.evaluate_cohort(base_series, "2019Q2", freeze_ok=True)
        self.assertFalse(res["G0_integrity"])
        self.assertEqual(res["overall_verdict"], "INCONCLUSIVE")
        self.assertFalse(res["G0_checks"]["C_train_non_constant"])

        zero_series = [dict(r) for r in base_series]
        zero_series[0]["C_t"] = 0
        zero_series[0]["X_t"] = None
        res_z = t4.evaluate_cohort(zero_series, "2019Q2", freeze_ok=True)
        self.assertFalse(res_z["G0_integrity"])
        self.assertFalse(res_z["G0_checks"]["min_C_train_gt_0"])

    def test_verdict_pass_and_zero_floats(self) -> None:
        # Synthetic clean signal driven by K/C ratio with varying C
        series = []
        for i in range(46):
            yq = t4.quarter_from_index(t4.quarter_index((2015, 1)) + i)
            k = 100 + (i % 5) * 20
            c = 10 + (i % 7) * 5
            x = Fraction(k, c)
            # Exact linear function of X_t with small alternating jitter in train only
            y = Fraction(1, 20) + Fraction(1, 50) * x
            if i < 32 and i % 2 == 0:
                y += Fraction(1, 1000)
            series.append(
                {
                    "t": i,
                    "quarter": t4.quarter_label(yq),
                    "K_t": k,
                    "C_t": c,
                    "X_t": x,
                    "Y_t": y,
                }
            )
        res = t4.evaluate_cohort(series, "2022Q4", freeze_ok=True)
        self.assertEqual(res["overall_verdict"], "PASS")
        self.assertTrue(all(res["gates"].values()))
        self.assertIsNone(res["lambda_chosen_by_system"])
        self.assertFalse(_has_float(res))

    def test_verdict_defeated_when_inflow_matches(self) -> None:
        # Signal driven purely by K_t with noise in C_t -> B1 beats M_cap_ratio -> DEFEATED
        series = []
        for i in range(46):
            yq = t4.quarter_from_index(t4.quarter_index((2015, 1)) + i)
            k = 100 + (i % 6) * 25
            c = 15 + ((i * 3) % 5) * 8
            y = Fraction(1, 10) + Fraction(1, 1000) * k
            series.append(
                {
                    "t": i,
                    "quarter": t4.quarter_label(yq),
                    "K_t": k,
                    "C_t": c,
                    "X_t": Fraction(k, c),
                    "Y_t": y,
                }
            )
        res = t4.evaluate_cohort(series, "2022Q4", freeze_ok=True)
        self.assertEqual(res["overall_verdict"], "DEFEATED")
        self.assertFalse(res["gates"]["G3_beats_B1"])
        self.assertFalse(_has_float(res))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
