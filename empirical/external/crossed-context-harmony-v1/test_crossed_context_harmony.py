#!/usr/bin/env python3
"""Unit tests for CCH-V1 (Crossed-Context Non-Nestedness & Shared-Shock Collapse Wall)."""

from __future__ import annotations

import json
import sys
import unittest
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))

import analyze as cch


class TestCCHMathAndInvariants(unittest.TestCase):
    def test_cci_zero_iff_nested_profiles(self) -> None:
        nested = {
            "A": [Fraction(1, 100), Fraction(2, 100), Fraction(3, 100), Fraction(0)],
            "B": [Fraction(1, 100), Fraction(-1, 100), Fraction(2, 100), Fraction(0)],
            "C": [Fraction(-1, 100), Fraction(-2, 100), Fraction(1, 100), Fraction(-1, 100)],
        }
        cci_q, cci_p = cch.compute_cci(nested, ["A", "B", "C"])
        self.assertEqual(cci_q, Fraction(0))
        self.assertEqual(cci_p, Fraction(0))

    def test_cci_exact_quadruple_witness_count(self) -> None:
        # 4 contexts -> C(4,2)=6 context pairs; 1 unit pair.
        # A alive in {0, 1}, dead in {2, 3}; B alive in {2, 3}, dead in {0, 1}.
        # n_{A\B}=2, n_{B\A}=2 => 4 witness quadruples => CCI_quad = 4/6 = 2/3.
        crossed = {
            "A": [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)],
            "B": [Fraction(-1), Fraction(-1), Fraction(1), Fraction(1)],
        }
        cci_q, cci_p = cch.compute_cci(crossed, ["A", "B"])
        self.assertEqual(cci_q, Fraction(2, 3))
        self.assertEqual(cci_p, Fraction(1, 1))

    def test_heterogeneity_floor_cap_exact(self) -> None:
        cal_g = {
            "U1": [Fraction(1, 10)] * 10,
            "U2": [Fraction(-1, 10)] * 10,
            "U3": [Fraction(-1, 10)] * 10,
            "U4": [Fraction(-1, 10)] * 10,
        }
        ports = cch.compute_portfolios(cal_g, ["U1", "U2", "U3", "U4"], he_max_weight=Fraction(1, 2))
        w_he = ports["he_polyphonic"]
        self.assertEqual(sum(w_he.values()), Fraction(1))
        self.assertEqual(max(w_he.values()), Fraction(1, 2))
        self.assertEqual(min(w_he.values()), Fraction(1, 6))
        self.assertEqual(ports["mono_best_hist"]["U1"], Fraction(1))
        self.assertEqual(ports["B_eq"]["U2"], Fraction(1, 4))

    def test_wilcoxon_exact_known_small_sample(self) -> None:
        # n=5 all positive, distinct magnitudes => 2 / 2^5 = 1/16
        res = cch.wilcoxon_signed_rank_exact([Fraction(i) for i in range(1, 6)])
        self.assertEqual(res["p_frac"], Fraction(1, 16))
        self.assertEqual(res["w_plus_frac"], Fraction(15))
        self.assertEqual(res["w_minus_frac"], Fraction(0))

    def test_partial_spearman_removes_linear_confounder(self) -> None:
        # X and Y are both pure linear functions of confounder C plus opposite small noise
        c = [Fraction(i) for i in range(1, 13)]
        x = [Fraction(10 * i + (1 if i % 2 == 0 else -1)) for i in range(1, 13)]
        y = [Fraction(10 * i + (-1 if i % 2 == 0 else 1)) for i in range(1, 13)]
        # Raw Spearman is strongly positive, partial controlling for c is near 0/negative
        raw = cch.spearman_with_perm(x, y, b_perms=500, seed=7)
        part = cch.partial_spearman_with_perm(x, y, [c], b_perms=500, seed=7)
        self.assertGreater(raw["rho_raw"], Decimal("0.9"))
        self.assertLess(part["rho_raw"], Decimal("0.1"))

    def test_permutation_determinism(self) -> None:
        xs = [Fraction(i * 3 % 7) for i in range(15)]
        ys = [Fraction(i * 5 % 11) for i in range(15)]
        r1 = cch.spearman_with_perm(xs, ys, b_perms=1000, seed=20261222)
        r2 = cch.spearman_with_perm(xs, ys, b_perms=1000, seed=20261222)
        self.assertEqual(r1["hits"], r2["hits"])
        self.assertEqual(r1["rho"], r2["rho"])


class TestCCHFreezeAndResultsIntegrity(unittest.TestCase):
    def test_freeze_spec_sha256_locks_valid(self) -> None:
        errors = cch.verify_freeze_spec(cch.FREEZE_SPEC_PATH)
        self.assertEqual(errors, [])

    def test_wb_partition_disjoint_168(self) -> None:
        countries, _ = cch.load_wb_panel(cch.WB_ZIP_PATH)
        ensembles = cch.build_wb_ensembles(countries)
        self.assertEqual(len(countries), 168)
        self.assertEqual(len(ensembles), 42)
        members = [u for e in ensembles for u in e["members"]]
        self.assertEqual(len(members), 168)
        self.assertEqual(len(set(members)), 168)
        self.assertEqual(sum(1 for e in ensembles if e["stratum_type"] == "within"), 21)
        self.assertEqual(sum(1 for e in ensembles if e["stratum_type"] == "cross"), 21)

    def test_results_json_exact_fields_match_replay(self) -> None:
        self.assertTrue(cch.RESULTS_JSON_PATH.exists())
        saved = json.loads(cch.RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        # Replay with fast b_perms=200 to verify all exact Fraction/Decimal/Wilcoxon/rho fields
        # (full 100,000-perm exact byte replay is verified via `analyze.py --check`)
        replayed = cch.build_full_report(b_perms=200)
        self.assertEqual(saved["freeze_spec_sha256"], replayed["freeze_spec_sha256"])
        la_s = saved["leg_a_primary"]
        la_r = replayed["leg_a_primary"]
        self.assertEqual(la_s["gate_g0"], la_r["gate_g0"])
        self.assertEqual(la_s["portfolio_summary"], la_r["portfolio_summary"])
        self.assertEqual(la_s["shock_years_top_quartile"], la_r["shock_years_top_quartile"])
        self.assertEqual(la_s["h1_crossed_context"]["h1c_he_beats_mono_wilcoxon"], la_r["h1_crossed_context"]["h1c_he_beats_mono_wilcoxon"])
        self.assertEqual(la_s["h1_crossed_context"]["portfolio_head_to_head"], la_r["h1_crossed_context"]["portfolio_head_to_head"])
        self.assertEqual(la_s["h1_crossed_context"]["h1a_raw_spearman_cci_quad_vs_delta_D"]["rho"], la_r["h1_crossed_context"]["h1a_raw_spearman_cci_quad_vs_delta_D"]["rho"])
        self.assertEqual(la_s["h1_crossed_context"]["h1b_partial_spearman_ctrl_var_fail"]["rho"], la_r["h1_crossed_context"]["h1b_partial_spearman_ctrl_var_fail"]["rho"])
        self.assertEqual(la_s["h2_collapse_wall"]["h2b_1_shock_vs_normal_he_shortfall"], la_r["h2_collapse_wall"]["h2b_1_shock_vs_normal_he_shortfall"])
        self.assertEqual(la_s["h2_collapse_wall"]["h2b_2_shock_vs_normal_joint_collapse"], la_r["h2_collapse_wall"]["h2b_2_shock_vs_normal_joint_collapse"])
        self.assertEqual(la_s["h2_collapse_wall"]["h2b_3_worst_shock_year_collapse"], la_r["h2_collapse_wall"]["h2b_3_worst_shock_year_collapse"])
        self.assertEqual(la_s["ensembles"], la_r["ensembles"])
        self.assertEqual(saved["leg_b_secondary_ecological"]["pairs"], replayed["leg_b_secondary_ecological"]["pairs"])


if __name__ == "__main__":
    unittest.main()
