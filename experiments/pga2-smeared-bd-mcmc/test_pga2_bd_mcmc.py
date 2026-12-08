#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unit tests for `PGA2` (`Route 2A`)."""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import smeared_bd_mcmc_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


def _naive_bd_action(out_m: list[int], in_m: list[int], variant: str) -> float:
    """Reference O(N^3) dense-loop implementation for differential testing."""
    n = len(out_m)
    rel = [[bool((out_m[i] >> j) & 1) for j in range(n)] for i in range(n)]
    if variant == "bare":
        n0 = n1 = n2 = 0
        for u in range(n):
            for v in range(n):
                if not rel[u][v]:
                    continue
                k = sum(1 for w in range(n) if rel[u][w] and rel[w][v])
                if k == 0:
                    n0 += 1
                elif k == 1:
                    n1 += 1
                elif k == 2:
                    n2 += 1
        return float(n - 2 * n0 + 4 * n1 - 2 * n2)

    eps = float(variant.split("_", 1)[1])
    if eps == 0.0:
        return 0.0
    om = 1.0 - eps
    total = 0.0
    for u in range(n):
        for v in range(n):
            if not rel[u][v]:
                continue
            k = sum(1 for w in range(n) if rel[u][w] and rel[w][v])
            total += (om ** k) * (
                1.0
                - 2.0 * eps * k / om
                + (eps * eps * k * (k - 1)) / (2.0 * om * om)
            )
    return 2.0 * eps * (n - 2.0 * eps * total)


class PGA2BDMCMCTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)

    def test_exact_bd_actions_and_naive_equivalence(self) -> None:
        out_kr10, in_kr10 = lab.make_kr2_crystal(10)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr10, in_kr10, "bare"), -40.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr10, in_kr10, "eps_0.00"), 0.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr10, in_kr10, "eps_0.25"), -1.25, places=12)

        out_kr12, in_kr12 = lab.make_kr2_crystal(12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr12, in_kr12, "bare"), -60.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr12, in_kr12, "eps_0.25"), -3.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr12, in_kr12, "eps_0.50"), -24.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr12, in_kr12, "eps_0.75"), -63.0, places=12)

        posets = [
            lab.make_antichain(12),
            lab.make_kr2_crystal(12),
            lab.make_kr3_crystal(12),
            lab.make_chain_1d(12),
            lab.sprinkle_2d_diamond(12, seed=99),
        ]
        for out_m, in_m in posets:
            self.assertTrue(lab.verify_poset_axioms(out_m, in_m))
            for variant in ("bare", "eps_0.00", "eps_0.25", "eps_0.50", "eps_0.75"):
                fast = lab.bd_action_from_bitmasks(out_m, in_m, variant)
                slow = _naive_bd_action(out_m, in_m, variant)
                self.assertAlmostEqual(fast, slow, places=11, msg=variant)

    def test_incremental_delta_s_and_poset_axioms_along_moves(self) -> None:
        n = 12
        rng = random.Random(2026)
        for variant in ("bare", "eps_0.25", "eps_0.50", "eps_0.75"):
            out_m, in_m = lab.make_antichain(n)
            f_table, coeff = lab.make_f_table(n, variant)
            cur_s = lab.bd_action_from_bitmasks(out_m, in_m, variant)
            for step in range(400):
                u = rng.randrange(n)
                v = rng.randrange(n - 1)
                if v >= u:
                    v += 1
                bit_v = 1 << v
                if out_m[u] & bit_v:
                    if (out_m[u] & in_m[v]) == 0:
                        bit_u = 1 << u
                        out_m[u] ^= bit_v
                        in_m[v] ^= bit_u
                        cur_s -= lab._delta_s_add_link(out_m, in_m, u, v, f_table, coeff)
                else:
                    if (
                        (out_m[v] & (1 << u)) == 0
                        and (in_m[u] & ~in_m[v]) == 0
                        and (out_m[v] & ~out_m[u]) == 0
                    ):
                        cur_s += lab._delta_s_add_link(out_m, in_m, u, v, f_table, coeff)
                        out_m[u] |= bit_v
                        in_m[v] |= 1 << u
                if step % 40 == 0:
                    self.assertTrue(lab.verify_poset_axioms(out_m, in_m))
                    exact_s = lab.bd_action_from_bitmasks(out_m, in_m, variant)
                    self.assertAlmostEqual(cur_s, exact_s, places=11, msg=variant)

    def test_myrheim_meyer_and_fibersplit_order_parameters(self) -> None:
        self.assertAlmostEqual(lab.myrheim_meyer_dim(1.0), 1.0, places=6)
        self.assertAlmostEqual(lab.myrheim_meyer_dim(0.5), 2.0, places=5)
        self.assertAlmostEqual(lab.myrheim_meyer_dim(8.0 / 35.0), 3.0, places=5)
        self.assertAlmostEqual(lab.myrheim_meyer_dim(0.1), 4.0, places=5)

        refs = lab.compute_reference_ensembles([12, 16, 20], n_sprinklings=25)
        for n_str in ("12", "16", "20"):
            kr2 = refs[n_str]["kr2"]
            d2 = refs[n_str]["diamond_2d"]
            self.assertLess(abs(kr2["d_mm"] - d2["mean_d_mm"]), 0.25)
            self.assertEqual(kr2["link_to_comp"], 1.0)
            self.assertEqual(kr2["var_k"], 0.0)
            self.assertEqual(kr2["manifold_2d_flag"], 0.0)
            self.assertGreaterEqual(d2["mean_h_norm"], 1.20)
            self.assertLessEqual(d2["mean_link_to_comp"], 0.65)
            self.assertGreaterEqual(d2["mean_var_k"], 1.50)

    def test_deterministic_mcmc_smoke(self) -> None:
        r1 = lab.run_bd_mcmc(n=12, beta=1.5, variant="eps_0.25", sweeps=40, burn_in=20, seed=7)
        r2 = lab.run_bd_mcmc(n=12, beta=1.5, variant="eps_0.25", sweeps=40, burn_in=20, seed=7)
        self.assertEqual(r1, r2)
        self.assertGreater(r1["acceptance_rate"], 0.10)
        self.assertLess(r1["kr_fraction"], 0.50)

    def test_frozen_results_match_preregistration_verbatim(self) -> None:
        prereg_bytes = (HERE / "preregistered_predictions.json").read_bytes()
        expected_sha = hashlib.sha256(prereg_bytes).hexdigest()
        prereg = json.loads(prereg_bytes.decode("utf-8"))
        results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertTrue(results["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(results["preregistered_predictions_sha256"], expected_sha)
        self.assertIn(expected_sha, results_md)
        self.assertLess(results["elapsed_seconds"], 15.0)
        self.assertEqual(len(results["scored_predictions"]), len(prereg["predictions"]))

        recomputed_verdicts = lab.evaluate_predictions(
            results["reference_ensembles"],
            results["mcmc_grid"],
            prereg["parameter_grid"]["poset_sizes_N"],
        )
        self.assertEqual(results["verdicts"], recomputed_verdicts)
        self.assertEqual(
            results["verdicts"],
            {
                "P_FS_1": "SUPPORTED",
                "P_SM_1": "SUPPORTED",
                "P_SM_2": "DEFEATED",
                "P_SM_3": "DEFEATED",
                "P_SM_4": "SUPPORTED",
                "P_SM_5": "DEFEATED",
            },
        )
        self.assertEqual(results["supported_count"], 3)
        self.assertEqual(results["defeated_count"], 3)


if __name__ == "__main__":
    unittest.main()
