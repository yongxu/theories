#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unit tests for `PGA3` (`Route 2A`)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import pga3_2d_order_mcmc_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


def _naive_bd_action(out_m: list[int], variant: str) -> float:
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
    if eps == 1.0:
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
        return float(2 * (n - 2 * n0 + 4 * n1 - 2 * n2))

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


class PGA3Omega2DMCMCTests(unittest.TestCase):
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
        out_kr16, in_kr16 = lab.make_kr2_crystal(16)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr16, in_kr16, "bare"), -112.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr16, in_kr16, "eps_0.25"), -8.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr16, in_kr16, "eps_0.50"), -48.0, places=12)
        self.assertAlmostEqual(lab.bd_action_from_bitmasks(out_kr16, in_kr16, "eps_1.00"), -224.0, places=12)

        posets = [
            lab.make_antichain(14),
            lab.make_kr2_crystal(14),
            lab.make_kr3_crystal(14),
            lab.make_chain_1d(14),
            lab.sprinkle_2d_diamond(14, seed=99),
        ]
        for out_m, in_m in posets:
            self.assertTrue(lab.verify_poset_axioms(out_m, in_m))
            for variant in ("bare", "eps_0.00", "eps_0.25", "eps_0.50", "eps_1.00"):
                fast = lab.bd_action_from_bitmasks(out_m, in_m, variant)
                slow = _naive_bd_action(out_m, variant)
                self.assertAlmostEqual(fast, slow, places=11, msg=variant)

    def test_omega_2d_adjacent_swap_exactness_and_poset_invariants(self) -> None:
        n = 16
        rng = random.Random(202612)
        for variant in ("bare", "eps_0.25", "eps_0.50", "eps_1.00"):
            order1, order2, rank1, rank2 = lab.init_total_orders(n, "diamond_2d", rng)
            out_m, in_m = lab.poset_from_total_orders(rank1, rank2)
            f_table, coeff = lab.make_f_table(n, variant)
            cur_s = lab.bd_action_from_bitmasks(out_m, in_m, variant)
            for step in range(400):
                c = rng.randrange(2)
                pos = rng.randrange(n - 1)
                if c == 0:
                    ok, ds = lab.step_omega_2d_adjacent_swap(
                        order1, rank1, rank2, out_m, in_m, pos, 0.2, f_table, coeff, rng
                    )
                else:
                    ok, ds = lab.step_omega_2d_adjacent_swap(
                        order2, rank2, rank1, out_m, in_m, pos, 0.2, f_table, coeff, rng
                    )
                if ok:
                    cur_s += ds
                if step % 25 == 0:
                    rebuilt_out, rebuilt_in = lab.poset_from_total_orders(rank1, rank2)
                    self.assertEqual(out_m, rebuilt_out)
                    self.assertEqual(in_m, rebuilt_in)
                    self.assertTrue(lab.verify_poset_axioms(out_m, in_m))
                    exact_s = lab.bd_action_from_bitmasks(out_m, in_m, variant)
                    self.assertAlmostEqual(cur_s, exact_s, places=10, msg=variant)

    def test_unconstrained_incremental_n0_and_delta_s(self) -> None:
        n = 14
        rng = random.Random(8881)
        for variant in ("bare", "eps_0.25", "eps_1.00"):
            out_m, in_m = lab.make_antichain(n)
            f_table, coeff = lab.make_f_table(n, variant)
            cur_s = lab.bd_action_from_bitmasks(out_m, in_m, variant)
            cur_n0 = lab.count_links_from_bitmasks(out_m, in_m)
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
                        ds, dn0 = lab.delta_s_and_n0_add_link(out_m, in_m, u, v, f_table, coeff)
                        cur_s -= ds
                        cur_n0 -= dn0
                else:
                    if (
                        (out_m[v] & (1 << u)) == 0
                        and (in_m[u] & ~in_m[v]) == 0
                        and (out_m[v] & ~out_m[u]) == 0
                    ):
                        ds, dn0 = lab.delta_s_and_n0_add_link(out_m, in_m, u, v, f_table, coeff)
                        out_m[u] |= bit_v
                        in_m[v] |= 1 << u
                        cur_s += ds
                        cur_n0 += dn0
                if step % 40 == 0:
                    self.assertTrue(lab.verify_poset_axioms(out_m, in_m))
                    self.assertEqual(cur_n0, lab.count_links_from_bitmasks(out_m, in_m))
                    self.assertAlmostEqual(
                        cur_s,
                        lab.bd_action_from_bitmasks(out_m, in_m, variant),
                        places=10,
                        msg=variant,
                    )

    def test_expected_2d_links_and_deterministic_mcmc_smoke(self) -> None:
        self.assertAlmostEqual(lab.expected_2d_diamond_links(2), 0.5, places=12)
        self.assertAlmostEqual(lab.expected_2d_diamond_links(3), 4.0 / 3.0, places=12)
        # Exact enumeration over all S_4 permutations (24 states) for N=4:
        import itertools
        total_n0 = 0
        for perm in itertools.permutations(range(4)):
            rank1 = [0, 1, 2, 3]
            rank2 = list(perm)
            om, im = lab.poset_from_total_orders(rank1, rank2)
            total_n0 += lab.count_links_from_bitmasks(om, im)
        self.assertAlmostEqual(lab.expected_2d_diamond_links(4), total_n0 / 24.0, places=12)
        self.assertAlmostEqual(lab.expected_2d_diamond_links(16), 25.4724, places=3)

        r1 = lab.run_omega_2d_mcmc(
            n=16, beta=1.0, variant="eps_0.25", sweeps=30, burn_in=20, seed=7, init_mode="antichain"
        )
        r2 = lab.run_omega_2d_mcmc(
            n=16, beta=1.0, variant="eps_0.25", sweeps=30, burn_in=20, seed=7, init_mode="antichain"
        )
        self.assertEqual(r1, r2)
        self.assertGreater(r1["acceptance_rate"], 0.50)
        self.assertLess(r1["kr_fraction"], 0.10)

        u1 = lab.run_unconstrained_mcmc(
            n=16, beta=1.5, variant="eps_0.25", lam_link=4.0, sweeps=30, burn_in=20, seed=9
        )
        u2 = lab.run_unconstrained_mcmc(
            n=16, beta=1.5, variant="eps_0.25", lam_link=4.0, sweeps=30, burn_in=20, seed=9
        )
        self.assertEqual(u1, u2)

    def test_frozen_results_match_preregistration_verbatim(self) -> None:
        prereg_bytes = (HERE / "preregistered_predictions.json").read_bytes()
        expected_sha = hashlib.sha256(prereg_bytes).hexdigest()
        prereg = json.loads(prereg_bytes.decode("utf-8"))
        results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertTrue(results["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(results["preregistered_predictions_sha256"], expected_sha)
        self.assertIn(expected_sha, results_md)
        self.assertEqual(len(results["scored_predictions"]), len(prereg["predictions"]))

        recomputed_verdicts = lab.evaluate_predictions(
            results["reference_ensembles"],
            results["omega_2d_grid"],
            results["dual_start_hysteresis"],
            results["unconstrained_link_budget_grid"],
            prereg["parameter_grid"]["poset_sizes_N"],
        )
        self.assertEqual(results["verdicts"], recomputed_verdicts)
        self.assertEqual(
            results["supported_count"] + results["defeated_count"],
            len(prereg["predictions"]),
        )
        for row in results["scored_predictions"]:
            self.assertIn(row["verdict"], ("SUPPORTED", "DEFEATED"))
            self.assertIn(row["id"], results_md)
            self.assertIn(row["verdict"], results_md)


if __name__ == "__main__":
    unittest.main()
