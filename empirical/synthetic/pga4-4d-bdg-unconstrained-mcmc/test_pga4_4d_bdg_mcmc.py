#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unit tests for PGA4 Track 2A."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import causalset_4d_bdg_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


class PGA4CausalSet4DBDGTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)

    def test_c99_kernel_bit_for_bit_agreement_12_and_16(self) -> None:
        report = lab.verify_kernel_bit_for_bit((12, 16))
        self.assertTrue(report["exact_match"])
        self.assertLess(report["max_action_abs_diff"], 1e-12)
        self.assertLess(report["max_delta_s_abs_diff"], 1e-12)
        self.assertGreaterEqual(report["checked_cases"], 40)

    def test_128bit_upper_word_n96_and_exact_poset_identities(self) -> None:
        # N=96 exercises hi uint64_t bits 64..95
        om96, im96 = lab.make_kr2_crystal(96)
        self.assertTrue(lab.verify_poset_axioms(om96, im96))
        obs96 = lab.measure_poset_observables(om96, im96)
        self.assertEqual(int(round(obs96["n0"])), 48 * 48)
        self.assertEqual(int(round(obs96["height"])), 2)
        self.assertAlmostEqual(obs96["s_bd4_bare"], 96.0 - 48.0 * 48.0, places=12)
        self.assertAlmostEqual(obs96["s_bd4_eps_0.25"], 0.5 * (96.0 - 0.25 * 48.0 * 48.0), places=12)

        # 1D chain exact identity: S_BD4_bare(C_N) = N - 1 for N >= 4
        ch24_o, ch24_i = lab.make_chain_1d(24)
        self.assertAlmostEqual(lab.c_bd4_action(ch24_o, ch24_i, "bare"), 23.0, places=12)

        # k=1 and k=2 bottlenecks
        k1_o, k1_i = lab.make_k1_bottleneck(24)
        k1_obs = lab.measure_poset_observables(k1_o, k1_i)
        self.assertEqual(int(round(k1_obs["height"])), 3)
        self.assertEqual(int(round(k1_obs["n1"])), 11 * 12)
        self.assertGreater(k1_obs["s_bd4_bare"], 1000.0)

        k2_o, k2_i = lab.make_k2_bottleneck(24)
        k2_obs = lab.measure_poset_observables(k2_o, k2_i)
        self.assertEqual(int(round(k2_obs["height"])), 4)
        self.assertEqual(int(round(k2_obs["n2"])), 11 * 11)
        self.assertLess(k2_obs["s_bd4_bare"], -1500.0)
        self.assertGreater(k2_obs["s_bd4_eps_0.25"], 30.0)

    def test_p2d6_sparse_bipartite_witness_exactness(self) -> None:
        for n, target_n0 in ((24, 24), (48, 87), (64, 156), (96, 280)):
            wo, wi = lab.make_sparse_bipartite_witness(n, target_n0)
            self.assertTrue(lab.verify_poset_axioms(wo, wi))
            obs = lab.measure_poset_observables(wo, wi)
            self.assertEqual(int(round(obs["n0"])), target_n0)
            self.assertEqual(int(round(obs["height"])), 2)
            self.assertEqual(int(round(obs["n1"])), 0)
            self.assertEqual(int(round(obs["n2"])), 0)
            self.assertEqual(int(round(obs["n3"])), 0)
            self.assertAlmostEqual(obs["link_to_comp"], 1.0, places=12)
            self.assertEqual(obs["var_k"], 0.0)

    def test_deterministic_pt_and_transdim_detailed_balance(self) -> None:
        r1 = lab.run_unconstrained_pt(
            n=24, betas=[0.0, 0.5, 1.5], convention="loomis_carlip_link",
            init_mode="kr2", burn_in=20, sweeps=30, sample_stride=2, seed=1234,
        )
        r2 = lab.run_unconstrained_pt(
            n=24, betas=[0.0, 0.5, 1.5], convention="loomis_carlip_link",
            init_mode="kr2", burn_in=20, sweeps=30, sample_stride=2, seed=1234,
        )
        self.assertEqual(r1, r2)
        self.assertLess(r1["1.5"]["kr_fraction"], 0.25)

        # Trans-dimensional beta=0 uniform detailed balance over d in {1,2,3,4}
        td = lab.run_transdim_pt(
            n=16, betas=[0.0], convention="flipped_eps_0.25",
            init_dim=2, allow_dim_change=True, dim_moves_per_sweep=6,
            burn_in=40, sweeps=240, sample_stride=1, seed=77,
        )
        df = td["0.0"]["dim_frac"]
        for d_key in ("1", "2", "3", "4"):
            self.assertLess(abs(df[d_key] - 0.25), 0.08, f"dim={d_key} frac={df[d_key]}")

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

        recomputed = lab.evaluate_predictions(
            results["kernel_check"],
            results["reference_ensembles"],
            results["p2d6_witnesses"],
            results["unconstrained_pt_grid"],
            results["hysteresis_grid"],
            results["transdim_grid"],
            prereg,
        )
        self.assertEqual(results["verdicts"], recomputed)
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
