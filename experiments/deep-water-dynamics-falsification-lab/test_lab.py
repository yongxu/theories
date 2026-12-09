#!/usr/bin/env python3
"""Unit & integrity suite for `deep-water-dynamics-falsification-lab` (`-B -O -W error` clean)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import re
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_experiment  # noqa: E402

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "profitable", "revenue", "tax", "taxes",
    "money", "dollar", "dollars", "pay", "pays", "paid", "paying", "payment", "payments",
    "spend", "spends", "spending", "spent", "accounting", "credit", "credits", "credited",
    "crediting", "fee", "fees", "fund", "funds", "funded", "funding",
})


class TestDeepWaterDynamicsFalsificationLab(unittest.TestCase):
    def test_01_hygiene_no_bare_assert_stdlib_only_no_home_or_market_words(self) -> None:
        self.assertTrue(run_experiment.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(run_experiment.DYNAMICS_GUARDED_ORIENTATION_OPEN)
        home_users = "/" + "Users" + "/"
        home_linux = "/" + "home" + "/"
        allowed_modules = set(sys.stdlib_module_names) | {"run_experiment"}
        checked_paths = (
            "spec.json",
            "run_experiment.py",
            "test_lab.py",
            "README.md",
            "results/summary.json",
        )
        for rel in checked_paths:
            path = HERE / rel
            self.assertTrue(path.exists(), f"Expected artifact missing: {rel}")
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(home_users, txt, f"Home path leaked in {rel}")
            self.assertNotIn(home_linux, txt, f"Home path leaked in {rel}")
            if rel != "test_lab.py":
                tokens = set(re.findall(r"[A-Za-z]+", txt.lower()))
                mkt_hits = sorted(tokens & MARKET_WORDS)
                self.assertEqual(mkt_hits, [], f"Forbidden exchange-metric words in {rel}: {mkt_hits}")
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Bare assert found in {rel}")
                for node in ast.walk(tree):
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            top = alias.name.split(".")[0]
                            self.assertIn(top, allowed_modules, f"Non-stdlib import {top} in {rel}")
                    elif isinstance(node, ast.ImportFrom) and node.module is not None:
                        top = node.module.split(".")[0]
                        self.assertIn(top, allowed_modules, f"Non-stdlib import {top} in {rel}")

    def test_02_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "spec.json"
        self.assertTrue(spec_path.exists(), "spec.json must exist")
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        self.assertTrue(spec["frozen"])
        self.assertEqual(run_experiment.canonical_spec_sha256(spec), spec["spec_sha256"])
        for rel, expected in spec["file_sha256"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"Hash mismatch on frozen {rel}")
        self.assertEqual(len(run_experiment.DEV_SEEDS), 20)
        self.assertEqual(len(run_experiment.HELD_OUT_SEEDS), 40)
        self.assertEqual(run_experiment.HELD_OUT_SEEDS[0], 91101)
        self.assertEqual(run_experiment.HELD_OUT_SEEDS[-1], 91140)
        self.assertTrue(set(run_experiment.DEV_SEEDS).isdisjoint(set(run_experiment.HELD_OUT_SEEDS)))

    def test_03_pillar1_markov_tur_mixing_and_quasipotential(self) -> None:
        p1 = run_experiment.run_pillar1_trial(1001)
        self.assertLessEqual(p1["stat_err"], run_experiment.THRESHOLDS["p1_stationary_tol"])
        self.assertLessEqual(p1["kirchhoff_err"], run_experiment.THRESHOLDS["p1_kirchhoff_tol"])
        self.assertTrue(p1["tur_satisfied"])
        self.assertLessEqual(p1["tur_ratio"], 1.0 + 1e-12)
        self.assertGreater(p1["sigma"], run_experiment.THRESHOLDS["p1_sigma_min"])
        self.assertEqual(round(p1["sigma_rev"], 12), 0.0)
        self.assertEqual(round(p1["j_d_rev"], 12), 0.0)
        self.assertTrue(p1["spectral_accel"])
        self.assertLess(p1["r_p"], p1["r_a"])
        self.assertTrue(p1["circulant_no_accel"])
        self.assertGreaterEqual(p1["r_p_circ"], p1["r_a_circ"])
        self.assertTrue(p1["quasipot_asym"])
        self.assertLess(p1["v_p_01"], p1["v_p_10"])
        self.assertAlmostEqual(p1["v_a_01"], p1["v_a_10"], places=12)

    def test_04_pillar2_langevin_saddle_veto_eos_and_window(self) -> None:
        det = run_experiment.run_pillar2_trial(1001, "P2_det_saddle_trap")
        self.assertFalse(det["escaped_saddle"])
        self.assertFalse(det["floor_breached"])

        cold = run_experiment.run_pillar2_trial(1001, "P2_wall_cold_temp")
        self.assertFalse(cold["escaped_saddle"])
        self.assertFalse(cold["floor_breached"])

        live = run_experiment.run_pillar2_trial(1001, "P2_live_langevin_veto")
        self.assertTrue(live["escaped_saddle"])
        self.assertTrue(live["in_pl_ball"])
        self.assertTrue(live["veto_guarded_order"])
        self.assertFalse(live["floor_breached"])
        self.assertLessEqual(live["girsanov_err"], run_experiment.THRESHOLDS["p2_girsanov_tol"])

        hot = run_experiment.run_pillar2_trial(1001, "P2_wall_hot_temp")
        self.assertTrue(hot["floor_breached"])
        self.assertFalse(hot["veto_guarded_order"])

        eos = run_experiment.run_pillar2_trial(1001, "P2_wall_eos_overshoot")
        self.assertGreater(eos["eta"], eos["eta_crit"])
        self.assertTrue(eos["floor_breached"])
        self.assertFalse(eos["veto_guarded_order"])

    def test_05_pillar3_dynamic_graph_budding_merge_and_oversplit(self) -> None:
        bud = run_experiment.run_pillar3_trial(1001, "P3_budding_guarded_viable")
        self.assertTrue(bud["all_valid"])
        self.assertTrue(bud["reserve_conserved"])
        self.assertLessEqual(bud["cut_err_split"], run_experiment.THRESHOLDS["p3_reserve_tol"])
        self.assertLessEqual(bud["perm_err"], run_experiment.THRESHOLDS["p3_perm_tol"])
        self.assertTrue(bud["tightened"])
        self.assertTrue(bud["merge_ok"])
        self.assertTrue(bud["daughters_viable"])
        self.assertTrue(bud["budding_ok"])

        over = run_experiment.run_pillar3_trial(1001, "P3_wall_oversplit_no_renewal")
        self.assertTrue(over["reserve_conserved"])
        self.assertTrue(over["floor_breached"])

        weak = run_experiment.run_pillar3_trial(1001, "P3_wall_weak_sibling")
        self.assertTrue(weak["dissociated"])
        self.assertAlmostEqual(weak["singleton_conductance_u1"], 1.0, places=12)

    def test_06_heldout_summary_reproducible_and_honest_boundaries(self) -> None:
        summary_path = HERE / "results" / "summary.json"
        readme_path = HERE / "README.md"
        self.assertTrue(summary_path.exists(), "results/summary.json must exist")
        self.assertTrue(readme_path.exists(), "README.md must exist")

        committed = json.loads(summary_path.read_text(encoding="utf-8"))
        recomputed = run_experiment.run_all_and_analyze()
        self.assertEqual(committed, recomputed)
        self.assertEqual(recomputed["n_per_arm"], 40)
        self.assertEqual(recomputed["seed_range"], [91101, 91140])
        self.assertTrue(recomputed["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertTrue(recomputed["DYNAMICS_GUARDED_ORIENTATION_OPEN"])
        self.assertTrue(recomputed["all_pre_registered_hypotheses_pass"])
        for hyp_outcome in recomputed["hypotheses_results"].values():
            self.assertEqual(hyp_outcome, "SUPPORTED")
        for claim_row in recomputed["naive_claims_evaluated"].values():
            self.assertEqual(claim_row["outcome"], "DEFEATED")

        readme_txt = readme_path.read_text(encoding="utf-8")
        self.assertIn(recomputed["spec_sha256"], readme_txt)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", readme_txt)
        self.assertIn("DYNAMICS_GUARDED_ORIENTATION_OPEN", readme_txt)


if __name__ == "__main__":
    unittest.main()
