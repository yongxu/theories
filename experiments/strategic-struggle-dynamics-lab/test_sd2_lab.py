"""Unittest, freeze-integrity, and hygiene suite for Row `SD2` Deep-Water Strategic Struggle Lab.

Run:
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/strategic-struggle-dynamics-lab -v

Strictly `-B -O` safe: zero bare `assert` statements, zero home-path literals.
"""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_sd2  # noqa: E402

PYTHON_FILES: tuple[str, ...] = ("sim_sd2.py", "test_sd2_lab.py")
ALL_FILES: tuple[str, ...] = (
    "PRE-REGISTRATION-SD2.md",
    "sim_sd2.py",
    "test_sd2_lab.py",
    "RESULTS-SD2.md",
    "results_sd2.json",
)


class SD2HygieneAndFreezeIntegrityTests(unittest.TestCase):
    def test_zero_bare_asserts_and_zero_home_paths(self) -> None:
        needle = "/" + "Users" + "/"
        for fname in PYTHON_FILES:
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert in {fname}: {bare_asserts}")
        for fname in ALL_FILES:
            p = HERE / fname
            self.assertTrue(p.is_file(), f"Missing owned SD2 file: {fname}")
            self.assertNotIn(needle, p.read_text(encoding="utf-8"), f"Home path literal in {fname}")

    def test_sim_sd2_uses_stdlib_only(self) -> None:
        src = (HERE / "sim_sd2.py").read_text(encoding="utf-8")
        tree = ast.parse(src, filename="sim_sd2.py")
        imported: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imported.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.module is not None:
                imported.add(node.module.split(".")[0])
        non_stdlib = sorted(mod for mod in imported if mod not in sys.stdlib_module_names)
        self.assertEqual(non_stdlib, [], f"Non-stdlib imports in sim_sd2.py: {non_stdlib}")

    def test_prereg_freeze_and_hashes_match(self) -> None:
        parsed = sim_sd2.verify_prereg_config(HERE / "PRE-REGISTRATION-SD2.md")
        self.assertEqual(parsed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(len(sim_sd2.DEV_SEEDS), 20)
        self.assertEqual(len(sim_sd2.HELD_OUT_SEEDS), 80)
        self.assertEqual(set(sim_sd2.DEV_SEEDS) & set(sim_sd2.HELD_OUT_SEEDS), set())
        sim_sha = hashlib.sha256((HERE / "sim_sd2.py").read_bytes()).hexdigest()
        prereg_text = (HERE / "PRE-REGISTRATION-SD2.md").read_text(encoding="utf-8")
        results_md = (HERE / "RESULTS-SD2.md").read_text(encoding="utf-8")
        committed = json.loads((HERE / "results_sd2.json").read_text(encoding="utf-8"))
        self.assertIn(sim_sha, prereg_text)
        self.assertIn(sim_sha, results_md)
        self.assertEqual(committed["sim_sd2_py_sha256"], sim_sha)
        self.assertEqual(committed["frozen_config_sha256"], sim_sd2.FROZEN_CONFIG_SHA256)


class SD2ReproducibilityAndMechanismTests(unittest.TestCase):
    def test_heldout_deterministic_and_matches_committed_results(self) -> None:
        committed = json.loads((HERE / "results_sd2.json").read_text(encoding="utf-8"))
        run_a = sim_sd2.evaluate_suite(sim_sd2.HELD_OUT_SEEDS)
        run_b = sim_sd2.evaluate_suite(sim_sd2.HELD_OUT_SEEDS)
        self.assertEqual(run_a, run_b)
        run_a["sim_sd2_py_sha256"] = committed["sim_sd2_py_sha256"]
        self.assertEqual(committed, run_a)
        self.assertEqual(committed["criteria_passed"], 9)
        self.assertEqual(committed["criteria_total"], 9)
        self.assertEqual(committed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_sd5_united_front_walls_and_lianheng_ordering(self) -> None:
        left_wall = sim_sd2.run_sd5_united_front(0.0, 0.22, 93001)
        feasible = sim_sd2.run_sd5_united_front(0.44, 0.22, 93001)
        right_wall = sim_sd2.run_sd5_united_front(0.80, 0.22, 93001)
        self.assertTrue(left_wall["neglected_defected"])
        self.assertFalse(left_wall["survived_and_isolated"])
        self.assertTrue(feasible["survived_and_isolated"])
        self.assertFalse(right_wall["survived_and_isolated"])

        cheap = sim_sd2.run_sd5_lianheng_ordering("cheapest_pivot_first", 10.8, 93001)
        strong = sim_sd2.run_sd5_lianheng_ordering("strongest_first", 10.8, 93001)
        self.assertGreaterEqual(cheap["bribed_count"], strong["bribed_count"])

    def test_sd6_blotto_logistics_and_practice_probe(self) -> None:
        k5_conc = sim_sd2.run_sd6_blotto(5, "local_concentration", 0.72, 0.0, 93002)
        k5_unif = sim_sd2.run_sd6_blotto(5, "uniform_attacker", 0.72, 0.0, 93002)
        k5_mob = sim_sd2.run_sd6_blotto(5, "local_concentration", 0.72, 0.60, 93002)
        k7_conc = sim_sd2.run_sd6_blotto(7, "local_concentration", 0.72, 0.0, 93002)
        self.assertTrue(k5_conc["attacker_won"])
        self.assertFalse(k5_unif["attacker_won"])
        self.assertFalse(k5_mob["attacker_won"])
        self.assertTrue(k7_conc["attacker_won"])

        fav = sim_sd2.run_sd6_space_logistics(1.25, 0.13, 93002)
        cap = sim_sd2.run_sd6_space_logistics(1.25, 0.01, 93002)
        self.assertTrue(fav["victory"])
        self.assertTrue(cap["collapsed_p"])

        act_errs = [sim_sd2.run_sd6_practice_probe("active_practice_probe", 0.18, s)["error"] for s in range(93001, 93021)]
        pas_errs = [sim_sd2.run_sd6_practice_probe("passive_fibersplit", 0.18, s)["error"] for s in range(93001, 93021)]
        self.assertLess(sum(act_errs) / len(act_errs), sum(pas_errs) / len(pas_errs))

    def test_sd7_signaling_brinkmanship_and_coupled_ooda(self) -> None:
        low_sig = sim_sd2.run_sd7_bayesian_signaling(0.40, 93003)
        high_sig = sim_sd2.run_sd7_bayesian_signaling(1.65, 93003)
        self.assertGreater(high_sig["separating_rate"], low_sig["separating_rate"])

        q0 = sim_sd2.run_sd7_brinkmanship(0.00, 93003)
        q_peak = sim_sd2.run_sd7_brinkmanship(0.24, 93003)
        q_high = sim_sd2.run_sd7_brinkmanship(0.82, 93003)
        self.assertGreater(q_peak["mean_payoff"], q0["mean_payoff"])
        self.assertGreater(q_peak["mean_payoff"], q_high["mean_payoff"])
        self.assertGreater(q_high["ruin_rate"], q_peak["ruin_rate"])

        ung = sim_sd2.run_sd7_coupled_ooda("unguarded_stale_ooda", 6, 93003)
        grd = sim_sd2.run_sd7_coupled_ooda("invariant_fallback_guard", 6, 93003)
        self.assertGreater(ung["catastrophe_rate"], grd["catastrophe_rate"])

    def test_sd8_endogenous_selection_vs_airgap_and_over_shield_wall(self) -> None:
        unsh = sim_sd2.run_sd8_wartime_selection("unshielded_replicator", 0.95, 93004)
        shld = sim_sd2.run_sd8_wartime_selection("airgap_shielded_sunset", 0.95, 93004)
        over_sh = sim_sd2.run_sd8_wartime_selection("airgap_shielded_sunset", 1.05, 93004, shield_floor_override=0.62)
        self.assertTrue(unsh["error_eroded"])
        self.assertTrue(unsh["post_shock_collapsed"])
        self.assertTrue(shld["war_survived"])
        self.assertFalse(shld["post_shock_collapsed"])
        self.assertFalse(over_sh["war_survived"])


if __name__ == "__main__":
    unittest.main()
