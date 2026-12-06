#!/usr/bin/env python3
"""Unit, mechanism, phase-transition, and -B -O safety tests for ISW1 empirical stress lab.

Pure Python stdlib, strictly `-B -O`-safe (zero bare `assert` statements).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_trial  # noqa: E402
import sim  # noqa: E402


class TestIntersubjectiveScopeWideningLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.summary = run_trial.run_all()
        cls.by_regime = {r["regime"]: r for r in cls.summary["regimes"]}

    def test_no_bare_asserts_or_home_paths(self) -> None:
        forbidden_prefix = "/" + "Users/"
        for py_file in sorted(HERE.glob("*.py")):
            src = py_file.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, src, f"Home path leak in {py_file.name}")
            tree = ast.parse(src, filename=py_file.name)
            bare_asserts = [
                node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)
            ]
            self.assertEqual(bare_asserts, [], f"Bare assert in {py_file.name}: {bare_asserts}")

        for doc_file in [HERE / "README.md", HERE / "results" / "summary.json"]:
            self.assertNotIn(forbidden_prefix, doc_file.read_text(encoding="utf-8"))

    def test_lexicon_symmetry_and_anti_vacuity(self) -> None:
        sym = sim.SharedLexicon(role_symmetric=True, self_anchored=True)
        self.assertEqual(sym.recognized_parties(), ("agentA", "agentB", "thirdC"))

        asym = sim.SharedLexicon(role_symmetric=False, self_anchored=True)
        self.assertEqual(asym.recognized_parties(), ("agentA", "agentB"))
        self.assertFalse(asym.classify("thirdC", "substrateDrain"))

        cold = sim.SharedLexicon(role_symmetric=True, self_anchored=False)
        self.assertEqual(cold.recognized_parties(), ())

    def test_calibration_seeds_ferry_and_trauma_wall(self) -> None:
        for seed in run_trial.CALIBRATION_SEEDS:
            open_ep = sim.simulate_episode(sim.REGIME_BY_NAME["open_coformation"], seed=seed, steps=200)
            self.assertTrue(open_ep["ferry_safe"])
            self.assertTrue(open_ep["scope_widened"])
            self.assertTrue(open_ep["thirdC_survived"])

            trauma_ep = sim.simulate_episode(
                sim.REGIME_BY_NAME["wall2_trauma_overload"], seed=seed, steps=200
            )
            self.assertFalse(trauma_ep["port_open"])
            self.assertFalse(trauma_ep["ferry_safe"])
            self.assertFalse(trauma_ep["scope_widened"])

    def test_determinism_and_seed_horizon_requirements(self) -> None:
        second = run_trial.run_all()
        self.assertEqual(self.summary, second)
        self.assertGreaterEqual(self.summary["steps_per_seed"], 200)
        for r in self.summary["regimes"]:
            self.assertGreaterEqual(r["seed_count"], 20)
            self.assertGreaterEqual(r["steps_per_seed"], 200)
        self.assertTrue(self.summary["all_preregistered_matched"])

    def test_six_regimes_preregistered_outcomes(self) -> None:
        r0 = self.by_regime["open_coformation"]
        self.assertEqual(r0["verdict"], "SUPPORTED")
        self.assertEqual(r0["thirdC_survival_rate"], 1.0)
        self.assertEqual(r0["scope_widened_rate"], 1.0)
        self.assertEqual(r0["agency_preserved_rate"], 1.0)
        self.assertLessEqual(r0["hypocrisy_invasion_rate"], 0.05)

        r1 = self.by_regime["wall1_propaganda_asymmetric"]
        self.assertEqual(r1["verdict"], "DEFEATED_WALL_1_PROPAGANDA")
        self.assertEqual(r1["thirdC_survival_rate"], 0.0)
        self.assertEqual(r1["scope_widened_rate"], 0.0)
        self.assertGreaterEqual(r1["dyadic_harmony_mean"], 0.90)

        r2 = self.by_regime["wall2_trauma_overload"]
        self.assertEqual(r2["verdict"], "DEFEATED_WALL_2_TRAUMA")
        self.assertEqual(r2["port_open_rate"], 0.0)
        self.assertEqual(r2["ferry_safe_rate"], 0.0)
        self.assertEqual(r2["scope_widened_rate"], 0.0)

        r3 = self.by_regime["wall3_cult_zero_slack"]
        self.assertEqual(r3["verdict"], "DEFEATED_WALL_3_CULT_ZERO_SLACK")
        self.assertEqual(r3["agency_preserved_rate"], 0.0)
        self.assertEqual(r3["ferry_safe_rate"], 0.0)
        self.assertEqual(r3["thirdC_survival_rate"], 1.0)

        r4 = self.by_regime["wall4_echo_chamber"]
        self.assertEqual(r4["verdict"], "DEFEATED_WALL_4_ECHO_CHAMBER")
        self.assertGreaterEqual(r4["dyadic_harmony_mean"], 0.90)
        self.assertEqual(r4["public_discourse_audit_pass_rate"], 0.0)
        self.assertEqual(r4["thirdC_survival_rate"], 0.0)

        r5 = self.by_regime["wall5_hypocrisy_invasion"]
        self.assertEqual(r5["verdict"], "DEFEATED_WALL_5_HYPOCRISY_INVASION")
        self.assertEqual(r5["public_discourse_audit_pass_rate"], 1.0)
        self.assertEqual(r5["hypocrisy_invasion_rate"], 1.0)
        self.assertEqual(r5["thirdC_survival_rate"], 0.0)

    def test_wall5_phase_transition_grid_and_effort_ratio(self) -> None:
        grid = self.summary["wall5_phase_grid"]
        self.assertEqual(grid["grid_shape"], [4, 5])
        self.assertEqual(grid["cell_count"], 20)
        self.assertEqual(grid["theory_match_count"], 20)
        self.assertEqual(grid["theory_match_rate"], 1.0)
        for cell in grid["cells"]:
            self.assertEqual(cell["public_discourse_audit_pass_rate"], 1.0)

        sweep = self.summary["effort_ratio_discrete_sweep"]
        self.assertEqual(sweep["theoretical_m_star"], 3)
        by_m = {row["m_ports"]: row for row in sweep["rows"]}
        self.assertLessEqual(by_m[2]["effort_ratio"], 1.0)
        self.assertGreater(by_m[3]["effort_ratio"], 1.0)
        self.assertGreater(by_m[2]["hypocrisy_invasion_rate"], by_m[3]["hypocrisy_invasion_rate"])
        self.assertEqual(by_m[5]["hypocrisy_invasion_rate"], 0.0)
        self.assertEqual(by_m[5]["thirdC_survival_rate"], 1.0)

    def test_saved_summary_matches_live_run(self) -> None:
        summary_path = HERE / "results" / "summary.json"
        self.assertTrue(summary_path.is_file(), "results/summary.json must exist")
        loaded = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(loaded, self.summary)


if __name__ == "__main__":
    unittest.main()
