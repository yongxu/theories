"""Unit, freeze-integrity, and held-out reproducibility tests for the FM2 Institutional Dynamics Lab.

Run: `python3 -B -O -W error -m unittest discover -s experiments/institutional-dynamics-lab -v`
Strictly `-B -O` safe: zero bare `assert` statements, zero absolute home paths.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

PYTHON_FILES = ("sim.py", "run_lab.py", "test_lab.py")
ALL_TEXT_FILES = ("FREEZE-SPEC.json", "PROTOCOL.md", "RESULTS.md", "results.json", *PYTHON_FILES)


def _close(a: object, b: object) -> bool:
    if isinstance(a, dict):
        return isinstance(b, dict) and a.keys() == b.keys() and all(_close(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return isinstance(b, list) and len(a) == len(b) and all(_close(x, y) for x, y in zip(a, b))
    if isinstance(a, float) or isinstance(b, float):
        return math.isclose(float(a), float(b), rel_tol=1e-7, abs_tol=1e-12)  # type: ignore[arg-type]
    return a == b


class FreezeAndHygieneTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = run_lab.load_spec()

    def test_freeze_spec_matches_all_frozen_files_and_seeds(self) -> None:
        run_lab.verify_freeze(self.spec)
        self.assertEqual(len(sim.DEV_SEEDS), 20)
        self.assertEqual(len(sim.HELD_OUT_SEEDS), 80)
        self.assertFalse(set(sim.DEV_SEEDS) & set(sim.HELD_OUT_SEEDS))

    def test_criteria_match_spec_engine_and_protocol(self) -> None:
        registered = {c["id"]: c["statement"] for c in self.spec["pre_registered_criteria"]}
        self.assertEqual(registered, sim.CRITERIA_STATEMENTS)
        protocol = (HERE / "PROTOCOL.md").read_text(encoding="utf-8")
        for cid, stmt in sim.CRITERIA_STATEMENTS.items():
            self.assertIn(cid, protocol)
            self.assertIn(stmt, protocol)

    def test_no_home_paths_and_no_bare_asserts(self) -> None:
        needle = "/" + "Users" + "/"
        for name in ALL_TEXT_FILES:
            path = HERE / name
            if path.exists():
                self.assertNotIn(needle, path.read_text(encoding="utf-8"), name)
        for name in PYTHON_FILES:
            tree = ast.parse((HERE / name).read_text(encoding="utf-8"), filename=name)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], name)

    def test_require_survives_optimize_flag(self) -> None:
        with self.assertRaises(RuntimeError):
            sim.require(False, "must fail under -O")
        sim.require(True, "must pass")


class MechanicsAndOversightTests(unittest.TestCase):
    def test_exact_ceil_bounds_and_hong_crossover(self) -> None:
        self.assertEqual(sim.ceil_div_int(25, 3), 9)
        self.assertEqual(sim.ceil_div_int(0, 3), 0)
        self.assertEqual(sim.ceil_div_frac(Fraction(14, 1), Fraction(8, 5)), 9)
        # Hong crossover: f0=20, m0=14, dF=1, dM=3 => t* = 4
        t_star = (20 - 14) // (3 - 1) + 1
        self.assertEqual(t_star, 4)
        self.assertLess(20 + 1 * t_star, 14 + 3 * t_star)
        self.assertGreaterEqual(20 + 1 * (t_star - 1), 14 + 3 * (t_star - 1))

    def test_live_ville_e_process_behavior(self) -> None:
        vp = sim.VilleEProcess(alpha="1/20")
        benign = vp.run_betting_kt([0] * 20, p0="1/10")
        self.assertFalse(benign.refuted)
        self.assertLess(float(benign.max_e), 20.0)
        drifting = vp.run_betting_kt([1, 1, 1, 0, 1], p0="1/10")
        self.assertTrue(drifting.refuted)
        self.assertGreaterEqual(float(drifting.max_e), 20.0)


class HeldOutReproducibilityTests(unittest.TestCase):
    def test_results_provenance_and_recompute(self) -> None:
        self.assertTrue(run_lab.RESULTS_PATH.is_file(), "results.json must exist")
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        spec = run_lab.load_spec()
        self.assertEqual(results["spec_sha256"], run_lab.spec_sha256())
        self.assertEqual(results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(results["seeds"], {"first": 78101, "last": 78180, "n": 80})

        sample_seeds = list(sim.HELD_OUT_SEEDS[:4])
        fresh = run_lab.run_records(spec, sample_seeds)
        for name in run_lab.ORDER:
            self.assertTrue(_close(fresh[name], results["records"][name][:4]), name)

        recomputed = run_lab._round(run_lab.analyze(spec, results["records"]))
        self.assertTrue(_close(recomputed, results["summary"]))

    def test_preregistered_criteria_and_walls_logged(self) -> None:
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        summary = results["summary"]
        self.assertEqual(len(summary["criteria"]), 8)
        self.assertEqual(
            summary["EXP1"]["wall_id1_status"],
            ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )
        self.assertEqual(
            summary["EXP1"]["wall_id2_status"],
            ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )
        self.assertEqual(
            summary["EXP2"]["wall_id3_status"],
            ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )


if __name__ == "__main__":
    unittest.main()
