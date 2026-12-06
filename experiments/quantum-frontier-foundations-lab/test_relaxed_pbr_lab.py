"""Unit tests and anti-drift verification for CFP8 Path 1 (RelaxedPBR).

Run with:
  python3 -B -O -m unittest discover -s experiments/quantum-frontier-foundations-lab -p 'test_relaxed_pbr_lab.py' -v
"""

from __future__ import annotations

import ast
import math
from pathlib import Path
import re
import sys
import unittest

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import relaxed_pbr_lab as lab  # noqa: E402

REPO_ROOT = LAB_DIR.parents[1]
LEAN_PKG = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-frontier-foundations"
RELAXED_LEAN = LEAN_PKG / "QuantumFrontierFoundations/RelaxedPBR.lean"
GATES_FILE = REPO_ROOT / "tools/research/tests/test_anti_drift_gates.py"


class TestRelaxedPBRLab(unittest.TestCase):
    def test_01_fgm_marginal_invariance_and_7_over_64_overlap(self) -> None:
        res = lab.fgm_sweep_and_overlap()
        for row in res["marginal_checks"]:
            self.assertLess(row["max_fst_err"], 1e-12)
            self.assertLess(row["max_snd_err"], 1e-12)
            self.assertLess(row["max_mass_err"], 1e-12)

        curve = {row["s"]: row for row in res["overlap_curve"]}
        self.assertAlmostEqual(curve[0.0]["quadrature_4way_overlap"], 0.25, places=4)
        self.assertAlmostEqual(curve[1.0]["analytic_4way_overlap"], 7.0 / 64.0, places=12)
        self.assertAlmostEqual(curve[1.0]["quadrature_4way_overlap"], 7.0 / 64.0, places=4)
        self.assertLess(curve[1.0]["quadrature_4way_overlap"], 0.25)

    def test_02_frechet_extremal_zero_fourway_overlap_and_born_reproduction(self) -> None:
        res = lab.frechet_extremal_countermodel()
        self.assertAlmostEqual(res["single_copy_overlap"], 0.5, places=6)
        self.assertAlmostEqual(res["four_way_overlap"], 0.0, places=12)
        self.assertLess(res["max_marginal_err"], 1e-12)
        self.assertLess(res["max_born_err"], 1e-12)

    def test_03_delta_relaxation_phase_transition_n2_n3(self) -> None:
        res = lab.delta_phase_transition_sweep()
        for n in (2, 3):
            rows = res["curves"][n]
            dc = lab.critical_delta_threshold(0.5, n)
            self.assertAlmostEqual(dc, (0.25) ** n, places=12)
            for row in rows:
                if row["delta"] == 0.0:
                    self.assertEqual(row["max_rho_allowed"], 0.0)
                    self.assertGreater(row["witness_rho05_antidist_err"], 0.0)
                if row["delta"] < dc:
                    self.assertGreater(row["witness_rho05_antidist_err"], 0.0)
                else:
                    self.assertAlmostEqual(row["witness_rho05_antidist_err"], 0.0, places=12)
                self.assertLessEqual(row["witness_rho05_tv"], row["delta"] + 1e-12)

    def test_04_delta_converse_witness_matches_lean_bound(self) -> None:
        for n in (2, 3):
            w_sub = lab.construct_delta_relaxed_witness(n=n, rho=0.5, delta=0.01)
            w_crit = lab.construct_delta_relaxed_witness(n=n, rho=0.5, delta=lab.critical_delta_threshold(0.5, n))
            self.assertGreater(w_sub["antidist_sum_err"], 0.0)
            self.assertAlmostEqual(w_crit["antidist_sum_err"], 0.0, places=12)
            # Check rho^n <= 2^n * delta whenever antidist_sum_err == 0
            self.assertLessEqual(0.5 ** n, (1 << n) * w_crit["delta"] + 1e-12)

        res = lab.delta_phase_transition_sweep()
        fin3 = res["fin3_converse_witness"]
        self.assertLessEqual(fin3["rho_sq"], fin3["bound_rhs_4_delta"])

    def test_05_helstrom_angle_critical_delta_monotone_in_t(self) -> None:
        res = lab.delta_phase_transition_sweep()
        rows = sorted(res["angle_thresholds"], key=lambda r: r["t"])
        # Smaller amplitude ratio t -> larger single-copy Helstrom overlap -> larger critical delta_c
        for i in range(len(rows) - 1):
            self.assertGreater(rows[i]["helstrom_overlap"], rows[i + 1]["helstrom_overlap"])
            self.assertGreater(rows[i]["delta_c_n2"], rows[i + 1]["delta_c_n2"])
            self.assertGreater(rows[i]["delta_c_n3"], rows[i + 1]["delta_c_n3"])
        self.assertAlmostEqual(rows[-1]["helstrom_overlap"], 0.0, places=12)

    def test_06_retrocausal_one_bit_loophole_n2_n3_n4(self) -> None:
        res = lab.retrocausal_bit_loophole_trial(ns=(2, 3, 4), samples=192)
        trials = res["trials"]
        self.assertEqual([t["n"] for t in trials], [2, 3, 4])
        for row in trials:
            self.assertAlmostEqual(row["single_copy_overlap"], 0.5, places=12)
            self.assertLess(row["max_antidist_prob"], 1e-11)
            self.assertLess(row["m0_max_born_err"], 1e-12)
            self.assertLess(row["m1_max_born_err"], 1e-11)
            self.assertGreater(row["min_curve_separation"], 1e-4)
            self.assertLess(row["max_marginal_bin_err"], 1e-12)
            self.assertTrue(row["within_one_bit_bound"])
            self.assertLessEqual(row["mutual_info_nats"], math.log(2.0) + 1e-12)

    def test_07_run_all_emits_never_certified_flag(self) -> None:
        summary = lab.run_all()
        self.assertEqual(summary["certification_status"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["row"], "CFP8-Path1")
        self.assertIn("fgm", summary)
        self.assertIn("frechet", summary)
        self.assertIn("delta_relaxation", summary)
        self.assertIn("retrocausal_bit_loophole", summary)

    def test_08_zero_bare_asserts_and_lean_anti_drift_hygiene(self) -> None:
        # 1. Zero bare assert statements in Python lab and test files
        for py_path in (LAB_DIR / "relaxed_pbr_lab.py", LAB_DIR / "test_relaxed_pbr_lab.py"):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {py_path.name}: {bare_asserts}")

        # 2. Lean static anti-drift & hygiene checks (Gates 2-3 + CFP7-style lexical bans)
        raw = RELAXED_LEAN.read_text(encoding="utf-8")
        self.assertNotIn("/" + "Users" + "/", raw)

        import importlib.util
        spec = importlib.util.spec_from_file_location("cfp8_gates", GATES_FILE)
        self.assertIsNotNone(spec)
        assert_mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = assert_mod
        spec.loader.exec_module(assert_mod)

        rel = "quantum-frontier-foundations/QuantumFrontierFoundations/RelaxedPBR.lean"
        files = [(rel, raw)]
        theorems = assert_mod.scan_theorems(files)
        decls = assert_mod.scan_declarations(files)
        self.assertGreater(len(theorems), 0)
        self.assertEqual(assert_mod.find_underscore_premises(theorems), set())
        self.assertEqual(assert_mod.find_empty_firewall2(theorems), [])
        self.assertEqual(assert_mod.find_tuple_conjunctions(theorems), set())
        self.assertEqual(assert_mod.find_new_firewall_boilerplate(decls), set())

        stripped = assert_mod.strip_comments_and_strings(raw)
        for pat in (
            r"\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b",
            r"\b(?:lemma|private|class|instance)\b",
            r"\bUniversalKernel\b",
            r"\b(?:have|let)\s+_\s*:=",
            r"\blet\s+[λΠ]",
        ):
            self.assertIsNone(re.search(pat, stripped), f"Forbidden pattern {pat} matched in RelaxedPBR.lean")


if __name__ == "__main__":
    unittest.main()
