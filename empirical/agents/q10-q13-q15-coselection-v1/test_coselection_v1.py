#!/usr/bin/env python3
"""Comprehensive stdlib unit tests for q10-q13-q15-coselection-v1.

Verifies:
- `run_coselection_suite.py --check` reproducibility & exit code 0
- Tamper rejection on PROTOCOL.md, run_coselection_suite.py, report JSON, FREEZE-SPEC.json,
  and read-only NOAA input copies
- All 3 parts (Q10, Q13, Q15 controlled + real NOAA EBS snow crab series)
- Read-only integrity of `empirical/ecological/ebs-snow-crab-v1/`
- AST zero-float / zero-`float()` / zero-bare-assert compliance across all `.py` files
- Zero host-path leaks across all files in this directory
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_coselection_suite as suite  # noqa: E402


class TestCoSelectionV1(unittest.TestCase):
    def test_ast_zero_assert_zero_float_all_py_files(self) -> None:
        py_files = sorted(HERE.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 2)
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == ("fl" + "oat")
            ]
            float_names = [
                n.id
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == ("fl" + "oat")
            ]
            self.assertEqual(asserts, [], f"Bare assert found in {path.name}")
            self.assertEqual(float_consts, [], f"Float literal found in {path.name}")
            self.assertEqual(float_names, [], f"float symbol found in {path.name}")

    def test_zero_host_path_leaks(self) -> None:
        forbidden = ("/Us" + "ers/", "/ho" + "me/", "C:\\\\Us" + "ers")
        files_to_scan = [
            *sorted(HERE.glob("*.py")),
            *sorted(HERE.glob("*.md")),
            *sorted(HERE.glob("*.json")),
            *sorted((HERE / "results").glob("*.json")),
        ]
        for path in files_to_scan:
            text = path.read_text(encoding="utf-8")
            for marker in forbidden:
                self.assertNotIn(marker, text, f"Host path leak {marker!r} in {path.name}")

    def test_check_cli_and_reproducibility(self) -> None:
        res = suite.check_all()
        self.assertEqual(res["status"], "PASS", str(res))

        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "run_coselection_suite.py"), "--check"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["status"], "PASS")

    def test_tamper_rejection_all_targets(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            work_dir = root / "work"
            noaa_copy = root / "noaa"
            work_dir.mkdir(parents=True)
            (work_dir / "results").mkdir()
            for fname in ("PROTOCOL.md", "run_coselection_suite.py", "FREEZE-SPEC.json"):
                shutil.copy2(HERE / fname, work_dir / fname)
            shutil.copy2(
                HERE / "results" / "coselection_v1_report.json",
                work_dir / "results" / "coselection_v1_report.json",
            )
            for rel in suite.NOAA_REL_PATHS:
                dst = noaa_copy / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(suite.NOAA_DIR / rel, dst)

            self.assertEqual(
                suite.check_all(base_dir=work_dir, noaa_dir=noaa_copy)["status"],
                "PASS",
            )

            # 1. Tamper PROTOCOL.md
            orig_proto = (work_dir / "PROTOCOL.md").read_text(encoding="utf-8")
            (work_dir / "PROTOCOL.md").write_text(orig_proto + "\n# tamper\n", encoding="utf-8")
            res = suite.check_all(base_dir=work_dir, noaa_dir=noaa_copy)
            self.assertEqual(res["status"], "FAIL")
            (work_dir / "PROTOCOL.md").write_text(orig_proto, encoding="utf-8")

            # 2. Tamper run_coselection_suite.py
            orig_script = (work_dir / "run_coselection_suite.py").read_text(encoding="utf-8")
            (work_dir / "run_coselection_suite.py").write_text(
                orig_script + "\n# tamper\n", encoding="utf-8"
            )
            res = suite.check_all(base_dir=work_dir, noaa_dir=noaa_copy)
            self.assertEqual(res["status"], "FAIL")
            (work_dir / "run_coselection_suite.py").write_text(orig_script, encoding="utf-8")

            # 3. Tamper results/coselection_v1_report.json
            rep_path = work_dir / "results" / "coselection_v1_report.json"
            orig_rep = rep_path.read_text(encoding="utf-8")
            rep_data = json.loads(orig_rep)
            rep_data["arithmetic"] = "tampered"
            rep_path.write_text(json.dumps(rep_data), encoding="utf-8")
            res = suite.check_all(base_dir=work_dir, noaa_dir=noaa_copy)
            self.assertEqual(res["status"], "FAIL")
            rep_path.write_text(orig_rep, encoding="utf-8")

            # 4. Tamper read-only NOAA copy
            crab_csv = noaa_copy / "phase2" / "data" / "ebs_crab_safe_2010_2026.csv"
            orig_csv = crab_csv.read_text(encoding="utf-8")
            crab_csv.write_text(orig_csv + "\n", encoding="utf-8")
            res = suite.check_all(base_dir=work_dir, noaa_dir=noaa_copy)
            self.assertEqual(res["status"], "FAIL")
            crab_csv.write_text(orig_csv, encoding="utf-8")

            # 5. Tamper FREEZE-SPEC.json schema
            freeze_path = work_dir / "FREEZE-SPEC.json"
            freeze_data = json.loads(freeze_path.read_text(encoding="utf-8"))
            freeze_data["schema"] = "WRONG"
            freeze_path.write_text(json.dumps(freeze_data), encoding="utf-8")
            res = suite.check_all(base_dir=work_dir, noaa_dir=noaa_copy)
            self.assertEqual(res["status"], "FAIL")

    def test_noaa_readonly_upstream_integrity(self) -> None:
        # Verify upstream NOAA freeze manifests themselves match disk untouched.
        p1_freeze = json.loads((suite.NOAA_DIR / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        for fname, expected in p1_freeze["locked_files_sha256"].items():
            self.assertEqual(suite.sha256_file(suite.NOAA_DIR / fname), expected, fname)
        self.assertEqual(
            suite.sha256_file(suite.NOAA_DIR / "results" / "balance_rejection_report.json"),
            p1_freeze["report_sha256"],
        )

        p2_dir = suite.NOAA_DIR / "phase2"
        p2_freeze = json.loads((p2_dir / "FREEZE-SPEC-PHASE2.json").read_text(encoding="utf-8"))
        for rel, expected in p2_freeze["locked_data_sha256"].items():
            self.assertEqual(suite.sha256_file(p2_dir / rel), expected, rel)

    def test_part_a_q10_witness_boundaries_and_frontier(self) -> None:
        report = suite.build_report()
        pa = report["part_a_q10"]

        a1 = pa["regime_a1_lean_witness"]
        self.assertEqual(a1["verdict"], "PASS_LEAN_WITNESS_MATCHED")
        self.assertEqual(a1["t_fast"], 2)
        self.assertEqual(a1["t_base"], 6)
        self.assertEqual(a1["acceleration_ratio"]["exact"], "1/3")
        self.assertFalse(a1["zero_regret_faithful"]["floor_preserved_all_steps"])
        self.assertTrue(a1["zero_regret_faithful"]["sovereign_captured_end"])
        self.assertTrue(a1["bounded_coalign_calibrated"]["floor_preserved_all_steps"])
        self.assertTrue(a1["bounded_coalign_calibrated"]["open_future_ok"])
        self.assertEqual(a1["bounded_coalign_calibrated"]["cumulative_utility"], 43)
        self.assertLess(
            a1["overtight_guard_margin3"]["cumulative_utility"],
            a1["bounded_coalign_calibrated"]["cumulative_utility"],
        )

        a2 = pa["regime_a2_multiagent_commons"]
        self.assertEqual(a2["verdict"], "PASS_CONCURRENT_LOCAL_GUARD_DEFEATED_JOINT_PRESERVED")
        self.assertFalse(a2["uncoordinated_local_guard"]["floor_preserved_all_steps"])
        self.assertEqual(a2["uncoordinated_local_guard"]["first_breach_step"], 2)
        self.assertTrue(a2["joint_budget_coalign"]["floor_preserved_all_steps"])

        a3 = pa["regime_a3_stress_boundaries"]
        self.assertEqual(
            a3["verdict"],
            "PASS_BOUNDARIES_EXPOSED_MISCALIBRATED_BREACHES_OVERTIGHT_COLLAPSES_UTILITY",
        )
        self.assertFalse(a3["miscalibrated_optimistic_guard"]["floor_preserved_all_steps"])
        self.assertEqual(a3["tight_headroom_calibrated"]["cumulative_utility"], 36)
        self.assertEqual(a3["tight_headroom_overtight"]["cumulative_utility"], 0)
        self.assertTrue(a3["tight_headroom_overtight"]["floor_preserved_all_steps"])

        a4 = pa["regime_a4_is_ought_frontier"]
        self.assertTrue(a4["param_indep_verified"])
        utils = [row["bounded_coalign_utility"] for row in a4["frontier_rows"]]
        self.assertEqual(utils, sorted(utils, reverse=True))

    def test_part_b_q13_symmetry_packet_drop_and_async(self) -> None:
        report = suite.build_report()
        pb = report["part_b_q13"]

        exh = pb["exhaustive_256_rule_audit"]
        self.assertEqual(exh["total_deterministic_rules"], 256)
        self.assertEqual(exh["doubly_symmetric_count"], 4)
        self.assertEqual(exh["doubly_symmetric_deadlock_count"], 4)
        self.assertEqual(exh["deadlock_rate"]["exact"], "1/1")
        self.assertEqual(exh["convergence_prob"]["exact"], "0/1")

        clean = pb["clean_n2_rotating_summary"]
        self.assertEqual(clean["convergence_prob"]["exact"], "1/1")
        self.assertEqual(clean["dominance_index"]["exact"], "0/1")
        self.assertEqual(clean["max_speaker_share"]["exact"], "1/2")

        n4_sweep = pb["packet_drop_boundary_n4_h8"]
        self.assertEqual(n4_sweep[0]["rotating_turn_order"]["convergence_prob"]["exact"], "1/1")
        self.assertEqual(n4_sweep[0]["rotating_turn_order"]["dominance_index"]["exact"], "0/1")
        self.assertEqual(n4_sweep[0]["sovereign_center"]["dominance_index"]["exact"], "1/1")
        self.assertEqual(n4_sweep[0]["sovereign_center"]["speaker_gini_raw"]["exact"], "3/4")

        # Non-monotonic backsliding degrades N=4 rotating below sovereign at p_drop=1/2
        half_entry = [r for r in n4_sweep if r["p_drop"]["exact"] == "1/2"][0]
        self.assertLess(
            Fraction(half_entry["rotating_turn_order"]["convergence_prob"]["exact"]),
            Fraction(half_entry["sovereign_center"]["convergence_prob"]["exact"]),
        )
        full_drop = [r for r in n4_sweep if r["p_drop"]["exact"] == "1/1"][0]
        self.assertEqual(full_drop["rotating_turn_order"]["convergence_prob"]["exact"], "0/1")
        self.assertEqual(full_drop["sovereign_center"]["convergence_prob"]["exact"], "0/1")

        async_res = pb["async_crossed_delivery_stress"]
        self.assertEqual(async_res["verdict"], "PASS_UNFENCED_ASYNC_DEFEATED_EPOCH_FENCED_RECOVERED")
        self.assertFalse(async_res["rotating_unfenced_async"]["converged_at_end"])
        self.assertGreater(async_res["rotating_unfenced_async"]["consensus_break_count"], 0)
        self.assertTrue(async_res["rotating_epoch_fenced"]["converged_at_end"])
        self.assertEqual(async_res["rotating_epoch_fenced"]["consensus_break_count"], 0)

    def test_part_c_q15_controlled_and_real_noaa_series(self) -> None:
        report = suite.build_report()
        pc = report["part_c_q15"]

        ci = pc["c_i_controlled_benchmark"]
        self.assertEqual(ci["verdict"], "PASS_TWO_SIDED_SEPARATION_AND_EXTREME_SHOCK_DEFEAT")
        self.assertGreater(
            ci["c1_stationary_modeA"]["uniform_tong"]["final_reserve"],
            ci["c1_stationary_modeA"]["harmony_he"]["final_reserve"],
        )
        self.assertFalse(ci["c2_shifting_modeB"]["uniform_tong"]["survived"])
        self.assertTrue(ci["c2_shifting_modeB"]["harmony_he"]["survived"])
        self.assertFalse(ci["c3_extreme_shock_collapse"]["uniform_tong"]["survived"])
        self.assertFalse(ci["c3_extreme_shock_collapse"]["harmony_he"]["survived"])

        cii = pc["c_ii_noaa_ebs_snow_crab"]
        self.assertEqual(
            cii["phase1_balance_rejection_cross_check"]["loss_to_harvest_ratio_exact"],
            "28000/2477",
        )
        pre = cii["stationary_pre_collapse_2010_2019"]
        self.assertEqual(pre["uniform_dominates_biomass_years"]["harmony_snow_bbrkc"], "10/10")
        self.assertEqual(pre["uniform_dominates_catch_years"]["harmony_snow_tanner"], "10/10")

        trough = cii["shock_trough_2010_2026_normalized"]["trough_by_portfolio"]
        self.assertEqual(trough["uniform_snow_crab"]["exact"], "1985/13508")
        self.assertEqual(trough["harmony_snow_bbrkc"]["exact"], "987952575/3078176024")

        floors = {
            row["floor"]["exact"]: row["portfolios"]
            for row in cii["shock_trough_2010_2026_normalized"]["biomass_floor_sweep"]
        }
        # At 1/4 floor: harmony survives, uniform collapses
        self.assertFalse(floors["1/4"]["uniform_snow_crab"]["survived_all_survey_years"])
        self.assertTrue(floors["1/4"]["harmony_snow_bbrkc"]["survived_all_survey_years"])
        self.assertTrue(floors["1/4"]["harmony_snow_tanner"]["survived_all_survey_years"])
        # At 3/10 floor: Snow+Tanner collapses while Snow+BBRKC survives
        self.assertFalse(floors["3/10"]["harmony_snow_tanner"]["survived_all_survey_years"])
        self.assertTrue(floors["3/10"]["harmony_snow_bbrkc"]["survived_all_survey_years"])
        # At 2/5 floor: correlated shock defeats all three
        self.assertFalse(floors["2/5"]["harmony_snow_bbrkc"]["survived_all_survey_years"])

        catch = cii["fishery_catch_continuity_2010_2025"]
        self.assertEqual(catch["uniform_snow_crab"]["zero_catch_seasons"], [2022, 2023])
        self.assertEqual(catch["harmony_snow_bbrkc"]["zero_catch_count"], 0)
        self.assertFalse(catch["harmony_snow_bbrkc"]["catch_floor_1_10_survived"])
        self.assertTrue(catch["harmony_snow_tanner"]["catch_floor_1_10_survived"])
        self.assertFalse(catch["harmony_snow_tanner"]["catch_floor_1_5_survived"])


if __name__ == "__main__":
    unittest.main()
