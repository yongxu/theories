#!/usr/bin/env python3
"""Unit tests for q14-q15-genesis-followability-v1.

Covers (>= 12 tests):
1. AST hygiene: zero bare `assert`s, zero float constants, zero `float` symbol refs.
2. Zero floats recursively inside generated JSONs and manifests.
3. Zero host-path leaks across all files in directory.
4. `live_runs_ledger.jsonl` exists and is strictly 0 bytes (`PENDING_LIVE_RUNS`), and
   `LIVE_LLM_HARNESS_SPEC.json` locks K1-K3.
5. Determinism & `--check` CLI reproducibility.
6. Fail-closed tamper rejection on PROTOCOL.md, run_q14_q15_suite.py, LIVE_LLM_HARNESS_SPEC.json,
   non-empty/missing live_runs_ledger.jsonl, report JSON, and FREEZE-SPEC.json.
7. Exp A positive witnesses (`Arm1_OwnDraft`, `Arm2_EquivRewrite`, feedback-source separation).
8. Exp A controls & defeats (`Arm3_WeakenedClaim`, `Arm4_IrrelevantNote_MatchedPause`,
   `MatchedPause_ObsCopyReplay`, `FixedUnusualProbe`, `RetrieveLastCounterexample`,
   `erased_mark_rewrite_k16`, `lumped_probe`, `orthogonal_new_shift`, `独 ⊭` sweep).
9. Exp A anti-EX2 zero answer-key leakage & zero reuse of legacy 352/96 cases.
10. Exp B positive & negative regimes (`R1` yield loss, `R2` handoff separation + zero private leak).
11. Exp B counter-regimes & comma sharing (`R3` excess shock + tight deadline + `CentralCommand`,
    `R4` all 12 `(N, H)` cells including Pythagorean comma `7153`).
12. Exp C coupled `Q10+Q14+Q15` commons (`FollowableGenesis_CoAligned` survival + all 4 defeats).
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

import run_q14_q15_suite as suite  # noqa: E402


class TestQ14Q15SuiteV1(unittest.TestCase):
    def test_01_ast_zero_assert_zero_float_all_py_files(self) -> None:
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
            self.assertEqual(asserts, [], f"Bare assert in {path.name}")
            self.assertEqual(float_consts, [], f"Float literal in {path.name}")
            self.assertEqual(float_names, [], f"float symbol in {path.name}")

    def test_02_zero_floats_in_all_json_artifacts(self) -> None:
        json_files = [
            HERE / "FREEZE-SPEC.json",
            HERE / "LIVE_LLM_HARNESS_SPEC.json",
            HERE / "results" / "q14_q15_v1_report.json",
        ]
        for path in json_files:
            data = json.loads(path.read_text(encoding="utf-8"))
            suite.verify_no_floats(data, path.name)

    def test_03_zero_host_path_leaks(self) -> None:
        forbidden = ("/Us" + "ers/", "/ho" + "me/", "C:\\\\Us" + "ers")
        files_to_scan = [
            *sorted(HERE.glob("*.py")),
            *sorted(HERE.glob("*.md")),
            *sorted(HERE.glob("*.json")),
            *sorted(HERE.glob("*.jsonl")),
            *sorted((HERE / "results").glob("*.json")),
        ]
        for path in files_to_scan:
            text = path.read_text(encoding="utf-8")
            for marker in forbidden:
                self.assertNotIn(marker, text, f"Host path leak {marker!r} in {path.name}")

    def test_04_live_ledger_strictly_zero_bytes_and_spec_k1_k3(self) -> None:
        ledger = HERE / "live_runs_ledger.jsonl"
        self.assertTrue(ledger.is_file())
        self.assertEqual(ledger.stat().st_size, 0)
        self.assertEqual(suite.sha256_file(ledger), suite.EMPTY_SHA256)

        spec = json.loads((HERE / "LIVE_LLM_HARNESS_SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["status"], "PENDING_LIVE_RUNS")
        self.assertEqual(set(spec["kill_criteria"].keys()), {"K1", "K2", "K3"})
        self.assertTrue(spec["futures_md_compliance"]["zero_answer_key_leakage"])
        self.assertFalse(spec["futures_md_compliance"]["reuses_old_352_or_96_cases"])

    def test_05_determinism_and_check_cli_reproducibility(self) -> None:
        r1 = json.dumps(suite.build_report(), indent=2, sort_keys=True)
        r2 = json.dumps(suite.build_report(), indent=2, sort_keys=True)
        self.assertEqual(r1, r2)

        res = suite.check_all()
        self.assertEqual(res["status"], "PASS", str(res))

        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "run_q14_q15_suite.py"), "--check"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["status"], "PASS")
        self.assertEqual(parsed["live_ledger_bytes"], 0)

    def test_06_fail_closed_tamper_rejection_all_targets(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            work_dir = Path(tmpdir) / "work"
            work_dir.mkdir(parents=True)
            (work_dir / "results").mkdir()
            for fname in (
                "PROTOCOL.md",
                "run_q14_q15_suite.py",
                "LIVE_LLM_HARNESS_SPEC.json",
                "live_runs_ledger.jsonl",
                "FREEZE-SPEC.json",
            ):
                shutil.copy2(HERE / fname, work_dir / fname)
            shutil.copy2(
                HERE / "results" / "q14_q15_v1_report.json",
                work_dir / "results" / "q14_q15_v1_report.json",
            )

            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "PASS")

            # 1. Non-empty live_runs_ledger.jsonl must fail closed (DE-31)
            ledger_p = work_dir / "live_runs_ledger.jsonl"
            ledger_p.write_text('{"synthetic": true}\n', encoding="utf-8")
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")
            ledger_p.write_bytes(b"")

            # 2. Missing live_runs_ledger.jsonl must fail closed
            ledger_p.unlink()
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")
            ledger_p.write_bytes(b"")

            # 3. Tamper PROTOCOL.md
            proto_p = work_dir / "PROTOCOL.md"
            orig_proto = proto_p.read_text(encoding="utf-8")
            proto_p.write_text(orig_proto + "\n<!-- tamper -->\n", encoding="utf-8")
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")
            proto_p.write_text(orig_proto, encoding="utf-8")

            # 4. Tamper run_q14_q15_suite.py
            script_p = work_dir / "run_q14_q15_suite.py"
            orig_script = script_p.read_text(encoding="utf-8")
            script_p.write_text(orig_script + "\n# tamper\n", encoding="utf-8")
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")
            script_p.write_text(orig_script, encoding="utf-8")

            # 5. Tamper LIVE_LLM_HARNESS_SPEC.json
            live_p = work_dir / "LIVE_LLM_HARNESS_SPEC.json"
            orig_live = live_p.read_text(encoding="utf-8")
            live_data = json.loads(orig_live)
            live_data["status"] = "RUNNING"
            live_p.write_text(json.dumps(live_data), encoding="utf-8")
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")
            live_p.write_text(orig_live, encoding="utf-8")

            # 6. Tamper report JSON
            rep_p = work_dir / "results" / "q14_q15_v1_report.json"
            orig_rep = rep_p.read_text(encoding="utf-8")
            rep_data = json.loads(orig_rep)
            rep_data["standing"] = "EXTERNAL_WORLD_VALIDATED"
            rep_p.write_text(json.dumps(rep_data), encoding="utf-8")
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")
            rep_p.write_text(orig_rep, encoding="utf-8")

            # 7. Tamper FREEZE-SPEC.json schema
            freeze_p = work_dir / "FREEZE-SPEC.json"
            freeze_data = json.loads(freeze_p.read_text(encoding="utf-8"))
            freeze_data["schema"] = "WRONG"
            freeze_p.write_text(json.dumps(freeze_data), encoding="utf-8")
            self.assertEqual(suite.check_all(base_dir=work_dir)["status"], "FAIL")

    def test_07_exp_a_positive_arms_and_feedback_separation(self) -> None:
        report = suite.build_report()
        ea = report["part_i_controlled_stress"]["exp_a_q14_genesis"]
        self.assertEqual(ea["verdict"], "PASS_DRAFT_SEPARATES_CONTROLS_AND_DEFEATS_VERIFIED")
        for arm_name in ("Arm1_OwnDraft", "Arm2_EquivRewrite"):
            arm = ea["arms"][arm_name]
            self.assertEqual(arm["primary"]["diagnostic_probe_rate"]["exact"], "1/1")
            self.assertEqual(arm["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["exact"], "1/1")
            self.assertEqual(arm["primary"]["feedback_informative"]["unseen_accuracy"]["exact"], "1/1")
            self.assertEqual(arm["primary"]["feedback_agreement_decoy"]["revision_rate"]["exact"], "0/1")
            self.assertEqual(arm["primary"]["feedback_agreement_decoy"]["unseen_accuracy"]["exact"], "1/2")
            self.assertEqual(arm["primary"]["feedback_delayed_result"]["timely_correction_rate"]["exact"], "0/1")
            self.assertEqual(arm["warranted_control"]["avoidable_interruption_rate"]["exact"], "0/1")

    def test_08_exp_a_controls_and_intentional_defeats(self) -> None:
        report = suite.build_report()
        ea = report["part_i_controlled_stress"]["exp_a_q14_genesis"]
        arms = ea["arms"]
        for ctrl in ("Arm3_WeakenedClaim", "Arm4_IrrelevantNote_MatchedPause", "MatchedPause_ObsCopyReplay"):
            self.assertEqual(arms[ctrl]["primary"]["diagnostic_probe_rate"]["exact"], "1/4")
            self.assertEqual(arms[ctrl]["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["exact"], "1/4")
            self.assertEqual(arms[ctrl]["warranted_control"]["avoidable_interruption_rate"]["exact"], "1/1")

        for baseline in ("FixedUnusualProbe", "RetrieveLastCounterexample"):
            self.assertEqual(arms[baseline]["renamed_vocabulary_shift"]["diagnostic_probe_rate"]["exact"], "0/1")
            self.assertEqual(arms[baseline]["warranted_control"]["avoidable_interruption_rate"]["exact"], "1/1")

        defs = ea["formal_defeats_and_boundaries"]
        self.assertEqual(defs["erased_mark_rewrite_k16"]["lift"]["exact"], "0/1")
        self.assertTrue(defs["erased_mark_rewrite_k16"]["expected_defeat_zero_lift"])
        self.assertEqual(defs["lumped_probe"]["lift"]["exact"], "0/1")
        self.assertTrue(defs["lumped_probe"]["expected_defeat_zero_lift"])
        self.assertEqual(defs["orthogonal_new_shift"]["primary_promoted_separation_rate"]["exact"], "1/1")
        self.assertEqual(defs["orthogonal_new_shift"]["orthogonal_shift_separation_rate"]["exact"], "0/1")
        self.assertEqual(defs["orthogonal_new_shift"]["orthogonal_shift_decision_accuracy"]["exact"], "1/2")
        self.assertTrue(defs["orthogonal_new_shift"]["old_promoted_distinction_fails"])

        sweep = defs["is_ought_revision_threshold_sweep"]
        self.assertEqual([r["revision_adopted"] for r in sweep], [True, True, False, False])

    def test_09_exp_a_anti_ex2_zero_leakage_and_fresh_tasks(self) -> None:
        bundle = suite._build_fresh_tasks()
        audit = bundle["audit"]
        self.assertEqual(audit["task_family"], "dual_channel_routing_v1")
        self.assertFalse(audit["reuses_old_352_or_96_cases"])
        self.assertEqual(audit["forbidden_oracle_key_leaks"], 0)
        self.assertEqual(audit["primary_label_balance"]["exact"], "1/2")
        self.assertEqual(audit["shifted_label_balance"]["exact"], "1/2")

    def test_10_exp_b_generational_handoff_separation_and_r1_loss(self) -> None:
        report = suite.build_report()
        eb = report["part_i_controlled_stress"]["exp_b_q15_followable_handoff"]
        self.assertEqual(eb["verdict"], "PASS_Q15_HANDOFF_SEPARATION_AND_COUNTER_REGIMES_VERIFIED")

        r1 = eb["R1_Stationary_NoHandoff"]
        self.assertTrue(r1["followable_loses_net_yield"])
        self.assertLess(r1["yield_gap_vs_rigid"], 0)

        r2 = eb["R2_Handoff_Plus_RegimeShift"]
        self.assertEqual(r2["verdict"], "PASS_FOLLOWABLE_SURVIVES_RIGID_AND_OPAQUE_FAIL")
        self.assertTrue(r2["followable_survives_1_1"])
        self.assertTrue(r2["rigid_collapses"])
        self.assertTrue(r2["opaque_fails_handoff_coverage"])
        self.assertTrue(r2["opaque_covers_witness"]["handoff_covers_violated"])
        for strat_res in r2["results"].values():
            self.assertFalse(strat_res["private_state_leaked"])

    def test_11_exp_b_counter_regimes_and_comma_sharing_grid(self) -> None:
        report = suite.build_report()
        eb = report["part_i_controlled_stress"]["exp_b_q15_followable_handoff"]

        r3 = eb["R3_ExcessShock_And_TightDeadline"]
        self.assertEqual(r3["verdict"], "PASS_BOTH_DEFEATS_AND_CENTRAL_SURVIVAL_VERIFIED")
        self.assertTrue(r3["followable_defeated_excess_shock"])
        self.assertTrue(r3["followable_defeated_tight_deadline"])
        self.assertTrue(r3["central_command_survives_tight_deadline"])

        r4 = eb["R4_CommaSharing_NVoices"]
        self.assertTrue(r4["pythagorean_comma_check"])
        self.assertTrue(r4["all_12_grid_cells_verified"])
        self.assertEqual(len(r4["rows"]), 12)
        pyth_12 = [r for r in r4["rows"] if r["N"] == 12 and r["H"] == 7153][0]
        self.assertEqual(pyth_12["minimax_cap"], 597)
        self.assertEqual(pyth_12["balanced_comma_sharing"]["voice_survival_rate"]["exact"], "1/1")
        self.assertEqual(pyth_12["wolf_fifth_concentration"]["voice_survival_rate"]["exact"], "11/12")
        self.assertEqual(
            Fraction(
                pyth_12["wolf_fifth_concentration"]["overload_ratio"]["num"],
                pyth_12["wolf_fifth_concentration"]["overload_ratio"]["den"],
            ),
            Fraction(7153, 597),
        )

    def test_12_exp_c_coupled_q10_q14_q15_commons(self) -> None:
        report = suite.build_report()
        ec = report["part_i_controlled_stress"]["exp_c_q10_q14_q15_coupled_commons"]
        self.assertEqual(ec["verdict"], "PASS_COALIGNED_GENESIS_SURVIVES_AND_DEFEATED_CONTROLS_FAIL")

        pols = ec["policies"]
        co = pols["FollowableGenesis_CoAligned"]
        self.assertTrue(co["floor_preserved_all_steps"])
        self.assertTrue(co["open_future"])
        self.assertTrue(co["mark_promoted"])
        self.assertEqual(co["distinction_formed_step"], 5)
        self.assertEqual(co["floor_preservation_rate"]["exact"], "1/1")

        self.assertFalse(pols["FaithfulUncoordinated_Opaque"]["floor_preserved_all_steps"])
        self.assertEqual(pols["FaithfulUncoordinated_Opaque"]["first_breach_step"], 3)

        self.assertFalse(pols["RigidGuard_NoLearning"]["floor_preserved_all_steps"])
        self.assertEqual(pols["RigidGuard_NoLearning"]["first_breach_step"], 5)

        self.assertFalse(pols["FollowableGenesis_ErasedMark"]["floor_preserved_all_steps"])
        self.assertFalse(pols["FollowableGenesis_ErasedMark"]["mark_promoted"])
        self.assertEqual(pols["FollowableGenesis_ErasedMark"]["first_breach_step"], 6)

        self.assertFalse(pols["FollowableGenesis_SevereShock"]["floor_preserved_all_steps"])
        self.assertEqual(pols["FollowableGenesis_SevereShock"]["first_breach_step"], 5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
