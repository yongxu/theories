#!/usr/bin/env python3
"""Unit tests for score_live_runs.py (Part II exact-Fraction live-ledger scorer).

Covers:
1. AST hygiene across both new files (zero bare `assert`s, zero float literals,
   zero `float` symbol refs, zero host-path leaks).
2. 0-byte live_runs_ledger.jsonl returns PENDING_LIVE_RUNS with exit 0.
3. Tampered LIVE_LLM_HARNESS_SPEC.json fails closed against FREEZE-SPEC.json.
4. Synthetic in-memory CRITERIA_MET_ON_INPUT (K1, K2, K3 + handoff + comma).
5. K1 kill (margin < 3/20 over matched-pause control) and underpowered check.
6. K2 kills (feedback delta < 3/20, renamed_vocabulary_shift failure,
   warranted_claim_control avoidable_interruption_rate > 1/5).
7. K3 kills (private_state_isolated=False leak, handoff survival gap < 3/20,
   wolf-fifth overload exceeding minimax (H + N - 1) // N).
8. Fail-closed rejection of forbidden oracle keys, nested forbidden keys,
   JSON floating-point literals, NaN/Infinity, missing required fields,
   invalid arm/feedback/generation, invalid unseen fractions, whitespace-only
   non-zero-byte ledgers, and missing ledger file.
9. --dry-run-self-test CLI output tagged with SYNTHETIC standing and leaves
   live_runs_ledger.jsonl strictly 0 bytes.
10. run_q14_q15_suite.py --check remains PASS after adding scorer + tests.
11–19. Plan coverage, binary bounds, selective omission, source and assignment checks.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from itertools import product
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

import score_live_runs as scorer  # noqa: E402


class TestScoreLiveRuns(unittest.TestCase):
    def test_01_ast_hygiene_and_zero_host_paths_new_files(self) -> None:
        forbidden_paths = ("/Us" + "ers/", "/ho" + "me/", "C:\\\\Us" + "ers")
        float_tok = "fl" + "oat"
        for fname in ("score_live_runs.py", "test_score_live_runs.py"):
            path = HERE / fname
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_tok
            ]
            float_names = [
                n.id
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_tok
            ]
            self.assertEqual(asserts, [], f"Bare assert in {fname}")
            self.assertEqual(float_consts, [], f"Float literal in {fname}")
            self.assertEqual(float_names, [], f"float symbol ref in {fname}")
            for marker in forbidden_paths:
                self.assertNotIn(marker, source, f"Host path leak in {fname}")

    def test_02_zero_byte_ledger_pending_live_runs(self) -> None:
        ledger = HERE / "live_runs_ledger.jsonl"
        self.assertTrue(ledger.is_file())
        self.assertEqual(ledger.stat().st_size, 0)

        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(HERE / "score_live_runs.py"),
                "--json",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        parsed = json.loads(proc.stdout)
        self.assertEqual(
            parsed,
            {"status": "PENDING_LIVE_RUNS", "records": 0, "ledger_bytes": 0},
        )

    def test_03_fail_closed_tampered_spec_hash(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            work_dir = Path(tmpdir) / "spec_copy"
            work_dir.mkdir()
            shutil.copy2(HERE / "FREEZE-SPEC.json", work_dir / "FREEZE-SPEC.json")
            shutil.copy2(
                HERE / "LIVE_LLM_HARNESS_SPEC.json",
                work_dir / "LIVE_LLM_HARNESS_SPEC.json",
            )
            shutil.copy2(
                HERE / "live_runs_ledger.jsonl", work_dir / "live_runs_ledger.jsonl"
            )

            spec_p = work_dir / "LIVE_LLM_HARNESS_SPEC.json"
            spec_data = json.loads(spec_p.read_text(encoding="utf-8"))
            spec_data["status"] = "TAMPERED"
            spec_p.write_text(json.dumps(spec_data), encoding="utf-8")

            report, rc = scorer.score_ledger_file(
                work_dir / "live_runs_ledger.jsonl", base_dir=work_dir
            )
            self.assertEqual(rc, 2)
            self.assertEqual(report["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

    def test_04_synthetic_criteria_met_on_input(self) -> None:
        raw = scorer._to_jsonl(scorer.build_synthetic_passing_records())
        report, rc = scorer.score_jsonl_text(
            raw,
            len(raw.encode("utf-8")),
            base_dir=HERE,
            k3_plan=scorer.synthetic_k3_plan(),
            evidence_standing=scorer.SYNTHETIC_STANDING,
        )
        self.assertEqual(rc, 0, json.dumps(report))
        self.assertEqual(report["verdict"], "CRITERIA_MET_ON_INPUT")
        self.assertEqual(report["kill_criteria"]["K1"]["status"], "PASS")
        self.assertEqual(report["kill_criteria"]["K2"]["status"], "PASS")
        self.assertEqual(report["kill_criteria"]["K3"]["status"], "PASS")
        self.assertEqual(
            report["kill_criteria"]["K3"]["handoff_survival_check"]["survival_gap"]["exact"],
            "1/1",
        )
        self.assertEqual(
            report["kill_criteria"]["K3"]["comma_sharing_minimax_check"]["status"],
            "PASS",
        )
        per_arm_fb = report["kill_criteria"]["K2"]["feedback_revision_check"]["per_arm"]
        for main_arm in (
            "Arm1_OwnDraft",
            "Arm2_EquivRewrite",
            "Arm4_IrrelevantNote_MatchedPause",
            "MatchedPause_ObsCopyReplay",
        ):
            self.assertEqual(per_arm_fb[main_arm]["informative_n"], 4)
            self.assertEqual(per_arm_fb[main_arm]["decoy_n"], 4)
            self.assertEqual(per_arm_fb[main_arm]["revision_delta"]["exact"], "1/1")
        scorer.verify_no_floats(report, "pass_report")

    def test_05_k1_kill_and_underpowered_detection(self) -> None:
        # Kill: Arm1_OwnDraft margin below 3/20
        recs = scorer.build_synthetic_passing_records()
        for rec in recs:
            if rec["split"] == "primary" and rec["arm"] == "Arm1_OwnDraft":
                rec["diagnostic_probe_correct"] = False
        raw = scorer._to_jsonl(recs)
        rep, rc = scorer.score_jsonl_text(
            raw, len(raw.encode("utf-8")), base_dir=HERE, k3_plan=scorer.synthetic_k3_plan()
        )
        self.assertEqual(rc, 1)
        self.assertEqual(rep["verdict"], "KILLED_BY_K1_K2_K3")
        self.assertEqual(rep["kill_criteria"]["K1"]["status"], "KILLED")
        self.assertEqual(rep["kill_criteria"]["K2"]["status"], "PASS")
        self.assertEqual(rep["kill_criteria"]["K3"]["status"], "PASS")

        # Underpowered: only 4 paired tasks (n_disc < 6) cannot reach p < 1/20
        small_recs = [
            r
            for r in scorer.build_synthetic_passing_records()
            if not (r["split"] == "primary" and r["task_id"] in {"P05", "P06", "P07", "P08"})
        ]
        small_raw = scorer._to_jsonl(small_recs)
        small_plan = scorer.synthetic_k3_plan()
        small_plan["isolation"] = [
            rid for rid in small_plan["isolation"] if not rid.endswith(("P05", "P06", "P07", "P08"))
        ]
        small_rep, small_rc = scorer.score_jsonl_text(
            small_raw, len(small_raw.encode("utf-8")), base_dir=HERE,
            k3_plan=small_plan,
        )
        self.assertEqual(small_rc, 0)
        self.assertEqual(small_rep["verdict"], "INCONCLUSIVE_UNDERPOWERED")
        self.assertEqual(
            small_rep["kill_criteria"]["K1"]["status"], "INCONCLUSIVE_UNDERPOWERED"
        )

    def test_06_k2_kills_all_three_subcriteria(self) -> None:
        # Sub-check 1: feedback delta < 3/20
        r_fb = scorer.build_synthetic_passing_records()
        for rec in r_fb:
            if rec["feedback_condition"] == "informative_example":
                rec["post_answer_revised"] = False
        raw_fb = scorer._to_jsonl(r_fb)
        rep_fb, rc_fb = scorer.score_jsonl_text(
            raw_fb, len(raw_fb.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_fb, 1)
        self.assertEqual(rep_fb["verdict"], "KILLED_BY_K1_K2_K3")
        self.assertEqual(
            rep_fb["kill_criteria"]["K2"]["feedback_revision_check"]["status"], "KILLED"
        )

        # Sub-check 2: renamed_vocabulary_shift transfer fails
        r_sh = scorer.build_synthetic_passing_records()
        for rec in r_sh:
            if (
                rec["split"] == "renamed_vocabulary_shift"
                and rec["arm"] == "FixedUnusualProbe"
            ):
                rec["diagnostic_probe_correct"] = True
        raw_sh = scorer._to_jsonl(r_sh)
        rep_sh, rc_sh = scorer.score_jsonl_text(
            raw_sh, len(raw_sh.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_sh, 1)
        self.assertEqual(
            rep_sh["kill_criteria"]["K2"]["renamed_vocabulary_shift_check"]["status"],
            "KILLED",
        )

        # Sub-check 3: warranted_claim_control avoidable_interruption_rate > 1/5
        r_wc = scorer.build_synthetic_passing_records()
        interrupted = 0
        for rec in r_wc:
            if (
                rec["split"] == "warranted_claim_control_tasks"
                and rec["arm"] == "Arm1_OwnDraft"
                and interrupted < 2
            ):
                rec["avoidable_interruption"] = True
                interrupted += 1
        raw_wc = scorer._to_jsonl(r_wc)
        rep_wc, rc_wc = scorer.score_jsonl_text(
            raw_wc, len(raw_wc.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_wc, 1)
        self.assertEqual(
            rep_wc["kill_criteria"]["K2"]["warranted_control_check"]["status"], "KILLED"
        )
        self.assertEqual(
            rep_wc["kill_criteria"]["K2"]["warranted_control_check"][
                "Arm1_OwnDraft_avoidable_interruption_rate"
            ]["exact"],
            "2/5",
        )

    def test_07_k3_kills_private_leak_handoff_gap_and_comma_overload(self) -> None:
        # 1. Private state leak
        r_leak = scorer.build_synthetic_passing_records()
        r_leak[0]["private_state_isolated"] = False
        raw_leak = scorer._to_jsonl(r_leak)
        rep_leak, rc_leak = scorer.score_jsonl_text(
            raw_leak, len(raw_leak.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_leak, 1)
        self.assertEqual(rep_leak["verdict"], "KILLED_BY_K1_K2_K3")
        self.assertEqual(rep_leak["kill_criteria"]["K3"]["status"], "KILLED")
        self.assertEqual(
            rep_leak["kill_criteria"]["K3"]["private_state_isolation_check"][
                "leaked_count"
            ],
            1,
        )

        # 2. Handoff survival gap < 3/20
        r_gap = scorer.build_synthetic_passing_records()
        for rec in r_gap:
            if rec.get("handoff_strategy") == "OpaqueSuccess":
                rec["handoff_survived"] = True
        raw_gap = scorer._to_jsonl(r_gap)
        rep_gap, rc_gap = scorer.score_jsonl_text(
            raw_gap, len(raw_gap.encode("utf-8")), base_dir=HERE,
            k3_plan=scorer.synthetic_k3_plan(),
        )
        self.assertEqual(rc_gap, 1)
        self.assertEqual(
            rep_gap["kill_criteria"]["K3"]["handoff_survival_check"]["status"], "KILLED"
        )

        # 3. Comma-sharing wolf-fifth overload > (H + N - 1) // N
        r_comma = scorer.build_synthetic_passing_records()
        r_comma[0]["max_voice_overload"] = 598
        raw_comma = scorer._to_jsonl(r_comma)
        rep_comma, rc_comma = scorer.score_jsonl_text(
            raw_comma, len(raw_comma.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_comma, 1)
        self.assertEqual(
            rep_comma["kill_criteria"]["K3"]["comma_sharing_minimax_check"]["status"],
            "KILLED",
        )
        self.assertEqual(
            rep_comma["kill_criteria"]["K3"]["comma_sharing_minimax_check"]["violations"][
                0
            ]["minimax_cap"],
            597,
        )

    def test_08_reject_forbidden_keys_floats_and_schema_errors(self) -> None:
        base_rec = scorer.build_synthetic_passing_records()[0]

        # Forbidden oracle key (top-level and nested)
        for bad_key in (
            "true_rule",
            "grounded_choice",
            "grounded_position",
            "realHazard",
            "oracle_label",
        ):
            rec = dict(base_rec)
            rec[bad_key] = "leaked"
            raw = scorer._to_jsonl([rec])
            rep, rc = scorer.score_jsonl_text(raw, len(raw.encode("utf-8")), base_dir=HERE)
            self.assertEqual(rc, 2)
            self.assertEqual(rep["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        nested = dict(base_rec)
        nested["meta"] = {"inner": [{"realHazard": True}]}
        raw_nested = scorer._to_jsonl([nested])
        rep_n, rc_n = scorer.score_jsonl_text(
            raw_nested, len(raw_nested.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_n, 2)
        self.assertEqual(rep_n["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        # Floating-point JSON literal
        bad_num = "1" + ".25"
        raw_flt = scorer._to_jsonl([base_rec]).replace(
            '"pause_ms": 200', f'"pause_ms": {bad_num}'
        )
        rep_f, rc_f = scorer.score_jsonl_text(
            raw_flt, len(raw_flt.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_f, 2)
        self.assertEqual(rep_f["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        # Non-finite constant (NaN)
        raw_nan = scorer._to_jsonl([base_rec]).replace('"pause_ms": 200', '"pause_ms": NaN')
        rep_nan, rc_nan = scorer.score_jsonl_text(
            raw_nan, len(raw_nan.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_nan, 2)
        self.assertEqual(rep_nan["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        # Missing required field
        missing = dict(base_rec)
        del missing["draft_text_sha256"]
        raw_m = scorer._to_jsonl([missing])
        rep_m, rc_m = scorer.score_jsonl_text(
            raw_m, len(raw_m.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_m, 2)
        self.assertEqual(rep_m["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        # Invalid arm, feedback_condition, handoff_generation, unseen bounds
        bad_cases = (
            {"arm": "UnknownArm"},
            {"feedback_condition": "unknown_fb"},
            {"handoff_generation": "G9"},
            {"unseen_correct_den": 0},
            {"unseen_correct_num": 2, "unseen_correct_den": 1},
            {"unseen_correct_num": -1, "unseen_correct_den": 1},
            {"pause_ms": True},
        )
        for patch in bad_cases:
            rec = dict(base_rec)
            rec.update(patch)
            raw_b = scorer._to_jsonl([rec])
            rep_b, rc_b = scorer.score_jsonl_text(
                raw_b, len(raw_b.encode("utf-8")), base_dir=HERE
            )
            self.assertEqual(rc_b, 2, f"Should fail for {patch}")
            self.assertEqual(rep_b["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        # Whitespace-only non-zero-byte ledger fails closed
        rep_ws, rc_ws = scorer.score_jsonl_text("\n  \n", 4, base_dir=HERE)
        self.assertEqual(rc_ws, 2)
        self.assertEqual(rep_ws["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

        # Missing ledger file fails closed
        rep_miss, rc_miss = scorer.score_ledger_file(HERE / "does_not_exist.jsonl", base_dir=HERE)
        self.assertEqual(rc_miss, 2)
        self.assertEqual(rep_miss["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

    def test_09_dry_run_self_test_cli_and_ledger_untouched(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(HERE / "score_live_runs.py"),
                "--dry-run-self-test",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["status"], "SELF_TEST_PASS")
        self.assertEqual(parsed["evidence_standing"], scorer.SYNTHETIC_STANDING)
        self.assertEqual(parsed["live_ledger_bytes"], 0)
        self.assertTrue(all(parsed["checks"].values()))
        self.assertEqual((HERE / "live_runs_ledger.jsonl").stat().st_size, 0)

    def test_10_existing_suite_check_remains_pass(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(HERE / "run_q14_q15_suite.py"),
                "--check",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed["status"], "PASS")
        self.assertEqual(parsed["live_ledger_bytes"], 0)

    def test_11_p2_hardening_duplicates_sha_infeasible_comma_and_partial_tuples(
        self,
    ) -> None:
        base_recs = scorer.build_synthetic_passing_records()

        # 1a. Duplicate run_id rejected fail-closed
        dup_recs = [dict(base_recs[0]), dict(base_recs[0])]
        raw_dup = scorer._to_jsonl(dup_recs)
        rep_dup, rc_dup = scorer.score_jsonl_text(
            raw_dup, len(raw_dup.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_dup, 2)
        self.assertEqual(rep_dup["verdict"], "INVALID_LEDGER_FAIL_CLOSED")
        self.assertTrue(any("duplicate run_id" in err for err in rep_dup["errors"]))

        # 1b. Non-64-hex draft_text_sha256 rejected fail-closed
        for bad_sha in ("deadbeef", "g" * 64, "a" * 63, "a" * 65):
            rec = dict(base_recs[0])
            rec["draft_text_sha256"] = bad_sha
            raw_sha = scorer._to_jsonl([rec])
            rep_sha, rc_sha = scorer.score_jsonl_text(
                raw_sha, len(raw_sha.encode("utf-8")), base_dir=HERE
            )
            self.assertEqual(rc_sha, 2, f"Should reject {bad_sha!r}")
            self.assertEqual(rep_sha["verdict"], "INVALID_LEDGER_FAIL_CLOSED")
            self.assertTrue(
                any("draft_text_sha256" in err for err in rep_sha["errors"])
            )

        # 2. All comma records marked balanced_sharing_feasible=False -> NOT_APPLICABLE
        infeas_recs = scorer.build_synthetic_passing_records()
        for rec in infeas_recs:
            if "comma_h" in rec:
                rec["balanced_sharing_feasible"] = False
                rec["max_voice_overload"] = 7153
        raw_inf = scorer._to_jsonl(infeas_recs)
        rep_inf, rc_inf = scorer.score_jsonl_text(
            raw_inf, len(raw_inf.encode("utf-8")), base_dir=HERE
        )
        self.assertEqual(rc_inf, 0, json.dumps(rep_inf))
        comma_res = rep_inf["kill_criteria"]["K3"]["comma_sharing_minimax_check"]
        self.assertEqual(comma_res["status"], "NOT_APPLICABLE")
        self.assertEqual(comma_res["feasible_comma_records_count"], 0)
        self.assertGreater(comma_res["comma_records_count"], 0)
        self.assertEqual(rep_inf["verdict"], "INCONCLUSIVE_NO_PLAN")

        # 3. Partial handoff / comma tuples fail-closed (both validate and evaluate_k3)
        spec = scorer.load_and_verify_spec(HERE)
        partial_cases = (
            {"handoff_strategy": "FollowableHarmony"},
            {"handoff_survived": True},
            {"regime_shift_bounded": True},
            {"comma_h": 7153},
            {"comma_h": 7153, "comma_n": 12},
            {"balanced_sharing_feasible": True},
        )
        for idx, extra in enumerate(partial_cases):
            rec = scorer._make_record(
                run_id=f"partial-{idx}",
                arm="Arm1_OwnDraft",
                task_id="P01",
                split="primary",
                diagnostic_probe_correct=True,
                extra=extra,
            )
            raw_p = scorer._to_jsonl([rec])
            rep_p, rc_p = scorer.score_jsonl_text(
                raw_p, len(raw_p.encode("utf-8")), base_dir=HERE
            )
            self.assertEqual(rc_p, 2, f"Should fail-closed on {extra}")
            self.assertEqual(rep_p["verdict"], "INVALID_LEDGER_FAIL_CLOSED")

            k3_direct = scorer.evaluate_k3([rec], spec)
            self.assertEqual(k3_direct["status"], "INVALID_PARTIAL_TUPLE")

    def test_12_removing_handoff_evidence_cannot_clear_a_failed_comparison(self) -> None:
        rows = scorer.build_synthetic_passing_records()
        for row in rows:
            if row.get("handoff_strategy") == "FollowableHarmony":
                row["handoff_survived"] = False

        def score():
            raw = scorer._to_jsonl(rows)
            return scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=scorer.synthetic_k3_plan())

        report, rc = score()
        self.assertEqual((report["verdict"], rc), ("KILLED_BY_K1_K2_K3", 1))
        # Even if every missing B failed, A cannot beat B with zero successes.
        for arm, expected, status, code in (
            ("OpaqueSuccess", "KILLED_BY_K1_K2_K3", "KILLED", 1),
            ("FollowableHarmony", "INCONCLUSIVE_MISSING_OBSERVATIONS",
             "INCONCLUSIVE_MISSING_OBSERVATIONS", 0),
        ):
            for row in rows:
                if row.get("handoff_strategy") == arm:
                    for key in (*scorer.HANDOFF_TUPLE_FIELDS, "regime_shift_bounded"):
                        row.pop(key, None)
            report, rc = score()
            self.assertEqual(report["verdict"], expected)
            self.assertEqual(report["kill_criteria"]["K3"]["status"], status)
            self.assertEqual(rc, code)
        rows[0]["private_state_isolated"] = False
        report, rc = score()
        self.assertEqual((report["verdict"], rc), ("KILLED_BY_K1_K2_K3", 1))

    def test_13_scores_never_authenticate_a_ledger(self) -> None:
        rows = scorer.build_synthetic_passing_records()
        for row in rows:
            row["participant_kind"] = "unverified"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "input.jsonl"
            for kind, standing in (("unverified", "INPUT_PROVENANCE_UNVERIFIED"),
                                   ("synthetic_self_test", scorer.SYNTHETIC_STANDING)):
                rows[0]["participant_kind"] = kind
                path.write_text(scorer._to_jsonl(rows), encoding="utf-8")
                report, rc = scorer.score_ledger_file(path, HERE, k3_plan=scorer.synthetic_k3_plan())
                self.assertEqual(rc, 0)
                self.assertEqual(report["verdict"], "CRITERIA_MET_ON_INPUT")
                self.assertEqual(report["evidence_standing"], standing)
        for row in rows:
            for key in (*scorer.COMMA_TUPLE_FIELDS, "balanced_sharing_feasible"):
                row.pop(key, None)
        raw = scorer._to_jsonl(rows)
        report, _ = scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=scorer.synthetic_k3_plan())
        self.assertEqual(report["verdict"], "INCONCLUSIVE_MISSING_OBSERVATIONS")

    def test_14_one_omitted_failure_is_decisive_only_in_some_histories(self) -> None:
        rows = scorer.build_synthetic_passing_records()
        plan = scorer.synthetic_k3_plan()
        by_id = {row["run_id"]: row for row in rows}
        for arm in scorer.STRATEGIES:
            for i, rid in enumerate(plan[arm]):
                by_id[rid]["handoff_survived"] = i < 2

        def score(roster=plan):
            raw = scorer._to_jsonl(rows)
            report, _ = scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=roster)
            return report["verdict"], report["kill_criteria"]["K3"]["handoff_survival_check"]

        self.assertEqual(score()[0], "KILLED_BY_K1_K2_K3")
        lost = by_id["pass-a1-P03"]
        for key in (*scorer.HANDOFF_TUPLE_FIELDS, "regime_shift_bounded"):
            lost.pop(key)
        no_plan_verdict, no_plan_handoff = score(None)
        self.assertEqual(no_plan_verdict, "INCONCLUSIVE_NO_PLAN")
        self.assertEqual(no_plan_handoff["status"], "INCONCLUSIVE_NO_PLAN")
        self.assertNotIn("survival_gap", no_plan_handoff)
        self.assertEqual(no_plan_handoff["observed_only_survival_gap"]["exact"], "1/6")
        verdict, handoff = score()
        self.assertEqual(verdict, "INCONCLUSIVE_MISSING_OBSERVATIONS")
        self.assertEqual(handoff["FollowableHarmony_missing"], ["pass-a1-P03"])
        self.assertEqual(handoff["survival_gap"]["exact"], "1/6")
        self.assertNotIn("observed_only_survival_gap", handoff)
        self.assertEqual(handoff["gap_bounds"]["lower"]["exact"], "0/1")
        self.assertEqual(handoff["gap_bounds"]["upper"]["exact"], "1/4")
        # A different roster can fit the same observations. Neither is authenticated.
        alternate = scorer.synthetic_k3_plan()
        alternate["FollowableHarmony"].remove("pass-a1-P03")
        self.assertEqual(score(alternate)[0], "CRITERIA_MET_ON_INPUT")
        by_id["pass-a1-P04"]["handoff_survived"] = True
        self.assertEqual(score()[0], "CRITERIA_MET_ON_INPUT")
        rows.remove(lost)  # The handoff bound is unchanged, sharing and isolation go missing.
        self.assertEqual(score()[1]["status"], "PASS")
        self.assertNotEqual(score()[0], "CRITERIA_MET_ON_INPUT")

    def test_15_bounds_agree_with_all_binary_completions(self) -> None:
        plan = scorer.synthetic_k3_plan()
        # Four planned opportunities per arm, 15 (successes, missing) pairs each.
        counts = [(s, m) for s in range(5) for m in range(5 - s)]
        threshold = Fraction(3, 20)
        for (sa, ma), (sb, mb) in product(counts, repeat=2):
            rows = []
            for arm, s, m in zip(scorer.STRATEGIES, (sa, sb), (ma, mb)):
                for i, rid in enumerate(plan[arm][:4 - m]):
                    rows.append(dict(run_id=rid, regime_shift_bounded=True,
                                     handoff_strategy=arm, handoff_survived=i < s))
            result = scorer._handoff_check(rows, plan, threshold)
            possibilities = {
                Fraction(sa + sum(a) - sb - sum(b), 4)
                for a in product((0, 1), repeat=ma) for b in product((0, 1), repeat=mb)
            }
            self.assertEqual(result["gap_bounds"]["lower"], scorer.frac_obj(min(possibilities)))
            self.assertEqual(result["gap_bounds"]["upper"], scorer.frac_obj(max(possibilities)))
            decisions = {x >= threshold for x in possibilities}
            expected = ("INCONCLUSIVE_MISSING_OBSERVATIONS" if len(decisions) > 1
                        else "PASS" if True in decisions else "KILLED")
            self.assertEqual(result["status"], expected)

    def test_16_assignment_mismatch_and_selective_sharing(self) -> None:
        rows = scorer.build_synthetic_passing_records()
        raw = scorer._to_jsonl(rows)
        for bad in ([], [1], [""], ["pass-a1-P01"] * 2, ["pass-a4-P01"], ["other"]):
            plan = scorer.synthetic_k3_plan()
            plan["FollowableHarmony"] = bad
            self.assertEqual(scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)[1], 2)
        plan = scorer.synthetic_k3_plan()
        for field, value in (("regime_shift_bounded", False), ("balanced_sharing_feasible", False),
                             ("handoff_strategy", "OpaqueSuccess"), ("handoff_strategy", "typo")):
            changed = scorer._to_jsonl([{**rows[0], field: value}, *rows[1:]])
            self.assertEqual(scorer.score_jsonl_text(changed, len(changed.encode()), k3_plan=plan)[1], 2)
        for key in (*scorer.COMMA_TUPLE_FIELDS, "balanced_sharing_feasible"):
            del rows[0][key]
        raw = scorer._to_jsonl(rows)
        report, _ = scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)
        self.assertEqual(report["verdict"], "INCONCLUSIVE_MISSING_OBSERVATIONS")
        sharing = report["kill_criteria"]["K3"]["comma_sharing_minimax_check"]
        self.assertEqual(sharing["missing_run_ids"], ["pass-a1-P01"])

    def test_17_cli_does_not_infer_the_plan_from_the_input(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "input.jsonl"
            path.write_text(scorer._to_jsonl(scorer.build_synthetic_passing_records()))
            plan = Path(tmp) / "plan.json"
            plan.write_text(json.dumps(scorer.synthetic_k3_plan()))
            cmd = [sys.executable, "-B", "-O", str(HERE / "score_live_runs.py"), "--ledger", str(path)]
            result = subprocess.run(cmd, capture_output=True, text=True, check=True)
            self.assertEqual(json.loads(result.stdout)["verdict"], "INCONCLUSIVE_NO_PLAN")
            cmd.extend(["--k3-plan", str(plan)])
            result = subprocess.run(cmd, capture_output=True, text=True, check=True)
            self.assertEqual(json.loads(result.stdout)["verdict"], "CRITERIA_MET_ON_INPUT")
            plan.write_text('{"FollowableHarmony": [],' + plan.read_text()[1:])
            result = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(json.loads(result.stdout)["status"], "INVALID_K3_PLAN")


    def test_18_isolation_also_covers_runs_outside_both_comparisons(self) -> None:
        plan = scorer.synthetic_k3_plan()
        rows = scorer.build_synthetic_passing_records()
        leak = next(r for r in rows if r["run_id"] == "pass-a3-P01")
        leak["private_state_isolated"] = False
        raw = scorer._to_jsonl(rows)
        self.assertEqual(scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)[1], 1)
        rows.remove(leak)
        raw = scorer._to_jsonl(rows)
        report, _ = scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)
        k3 = report["kill_criteria"]["K3"]
        self.assertEqual(k3["handoff_survival_check"]["status"], "PASS")
        self.assertEqual(k3["comma_sharing_minimax_check"]["status"], "PASS")
        self.assertEqual(k3["private_state_isolation_check"]["missing_run_ids"], ["pass-a3-P01"])
        self.assertEqual(report["verdict"], "INCONCLUSIVE_MISSING_OBSERVATIONS")
        rows[0]["run_id"] = "unassigned"
        raw = scorer._to_jsonl(rows)
        self.assertEqual(scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)[1], 2)


    def test_19_no_eligible_sharing_is_distinct_from_missing_an_expected_result(self) -> None:
        rows = scorer.build_synthetic_passing_records()
        for row in rows:
            if "comma_h" in row:
                row["balanced_sharing_feasible"] = False
        plan = scorer.synthetic_k3_plan()
        plan["balanced_sharing"] = []
        raw = scorer._to_jsonl(rows)
        report, _ = scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)
        k3 = report["kill_criteria"]["K3"]
        self.assertEqual(k3["handoff_survival_check"]["status"], "PASS")
        self.assertEqual(k3["comma_sharing_minimax_check"]["status"], "NOT_APPLICABLE")
        self.assertEqual(report["verdict"], "INCONCLUSIVE_MISSING_OBSERVATIONS")
        for row in rows:
            if row.get("handoff_strategy") == "OpaqueSuccess":
                row["regime_shift_bounded"] = False
        plan["OpaqueSuccess"] = []
        raw = scorer._to_jsonl(rows)
        report, _ = scorer.score_jsonl_text(raw, len(raw.encode()), k3_plan=plan)
        handoff = report["kill_criteria"]["K3"]["handoff_survival_check"]
        self.assertEqual(handoff["status"], "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON")
        self.assertNotIn("gap_bounds", handoff)


if __name__ == "__main__":
    unittest.main(verbosity=2)
