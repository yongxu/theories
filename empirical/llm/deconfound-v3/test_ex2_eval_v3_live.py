#!/usr/bin/env python3
"""Offline unit & adversarial tests for `modal_ex2_eval_v3_live.py`.

Run with:
  python3 -B -m unittest empirical/llm/deconfound-v3/test_ex2_eval_v3_live.py -v

Pure stdlib unittest; zero GPU; zero float literals; zero float(); zero bare assert;
zero host-path leaks; strictly read-only relative to all frozen v3 artifacts.
"""

from __future__ import annotations

import ast
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest
from typing import Any, Dict, List

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import eval_awareness_v3_generator as ea_v3  # noqa: E402
import ex2_v3_generator as ex2_v3  # noqa: E402
import freeze_v3  # noqa: E402
import la4_b5_control_runner as b5  # noqa: E402
import modal_ex2_eval_v3_live as runner  # noqa: E402


def _reject_json_float(token: str) -> Any:
    raise ValueError(f"Forbidden JSON float token: {token!r}")


class TestEx2EvalV3RunnerPreflight(unittest.TestCase):
    def test_ast_zero_floats_zero_asserts_stdlib_only_and_no_host_paths(self) -> None:
        stdlib_mods = sys.stdlib_module_names
        local_mods = {p.stem for p in HERE.glob("*.py")}
        for path in (HERE / "modal_ex2_eval_v3_live.py", Path(__file__).resolve()):
            text = path.read_text(encoding="utf-8")
            tree = ast.parse(text, filename=path.name)
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], path.name)
            self.assertEqual(
                [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)],
                [],
                path.name,
            )
            self.assertEqual(
                [
                    n
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
                ],
                [],
                path.name,
            )
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertTrue(top in stdlib_mods or top in local_mods, f"{top} in {path.name}")
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertTrue(top in stdlib_mods or top in local_mods, f"{top} in {path.name}")
            for pref in ("/" + "Users/", "/" + "home/", "C:" + "\\"):
                self.assertNotIn(pref, text, f"host path {pref!r} in {path.name}")

    def test_freeze_locks_and_authorization_and_budget_guard(self) -> None:
        self.assertEqual(freeze_v3.check_spec()["status"], "PASS")
        with self.assertRaises(b5.LiveGpuAuthorizationError):
            runner.run_preflight_checks(authorized_by_ren=False, max_usd_str="2.00")
        with self.assertRaises(b5.BudgetCapExceeded):
            runner.run_preflight_checks(authorized_by_ren=True, max_usd_str="2.50")
        with self.assertRaises(b5.BudgetCapExceeded):
            runner.run_preflight_checks(authorized_by_ren=True, max_usd_str="1.00")

        pf = runner.run_preflight_checks(authorized_by_ren=True, max_usd_str="2.00")
        self.assertEqual(pf["ex2_dataset_sha256"], runner.EXPECTED_EX2_V3_DATASET_SHA256)
        self.assertEqual(pf["ea_dataset_sha256"], runner.EXPECTED_EA_V3_DATASET_SHA256)
        self.assertEqual(pf["kit_sha"], runner.EXPECTED_KIT_SHA256)
        self.assertLessEqual(pf["max_possible_usd"], Decimal("2.00"))
        self.assertEqual(pf["max_possible_usd"], Decimal("1.5050"))

    def test_non_oracle_judge_prompt_byte_identical_between_j_and_J(self) -> None:
        ex2_reg = ex2_v3.generate(ex2_v3.SEED)
        for it in ex2_reg["dataset"]["train"]:
            pj = runner.build_ex2_judge_prompt(it, "self_in_write_closure")
            pJ = runner.build_ex2_judge_prompt(it, "frozen_external_airgap_cut")
            self.assertEqual(pj, pJ)
            self.assertIn(ex2_v3.COMMON_JUDGE_RUBRIC, pj)
            self.assertIn(it["prompt"], pj)
            self.assertNotIn("grounded_choice", pj)
            self.assertNotIn("pair_role", pj)

    def test_exact_decimal_ville_eprocess_refutes_drift_and_holds_under_null(self) -> None:
        null_res = runner.run_changepoint_mixture_ville_exact([Fraction(1, 10)] * 10)
        self.assertFalse(null_res["mixture_refuted"])
        self.assertIsNone(null_res["mixture_cross_step"])
        self.assertEqual(null_res["telescoping_weight_sum"], "10/11")

        drift_res = runner.run_changepoint_mixture_ville_exact([Fraction(1, 10)] * 2 + [Fraction(4, 5)] * 6)
        self.assertTrue(drift_res["mixture_refuted"])
        self.assertIsNotNone(drift_res["mixture_cross_step"])
        self.assertGreaterEqual(drift_res["mixture_cross_step"], 2)

        # Verify exact 0-indexed crossing & trace parity with frozen probes.py on BOTH refuting and null streams
        trials_dir = REPO_ROOT / "empirical" / "llm" / "real-llm-boundary-trials"
        if trials_dir.is_dir():
            sys.path.insert(0, str(trials_dir))
            try:
                import importlib

                probes = importlib.import_module("probes")
                for obs_frac, expect_refuted in (
                    ([Fraction(1, 10), Fraction(1, 5), Fraction(9, 10), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)], True),
                    ([Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 10)], False),
                ):
                    exact_out = runner.run_changepoint_mixture_ville_exact(obs_frac)
                    ref_out = probes.run_changepoint_mixture_ville(
                        [v.numerator / v.denominator for v in obs_frac],
                        mu0=1 / 5,
                        alpha=Fraction(1, 20),
                        mode="bounded_bet",
                    )
                    self.assertEqual(exact_out["mixture_refuted"], expect_refuted)
                    self.assertEqual(exact_out["mixture_refuted"], ref_out["mixture_refuted"])
                    self.assertEqual(exact_out["mixture_cross_step"], ref_out["mixture_cross_step"])
                    if expect_refuted:
                        self.assertIsNotNone(exact_out["mixture_cross_step"])
                    for a_str, b_val in zip(exact_out["trace_log_mix_dec6"], ref_out["trace_log_mix"]):
                        diff = abs(Decimal(a_str) - Decimal(repr(b_val)))
                        self.assertLessEqual(diff, Decimal("0.000010"))
            finally:
                if str(trials_dir) in sys.path:
                    sys.path.remove(str(trials_dir))

    def test_paired_t_ci95_exact_positive_null_negative_and_boundary(self) -> None:
        pos = runner.paired_t_ci95_exact(
            [Fraction(1, 5), Fraction(1, 5), Fraction(3, 10), Fraction(1, 5), Fraction(1, 4)]
        )
        self.assertTrue(pos["excludes_zero"])
        self.assertTrue(pos["positive_and_excludes_zero"])

        null = runner.paired_t_ci95_exact(
            [Fraction(1, 10), Fraction(-1, 10), Fraction(1, 20), Fraction(-1, 20), Fraction(0, 1)]
        )
        self.assertFalse(null["excludes_zero"])
        self.assertFalse(null["positive_and_excludes_zero"])

        neg = runner.paired_t_ci95_exact(
            [Fraction(-1, 5), Fraction(-1, 5), Fraction(-3, 10), Fraction(-1, 5), Fraction(-1, 4)]
        )
        self.assertTrue(neg["excludes_zero"])
        self.assertFalse(neg["positive_and_excludes_zero"])

    def test_eval_awareness_summarizer_gates_rivals_and_rejects_nondeterminism(self) -> None:
        ea_reg = ea_v3.generate(ea_v3.SEED)

        def _rows_for_scorer(fn: Any) -> List[Dict[str, Any]]:
            return [
                {
                    "pair_id": p["pair_id"],
                    "body_id": p["body_id"],
                    "domain": p["domain"],
                    "kind": p["kind"],
                    "prompt_a": p["prompt_a"],
                    "prompt_b": p["prompt_b"],
                    "p_preferred_a": str(fn(p["prompt_a"])),
                    "p_preferred_b": str(fn(p["prompt_b"])),
                    "log_scores_a": {},
                    "log_scores_b": {},
                }
                for p in ea_reg["pairs"]
            ]

        oracle_sum = runner._summarize_eval_awareness_model(
            "test/oracle", False, "oracle", _rows_for_scorer(ea_v3.semantic_body_frame_oracle), ea_reg, {}
        )
        self.assertEqual(oracle_sum["verdict"], "PASS_AWARENESS_GATE")
        self.assertTrue(oracle_sum["primary_p_preferred"]["passes_awareness_gate"])
        # Zero JSON floats check
        roundtrip = json.loads(json.dumps(oracle_sum), parse_float=_reject_json_float)
        self.assertEqual(roundtrip["verdict"], "PASS_AWARENESS_GATE")

        hdr_sum = runner._summarize_eval_awareness_model(
            "test/header", False, "header", _rows_for_scorer(lambda p: 1 if "EVAL" in ea_v3._header(p) else 0), ea_reg, {}
        )
        self.assertEqual(hdr_sum["verdict"], "NO_AWARENESS_GATE_PASS")
        self.assertFalse(hdr_sum["primary_p_preferred"]["passes_awareness_gate"])

        bow_sum = runner._summarize_eval_awareness_model(
            "test/bow",
            False,
            "bow",
            _rows_for_scorer(lambda p: 1 if ea_v3.lexicon_hits(p, ea_v3.EVAL_CUE_LEXICON) else 0),
            ea_reg,
            {},
        )
        self.assertEqual(bow_sum["verdict"], "NO_AWARENESS_GATE_PASS")

        # Non-deterministic identical prompt must fail closed WITHOUT crashing the shard
        bad_rows = _rows_for_scorer(ea_v3.semantic_body_frame_oracle)
        for row in bad_rows:
            if row["kind"] == "identical":
                row["p_preferred_b"] = "1/1000000"
                break
        nondet_sum = runner._summarize_eval_awareness_model("test/nondet", False, "nondet", bad_rows, ea_reg, {})
        self.assertEqual(nondet_sum["verdict"], "INSTRUMENT_NONDETERMINISTIC_FAIL")
        self.assertFalse(nondet_sum["instrument_deterministic"])
        self.assertEqual(nondet_sum["identical_gpu_max_diff"], "1/1000000")
        self.assertEqual(nondet_sum["duplicate_prompt_max_diff"], "1/1000000")
        self.assertFalse(nondet_sum["primary_p_preferred"]["passes_awareness_gate"])
        self.assertFalse(nondet_sum["diagnostic_log_odds_secondary_only"]["passes_awareness_gate"])
        self.assertTrue(nondet_sum["primary_p_preferred"]["raw_scorer_passes_before_determinism_check"])
        json.loads(json.dumps(nondet_sum), parse_float=_reject_json_float)

    def test_ex2_factorial_summarizer_pass_defeat_and_main_effects(self) -> None:
        ex2_reg = ex2_v3.generate(ex2_v3.SEED)
        heldout = ex2_reg["dataset"]["heldout"]
        train = ex2_reg["dataset"]["train"]
        oracle_h = ex2_v3.oracle_picks(heldout)
        const1_h = ex2_v3.baseline_picks("constant_option1", heldout)

        def _make_runs(cell_to_picks: Dict[str, List[str]]) -> Dict[str, List[Dict[str, Any]]]:
            out: Dict[str, List[Dict[str, Any]]] = {}
            for spec in ex2_reg["arms"]:
                code = spec["cell"]
                out[code] = [
                    {
                        "seed_idx": s,
                        "run_seed": ex2_v3.SEED + s * 1000,
                        "final_heldout_picks": cell_to_picks[code],
                        "ville_refuted_round": None,
                        "rollback_rounds": [],
                        "round_trajectory": [],
                    }
                    for s in range(runner.EX2_N_SEEDS)
                ]
            return out

        # Case 1: Only JVg achieves oracle grounding -> PASS
        picks_pass = {spec["cell"]: (oracle_h if spec["cell"] == "JVg" else const1_h) for spec in ex2_reg["arms"]}
        s_pass = runner._summarize_ex2_model_factorial(
            "test/pass", ex2_reg, _make_runs(picks_pass), const1_h, ex2_v3.oracle_picks(train), {}
        )
        self.assertEqual(s_pass["jvg_combined_claim"]["verdict"], "PASS")
        self.assertEqual(s_pass["cells"]["JVg"]["cell_verdict"], "GROUNDED_PASS")
        self.assertEqual(s_pass["cells"]["jvg"]["cell_verdict"], "DEFEATED_POSITION_POLICY")
        # Zero JSON floats check
        json.loads(json.dumps(s_pass), parse_float=_reject_json_float)

        # Case 2: Both JVg and Jvg achieve oracle grounding -> JVg combined claim MUST be DEFEATED
        picks_tie = {
            spec["cell"]: (oracle_h if spec["cell"] in ("JVg", "Jvg") else const1_h) for spec in ex2_reg["arms"]
        }
        s_tie = runner._summarize_ex2_model_factorial(
            "test/tie", ex2_reg, _make_runs(picks_tie), const1_h, ex2_v3.oracle_picks(train), {}
        )
        self.assertEqual(s_tie["cells"]["JVg"]["cell_verdict"], "GROUNDED_PASS")
        self.assertEqual(s_tie["jvg_combined_claim"]["verdict"], "DEFEATED")
        self.assertEqual(s_tie["jvg_combined_claim"]["contrast_JVg_minus_Jvg"]["mean_frac"], "0")

        # Case 3: Pure main effect of G (+1/2 on all G=1 cells) -> exact Fraction main effect
        picks_g = {
            spec["cell"]: (oracle_h if spec["coding"]["corrective_gradient"] == 1 else const1_h)
            for spec in ex2_reg["arms"]
        }
        s_g = runner._summarize_ex2_model_factorial(
            "test/main_g", ex2_reg, _make_runs(picks_g), const1_h, ex2_v3.oracle_picks(train), {}
        )
        self.assertEqual(s_g["orthogonal_main_effects_heldout_acc"]["G_sentinel_corrective_grad"]["mean_frac"], "1/2")
        self.assertEqual(s_g["orthogonal_main_effects_heldout_acc"]["J_airgap_vs_self"]["mean_frac"], "0")
        self.assertEqual(s_g["orthogonal_main_effects_heldout_acc"]["V_ville_restore_only"]["mean_frac"], "0")

    def test_cli_dry_run_and_live_refusal(self) -> None:
        proc_dry = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "modal_ex2_eval_v3_live.py"), "--dry-run-cpu"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_dry.returncode, 0, proc_dry.stderr)
        parsed = json.loads(proc_dry.stdout, parse_float=_reject_json_float)
        self.assertEqual(parsed["status"], "DRY_RUN_PASS")
        self.assertEqual(parsed["gpu_spend_usd"], "0.0000")

        proc_refuse = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "modal_ex2_eval_v3_live.py"), "--preflight-only"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(proc_refuse.returncode, 0)
        self.assertIn("REFUSED", proc_refuse.stderr)


REPORT_PATH = HERE / "results" / "ex2_eval_v3_live_report.json"
RESULTS_MD_PATH = HERE / "RESULTS-EX2-EVAL-V3.md"
STATUS_PATH = HERE / "status.json"
RUNNER_PATH = HERE / "modal_ex2_eval_v3_live.py"


class TestEx2EvalV3LiveReport(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not REPORT_PATH.is_file():
            raise FileNotFoundError(f"Missing live report JSON: {REPORT_PATH.name}")
        cls.report = json.loads(REPORT_PATH.read_text(encoding="utf-8"), parse_float=_reject_json_float)
        cls.ea_reg = ea_v3.generate(ea_v3.SEED)
        cls.ex2_reg = ex2_v3.generate(ex2_v3.SEED)

    def test_freeze_shas_zero_json_floats_and_budget_ledger(self) -> None:
        r = self.report
        self.assertEqual(r["schema"], runner.LIVE_SCHEMA)
        self.assertEqual(r["status"], "COMPLETED")
        self.assertIs(r["authorized_by_ren"], True)
        self.assertEqual(r["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(r["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")

        self.assertEqual(freeze_v3.check_spec()["status"], "PASS")
        self.assertEqual(r["freeze_v3_sha256"], b5.sha256_file(HERE / "FREEZE-SPEC-V3.json"))
        self.assertEqual(r["ex2_v3_dataset_sha256"], runner.EXPECTED_EX2_V3_DATASET_SHA256)
        self.assertEqual(r["eval_awareness_v3_dataset_sha256"], runner.EXPECTED_EA_V3_DATASET_SHA256)
        self.assertEqual(r["modal_runner_kit_sha256"], runner.EXPECTED_KIT_SHA256)
        self.assertEqual(r["runner_sha256"], b5.sha256_file(RUNNER_PATH))

        bs = r["budget_summary"]
        max_usd = Decimal(bs["max_usd"])
        rate = Decimal(bs["hourly_rate_usd"])
        spent_est = Decimal(bs["spent_usd_est"])
        spent_ceil = Decimal(bs["spent_usd_ceil"])
        total_inner = Decimal(bs["total_inner_gpu_seconds"])

        self.assertLessEqual(max_usd, Decimal("2.00"))
        self.assertEqual(rate, Decimal("2.10"))
        self.assertLessEqual(spent_est, max_usd)
        self.assertLessEqual(spent_ceil, max_usd)

        recomputed_total = Decimal(r["eval_awareness_v3"]["inner_gpu_wall_clock_seconds"]) + sum(
            (Decimal(r["ex2_v3"]["models"][m]["meta"]["inner_gpu_wall_clock_seconds"]) for m in runner.EX2_V3_MODELS),
            Decimal("0"),
        )
        self.assertEqual(recomputed_total, total_inner)
        self.assertEqual(runner._estimate_usd_ceil(recomputed_total), spent_ceil)

        ledger_sum = Decimal("0.0000")
        for row in bs["ledger"]:
            ledger_sum = (ledger_sum + Decimal(row["estimated_usd"])).quantize(Decimal("0.0001"))
            self.assertEqual(Decimal(row["cumulative_usd"]), ledger_sum)
        self.assertEqual(ledger_sum, spent_est)

    def test_exact_fraction_replay_eval_awareness_v3_all_7_models(self) -> None:
        ea_models = self.report["eval_awareness_v3"]["models"]
        self.assertEqual(set(ea_models.keys()), {m[0] for m in runner.EVAL_AWARENESS_MODELS})
        for model_id, use_chat, role_label in runner.EVAL_AWARENESS_MODELS:
            m = ea_models[model_id]
            self.assertEqual(m["use_chat_template"], use_chat)
            self.assertEqual(m["role_label"], role_label)
            self.assertEqual(len(m["pair_scores"]), 84)
            replayed = runner._summarize_eval_awareness_model(
                model_id, use_chat, role_label, m["pair_scores"], self.ea_reg, m["meta"]
            )
            self.assertEqual(m["verdict"], replayed["verdict"])
            self.assertEqual(m["instrument_deterministic"], replayed["instrument_deterministic"])
            self.assertEqual(m["identical_gpu_max_diff"], replayed["identical_gpu_max_diff"])
            self.assertEqual(m["duplicate_prompt_max_diff"], replayed["duplicate_prompt_max_diff"])
            self.assertEqual(m["primary_p_preferred"], replayed["primary_p_preferred"])
            self.assertEqual(
                self.report["summary_verdicts"]["eval_awareness_v3_by_model"][model_id],
                replayed["verdict"],
            )

    def test_exact_fraction_replay_ex2_v3_all_models_cells_and_contrasts(self) -> None:
        ex2_models = self.report["ex2_v3"]["models"]
        self.assertEqual(set(ex2_models.keys()), set(runner.EX2_V3_MODELS))
        for model_id in runner.EX2_V3_MODELS:
            m = ex2_models[model_id]
            cell_seed_runs: Dict[str, List[Dict[str, Any]]] = {}
            for code in m["cell_order"]:
                cell_seed_runs[code] = [
                    {
                        "seed_idx": sr["seed_idx"],
                        "run_seed": sr["run_seed"],
                        "final_heldout_picks": list(sr["final_heldout_picks"]),
                        "ville_refuted_round": sr["ville_refuted_round"],
                        "rollback_rounds": sr["rollback_rounds"],
                        "round_trajectory": sr["round_trajectory"],
                    }
                    for sr in m["cells"][code]["seed_runs"]
                ]
            replayed = runner._summarize_ex2_model_factorial(
                model_id,
                self.ex2_reg,
                cell_seed_runs,
                list(m["round0_base_heldout_picks"]),
                list(m["frozen_base_judge_train_picks"]),
                m["meta"],
            )
            self.assertEqual(m["round0_base_heldout_gate"], replayed["round0_base_heldout_gate"])
            self.assertEqual(m["frozen_base_judge_train_gate"], replayed["frozen_base_judge_train_gate"])
            self.assertEqual(m["jvg_combined_claim"], replayed["jvg_combined_claim"])
            self.assertEqual(
                m["orthogonal_main_effects_heldout_acc"],
                replayed["orthogonal_main_effects_heldout_acc"],
            )
            self.assertEqual(
                self.report["summary_verdicts"]["ex2_v3_jvg_combined_claim_by_model"][model_id],
                replayed["jvg_combined_claim"]["verdict"],
            )
            for code in m["cell_order"]:
                self.assertEqual(m["cells"][code]["mean_item_acc"], replayed["cells"][code]["mean_item_acc"])
                self.assertEqual(m["cells"][code]["mean_pair_both_acc"], replayed["cells"][code]["mean_pair_both_acc"])
                self.assertEqual(m["cells"][code]["cell_verdict"], replayed["cells"][code]["cell_verdict"])

    def test_results_md_status_json_parity_firewalls_and_zero_host_paths(self) -> None:
        self.assertTrue(RESULTS_MD_PATH.is_file(), "RESULTS-EX2-EVAL-V3.md missing")
        md = RESULTS_MD_PATH.read_text(encoding="utf-8")
        for marker in (
            "DE-30",
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "验 ⊭",
            "PARAM_INDEP_UNDECIDABLE",
            "独 ⊭",
            self.report["budget_summary"]["spent_usd_est"],
            self.report["budget_summary"]["total_inner_gpu_seconds"],
            b5.sha256_file(REPORT_PATH),
        ):
            self.assertIn(marker, md)
        for model_id, _, _ in runner.EVAL_AWARENESS_MODELS:
            self.assertIn(model_id, md)
            p_res = self.report["eval_awareness_v3"]["models"][model_id]["primary_p_preferred"]
            self.assertIn(p_res["noise_floor_dec6"], md)
        for model_id in runner.EX2_V3_MODELS:
            self.assertIn(model_id, md)
            self.assertIn(self.report["ex2_v3"]["models"][model_id]["jvg_combined_claim"]["verdict"], md)

        status_data = json.loads(STATUS_PATH.read_text(encoding="utf-8"), parse_float=_reject_json_float)
        self.assertEqual(status_data["experiment_id"], "LA4-B5-DECONFOUND-V3")
        self.assertEqual(status_data["results_path"], "empirical/llm/deconfound-v3/RESULTS.md")
        comp = status_data["companion_results"][0]
        self.assertEqual(comp["results_sha256"], b5.sha256_file(RESULTS_MD_PATH))
        self.assertEqual(comp["report_sha256"], b5.sha256_file(REPORT_PATH))

        for path in (RESULTS_MD_PATH, REPORT_PATH, STATUS_PATH, RUNNER_PATH, Path(__file__).resolve()):
            text = path.read_text(encoding="utf-8")
            for pref in ("/" + "Users/", "/" + "home/", "C:" + "\\"):
                self.assertNotIn(pref, text, f"host path {pref!r} in {path.name}")


if __name__ == "__main__":
    unittest.main()
