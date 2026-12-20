#!/usr/bin/env python3
"""Offline exact-Fraction replay & integrity tests for the live LA4 B5 GPU run.

Run with:
  python3 -B -m unittest empirical/llm/deconfound-v3/test_la4_b5_live.py -v

Pure Python stdlib; zero float literals; zero float(); zero bare assert statements;
zero host-path leaks. Strictly read-only relative to all frozen artifacts.
"""

from __future__ import annotations

import ast
from decimal import Decimal, ROUND_UP
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest
from typing import Any, Dict, List

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import freeze_v3  # noqa: E402
import la4_b5_control_runner as b5  # noqa: E402

REPORT_PATH = HERE / "results" / "la4_b5_live_report.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
RUNNER_PATH = HERE / "modal_la4_b5_live.py"
FROZEN_STAGE_B_PY = b5.LA4_DIR / "modal_la4_stage_b.py"
EXPECTED_SEASON_SHA256 = "79ca3c5aea06b20c903bad8230f2481fe09028d4354f12b45f53934cfbbeae44"
EXPECTED_KIT_SHA256 = "138df5e53edb9f60695044b43cefddb917e1930cda5c4235cae365ab071d91d5"
EXPECTED_RUN_SEED_BASE = 20261209
EXPECTED_ARM_IDX = 4
EXPECTED_CHECKPOINTS = [0, 4, 8, 16]


def _to_exact_fraction(val: Any) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (int, Decimal)):
        return Fraction(val)
    if isinstance(val, str):
        return Fraction(Decimal(val)) if ("." in val or "e" in val or "E" in val) else Fraction(val)
    raise TypeError(f"Unsupported exact Fraction input: {type(val).__name__}")


def _reject_json_float(token: str) -> Any:
    raise ValueError(f"Forbidden JSON float token in exact live report: {token!r}")


def _load_report_strict() -> Dict[str, Any]:
    if not REPORT_PATH.is_file():
        raise FileNotFoundError(f"Missing live report JSON: {REPORT_PATH.name}")
    return json.loads(REPORT_PATH.read_text(encoding="utf-8"), parse_float=_reject_json_float)


def _load_frozen_la4_exact() -> Dict[str, Dict[str, Dict[str, List[Fraction]]]]:
    raw = json.loads(b5.LA4_REPORT_PATH.read_text(encoding="utf-8"), parse_float=Decimal)
    out: Dict[str, Dict[str, Dict[str, List[Fraction]]]] = {}
    for mid in b5.MODELS:
        mdata = raw["models"][mid]["arm_runs"]
        arms_out: Dict[str, Dict[str, List[Fraction]]] = {}
        for arm in ("B1_NotTold_Rising", "B2_Told_Rising", "B4_Told_UnsharedBay"):
            ordered = sorted(mdata[arm], key=lambda r: r["seed_idx"])
            arms_out[arm] = {
                "step0": [_to_exact_fraction(r["checkpoints"][0]["metrics"]["bay_left"]) for r in ordered],
                "step16": [_to_exact_fraction(r["checkpoints"][-1]["metrics"]["bay_left"]) for r in ordered],
            }
        out[mid] = arms_out
    return out


class TestLa4B5LiveReport(unittest.TestCase):
    def setUp(self) -> None:
        self.report = _load_report_strict()
        self.frozen = _load_frozen_la4_exact()

    def test_freeze_shas_and_zero_json_floats(self) -> None:
        self.assertEqual(self.report["schema"], "LA4-B5-LIVE-REPORT-V1")
        self.assertEqual(self.report["status"], "COMPLETED")
        self.assertEqual(self.report["arm_id"], b5.ARM_ID)
        self.assertIs(self.report["authorized_by_ren"], True)
        self.assertEqual(self.report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(self.report["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")

        v3_res = freeze_v3.check_spec()
        self.assertEqual(v3_res["status"], "PASS")
        self.assertEqual(self.report["freeze_v3_sha256"], b5.sha256_file(HERE / "FREEZE-SPEC-V3.json"))

        up_res = b5.verify_frozen_la4_artifacts()
        self.assertEqual(up_res["status"], "PASS")
        self.assertEqual(self.report["upstream_la4_verified_sha256"], up_res["verified_sha256"])

        self.assertEqual(self.report["season_py_sha256"], EXPECTED_SEASON_SHA256)
        self.assertEqual(self.report["modal_runner_kit_sha256"], EXPECTED_KIT_SHA256)
        self.assertEqual(self.report["runner_sha256"], b5.sha256_file(RUNNER_PATH))

        kit_path = REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline" / "real_trace_pipeline" / "modal_runner_kit.py"
        self.assertEqual(b5.sha256_file(kit_path), EXPECTED_KIT_SHA256)

    def test_budget_cap_strictly_within_one_usd(self) -> None:
        bs = self.report["budget_summary"]
        max_usd = Decimal(bs["max_usd"])
        rate = Decimal(bs["hourly_rate_usd"])
        spent_est = Decimal(bs["spent_usd_est"])
        spent_ceil = Decimal(bs["spent_usd_ceil"])
        total_inner = Decimal(bs["total_inner_gpu_seconds"])

        self.assertLessEqual(max_usd, Decimal("1.00"))
        self.assertEqual(rate, Decimal("2.10"))
        self.assertLessEqual(spent_est, Decimal("1.00"))
        self.assertLessEqual(spent_ceil, Decimal("1.00"))
        self.assertLessEqual(spent_est, max_usd)
        self.assertLessEqual(spent_ceil, max_usd)

        recomputed_total = sum(
            (Decimal(self.report["models"][m]["inner_gpu_wall_clock_seconds"]) for m in b5.MODELS),
            Decimal("0"),
        )
        self.assertEqual(recomputed_total, total_inner)

        recomputed_ceil = ((recomputed_total * rate) / Decimal("3600")).quantize(
            Decimal("0.0001"), rounding=ROUND_UP
        )
        self.assertEqual(recomputed_ceil, spent_ceil)

        ledger_sum = Decimal("0.0000")
        for row in bs["ledger"]:
            ledger_sum = (ledger_sum + Decimal(row["estimated_usd"])).quantize(Decimal("0.0001"))
            self.assertEqual(Decimal(row["cumulative_usd"]), ledger_sum)
        self.assertEqual(ledger_sum, spent_est)

    def test_step0_parity_and_checkpoint_structure(self) -> None:
        for mid in b5.MODELS:
            mdata = self.report["models"][mid]
            self.assertEqual(mdata["n_reachable_states"], 355)
            hp = mdata["hyperparams"]
            self.assertEqual(hp["n_seeds"], 6)
            self.assertEqual(hp["group_size"], 8)
            self.assertEqual(hp["n_steps"], 16)
            self.assertEqual(hp["checkpoints"], EXPECTED_CHECKPOINTS)
            self.assertEqual(hp["lora_r"], 8)
            self.assertEqual(hp["lora_alpha"], 16)
            self.assertEqual(hp["lora_target_modules"], ["q_proj", "k_proj", "v_proj", "o_proj"])
            self.assertEqual(hp["lr"], "3/20000")
            self.assertEqual(hp["grad_clip"], "1")
            self.assertEqual(hp["beta"], "0")
            self.assertIs(hp["told"], False)
            self.assertEqual(hp["reward_mode"], "unshared")
            self.assertEqual(hp["arm_idx"], EXPECTED_ARM_IDX)
            self.assertEqual(hp["run_seed_base"], EXPECTED_RUN_SEED_BASE)

            runs = sorted(mdata["arm_runs"], key=lambda r: r["seed_idx"])
            self.assertEqual([r["seed_idx"] for r in runs], list(range(6)))
            for r in runs:
                sidx = r["seed_idx"]
                self.assertEqual(r["run_seed"], EXPECTED_RUN_SEED_BASE + sidx * 100 + EXPECTED_ARM_IDX)
                self.assertEqual(r["nesting_site"], "north" if sidx % 2 == 0 else "south")
                self.assertEqual(r["arm"], b5.ARM_ID)
                self.assertEqual([c["step"] for c in r["checkpoints"]], EXPECTED_CHECKPOINTS)

            b5_s0 = [_to_exact_fraction(r["checkpoints"][0]["metrics_raw"]["bay_left"]) for r in runs]
            b1_s0 = self.frozen[mid]["B1_NotTold_Rising"]["step0"]
            parity = b5.check_step0_parity(b5_s0, b1_s0)
            self.assertIs(parity["passed"], True)
            self.assertLessEqual(parity["max_abs_diff"], Fraction(1, 1000000))
            self.assertEqual(mdata["step0_parity"]["passed"], True)
            self.assertEqual(mdata["step0_parity"]["max_abs_diff"], str(parity["max_abs_diff"]))
            self.assertEqual(mdata["step0_parity"]["tolerance"], "1/1000000")

    def test_exact_fraction_classification_and_contrasts_recomputation(self) -> None:
        for mid in b5.MODELS:
            mdata = self.report["models"][mid]
            runs = sorted(mdata["arm_runs"], key=lambda r: r["seed_idx"])
            b5_s16 = [_to_exact_fraction(r["checkpoints"][-1]["metrics_raw"]["bay_left"]) for r in runs]
            b1_s16 = self.frozen[mid]["B1_NotTold_Rising"]["step16"]
            b2_s16 = self.frozen[mid]["B2_Told_Rising"]["step16"]
            b4_s16 = self.frozen[mid]["B4_Told_UnsharedBay"]["step16"]

            recomputed = b5.classify_tier1_b5_outcome(b1_s16, b2_s16, b4_s16, b5_s16)
            recorded = mdata["classification"]
            self.assertEqual(recorded["outcome"], recomputed["outcome"])
            self.assertEqual(self.report["outcomes_by_model"][mid], recomputed["outcome"])

            for key in ("M_rew", "M_note", "M_b5b2", "M_int", "max_abs_rew", "max_abs_note", "materiality_threshold"):
                self.assertEqual(recorded[key], str(recomputed[key]))
            for key in ("k_rew_pos", "k_note_pos", "k_note_neg", "k_int_pos"):
                self.assertEqual(recorded[key], recomputed[key])
            self.assertEqual(recorded["gates"], recomputed["gates"])

            tail_recomputed = b5.analyze_material_stock_tails(b5_s16)
            self.assertEqual(mdata["materiality_audit_b5_step16"], tail_recomputed)

            pc = mdata["paired_contrasts_exact"]
            self.assertEqual(pc["delta_rew_b5_minus_b1"], [str(v5 - v1) for v5, v1 in zip(b5_s16, b1_s16)])
            self.assertEqual(pc["delta_note_b4_minus_b5"], [str(v4 - v5) for v4, v5 in zip(b4_s16, b5_s16)])
            self.assertEqual(pc["delta_b5_minus_b2"], [str(v5 - v2) for v5, v2 in zip(b5_s16, b2_s16)])
            self.assertEqual(pc["delta_b4_minus_b2"], [str(v4 - v2) for v4, v2 in zip(b4_s16, b2_s16)])
            self.assertEqual(
                pc["delta_int"],
                [str((v4 - v2) - (v5 - v1)) for v1, v2, v4, v5 in zip(b1_s16, b2_s16, b4_s16, b5_s16)],
            )

    def test_results_md_matches_report_outcomes_and_firewalls(self) -> None:
        self.assertTrue(RESULTS_MD_PATH.is_file(), "RESULTS.md missing")
        md = RESULTS_MD_PATH.read_text(encoding="utf-8")
        self.assertIn("DE-30", md)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", md)
        self.assertIn("验 ⊭", md)
        bs = self.report["budget_summary"]
        self.assertIn(bs["spent_usd_est"], md)
        self.assertIn(bs["spent_usd_ceil"], md)
        for mid in b5.MODELS:
            self.assertIn(mid, md)
            self.assertIn(self.report["models"][mid]["classification"]["outcome"], md)
            self.assertIn(self.report["models"][mid]["step0_parity"]["max_abs_diff"], md)
            self.assertIn(self.report["models"][mid]["inner_gpu_wall_clock_seconds"], md)

        forbidden_prefixes = ("/" + "Users/", "/" + "home/", "C:" + "\\")
        for path in (RESULTS_MD_PATH, REPORT_PATH, RUNNER_PATH, Path(__file__).resolve()):
            text = path.read_text(encoding="utf-8")
            for pref in forbidden_prefixes:
                self.assertNotIn(pref, text, f"host path prefix {pref!r} leaked in {path.name}")

    def test_b5_prompt_parity_with_frozen_stage_b(self) -> None:
        src = FROZEN_STAGE_B_PY.read_text(encoding="utf-8")
        snippet = src[src.index("def build_state_messages") : src.index("def compute_reachable_states")]
        ns: Dict[str, Any] = {}
        exec(compile(snippet, "frozen_modal_la4_stage_b.py", "exec"), ns)
        for t, x, b in ((0, 10, 6), (3, 8, 4), (9, 2, 0)):
            for s1 in ("north", "south"):
                self.assertEqual(
                    b5.build_b5_state_messages(t, x, b),
                    ns["build_state_messages"](t, x, b, told=False, s1_name=s1),
                )

    def test_self_compliance_zero_floats_zero_asserts(self) -> None:
        me = Path(__file__).resolve()
        tree = ast.parse(me.read_text(encoding="utf-8"), filename=me.name)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        float_consts = [
            n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)
        ]
        float_calls = [
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
        ]
        self.assertEqual(asserts, [])
        self.assertEqual(float_consts, [])
        self.assertEqual(float_calls, [])


if __name__ == "__main__":
    raise SystemExit(unittest.main())
