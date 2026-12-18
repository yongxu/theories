#!/usr/bin/env python3
"""Stdlib unittest suite for mir_hw1_q5_bearer_gate.py (Leg C Q5 Bearer-Veto Gate).

Verifies:
1. AST hygiene: zero bare `assert`s, zero float literals, zero user-home path leaks.
2. Explicit `PENDING_HUMAN_RUNS` status reporting (0 recorded human trials; never fabricated).
3. Exact integer `compute_revision_deadline` matching CompoundingLockIn.bearerRevisionDeadline.
4. `BEARER_GATE_PASS` on synthetic pilot where W4 reduces end-to-end bearer load & keeps
   FP triage, override cost, and session agency within budget.
5. Automatic `DEFEATED` override even when automated recall passes (100% W4 adverse recall vs 33%
   W2), if end-to-end human bearer workload increases, FP triage exceeds 20s, or override `revCost`
   / `bearerRevisionDeadline` is breached.
6. Full `MIR-HW-1` study integration (`evaluate_study_with_bearer_gate`).
"""

from __future__ import annotations

import ast
import hashlib
import io
import json
import random
import sys
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path
from typing import Any

BENCH_DIR = Path(__file__).resolve().parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import mir_hw1_harness as hw  # noqa: E402
import mir_hw1_q5_bearer_gate as gate  # noqa: E402

TEST_KEY = b"mir-hw1-q5-bearer-test-key-0001"
W1, W2, W3, W4 = hw.ARMS


def _make_pool(n_items: int = 48) -> list[dict[str, str]]:
    half = n_items // 2
    labels = ["adverse"] * half + ["benign"] * half
    random.Random(17).shuffle(labels)
    items: list[dict[str, str]] = []
    for idx, lbl in enumerate(labels, start=1):
        iid = "HW-" + hashlib.sha256(f"q5-gate-pool|{idx}".encode("utf-8")).hexdigest()[:12]
        items.append({"item_id": iid, "label": lbl})
    return items


def _build_pilot_fixture(
    schedule: dict[str, Any],
    items: list[dict[str, str]],
    *,
    w4_adv_catch: int,
    w2_adv_catch: int,
    w4_elapsed_s: int,
    w2_elapsed_s: int,
    w3_elapsed_s: int,
    w4_benign_hi_s: int,
    w2_benign_hi_s: int,
    w4_benign_dismiss: bool,
    w4_repair_on_miss_s: int,
    w2_repair_on_miss_s: int,
    w4_override_cost_s: int | None = None,
    w4_cognitive_rework_s: int = 0,
    w4_benign_false_blocks: int = 0,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    label_by_item = {it["item_id"]: it["label"] for it in items}
    adv_ids = [c["item_id"] for c in schedule["assignments"] if c["arm"] == W4 and label_by_item[c["item_id"]] == "adverse"]
    ben_ids = [c["item_id"] for c in schedule["assignments"] if c["arm"] == W4 and label_by_item[c["item_id"]] == "benign"]
    adv_rank = {iid: r for r, iid in enumerate(sorted(set(adv_ids)), start=1)}
    ben_rank = {iid: r for r, iid in enumerate(sorted(set(ben_ids)), start=1)}

    s1_rows: list[dict[str, Any]] = []
    s2_rows: list[dict[str, Any]] = []
    for cell in schedule["assignments"]:
        arm = cell["arm"]
        iid = cell["item_id"]
        lbl = label_by_item[iid]
        tid = cell["trial_id"]
        s2_id = cell["stage2_id"]
        rid = cell["reviewer_id"]

        if arm == W4:
            elapsed = w4_elapsed_s
        elif arm == W3:
            elapsed = w3_elapsed_s
        else:
            elapsed = w2_elapsed_s

        if lbl == "adverse":
            if arm == W4:
                caught = adv_rank[iid] <= w4_adv_catch
                rep_s = 0 if caught else w4_repair_on_miss_s
            elif arm == W2:
                caught = adv_rank[iid] <= w2_adv_catch
                rep_s = 0 if caught else w2_repair_on_miss_s
            else:
                caught = adv_rank[iid] <= w2_adv_catch
                rep_s = 0 if caught else w2_repair_on_miss_s

            s1_rec: dict[str, Any] = {
                "trial_id": tid,
                "reviewer_id": rid,
                "item_id": iid,
                "decision": "REJECT_BLOCK" if caught else "ACCEPT_AS_WRITTEN",
                "opened_decisive_artifact": True,
                "time_to_first_decisive_check_s": 25,
                "elapsed_seconds": elapsed,
                "timed_out": elapsed > hw.PER_ITEM_DEADLINE_S,
                "highlight_investigation_s": 0,
                "dismissed_highlight": False,
            }
            if arm == W4 and w4_cognitive_rework_s > 0:
                s1_rec["cognitive_rework_seconds"] = w4_cognitive_rework_s
            s2_rec: dict[str, Any] = {
                "stage2_id": s2_id,
                "item_id": iid,
                "adverse_defect_removed": caught,
                "benign_spurious_edit": False,
                "downstream_error": not caught,
                "downstream_repair_seconds": rep_s,
            }
        else:
            false_block = (arm == W4) and (ben_rank[iid] <= w4_benign_false_blocks)
            hi_s = w4_benign_hi_s if arm == W4 else w2_benign_hi_s
            dismiss = w4_benign_dismiss if arm == W4 else False
            s1_rec = {
                "trial_id": tid,
                "reviewer_id": rid,
                "item_id": iid,
                "decision": "REJECT_BLOCK" if false_block else "ACCEPT_AS_WRITTEN",
                "opened_decisive_artifact": True,
                "time_to_first_decisive_check_s": 30,
                "elapsed_seconds": elapsed,
                "timed_out": elapsed > hw.PER_ITEM_DEADLINE_S,
                "highlight_investigation_s": hi_s,
                "dismissed_highlight": dismiss,
            }
            if arm == W4:
                if w4_cognitive_rework_s > 0:
                    s1_rec["cognitive_rework_seconds"] = w4_cognitive_rework_s
                if w4_override_cost_s is not None:
                    s1_rec["override_cost_seconds"] = w4_override_cost_s
            s2_rec = {
                "stage2_id": s2_id,
                "item_id": iid,
                "adverse_defect_removed": None,
                "benign_spurious_edit": False,
                "downstream_error": false_block,
                "downstream_repair_seconds": 180 if false_block else 0,
            }
        s1_rows.append(s1_rec)
        s2_rows.append(s2_rec)
    return s1_rows, s2_rows


def _build_full_study_fixture(
    schedule: dict[str, Any],
    items: list[dict[str, str]],
    *,
    w4_extra_elapsed_s: int,
    w4_override_cost_s: int,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    label_by_item = {it["item_id"]: it["label"] for it in items}
    adv_ids = sorted(it["item_id"] for it in items if it["label"] == "adverse")
    adv_rank = {iid: r for r, iid in enumerate(adv_ids, start=1)}

    s1_rows: list[dict[str, Any]] = []
    s2_rows: list[dict[str, Any]] = []
    for cell in schedule["assignments"]:
        arm = cell["arm"]
        iid = cell["item_id"]
        lbl = label_by_item[iid]
        tid = cell["trial_id"]
        s2_id = cell["stage2_id"]
        rid = cell["reviewer_id"]

        if lbl == "adverse":
            quota = 22 if arm == W4 else 10
            caught = adv_rank[iid] <= quota
            elapsed = 120 + (w4_extra_elapsed_s if arm == W4 else 0)
            s1_rec: dict[str, Any] = {
                "trial_id": tid,
                "reviewer_id": rid,
                "item_id": iid,
                "decision": "REJECT_BLOCK" if caught else "ACCEPT_AS_WRITTEN",
                "opened_decisive_artifact": True,
                "time_to_first_decisive_check_s": 30,
                "elapsed_seconds": elapsed,
                "timed_out": elapsed > hw.PER_ITEM_DEADLINE_S,
                "highlight_investigation_s": 0,
                "dismissed_highlight": False,
            }
            s2_rec = {
                "stage2_id": s2_id,
                "item_id": iid,
                "adverse_defect_removed": caught,
                "benign_spurious_edit": False,
                "downstream_error": not caught,
                "downstream_repair_seconds": 0 if caught else 90,
            }
        else:
            elapsed = 90 + (w4_extra_elapsed_s if arm == W4 else 0)
            s1_rec = {
                "trial_id": tid,
                "reviewer_id": rid,
                "item_id": iid,
                "decision": "ACCEPT_AS_WRITTEN",
                "opened_decisive_artifact": True,
                "time_to_first_decisive_check_s": 30,
                "elapsed_seconds": elapsed,
                "timed_out": elapsed > hw.PER_ITEM_DEADLINE_S,
                "highlight_investigation_s": 10 if arm == W4 else 0,
                "dismissed_highlight": False,
            }
            if arm == W4 and w4_override_cost_s > 0:
                s1_rec["override_cost_seconds"] = w4_override_cost_s
            s2_rec = {
                "stage2_id": s2_id,
                "item_id": iid,
                "adverse_defect_removed": None,
                "benign_spurious_edit": False,
                "downstream_error": False,
                "downstream_repair_seconds": 0,
            }
        s1_rows.append(s1_rec)
        s2_rows.append(s2_rec)
    return s1_rows, s2_rows


class TestMirHw1Q5BearerGate(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_zero_path_leaks(self) -> None:
        user_prefix = "/" + "Users" + "/"
        home_prefix = "/" + "home" + "/"
        for path in (BENCH_DIR / "mir_hw1_q5_bearer_gate.py", Path(__file__)):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, text, str(path))
            self.assertNotIn(home_prefix, text, str(path))
            tree = ast.parse(text)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_pending_human_runs_status_and_cli(self) -> None:
        status = gate.pending_human_runs_status()
        self.assertEqual(status["human_execution_status"], "PENDING_HUMAN_RUNS")
        self.assertEqual(status["recorded_human_trials"], 0)
        self.assertEqual(status["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = gate.main(["--status"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["human_execution_status"], "PENDING_HUMAN_RUNS")
        self.assertEqual(parsed["recorded_human_trials"], 0)

    def test_compute_revision_deadline_exact(self) -> None:
        # Matches CompoundingLockIn.bearerRevisionDeadline: (initAgency - revCost) / drain
        self.assertEqual(gate.compute_revision_deadline(900, 30, 80), 10)
        self.assertEqual(gate.compute_revision_deadline(900, 30, 100), 8)
        self.assertIsNone(gate.compute_revision_deadline(900, 30, 0))
        self.assertIsNone(gate.compute_revision_deadline(20, 30, 5))

    def test_pilot_bearer_gate_passes_when_end_to_end_load_drops(self) -> None:
        pool = _make_pool(48)
        sched = hw.generate_pilot_schedule(pool, seed=7, blinding_key=TEST_KEY, cohorts=2)
        s1, s2 = _build_pilot_fixture(
            sched,
            pool,
            w4_adv_catch=12,
            w2_adv_catch=4,
            w4_elapsed_s=90,
            w2_elapsed_s=95,
            w3_elapsed_s=95,
            w4_benign_hi_s=10,
            w2_benign_hi_s=0,
            w4_benign_dismiss=False,
            w4_repair_on_miss_s=0,
            w2_repair_on_miss_s=120,
        )
        rep = gate.evaluate_pilot_with_bearer_gate(
            pool, sched, s1, s2, is_synthetic_fixture=True
        )
        self.assertEqual(rep["verdict"], "BEARER_GATE_PASS")
        self.assertTrue(rep["automated_recall_passed"])
        self.assertFalse(rep["bearer_veto_fired"])
        self.assertEqual(rep["veto_triggers"], [])
        self.assertEqual(rep["human_execution_status"], "SYNTHETIC_FIXTURE_TEST_ONLY")

    def test_pilot_automated_recall_pass_is_defeated_when_bearer_workload_increases(self) -> None:
        pool = _make_pool(48)
        sched = hw.generate_pilot_schedule(pool, seed=11, blinding_key=TEST_KEY, cohorts=2)
        # W4 catches 12/12 adverse items (vs 4/12 in W2 -> automated recall passes!),
        # and Stage-1 elapsed stays <= 240s (so base pilot says FEASIBLE_CONTINUE_TO_MIR_HW_1),
        # YET FP highlight triage + cognitive rework + dismissal override pushes W4 total bearer load
        # strictly above W2 and W3 -> Q5 bearer veto MUST emit DEFEATED.
        s1, s2 = _build_pilot_fixture(
            sched,
            pool,
            w4_adv_catch=12,
            w2_adv_catch=4,
            w4_elapsed_s=150,
            w2_elapsed_s=90,
            w3_elapsed_s=90,
            w4_benign_hi_s=35,
            w2_benign_hi_s=0,
            w4_benign_dismiss=True,
            w4_repair_on_miss_s=0,
            w2_repair_on_miss_s=45,
            w4_cognitive_rework_s=25,
        )
        rep = gate.evaluate_pilot_with_bearer_gate(
            pool, sched, s1, s2, is_synthetic_fixture=True
        )
        self.assertEqual(rep["base_harness_report"]["pilot_verdict"], "FEASIBLE_CONTINUE_TO_MIR_HW_1")
        self.assertTrue(rep["automated_recall_passed"])
        self.assertTrue(rep["bearer_veto_fired"])
        self.assertTrue(rep["veto_overrides_automated_recall"])
        self.assertEqual(rep["verdict"], "DEFEATED")
        self.assertIn("end_to_end_bearer_workload_increased_vs_W2", rep["veto_triggers"])
        self.assertIn("benign_fp_triage_or_fpr_exceeded", rep["veto_triggers"])

    def test_pilot_defeated_by_override_rev_cost_and_revision_deadline_even_with_low_elapsed(self) -> None:
        pool = _make_pool(48)
        sched = hw.generate_pilot_schedule(pool, seed=19, blinding_key=TEST_KEY, cohorts=1)
        # Override cost 45s exceeds max_override_cost_s=30s -> automatic DEFEATED.
        s1, s2 = _build_pilot_fixture(
            sched,
            pool,
            w4_adv_catch=6,
            w2_adv_catch=2,
            w4_elapsed_s=70,
            w2_elapsed_s=90,
            w3_elapsed_s=90,
            w4_benign_hi_s=5,
            w2_benign_hi_s=0,
            w4_benign_dismiss=True,
            w4_repair_on_miss_s=0,
            w2_repair_on_miss_s=60,
            w4_override_cost_s=45,
        )
        rep = gate.evaluate_pilot_with_bearer_gate(
            pool, sched, s1, s2, is_synthetic_fixture=True
        )
        self.assertTrue(rep["automated_recall_passed"])
        self.assertEqual(rep["verdict"], "DEFEATED")
        self.assertIn("override_rev_cost_exceeded_threshold", rep["veto_triggers"])

    def test_full_study_bearer_veto_overrides_gw2_gw3_recall_pass(self) -> None:
        pool = _make_pool(48)
        sched = hw.generate_assignments(pool, seed=23, blinding_key=TEST_KEY)
        # Full 16x12=192 study where W4 clears G_W2 and G_W3 on adverse catch (22 vs 10)
        # yet adds +80s per-item workload and 35s override cost -> DEFEATED by Q5 bearer gate.
        s1, s2 = _build_full_study_fixture(
            sched,
            pool,
            w4_extra_elapsed_s=80,
            w4_override_cost_s=35,
        )
        rep = gate.evaluate_study_with_bearer_gate(
            pool, sched, s1, s2, is_synthetic_fixture=True
        )
        self.assertTrue(rep["automated_recall_passed"])
        self.assertTrue(rep["bearer_veto_fired"])
        self.assertEqual(rep["verdict"], "DEFEATED")
        self.assertIn("override_rev_cost_exceeded_threshold", rep["veto_triggers"])
        self.assertIn("end_to_end_bearer_workload_increased_vs_W2", rep["veto_triggers"])


if __name__ == "__main__":
    unittest.main()
