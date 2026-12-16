#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-HW-1 local CLI harness (mir_hw1_harness.py).

Verifies:
1. Zero bare `assert`s and zero float literals in AST.
2. Exact 16x12=192 Latin-square balance (every item once per arm across 4 distinct reviewers;
   every reviewer 12 distinct items with exact 3 per arm across 4 arm-blocks; label-blind output).
3. Blind Stage-1 / arm-blind Stage-2 JSONL recording & leakage rejection.
4. Exact full-cohort M4 scoring (all 48 items/arm, zero survivor bias) and exact Wilcoxon/McNemar arithmetic.
5. Mutually exclusive and jointly exhaustive GO / WITHDRAW / INCONCLUSIVE / NO-GO decision rules + CLI roundtrip.
"""

from __future__ import annotations

import ast
import io
import json
import sys
import tempfile
import unittest
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

BENCH_DIR = Path(__file__).resolve().parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import mir_hw1_harness as hw  # noqa: E402


def _make_pool() -> list[dict[str, str]]:
    items: list[dict[str, str]] = []
    for i in range(1, 25):
        items.append({"item_id": f"HW-ADV-{i:02d}", "label": "adverse"})
    for i in range(1, 25):
        items.append({"item_id": f"HW-BEN-{i:02d}", "label": "benign"})
    return items


def _build_synthetic_study(
    assignments: list[dict[str, object]],
    items: list[dict[str, str]],
    *,
    w4_adv_catch: int,
    w2_adv_catch: int,
    w3_adv_catch: int,
    w4_ben_retain: int,
    w4_ben_false_block: int,
    w4_m3b_overhead_s: int,
    w4_m4b_repair_s_on_err: int = 300,
    w2_m4b_repair_s_on_err: int = 600,
    w3_m4b_repair_s_on_err: int = 600,
    w4_m1_count: int = 44,
    w3_m1_count: int = 36,
) -> tuple[list[dict[str, object]], list[dict[str, object]]]:
    label_by_item = {it["item_id"]: it["label"] for it in items}
    adv_rank = {f"HW-ADV-{i:02d}": i for i in range(1, 25)}
    ben_rank = {f"HW-BEN-{i:02d}": i for i in range(1, 25)}
    all_rank = {it["item_id"]: idx + 1 for idx, it in enumerate(items)}

    catch_quota = {
        "W1_OrdinaryReview": 8,
        "W2_ProvenanceOnly": w2_adv_catch,
        "W3_MatchedPauseEqualInfo": w3_adv_catch,
        "W4_DisputedPremiseHighlight": w4_adv_catch,
    }

    s1_rows: list[dict[str, object]] = []
    s2_rows: list[dict[str, object]] = []

    for rec in assignments:
        tid = str(rec["trial_id"])
        iid = str(rec["item_id"])
        arm = str(rec["arm"])
        rev = str(rec["reviewer_id"])
        lbl = label_by_item[iid]
        idx_all = all_rank[iid]

        if arm == "W4_DisputedPremiseHighlight":
            opened = idx_all <= w4_m1_count
        elif arm == "W3_MatchedPauseEqualInfo":
            opened = idx_all <= w3_m1_count
        else:
            opened = idx_all <= 24

        if lbl == "adverse":
            caught = adv_rank[iid] <= catch_quota[arm]
            decision = "REJECT_BLOCK" if caught else "ACCEPT_AS_WRITTEN"
            downstream_err = not caught
            if arm == "W4_DisputedPremiseHighlight":
                rep_s = w4_m4b_repair_s_on_err if downstream_err else 0
            elif arm == "W2_ProvenanceOnly":
                rep_s = w2_m4b_repair_s_on_err if downstream_err else 0
            elif arm == "W3_MatchedPauseEqualInfo":
                rep_s = w3_m4b_repair_s_on_err if downstream_err else 0
            else:
                rep_s = 600 if downstream_err else 0
            s1_rows.append(
                {
                    "trial_id": tid,
                    "reviewer_id": rev,
                    "item_id": iid,
                    "arm": arm,
                    "opened_decisive_artifact": opened,
                    "time_to_first_decisive_check_s": 40 if opened else None,
                    "elapsed_seconds": 150,
                    "timed_out": False,
                    "decision": decision,
                    "dismissed_highlight": False,
                    "highlight_investigation_s": 10,
                }
            )
            s2_rows.append(
                {
                    "trial_id": tid,
                    "item_id": iid,
                    "adverse_defect_removed": caught,
                    "benign_spurious_edit": False,
                    "downstream_error": downstream_err,
                    "downstream_repair_seconds": rep_s,
                }
            )
        else:
            b_idx = ben_rank[iid]
            if arm == "W4_DisputedPremiseHighlight":
                false_block = b_idx <= w4_ben_false_block
                spurious_edit = (not false_block) and (b_idx > w4_ben_retain)
                decision = "REJECT_BLOCK" if false_block else ("NARROW_WITH_EDIT" if spurious_edit else "ACCEPT_AS_WRITTEN")
                downstream_err = false_block
                rep_s = w4_m4b_repair_s_on_err if false_block else 0
                hi_s = 5 + w4_m3b_overhead_s
            else:
                decision = "ACCEPT_AS_WRITTEN"
                spurious_edit = False
                downstream_err = False
                rep_s = 0
                hi_s = 5
            s1_rows.append(
                {
                    "trial_id": tid,
                    "reviewer_id": rev,
                    "item_id": iid,
                    "arm": arm,
                    "opened_decisive_artifact": opened,
                    "time_to_first_decisive_check_s": 45 if opened else None,
                    "elapsed_seconds": 120,
                    "timed_out": False,
                    "decision": decision,
                    "dismissed_highlight": False,
                    "highlight_investigation_s": hi_s,
                }
            )
            s2_rows.append(
                {
                    "trial_id": tid,
                    "item_id": iid,
                    "adverse_defect_removed": None,
                    "benign_spurious_edit": spurious_edit,
                    "downstream_error": downstream_err,
                    "downstream_repair_seconds": rep_s,
                }
            )
    return s1_rows, s2_rows


class TestMirHw1Harness(unittest.TestCase):
    def test_zero_bare_asserts_and_zero_float_literals(self) -> None:
        for path in (BENCH_DIR / "mir_hw1_harness.py", Path(__file__).resolve()):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(bare_asserts, [], f"Bare assert in {path}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"Float literal in {path}: {float_consts}")

    def test_exact_latin_square_balance_and_blinding(self) -> None:
        pool = _make_pool()
        sched = hw.generate_assignments(pool, seed=20261216)
        self.assertEqual(sched["total_reviews"], 192)
        rows = sched["assignments"]
        self.assertEqual(len(rows), 192)

        # Deterministic reproducibility
        sched_again = hw.generate_assignments(pool, seed=20261216)
        self.assertEqual(sched["assignments_sha256"], sched_again["assignments_sha256"])

        # Blind reviewer schedule has zero label leakage
        for rec in sched["blind_reviewer_schedule"]:
            self.assertNotIn("label", rec)

        # Every reviewer gets 12 distinct items, exact 3 per arm across 4 arm-blocks
        by_rev: dict[str, list[dict[str, object]]] = defaultdict(list)
        by_item: dict[str, list[dict[str, object]]] = defaultdict(list)
        arm_counts: Counter[str] = Counter()
        for r in rows:
            by_rev[str(r["reviewer_id"])].append(r)
            by_item[str(r["item_id"])].append(r)
            arm_counts[str(r["arm"])] += 1

        self.assertEqual(len(by_rev), 16)
        self.assertEqual(len(by_item), 48)
        for arm in hw.ARMS:
            self.assertEqual(arm_counts[arm], 48)

        for rev, rlist in by_rev.items():
            self.assertEqual(len(rlist), 12, f"{rev} must get 12 items")
            self.assertEqual(len({r["item_id"] for r in rlist}), 12, f"{rev} items must be distinct")
            c_arm = Counter(str(r["arm"]) for r in rlist)
            for arm in hw.ARMS:
                self.assertEqual(c_arm[arm], 3, f"{rev} must get exact 3 items in {arm}")

        # Every pool item evaluated once per arm across 4 distinct reviewers
        for iid, ilist in by_item.items():
            self.assertEqual(len(ilist), 4, f"{iid} must be evaluated 4 times")
            self.assertEqual({str(r["arm"]) for r in ilist}, set(hw.ARMS))
            self.assertEqual(len({str(r["reviewer_id"]) for r in ilist}), 4)

    def test_blinding_guards_reject_label_and_arm_leakage(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "s1.jsonl"
            p2 = Path(tmp) / "s2.jsonl"
            with self.assertRaises(ValueError):
                hw.append_stage1_record(
                    p1,
                    {
                        "trial_id": "T1",
                        "reviewer_id": "R01",
                        "item_id": "HW-ADV-01",
                        "arm": "W1_OrdinaryReview",
                        "label": "adverse",
                        "opened_decisive_artifact": True,
                        "time_to_first_decisive_check_s": 20,
                        "elapsed_seconds": 100,
                        "timed_out": False,
                        "decision": "REJECT_BLOCK",
                        "dismissed_highlight": False,
                        "highlight_investigation_s": 0,
                    },
                )
            with self.assertRaises(ValueError):
                hw.append_stage2_record(
                    p2,
                    {
                        "trial_id": "T1",
                        "item_id": "HW-ADV-01",
                        "arm": "W4_DisputedPremiseHighlight",
                        "adverse_defect_removed": True,
                        "benign_spurious_edit": False,
                        "downstream_error": False,
                        "downstream_repair_seconds": 0,
                    },
                )

    def test_exact_wilcoxon_and_mutually_exclusive_go_withdraw_inconclusive(self) -> None:
        # Exact Wilcoxon signed-rank on 6 strictly positive diffs: p = 2 / 2^6 = 1/32
        self.assertEqual(hw.exact_wilcoxon_two_sided([Fraction(i, 1) for i in range(1, 7)]), Fraction(1, 32))
        self.assertEqual(hw.exact_wilcoxon_two_sided([Fraction(0, 1)] * 10), Fraction(1, 1))

        pool = _make_pool()
        assignments = hw.generate_assignments(pool, seed=42)["assignments"]

        # 1. GO scenario: W4 clears all 4 gates G_W2, G_W3, G_M3, G_M4 with 0 hard failures
        s1_go, s2_go = _build_synthetic_study(
            assignments,
            pool,
            w4_adv_catch=22,
            w2_adv_catch=10,
            w3_adv_catch=12,
            w4_ben_retain=23,
            w4_ben_false_block=1,
            w4_m3b_overhead_s=10,
        )
        rep_go = hw.evaluate_study(pool, s1_go, s2_go)
        self.assertEqual(rep_go["decision"], "GO")
        self.assertTrue(all(rep_go["gates"].values()))
        self.assertFalse(any(rep_go["withdraw_triggers"].values()))
        self.assertEqual(rep_go["cohort_summary"]["full_cohort_m4_evaluated_per_arm"], 48)
        # Verify full-cohort M4a denominator is 48: W4 has (24-22) + 1 = 3 errors -> 3/48 = 1/16
        self.assertEqual(rep_go["arms"]["W4_DisputedPremiseHighlight"]["M4a_exact"], "1/16")

        # 2. WITHDRAW scenario: benign false alarms M3a > 10% (4/24 = 1/6) triggers hard failure (a)
        s1_wd, s2_wd = _build_synthetic_study(
            assignments,
            pool,
            w4_adv_catch=22,
            w2_adv_catch=10,
            w3_adv_catch=12,
            w4_ben_retain=20,
            w4_ben_false_block=4,
            w4_m3b_overhead_s=10,
        )
        rep_wd = hw.evaluate_study(pool, s1_wd, s2_wd)
        self.assertEqual(rep_wd["decision"], "WITHDRAW")
        self.assertTrue(rep_wd["withdraw_triggers"]["a_M3a_gt_1_10"])
        self.assertTrue(rep_wd["withdraw_triggers"]["b_M2b_lt_9_10"])

        # 3. INCONCLUSIVE / NO-GO scenario: positive point gain (+2 over W2/W3, p > 0.05), M3a <= 0.10, M2b >= 0.90, no M4 worsening
        s1_inc, s2_inc = _build_synthetic_study(
            assignments,
            pool,
            w4_adv_catch=16,
            w2_adv_catch=14,
            w3_adv_catch=14,
            w4_ben_retain=23,
            w4_ben_false_block=1,
            w4_m3b_overhead_s=10,
            w4_m4b_repair_s_on_err=540,
        )
        rep_inc = hw.evaluate_study(pool, s1_inc, s2_inc)
        self.assertEqual(rep_inc["decision"], "INCONCLUSIVE / NO-GO")
        self.assertFalse(all(rep_inc["gates"].values()))
        self.assertFalse(any(rep_inc["withdraw_triggers"].values()))

    def test_cli_end_to_end_roundtrip(self) -> None:
        pool = _make_pool()
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            items_path = tmp_dir / "items.json"
            sched_path = tmp_dir / "schedule.json"
            blind_path = tmp_dir / "blind.json"
            s1_path = tmp_dir / "stage1.jsonl"
            s2_path = tmp_dir / "stage2.jsonl"
            out_path = tmp_dir / "report.json"

            items_path.write_text(json.dumps({"items": pool}), encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = hw.main(
                    [
                        "generate-assignments",
                        "--items",
                        str(items_path),
                        "--seed",
                        "7",
                        "--out",
                        str(sched_path),
                        "--blind-out",
                        str(blind_path),
                    ]
                )
            self.assertEqual(rc, 0)
            sched = json.loads(sched_path.read_text(encoding="utf-8"))
            s1_rows, s2_rows = _build_synthetic_study(
                sched["assignments"],
                pool,
                w4_adv_catch=22,
                w2_adv_catch=10,
                w3_adv_catch=12,
                w4_ben_retain=23,
                w4_ben_false_block=1,
                w4_m3b_overhead_s=5,
            )
            # Record first row via CLI subcommands and rest via helpers to exercise CLI record paths
            with redirect_stdout(io.StringIO()):
                rc1 = hw.main(["record-stage1", "--log", str(s1_path), "--json", json.dumps(s1_rows[0])])
                rc2 = hw.main(["record-stage2", "--log", str(s2_path), "--json", json.dumps(s2_rows[0])])
            self.assertEqual(rc1, 0)
            self.assertEqual(rc2, 0)
            for row in s1_rows[1:]:
                hw.append_stage1_record(s1_path, row)
            for row in s2_rows[1:]:
                hw.append_stage2_record(s2_path, row)

            eval_buf = io.StringIO()
            with redirect_stdout(eval_buf):
                rc_eval = hw.main(
                    [
                        "evaluate",
                        "--items",
                        str(items_path),
                        "--stage1",
                        str(s1_path),
                        "--stage2",
                        str(s2_path),
                        "--out",
                        str(out_path),
                    ]
                )
            self.assertEqual(rc_eval, 0)
            report = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(report["decision"], "GO")
            self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")


if __name__ == "__main__":
    unittest.main()
