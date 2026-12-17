#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-HW-1 local CLI harness (mir_hw1_harness.py).

Verifies:
1. Zero bare `assert`s and zero float literals in AST.
2. Exact 16x12=192 balance across several seeds: every item once per arm across 4 distinct
   reviewers; every reviewer 12 distinct items, 3 per arm; the 4 balanced Williams orders each used
   by exactly 4 reviewers (each arm 4x in every position, each ordered carryover pair exactly 4x).
3. Opaque HMAC-SHA256 trial_id / stage2_id tokens and recursive Stage-1 / Stage-2 leak rejection.
4. evaluate_study requires the schedule and rejects off-schedule, duplicate, missing, timeout-
   inconsistent and under-paused records.
5. Exact McNemar (M1/M2a/M2b/M4a) and exact Wilcoxon signed-rank arithmetic with direction gating.
6. Mutually exclusive and jointly exhaustive GO / WITHDRAW / INCONCLUSIVE / NO-GO decision rules +
   CLI roundtrip.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import hmac
import io
import json
import random
import sys
import tempfile
import unittest
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path
from typing import Any

BENCH_DIR = Path(__file__).resolve().parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import mir_hw1_harness as hw  # noqa: E402

TEST_KEY = b"mir-hw1-unit-test-blinding-key-0001"
OTHER_KEY = b"mir-hw1-unit-test-blinding-key-0002"
W1, W2, W3, W4 = hw.ARMS


def _make_pool() -> list[dict[str, str]]:
    """48 items with opaque ids (no ADV/BEN, no label-revealing index ranges)."""
    labels = ["adverse"] * 24 + ["benign"] * 24
    random.Random(5).shuffle(labels)
    items: list[dict[str, str]] = []
    for i, lbl in enumerate(labels, start=1):
        iid = "HW-" + hashlib.sha256(f"mir-hw1-test-pool|{i}".encode("utf-8")).hexdigest()[:12]
        items.append({"item_id": iid, "label": lbl})
    return items


def _schedule(seed: int, pool: list[dict[str, str]] | None = None) -> dict[str, Any]:
    return hw.generate_assignments(pool if pool is not None else _make_pool(), seed=seed, blinding_key=TEST_KEY)


def _build_synthetic_study(
    assignments: list[dict[str, Any]],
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
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    label_by_item = {it["item_id"]: it["label"] for it in items}
    adv_rank = {iid: r for r, iid in enumerate((it["item_id"] for it in items if it["label"] == "adverse"), start=1)}
    ben_rank = {iid: r for r, iid in enumerate((it["item_id"] for it in items if it["label"] == "benign"), start=1)}
    all_rank = {it["item_id"]: idx + 1 for idx, it in enumerate(items)}

    catch_quota = {W1: 8, W2: w2_adv_catch, W3: w3_adv_catch, W4: w4_adv_catch}
    repair_on_err = {W1: 600, W2: w2_m4b_repair_s_on_err, W3: w3_m4b_repair_s_on_err, W4: w4_m4b_repair_s_on_err}

    s1_rows: list[dict[str, Any]] = []
    s2_rows: list[dict[str, Any]] = []

    for rec in assignments:
        iid = str(rec["item_id"])
        arm = str(rec["arm"])
        lbl = label_by_item[iid]
        idx_all = all_rank[iid]

        if arm == W4:
            opened = idx_all <= w4_m1_count
        elif arm == W3:
            opened = idx_all <= w3_m1_count
        else:
            opened = idx_all <= 24

        if lbl == "adverse":
            caught = adv_rank[iid] <= catch_quota[arm]
            decision = "REJECT_BLOCK" if caught else "ACCEPT_AS_WRITTEN"
            downstream_err = not caught
            rep_s = repair_on_err[arm] if downstream_err else 0
            adverse_removed: bool | None = caught
            spurious_edit = False
            elapsed = 150
            t_first = 40
            hi_s = 10
        else:
            b_idx = ben_rank[iid]
            adverse_removed = None
            elapsed = 120
            t_first = 45
            if arm == W4:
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
                "trial_id": rec["trial_id"],
                "reviewer_id": rec["reviewer_id"],
                "item_id": iid,
                "opened_decisive_artifact": opened,
                "time_to_first_decisive_check_s": t_first if opened else None,
                "elapsed_seconds": elapsed,
                "timed_out": False,
                "decision": decision,
                "dismissed_highlight": False,
                "highlight_investigation_s": hi_s,
            }
        )
        s2_rows.append(
            {
                "stage2_id": rec["stage2_id"],
                "item_id": iid,
                "adverse_defect_removed": adverse_removed,
                "benign_spurious_edit": spurious_edit,
                "downstream_error": downstream_err,
                "downstream_repair_seconds": rep_s,
            }
        )
    return s1_rows, s2_rows


GO_KW: dict[str, int] = {
    "w4_adv_catch": 22,
    "w2_adv_catch": 10,
    "w3_adv_catch": 12,
    "w4_ben_retain": 23,
    "w4_ben_false_block": 1,
    "w4_m3b_overhead_s": 10,
}


def _clean_s1() -> dict[str, Any]:
    return {
        "trial_id": "T" + "0" * 32,
        "reviewer_id": "R01",
        "item_id": "HW-0123456789ab",
        "opened_decisive_artifact": True,
        "time_to_first_decisive_check_s": 20,
        "elapsed_seconds": 100,
        "timed_out": False,
        "decision": "REJECT_BLOCK",
        "dismissed_highlight": False,
        "highlight_investigation_s": 0,
    }


def _clean_s2() -> dict[str, Any]:
    return {
        "stage2_id": "S" + "0" * 32,
        "item_id": "HW-0123456789ab",
        "adverse_defect_removed": True,
        "benign_spurious_edit": False,
        "downstream_error": False,
        "downstream_repair_seconds": 0,
    }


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

    # ------------------------------------------------------------------ defect 1: Williams square
    def test_williams_square_and_latin_balance_across_seeds(self) -> None:
        pool = _make_pool()
        expected_orders = {tuple(o) for o in hw.WILLIAMS_ORDERS}
        self.assertEqual(
            expected_orders,
            {(W1, W2, W4, W3), (W2, W3, W1, W4), (W3, W4, W2, W1), (W4, W1, W3, W2)},
        )
        mappings: set[tuple[tuple[str, tuple[str, ...]], ...]] = set()
        for seed in (0, 1, 7, 42, 2026, 20261216):
            sched = hw.generate_assignments(pool, seed=seed, blinding_key=TEST_KEY)
            rows = sched["assignments"]
            self.assertEqual(sched["total_reviews"], 192)
            self.assertEqual(len(rows), 192)
            hw.validate_schedule(sched, pool)

            by_rev: dict[str, list[dict[str, Any]]] = defaultdict(list)
            by_item: dict[str, list[dict[str, Any]]] = defaultdict(list)
            arm_counts: Counter[str] = Counter()
            for r in rows:
                by_rev[str(r["reviewer_id"])].append(r)
                by_item[str(r["item_id"])].append(r)
                arm_counts[str(r["arm"])] += 1
            self.assertEqual(len(by_rev), 16)
            self.assertEqual(len(by_item), 48)
            for arm in hw.ARMS:
                self.assertEqual(arm_counts[arm], 48)

            order_counts: Counter[tuple[str, ...]] = Counter()
            position_counts: Counter[tuple[int, str]] = Counter()
            carryover: Counter[tuple[str, str]] = Counter()
            mapping: list[tuple[str, tuple[str, ...]]] = []
            for rev, rlist in by_rev.items():
                rlist.sort(key=lambda r: r["sequence_in_session"])
                self.assertEqual(len(rlist), 12, f"{rev} must get 12 items")
                self.assertEqual(len({r["item_id"] for r in rlist}), 12, f"{rev} items must be distinct")
                c_arm = Counter(str(r["arm"]) for r in rlist)
                for arm in hw.ARMS:
                    self.assertEqual(c_arm[arm], 3, f"{rev} must get exactly 3 items in {arm}")
                order = tuple(str(rlist[b * 3]["arm"]) for b in range(4))
                for b in range(4):
                    self.assertEqual({str(r["arm"]) for r in rlist[b * 3 : b * 3 + 3]}, {order[b]})
                order_counts[order] += 1
                mapping.append((rev, order))
                for pos, arm in enumerate(order):
                    position_counts[(pos, arm)] += 1
                for a, b in zip(order, order[1:]):
                    carryover[(a, b)] += 1
            mappings.add(tuple(sorted(mapping)))

            self.assertEqual(set(order_counts), expected_orders, f"seed {seed}")
            for order in expected_orders:
                self.assertEqual(order_counts[order], 4, f"seed {seed}: order {order}")
            for pos in range(4):
                for arm in hw.ARMS:
                    self.assertEqual(position_counts[(pos, arm)], 4, f"seed {seed}: {arm} at position {pos}")
            for a in hw.ARMS:
                for b in hw.ARMS:
                    if a != b:
                        self.assertEqual(carryover[(a, b)], 4, f"seed {seed}: {a} -> {b}")
            self.assertEqual(sum(carryover.values()), 48)

            for iid, ilist in by_item.items():
                self.assertEqual(len(ilist), 4, f"{iid} must be evaluated 4 times")
                self.assertEqual({str(r["arm"]) for r in ilist}, set(hw.ARMS))
                self.assertEqual(len({str(r["reviewer_id"]) for r in ilist}), 4)

        # The seed randomizes which reviewer gets which order (not always the same two orders).
        self.assertGreater(len(mappings), 1)
        # Deterministic reproducibility for a fixed (seed, key)
        self.assertEqual(_schedule(20261216)["assignments_sha256"], _schedule(20261216)["assignments_sha256"])

    def test_validate_schedule_rejects_unbalanced_or_altered_schedules(self) -> None:
        pool = _make_pool()
        sched = _schedule(11, pool)
        tampered = copy.deepcopy(sched)
        tampered["assignments"][0]["arm"] = W4 if tampered["assignments"][0]["arm"] != W4 else W1
        with self.assertRaises(ValueError):
            hw.validate_schedule(tampered, pool)  # sha mismatch
        tampered["assignments_sha256"] = hw._assignments_digest(tampered["assignments"])
        with self.assertRaises(ValueError):
            hw.validate_schedule(tampered, pool)  # balance broken
        one_rev = copy.deepcopy(sched)
        for r in one_rev["assignments"]:
            r["reviewer_id"] = "R01"
        one_rev["assignments_sha256"] = hw._assignments_digest(one_rev["assignments"])
        with self.assertRaises(ValueError):
            hw.validate_schedule(one_rev, pool)

    # ------------------------------------------------------------------ defect 2: blinding
    def test_trial_tokens_are_opaque_hmac(self) -> None:
        pool = _make_pool()
        sched = _schedule(20261216, pool)
        rows = sched["assignments"]
        all_tokens = [r["trial_id"] for r in rows] + [r["stage2_id"] for r in rows]
        self.assertEqual(len(set(all_tokens)), 384)
        for r in rows:
            tid = r["trial_id"]
            sid = r["stage2_id"]
            self.assertRegex(tid, r"^T[0-9a-f]{32}$")
            self.assertRegex(sid, r"^S[0-9a-f]{32}$")
            for tok in (tid, sid):
                self.assertNotIn(str(r["reviewer_id"]), tok)
                self.assertNotIn(str(r["item_id"]), tok)
                self.assertNotIn(f"S{r['sequence_in_session']:02d}_", tok)
                self.assertNotIn("_", tok)
                self.assertNotIn("ADV", tok.upper())
                self.assertNotIn("BEN", tok.upper())
            msg = f"MIR-HW-1|stage1|{r['reviewer_id']}|{r['sequence_in_session']}|{r['item_id']}".encode("utf-8")
            self.assertEqual(tid, "T" + hmac.new(TEST_KEY, msg, hashlib.sha256).hexdigest()[:32])

        # Different secret -> disjoint tokens AND different schedule PRNG seed (same public seed +
        # unrelated blinding_key + dummy pool cannot reconstruct reviewer orders, item assignments,
        # or any trial_id/stage2_id token).
        other = hw.generate_assignments(pool, seed=20261216, blinding_key=OTHER_KEY)
        self.assertFalse(set(all_tokens) & ({r["trial_id"] for r in other["assignments"]} | {r["stage2_id"] for r in other["assignments"]}))
        dummy_pool = [{"item_id": f"D{i:03d}", "label": it["label"]} for i, it in enumerate(pool, start=1)]
        attacker = hw.generate_assignments(dummy_pool, seed=20261216, blinding_key=OTHER_KEY)
        atk_tokens = {r["trial_id"] for r in attacker["assignments"]} | {r["stage2_id"] for r in attacker["assignments"]}
        self.assertEqual(set(all_tokens) & atk_tokens, set())
        orders_sched = {r["reviewer_id"]: tuple(x["arm"] for x in sched["assignments"] if x["reviewer_id"] == r["reviewer_id"]) for r in rows}
        orders_atk = {r["reviewer_id"]: tuple(x["arm"] for x in attacker["assignments"] if x["reviewer_id"] == r["reviewer_id"]) for r in attacker["assignments"]}
        self.assertNotEqual(orders_sched, orders_atk)
        pairs_sched = [(r["reviewer_id"], r["sequence_in_session"], r["arm"], r["item_id"]) for r in rows]
        pairs_other = [(r["reviewer_id"], r["sequence_in_session"], r["arm"], r["item_id"]) for r in other["assignments"]]
        self.assertNotEqual(pairs_sched, pairs_other)
        self.assertNotIn(TEST_KEY.decode("ascii"), json.dumps(sched))
        self.assertEqual(sched["blinding_key_sha256"], hashlib.sha256(TEST_KEY).hexdigest())
        for bad_key in (b"", b"short", None, "a-string-key-of-enough-length"):
            with self.assertRaises(ValueError):
                hw.generate_assignments(pool, seed=1, blinding_key=bad_key)  # type: ignore[arg-type]

        # Reviewer schedule: no labels, no stage2 token. Adjudicator worklist: token + item only, sorted.
        for rec in sched["blind_reviewer_schedule"]:
            self.assertNotIn("label", rec)
            self.assertNotIn("stage2_id", rec)
        adj = sched["blind_adjudicator_schedule"]
        self.assertEqual(len(adj), 192)
        for rec in adj:
            self.assertEqual(set(rec), {"stage2_id", "item_id"})
        self.assertEqual([r["stage2_id"] for r in adj], sorted(r["stage2_id"] for r in adj))
        self.assertNotIn("ADV", json.dumps(sched).upper().replace("ADVERSE", ""))

    def test_item_pool_rejects_label_leaking_ids(self) -> None:
        leaky = [{"item_id": f"HW-ADV-{i:02d}", "label": "adverse"} for i in range(1, 25)]
        leaky += [{"item_id": f"HW-BEN-{i:02d}", "label": "benign"} for i in range(1, 25)]
        with self.assertRaises(ValueError):
            hw.validate_item_pool(leaky)
        lower = [{"item_id": f"item-adv{i}", "label": "adverse"} for i in range(24)]
        lower += [{"item_id": f"item-x{i}", "label": "benign"} for i in range(24)]
        with self.assertRaises(ValueError):
            hw.validate_item_pool(lower)
        for it in _make_pool():
            self.assertNotIn("ADV", it["item_id"].upper())
            self.assertNotIn("BEN", it["item_id"].upper())

    def test_blinding_guards_reject_nested_leaks(self) -> None:
        hw._validate_stage1_record(_clean_s1())
        hw._validate_stage2_record(_clean_s2())

        s1_leaks: list[dict[str, Any]] = []
        for key, val in (
            ("label", "adverse"),
            ("Label", "x"),
            ("ground_truth", "x"),
            ("arm", W1),
            ("treatment", "x"),
            ("note", "HW-ADV-01"),
            ("note", "looks benign"),
            ("ADV_flag", True),
            ("note", W4),
        ):
            rec = _clean_s1()
            rec[key] = val
            s1_leaks.append(rec)
        for nested_key in ("label", "ground_truth", "arm", "treatment", "assigned_arm", "true_label", "treatment_group"):
            rec = _clean_s1()
            rec["events"] = [{"t": 1, "meta": {nested_key: "x"}}]
            s1_leaks.append(rec)
        rec = _clean_s1()
        rec["events"] = [{"t": 1, "meta": {"assigned_arm": W4}}]
        s1_leaks.append(rec)
        rec = _clean_s1()
        rec["assigned_arm"] = "group4"
        s1_leaks.append(rec)
        rec = _clean_s1()
        rec["events"] = [{"t": 1, "meta": {"tags": ["ok", "item-BEN-3"]}}]
        s1_leaks.append(rec)
        rec = _clean_s1()
        rec["item_id"] = "HW-ADV-01"
        s1_leaks.append(rec)
        rec = _clean_s1()
        rec["trial_id"] = "R01_S05_item"
        s1_leaks.append(rec)
        for bad in s1_leaks:
            with self.assertRaises(ValueError, msg=str(bad)):
                hw._validate_stage1_record(bad)

        s2_leaks: list[dict[str, Any]] = []
        for key, val in (
            ("arm", W4),
            ("treatment", "x"),
            ("label", "benign"),
            ("trial_id", "T" + "1" * 32),
            ("reviewer_id", "R01"),
            ("sequence_in_session", 3),
            ("note", "ADV"),
        ):
            rec = _clean_s2()
            rec[key] = val
            s2_leaks.append(rec)
        for nested_key in ("label", "ground_truth", "arm", "treatment", "assigned_arm", "adverse_defect_removed"):
            rec = _clean_s2()
            rec["detail"] = {"inner": [{nested_key: "x"}]}
            s2_leaks.append(rec)
        rec = _clean_s2()
        rec["assigned_arm"] = "group4"
        s2_leaks.append(rec)
        rec = _clean_s2()
        rec["stage2_id"] = "R01_S05_item"
        s2_leaks.append(rec)
        for bad in s2_leaks:
            with self.assertRaises(ValueError, msg=str(bad)):
                hw._validate_stage2_record(bad)

        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "s1.jsonl"
            p2 = Path(tmp) / "s2.jsonl"
            with self.assertRaises(ValueError):
                hw.append_stage1_record(p1, s1_leaks[0])
            with self.assertRaises(ValueError):
                hw.append_stage2_record(p2, s2_leaks[0])
            self.assertFalse(p1.exists())
            self.assertFalse(p2.exists())

    def test_record_level_timeout_consistency(self) -> None:
        for elapsed, timed_out, ok in ((240, False, True), (241, True, True), (241, False, False), (100, True, False)):
            rec = _clean_s1()
            rec["elapsed_seconds"] = elapsed
            rec["timed_out"] = timed_out
            if ok:
                hw._validate_stage1_record(rec)
            else:
                with self.assertRaises(ValueError):
                    hw._validate_stage1_record(rec)
        for opened, t_first, ok in (
            (True, 0, True),
            (True, 100, True),
            (True, None, False),
            (True, True, False),
            (True, -1, False),
            (False, None, True),
            (False, 10, False),
        ):
            rec = _clean_s1()
            rec["opened_decisive_artifact"] = opened
            rec["time_to_first_decisive_check_s"] = t_first
            if ok:
                hw._validate_stage1_record(rec)
            else:
                with self.assertRaises(ValueError, msg=f"opened={opened}, t_first={t_first!r}"):
                    hw._validate_stage1_record(rec)

    # ------------------------------------------------------------------ defect 3: schedule-bound evaluation
    def test_evaluate_requires_schedule_and_rejects_off_schedule_logs(self) -> None:
        pool = _make_pool()
        sched = _schedule(42, pool)
        rows = sched["assignments"]
        s1_go, s2_go = _build_synthetic_study(rows, pool, **GO_KW)
        self.assertEqual(hw.evaluate_study(pool, sched, s1_go, s2_go)["decision"], "GO")
        arm_by_trial = {r["trial_id"]: r["arm"] for r in rows}

        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, None, s1_go, s2_go)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            hw.evaluate_study(pool, s1_go, s2_go)  # type: ignore[call-arg]

        # (a) one reviewer doing all 192 reviews
        one_rev = [dict(r, reviewer_id=rows[0]["reviewer_id"]) for r in s1_go]
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, one_rev, s2_go)

        # (b) W4 answers at 241 s with timed_out=False
        late = [dict(r) for r in s1_go]
        for r in late:
            if arm_by_trial[r["trial_id"]] == W4:
                r["elapsed_seconds"] = 241
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, late, s2_go)
        # ...while a genuine timeout (timed_out=True) is admissible and scored.
        late_ok = [dict(r, timed_out=True) if r["elapsed_seconds"] > 240 else r for r in late]
        self.assertIn(hw.evaluate_study(pool, sched, late_ok, s2_go)["decision"], ("WITHDRAW", "INCONCLUSIVE / NO-GO"))

        # (c) 1-second W3 / W4 sessions violate the mandatory 30-second pause
        for arm in (W3, W4):
            fast = [dict(r) for r in s1_go]
            for r in fast:
                if arm_by_trial[r["trial_id"]] == arm:
                    r["elapsed_seconds"] = 1
                    r["time_to_first_decisive_check_s"] = None
                    r["opened_decisive_artifact"] = False
            with self.assertRaises(ValueError, msg=arm):
                hw.evaluate_study(pool, sched, fast, s2_go)
        # W1/W2 have no mandatory pause (pre-submission check stays <= elapsed_seconds).
        fast_w1 = [
            dict(
                r,
                elapsed_seconds=29,
                time_to_first_decisive_check_s=10 if r["opened_decisive_artifact"] else None,
            )
            if arm_by_trial[r["trial_id"]] in (W1, W2)
            else r
            for r in s1_go
        ]
        hw.evaluate_study(pool, sched, fast_w1, s2_go)

        # (c') Astra blocking #5: 44 W4 decisive checks occurring AFTER submission MUST be REJECTED (never GO).
        post_sub_t_first = [
            dict(r, time_to_first_decisive_check_s=r["elapsed_seconds"] + 30)
            if (arm_by_trial[r["trial_id"]] == W4 and r["opened_decisive_artifact"])
            else r
            for r in s1_go
        ]
        self.assertEqual(
            sum(1 for r in post_sub_t_first if arm_by_trial[r["trial_id"]] == W4 and r["opened_decisive_artifact"]),
            44,
        )
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, post_sub_t_first, s2_go)

        post_sub_decisive_sec = [
            dict(r, decisive_check_seconds=r["elapsed_seconds"] + 5)
            if (arm_by_trial[r["trial_id"]] == W4 and r["opened_decisive_artifact"])
            else r
            for r in s1_go
        ]
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, post_sub_decisive_sec, s2_go)

        post_sub_flag = [
            dict(r, post_submission_decisive_check=True)
            if (arm_by_trial[r["trial_id"]] == W4 and r["opened_decisive_artifact"])
            else r
            for r in s1_go
        ]
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, post_sub_flag, s2_go)

        # (c'') Null decisive-check timestamp bypass guard: setting all 44 W4
        # `time_to_first_decisive_check_s = None` while keeping `opened_decisive_artifact = True`
        # MUST raise ValueError (never counting unverified null timestamps toward M1 or GO).
        null_t_first_w4 = [
            dict(r, time_to_first_decisive_check_s=None)
            if (arm_by_trial[r["trial_id"]] == W4 and r["opened_decisive_artifact"])
            else r
            for r in s1_go
        ]
        self.assertEqual(
            sum(
                1
                for r in null_t_first_w4
                if arm_by_trial[r["trial_id"]] == W4
                and r["opened_decisive_artifact"]
                and r["time_to_first_decisive_check_s"] is None
            ),
            44,
        )
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, null_t_first_w4, s2_go)

        # (d) missing / duplicate / extra / mismatched records
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go[1:], s2_go)
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go + [s1_go[0]], s2_go)
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go[1:] + [dict(s1_go[0], trial_id="T" + "f" * 32)], s2_go)
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go, s2_go[1:])
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go, s2_go + [s2_go[0]])
        swapped = [dict(r) for r in s1_go]
        swapped[0]["item_id"], swapped[1]["item_id"] = swapped[1]["item_id"], swapped[0]["item_id"]
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, swapped, s2_go)
        s2_bad = [dict(r) for r in s2_go]
        s2_bad[0]["item_id"] = s2_bad[1]["item_id"] if s2_bad[1]["item_id"] != s2_bad[0]["item_id"] else s2_bad[5]["item_id"]
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go, s2_bad)
        # Stage-2 keyed by the Stage-1 trial token instead of its own stage2 token
        s2_wrong_token = [dict(r) for r in s2_go]
        s2_wrong_token[0]["stage2_id"] = "S" + s1_go[0]["trial_id"][1:]
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_go, s2_wrong_token)
        # Logs from a schedule generated with another seed do not match this schedule
        other = _schedule(43, pool)
        s1_other, s2_other = _build_synthetic_study(other["assignments"], pool, **GO_KW)
        with self.assertRaises(ValueError):
            hw.evaluate_study(pool, sched, s1_other, s2_other)

    # ------------------------------------------------------------------ defect 4: Wilcoxon direction
    def test_exact_wilcoxon_signed_rank_statistics(self) -> None:
        self.assertEqual(hw.exact_wilcoxon_two_sided([Fraction(i, 1) for i in range(1, 7)]), Fraction(1, 32))
        self.assertEqual(hw.exact_wilcoxon_two_sided([Fraction(0, 1)] * 10), Fraction(1, 1))

        diffs = [Fraction(30)] * 19 + [Fraction(-10)] * 5 + [Fraction(-1200)] + [Fraction(0)] * 23
        self.assertLess(sum(diffs), 0)  # the mean says "W4 is cheaper" ...
        res = hw.exact_wilcoxon_signed_rank(diffs)
        self.assertEqual(res["n_nonzero"], 25)
        self.assertEqual(res["w_plus"], Fraction(285))
        self.assertEqual(res["w_minus"], Fraction(40))
        self.assertEqual(res["direction"], "positive")  # ... the signed ranks say W4 is worse
        self.assertEqual(res["p"], Fraction(5137, 16777216))
        self.assertGreaterEqual(res["p"], Fraction(306, 1000000))
        self.assertLess(res["p"], Fraction(307, 1000000))

    def _wilcoxon_worsening_study(self, *, w4_m4a_worse: bool) -> dict[str, Any]:
        """GO-fixture Stage-1 with Stage-2 rewritten so that, against BOTH rivals, the W4 - rival
        repair-time differences are 19x(+30 s), 5x(-10 s), 1x(-1200 s), 23x(0 s) and M4a is 4-vs-0
        discordant (McNemar p = 1/8)."""
        pool = _make_pool()
        sched = _schedule(42, pool)
        rows = sched["assignments"]
        s1, s2 = _build_synthetic_study(rows, pool, **GO_KW)
        rank = {it["item_id"]: idx for idx, it in enumerate(pool, start=1)}
        cell_by_stage2 = {r["stage2_id"]: r for r in rows}
        for rec in s2:
            cell = cell_by_stage2[rec["stage2_id"]]
            k = rank[cell["item_id"]]
            arm = cell["arm"]
            if k <= 19:
                rival_s, w4_s = 0, 30
            elif k <= 24:
                rival_s, w4_s = 10, 0
            elif k == 25:
                rival_s, w4_s = 1200, 0
            else:
                rival_s, w4_s = 0, 0
            if arm == W4:
                rec["downstream_repair_seconds"] = w4_s
                rec["downstream_error"] = w4_m4a_worse and k <= 4
            elif arm in (W2, W3):
                rec["downstream_repair_seconds"] = rival_s
                rec["downstream_error"] = (not w4_m4a_worse) and k <= 4
            else:
                rec["downstream_repair_seconds"] = rival_s
                rec["downstream_error"] = False
        return hw.evaluate_study(pool, sched, s1, s2)

    def test_signed_rank_worsening_never_yields_go(self) -> None:
        # (A) W4 has 4 fewer M4a errors (p = 1/8, not significant) and a lower MEAN repair time, but
        # the signed ranks show significant worsening. The old mean-only gate returned GO here.
        rep_a = self._wilcoxon_worsening_study(w4_m4a_worse=False)
        pc = rep_a["paired_contrasts"]
        for rival in ("W2", "W3"):
            wx = pc[f"M4b_W4_vs_{rival}_wilcoxon"]
            self.assertEqual((wx["w_plus"], wx["w_minus"]), ("285/1", "40/1"))
            self.assertEqual(wx["wilcoxon_p_exact"], "5137/16777216")
            self.assertEqual(wx["signed_rank_direction_W4_minus_rival"], "positive")
            self.assertEqual(pc[f"M4a_W4_vs_{rival}"]["mcnemar_p"], "0.125000")
        self.assertTrue(rep_a["gates"]["G_W2"] and rep_a["gates"]["G_W3"] and rep_a["gates"]["G_M3"])
        self.assertFalse(rep_a["gates"]["G_M4"])
        self.assertNotEqual(rep_a["decision"], "GO")
        # Protocol WITHDRAW(d) is defined on point estimates (mean M4b is lower here) and does not
        # fire; the pre-execution amendment (d') catches the significant signed-rank worsening.
        self.assertFalse(rep_a["withdraw_triggers"]["d_M4_cost_shifting"])
        self.assertTrue(rep_a["withdraw_triggers"]["d_prime_signed_rank_worsening"])
        self.assertIn("pre-execution safety clause (d') in HUMAN-WORKFLOW-PROTOCOL.md", rep_a["withdraw_trigger_notes"]["d_prime_signed_rank_worsening"])
        self.assertEqual(rep_a["decision"], "WITHDRAW")

        # (B) Same repair-time differences, but W4 is the arm with the 4 extra M4a errors (p = 1/8):
        # downstream cost-shifting -> WITHDRAW.
        rep_b = self._wilcoxon_worsening_study(w4_m4a_worse=True)
        self.assertEqual(rep_b["paired_contrasts"]["M4a_W4_vs_W2"]["mcnemar_p"], "0.125000")
        self.assertEqual(rep_b["paired_contrasts"]["M4a_W4_vs_W2"]["w4_err_only"], 4)
        self.assertEqual(rep_b["paired_contrasts"]["M4b_W4_vs_W3_wilcoxon"]["w_plus"], "285/1")
        self.assertTrue(rep_b["withdraw_triggers"]["d_M4_cost_shifting"])
        self.assertTrue(rep_b["withdraw_triggers"]["d_prime_signed_rank_worsening"])
        self.assertFalse(rep_b["gates"]["G_M4"])
        self.assertEqual(rep_b["decision"], "WITHDRAW")

    def test_d_prime_keeps_go_and_withdraw_mutually_exclusive(self) -> None:
        # GO-fixture with M4a strongly in W4's favour (G_M4 could pass via the M4a path) but M4b
        # signed ranks significantly worse vs one rival only: (d') must block G_M4 -> WITHDRAW, never GO.
        pool = _make_pool()
        sched = _schedule(42, pool)
        rows = sched["assignments"]
        s1, s2 = _build_synthetic_study(rows, pool, **GO_KW)
        self.assertEqual(hw.evaluate_study(pool, sched, s1, s2)["withdraw_triggers"]["d_prime_signed_rank_worsening"], False)
        rank = {it["item_id"]: idx for idx, it in enumerate(pool, start=1)}
        cell_by_stage2 = {r["stage2_id"]: r for r in rows}
        for rec in s2:
            cell = cell_by_stage2[rec["stage2_id"]]
            k = rank[cell["item_id"]]
            if cell["arm"] == W4:
                rec["downstream_repair_seconds"] = 0 if k == 25 else (30 if k <= 19 else 0)
            elif cell["arm"] == W2:
                rec["downstream_repair_seconds"] = 1200 if k == 25 else (10 if 20 <= k <= 24 else 0)
            else:
                rec["downstream_repair_seconds"] = 5000
        rep = hw.evaluate_study(pool, sched, s1, s2)
        self.assertEqual(rep["paired_contrasts"]["M4b_W4_vs_W2_wilcoxon"]["signed_rank_direction_W4_minus_rival"], "positive")
        self.assertEqual(rep["paired_contrasts"]["M4b_W4_vs_W3_wilcoxon"]["signed_rank_direction_W4_minus_rival"], "negative")
        self.assertTrue(rep["withdraw_triggers"]["d_prime_signed_rank_worsening"])
        self.assertFalse(rep["withdraw_triggers"]["d_M4_cost_shifting"])
        self.assertFalse(rep["gates"]["G_M4"])
        self.assertEqual(rep["decision"], "WITHDRAW")

    # ------------------------------------------------------------------ defect 5 + decision rules
    def test_m1_and_m2b_mcnemar_contrasts_reported(self) -> None:
        pool = _make_pool()
        sched = _schedule(42, pool)
        s1, s2 = _build_synthetic_study(sched["assignments"], pool, **GO_KW)
        pc = hw.evaluate_study(pool, sched, s1, s2)["paired_contrasts"]
        # M1: W4 opens items with pool rank <= 44, W3 <= 36, W2 <= 24
        self.assertEqual(pc["M1_W4_vs_W3"], {"w4_only": 8, "w3_only": 0, "mcnemar_p": hw.fmt_frac(Fraction(1, 128), hw.QUANT_6DP)})
        self.assertEqual(pc["M1_W4_vs_W2"]["w4_only"], 20)
        self.assertEqual(pc["M1_W4_vs_W2"]["w2_only"], 0)
        self.assertEqual(pc["M1_W4_vs_W2"]["mcnemar_p"], hw.fmt_frac(Fraction(2, 1 << 20), hw.QUANT_6DP))
        # M2b: W4 loses 2 benign items (1 false block + 1 spurious edit); rivals retain all 24
        for rival in ("w2", "w3"):
            self.assertEqual(pc[f"M2b_W4_vs_{rival.upper()}"], {"w4_only": 0, f"{rival}_only": 2, "mcnemar_p": "0.500000"})
        for key in ("M1_W4_vs_W2", "M1_W4_vs_W3", "M2a_W4_vs_W2", "M2a_W4_vs_W3", "M2b_W4_vs_W2", "M2b_W4_vs_W3", "M4a_W4_vs_W2", "M4a_W4_vs_W3"):
            self.assertIn("mcnemar_p", pc[key])

    def test_mutually_exclusive_go_withdraw_inconclusive(self) -> None:
        pool = _make_pool()
        sched = _schedule(42, pool)
        assignments = sched["assignments"]

        s1_go, s2_go = _build_synthetic_study(assignments, pool, **GO_KW)
        rep_go = hw.evaluate_study(pool, sched, s1_go, s2_go)
        self.assertEqual(rep_go["decision"], "GO")
        self.assertTrue(all(rep_go["gates"].values()))
        self.assertFalse(any(rep_go["withdraw_triggers"].values()))
        self.assertEqual(rep_go["cohort_summary"]["full_cohort_m4_evaluated_per_arm"], 48)
        self.assertEqual(rep_go["cohort_summary"]["distinct_reviewers"], 16)
        self.assertEqual(set(rep_go["cohort_summary"]["reviews_per_arm"].values()), {48})
        # W4 has (24-22) + 1 = 3 errors -> 3/48 = 1/16
        self.assertEqual(rep_go["arms"][W4]["M4a_exact"], "1/16")
        self.assertEqual(rep_go["paired_contrasts"]["M4b_W4_vs_W2_wilcoxon"]["signed_rank_direction_W4_minus_rival"], "negative")

        # WITHDRAW: M3a = 4/24 > 1/10 (a), M2b = 20/24 < 9/10 (b)
        s1_wd, s2_wd = _build_synthetic_study(
            assignments, pool, **dict(GO_KW, w4_ben_retain=20, w4_ben_false_block=4)
        )
        rep_wd = hw.evaluate_study(pool, sched, s1_wd, s2_wd)
        self.assertEqual(rep_wd["decision"], "WITHDRAW")
        self.assertTrue(rep_wd["withdraw_triggers"]["a_M3a_gt_1_10"])
        self.assertTrue(rep_wd["withdraw_triggers"]["b_M2b_lt_9_10"])

        # INCONCLUSIVE / NO-GO: positive point gain (+2, p > 0.05), no hard failure
        s1_inc, s2_inc = _build_synthetic_study(
            assignments,
            pool,
            **dict(GO_KW, w4_adv_catch=16, w2_adv_catch=14, w3_adv_catch=14),
            w4_m4b_repair_s_on_err=540,
        )
        rep_inc = hw.evaluate_study(pool, sched, s1_inc, s2_inc)
        self.assertEqual(rep_inc["decision"], "INCONCLUSIVE / NO-GO")
        self.assertFalse(all(rep_inc["gates"].values()))
        self.assertFalse(any(rep_inc["withdraw_triggers"].values()))

    def test_cli_end_to_end_roundtrip(self) -> None:
        pool = _make_pool()
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            items_path = tmp_dir / "items.json"
            key_path = tmp_dir / "blinding.key"
            sched_path = tmp_dir / "schedule.json"
            blind_path = tmp_dir / "blind.json"
            adj_path = tmp_dir / "adjudicator.json"
            s1_path = tmp_dir / "stage1.jsonl"
            s2_path = tmp_dir / "stage2.jsonl"
            out_path = tmp_dir / "report.json"

            items_path.write_text(json.dumps({"items": pool}), encoding="utf-8")
            key_path.write_bytes(TEST_KEY + b"\n")

            with redirect_stdout(io.StringIO()):
                rc = hw.main(
                    [
                        "generate-assignments",
                        "--items", str(items_path),
                        "--seed", "7",
                        "--blinding-key-file", str(key_path),
                        "--out", str(sched_path),
                        "--blind-out", str(blind_path),
                        "--adjudicator-out", str(adj_path),
                    ]
                )
            self.assertEqual(rc, 0)
            sched = json.loads(sched_path.read_text(encoding="utf-8"))
            self.assertEqual(sched["assignments_sha256"], _schedule(7, pool)["assignments_sha256"])
            adj = json.loads(adj_path.read_text(encoding="utf-8"))
            self.assertEqual({k for rec in adj for k in rec}, {"stage2_id", "item_id"})
            s1_rows, s2_rows = _build_synthetic_study(
                sched["assignments"], pool, **dict(GO_KW, w4_m3b_overhead_s=5)
            )
            with redirect_stdout(io.StringIO()):
                rc1 = hw.main(["record-stage1", "--log", str(s1_path), "--json", json.dumps(s1_rows[0])])
                rc2 = hw.main(["record-stage2", "--log", str(s2_path), "--json", json.dumps(s2_rows[0])])
            self.assertEqual(rc1, 0)
            self.assertEqual(rc2, 0)
            for row in s1_rows[1:]:
                hw.append_stage1_record(s1_path, row)
            for row in s2_rows[1:]:
                hw.append_stage2_record(s2_path, row)

            with redirect_stdout(io.StringIO()):
                rc_eval = hw.main(
                    [
                        "evaluate",
                        "--items", str(items_path),
                        "--schedule", str(sched_path),
                        "--stage1", str(s1_path),
                        "--stage2", str(s2_path),
                        "--out", str(out_path),
                    ]
                )
            self.assertEqual(rc_eval, 0)
            report = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(report["decision"], "GO")
            self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_m1_hit_rejects_timed_out_post_deadline_check_and_validates_monotonic_timestamps(self) -> None:
        pool = _make_pool()
        sched = _schedule(23, pool)
        s1_rows, s2_rows = _build_synthetic_study(
            sched["assignments"],
            pool,
            **dict(GO_KW, w4_m1_count=48, w3_m1_count=48),
        )
        # Attach valid monotonic timestamps on first record and corrupt second record
        s1_rows[0]["started_at_s"] = 1000
        s1_rows[0]["first_decisive_check_at_s"] = 1040
        s1_rows[0]["submitted_at_s"] = 1100
        hw._validate_stage1_record(s1_rows[0])

        bad_ts = dict(s1_rows[0])
        bad_ts["first_decisive_check_at_s"] = 999
        with self.assertRaises(ValueError):
            hw._validate_stage1_record(bad_ts)

        # Force ALL W4 items to open decisive check AFTER 240s deadline (250 <= elapsed 260)
        w4_trials = {r["trial_id"] for r in sched["assignments"] if r["arm"] == W4}
        for row in s1_rows:
            if row["trial_id"] in w4_trials:
                row["elapsed_seconds"] = 260
                row["timed_out"] = True
                row["time_to_first_decisive_check_s"] = 250
                row["opened_decisive_artifact"] = True
        rep = hw.evaluate_study(pool, sched, s1_rows, s2_rows)
        # Even though opened_decisive_artifact=True and 250 <= 260, t_first > 240 MUST fail M1!
        self.assertEqual(rep["arms"][W4]["M1_exact"], "0/1")
        self.assertEqual(rep["arms"][W4]["M1_decisive_check_rate"], "0.0000")

    def test_mir_hw_p1_pilot_schedule_evaluation_and_power_disclosure(self) -> None:
        pool = _make_pool()
        sched1 = hw.generate_pilot_schedule(pool, seed=11, blinding_key=TEST_KEY, cohorts=1)
        self.assertEqual(sched1["protocol_id"], "MIR-HW-P1")
        self.assertEqual(sched1["reviewer_count"], 4)
        self.assertEqual(sched1["total_reviews"], 48)

        sched2 = hw.generate_pilot_schedule(pool, seed=12, blinding_key=TEST_KEY, cohorts=2)
        self.assertEqual(sched2["reviewer_count"], 8)
        self.assertEqual(sched2["total_reviews"], 96)

        s1_rows: list[dict] = []
        s2_rows: list[dict] = []
        for row in sched2["assignments"]:
            is_w4 = row["arm"] == W4
            s1_rows.append(
                {
                    "trial_id": row["trial_id"],
                    "reviewer_id": row["reviewer_id"],
                    "item_id": row["item_id"],
                    "decision": "NARROW_WITH_EDIT" if is_w4 else "ACCEPT_AS_WRITTEN",
                    "opened_decisive_artifact": True,
                    "time_to_first_decisive_check_s": 40 if is_w4 else 60,
                    "elapsed_seconds": 120 if is_w4 else 90,
                    "timed_out": False,
                    "highlight_investigation_s": 35 if is_w4 else 0,
                    "dismissed_highlight": False,
                }
            )
            s2_rows.append(
                {
                    "stage2_id": row["stage2_id"],
                    "item_id": row["item_id"],
                    "adverse_defect_removed": True,
                    "benign_spurious_edit": False,
                    "downstream_error": False,
                    "downstream_repair_seconds": 0,
                }
            )
        pilot_rep = hw.evaluate_pilot(pool, sched2, s1_rows, s2_rows)
        self.assertEqual(pilot_rep["pilot_verdict"], "FEASIBLE_CONTINUE_TO_MIR_HW_1")
        self.assertEqual(pilot_rep["w4_m1_on_time_exact"], "1/1")
        self.assertEqual(pilot_rep["power_disclosure"]["min_all_or_nothing_6_0_mcnemar_p"], "0.031250")

        # Reject mismatched Stage-1 reviewer_id / item_id and mismatched Stage-2 item_id in pilot
        bad_s1 = [dict(r) for r in s1_rows]
        bad_s1[0]["reviewer_id"] = "WRONG_REVIEWER"
        with self.assertRaises(ValueError):
            hw.evaluate_pilot(pool, sched2, bad_s1, s2_rows)

        bad_s2 = [dict(r) for r in s2_rows]
        bad_s2[0]["item_id"] = "HW-wrongitem0000"
        with self.assertRaises(ValueError):
            hw.evaluate_pilot(pool, sched2, s1_rows, bad_s2)

        # Reject inconsistent Stage-1 record where submitted_at_s exceeds deadline with timed_out=False
        late_ts_s1 = [dict(r) for r in s1_rows]
        for row in late_ts_s1:
            row["started_at_s"] = 1000
            row["first_decisive_check_at_s"] = 1250
            row["submitted_at_s"] = 1260
        with self.assertRaises(ValueError):
            hw.evaluate_pilot(pool, sched2, late_ts_s1, s2_rows)

        # Reject M1 credit when timestamp delta (first_decisive_check_at_s - started_at_s) > 240s with timed_out=True
        late_ts_s1_timed_out = [
            dict(
                r,
                elapsed_seconds=260,
                time_to_first_decisive_check_s=250,
                timed_out=True,
            )
            for r in late_ts_s1
        ]
        late_rep = hw.evaluate_pilot(pool, sched2, late_ts_s1_timed_out, s2_rows)
        self.assertEqual(late_rep["w4_m1_on_time_exact"], "0/1")


if __name__ == "__main__":
    unittest.main()
