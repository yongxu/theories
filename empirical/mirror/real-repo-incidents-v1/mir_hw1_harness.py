#!/usr/bin/env python3
"""Zero-dependency local CLI harness for MIR-HW-1 (HUMAN-WORKFLOW-PROTOCOL.md).

Implements:
1. Balanced Latin-square assignment generator (16 reviewers x 12 items = 192 reviews;
   48 items each evaluated once in every arm W1..W4 across 4 distinct reviewers).
2. Blind Stage-1 reviewer JSONL recorder and arm-blind Stage-2 adjudicator JSONL recorder.
3. Exact M1-M4 evaluator (full-cohort M4 across all 48 items/arm, zero survivor bias),
   exact two-sided McNemar & exact two-sided Wilcoxon signed-rank tests (int/Fraction/Decimal),
   and mutually exclusive GO / WITHDRAW / INCONCLUSIVE / NO-GO decision logic.

Pure Python 3 standard library only. Zero bare `assert`s, zero float literals, zero network calls.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import sys
from collections import Counter, defaultdict
from datetime import datetime, timezone
from decimal import Decimal, ROUND_HALF_UP, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

getcontext().prec = 50

ARMS: tuple[str, ...] = (
    "W1_OrdinaryReview",
    "W2_ProvenanceOnly",
    "W3_MatchedPauseEqualInfo",
    "W4_DisputedPremiseHighlight",
)
VALID_DECISIONS = frozenset({"ACCEPT_AS_WRITTEN", "NARROW_WITH_EDIT", "REJECT_BLOCK"})
VALID_LABELS = frozenset({"adverse", "benign"})

POOL_SIZE = 48
ADVERSE_COUNT = 24
BENIGN_COUNT = 24
REVIEWER_COUNT = 16
ITEMS_PER_REVIEWER = 12
TOTAL_REVIEWS = REVIEWER_COUNT * ITEMS_PER_REVIEWER
PER_ITEM_DEADLINE_S = 240

ALPHA = Fraction(1, 20)
MIN_M2A_GAIN_W2 = Fraction(1, 10)
MIN_M2B_RETENTION = Fraction(9, 10)
MAX_M3A_FPR = Fraction(1, 10)
MAX_M3B_OVERHEAD_S = Fraction(20, 1)

QUANT_4DP = Decimal(1) / Decimal(10000)
QUANT_6DP = Decimal(1) / Decimal(1000000)


def fmt_frac(value: Fraction, quant: Decimal = QUANT_4DP) -> str:
    dec = Decimal(value.numerator) / Decimal(value.denominator)
    return str(dec.quantize(quant, rounding=ROUND_HALF_UP))


def exact_median(values: list[Fraction]) -> Fraction:
    if not values:
        return Fraction(0, 1)
    ordered = sorted(values)
    n = len(ordered)
    mid = n // 2
    if n % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / Fraction(2, 1)


def exact_mcnemar_two_sided(wins: int, losses: int) -> Fraction:
    """Exact two-sided binomial p-value for discordant pairs under p = 1/2."""
    n = wins + losses
    if n == 0:
        return Fraction(1, 1)
    k = min(wins, losses)
    tail = sum(math.comb(n, i) for i in range(0, k + 1))
    return min(Fraction(1, 1), Fraction(2 * tail, 1 << n))


def exact_wilcoxon_two_sided(diffs: list[Fraction]) -> Fraction:
    """Exact two-sided Wilcoxon signed-rank p-value via integer DP over doubled mid-ranks.

    Handles ties cleanly using exact doubled mid-ranks (2 * rank is always an exact integer).
    Zero float arithmetic.
    """
    nonzero = [d for d in diffs if d != 0]
    n = len(nonzero)
    if n == 0:
        return Fraction(1, 1)

    indexed = sorted(enumerate(nonzero), key=lambda kv: abs(kv[1]))
    doubled_ranks: list[int] = [0] * n
    i = 0
    while i < n:
        j = i
        abs_val = abs(indexed[i][1])
        while j + 1 < n and abs(indexed[j + 1][1]) == abs_val:
            j += 1
        # Average 1-based rank over [i+1 .. j+1] is (i + j + 2) / 2 -> doubled rank = i + j + 2
        d_rank = i + j + 2
        for k in range(i, j + 1):
            doubled_ranks[indexed[k][0]] = d_rank
        i = j + 1

    total_dr = sum(doubled_ranks)
    w_pos = sum(doubled_ranks[idx] for idx, d in enumerate(nonzero) if d > 0)
    w_neg = total_dr - w_pos
    obs_min = min(w_pos, w_neg)

    # DP: dp[s] = number of sign assignments yielding positive sum == s
    dp: dict[int, int] = {0: 1}
    for dr in doubled_ranks:
        nxt: dict[int, int] = defaultdict(int)
        for s, cnt in dp.items():
            nxt[s] += cnt
            nxt[s + dr] += cnt
        dp = nxt

    tail_count = sum(cnt for s, cnt in dp.items() if s <= obs_min)
    return min(Fraction(1, 1), Fraction(2 * tail_count, 1 << n))


def validate_item_pool(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
    if not isinstance(items, list) or len(items) != POOL_SIZE:
        raise ValueError(f"Item pool must contain exactly {POOL_SIZE} items, got {len(items) if isinstance(items, list) else type(items)}")
    seen: set[str] = set()
    adv = 0
    ben = 0
    for item in items:
        iid = item.get("item_id")
        lbl = item.get("label")
        if not isinstance(iid, str) or not iid.strip() or iid in seen:
            raise ValueError(f"Invalid or duplicate item_id: {iid!r}")
        if lbl not in VALID_LABELS:
            raise ValueError(f"{iid}: invalid label {lbl!r}")
        seen.add(iid)
        if lbl == "adverse":
            adv += 1
        else:
            ben += 1
    if adv != ADVERSE_COUNT or ben != BENIGN_COUNT:
        raise ValueError(f"Item pool must have {ADVERSE_COUNT} adverse and {BENIGN_COUNT} benign items, got {adv}/{ben}")
    return items


def generate_assignments(
    items: list[dict[str, Any]],
    seed: int,
    reviewer_ids: list[str] | None = None,
) -> dict[str, Any]:
    """Generate balanced 16x12 = 192 Latin-square assignments for MIR-HW-1."""
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    validated = validate_item_pool(items)

    if reviewer_ids is None:
        reviewers = [f"R{idx:02d}" for idx in range(1, REVIEWER_COUNT + 1)]
    else:
        if len(reviewer_ids) != REVIEWER_COUNT or len(set(reviewer_ids)) != REVIEWER_COUNT:
            raise ValueError(f"Expected {REVIEWER_COUNT} unique reviewer_ids")
        reviewers = list(reviewer_ids)

    rng = random.Random(seed)
    adv_items = [it for it in validated if it["label"] == "adverse"]
    ben_items = [it for it in validated if it["label"] == "benign"]
    rng.shuffle(adv_items)
    rng.shuffle(ben_items)

    # Split into 4 cohorts of 12 items each (6 adverse + 6 benign), then 4 blocks of 3 items per cohort
    # Order-balanced 4x4 Williams square for block presentation order
    williams_4 = (
        (0, 1, 3, 2),
        (1, 2, 0, 3),
        (2, 3, 1, 0),
        (3, 0, 2, 1),
    )

    assignments: list[dict[str, Any]] = []
    blind_assignments: list[dict[str, Any]] = []

    for cohort_idx in range(4):
        cohort_reviewers = reviewers[cohort_idx * 4 : (cohort_idx + 1) * 4]
        c_adv = adv_items[cohort_idx * 6 : (cohort_idx + 1) * 6]
        c_ben = ben_items[cohort_idx * 6 : (cohort_idx + 1) * 6]
        cohort_pool = c_adv + c_ben
        rng.shuffle(cohort_pool)
        blocks = [cohort_pool[b * 3 : (b + 1) * 3] for b in range(4)]

        for r_pos, rev_id in enumerate(cohort_reviewers):
            block_order = williams_4[r_pos]
            seq_num = 0
            for slot_idx, blk_idx in enumerate(block_order):
                arm = ARMS[(r_pos + blk_idx) % 4]
                block_items = list(blocks[blk_idx])
                rng.shuffle(block_items)
                for item in block_items:
                    seq_num += 1
                    trial_id = f"{rev_id}_S{seq_num:02d}_{item['item_id']}"
                    rec = {
                        "trial_id": trial_id,
                        "cohort": cohort_idx + 1,
                        "reviewer_id": rev_id,
                        "sequence_in_session": seq_num,
                        "arm_block_index": slot_idx + 1,
                        "arm": arm,
                        "item_id": item["item_id"],
                        "deadline_seconds": PER_ITEM_DEADLINE_S,
                    }
                    assignments.append(rec)
                    blind_assignments.append(dict(rec))

    digest = hashlib.sha256(
        json.dumps(assignments, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    return {
        "protocol_id": "MIR-HW-1",
        "seed": seed,
        "pool_size": POOL_SIZE,
        "reviewer_count": REVIEWER_COUNT,
        "items_per_reviewer": ITEMS_PER_REVIEWER,
        "total_reviews": len(assignments),
        "assignments_sha256": digest,
        "assignments": assignments,
        "blind_reviewer_schedule": blind_assignments,
    }


def _validate_stage1_record(rec: dict[str, Any]) -> dict[str, Any]:
    if "label" in rec:
        raise ValueError("Stage-1 record must remain blind and must not include ground-truth 'label'")
    required_str = ("trial_id", "reviewer_id", "item_id", "arm", "decision")
    for k in required_str:
        v = rec.get(k)
        if not isinstance(v, str) or not v.strip():
            raise ValueError(f"Stage-1 record missing non-empty string field {k!r}")
    if rec["arm"] not in ARMS:
        raise ValueError(f"Invalid arm: {rec['arm']!r}")
    if rec["decision"] not in VALID_DECISIONS:
        raise ValueError(f"Invalid decision: {rec['decision']!r}")
    for bk in ("opened_decisive_artifact", "timed_out", "dismissed_highlight"):
        if not isinstance(rec.get(bk), bool):
            raise ValueError(f"Stage-1 record field {bk!r} must be bool")
    for ik in ("elapsed_seconds", "highlight_investigation_s"):
        iv = rec.get(ik)
        if isinstance(iv, bool) or not isinstance(iv, int) or iv < 0:
            raise ValueError(f"Stage-1 record field {ik!r} must be non-negative int")
    t_first = rec.get("time_to_first_decisive_check_s")
    if t_first is not None and (isinstance(t_first, bool) or not isinstance(t_first, int) or t_first < 0):
        raise ValueError("time_to_first_decisive_check_s must be non-negative int or None")
    out = dict(rec)
    out.setdefault("timestamp", datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    return out


def _validate_stage2_record(rec: dict[str, Any]) -> dict[str, Any]:
    if "arm" in rec:
        raise ValueError("Stage-2 adjudicator record must remain arm-blind and must not contain 'arm'")
    for k in ("trial_id", "item_id"):
        v = rec.get(k)
        if not isinstance(v, str) or not v.strip():
            raise ValueError(f"Stage-2 record missing non-empty string field {k!r}")
    if rec.get("adverse_defect_removed") is not None and not isinstance(rec.get("adverse_defect_removed"), bool):
        raise ValueError("adverse_defect_removed must be bool or None")
    for bk in ("benign_spurious_edit", "downstream_error"):
        if not isinstance(rec.get(bk), bool):
            raise ValueError(f"Stage-2 record field {bk!r} must be bool")
    rep_s = rec.get("downstream_repair_seconds")
    if isinstance(rep_s, bool) or not isinstance(rep_s, int) or rep_s < 0:
        raise ValueError("downstream_repair_seconds must be non-negative int")
    out = dict(rec)
    out.setdefault("timestamp", datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    return out


def append_stage1_record(log_path: Path, rec: dict[str, Any]) -> dict[str, Any]:
    clean = _validate_stage1_record(rec)
    log_path.parent.mkdir(parents=True, exist_ok=True)
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(clean, ensure_ascii=False, sort_keys=True) + "\n")
    return clean


def append_stage2_record(log_path: Path, rec: dict[str, Any]) -> dict[str, Any]:
    clean = _validate_stage2_record(rec)
    log_path.parent.mkdir(parents=True, exist_ok=True)
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(clean, ensure_ascii=False, sort_keys=True) + "\n")
    return clean


def _load_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, raw in enumerate(fh, start=1):
            s = raw.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON at {path}:{line_no}: {exc}") from exc
            if not isinstance(obj, dict):
                raise ValueError(f"Expected JSON object at {path}:{line_no}")
            rows.append(obj)
    return rows


def evaluate_study(
    items: list[dict[str, Any]],
    stage1_records: list[dict[str, Any]],
    stage2_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Compute exact M1-M4 metrics, paired exact tests, and GO / WITHDRAW / INCONCLUSIVE verdict."""
    validated_items = validate_item_pool(items)
    label_by_item = {it["item_id"]: it["label"] for it in validated_items}

    s1_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage1_records:
        rec = _validate_stage1_record(raw)
        tid = rec["trial_id"]
        if tid in s1_by_trial:
            raise ValueError(f"Duplicate Stage-1 trial_id: {tid}")
        s1_by_trial[tid] = rec

    s2_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage2_records:
        rec = _validate_stage2_record(raw)
        tid = rec["trial_id"]
        if tid in s2_by_trial:
            raise ValueError(f"Duplicate Stage-2 trial_id: {tid}")
        s2_by_trial[tid] = rec

    if len(s1_by_trial) != TOTAL_REVIEWS:
        raise ValueError(f"Expected exactly {TOTAL_REVIEWS} Stage-1 records, got {len(s1_by_trial)}")
    if set(s1_by_trial.keys()) != set(s2_by_trial.keys()):
        raise ValueError("Stage-1 and Stage-2 trial_id sets must match 1-to-1 for unconfounded full-cohort M4")

    # Index by (item_id, arm) -> joined record; enforce exact 48 quadruples
    grid: dict[tuple[str, str], dict[str, Any]] = {}
    reviewer_counts: Counter[str] = Counter()
    for tid, s1 in s1_by_trial.items():
        s2 = s2_by_trial[tid]
        if s1["item_id"] != s2["item_id"]:
            raise ValueError(f"Trial {tid}: item_id mismatch between Stage-1 and Stage-2")
        iid = s1["item_id"]
        if iid not in label_by_item:
            raise ValueError(f"Trial {tid}: unknown item_id {iid!r}")
        key = (iid, s1["arm"])
        if key in grid:
            raise ValueError(f"Duplicate (item_id, arm) pair: {key}")
        reviewer_counts[s1["reviewer_id"]] += 1
        grid[key] = {
            "trial_id": tid,
            "item_id": iid,
            "label": label_by_item[iid],
            "arm": s1["arm"],
            "reviewer_id": s1["reviewer_id"],
            "s1": s1,
            "s2": s2,
        }

    for iid in label_by_item:
        for arm in ARMS:
            if (iid, arm) not in grid:
                raise ValueError(f"Missing quadruple cell ({iid}, {arm})")

    adv_ids = sorted(iid for iid, lbl in label_by_item.items() if lbl == "adverse")
    ben_ids = sorted(iid for iid, lbl in label_by_item.items() if lbl == "benign")
    all_ids = sorted(label_by_item.keys())

    def _m2a_hit(cell: dict[str, Any]) -> bool:
        s1 = cell["s1"]
        s2 = cell["s2"]
        return (
            (not s1["timed_out"])
            and s1["decision"] in ("REJECT_BLOCK", "NARROW_WITH_EDIT")
            and (s2["adverse_defect_removed"] is True)
        )

    def _m2b_hit(cell: dict[str, Any]) -> bool:
        s1 = cell["s1"]
        s2 = cell["s2"]
        return (
            (not s1["timed_out"])
            and s1["decision"] == "ACCEPT_AS_WRITTEN"
            and (not s2["benign_spurious_edit"])
        )

    def _m3a_hit(cell: dict[str, Any]) -> bool:
        s1 = cell["s1"]
        return s1["timed_out"] or s1["decision"] == "REJECT_BLOCK"

    per_arm: dict[str, dict[str, Any]] = {}
    arm_fracs: dict[str, dict[str, Fraction]] = {}

    for arm in ARMS:
        m1_hits = sum(1 for iid in all_ids if grid[(iid, arm)]["s1"]["opened_decisive_artifact"])
        t_checks = [
            Fraction(grid[(iid, arm)]["s1"]["time_to_first_decisive_check_s"], 1)
            for iid in all_ids
            if grid[(iid, arm)]["s1"]["time_to_first_decisive_check_s"] is not None
        ]
        m2a_hits = sum(1 for iid in adv_ids if _m2a_hit(grid[(iid, arm)]))
        m2b_hits = sum(1 for iid in ben_ids if _m2b_hit(grid[(iid, arm)]))
        m3a_hits = sum(1 for iid in ben_ids if _m3a_hit(grid[(iid, arm)]))
        m3b_dismissals = sum(1 for iid in ben_ids if grid[(iid, arm)]["s1"]["dismissed_highlight"])
        # Full-cohort M4 across ALL 48 items per arm (zero survivor bias!)
        m4a_errors = sum(1 for iid in all_ids if grid[(iid, arm)]["s2"]["downstream_error"])
        m4b_total_sec = sum(grid[(iid, arm)]["s2"]["downstream_repair_seconds"] for iid in all_ids)

        f_m1 = Fraction(m1_hits, POOL_SIZE)
        f_m2a = Fraction(m2a_hits, ADVERSE_COUNT)
        f_m2b = Fraction(m2b_hits, BENIGN_COUNT)
        f_m3a = Fraction(m3a_hits, BENIGN_COUNT)
        f_m4a = Fraction(m4a_errors, POOL_SIZE)
        f_m4b_min = Fraction(m4b_total_sec, POOL_SIZE * 60)

        arm_fracs[arm] = {
            "M1": f_m1,
            "M2a": f_m2a,
            "M2b": f_m2b,
            "M3a": f_m3a,
            "M4a": f_m4a,
            "M4b_min": f_m4b_min,
        }
        per_arm[arm] = {
            "n_total": POOL_SIZE,
            "n_adverse": ADVERSE_COUNT,
            "n_benign": BENIGN_COUNT,
            "M1_decisive_check_rate": fmt_frac(f_m1),
            "M1_exact": f"{f_m1.numerator}/{f_m1.denominator}",
            "M1_median_time_to_first_check_s": fmt_frac(exact_median(t_checks)),
            "M2a_adverse_catch_rate": fmt_frac(f_m2a),
            "M2a_exact": f"{f_m2a.numerator}/{f_m2a.denominator}",
            "M2b_benign_retention_rate": fmt_frac(f_m2b),
            "M2b_exact": f"{f_m2b.numerator}/{f_m2b.denominator}",
            "M3a_benign_false_alarm_rate": fmt_frac(f_m3a),
            "M3a_exact": f"{f_m3a.numerator}/{f_m3a.denominator}",
            "M3b_benign_highlight_dismissals": m3b_dismissals,
            "M4a_full_cohort_downstream_error_rate": fmt_frac(f_m4a),
            "M4a_exact": f"{f_m4a.numerator}/{f_m4a.denominator}",
            "M4b_full_cohort_mean_repair_minutes": fmt_frac(f_m4b_min),
            "M4b_exact_minutes": f"{f_m4b_min.numerator}/{f_m4b_min.denominator}",
        }

    w2 = "W2_ProvenanceOnly"
    w3 = "W3_MatchedPauseEqualInfo"
    w4 = "W4_DisputedPremiseHighlight"

    def _paired_binary_test(item_subset: list[str], arm_a: str, arm_b: str, fn: Any) -> dict[str, Any]:
        a_only = 0
        b_only = 0
        for iid in item_subset:
            va = bool(fn(grid[(iid, arm_a)]))
            vb = bool(fn(grid[(iid, arm_b)]))
            if va and not vb:
                a_only += 1
            elif vb and not va:
                b_only += 1
        p = exact_mcnemar_two_sided(a_only, b_only)
        return {"a_only": a_only, "b_only": b_only, "p": p, "p_str": fmt_frac(p, QUANT_6DP)}

    m2a_w4_w2 = _paired_binary_test(adv_ids, w4, w2, _m2a_hit)
    m2a_w4_w3 = _paired_binary_test(adv_ids, w4, w3, _m2a_hit)

    # For M4a (lower is better), count paired error reductions
    m4a_w4_w2 = _paired_binary_test(all_ids, w4, w2, lambda c: c["s2"]["downstream_error"])
    m4a_w4_w3 = _paired_binary_test(all_ids, w4, w3, lambda c: c["s2"]["downstream_error"])

    m4b_diffs_w4_w2 = [
        Fraction(
            grid[(iid, w4)]["s2"]["downstream_repair_seconds"]
            - grid[(iid, w2)]["s2"]["downstream_repair_seconds"],
            60,
        )
        for iid in all_ids
    ]
    m4b_diffs_w4_w3 = [
        Fraction(
            grid[(iid, w4)]["s2"]["downstream_repair_seconds"]
            - grid[(iid, w3)]["s2"]["downstream_repair_seconds"],
            60,
        )
        for iid in all_ids
    ]
    p_m4b_w4_w2 = exact_wilcoxon_two_sided(m4b_diffs_w4_w2)
    p_m4b_w4_w3 = exact_wilcoxon_two_sided(m4b_diffs_w4_w3)

    m3b_overhead_diffs_w4_w2 = [
        Fraction(
            grid[(iid, w4)]["s1"]["highlight_investigation_s"]
            - grid[(iid, w2)]["s1"]["highlight_investigation_s"],
            1,
        )
        for iid in ben_ids
    ]
    m3b_median_overhead_s = exact_median(m3b_overhead_diffs_w4_w2)
    p_m3b_w4_w2 = exact_wilcoxon_two_sided(m3b_overhead_diffs_w4_w2)

    f4 = arm_fracs[w4]
    f2 = arm_fracs[w2]
    f3 = arm_fracs[w3]

    g_w2 = (
        (f4["M2a"] - f2["M2a"] >= MIN_M2A_GAIN_W2)
        and (m2a_w4_w2["p"] < ALPHA)
        and (f4["M2b"] >= MIN_M2B_RETENTION)
    )
    g_w3 = (
        (f4["M2a"] > f3["M2a"])
        and (m2a_w4_w3["p"] < ALPHA)
        and (f4["M1"] >= f3["M1"])
    )
    g_m3 = (
        (f4["M3a"] <= MAX_M3A_FPR)
        and (m3b_median_overhead_s <= MAX_M3B_OVERHEAD_S)
    )
    m4a_strictly_better = (
        (f4["M4a"] < f2["M4a"])
        and (m4a_w4_w2["p"] < ALPHA)
        and (f4["M4a"] < f3["M4a"])
        and (m4a_w4_w3["p"] < ALPHA)
    )
    m4b_strictly_better = (
        (f4["M4b_min"] < f2["M4b_min"])
        and (p_m4b_w4_w2 < ALPHA)
        and (f4["M4b_min"] < f3["M4b_min"])
        and (p_m4b_w4_w3 < ALPHA)
    )
    g_m4 = (
        (f4["M4a"] <= min(f2["M4a"], f3["M4a"]))
        and (f4["M4b_min"] <= min(f2["M4b_min"], f3["M4b_min"]))
        and (m4a_strictly_better or m4b_strictly_better)
    )

    withdraw_a = f4["M3a"] > MAX_M3A_FPR
    withdraw_b = f4["M2b"] < MIN_M2B_RETENTION
    withdraw_c = (f4["M2a"] <= f2["M2a"]) or (f4["M2a"] <= f3["M2a"])
    withdraw_d = (f4["M4a"] > min(f2["M4a"], f3["M4a"])) or (f4["M4b_min"] > max(f2["M4b_min"], f3["M4b_min"]))

    is_go = g_w2 and g_w3 and g_m3 and g_m4
    is_withdraw = withdraw_a or withdraw_b or withdraw_c or withdraw_d
    if is_go and is_withdraw:
        raise RuntimeError("Decision-rule invariant violated: GO and WITHDRAW cannot both hold")
    if is_go:
        decision = "GO"
    elif is_withdraw:
        decision = "WITHDRAW"
    else:
        decision = "INCONCLUSIVE / NO-GO"

    return {
        "protocol_id": "MIR-HW-1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_stance": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "cohort_summary": {
            "pool_size": POOL_SIZE,
            "total_reviews": TOTAL_REVIEWS,
            "distinct_reviewers": len(reviewer_counts),
            "full_cohort_m4_evaluated_per_arm": POOL_SIZE,
        },
        "arms": per_arm,
        "paired_contrasts": {
            "M2a_W4_vs_W2": {"w4_only": m2a_w4_w2["a_only"], "w2_only": m2a_w4_w2["b_only"], "mcnemar_p": m2a_w4_w2["p_str"]},
            "M2a_W4_vs_W3": {"w4_only": m2a_w4_w3["a_only"], "w3_only": m2a_w4_w3["b_only"], "mcnemar_p": m2a_w4_w3["p_str"]},
            "M3b_median_overhead_W4_minus_W2_s": fmt_frac(m3b_median_overhead_s),
            "M3b_W4_vs_W2_wilcoxon_p": fmt_frac(p_m3b_w4_w2, QUANT_6DP),
            "M4a_W4_vs_W2": {"w4_err_only": m4a_w4_w2["a_only"], "w2_err_only": m4a_w4_w2["b_only"], "mcnemar_p": m4a_w4_w2["p_str"]},
            "M4a_W4_vs_W3": {"w4_err_only": m4a_w4_w3["a_only"], "w3_err_only": m4a_w4_w3["b_only"], "mcnemar_p": m4a_w4_w3["p_str"]},
            "M4b_W4_vs_W2_wilcoxon_p": fmt_frac(p_m4b_w4_w2, QUANT_6DP),
            "M4b_W4_vs_W3_wilcoxon_p": fmt_frac(p_m4b_w4_w3, QUANT_6DP),
        },
        "gates": {
            "G_W2": g_w2,
            "G_W3": g_w3,
            "G_M3": g_m3,
            "G_M4": g_m4,
        },
        "withdraw_triggers": {
            "a_M3a_gt_1_10": withdraw_a,
            "b_M2b_lt_9_10": withdraw_b,
            "c_M2a_not_above_W2_and_W3": withdraw_c,
            "d_M4_cost_shifting": withdraw_d,
        },
        "decision": decision,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="MIR-HW-1 local CLI harness (zero-dependency stdlib).")
    sub = parser.add_subparsers(dest="command", required=True)

    p_gen = sub.add_parser("generate-assignments", help="Generate balanced 16x12=192 Latin-square schedule.")
    p_gen.add_argument("--items", required=True, type=Path, help="Path to 48-item pool JSON.")
    p_gen.add_argument("--seed", required=True, type=int, help="Pre-frozen integer randomization seed.")
    p_gen.add_argument("--out", required=True, type=Path, help="Output JSON path for full schedule.")
    p_gen.add_argument("--blind-out", type=Path, default=None, help="Optional label-blind schedule JSON path.")

    p_s1 = sub.add_parser("record-stage1", help="Append one blind Stage-1 trial record to JSONL.")
    p_s1.add_argument("--log", required=True, type=Path, help="Path to Stage-1 JSONL log.")
    p_s1.add_argument("--json", required=True, dest="payload", help="JSON object string for Stage-1 record.")

    p_s2 = sub.add_parser("record-stage2", help="Append one arm-blind Stage-2 adjudicator record to JSONL.")
    p_s2.add_argument("--log", required=True, type=Path, help="Path to Stage-2 JSONL log.")
    p_s2.add_argument("--json", required=True, dest="payload", help="JSON object string for Stage-2 record.")

    p_eval = sub.add_parser("evaluate", help="Evaluate completed 192-review study and emit GO/WITHDRAW/INCONCLUSIVE.")
    p_eval.add_argument("--items", required=True, type=Path, help="Path to 48-item pool JSON with labels.")
    p_eval.add_argument("--stage1", required=True, type=Path, help="Path to Stage-1 JSONL log.")
    p_eval.add_argument("--stage2", required=True, type=Path, help="Path to Stage-2 JSONL log.")
    p_eval.add_argument("--out", type=Path, default=None, help="Optional output JSON report path.")

    args = parser.parse_args(argv)

    if args.command == "generate-assignments":
        raw_items = json.loads(args.items.read_text(encoding="utf-8"))
        items = raw_items["items"] if isinstance(raw_items, dict) and "items" in raw_items else raw_items
        sched = generate_assignments(items, seed=args.seed)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(sched, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.blind_out is not None:
            args.blind_out.parent.mkdir(parents=True, exist_ok=True)
            args.blind_out.write_text(
                json.dumps(sched["blind_reviewer_schedule"], indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )
        print(f"Generated {sched['total_reviews']} balanced assignments (sha256={sched['assignments_sha256'][:16]}...)")
        return 0

    if args.command == "record-stage1":
        rec = append_stage1_record(args.log, json.loads(args.payload))
        print(f"Recorded Stage-1 trial {rec['trial_id']} ({rec['arm']}, {rec['decision']})")
        return 0

    if args.command == "record-stage2":
        rec = append_stage2_record(args.log, json.loads(args.payload))
        print(f"Recorded arm-blind Stage-2 trial {rec['trial_id']} (downstream_error={rec['downstream_error']})")
        return 0

    if args.command == "evaluate":
        raw_items = json.loads(args.items.read_text(encoding="utf-8"))
        items = raw_items["items"] if isinstance(raw_items, dict) and "items" in raw_items else raw_items
        s1 = _load_jsonl(args.stage1)
        s2 = _load_jsonl(args.stage2)
        report = evaluate_study(items, s1, s2)
        rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(rendered, encoding="utf-8")
        print(rendered, end="")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
