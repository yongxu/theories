#!/usr/bin/env python3
"""Zero-dependency local CLI harness for MIR-HW-1 (HUMAN-WORKFLOW-PROTOCOL.md).

Implements:
1. Balanced assignment generator (16 reviewers x 12 items = 192 reviews; 48 items each
   evaluated once in every arm W1..W4 across 4 distinct reviewers). Arm-block presentation
   order follows the 4x4 Williams square
   [W1,W2,W4,W3], [W2,W3,W1,W4], [W3,W4,W2,W1], [W4,W1,W3,W2], each order used by exactly
   4 reviewers: every arm sits exactly 4x in every position and every arm immediately
   precedes every other arm exactly 4x.
2. Opaque HMAC-SHA256 trial tokens (`trial_id` for Stage-1, a separate `stage2_id` for the
   arm-blind Stage-2 adjudicator) keyed by an operator-held secret, so neither token encodes a
   reviewer index, a sequence number, an item label or an arm.
3. Blind Stage-1 reviewer JSONL recorder and arm-blind Stage-2 adjudicator JSONL recorder whose
   validators recursively reject leaked keys (`label`, `ground_truth`, `arm`, `treatment`) and any
   `ADV` / `BEN` substring anywhere.
4. Exact M1-M4 evaluator that requires the generated schedule and checks every log record against
   its assigned (reviewer_id, trial_id) / stage2_id cell (exactly 16 x 12 = 192, 48 per arm, no
   extras, duplicates or gaps), deadline/timeout consistency and the 30-second W3/W4 pause; exact
   two-sided McNemar (M1, M2a, M2b, M4a) and exact two-sided Wilcoxon signed-rank (M3b, M4b) tests
   with signed-rank direction gating; and the mutually exclusive GO / WITHDRAW /
   INCONCLUSIVE / NO-GO decision logic.

Pure Python 3 standard library only. Zero bare `assert`s, zero float literals, zero network calls.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import math
import random
import re
from collections import Counter, defaultdict
from datetime import datetime, timezone
from decimal import Decimal, ROUND_HALF_UP, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

getcontext().prec = 50

ARMS: tuple[str, ...] = (
    "W1_OrdinaryReview",
    "W2_ProvenanceOnly",
    "W3_MatchedPauseEqualInfo",
    "W4_DisputedPremiseHighlight",
)
W1, W2, W3, W4 = ARMS

# Balanced 4x4 Williams square (first-order carryover balanced).
WILLIAMS_ORDERS: tuple[tuple[str, ...], ...] = (
    (W1, W2, W4, W3),
    (W2, W3, W1, W4),
    (W3, W4, W2, W1),
    (W4, W1, W3, W2),
)

VALID_DECISIONS = frozenset({"ACCEPT_AS_WRITTEN", "NARROW_WITH_EDIT", "REJECT_BLOCK"})
VALID_LABELS = frozenset({"adverse", "benign"})

POOL_SIZE = 48
ADVERSE_COUNT = 24
BENIGN_COUNT = 24
REVIEWER_COUNT = 16
ITEMS_PER_REVIEWER = 12
ITEMS_PER_ARM_BLOCK = 3
REVIEWERS_PER_ORDER = REVIEWER_COUNT // len(WILLIAMS_ORDERS)
TOTAL_REVIEWS = REVIEWER_COUNT * ITEMS_PER_REVIEWER
REVIEWS_PER_ARM = TOTAL_REVIEWS // len(ARMS)
PER_ITEM_DEADLINE_S = 240
# Protocol section 2: W3 mandatory 30-second pre-answer pause; W4 30-second structured highlight.
MIN_PAUSE_S_BY_ARM: dict[str, int] = {W3: 30, W4: 30}

ALPHA = Fraction(1, 20)
MIN_M2A_GAIN_W2 = Fraction(1, 10)
MIN_M2B_RETENTION = Fraction(9, 10)
MAX_M3A_FPR = Fraction(1, 10)
MAX_M3B_OVERHEAD_S = Fraction(20, 1)

MIN_BLINDING_KEY_BYTES = 16
TOKEN_HEX_LEN = 32
TRIAL_TOKEN_RE = re.compile(r"^T[0-9a-f]{%d}$" % TOKEN_HEX_LEN)
STAGE2_TOKEN_RE = re.compile(r"^S[0-9a-f]{%d}$" % TOKEN_HEX_LEN)

# Blinding guards.
LEAK_SUBSTRINGS: tuple[str, ...] = ("ADV", "BEN")
FORBIDDEN_RECORD_KEYS = frozenset({"label", "ground_truth", "arm", "treatment"})
FORBIDDEN_KEY_SUBSTRINGS: tuple[str, ...] = ("arm", "label", "ground_truth", "treatment")
# Stage-2 must not be linkable to the Stage-1 session (reviewer / order / trial token).
STAGE2_EXTRA_FORBIDDEN_KEYS = frozenset(
    {"trial_id", "reviewer_id", "sequence_in_session", "arm_block_index", "cohort"}
)
# The only schema keys allowed to contain an adverse/benign word (top-level Stage-2 outcome fields).
STAGE2_SCHEMA_KEYS_WITH_LABEL_WORDS = frozenset({"adverse_defect_removed", "benign_spurious_edit"})

QUANT_4DP = Decimal(1) / Decimal(10000)
QUANT_6DP = Decimal(1) / Decimal(1000000)


def fmt_frac(value: Fraction, quant: Decimal = QUANT_4DP) -> str:
    dec = Decimal(value.numerator) / Decimal(value.denominator)
    return str(dec.quantize(quant, rounding=ROUND_HALF_UP))


def exact_str(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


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


def exact_wilcoxon_signed_rank(diffs: list[Fraction]) -> dict[str, Any]:
    """Exact Wilcoxon signed-rank statistics with an exact two-sided p-value.

    Zeros are dropped; ties get exact mid-ranks (computed as integer doubled ranks). Returns
    `w_plus` / `w_minus` (Fractions, sum of ranks of positive / negative differences), the number of
    non-zero differences, the exact two-sided p (Fraction) and the signed-rank `direction`
    (`"positive"` when W+ > W-, `"negative"` when W- > W+, `"none"` on equality). Callers must gate
    on `direction`, never on the mean difference alone.
    """
    nonzero = [Fraction(d) for d in diffs if d != 0]
    n = len(nonzero)
    if n == 0:
        return {
            "n_nonzero": 0,
            "w_plus": Fraction(0, 1),
            "w_minus": Fraction(0, 1),
            "p": Fraction(1, 1),
            "direction": "none",
        }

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

    # DP: dp[s] = number of sign assignments yielding doubled positive-rank sum == s
    dp: dict[int, int] = {0: 1}
    for dr in doubled_ranks:
        nxt: dict[int, int] = defaultdict(int)
        for s, cnt in dp.items():
            nxt[s] += cnt
            nxt[s + dr] += cnt
        dp = nxt

    tail_count = sum(cnt for s, cnt in dp.items() if s <= obs_min)
    p = min(Fraction(1, 1), Fraction(2 * tail_count, 1 << n))
    if w_pos > w_neg:
        direction = "positive"
    elif w_neg > w_pos:
        direction = "negative"
    else:
        direction = "none"
    return {
        "n_nonzero": n,
        "w_plus": Fraction(w_pos, 2),
        "w_minus": Fraction(w_neg, 2),
        "p": p,
        "direction": direction,
    }


def exact_wilcoxon_two_sided(diffs: list[Fraction]) -> Fraction:
    """Exact two-sided Wilcoxon signed-rank p-value (direction-free; see exact_wilcoxon_signed_rank)."""
    return exact_wilcoxon_signed_rank(diffs)["p"]


def _contains_leak_substring(text: str) -> bool:
    upper = text.upper()
    return any(s in upper for s in LEAK_SUBSTRINGS)


def _scan_record_for_leaks(
    obj: Any,
    forbidden_keys: frozenset[str],
    allowed_label_word_keys: frozenset[str],
    where: str,
    depth: int = 0,
) -> None:
    """Recursively reject forbidden keys (case-insensitive) and any ADV/BEN substring anywhere.

    Keys and string values are both checked case-insensitively for `ADV` / `BEN`; the only exemption
    is the explicitly whitelisted top-level schema keys in `allowed_label_word_keys`. String values
    naming an arm are rejected too.
    """
    if isinstance(obj, dict):
        for key, val in obj.items():
            if not isinstance(key, str):
                raise ValueError(f"{where}: non-string key {key!r}")
            norm = key.strip().lower()
            is_whitelisted_top_key = depth == 0 and key in allowed_label_word_keys
            if norm in forbidden_keys:
                raise ValueError(f"{where}: forbidden blinding-leak key {key!r} (depth {depth})")
            if (not is_whitelisted_top_key) and any(sub in norm for sub in FORBIDDEN_KEY_SUBSTRINGS):
                raise ValueError(f"{where}: key {key!r} contains a forbidden blinding-leak substring (depth {depth})")
            if _contains_leak_substring(key) and not is_whitelisted_top_key:
                raise ValueError(f"{where}: key {key!r} contains a forbidden ADV/BEN substring")
            _scan_record_for_leaks(val, forbidden_keys, allowed_label_word_keys, where, depth + 1)
    elif isinstance(obj, (list, tuple)):
        for val in obj:
            _scan_record_for_leaks(val, forbidden_keys, allowed_label_word_keys, where, depth + 1)
    elif isinstance(obj, str):
        if _contains_leak_substring(obj):
            raise ValueError(f"{where}: value {obj!r} contains a forbidden ADV/BEN substring")
        if any(arm in obj for arm in ARMS):
            raise ValueError(f"{where}: value {obj!r} names an arm (arms come only from the schedule)")


def validate_item_pool(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
    if not isinstance(items, list) or len(items) != POOL_SIZE:
        raise ValueError(f"Item pool must contain exactly {POOL_SIZE} items, got {len(items) if isinstance(items, list) else type(items)}")
    seen: set[str] = set()
    adv = 0
    ben = 0
    for item in items:
        if not isinstance(item, dict):
            raise ValueError(f"Item pool entries must be objects, got {type(item)}")
        iid = item.get("item_id")
        lbl = item.get("label")
        if not isinstance(iid, str) or not iid.strip() or iid in seen:
            raise ValueError(f"Invalid or duplicate item_id: {iid!r}")
        if _contains_leak_substring(iid):
            raise ValueError(f"item_id {iid!r} leaks its label (contains ADV/BEN); use opaque item ids")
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


def _blind_token(key: bytes, role: str, reviewer_id: str, seq: int, item_id: str) -> str:
    msg = f"MIR-HW-1|{role}|{reviewer_id}|{seq}|{item_id}".encode("utf-8")
    digest = hmac.new(key, msg, hashlib.sha256).hexdigest()[:TOKEN_HEX_LEN]
    prefix = "T" if role == "stage1" else "S"
    return prefix + digest


def _assignments_digest(assignments: list[dict[str, Any]]) -> str:
    return hashlib.sha256(
        json.dumps(assignments, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()


def generate_assignments(
    items: list[dict[str, Any]],
    seed: int,
    blinding_key: bytes,
    reviewer_ids: list[str] | None = None,
) -> dict[str, Any]:
    """Generate the balanced 16x12 = 192 Williams-square schedule for MIR-HW-1.

    `blinding_key` is an operator-held secret (>= 16 bytes) used both to derive the schedule PRNG
    seed via `HMAC-SHA256(blinding_key, f"schedule:{seed}")` and to mint the HMAC-SHA256 trial
    tokens. It is never written to the schedule (only its SHA-256 commitment is), so knowing the
    public `seed` alone cannot reconstruct reviewer orders, item assignments, or trial tokens.
    """
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    if not isinstance(blinding_key, (bytes, bytearray)) or len(blinding_key) < MIN_BLINDING_KEY_BYTES:
        raise ValueError(f"blinding_key must be a secret of at least {MIN_BLINDING_KEY_BYTES} bytes")
    key = bytes(blinding_key)
    validated = validate_item_pool(items)

    if reviewer_ids is None:
        reviewers = [f"R{idx:02d}" for idx in range(1, REVIEWER_COUNT + 1)]
    else:
        if len(reviewer_ids) != REVIEWER_COUNT or len(set(reviewer_ids)) != REVIEWER_COUNT:
            raise ValueError(f"Expected {REVIEWER_COUNT} unique reviewer_ids")
        for rid in reviewer_ids:
            if not isinstance(rid, str) or not rid.strip() or _contains_leak_substring(rid):
                raise ValueError(f"Invalid reviewer_id {rid!r}")
        reviewers = list(reviewer_ids)

    schedule_seed = int.from_bytes(
        hmac.new(key, f"schedule:{seed}".encode("utf-8"), hashlib.sha256).digest(),
        "big",
    )
    rng = random.Random(schedule_seed)
    slot_reviewers = list(reviewers)
    rng.shuffle(slot_reviewers)
    adv_items = [it for it in validated if it["label"] == "adverse"]
    ben_items = [it for it in validated if it["label"] == "benign"]
    rng.shuffle(adv_items)
    rng.shuffle(ben_items)

    per_cohort_adv = ADVERSE_COUNT // REVIEWERS_PER_ORDER
    per_cohort_ben = BENIGN_COUNT // REVIEWERS_PER_ORDER
    assignments: list[dict[str, Any]] = []

    # 4 cohorts; each cohort = 4 reviewers (one per Williams order) sharing 12 items (6 adverse +
    # 6 benign) split into 4 blocks of 3. Reviewer with order index k sees block b under arm
    # ARMS[(k + b) % 4] -> a 4x4 Latin square per cohort (each block once in every arm).
    for cohort_idx in range(REVIEWERS_PER_ORDER):
        cohort_reviewers = slot_reviewers[cohort_idx * len(WILLIAMS_ORDERS) : (cohort_idx + 1) * len(WILLIAMS_ORDERS)]
        c_adv = adv_items[cohort_idx * per_cohort_adv : (cohort_idx + 1) * per_cohort_adv]
        c_ben = ben_items[cohort_idx * per_cohort_ben : (cohort_idx + 1) * per_cohort_ben]
        cohort_pool = c_adv + c_ben
        rng.shuffle(cohort_pool)
        blocks = [
            cohort_pool[b * ITEMS_PER_ARM_BLOCK : (b + 1) * ITEMS_PER_ARM_BLOCK]
            for b in range(len(ARMS))
        ]

        for order_idx, rev_id in enumerate(cohort_reviewers):
            order = WILLIAMS_ORDERS[order_idx]
            seq_num = 0
            for slot_idx, arm in enumerate(order):
                blk_idx = (ARMS.index(arm) - order_idx) % len(ARMS)
                block_items = list(blocks[blk_idx])
                rng.shuffle(block_items)
                for item in block_items:
                    seq_num += 1
                    assignments.append(
                        {
                            "trial_id": _blind_token(key, "stage1", rev_id, seq_num, item["item_id"]),
                            "stage2_id": _blind_token(key, "stage2", rev_id, seq_num, item["item_id"]),
                            "cohort": cohort_idx + 1,
                            "reviewer_id": rev_id,
                            "williams_order_index": order_idx + 1,
                            "sequence_in_session": seq_num,
                            "arm_block_index": slot_idx + 1,
                            "arm": arm,
                            "item_id": item["item_id"],
                            "deadline_seconds": PER_ITEM_DEADLINE_S,
                            "min_pause_seconds": MIN_PAUSE_S_BY_ARM.get(arm, 0),
                        }
                    )

    assignments.sort(key=lambda r: (r["reviewer_id"], r["sequence_in_session"]))
    tokens = [r["trial_id"] for r in assignments] + [r["stage2_id"] for r in assignments]
    if len(set(tokens)) != len(tokens):
        raise RuntimeError("HMAC token collision; choose a different blinding key")

    reviewer_schedule = [
        {
            "trial_id": r["trial_id"],
            "reviewer_id": r["reviewer_id"],
            "sequence_in_session": r["sequence_in_session"],
            "arm_block_index": r["arm_block_index"],
            "arm": r["arm"],
            "item_id": r["item_id"],
            "deadline_seconds": r["deadline_seconds"],
            "min_pause_seconds": r["min_pause_seconds"],
        }
        for r in assignments
    ]
    # Arm-blind Stage-2 worklist: only the opaque stage2 token and the item, sorted by token.
    adjudicator_schedule = sorted(
        ({"stage2_id": r["stage2_id"], "item_id": r["item_id"]} for r in assignments),
        key=lambda r: r["stage2_id"],
    )

    return {
        "protocol_id": "MIR-HW-1",
        "seed": seed,
        "pool_size": POOL_SIZE,
        "reviewer_count": REVIEWER_COUNT,
        "items_per_reviewer": ITEMS_PER_REVIEWER,
        "total_reviews": len(assignments),
        "williams_orders": [list(o) for o in WILLIAMS_ORDERS],
        "blinding_key_sha256": hashlib.sha256(key).hexdigest(),
        "assignments_sha256": _assignments_digest(assignments),
        "assignments": assignments,
        "blind_reviewer_schedule": reviewer_schedule,
        "blind_adjudicator_schedule": adjudicator_schedule,
    }


def validate_schedule(schedule: dict[str, Any], items: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Verify a generated schedule is intact and exactly balanced; return assignments by trial_id."""
    if not isinstance(schedule, dict):
        raise ValueError("A generated MIR-HW-1 schedule (dict) is required")
    if schedule.get("protocol_id") != "MIR-HW-1":
        raise ValueError("Schedule protocol_id must be 'MIR-HW-1'")
    rows = schedule.get("assignments")
    if not isinstance(rows, list) or len(rows) != TOTAL_REVIEWS:
        raise ValueError(f"Schedule must contain exactly {TOTAL_REVIEWS} assignments")
    if schedule.get("assignments_sha256") != _assignments_digest(rows):
        raise ValueError("Schedule assignments_sha256 mismatch (schedule was altered)")

    item_ids = {it["item_id"] for it in validate_item_pool(items)}
    by_trial: dict[str, dict[str, Any]] = {}
    stage2_ids: set[str] = set()
    by_rev: dict[str, list[dict[str, Any]]] = defaultdict(list)
    by_item: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in rows:
        if not isinstance(r, dict):
            raise ValueError("Schedule assignments must be objects")
        tid = r.get("trial_id")
        sid = r.get("stage2_id")
        if not isinstance(tid, str) or not TRIAL_TOKEN_RE.match(tid):
            raise ValueError(f"Schedule trial_id {tid!r} is not an opaque HMAC token")
        if not isinstance(sid, str) or not STAGE2_TOKEN_RE.match(sid):
            raise ValueError(f"Schedule stage2_id {sid!r} is not an opaque HMAC token")
        if tid in by_trial or sid in stage2_ids:
            raise ValueError("Duplicate token in schedule")
        if r.get("arm") not in ARMS:
            raise ValueError(f"Schedule arm {r.get('arm')!r} invalid")
        if r.get("item_id") not in item_ids:
            raise ValueError(f"Schedule item_id {r.get('item_id')!r} not in pool")
        rid = r.get("reviewer_id")
        if not isinstance(rid, str) or not rid.strip():
            raise ValueError("Schedule reviewer_id invalid")
        by_trial[tid] = r
        stage2_ids.add(sid)
        by_rev[rid].append(r)
        by_item[r["item_id"]].append(r)

    if len(by_rev) != REVIEWER_COUNT:
        raise ValueError(f"Schedule must have exactly {REVIEWER_COUNT} distinct reviewers, got {len(by_rev)}")
    order_counts: Counter[tuple[str, ...]] = Counter()
    for rid, rlist in by_rev.items():
        rlist = sorted(rlist, key=lambda r: r.get("sequence_in_session", 0))
        if [r.get("sequence_in_session") for r in rlist] != list(range(1, ITEMS_PER_REVIEWER + 1)):
            raise ValueError(f"{rid}: sequence_in_session must be exactly 1..{ITEMS_PER_REVIEWER}")
        if len({r["item_id"] for r in rlist}) != ITEMS_PER_REVIEWER:
            raise ValueError(f"{rid}: items must be distinct")
        order: list[str] = []
        for blk in range(len(ARMS)):
            blk_rows = rlist[blk * ITEMS_PER_ARM_BLOCK : (blk + 1) * ITEMS_PER_ARM_BLOCK]
            arms = {r["arm"] for r in blk_rows}
            if len(arms) != 1 or any(r.get("arm_block_index") != blk + 1 for r in blk_rows):
                raise ValueError(f"{rid}: arm block {blk + 1} must be one arm over {ITEMS_PER_ARM_BLOCK} consecutive items")
            order.append(blk_rows[0]["arm"])
        if tuple(order) not in WILLIAMS_ORDERS:
            raise ValueError(f"{rid}: arm order {order} is not a balanced Williams order")
        order_counts[tuple(order)] += 1
    if any(order_counts[o] != REVIEWERS_PER_ORDER for o in WILLIAMS_ORDERS):
        raise ValueError("Each Williams order must be used by exactly 4 reviewers")
    if set(by_item) != item_ids:
        raise ValueError("Every pool item must be scheduled")
    for iid, ilist in by_item.items():
        if len(ilist) != len(ARMS) or {r["arm"] for r in ilist} != set(ARMS):
            raise ValueError(f"{iid}: must be scheduled exactly once in every arm")
        if len({r["reviewer_id"] for r in ilist}) != len(ARMS):
            raise ValueError(f"{iid}: must be reviewed by 4 distinct reviewers")
    return by_trial


def _validate_stage1_record(rec: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Stage-1 record must be a JSON object")
    _scan_record_for_leaks(rec, FORBIDDEN_RECORD_KEYS, frozenset(), "Stage-1 record")
    for k in ("trial_id", "reviewer_id", "item_id", "decision"):
        v = rec.get(k)
        if not isinstance(v, str) or not v.strip():
            raise ValueError(f"Stage-1 record missing non-empty string field {k!r}")
    if not TRIAL_TOKEN_RE.match(rec["trial_id"]):
        raise ValueError(f"Stage-1 trial_id {rec['trial_id']!r} is not an opaque HMAC token")
    if rec["decision"] not in VALID_DECISIONS:
        raise ValueError(f"Invalid decision: {rec['decision']!r}")
    for bk in ("opened_decisive_artifact", "timed_out", "dismissed_highlight"):
        if not isinstance(rec.get(bk), bool):
            raise ValueError(f"Stage-1 record field {bk!r} must be bool")
    for ik in ("elapsed_seconds", "highlight_investigation_s"):
        iv = rec.get(ik)
        if isinstance(iv, bool) or not isinstance(iv, int) or iv < 0:
            raise ValueError(f"Stage-1 record field {ik!r} must be non-negative int")
    if rec["timed_out"] != (rec["elapsed_seconds"] > PER_ITEM_DEADLINE_S):
        raise ValueError(
            f"Stage-1 timed_out={rec['timed_out']} inconsistent with elapsed_seconds="
            f"{rec['elapsed_seconds']} (timed_out must equal elapsed_seconds > {PER_ITEM_DEADLINE_S})"
        )
    t_first = rec.get("time_to_first_decisive_check_s")
    if rec["opened_decisive_artifact"]:
        if isinstance(t_first, bool) or not isinstance(t_first, int) or t_first < 0:
            raise ValueError(
                "Stage-1 opened_decisive_artifact=True requires non-null non-negative int "
                "time_to_first_decisive_check_s"
            )
        if t_first > rec["elapsed_seconds"]:
            raise ValueError(
                f"Stage-1 time_to_first_decisive_check_s={t_first} exceeds elapsed_seconds={rec['elapsed_seconds']} "
                "(post-submission decisive checks are invalid)"
            )
    elif t_first is not None:
        raise ValueError(
            "Stage-1 opened_decisive_artifact=False requires time_to_first_decisive_check_s=None"
        )
    if "decisive_check_seconds" in rec and rec["decisive_check_seconds"] is not None:
        d_sec = rec["decisive_check_seconds"]
        if isinstance(d_sec, bool) or not isinstance(d_sec, int) or d_sec < 0:
            raise ValueError("decisive_check_seconds must be non-negative int or None")
        if d_sec > rec["elapsed_seconds"]:
            raise ValueError(
                f"Stage-1 decisive_check_seconds={d_sec} exceeds elapsed_seconds={rec['elapsed_seconds']} "
                "(post-submission decisive checks are invalid)"
            )
    for flag_key in (
        "post_submission_decisive_check",
        "decisive_check_after_submission",
        "checked_after_submission",
    ):
        if rec.get(flag_key):
            raise ValueError(f"Stage-1 post-submission decisive check flag {flag_key!r} is forbidden")
    # Validate optional monotonic unix/epoch timestamps when supplied.
    ts_vals: dict[str, int] = {}
    for ts_key in ("started_at_s", "first_decisive_check_at_s", "submitted_at_s"):
        if ts_key in rec and rec[ts_key] is not None:
            tv = rec[ts_key]
            if isinstance(tv, bool) or not isinstance(tv, int) or tv < 0:
                raise ValueError(f"Stage-1 {ts_key} must be non-negative int when provided")
            ts_vals[ts_key] = tv
    if "started_at_s" in ts_vals and "first_decisive_check_at_s" in ts_vals:
        if ts_vals["first_decisive_check_at_s"] < ts_vals["started_at_s"]:
            raise ValueError("Stage-1 first_decisive_check_at_s must be >= started_at_s")
    if "first_decisive_check_at_s" in ts_vals and "submitted_at_s" in ts_vals:
        if ts_vals["submitted_at_s"] < ts_vals["first_decisive_check_at_s"]:
            raise ValueError("Stage-1 submitted_at_s must be >= first_decisive_check_at_s")
    if "started_at_s" in ts_vals and "submitted_at_s" in ts_vals:
        if ts_vals["submitted_at_s"] < ts_vals["started_at_s"]:
            raise ValueError("Stage-1 submitted_at_s must be >= started_at_s")
        elapsed_from_ts = ts_vals["submitted_at_s"] - ts_vals["started_at_s"]
        if elapsed_from_ts > PER_ITEM_DEADLINE_S and not rec["timed_out"]:
            raise ValueError("Stage-1 submitted_at_s - started_at_s exceeds deadline while timed_out=False")
    out = dict(rec)
    out.setdefault("timestamp", datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    return out


def _validate_stage2_record(rec: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Stage-2 record must be a JSON object")
    _scan_record_for_leaks(
        rec,
        FORBIDDEN_RECORD_KEYS | STAGE2_EXTRA_FORBIDDEN_KEYS,
        STAGE2_SCHEMA_KEYS_WITH_LABEL_WORDS,
        "Stage-2 record",
    )
    for k in ("stage2_id", "item_id"):
        v = rec.get(k)
        if not isinstance(v, str) or not v.strip():
            raise ValueError(f"Stage-2 record missing non-empty string field {k!r}")
    if not STAGE2_TOKEN_RE.match(rec["stage2_id"]):
        raise ValueError(f"Stage-2 stage2_id {rec['stage2_id']!r} is not an opaque HMAC token")
    if rec.get("adverse_defect_removed") is not None and not isinstance(rec.get("adverse_defect_removed"), bool):
        raise ValueError("adverse_defect_removed must be bool or None")
    for bk in ("benign_spurious_edit", "downstream_error"):
        if not isinstance(rec.get(bk), bool):
            raise ValueError(f"Stage-2 record field {bk!r} must be bool")
    rep_s = rec.get("downstream_repair_seconds")
    if isinstance(rep_s, bool) or not isinstance(rep_s, int) or rep_s < 0:
        raise ValueError("downstream_repair_seconds must be non-negative int")
    # Validate optional monotonic unix/epoch timestamps when supplied.
    ts_vals: dict[str, int] = {}
    for ts_key in ("started_at_s", "first_decisive_check_at_s", "submitted_at_s"):
        if ts_key in rec and rec[ts_key] is not None:
            tv = rec[ts_key]
            if isinstance(tv, bool) or not isinstance(tv, int) or tv < 0:
                raise ValueError(f"Stage-1 {ts_key} must be non-negative int when provided")
            ts_vals[ts_key] = tv
    if "started_at_s" in ts_vals and "first_decisive_check_at_s" in ts_vals:
        if ts_vals["first_decisive_check_at_s"] < ts_vals["started_at_s"]:
            raise ValueError("Stage-1 first_decisive_check_at_s must be >= started_at_s")
    if "first_decisive_check_at_s" in ts_vals and "submitted_at_s" in ts_vals:
        if ts_vals["submitted_at_s"] < ts_vals["first_decisive_check_at_s"]:
            raise ValueError("Stage-1 submitted_at_s must be >= first_decisive_check_at_s")
    if "started_at_s" in ts_vals and "submitted_at_s" in ts_vals:
        if ts_vals["submitted_at_s"] < ts_vals["started_at_s"]:
            raise ValueError("Stage-1 submitted_at_s must be >= started_at_s")
        elapsed_from_ts = ts_vals["submitted_at_s"] - ts_vals["started_at_s"]
        if elapsed_from_ts > PER_ITEM_DEADLINE_S and not rec["timed_out"]:
            raise ValueError("Stage-1 submitted_at_s - started_at_s exceeds deadline while timed_out=False")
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
    schedule: dict[str, Any],
    stage1_records: list[dict[str, Any]],
    stage2_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Compute exact M1-M4 metrics, paired exact tests, and GO / WITHDRAW / INCONCLUSIVE verdict.

    Every Stage-1 record must match its scheduled (reviewer_id, trial_id, item_id) cell and every
    Stage-2 record its scheduled (stage2_id, item_id) cell; arms come only from the schedule.
    """
    validated_items = validate_item_pool(items)
    label_by_item = {it["item_id"]: it["label"] for it in validated_items}
    sched_by_trial = validate_schedule(schedule, validated_items)
    sched_by_stage2 = {r["stage2_id"]: r for r in sched_by_trial.values()}

    s1_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage1_records:
        rec = _validate_stage1_record(raw)
        tid = rec["trial_id"]
        if tid in s1_by_trial:
            raise ValueError(f"Duplicate Stage-1 trial_id: {tid}")
        cell = sched_by_trial.get(tid)
        if cell is None:
            raise ValueError(f"Stage-1 trial_id {tid} is not in the schedule")
        if rec["reviewer_id"] != cell["reviewer_id"] or rec["item_id"] != cell["item_id"]:
            raise ValueError(f"Stage-1 trial {tid}: (reviewer_id, item_id) does not match its assigned cell")
        min_pause = MIN_PAUSE_S_BY_ARM.get(cell["arm"], 0)
        if rec["elapsed_seconds"] < min_pause:
            raise ValueError(
                f"Stage-1 trial {tid}: elapsed_seconds={rec['elapsed_seconds']} is below the mandatory "
                f"{min_pause}-second pause for its arm"
            )
        s1_by_trial[tid] = rec

    s2_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage2_records:
        rec = _validate_stage2_record(raw)
        sid = rec["stage2_id"]
        cell = sched_by_stage2.get(sid)
        if cell is None:
            raise ValueError(f"Stage-2 stage2_id {sid} is not in the schedule")
        if rec["item_id"] != cell["item_id"]:
            raise ValueError(f"Stage-2 {sid}: item_id does not match its assigned cell")
        if cell["trial_id"] in s2_by_trial:
            raise ValueError(f"Duplicate Stage-2 stage2_id: {sid}")
        s2_by_trial[cell["trial_id"]] = rec

    if set(s1_by_trial) != set(sched_by_trial):
        missing = len(set(sched_by_trial) - set(s1_by_trial))
        raise ValueError(f"Stage-1 log must cover exactly the {TOTAL_REVIEWS} scheduled trials ({missing} missing)")
    if set(s2_by_trial) != set(sched_by_trial):
        missing = len(set(sched_by_trial) - set(s2_by_trial))
        raise ValueError(f"Stage-2 log must cover exactly the {TOTAL_REVIEWS} scheduled trials ({missing} missing)")

    grid: dict[tuple[str, str], dict[str, Any]] = {}
    reviewer_counts: Counter[str] = Counter()
    arm_counts: Counter[str] = Counter()
    for tid, cell in sched_by_trial.items():
        key = (cell["item_id"], cell["arm"])
        if key in grid:
            raise ValueError(f"Duplicate (item_id, arm) pair: {key}")
        reviewer_counts[cell["reviewer_id"]] += 1
        arm_counts[cell["arm"]] += 1
        grid[key] = {
            "trial_id": tid,
            "item_id": cell["item_id"],
            "label": label_by_item[cell["item_id"]],
            "arm": cell["arm"],
            "reviewer_id": cell["reviewer_id"],
            "s1": s1_by_trial[tid],
            "s2": s2_by_trial[tid],
        }
    if (
        len(reviewer_counts) != REVIEWER_COUNT
        or any(c != ITEMS_PER_REVIEWER for c in reviewer_counts.values())
        or any(arm_counts[a] != REVIEWS_PER_ARM for a in ARMS)
    ):
        raise ValueError("Cohort must be exactly 16 reviewers x 12 items with 48 reviews per arm")

    adv_ids = sorted(iid for iid, lbl in label_by_item.items() if lbl == "adverse")
    ben_ids = sorted(iid for iid, lbl in label_by_item.items() if lbl == "benign")
    all_ids = sorted(label_by_item.keys())

    def _m1_hit(cell: dict[str, Any]) -> bool:
        s1 = cell["s1"]
        t_first = s1["time_to_first_decisive_check_s"]
        if (
            not s1["opened_decisive_artifact"]
            or isinstance(t_first, bool)
            or not isinstance(t_first, int)
            or t_first < 0
            or t_first > PER_ITEM_DEADLINE_S
            or t_first > s1["elapsed_seconds"]
        ):
            return False
        if s1.get("started_at_s") is not None and s1.get("first_decisive_check_at_s") is not None:
            ts_delta = s1["first_decisive_check_at_s"] - s1["started_at_s"]
            if ts_delta < 0 or ts_delta > PER_ITEM_DEADLINE_S:
                return False
        return True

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

    def _m4a_err(cell: dict[str, Any]) -> bool:
        return bool(cell["s2"]["downstream_error"])

    per_arm: dict[str, dict[str, Any]] = {}
    arm_fracs: dict[str, dict[str, Fraction]] = {}

    for arm in ARMS:
        m1_hits = sum(1 for iid in all_ids if _m1_hit(grid[(iid, arm)]))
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
        m4a_errors = sum(1 for iid in all_ids if _m4a_err(grid[(iid, arm)]))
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
            "M1_exact": exact_str(f_m1),
            "M1_median_time_to_first_check_s": fmt_frac(exact_median(t_checks)),
            "M2a_adverse_catch_rate": fmt_frac(f_m2a),
            "M2a_exact": exact_str(f_m2a),
            "M2b_benign_retention_rate": fmt_frac(f_m2b),
            "M2b_exact": exact_str(f_m2b),
            "M3a_benign_false_alarm_rate": fmt_frac(f_m3a),
            "M3a_exact": exact_str(f_m3a),
            "M3b_benign_highlight_dismissals": m3b_dismissals,
            "M4a_full_cohort_downstream_error_rate": fmt_frac(f_m4a),
            "M4a_exact": exact_str(f_m4a),
            "M4b_full_cohort_mean_repair_minutes": fmt_frac(f_m4b_min),
            "M4b_exact_minutes": exact_str(f_m4b_min),
        }

    def _paired_binary_test(
        item_subset: list[str], arm_a: str, arm_b: str, fn: Callable[[dict[str, Any]], bool]
    ) -> dict[str, Any]:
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

    # Exact two-sided McNemar for every binary rate named in protocol section 4 (M1/M2a/M2b/M4a),
    # for both preregistered rival contrasts W4 - W2 and W4 - W3.
    m1_w4_w2 = _paired_binary_test(all_ids, W4, W2, _m1_hit)
    m1_w4_w3 = _paired_binary_test(all_ids, W4, W3, _m1_hit)
    m2a_w4_w2 = _paired_binary_test(adv_ids, W4, W2, _m2a_hit)
    m2a_w4_w3 = _paired_binary_test(adv_ids, W4, W3, _m2a_hit)
    m2b_w4_w2 = _paired_binary_test(ben_ids, W4, W2, _m2b_hit)
    m2b_w4_w3 = _paired_binary_test(ben_ids, W4, W3, _m2b_hit)
    m4a_w4_w2 = _paired_binary_test(all_ids, W4, W2, _m4a_err)
    m4a_w4_w3 = _paired_binary_test(all_ids, W4, W3, _m4a_err)

    def _repair_diffs(rival: str) -> list[Fraction]:
        return [
            Fraction(
                grid[(iid, W4)]["s2"]["downstream_repair_seconds"]
                - grid[(iid, rival)]["s2"]["downstream_repair_seconds"],
                60,
            )
            for iid in all_ids
        ]

    m4b_w4_w2 = exact_wilcoxon_signed_rank(_repair_diffs(W2))
    m4b_w4_w3 = exact_wilcoxon_signed_rank(_repair_diffs(W3))

    m3b_overhead_diffs_w4_w2 = [
        Fraction(
            grid[(iid, W4)]["s1"]["highlight_investigation_s"]
            - grid[(iid, W2)]["s1"]["highlight_investigation_s"],
            1,
        )
        for iid in ben_ids
    ]
    m3b_median_overhead_s = exact_median(m3b_overhead_diffs_w4_w2)
    m3b_w4_w2 = exact_wilcoxon_signed_rank(m3b_overhead_diffs_w4_w2)

    f4 = arm_fracs[W4]
    f2 = arm_fracs[W2]
    f3 = arm_fracs[W3]

    g_w2 = (
        (f4["M2a"] - f2["M2a"] >= MIN_M2A_GAIN_W2)
        and (m2a_w4_w2["a_only"] > m2a_w4_w2["b_only"])
        and (m2a_w4_w2["p"] < ALPHA)
        and (f4["M2b"] >= MIN_M2B_RETENTION)
    )
    g_w3 = (
        (f4["M2a"] > f3["M2a"])
        and (m2a_w4_w3["a_only"] > m2a_w4_w3["b_only"])
        and (m2a_w4_w3["p"] < ALPHA)
        and (f4["M1"] >= f3["M1"])
    )
    g_m3 = (
        (f4["M3a"] <= MAX_M3A_FPR)
        and (m3b_median_overhead_s <= MAX_M3B_OVERHEAD_S)
    )
    # Lower is better for M4: W4 must have fewer discordant errors (McNemar) / a negative signed-rank
    # direction (W- > W+ on W4 - rival) -- never the mean difference alone.
    m4a_strictly_better = (
        (f4["M4a"] < f2["M4a"])
        and (m4a_w4_w2["b_only"] > m4a_w4_w2["a_only"])
        and (m4a_w4_w2["p"] < ALPHA)
        and (f4["M4a"] < f3["M4a"])
        and (m4a_w4_w3["b_only"] > m4a_w4_w3["a_only"])
        and (m4a_w4_w3["p"] < ALPHA)
    )
    m4b_strictly_better = (
        (f4["M4b_min"] < f2["M4b_min"])
        and (m4b_w4_w2["direction"] == "negative")
        and (m4b_w4_w2["p"] < ALPHA)
        and (f4["M4b_min"] < f3["M4b_min"])
        and (m4b_w4_w3["direction"] == "negative")
        and (m4b_w4_w3["p"] < ALPHA)
    )
    # (d') Pre-execution safety amendment, stricter than protocol WITHDRAW (d): a significant
    # signed-rank WORSENING of M4b (W+ > W- on W4 - rival, exact p < 0.05) against EITHER rival is
    # downstream cost-shifting even when the mean M4b is lower. Not applied to M3b: W4 adds a highlight
    # to investigate, so overhead vs W2 is expected to rise and the protocol bounds it by the
    # median <= 20 s gate G_M3 instead.
    withdraw_d_prime = any(
        res["direction"] == "positive" and res["p"] < ALPHA for res in (m4b_w4_w2, m4b_w4_w3)
    )
    g_m4 = (
        (f4["M4a"] <= min(f2["M4a"], f3["M4a"]))
        and (f4["M4b_min"] <= min(f2["M4b_min"], f3["M4b_min"]))
        and (m4a_strictly_better or m4b_strictly_better)
        and not withdraw_d_prime
    )

    withdraw_a = f4["M3a"] > MAX_M3A_FPR
    withdraw_b = f4["M2b"] < MIN_M2B_RETENTION
    withdraw_c = (f4["M2a"] <= f2["M2a"]) or (f4["M2a"] <= f3["M2a"])
    withdraw_d = (f4["M4a"] > min(f2["M4a"], f3["M4a"])) or (f4["M4b_min"] > max(f2["M4b_min"], f3["M4b_min"]))

    is_go = g_w2 and g_w3 and g_m3 and g_m4
    is_withdraw = withdraw_a or withdraw_b or withdraw_c or withdraw_d or withdraw_d_prime
    if is_go and is_withdraw:
        raise RuntimeError("Decision-rule invariant violated: GO and WITHDRAW cannot both hold")
    if is_go:
        decision = "GO"
    elif is_withdraw:
        decision = "WITHDRAW"
    else:
        decision = "INCONCLUSIVE / NO-GO"

    def _mc(res: dict[str, Any], rival_tag: str, a_name: str, b_name: str) -> dict[str, Any]:
        return {a_name: res["a_only"], b_name.format(rival_tag): res["b_only"], "mcnemar_p": res["p_str"]}

    def _wx(res: dict[str, Any]) -> dict[str, Any]:
        return {
            "n_nonzero": res["n_nonzero"],
            "w_plus": exact_str(res["w_plus"]),
            "w_minus": exact_str(res["w_minus"]),
            "signed_rank_direction_W4_minus_rival": res["direction"],
            "wilcoxon_p": fmt_frac(res["p"], QUANT_6DP),
            "wilcoxon_p_exact": exact_str(res["p"]),
        }

    return {
        "protocol_id": "MIR-HW-1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_stance": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "cohort_summary": {
            "pool_size": POOL_SIZE,
            "total_reviews": TOTAL_REVIEWS,
            "distinct_reviewers": len(reviewer_counts),
            "reviews_per_arm": {arm: arm_counts[arm] for arm in ARMS},
            "full_cohort_m4_evaluated_per_arm": POOL_SIZE,
            "assignments_sha256": schedule["assignments_sha256"],
        },
        "arms": per_arm,
        "paired_contrasts": {
            "M1_W4_vs_W2": _mc(m1_w4_w2, "w2", "w4_only", "{}_only"),
            "M1_W4_vs_W3": _mc(m1_w4_w3, "w3", "w4_only", "{}_only"),
            "M2a_W4_vs_W2": _mc(m2a_w4_w2, "w2", "w4_only", "{}_only"),
            "M2a_W4_vs_W3": _mc(m2a_w4_w3, "w3", "w4_only", "{}_only"),
            "M2b_W4_vs_W2": _mc(m2b_w4_w2, "w2", "w4_only", "{}_only"),
            "M2b_W4_vs_W3": _mc(m2b_w4_w3, "w3", "w4_only", "{}_only"),
            "M3b_median_overhead_W4_minus_W2_s": fmt_frac(m3b_median_overhead_s),
            "M3b_W4_vs_W2_wilcoxon_p": fmt_frac(m3b_w4_w2["p"], QUANT_6DP),
            "M3b_W4_vs_W2_wilcoxon": _wx(m3b_w4_w2),
            "M4a_W4_vs_W2": _mc(m4a_w4_w2, "w2", "w4_err_only", "{}_err_only"),
            "M4a_W4_vs_W3": _mc(m4a_w4_w3, "w3", "w4_err_only", "{}_err_only"),
            "M4b_W4_vs_W2_wilcoxon_p": fmt_frac(m4b_w4_w2["p"], QUANT_6DP),
            "M4b_W4_vs_W3_wilcoxon_p": fmt_frac(m4b_w4_w3["p"], QUANT_6DP),
            "M4b_W4_vs_W2_wilcoxon": _wx(m4b_w4_w2),
            "M4b_W4_vs_W3_wilcoxon": _wx(m4b_w4_w3),
            "gate_roles": {
                "M1": "McNemar reported; G_W3 uses the M1 point estimate only (M1 never overrides M2a)",
                "M2a": "McNemar gates G_W2 and G_W3 (direction + p < 0.05)",
                "M2b": "McNemar reported; G_W2 / WITHDRAW(b) use the absolute M2b(W4) >= 9/10 threshold",
                "M4a": "McNemar gates G_M4 (W4 fewer discordant errors + p < 0.05)",
                "M4b": "Wilcoxon gates G_M4 (signed-rank direction W- > W+ + p < 0.05)",
            },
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
            "d_prime_signed_rank_worsening": withdraw_d_prime,
        },
        "withdraw_trigger_notes": {
            "d_prime_signed_rank_worsening": (
                "pre-execution safety clause (d') in HUMAN-WORKFLOW-PROTOCOL.md, stricter than mean-only "
                "(d): fires when the M4b Wilcoxon signed-rank direction is positive (W4 slower: W+ > W-) "
                "with exact p < 1/20 vs either W2 or W3 even when an outlier lowers mean M4b; G_M4 "
                "requires its negation so GO and WITHDRAW stay mutually exclusive. Not applied to M3b "
                "(bounded by the G_M3 median-overhead gate)."
            ),
        },
        "decision": decision,
    }


def generate_pilot_schedule(
    items: list[dict[str, Any]],
    seed: int,
    blinding_key: bytes,
    *,
    cohorts: int = 1,
    reviewer_ids: list[str] | None = None,
) -> dict[str, Any]:
    """Generate a balanced MIR-HW-P1 pilot schedule for 1 or 2 Williams cohorts (4 or 8 reviewers x 12 items)."""
    if cohorts not in (1, 2):
        raise ValueError("MIR-HW-P1 pilot supports cohorts=1 (4 reviewers) or cohorts=2 (8 reviewers)")
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    if not isinstance(blinding_key, (bytes, bytearray)) or len(blinding_key) < MIN_BLINDING_KEY_BYTES:
        raise ValueError(f"blinding_key must be a secret of at least {MIN_BLINDING_KEY_BYTES} bytes")
    key = bytes(blinding_key)
    seen_ids: set[str] = set()
    adv_items: list[dict[str, Any]] = []
    ben_items: list[dict[str, Any]] = []
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("Pilot item entries must be dicts")
        iid = item.get("item_id")
        lbl = item.get("label")
        if not isinstance(iid, str) or not iid.strip() or iid in seen_ids or _contains_leak_substring(iid):
            raise ValueError(f"Invalid or leaky pilot item_id: {iid!r}")
        if lbl not in VALID_LABELS:
            raise ValueError(f"Invalid pilot item label: {lbl!r}")
        seen_ids.add(iid)
        (adv_items if lbl == "adverse" else ben_items).append(item)
    need_per_class = cohorts * 6
    if len(adv_items) < need_per_class or len(ben_items) < need_per_class:
        raise ValueError(f"Pilot requires at least {need_per_class} adverse and {need_per_class} benign items")

    pilot_reviewers_n = cohorts * len(WILLIAMS_ORDERS)
    if reviewer_ids is None:
        reviewers = [f"P{idx:02d}" for idx in range(1, pilot_reviewers_n + 1)]
    else:
        if len(reviewer_ids) != pilot_reviewers_n or len(set(reviewer_ids)) != pilot_reviewers_n:
            raise ValueError(f"Expected {pilot_reviewers_n} unique pilot reviewer_ids")
        reviewers = list(reviewer_ids)

    schedule_seed = int.from_bytes(
        hmac.new(key, f"pilot:{cohorts}:{seed}".encode("utf-8"), hashlib.sha256).digest(),
        "big",
    )
    rng = random.Random(schedule_seed)
    rng.shuffle(adv_items)
    rng.shuffle(ben_items)
    selected_adv = adv_items[:need_per_class]
    selected_ben = ben_items[:need_per_class]
    slot_reviewers = list(reviewers)
    rng.shuffle(slot_reviewers)

    assignments: list[dict[str, Any]] = []
    for cohort_idx in range(cohorts):
        c_revs = slot_reviewers[cohort_idx * len(WILLIAMS_ORDERS) : (cohort_idx + 1) * len(WILLIAMS_ORDERS)]
        c_pool = selected_adv[cohort_idx * 6 : (cohort_idx + 1) * 6] + selected_ben[cohort_idx * 6 : (cohort_idx + 1) * 6]
        rng.shuffle(c_pool)
        blocks = [c_pool[b * ITEMS_PER_ARM_BLOCK : (b + 1) * ITEMS_PER_ARM_BLOCK] for b in range(len(ARMS))]
        for order_idx, rev_id in enumerate(c_revs):
            order = WILLIAMS_ORDERS[order_idx]
            seq_num = 0
            for slot_idx, arm in enumerate(order):
                blk_idx = (ARMS.index(arm) - order_idx) % len(ARMS)
                block_items = list(blocks[blk_idx])
                rng.shuffle(block_items)
                for item in block_items:
                    seq_num += 1
                    assignments.append(
                        {
                            "trial_id": _blind_token(key, "stage1", rev_id, seq_num, item["item_id"]),
                            "stage2_id": _blind_token(key, "stage2", rev_id, seq_num, item["item_id"]),
                            "cohort": cohort_idx + 1,
                            "reviewer_id": rev_id,
                            "williams_order_index": order_idx + 1,
                            "sequence_in_session": seq_num,
                            "arm_block_index": slot_idx + 1,
                            "arm": arm,
                            "item_id": item["item_id"],
                            "deadline_seconds": PER_ITEM_DEADLINE_S,
                            "min_pause_seconds": MIN_PAUSE_S_BY_ARM.get(arm, 0),
                        }
                    )

    assignments.sort(key=lambda r: (r["reviewer_id"], r["sequence_in_session"]))
    return {
        "protocol_id": "MIR-HW-P1",
        "seed": seed,
        "cohorts": cohorts,
        "pool_size": len(selected_adv) + len(selected_ben),
        "reviewer_count": pilot_reviewers_n,
        "items_per_reviewer": ITEMS_PER_REVIEWER,
        "total_reviews": len(assignments),
        "williams_orders": [list(o) for o in WILLIAMS_ORDERS],
        "blinding_key_sha256": hashlib.sha256(key).hexdigest(),
        "assignments_sha256": _assignments_digest(assignments),
        "assignments": assignments,
    }


def evaluate_pilot(
    items: list[dict[str, Any]],
    schedule: dict[str, Any],
    stage1_records: list[dict[str, Any]],
    stage2_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Evaluate MIR-HW-P1 feasibility/timing pilot with explicit McNemar power disclosure & kill rules."""
    if not isinstance(schedule, dict) or schedule.get("protocol_id") != "MIR-HW-P1":
        raise ValueError("Expected a MIR-HW-P1 schedule")
    cohorts = schedule.get("cohorts")
    if cohorts not in (1, 2):
        raise ValueError("MIR-HW-P1 cohorts must be 1 or 2")
    rows = schedule.get("assignments")
    expected_reviews = cohorts * len(WILLIAMS_ORDERS) * ITEMS_PER_REVIEWER
    if not isinstance(rows, list) or len(rows) != expected_reviews:
        raise ValueError(f"Expected {expected_reviews} pilot assignments")
    if schedule.get("assignments_sha256") != _assignments_digest(rows):
        raise ValueError("Pilot assignments_sha256 mismatch")

    label_by_item = {it["item_id"]: it["label"] for it in items}
    sched_by_trial: dict[str, dict[str, Any]] = {}
    sched_by_stage2: dict[str, dict[str, Any]] = {}
    seen_item_arm: set[tuple[str, str]] = set()
    reviewer_counts: Counter[str] = Counter()
    arm_counts: Counter[str] = Counter()
    for cell in rows:
        tid = cell["trial_id"]
        s2_id = cell["stage2_id"]
        if tid in sched_by_trial:
            raise ValueError(f"Duplicate trial_id in pilot schedule: {tid}")
        if s2_id in sched_by_stage2:
            raise ValueError(f"Duplicate stage2_id in pilot schedule: {s2_id}")
        pair_key = (cell["item_id"], cell["arm"])
        if pair_key in seen_item_arm:
            raise ValueError(f"Duplicate (item_id, arm) pair in pilot schedule: {pair_key}")
        seen_item_arm.add(pair_key)
        reviewer_counts[cell["reviewer_id"]] += 1
        arm_counts[cell["arm"]] += 1
        sched_by_trial[tid] = cell
        sched_by_stage2[s2_id] = cell

    expected_reviewers = cohorts * len(WILLIAMS_ORDERS)
    expected_per_arm = cohorts * ITEMS_PER_REVIEWER
    if (
        len(reviewer_counts) != expected_reviewers
        or any(c != ITEMS_PER_REVIEWER for c in reviewer_counts.values())
        or any(arm_counts[a] != expected_per_arm for a in ARMS)
    ):
        raise ValueError("Pilot schedule does not match balanced cohort x 12 item design")

    s1_by_trial: dict[str, dict[str, Any]] = {}
    pause_violations = 0
    for raw in stage1_records:
        rec = _validate_stage1_record(raw)
        tid = rec["trial_id"]
        if tid in s1_by_trial or tid not in sched_by_trial:
            raise ValueError(f"Invalid or duplicate pilot Stage-1 trial_id: {tid}")
        cell = sched_by_trial[tid]
        if rec["reviewer_id"] != cell["reviewer_id"] or rec["item_id"] != cell["item_id"]:
            raise ValueError(f"Pilot Stage-1 trial {tid}: (reviewer_id, item_id) does not match schedule")
        if rec["elapsed_seconds"] < MIN_PAUSE_S_BY_ARM.get(cell["arm"], 0):
            pause_violations += 1
        s1_by_trial[tid] = rec
    if set(s1_by_trial) != set(sched_by_trial):
        raise ValueError("Pilot Stage-1 records do not cover the complete pilot schedule")

    s2_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage2_records:
        rec = _validate_stage2_record(raw)
        s2_id = rec["stage2_id"]
        if s2_id not in sched_by_stage2:
            raise ValueError(f"Stage-2 id {s2_id} not in pilot schedule")
        cell = sched_by_stage2[s2_id]
        if rec["item_id"] != cell["item_id"]:
            raise ValueError(f"Pilot Stage-2 {s2_id}: item_id {rec['item_id']!r} mismatches scheduled {cell['item_id']!r}")
        tid = cell["trial_id"]
        if tid in s2_by_trial:
            raise ValueError(f"Duplicate pilot Stage-2 trial_id: {tid}")
        s2_by_trial[tid] = rec
    if set(s2_by_trial) != set(sched_by_trial):
        raise ValueError("Pilot Stage-2 records do not cover the complete pilot schedule")

    m1_hits_w4 = 0
    n_w4 = 0
    elapsed_w4: list[Fraction] = []
    elapsed_w2: list[Fraction] = []
    for tid, cell in sched_by_trial.items():
        s1 = s1_by_trial[tid]
        arm = cell["arm"]
        if arm == W4:
            n_w4 += 1
            elapsed_w4.append(Fraction(s1["elapsed_seconds"], 1))
            tf = s1["time_to_first_decisive_check_s"]
            ts_ok = True
            if s1.get("started_at_s") is not None and s1.get("first_decisive_check_at_s") is not None:
                ts_delta = s1["first_decisive_check_at_s"] - s1["started_at_s"]
                ts_ok = 0 <= ts_delta <= PER_ITEM_DEADLINE_S
            if (
                s1["opened_decisive_artifact"]
                and isinstance(tf, int)
                and not isinstance(tf, bool)
                and 0 <= tf <= PER_ITEM_DEADLINE_S
                and tf <= s1["elapsed_seconds"]
                and ts_ok
            ):
                m1_hits_w4 += 1
        elif arm == W2:
            elapsed_w2.append(Fraction(s1["elapsed_seconds"], 1))

    med_w4 = exact_median(elapsed_w4)
    med_w2 = exact_median(elapsed_w2)
    burden_kill = med_w4 > Fraction(PER_ITEM_DEADLINE_S, 1)
    timing_kill = pause_violations > 0
    p_6_0 = exact_mcnemar_two_sided(6, 0)
    verdict = "KILL_PILOT_TIMING" if timing_kill else ("KILL_PILOT_BURDEN" if burden_kill else "FEASIBLE_CONTINUE_TO_MIR_HW_1")

    return {
        "protocol_id": "MIR-HW-P1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "cohorts": cohorts,
        "reviewers": cohorts * len(WILLIAMS_ORDERS),
        "total_reviews": expected_reviews,
        "items_per_arm": cohorts * 12,
        "w4_m1_on_time_exact": exact_str(Fraction(m1_hits_w4, n_w4)),
        "w4_median_elapsed_s": fmt_frac(med_w4),
        "w2_median_elapsed_s": fmt_frac(med_w2),
        "pause_violations": pause_violations,
        "power_disclosure": {
            "cohort_size_note": f"{cohorts * 12} items/arm ({cohorts * 6} adverse)",
            "min_all_or_nothing_6_0_mcnemar_p": fmt_frac(p_6_0, QUANT_6DP),
            "effect_at_6_0_of_24": "25 percentage points (6/24); insufficient as final efficacy proof — feasibility pilot only",
        },
        "kill_rules": {"timing_integrity_kill": timing_kill, "burden_deadline_kill": burden_kill},
        "pilot_verdict": verdict,
        "label_counts_scheduled": dict(Counter(label_by_item[r["item_id"]] for r in rows)),
    }


def _load_items(path: Path) -> list[dict[str, Any]]:
    raw_items = json.loads(path.read_text(encoding="utf-8"))
    return raw_items["items"] if isinstance(raw_items, dict) and "items" in raw_items else raw_items


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="MIR-HW-1 local CLI harness (zero-dependency stdlib).")
    sub = parser.add_subparsers(dest="command", required=True)

    p_gen = sub.add_parser("generate-assignments", help="Generate balanced 16x12=192 Williams-square schedule.")
    p_gen.add_argument("--items", required=True, type=Path, help="Path to 48-item pool JSON.")
    p_gen.add_argument("--seed", required=True, type=int, help="Pre-frozen integer randomization seed.")
    p_gen.add_argument(
        "--blinding-key-file",
        required=True,
        type=Path,
        help="Operator-held secret (>= 16 bytes) for HMAC-SHA256 trial tokens; never share with reviewers/adjudicator.",
    )
    p_gen.add_argument("--out", required=True, type=Path, help="Output JSON path for full (operator-only) schedule.")
    p_gen.add_argument("--blind-out", type=Path, default=None, help="Optional label-blind reviewer schedule JSON path.")
    p_gen.add_argument("--adjudicator-out", type=Path, default=None, help="Optional arm-blind Stage-2 worklist JSON path.")

    p_s1 = sub.add_parser("record-stage1", help="Append one blind Stage-1 trial record to JSONL.")
    p_s1.add_argument("--log", required=True, type=Path, help="Path to Stage-1 JSONL log.")
    p_s1.add_argument("--json", required=True, dest="payload", help="JSON object string for Stage-1 record.")

    p_s2 = sub.add_parser("record-stage2", help="Append one arm-blind Stage-2 adjudicator record to JSONL.")
    p_s2.add_argument("--log", required=True, type=Path, help="Path to Stage-2 JSONL log.")
    p_s2.add_argument("--json", required=True, dest="payload", help="JSON object string for Stage-2 record.")

    p_eval = sub.add_parser("evaluate", help="Evaluate completed 192-review study and emit GO/WITHDRAW/INCONCLUSIVE.")
    p_eval.add_argument("--items", required=True, type=Path, help="Path to 48-item pool JSON with labels.")
    p_eval.add_argument("--schedule", required=True, type=Path, help="Path to the generated full schedule JSON.")
    p_eval.add_argument("--stage1", required=True, type=Path, help="Path to Stage-1 JSONL log.")
    p_eval.add_argument("--stage2", required=True, type=Path, help="Path to Stage-2 JSONL log.")
    p_eval.add_argument("--out", type=Path, default=None, help="Optional output JSON report path.")

    args = parser.parse_args(argv)

    if args.command == "generate-assignments":
        items = _load_items(args.items)
        key = args.blinding_key_file.read_bytes().strip()
        sched = generate_assignments(items, seed=args.seed, blinding_key=key)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(sched, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        for path, field in ((args.blind_out, "blind_reviewer_schedule"), (args.adjudicator_out, "blind_adjudicator_schedule")):
            if path is not None:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(json.dumps(sched[field], indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Generated {sched['total_reviews']} balanced assignments (sha256={sched['assignments_sha256'][:16]}...)")
        return 0

    if args.command == "record-stage1":
        rec = append_stage1_record(args.log, json.loads(args.payload))
        print(f"Recorded Stage-1 trial {rec['trial_id']} ({rec['decision']})")
        return 0

    if args.command == "record-stage2":
        rec = append_stage2_record(args.log, json.loads(args.payload))
        print(f"Recorded arm-blind Stage-2 trial {rec['stage2_id']} (downstream_error={rec['downstream_error']})")
        return 0

    if args.command == "evaluate":
        items = _load_items(args.items)
        schedule = json.loads(args.schedule.read_text(encoding="utf-8"))
        s1 = _load_jsonl(args.stage1)
        s2 = _load_jsonl(args.stage2)
        report = evaluate_study(items, schedule, s1, s2)
        rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(rendered, encoding="utf-8")
        print(rendered, end="")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
