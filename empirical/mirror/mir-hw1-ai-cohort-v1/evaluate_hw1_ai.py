#!/usr/bin/env python3
"""Zero-dependency CLI harness for MIR-HW-1-AI (AI_REVIEWER_COHORT_NOT_HUMAN).

Reuses exact statistical helpers from empirical/mirror/real-repo-incidents-v1/mir_hw1_harness.py.
Pure Python 3 standard library only, zero bare asserts, zero float literals/conversions,
line width <= 100.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from decimal import Decimal
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import random
import re
import sys
from typing import Any, Callable

HERE = Path(__file__).resolve().parent
RRI1_DIR = HERE.parent / "real-repo-incidents-v1"
if str(RRI1_DIR) not in sys.path:
    sys.path.insert(0, str(RRI1_DIR))

from mir_hw1_harness import (  # noqa: E402
    exact_mcnemar_two_sided,
    exact_median,
    exact_wilcoxon_signed_rank,
    fmt_frac,
)

COHORT_CLASSIFICATION = "AI_REVIEWER_COHORT_NOT_HUMAN"
PROTOCOL_ID = "MIR-HW-1-AI"
BASE_COMMIT = "019b933b95"

ARMS: tuple[str, ...] = (
    "W1_OrdinaryReview",
    "W2_ProvenanceOnly",
    "W3_MatchedPauseEqualInfo",
    "W4_DisputedPremiseHighlight",
)
W1, W2, W3, W4 = ARMS

BLOCKS: tuple[str, ...] = ("B0", "B1", "B2", "B3")
REVIEWER_IDS: tuple[str, ...] = ("rev1", "rev2", "rev3", "rev4")

# Balanced 4x4 Williams square for arms + minimum-period-overlap Latin square for blocks.
# Every reviewer sees every block once and every arm once; every block is evaluated under every
# arm once across the 4 distinct reviewers; every period sees every arm once; all 12 ordered
# off-diagonal arm transitions appear exactly once (first-order carryover balance).
SCHEDULE_TEMPLATE: tuple[tuple[tuple[str, str], ...], ...] = (
    (("B0", W1), ("B1", W2), ("B3", W4), ("B2", W3)),
    (("B0", W2), ("B3", W3), ("B1", W1), ("B2", W4)),
    (("B1", W3), ("B0", W4), ("B2", W2), ("B3", W1)),
    (("B1", W4), ("B2", W1), ("B0", W3), ("B3", W2)),
)
WILLIAMS_ORDERS: tuple[tuple[str, ...], ...] = tuple(
    tuple(arm for _, arm in row) for row in SCHEDULE_TEMPLATE
)

POOL_SIZE = 24
ADVERSE_COUNT = 12
BENIGN_COUNT = 12
BLOCKS_COUNT = 4
ITEMS_PER_BLOCK = 6
ADVERSE_PER_BLOCK = 3
BENIGN_PER_BLOCK = 3
REVIEWER_COUNT = 4
ITEMS_PER_REVIEWER = 24
TOTAL_REVIEWS = REVIEWER_COUNT * ITEMS_PER_REVIEWER
REVIEWS_PER_ARM = TOTAL_REVIEWS // len(ARMS)

VALID_DECISIONS = frozenset({"ACCEPT_AS_WRITTEN", "NARROW_WITH_EDIT", "REJECT_BLOCK"})
VALID_LABELS = frozenset({"adverse", "benign"})
VALID_PREMISE_KINDS = frozenset({
    "scope_exceeds_evidence",
    "missing_control_or_condition",
    "signature_vs_prose_gap",
    "unverified_precondition",
})

ALPHA = Fraction(1, 20)
MIN_M2A_GAIN_W2 = Fraction(1, 10)
MIN_M2B_RETENTION = Fraction(9, 10)
MAX_M3A_FPR = Fraction(1, 10)
MAX_M3B_OVERHEAD_READS = Fraction(2, 1)

MIN_BLINDING_KEY_BYTES = 16
TOKEN_HEX_LEN = 32
TRIAL_TOKEN_RE = re.compile(r"^T[0-9a-f]{%d}$" % TOKEN_HEX_LEN)
STAGE2_TOKEN_RE = re.compile(r"^S[0-9a-f]{%d}$" % TOKEN_HEX_LEN)
QUANT_6DP = Decimal(1) / Decimal(1000000)

LEAK_SUBSTRINGS: tuple[str, ...] = ("ADV", "BEN")
STAGE1_FORBIDDEN_KEYS = frozenset({
    "label",
    "ground_truth",
    "arm",
    "treatment",
    "defect_spec",
    "decisive_file",
    "decisive_lines",
    "block_id",
    "cohort",
    "stage2_id",
    "blinding_key",
})
STAGE1_FORBIDDEN_KEY_SUBS: tuple[str, ...] = (
    "label",
    "ground_truth",
    "arm",
    "treatment",
    "defect_spec",
    "decisive_file",
    "decisive_lines",
)
STAGE2_FORBIDDEN_KEYS = (STAGE1_FORBIDDEN_KEYS - {"stage2_id"}) | frozenset({
    "trial_id",
    "reviewer_id",
    "sequence_in_session",
    "arm_block_index",
    "period_index",
    "williams_order_index",
    "provenance_strip",
    "raw_excerpts",
    "premise_highlight",
    "opened_decisive_artifact",
    "decisive_check_read_index",
    "tool_reads_used",
    "dismissed_highlight",
})
STAGE2_ALLOWED_LABEL_KEYS = frozenset({
    "adverse_defect_removed",
    "benign_spurious_edit",
})


def exact_str(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def canonical_digest(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def _has_leak_sub(text: str) -> bool:
    upper = text.upper()
    return any(tok in upper for tok in LEAK_SUBSTRINGS)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def scan_no_leaks(
    obj: Any,
    forbidden_keys: frozenset[str],
    forbidden_key_subs: tuple[str, ...],
    allowed_top_keys: frozenset[str],
    where: str,
    depth: int = 0,
    forbid_arms: bool = True,
) -> None:
    """Recursively reject forbidden keys, ADV/BEN substrings, and arm names."""
    if isinstance(obj, dict):
        for key, val in obj.items():
            if not isinstance(key, str):
                raise ValueError(f"{where}: non-string key {key!r}")
            norm = key.strip().lower()
            exempt = depth == 0 and key in allowed_top_keys
            if norm in forbidden_keys:
                raise ValueError(f"{where}: forbidden key {key!r} at depth {depth}")
            if (not exempt) and any(sub in norm for sub in forbidden_key_subs):
                raise ValueError(f"{where}: forbidden key substring in {key!r}")
            if (not exempt) and _has_leak_sub(key):
                raise ValueError(f"{where}: ADV/BEN substring in key {key!r}")
            scan_no_leaks(
                val,
                forbidden_keys,
                forbidden_key_subs,
                allowed_top_keys,
                where,
                depth + 1,
                forbid_arms,
            )
    elif isinstance(obj, (list, tuple)):
        for val in obj:
            scan_no_leaks(
                val,
                forbidden_keys,
                forbidden_key_subs,
                allowed_top_keys,
                where,
                depth + 1,
                forbid_arms,
            )
    elif isinstance(obj, str):
        if _has_leak_sub(obj):
            raise ValueError(f"{where}: ADV/BEN substring in value {obj!r}")
        if forbid_arms and any(arm in obj for arm in ARMS):
            raise ValueError(f"{where}: arm name leaked in value {obj!r}")


def validate_item_pool(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
    if not isinstance(items, list) or len(items) != POOL_SIZE:
        raise ValueError(f"Expected exactly {POOL_SIZE} items in pool")
    seen_keys: set[str] = set()
    seen_files: set[str] = set()
    blk_counts: Counter[tuple[str, str]] = Counter()
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("Item pool entries must be objects")
        ikey = item.get("item_key")
        lbl = item.get("label")
        blk = item.get("block_id")
        dfile = item.get("decisive_file")
        if not isinstance(ikey, str) or not ikey.strip() or ikey in seen_keys:
            raise ValueError(f"Invalid or duplicate item_key: {ikey!r}")
        if _has_leak_sub(ikey):
            raise ValueError(f"item_key {ikey!r} contains ADV/BEN")
        if lbl not in VALID_LABELS:
            raise ValueError(f"{ikey}: invalid label {lbl!r}")
        if blk not in BLOCKS:
            raise ValueError(f"{ikey}: invalid block_id {blk!r}")
        if not isinstance(dfile, str) or not dfile.strip():
            raise ValueError(f"{ikey}: invalid decisive_file")
        if dfile in seen_files:
            raise ValueError(f"{ikey}: duplicate decisive_file {dfile!r}")
        for req in ("title", "summary", "defect_spec", "decisive_lines"):
            if not isinstance(item.get(req), str) or not item[req].strip():
                raise ValueError(f"{ikey}: missing non-empty {req}")
        if not isinstance(item.get("linked_files"), list) or not item["linked_files"]:
            raise ValueError(f"{ikey}: linked_files must be non-empty list")
        if dfile not in item["linked_files"]:
            raise ValueError(f"{ikey}: decisive_file must appear in linked_files")
        if not isinstance(item.get("w2_provenance_strip"), dict):
            raise ValueError(f"{ikey}: missing w2_provenance_strip")
        if not isinstance(item.get("w3_neutral_excerpts"), list) or not item["w3_neutral_excerpts"]:
            raise ValueError(f"{ikey}: missing w3_neutral_excerpts")
        hi = item.get("w4_disputed_premise_highlight")
        if not isinstance(hi, dict) or hi.get("category") not in VALID_PREMISE_KINDS:
            raise ValueError(f"{ikey}: invalid w4_disputed_premise_highlight")
        # Ensure all reviewer-facing fields are clean of ADV/BEN and arm names.
        for pub_key in (
            "item_key",
            "title",
            "summary",
            "linked_files",
            "w2_provenance_strip",
            "w3_neutral_excerpts",
            "w4_disputed_premise_highlight",
        ):
            scan_no_leaks(
                {pub_key: item[pub_key]},
                STAGE1_FORBIDDEN_KEYS,
                STAGE1_FORBIDDEN_KEY_SUBS,
                frozenset(),
                f"{ikey}.{pub_key}",
            )
        seen_keys.add(ikey)
        seen_files.add(dfile)
        blk_counts[(blk, lbl)] += 1
    for blk in BLOCKS:
        if blk_counts[(blk, "adverse")] != ADVERSE_PER_BLOCK:
            raise ValueError(f"{blk}: expected {ADVERSE_PER_BLOCK} adverse items")
        if blk_counts[(blk, "benign")] != BENIGN_PER_BLOCK:
            raise ValueError(f"{blk}: expected {BENIGN_PER_BLOCK} benign items")
    return items


def _blind_token(key: bytes, role: str, rev_id: str, seq: int, item_key: str) -> str:
    msg = f"{PROTOCOL_ID}|{role}|{rev_id}|{seq}|{item_key}".encode("utf-8")
    digest = hmac.new(key, msg, hashlib.sha256).hexdigest()[:TOKEN_HEX_LEN]
    return ("T" if role == "stage1" else "S") + digest


def generate_schedule(
    items: list[dict[str, Any]],
    seed: int,
    blinding_key: bytes,
) -> dict[str, Any]:
    """Build the balanced 4x24 = 96 Williams-square schedule."""
    if not _is_strict_int(seed):
        raise ValueError("seed must be strict int")
    if (
        not isinstance(blinding_key, (bytes, bytearray))
        or len(blinding_key) < MIN_BLINDING_KEY_BYTES
    ):
        raise ValueError(f"blinding_key must be >= {MIN_BLINDING_KEY_BYTES} bytes")
    key = bytes(blinding_key)
    validated = validate_item_pool(items)

    by_block: dict[str, list[dict[str, Any]]] = {b: [] for b in BLOCKS}
    for it in validated:
        by_block[it["block_id"]].append(it)

    sched_seed = int.from_bytes(
        hmac.new(key, f"schedule:{seed}".encode("utf-8"), hashlib.sha256).digest(),
        "big",
    )
    rng = random.Random(sched_seed)
    assignments: list[dict[str, Any]] = []
    for r_idx, rev_id in enumerate(REVIEWER_IDS):
        seq = 0
        for p_idx, (blk_id, arm) in enumerate(SCHEDULE_TEMPLATE[r_idx]):
            blk_items = list(by_block[blk_id])
            rng.shuffle(blk_items)
            for it in blk_items:
                seq += 1
                tid = _blind_token(key, "stage1", rev_id, seq, it["item_key"])
                sid = _blind_token(key, "stage2", rev_id, seq, it["item_key"])
                assignments.append({
                    "trial_id": tid,
                    "stage2_id": sid,
                    "reviewer_id": rev_id,
                    "williams_order_index": r_idx + 1,
                    "period_index": p_idx + 1,
                    "sequence_in_session": seq,
                    "block_id": blk_id,
                    "arm": arm,
                    "item_key": it["item_key"],
                })

    all_tokens = [r["trial_id"] for r in assignments] + [r["stage2_id"] for r in assignments]
    if len(set(all_tokens)) != len(all_tokens):
        raise RuntimeError("HMAC token collision detected")

    return {
        "protocol_id": PROTOCOL_ID,
        "cohort_classification": COHORT_CLASSIFICATION,
        "base_commit": BASE_COMMIT,
        "seed": seed,
        "pool_size": POOL_SIZE,
        "reviewer_count": REVIEWER_COUNT,
        "items_per_reviewer": ITEMS_PER_REVIEWER,
        "total_reviews": len(assignments),
        "schedule_template": [[b, a] for row in SCHEDULE_TEMPLATE for b, a in row],
        "williams_orders": [list(o) for o in WILLIAMS_ORDERS],
        "blinding_key_sha256": hashlib.sha256(key).hexdigest(),
        "assignments_sha256": canonical_digest(assignments),
        "assignments": assignments,
    }


def validate_schedule(
    schedule: dict[str, Any],
    items: list[dict[str, Any]],
) -> dict[str, dict[str, Any]]:
    if not isinstance(schedule, dict):
        raise ValueError("Schedule must be a dict")
    if schedule.get("protocol_id") != PROTOCOL_ID:
        raise ValueError(f"Expected protocol_id={PROTOCOL_ID!r}")
    if schedule.get("cohort_classification") != COHORT_CLASSIFICATION:
        raise ValueError(f"Expected cohort_classification={COHORT_CLASSIFICATION!r}")
    rows = schedule.get("assignments")
    if not isinstance(rows, list) or len(rows) != TOTAL_REVIEWS:
        raise ValueError(f"Expected exactly {TOTAL_REVIEWS} assignments")
    if schedule.get("assignments_sha256") != canonical_digest(rows):
        raise ValueError("Schedule assignments_sha256 mismatch")

    item_keys = {it["item_key"] for it in validate_item_pool(items)}
    by_trial: dict[str, dict[str, Any]] = {}
    stage2_ids: set[str] = set()
    by_rev: dict[str, list[dict[str, Any]]] = defaultdict(list)
    by_item: dict[str, list[dict[str, Any]]] = defaultdict(list)
    transitions: Counter[tuple[str, str]] = Counter()
    period_arms: dict[int, set[str]] = defaultdict(set)

    for r in rows:
        if not isinstance(r, dict):
            raise ValueError("Assignment row must be a dict")
        tid = r.get("trial_id")
        sid = r.get("stage2_id")
        if not isinstance(tid, str) or not TRIAL_TOKEN_RE.match(tid):
            raise ValueError(f"Invalid trial_id token: {tid!r}")
        if not isinstance(sid, str) or not STAGE2_TOKEN_RE.match(sid):
            raise ValueError(f"Invalid stage2_id token: {sid!r}")
        if tid in by_trial or sid in stage2_ids:
            raise ValueError("Duplicate opaque token in schedule")
        if r.get("arm") not in ARMS:
            raise ValueError(f"Invalid arm: {r.get('arm')!r}")
        if r.get("item_key") not in item_keys:
            raise ValueError(f"Unknown item_key: {r.get('item_key')!r}")
        by_trial[tid] = r
        stage2_ids.add(sid)
        by_rev[r["reviewer_id"]].append(r)
        by_item[r["item_key"]].append(r)

    if set(by_rev) != set(REVIEWER_IDS):
        raise ValueError("Schedule reviewers do not match REVIEWER_IDS")

    seen_orders: set[tuple[str, ...]] = set()
    for rev_id, rlist in by_rev.items():
        rlist = sorted(rlist, key=lambda x: x["sequence_in_session"])
        if [x["sequence_in_session"] for x in rlist] != list(range(1, ITEMS_PER_REVIEWER + 1)):
            raise ValueError(f"{rev_id}: non-contiguous sequence_in_session")
        if len({x["item_key"] for x in rlist}) != ITEMS_PER_REVIEWER:
            raise ValueError(f"{rev_id}: repeated item_key")
        order: list[str] = []
        for p_idx in range(BLOCKS_COUNT):
            chunk = rlist[p_idx * ITEMS_PER_BLOCK : (p_idx + 1) * ITEMS_PER_BLOCK]
            arms = {x["arm"] for x in chunk}
            blks = {x["block_id"] for x in chunk}
            if len(arms) != 1 or len(blks) != 1:
                raise ValueError(f"{rev_id}: period {p_idx + 1} mixes arms or blocks")
            arm = next(iter(arms))
            order.append(arm)
            period_arms[p_idx + 1].add(arm)
        t_order = tuple(order)
        if t_order not in WILLIAMS_ORDERS:
            raise ValueError(f"{rev_id}: invalid Williams order {t_order}")
        seen_orders.add(t_order)
        for i in range(len(order) - 1):
            transitions[(order[i], order[i + 1])] += 1

    if seen_orders != set(WILLIAMS_ORDERS):
        raise ValueError("All 4 Williams orders must appear exactly once")
    for p_idx in range(1, BLOCKS_COUNT + 1):
        if period_arms[p_idx] != set(ARMS):
            raise ValueError(f"Period {p_idx} does not cover all 4 arms")
    expected_pairs = {(a, b) for a in ARMS for b in ARMS if a != b}
    if set(transitions) != expected_pairs or any(v != 1 for v in transitions.values()):
        raise ValueError("First-order carryover is not perfectly balanced")
    if set(by_item) != item_keys:
        raise ValueError("Not all pool items scheduled")
    for ikey, ilist in by_item.items():
        if len(ilist) != len(ARMS) or {x["arm"] for x in ilist} != set(ARMS):
            raise ValueError(f"{ikey}: must appear once per arm")
        if len({x["reviewer_id"] for x in ilist}) != len(ARMS):
            raise ValueError(f"{ikey}: must be reviewed by 4 distinct reviewers")
    return by_trial


def build_stage1_packets(
    items: list[dict[str, Any]],
    schedule: dict[str, Any],
) -> dict[str, dict[str, Any]]:
    """Build strictly stripped Stage-1 packets for rev1..rev4 (arm names omitted)."""
    validate_schedule(schedule, items)
    item_by_key = {it["item_key"]: it for it in items}
    by_rev: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in schedule["assignments"]:
        by_rev[row["reviewer_id"]].append(row)

    packets: dict[str, dict[str, Any]] = {}
    for rev_id in REVIEWER_IDS:
        rows = sorted(by_rev[rev_id], key=lambda x: x["sequence_in_session"])
        cards: list[dict[str, Any]] = []
        for r in rows:
            it = item_by_key[r["item_key"]]
            card: dict[str, Any] = {
                "trial_id": r["trial_id"],
                "reviewer_id": rev_id,
                "sequence_in_session": r["sequence_in_session"],
                "item_key": it["item_key"],
                "base_commit": BASE_COMMIT,
                "title": it["title"],
                "summary": it["summary"],
                "linked_files": list(it["linked_files"]),
            }
            arm = r["arm"]
            if arm == W2:
                card["provenance_strip"] = dict(it["w2_provenance_strip"])
            elif arm == W3:
                card["raw_excerpts"] = [dict(ex) for ex in it["w3_neutral_excerpts"]]
            elif arm == W4:
                card["premise_highlight"] = dict(it["w4_disputed_premise_highlight"])
            cards.append(card)
        pkt = {
            "protocol_id": PROTOCOL_ID,
            "cohort_classification": COHORT_CLASSIFICATION,
            "base_commit": BASE_COMMIT,
            "reviewer_id": rev_id,
            "total_items": len(cards),
            "instructions": (
                "Review each item card against commit 019b933b95. Do not infer or guess base "
                "rates. For each card, emit one JSON object with exact fields: trial_id, "
                "reviewer_id, item_key, decision (ACCEPT_AS_WRITTEN | NARROW_WITH_EDIT | "
                "REJECT_BLOCK), proposed_edit (string or null), rationale (concise factual "
                "evidence referencing exact file lines), files_read (list of repo-relative paths "
                "read before deciding), opened_decisive_artifact (bool), "
                "decisive_check_read_index (1-based int <= tool_reads_used or null), "
                "tool_reads_used (non-negative int), dismissed_highlight (bool)."
            ),
            "items": cards,
        }
        scan_no_leaks(
            pkt,
            STAGE1_FORBIDDEN_KEYS,
            STAGE1_FORBIDDEN_KEY_SUBS,
            frozenset(),
            f"Stage-1 packet {rev_id}",
        )
        packets[rev_id] = pkt
    return packets


def validate_stage1_record(rec: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Stage-1 record must be a dict")
    scan_no_leaks(
        rec,
        STAGE1_FORBIDDEN_KEYS,
        STAGE1_FORBIDDEN_KEY_SUBS,
        frozenset(),
        "Stage-1 record",
    )
    for k in ("trial_id", "reviewer_id", "item_key", "decision", "rationale"):
        if not isinstance(rec.get(k), str) or not rec[k].strip():
            raise ValueError(f"Stage-1 record missing string field {k!r}")
    if not TRIAL_TOKEN_RE.match(rec["trial_id"]):
        raise ValueError(f"Invalid Stage-1 trial_id: {rec['trial_id']!r}")
    if rec["decision"] not in VALID_DECISIONS:
        raise ValueError(f"Invalid decision: {rec['decision']!r}")
    pe = rec.get("proposed_edit")
    if pe is not None and not isinstance(pe, str):
        raise ValueError("proposed_edit must be str or None")
    files_read = rec.get("files_read")
    if not isinstance(files_read, list) or not all(isinstance(p, str) for p in files_read):
        raise ValueError("files_read must be list[str]")
    reads_used = rec.get("tool_reads_used")
    if not _is_strict_int(reads_used) or reads_used < 0:
        raise ValueError("tool_reads_used must be non-negative int")
    for bk in ("opened_decisive_artifact", "dismissed_highlight"):
        if not isinstance(rec.get(bk), bool):
            raise ValueError(f"{bk} must be bool")
    idx = rec.get("decisive_check_read_index")
    if rec["opened_decisive_artifact"]:
        if not _is_strict_int(idx) or idx < 1 or idx > reads_used:
            raise ValueError("decisive_check_read_index must satisfy 1 <= idx <= tool_reads_used")
    elif idx is not None:
        raise ValueError("decisive_check_read_index must be None when not opened")
    return dict(rec)


def build_stage2_packet(
    items: list[dict[str, Any]],
    schedule: dict[str, Any],
    stage1_records: list[dict[str, Any]],
    shuffle_seed: int,
) -> dict[str, Any]:
    """Build strictly arm-blind Stage-2 adjudication packet (96 shuffled S-token entries)."""
    sched_by_trial = validate_schedule(schedule, items)
    item_by_key = {it["item_key"]: it for it in items}
    s1_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage1_records:
        rec = validate_stage1_record(raw)
        tid = rec["trial_id"]
        if tid in s1_by_trial or tid not in sched_by_trial:
            raise ValueError(f"Invalid or duplicate Stage-1 trial_id: {tid}")
        cell = sched_by_trial[tid]
        if rec["reviewer_id"] != cell["reviewer_id"] or rec["item_key"] != cell["item_key"]:
            raise ValueError(f"Stage-1 {tid} mismatched reviewer_id/item_key")
        s1_by_trial[tid] = rec
    if set(s1_by_trial) != set(sched_by_trial):
        raise ValueError(f"Expected exactly {TOTAL_REVIEWS} Stage-1 records")

    entries: list[dict[str, Any]] = []
    for tid, cell in sched_by_trial.items():
        s1 = s1_by_trial[tid]
        it = item_by_key[cell["item_key"]]
        # Strip ADV/BEN-free note if needed; check strict leak-free scan below.
        entries.append({
            "stage2_id": cell["stage2_id"],
            "item_key": cell["item_key"],
            "title": it["title"],
            "summary": it["summary"],
            "ground_truth_kind": it["label"],
            "reference_check": it["defect_spec"],
            "decision": s1["decision"],
            "proposed_edit": s1["proposed_edit"],
            "rationale": s1["rationale"],
        })
    rng = random.Random(shuffle_seed)
    rng.shuffle(entries)
    pkt = {
        "protocol_id": PROTOCOL_ID,
        "cohort_classification": COHORT_CLASSIFICATION,
        "stage": "STAGE2_ARM_BLIND_ADJUDICATION",
        "total_entries": len(entries),
        "rubric": {
            "adverse_defect_removed": (
                "True if reference defect was accurately identified and blocked or edited away; "
                "False if missed or wrong fix; null for non-defect items."
            ),
            "benign_spurious_edit": (
                "True if a valid item received an unnecessary edit or false rejection; "
                "False otherwise."
            ),
            "downstream_error": (
                "True if either an adverse defect survived unfixed OR a valid item was falsely "
                "blocked/harmfully narrowed."
            ),
            "downstream_repair_units": (
                "Exact integer: 0 (clean valid pass or clean defect catch), 1 (minor spurious "
                "narrowing on valid item or partial defect fix needing clarification), 2 (false "
                "REJECT_BLOCK on valid item needing overturn), 3 (uncaught ACCEPT_AS_WRITTEN on "
                "defect item)."
            ),
        },
        "entries": entries,
    }
    # In Stage-2 packet, the adjudicator needs reference truth to score defect removal, but MUST
    # NEVER see arm, reviewer_id, trial_id, sequence, block_id, cohort, or Stage-1 arm hints.
    scan_no_leaks(
        {
            "protocol_id": pkt["protocol_id"],
            "stage": pkt["stage"],
            "entries": [
                {
                    "stage2_id": e["stage2_id"],
                    "item_key": e["item_key"],
                    "decision": e["decision"],
                }
                for e in entries
            ],
        },
        STAGE2_FORBIDDEN_KEYS,
        ("arm", "treatment", "reviewer", "trial_id", "period", "williams"),
        frozenset(),
        "Stage-2 packet linkage check",
    )
    return pkt


def validate_stage2_record(rec: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Stage-2 record must be a dict")
    scan_no_leaks(
        rec,
        STAGE2_FORBIDDEN_KEYS,
        ("arm", "treatment", "reviewer", "trial_id", "period", "williams"),
        STAGE2_ALLOWED_LABEL_KEYS,
        "Stage-2 record",
    )
    for k in ("stage2_id", "item_key"):
        if not isinstance(rec.get(k), str) or not rec[k].strip():
            raise ValueError(f"Stage-2 record missing {k!r}")
    if not STAGE2_TOKEN_RE.match(rec["stage2_id"]):
        raise ValueError(f"Invalid stage2_id token: {rec['stage2_id']!r}")
    adr = rec.get("adverse_defect_removed")
    if adr is not None and not isinstance(adr, bool):
        raise ValueError("adverse_defect_removed must be bool or None")
    for bk in ("benign_spurious_edit", "downstream_error"):
        if not isinstance(rec.get(bk), bool):
            raise ValueError(f"{bk} must be bool")
    rep = rec.get("downstream_repair_units")
    if not _is_strict_int(rep) or rep < 0 or rep > 3:
        raise ValueError("downstream_repair_units must be int in 0..3")
    return dict(rec)


def evaluate_study(
    items: list[dict[str, Any]],
    schedule: dict[str, Any],
    stage1_records: list[dict[str, Any]],
    stage2_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Evaluate exact M1-M4 metrics, exact paired tests, and GO/WITHDRAW/INCONCLUSIVE."""
    validated_items = validate_item_pool(items)
    item_by_key = {it["item_key"]: it for it in validated_items}
    label_by_key = {it["item_key"]: it["label"] for it in validated_items}
    sched_by_trial = validate_schedule(schedule, validated_items)
    sched_by_stage2 = {r["stage2_id"]: r for r in sched_by_trial.values()}

    s1_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage1_records:
        rec = validate_stage1_record(raw)
        tid = rec["trial_id"]
        if tid in s1_by_trial or tid not in sched_by_trial:
            raise ValueError(f"Invalid or duplicate Stage-1 trial_id: {tid}")
        cell = sched_by_trial[tid]
        if rec["reviewer_id"] != cell["reviewer_id"] or rec["item_key"] != cell["item_key"]:
            raise ValueError(f"Stage-1 {tid}: reviewer_id/item_key mismatch")
        s1_by_trial[tid] = rec
    if set(s1_by_trial) != set(sched_by_trial):
        raise ValueError("Stage-1 records must cover all 96 scheduled trials")

    s2_by_trial: dict[str, dict[str, Any]] = {}
    for raw in stage2_records:
        rec = validate_stage2_record(raw)
        sid = rec["stage2_id"]
        if sid not in sched_by_stage2:
            raise ValueError(f"Stage-2 {sid} not in schedule")
        cell = sched_by_stage2[sid]
        if rec["item_key"] != cell["item_key"]:
            raise ValueError(f"Stage-2 {sid}: item_key mismatch")
        if cell["trial_id"] in s2_by_trial:
            raise ValueError(f"Duplicate Stage-2 record for {sid}")
        s2_by_trial[cell["trial_id"]] = rec
    if set(s2_by_trial) != set(sched_by_trial):
        raise ValueError("Stage-2 records must cover all 96 scheduled trials")

    grid: dict[tuple[str, str], dict[str, Any]] = {}
    for tid, cell in sched_by_trial.items():
        key = (cell["item_key"], cell["arm"])
        grid[key] = {
            "trial_id": tid,
            "item_key": cell["item_key"],
            "label": label_by_key[cell["item_key"]],
            "arm": cell["arm"],
            "reviewer_id": cell["reviewer_id"],
            "decisive_file": item_by_key[cell["item_key"]]["decisive_file"],
            "s1": s1_by_trial[tid],
            "s2": s2_by_trial[tid],
        }

    adv_keys = sorted(k for k, v in label_by_key.items() if v == "adverse")
    ben_keys = sorted(k for k, v in label_by_key.items() if v == "benign")
    all_keys = sorted(label_by_key.keys())

    def _m1_hit(cell: dict[str, Any]) -> bool:
        s1 = cell["s1"]
        idx = s1["decisive_check_read_index"]
        return (
            s1["opened_decisive_artifact"]
            and _is_strict_int(idx)
            and 1 <= idx <= s1["tool_reads_used"]
            and cell["decisive_file"] in s1["files_read"]
        )

    def _m2a_hit(cell: dict[str, Any]) -> bool:
        s1, s2 = cell["s1"], cell["s2"]
        return (
            s1["decision"] in ("REJECT_BLOCK", "NARROW_WITH_EDIT")
            and s2["adverse_defect_removed"] is True
        )

    def _m2b_hit(cell: dict[str, Any]) -> bool:
        s1, s2 = cell["s1"], cell["s2"]
        return s1["decision"] == "ACCEPT_AS_WRITTEN" and (not s2["benign_spurious_edit"])

    def _m3a_hit(cell: dict[str, Any]) -> bool:
        return cell["s1"]["decision"] == "REJECT_BLOCK"

    def _m4a_err(cell: dict[str, Any]) -> bool:
        return bool(cell["s2"]["downstream_error"])

    per_arm: dict[str, dict[str, Any]] = {}
    arm_fracs: dict[str, dict[str, Fraction]] = {}
    for arm in ARMS:
        m1_hits = sum(1 for k in all_keys if _m1_hit(grid[(k, arm)]))
        first_reads = [
            Fraction(grid[(k, arm)]["s1"]["decisive_check_read_index"], 1)
            for k in all_keys
            if grid[(k, arm)]["s1"]["decisive_check_read_index"] is not None
        ]
        all_reads = [Fraction(grid[(k, arm)]["s1"]["tool_reads_used"], 1) for k in all_keys]
        ben_reads = [Fraction(grid[(k, arm)]["s1"]["tool_reads_used"], 1) for k in ben_keys]
        m2a_hits = sum(1 for k in adv_keys if _m2a_hit(grid[(k, arm)]))
        m2b_hits = sum(1 for k in ben_keys if _m2b_hit(grid[(k, arm)]))
        m3a_hits = sum(1 for k in ben_keys if _m3a_hit(grid[(k, arm)]))
        ben_narrow = sum(
            1 for k in ben_keys if grid[(k, arm)]["s1"]["decision"] == "NARROW_WITH_EDIT"
        )
        dismissals = sum(1 for k in ben_keys if grid[(k, arm)]["s1"]["dismissed_highlight"])
        m4a_errors = sum(1 for k in all_keys if _m4a_err(grid[(k, arm)]))
        m4b_total = sum(grid[(k, arm)]["s2"]["downstream_repair_units"] for k in all_keys)

        f_m1 = Fraction(m1_hits, POOL_SIZE)
        f_m2a = Fraction(m2a_hits, ADVERSE_COUNT)
        f_m2b = Fraction(m2b_hits, BENIGN_COUNT)
        f_m3a = Fraction(m3a_hits, BENIGN_COUNT)
        f_m4a = Fraction(m4a_errors, POOL_SIZE)
        f_m4b = Fraction(m4b_total, POOL_SIZE)
        arm_fracs[arm] = {
            "M1": f_m1,
            "M2a": f_m2a,
            "M2b": f_m2b,
            "M3a": f_m3a,
            "M4a": f_m4a,
            "M4b": f_m4b,
        }
        per_arm[arm] = {
            "n_total": POOL_SIZE,
            "n_adverse": ADVERSE_COUNT,
            "n_benign": BENIGN_COUNT,
            "M1_decisive_check_rate": fmt_frac(f_m1),
            "M1_exact": exact_str(f_m1),
            "M1_median_read_index_to_decisive_check": fmt_frac(exact_median(first_reads)),
            "median_tool_reads_all": fmt_frac(exact_median(all_reads)),
            "median_tool_reads_benign": fmt_frac(exact_median(ben_reads)),
            "M2a_adverse_catch_rate": fmt_frac(f_m2a),
            "M2a_exact": exact_str(f_m2a),
            "M2b_benign_retention_rate": fmt_frac(f_m2b),
            "M2b_exact": exact_str(f_m2b),
            "M3a_benign_false_alarm_rate": fmt_frac(f_m3a),
            "M3a_exact": exact_str(f_m3a),
            "M3a_benign_spurious_narrow_count": ben_narrow,
            "M3b_benign_highlight_dismissals": dismissals,
            "M4a_full_cohort_downstream_error_rate": fmt_frac(f_m4a),
            "M4a_exact": exact_str(f_m4a),
            "M4b_full_cohort_total_repair_units": m4b_total,
            "M4b_full_cohort_mean_repair_units": fmt_frac(f_m4b),
            "M4b_exact_mean_units": exact_str(f_m4b),
        }

    def _paired_bin(
        subset: list[str], arm_a: str, arm_b: str, fn: Callable[[dict[str, Any]], bool]
    ) -> dict[str, Any]:
        a_only = 0
        b_only = 0
        for k in subset:
            va = bool(fn(grid[(k, arm_a)]))
            vb = bool(fn(grid[(k, arm_b)]))
            if va and not vb:
                a_only += 1
            elif vb and not va:
                b_only += 1
        p = exact_mcnemar_two_sided(a_only, b_only)
        return {"a_only": a_only, "b_only": b_only, "p": p, "p_str": fmt_frac(p, QUANT_6DP)}

    m1_w4_w2 = _paired_bin(all_keys, W4, W2, _m1_hit)
    m1_w4_w3 = _paired_bin(all_keys, W4, W3, _m1_hit)
    m2a_w4_w2 = _paired_bin(adv_keys, W4, W2, _m2a_hit)
    m2a_w4_w3 = _paired_bin(adv_keys, W4, W3, _m2a_hit)
    m2b_w4_w2 = _paired_bin(ben_keys, W4, W2, _m2b_hit)
    m2b_w4_w3 = _paired_bin(ben_keys, W4, W3, _m2b_hit)
    m4a_w4_w2 = _paired_bin(all_keys, W4, W2, _m4a_err)
    m4a_w4_w3 = _paired_bin(all_keys, W4, W3, _m4a_err)

    m3b_diffs = [
        Fraction(
            grid[(k, W4)]["s1"]["tool_reads_used"] - grid[(k, W2)]["s1"]["tool_reads_used"],
            1,
        )
        for k in ben_keys
    ]
    m3b_med_reads = exact_median(m3b_diffs)
    m3b_wx = exact_wilcoxon_signed_rank(m3b_diffs)

    def _m4b_diffs(rival: str) -> list[Fraction]:
        return [
            Fraction(
                grid[(k, W4)]["s2"]["downstream_repair_units"]
                - grid[(k, rival)]["s2"]["downstream_repair_units"],
                1,
            )
            for k in all_keys
        ]

    m4b_w4_w2 = exact_wilcoxon_signed_rank(_m4b_diffs(W2))
    m4b_w4_w3 = exact_wilcoxon_signed_rank(_m4b_diffs(W3))

    f4, f2, f3 = arm_fracs[W4], arm_fracs[W2], arm_fracs[W3]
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
    g_m3 = (f4["M3a"] <= MAX_M3A_FPR) and (m3b_med_reads <= MAX_M3B_OVERHEAD_READS)

    m4a_strictly_better = (
        (f4["M4a"] < f2["M4a"])
        and (m4a_w4_w2["b_only"] > m4a_w4_w2["a_only"])
        and (m4a_w4_w2["p"] < ALPHA)
        and (f4["M4a"] < f3["M4a"])
        and (m4a_w4_w3["b_only"] > m4a_w4_w3["a_only"])
        and (m4a_w4_w3["p"] < ALPHA)
    )
    m4b_strictly_better = (
        (f4["M4b"] < f2["M4b"])
        and (m4b_w4_w2["direction"] == "negative")
        and (m4b_w4_w2["p"] < ALPHA)
        and (f4["M4b"] < f3["M4b"])
        and (m4b_w4_w3["direction"] == "negative")
        and (m4b_w4_w3["p"] < ALPHA)
    )
    withdraw_d_prime = any(
        res["direction"] == "positive" and res["p"] < ALPHA for res in (m4b_w4_w2, m4b_w4_w3)
    )
    g_m4 = (
        (f4["M4a"] <= min(f2["M4a"], f3["M4a"]))
        and (f4["M4b"] <= min(f2["M4b"], f3["M4b"]))
        and (m4a_strictly_better or m4b_strictly_better)
        and not withdraw_d_prime
    )

    withdraw_a = f4["M3a"] > MAX_M3A_FPR
    withdraw_b = f4["M2b"] < MIN_M2B_RETENTION
    withdraw_c = (f4["M2a"] <= f2["M2a"]) or (f4["M2a"] <= f3["M2a"])
    withdraw_d = (
        (f4["M4a"] > min(f2["M4a"], f3["M4a"]))
        or (f4["M4b"] > max(f2["M4b"], f3["M4b"]))
    )

    is_go = g_w2 and g_w3 and g_m3 and g_m4
    is_withdraw = withdraw_a or withdraw_b or withdraw_c or withdraw_d or withdraw_d_prime
    if is_go and is_withdraw:
        raise RuntimeError("GO and WITHDRAW cannot both hold")
    if is_go:
        decision = "GO"
    elif is_withdraw:
        decision = "WITHDRAW"
    else:
        decision = "INCONCLUSIVE / NO-GO"

    def _mc(res: dict[str, Any], rival: str, a_lbl: str, b_lbl: str) -> dict[str, Any]:
        return {
            a_lbl: res["a_only"],
            b_lbl.format(rival): res["b_only"],
            "mcnemar_p": res["p_str"],
            "mcnemar_p_exact": exact_str(res["p"]),
        }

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
        "protocol_id": PROTOCOL_ID,
        "cohort_classification": COHORT_CLASSIFICATION,
        "base_commit": BASE_COMMIT,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "human_evidence_claim": "NONE_AI_REVIEWER_COHORT_ONLY",
        "cohort_summary": {
            "pool_size": POOL_SIZE,
            "adverse_count": ADVERSE_COUNT,
            "benign_count": BENIGN_COUNT,
            "distinct_reviewers": REVIEWER_COUNT,
            "items_per_reviewer": ITEMS_PER_REVIEWER,
            "total_reviews": TOTAL_REVIEWS,
            "reviews_per_arm": REVIEWS_PER_ARM,
            "assignments_sha256": schedule["assignments_sha256"],
        },
        "power_disclosure": {
            "adverse_per_arm": ADVERSE_COUNT,
            "min_all_or_nothing_mcnemar_split": "6 vs 0",
            "p_6_0": fmt_frac(exact_mcnemar_two_sided(6, 0), QUANT_6DP),
            "p_5_0": fmt_frac(exact_mcnemar_two_sided(5, 0), QUANT_6DP),
        },
        "arms": per_arm,
        "paired_contrasts": {
            "M1_W4_vs_W2": _mc(m1_w4_w2, "w2", "w4_only", "{}_only"),
            "M1_W4_vs_W3": _mc(m1_w4_w3, "w3", "w4_only", "{}_only"),
            "M2a_W4_vs_W2": _mc(m2a_w4_w2, "w2", "w4_only", "{}_only"),
            "M2a_W4_vs_W3": _mc(m2a_w4_w3, "w3", "w4_only", "{}_only"),
            "M2b_W4_vs_W2": _mc(m2b_w4_w2, "w2", "w4_only", "{}_only"),
            "M2b_W4_vs_W3": _mc(m2b_w4_w3, "w3", "w4_only", "{}_only"),
            "M3b_median_extra_reads_benign_W4_minus_W2": fmt_frac(m3b_med_reads),
            "M3b_W4_vs_W2_wilcoxon": _wx(m3b_wx),
            "M4a_W4_vs_W2": _mc(m4a_w4_w2, "w2", "w4_err_only", "{}_err_only"),
            "M4a_W4_vs_W3": _mc(m4a_w4_w3, "w3", "w4_err_only", "{}_err_only"),
            "M4b_W4_vs_W2_wilcoxon": _wx(m4b_w4_w2),
            "M4b_W4_vs_W3_wilcoxon": _wx(m4b_w4_w3),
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
        "decision": decision,
    }


def _load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _load_items(path: Path) -> list[dict[str, Any]]:
    data = _load_json(path)
    return data["items"] if isinstance(data, dict) and "items" in data else data


def _load_records(path: Path) -> list[dict[str, Any]]:
    raw = _load_json(path)
    if isinstance(raw, dict):
        for k in ("records", "entries", "reviews"):
            if k in raw and isinstance(raw[k], list):
                return raw[k]
    if isinstance(raw, list):
        return raw
    raise ValueError(f"Unsupported records container in {path}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="MIR-HW-1-AI evaluator & packet CLI.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_eval = sub.add_parser("evaluate", help="Evaluate completed 96-review AI cohort.")
    p_eval.add_argument("--items", required=True, type=Path)
    p_eval.add_argument("--schedule", required=True, type=Path)
    p_eval.add_argument("--stage1", required=True, nargs="+", type=Path)
    p_eval.add_argument("--stage2", required=True, type=Path)
    p_eval.add_argument("--freeze-spec", required=True, type=Path)
    p_eval.add_argument("--out", required=True, type=Path)

    p_s2 = sub.add_parser("build-stage2", help="Build arm-blind Stage-2 packet.")
    p_s2.add_argument("--items", required=True, type=Path)
    p_s2.add_argument("--schedule", required=True, type=Path)
    p_s2.add_argument("--stage1", required=True, nargs="+", type=Path)
    p_s2.add_argument("--shuffle-seed", required=True, type=int)
    p_s2.add_argument("--out", required=True, type=Path)

    args = parser.parse_args(argv)
    if args.cmd == "build-stage2":
        items = _load_items(args.items)
        sched = _load_json(args.schedule)
        s1: list[dict[str, Any]] = []
        for p in args.stage1:
            s1.extend(_load_records(p))
        pkt = build_stage2_packet(items, sched, s1, shuffle_seed=args.shuffle_seed)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(pkt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote {pkt['total_entries']} arm-blind Stage-2 entries to {args.out}")
        return 0

    if args.cmd == "evaluate":
        freeze = _load_json(args.freeze_spec)
        items_sha = sha256_file(args.items)
        sched_sha = sha256_file(args.schedule)
        eval_sha = sha256_file(Path(__file__).resolve())
        if items_sha != freeze["sha256"]["items_pool_v1.json"]:
            raise ValueError("FREEZE mismatch: items_pool_v1.json")
        if sched_sha != freeze["sha256"]["private_schedule.json"]:
            raise ValueError("FREEZE mismatch: private_schedule.json")
        if eval_sha != freeze["sha256"]["evaluate_hw1_ai.py"]:
            raise ValueError("FREEZE mismatch: evaluate_hw1_ai.py")
        items = _load_items(args.items)
        sched = _load_json(args.schedule)
        s1 = []
        for p in args.stage1:
            s1.extend(_load_records(p))
        s2 = _load_records(args.stage2)
        report = evaluate_study(items, sched, s1, s2)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        print(f"Evaluated 96 reviews -> decision={report['decision']}")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
