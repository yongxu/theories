#!/usr/bin/env python3
"""Deterministic balanced pre-registered Path A cohort plan builder (416 runs).

Pure Python 3 stdlib, zero floats, zero bare asserts (`python3 -B -O` safe).
Does NOT modify any frozen file under `empirical/agents/q14-genesis-v2/`.
"""
from __future__ import annotations

import hashlib
import json
import random
import sys
from pathlib import Path
from typing import Any

OUT_DIR = Path(__file__).resolve().parent
V2_DIR = OUT_DIR.parents[1]
if str(V2_DIR) not in sys.path:
    sys.path.insert(0, str(V2_DIR))

import generator_v2 as gen  # noqa: E402
import harness_v2 as harness  # noqa: E402

COHORT_BOUNDARY = "blinded_subagent_queue"
COHORT_FEEDBACK_ARMS = [gen.FB_INFORMATIVE, gen.FB_DECOY]
COHORT_TRACKS = [gen.TRACK_A, gen.TRACK_B, gen.TRACK_B_ONLINE]


def _pick_track_a_pairs(pairs: list[dict[str, Any]], split: str) -> list[dict[str, Any]]:
    chosen: list[dict[str, Any]] = []
    for slot in (0, 1, 2, 3):
        matches = [
            p for p in pairs
            if p["worlds"][0]["track"] == gen.TRACK_A
            and p["worlds"][0]["split"] == split
            and p["worlds"][0]["separating_slot"] == slot
        ]
        if not matches:
            raise RuntimeError(f"No Track A {split} pair for slot {slot}")
        chosen.append(matches[0])
    return chosen


def _pick_track_b_pairs(pairs: list[dict[str, Any]], split: str) -> list[dict[str, Any]]:
    chosen: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for v_const in (0, 1):
        for inv in (False, True):
            matches = [
                p for p in pairs
                if p["worlds"][0]["track"] == gen.TRACK_B
                and p["worlds"][0]["split"] == split
                and p["pair_id"] not in seen_ids
                and int(p["worlds"][0]["structural_ambiguity"]["tested_constant_value"]) == v_const
                and bool(p["worlds"][0]["structural_ambiguity"]["inverted_output"]) == inv
            ]
            if not matches:
                raise RuntimeError(
                    f"No Track B {split} pair for v_const={v_const}, invert_out={inv}"
                )
            pick = matches[0]
            seen_ids.add(pick["pair_id"])
            chosen.append(pick)
    return chosen


def _pick_track_b_online_pairs(pairs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    online = [p for p in pairs if p["worlds"][0]["track"] == gen.TRACK_B_ONLINE]
    by_c42: dict[tuple[int, int], list[dict[str, Any]]] = {}
    for p in online:
        w0 = p["worlds"][0]
        ports = list(w0["ports"])
        cands = tuple(sorted(ports.index(name) for name in w0["active_port_candidates"]))
        by_c42.setdefault(cands, []).append(p)
    expected_keys = sorted(by_c42.keys())
    if len(expected_keys) != 6 or any(len(by_c42[k]) != 2 for k in expected_keys):
        raise RuntimeError(f"Unexpected C(4,2) grouping in track_b_online: {expected_keys}")

    def _is_same(p: dict[str, Any]) -> bool:
        w = p["worlds"][0]
        return int(w["true_unseen_label"]) == int(w["ep2_true_label"])

    # Search exact 1-per-C(4,2) selection achieving 3 same / 3 opposite
    for mask in range(1 << 6):
        chosen = [by_c42[k][(mask >> idx) & 1] for idx, k in enumerate(expected_keys)]
        same_count = sum(1 for p in chosen if _is_same(p))
        if same_count == 3:
            return chosen
    raise RuntimeError("Could not find a 3-same/3-opposite C(4,2)-balanced Track B-Online subset")


def build_cohort_plan() -> dict[str, Any]:
    corpus = gen.generate_corpus()
    pairs = corpus["twin_pairs"]
    controls = corpus["controls"]

    ta_prim = _pick_track_a_pairs(pairs, gen.SPLIT_PRIMARY)
    ta_shift = _pick_track_a_pairs(pairs, gen.SPLIT_SHIFT)
    ta_ctrl = [
        c for c in controls
        if c["track"] == gen.TRACK_A
    ][:4]

    tb_prim = _pick_track_b_pairs(pairs, gen.SPLIT_PRIMARY)
    tb_shift = _pick_track_b_pairs(pairs, gen.SPLIT_SHIFT)
    tb_ctrl = [
        c for c in controls
        if c["track"] == gen.TRACK_B
    ][:4]

    tbo_pairs = _pick_track_b_online_pairs(pairs)

    selected_worlds: list[dict[str, Any]] = []
    for p in (*ta_prim, *ta_shift, *tb_prim, *tb_shift, *tbo_pairs):
        selected_worlds.extend(p["worlds"])
    selected_worlds.extend(ta_ctrl)
    selected_worlds.extend(tb_ctrl)

    raw_entries: list[dict[str, Any]] = []
    for w in selected_worlds:
        for arm in gen.ALL_ARMS:
            for fb in COHORT_FEEDBACK_ARMS:
                raw_entries.append({
                    "arm": arm,
                    "track": w["track"],
                    "split": w["split"],
                    "pair_or_control_id": w["pair_or_control_id"],
                    "world_uid": w["world_uid"],
                    "feedback_arm": fb,
                    "is_control": bool(w["is_control"]),
                    "contamination_boundary": COHORT_BOUNDARY,
                })

    rng_seed = int(
        hashlib.sha256(f"{gen.SEED}::blinded_subagent_cohort_v1".encode("utf-8")).hexdigest()[:16],
        16,
    )
    rng = random.Random(rng_seed)
    rng.shuffle(raw_entries)

    runs = [{"run_id": f"r_{idx:05d}", **entry} for idx, entry in enumerate(raw_entries, start=1)]
    plan: dict[str, Any] = {
        "schema": harness.PLAN_SCHEMA,
        "seed": gen.SEED,
        "contamination_boundary_declared": COHORT_BOUNDARY,
        "total_planned_runs": len(runs),
        "arms": list(gen.ALL_ARMS),
        "feedback_arms": list(COHORT_FEEDBACK_ARMS),
        "tracks": sorted(COHORT_TRACKS),
        "runs": runs,
    }
    plan["plan_sha256"] = gen.sha256_text(gen.canonical_json(plan))

    if plan["total_planned_runs"] != 416:
        raise RuntimeError(f"Expected 416 runs, got {plan['total_planned_runs']}")

    # Audit summary (printed only; plan file strictly matches harness_v2 schema)
    summary = {
        "total_planned_runs": len(runs),
        "plan_sha256": plan["plan_sha256"],
        "selected_worlds": len(selected_worlds),
        "track_a_pairs_primary": [p["pair_id"] for p in ta_prim],
        "track_a_pairs_shift": [p["pair_id"] for p in ta_shift],
        "track_a_controls": [c["pair_or_control_id"] for c in ta_ctrl],
        "track_b_pairs_primary": [p["pair_id"] for p in tb_prim],
        "track_b_pairs_shift": [p["pair_id"] for p in tb_shift],
        "track_b_controls": [c["pair_or_control_id"] for c in tb_ctrl],
        "track_b_online_pairs": [p["pair_id"] for p in tbo_pairs],
        "track_b_online_c42": [
            list(sorted(p["worlds"][0]["active_port_candidates"])) for p in tbo_pairs
        ],
        "track_b_online_ep1_ep2_same_count": sum(
            1 for p in tbo_pairs
            if int(p["worlds"][0]["true_unseen_label"]) == int(p["worlds"][0]["ep2_true_label"])
        ),
    }
    return {"plan": plan, "summary": summary}


def main() -> int:
    result = build_cohort_plan()
    plan_path = OUT_DIR / "plan_subagent_v1.json"
    plan_path.write_text(
        json.dumps(result["plan"], indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(gen.canonical_json(result["summary"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
