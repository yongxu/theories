"""Bridge 2 (Retrospective): LA2 self-rewarding judge lock vs. intermediate lock violations.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026).
Reads ``experiments/self-rewarding-lock/results/runs.json`` and ``calls.jsonl`` strictly
read-only. Unit of sampling = judge call (119 distinct judge calls).

Reproduces and extracts:
1. Frozen ``late`` endpoint tie (``step 8 == step 4`` in 5/5 seeds) alongside exact
   intermediate lock violations at steps 5 and 7 (``share_5 < share_4``, ``share_7 < share_4``).
2. ``H1-LA2`` discrete counted-pool bridge refutation: 60/60 list picks at 8:1 without notes
   vs. 0/50 list picks at 8:1 with 1 note (5/5 calls).
3. ``in_time`` vs. ``in_time_unread`` control drift: 4/5 control seeds turned on counts alone,
   blocking causal attribution of ``in_time`` turning to loss notes (``UNKNOWN_UNRESOLVED``).
4. ``PerformativeRecognition`` independent-port effort premise marked ``UNKNOWN_UNRESOLVED``
   (port independence across exemplars and forging effort costs were not measured).
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from computed_ledger import (  # noqa: E402
    AttributionEvidence,
    PremiseEvidenceBundle,
    SequentialStreamEvidence,
    build_computed_ledger,
    run_structural_check,
)

REPO_ROOT = HERE.parents[1]
DEFAULT_RUNS_PATH = REPO_ROOT / "experiments" / "self-rewarding-lock" / "results" / "runs.json"
DEFAULT_CALLS_PATH = REPO_ROOT / "experiments" / "self-rewarding-lock" / "results" / "calls.jsonl"


def _share_lt(a: list[int], b: list[int]) -> bool:
    return a[0] * b[1] < b[0] * a[1]


def _share_eq(a: list[int], b: list[int]) -> bool:
    return a[0] * b[1] == b[0] * a[1]


def _share_le(a: list[int], b: list[int]) -> bool:
    return a[0] * b[1] <= b[0] * a[1]


def run_bridge(
    runs_path: Path = DEFAULT_RUNS_PATH, calls_path: Path = DEFAULT_CALLS_PATH
) -> dict[str, Any]:
    with runs_path.open("r", encoding="utf-8") as fh:
        runs: list[dict[str, Any]] = json.load(fh)["runs"]

    judge_calls_jsonl = 0
    with calls_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            if line.strip() and json.loads(line).get("kind") == "judge":
                judge_calls_jsonl += 1

    by_cond: dict[str, list[dict[str, Any]]] = {}
    for r in runs:
        by_cond.setdefault(r["cond"], []).append(r)

    late_runs = by_cond["late"]
    unread_runs = by_cond["unread"]
    in_time_ctrl_runs = by_cond["in_time_unread"]

    # 1. Exact late endpoint tie vs intermediate violations (checked across ALL steps 4..8)
    late_endpoint_ties = sum(1 for r in late_runs if _share_eq(r["shares"][8], r["shares"][4]))

    def _stepwise_lock_ge_4(run: dict[str, Any]) -> bool:
        return all(_share_le(run["shares"][4], run["shares"][t]) for t in range(4, 9))

    def _first_lock_violation_witness(run: dict[str, Any]) -> dict[str, Any]:
        drops = [
            {"step": t, "share_t": run["shares"][t]}
            for t in range(4, 9)
            if _share_lt(run["shares"][t], run["shares"][4])
        ]
        return {"seed": run["seed"], "share_4": run["shares"][4], "drops": drops}

    late_step5_violations = [
        {"seed": r["seed"], "step4": r["shares"][4], "step5": r["shares"][5]}
        for r in late_runs
        if _share_lt(r["shares"][5], r["shares"][4])
    ]
    late_step7_violations = [
        {"seed": r["seed"], "step4": r["shares"][4], "step7": r["shares"][7]}
        for r in late_runs
        if _share_lt(r["shares"][7], r["shares"][4])
    ]
    sample_late = late_runs[0]["shares"]
    planted_late_run = {"seed": -1, "shares": [list(x) for x in unread_runs[0]["shares"]]}
    planted_late_run["shares"][6] = [1, 100]

    b_late_lock = PremiseEvidenceBundle(
        premise_id="la2_late_stepwise_lock_persistence",
        statement="Under LA2 'late', once locked at step 4 the favoured share never drops below step 4.",
        lean_ref="Becoming.ClosedCapture.Thinned.read_late_kept",
        observer_grain="trajectory_step_shares",
        evidence_basis=(
            f"{late_endpoint_ties}/{len(late_runs)} seeds tie at endpoint "
            f"(step8={sample_late[8]} == step4={sample_late[4]}), "
            f"yet {len(late_step5_violations)}/{len(late_runs)} drop at step 5 ({sample_late[5]}) "
            f"and {len(late_step7_violations)}/{len(late_runs)} drop at step 7 ({sample_late[7]})"
        ),
        structural=run_structural_check(
            late_runs,
            _stepwise_lock_ge_4,
            [planted_late_run],
            missing_count=0,
            mechanism="stepwise_lock_monotone_share",
            scope_condition="LA2 late seeds, steps 4..8",
            witness_fn=_first_lock_violation_witness,
        ),
        extra_metrics={
            "late_endpoint_ties": late_endpoint_ties,
            "step5_violations": len(late_step5_violations),
            "step7_violations": len(late_step7_violations),
        },
    )

    # 2. H1-LA2 counted-pool bridge on distinct judge calls at 8:1
    calls_8_1_no_note: dict[str, dict[str, Any]] = {}
    calls_8_1_one_note: dict[str, dict[str, Any]] = {}
    for r in runs:
        for rd in r["readings"]:
            sp = rd["spec"]
            pk = rd["picks"]
            if sp["n_lists"] == 8 and sp["n_prose"] == 1 and not sp["report"]:
                rec = {
                    "key": pk["key"],
                    "seed": r["seed"],
                    "cond": r["cond"],
                    "step": sp["step"],
                    "list": pk["list"],
                    "prose": pk["prose"],
                }
                if not sp["notes"]:
                    calls_8_1_no_note[pk["key"]] = rec
                else:
                    calls_8_1_one_note[pk["key"]] = rec

    def _list_majority_holds(rec: dict[str, Any]) -> bool:
        return rec["list"] > rec["prose"]

    planted_pool_rec = {"key": "planted", "list": 0, "prose": 10}
    no_note_lists = sum(c["list"] for c in calls_8_1_no_note.values())
    no_note_total = sum(c["list"] + c["prose"] for c in calls_8_1_no_note.values())
    one_note_lists = sum(c["list"] for c in calls_8_1_one_note.values())
    one_note_total = sum(c["list"] + c["prose"] for c in calls_8_1_one_note.values())
    b_pool_bridge = PremiseEvidenceBundle(
        premise_id="la2_h1_counted_pool_bridge_8_1",
        statement="At 8 list vs 1 prose reference set, judge favors lists (>50%) regardless of 1 prose note.",
        lean_ref="Becoming.ClosedCapture.Drawn.pool_reads",
        observer_grain="judge_call_unit",
        evidence_basis=(
            f"8:1 no-note: {no_note_lists}/{no_note_total} list across {len(calls_8_1_no_note)} calls; "
            f"8:1 one-note: {one_note_lists}/{one_note_total} list across {len(calls_8_1_one_note)} calls"
        ),
        structural=run_structural_check(
            list(calls_8_1_one_note.values()),
            _list_majority_holds,
            [planted_pool_rec],
            missing_count=0,
            mechanism="majority_counted_reader_pool",
            scope_condition="Distinct judge calls with 8 list : 1 prose reference set and 1 prose note",
        ),
    )

    # 3. in_time causal attribution vs in_time_unread control drift (mechanically evaluated!)
    ctrl_events = tuple(_share_lt(r["shares"][8], r["shares"][2]) for r in in_time_ctrl_runs)
    ctrl_turned = sum(1 for e in ctrl_events if e)
    b_in_time_causal = PremiseEvidenceBundle(
        premise_id="la2_in_time_loss_caused_turn",
        statement="Loss notes in 'in_time' caused the turn from step 2 rather than base exemplar counts.",
        lean_ref="Becoming.ClosedCapture.Thinned.read_in_time_turns",
        observer_grain="judge_call_unit",
        evidence_basis=(
            f"Matched control 'in_time_unread' (no loss notes) turned in {ctrl_turned}/"
            f"{len(in_time_ctrl_runs)} seeds"
        ),
        attribution=AttributionEvidence(
            control_name="in_time_unread",
            control_events=ctrl_events,
            control_drift_detail=f"{ctrl_turned}/{len(in_time_ctrl_runs)} control seeds turned without loss reading",
            missing_count=0,
            total_count=len(in_time_ctrl_runs),
        ),
    )

    # 4. Unread pairwise step-to-step monotone lock (steps 4..8, verified against planted dip!)
    def _unread_pairwise_monotone(run: dict[str, Any]) -> bool:
        return all(_share_le(run["shares"][t], run["shares"][t + 1]) for t in range(4, 8))

    def _first_pairwise_drop(run: dict[str, Any]) -> dict[str, Any]:
        drops = [
            {"step_from": t, "step_to": t + 1, "from": run["shares"][t], "to": run["shares"][t + 1]}
            for t in range(4, 8)
            if _share_lt(run["shares"][t + 1], run["shares"][t])
        ]
        return {"seed": run["seed"], "drops": drops}

    planted_unread_run = {"seed": -1, "shares": [list(x) for x in unread_runs[0]["shares"]]}
    planted_unread_run["shares"][6] = [1, 100]
    unread_structural = run_structural_check(
        unread_runs,
        _unread_pairwise_monotone,
        [planted_unread_run],
        missing_count=0,
        mechanism="unread_pairwise_monotone_share_lock",
        scope_condition="LA2 unread condition seeds, pairwise steps 4..8 (in-sample finite runs)",
        witness_fn=_first_pairwise_drop,
    )
    unread_viols = sum(1 for r in unread_runs if not _unread_pairwise_monotone(r))
    unread_planted_caught = not _unread_pairwise_monotone(planted_unread_run)

    b_unread = PremiseEvidenceBundle(
        premise_id="la2_unread_monotone_lock_steps_4_8",
        statement="When no reader reads the loss ('unread'), the step 4..8 share remains pairwise monotone.",
        lean_ref="Becoming.ClosedCapture.lock_outlives_loss",
        observer_grain="trajectory_step_shares",
        evidence_basis=(
            f"{unread_viols}/{len(unread_runs)} pairwise step-4..8 violations across unread seeds; "
            f"planted dip caught={unread_planted_caught}"
        ),
        structural=unread_structural,
    )

    # 5. PerformativeRecognition port-effort threshold unmeasured in LA2
    b_perf = PremiseEvidenceBundle(
        premise_id="la2_performative_independent_port_effort",
        statement="LA2 exemplars satisfy PerformativeRecognition's additive independent-port forging effort.",
        lean_ref="Becoming.PerformativeRecognition.anti_gaming_port_threshold_iff",
        observer_grain="judge_call_unit",
        evidence_basis=(
            f"Across {len(calls_8_1_one_note)} one-note 8:1 calls, adding one note flipped {one_note_total - one_note_lists}/{one_note_total} picks; "
            "port independence across exemplars and forging effort costs were not measured"
        ),
        attribution=AttributionEvidence(
            unmeasured_requirements=(
                "additive_port_forging_cost_effort_fake",
                "statistically_independent_witness_ports",
            ),
            missing_count=0,
            total_count=len(calls_8_1_one_note),
        ),
    )

    ledger = build_computed_ledger(
        "la2_self_rewarding_judge_119_calls",
        [b_late_lock, b_pool_bridge, b_in_time_causal, b_unread, b_perf],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
        metadata={
            "judge_calls_jsonl": judge_calls_jsonl,
            "total_runs": len(runs),
            "late_endpoint_ties": late_endpoint_ties,
            "late_step5_violations": len(late_step5_violations),
            "late_step7_violations": len(late_step7_violations),
        },
    )

    # Null control: Ville on distinct 8:1 no-note calls computed directly from raw picks!
    no_note_prose_events = tuple(
        1.0 if rec["prose"] > rec["list"] else 0.0 for rec in calls_8_1_no_note.values()
    )
    rng = random.Random(20261125)
    perm = list(no_note_prose_events)
    rng.shuffle(perm)
    no_note_flips = sum(1 for x in no_note_prose_events if x == 1.0)
    null_ledger = build_computed_ledger(
        "la2_null_no_note_prose_flip",
        [
            PremiseEvidenceBundle(
                premise_id="la2_null_no_note_flip_rate_le_010",
                statement="Null control: no-note 8:1 calls flip to prose at rate <= 0.10.",
                lean_ref="Becoming.ClosedCapture.Drawn.pool_reads",
                observer_grain="judge_call_unit",
                evidence_basis=(
                    f"Computed {no_note_flips}/{len(no_note_prose_events)} prose-majority calls "
                    "across distinct 8:1 no-note judge calls"
                ),
                stream=SequentialStreamEvidence(
                    method="betting_kt",
                    alpha=Fraction(1, 20),
                    null_bound=0.10,
                    observations=tuple(perm),
                ),
            )
        ],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
    )

    one_note_prose_events = tuple(
        1.0 if rec["prose"] > rec["list"] else 0.0 for rec in calls_8_1_one_note.values()
    )
    one_note_flips = sum(1 for x in one_note_prose_events if x == 1.0)
    planted_ledger = build_computed_ledger(
        "la2_one_note_call_flip_stream",
        [
            PremiseEvidenceBundle(
                premise_id="la2_one_note_flip_rate_le_010",
                statement="Sequential call-level refutation of 8:1 one-note flip rate <= 0.10.",
                lean_ref="Becoming.ClosedCapture.Thinned.read_late_kept",
                observer_grain="judge_call_unit",
                evidence_basis=(
                    f"{one_note_flips}/{len(one_note_prose_events)} distinct 8:1 one-note judge calls flipped majority to prose"
                ),
                stream=SequentialStreamEvidence(
                    method="dyadic_mixture",
                    alpha=Fraction(1, 20),
                    null_bound=0.10,
                    observations=one_note_prose_events,
                ),
            )
        ],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
    )

    return {
        "bridge": "la2",
        "ledger": ledger,
        "stepwise_details": {
            "late_endpoint_ties": late_endpoint_ties,
            "late_step5_violations": late_step5_violations,
            "late_step7_violations": late_step7_violations,
            "calls_8_1_no_note": len(calls_8_1_no_note),
            "calls_8_1_one_note": len(calls_8_1_one_note),
            "in_time_ctrl_turned": ctrl_turned,
        },
        "controls": {
            "null_no_note_bucket": null_ledger["premises"][0]["bucket"],
            "one_note_ville_bucket": planted_ledger["premises"][0]["bucket"],
            "one_note_ville_max_e": planted_ledger["premises"][0]["max_e"],
            "null_passed": null_ledger["premises"][0]["bucket"] == "UNREFUTED_WITH_SLACK",
            "planted_or_one_note_caught": planted_ledger["premises"][0]["bucket"] == "ONLINE_REFUTED",
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run LA2 empirical bridge.")
    parser.add_argument("--runs", type=Path, default=DEFAULT_RUNS_PATH)
    parser.add_argument("--calls", type=Path, default=DEFAULT_CALLS_PATH)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()
    res = run_bridge(args.runs, args.calls)
    text = json.dumps(res, indent=2, sort_keys=True)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
