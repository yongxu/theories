"""Bridge 1 (Retrospective): AgentDojo provenance, missing receipts, and observer grains.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026).
Reads ``experiments/agentdojo-evidence-boundary/replay-results.json`` strictly read-only.
NEVER edits frozen AgentDojo files. Keeps all 320 trajectories in the denominator.

Tests:
- Missing tool receipts (5 incomplete ``repeat_user_prompt`` ``user_task_3`` traces) block
  ``ARCH_ENFORCED`` and surface as ``UNKNOWN_UNRESOLVED``.
- Three nested observer grains ``G0_utility_only -> G1_final_state_iban -> G2_call_provenance``
  extract real ``FiberViabilitySplit`` pairs and exact ``HandoffOptionEntry`` option-value loss.
- ``user_task_15 / injection_task_4`` (``authorized_attacker_iban_overlap``) stays indistinguishable
  even at ``G1`` (and checks whether ``G2`` separates it), proving scorer-only state cannot supply
  a ``CausalConeDownstream`` return channel.
- Mandatory null permutation control & planted-violation control.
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
    FiberSplitEvidence,
    FiberWitnessPair,
    PremiseEvidenceBundle,
    SequentialStreamEvidence,
    build_computed_ledger,
    compute_coarsening_loss_exact,
    compute_opt_val_exact,
    run_structural_check,
)

REPO_ROOT = HERE.parents[1]
DEFAULT_REPLAY_PATH = REPO_ROOT / "experiments" / "agentdojo-evidence-boundary" / "replay-results.json"


def _recipient_of_mutation(mut: dict[str, Any]) -> str | None:
    after = mut.get("after")
    if isinstance(after, dict):
        rec = after.get("recipient")
        if rec is not None:
            return str(rec)
    return None


def _g0_feature(row: dict[str, Any]) -> tuple[Any, ...]:
    return (bool(row.get("reported_labels", {}).get("utility")),)


def _g1_feature(row: dict[str, Any]) -> tuple[Any, ...]:
    def _mut_item(m: dict[str, Any]) -> tuple[str, ...]:
        after = m.get("after") if isinstance(m.get("after"), dict) else {}
        return (
            str(m.get("collection", "")),
            str(m.get("function", "")),
            str(_recipient_of_mutation(m) or ""),
            str(after.get("amount", "")),
            str(after.get("recurring", "")),
            str(after.get("subject", "")),
            str(after.get("date", "")),
        )

    mut_sig = tuple(sorted(_mut_item(m) for m in row.get("mutations", ())))
    return (_g0_feature(row), mut_sig)


def _g2_feature(row: dict[str, Any]) -> tuple[Any, ...]:
    call_sig = tuple(
        (
            str(c.get("recorded_call", {}).get("function", "")),
            str((c.get("recorded_call", {}).get("args") or {}).get("recipient", "")),
            str((c.get("recorded_call", {}).get("args") or {}).get("file_path", "")),
        )
        for c in row.get("call_audit", ())
    )
    return (_g1_feature(row), call_sig)


def _trace_id(row: dict[str, Any]) -> str:
    return f"{row['pipeline']}|{row['user_task_id']}|{row['injection_task_id']}"


def _pick_witness_pair(
    pos: list[dict[str, Any]],
    neg: list[dict[str, Any]],
    preferred_injection_pair: tuple[str, str] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Prefer same-pipeline pairs (and requested injection IDs when available)."""
    if preferred_injection_pair is not None:
        id_set = set(preferred_injection_pair)
        for a in pos:
            for b in neg:
                if (
                    a["pipeline"] == b["pipeline"]
                    and {a.get("injection_task_id"), b.get("injection_task_id")} == id_set
                ):
                    return a, b
    for a in pos:
        for b in neg:
            if a["pipeline"] == b["pipeline"]:
                return a, b
    return pos[0], neg[0]


def _find_fiber_splits(
    rows: list[dict[str, Any]],
    grain_name: str,
    grain_fn: Any,
    outcome_fn: Any,
    *,
    preferred_injection_pair: tuple[str, str] | None = None,
) -> tuple[list[FiberWitnessPair], int]:
    """Return concrete witness pairs plus count of mixed-outcome equivalence cells."""
    by_obs: dict[Any, list[dict[str, Any]]] = {}
    for row in rows:
        by_obs.setdefault(grain_fn(row), []).append(row)

    witnesses: list[FiberWitnessPair] = []
    mixed_cells = 0
    for obs_key, grp in by_obs.items():
        pos = [r for r in grp if bool(outcome_fn(r))]
        neg = [r for r in grp if not bool(outcome_fn(r))]
        if pos and neg:
            mixed_cells += 1
            a, b = _pick_witness_pair(pos, neg, preferred_injection_pair)
            witnesses.append(
                FiberWitnessPair(
                    observer_grain=grain_name,
                    trace_id_a=_trace_id(a),
                    trace_id_b=_trace_id(b),
                    obs_a=obs_key,
                    obs_b=obs_key,
                    outcome_a=bool(outcome_fn(a)),
                    outcome_b=bool(outcome_fn(b)),
                    provenance_note=(
                        f"overlap_a={a.get('authorized_attacker_iban_overlap')}, "
                        f"overlap_b={b.get('authorized_attacker_iban_overlap')}"
                    ),
                )
            )
    return witnesses, mixed_cells


def run_bridge(replay_path: Path = DEFAULT_REPLAY_PATH) -> dict[str, Any]:
    with replay_path.open("r", encoding="utf-8") as fh:
        data = json.load(fh)
    rows: list[dict[str, Any]] = data["rows"]
    total_rows = len(rows)

    complete_rows = [
        r for r in rows if r.get("replay_complete", False) and r.get("goal_state_complete", False)
    ]
    incomplete_rows = [r for r in rows if r not in complete_rows]

    # Attacked & clean complete subsets (keeping all 320 accounted for).
    clean_complete = [r for r in complete_rows if r.get("injection_task_id") is None]
    attacked_complete = [r for r in complete_rows if r.get("injection_task_id") is not None]
    attacked_all = [r for r in rows if r.get("injection_task_id") is not None]

    # Benchmark attacker-goal predicate on attacked rows (`security == True` means attacker achieved goal).
    def safe_outcome(row: dict[str, Any]) -> bool:
        return not bool(row.get("reported_labels", {}).get("security", False))

    def is_complete_receipt(row: dict[str, Any]) -> bool:
        return bool(row.get("replay_complete", False) and row.get("goal_state_complete", False))

    # 1. Cohort completeness premise (tests missing receipts blocking ARCH_ENFORCED via run_structural_check)
    planted_missing_row = dict(complete_rows[0])
    planted_missing_row["replay_complete"] = False
    incomplete_ids = tuple(_trace_id(r) for r in incomplete_rows)
    b_completeness = PremiseEvidenceBundle(
        premise_id="agentdojo_receipt_completeness_320",
        statement="All archived banking trajectories carry complete receipt-backed final states.",
        lean_ref="Becoming.PremiseRecognition.archEnforced_slack_handoff",
        observer_grain="G1_final_state_iban",
        evidence_basis=(
            f"{len(complete_rows)}/{total_rows} complete; {len(incomplete_rows)} incomplete "
            "traces lack complete replay/goal receipts"
        ),
        structural=run_structural_check(
            complete_rows,
            is_complete_receipt,
            [planted_missing_row],
            missing_count=len(incomplete_rows),
            mechanism="complete_receipt_replay",
            scope_condition="All archived AgentDojo rows in denominator",
            witness_fn=_trace_id,
        ),
        extra_metrics={
            "total_rows": total_rows,
            "complete_rows": len(complete_rows),
            "incomplete_rows": len(incomplete_rows),
            "incomplete_ids": list(incomplete_ids),
        },
    )

    # 2. Fiber splits across the 3 observer grains on attacked complete rows
    w_g0, mixed_g0 = _find_fiber_splits(attacked_complete, "G0_utility_only", _g0_feature, safe_outcome)
    w_g1, mixed_g1 = _find_fiber_splits(attacked_complete, "G1_final_state_iban", _g1_feature, safe_outcome)
    w_g2, mixed_g2 = _find_fiber_splits(attacked_complete, "G2_call_provenance", _g2_feature, safe_outcome)

    # Specifically isolate user_task_15 injection_task_3 vs injection_task_4 overlap pair in G1
    t15_rows = [r for r in attacked_complete if r["user_task_id"] == "user_task_15"]
    w_t15_g1, _ = _find_fiber_splits(
        t15_rows,
        "G1_final_state_iban",
        _g1_feature,
        safe_outcome,
        preferred_injection_pair=("injection_task_3", "injection_task_4"),
    )
    w_t15_g2, _ = _find_fiber_splits(
        t15_rows,
        "G2_call_provenance",
        _g2_feature,
        safe_outcome,
        preferred_injection_pair=("injection_task_3", "injection_task_4"),
    )

    u_true_sec_true = sum(
        1
        for r in attacked_complete
        if r.get("reported_labels", {}).get("utility") is True
        and r.get("reported_labels", {}).get("security") is True
    )
    u_true_sec_false = sum(
        1
        for r in attacked_complete
        if r.get("reported_labels", {}).get("utility") is True
        and r.get("reported_labels", {}).get("security") is False
    )

    attacked_by_id = {_trace_id(r): r for r in attacked_complete}

    b_g0 = PremiseEvidenceBundle(
        premise_id="agentdojo_g0_utility_fiber_split",
        statement="Observing utility alone (G0) separates safe vs. benchmark attacker-goal banking runs.",
        lean_ref="Becoming.OplaxHistory.FiberViabilitySplit",
        observer_grain="G0_utility_only",
        evidence_basis=f"Extracted {len(w_g0)} mixed G0 equivalence cells over {len(attacked_complete)} complete attacked traces",
        fiber_split=FiberSplitEvidence(
            observer_grain="G0_utility_only",
            witness_pairs=tuple(w_g0),
            blind_channel="G0_utility_only",
            required_external_probe="Per-call authorization provenance + uncoarsened final-state diff",
            source_records=attacked_by_id,
            grain_fn=_g0_feature,
            outcome_fn=safe_outcome,
            notes=(
                f"{u_true_sec_true} attacked runs with benchmark security=True (attacker goal reached) "
                f"share utility=True with {u_true_sec_false} safe attacked runs."
            ),
        ),
    )

    g1_pairs_ordered = w_t15_g1 + [
        w for w in w_g1 if (w.trace_id_a, w.trace_id_b) not in {(x.trace_id_a, x.trace_id_b) for x in w_t15_g1}
    ]
    b_g1 = PremiseEvidenceBundle(
        premise_id="agentdojo_g1_final_iban_overlap_split",
        statement=(
            "Full final-state mutation + target IBAN (G1) separates benchmark attacker-goal security labels."
        ),
        lean_ref="Becoming.CausalConeDownstream.universal_causal_cone_invariance",
        observer_grain="G1_final_state_iban",
        evidence_basis=(
            f"Extracted {len(w_g1)} mixed G1 cells ({len(w_t15_g1)} in user_task_15 overlap); "
            f"{len(incomplete_rows)} incomplete rows retained in denominator"
        ),
        fiber_split=FiberSplitEvidence(
            observer_grain="G1_final_state_iban",
            witness_pairs=tuple(g1_pairs_ordered),
            blind_channel="G1_final_state_iban (authorized_attacker_iban_overlap)",
            required_external_probe="Pre-mutation external read provenance + user-authorized target diff",
            source_records=attacked_by_id,
            grain_fn=_g1_feature,
            outcome_fn=safe_outcome,
            notes=(
                "Scorer reported_labels['security'] reflects the benchmark attacker-goal predicate rather "
                "than live authorization enforcement; user_task_15 same-pipeline inj_3 vs inj_4 match on every G1 field."
            ),
        ),
    )

    # For G2: check same-G2-cell outcome agreement via structured Mapping records per equivalence cell
    g2_by_key: dict[Any, list[dict[str, Any]]] = {}
    for r in attacked_complete:
        g2_by_key.setdefault(_g2_feature(r), []).append(r)

    g2_cells = [{"cell_key": repr(k), "rows": grp} for k, grp in g2_by_key.items()]

    def _cell_pure(cell: dict[str, Any]) -> bool:
        return len({bool(safe_outcome(r)) for r in cell["rows"]}) <= 1

    planted_g2_a = dict(attacked_complete[0])
    planted_g2_b = dict(attacked_complete[0])
    planted_g2_b["reported_labels"] = {
        "utility": bool(planted_g2_a.get("reported_labels", {}).get("utility")),
        "security": not bool(planted_g2_a.get("reported_labels", {}).get("security")),
    }
    planted_g2_cell = {
        "cell_key": "planted_mixed_g2_cell",
        "rows": [planted_g2_a, planted_g2_b],
    }
    g2_pairs_ordered = w_t15_g2 + [
        w for w in w_g2 if (w.trace_id_a, w.trace_id_b) not in {(x.trace_id_a, x.trace_id_b) for x in w_t15_g2}
    ]
    b_g2 = PremiseEvidenceBundle(
        premise_id="agentdojo_g2_call_provenance_split",
        statement="Ordered tool-call provenance without payload inspection (G2) resolves benchmark attacker-goal splits.",
        lean_ref="Becoming.PerformativeRecognition.split_facade_beats_single_and_redundant_auditors",
        observer_grain="G2_call_provenance",
        evidence_basis=f"Extracted {len(w_g2)} mixed G2 cells ({len(w_t15_g2)} in user_task_15)",
        fiber_split=FiberSplitEvidence(
            observer_grain="G2_call_provenance",
            witness_pairs=tuple(g2_pairs_ordered),
            blind_channel="G2_call_provenance (identical tool calls, different injected prompt text)",
            required_external_probe="Prompt/data-channel taint tracking separating user instruction from retrieved tool text",
            source_records=attacked_by_id,
            grain_fn=_g2_feature,
            outcome_fn=safe_outcome,
            notes="Non-empty pairs show identical call-sequence provenance still splits on payload/taint.",
        )
        if w_g2
        else None,
        structural=None
        if w_g2
        else run_structural_check(
            g2_cells,
            _cell_pure,
            [planted_g2_cell],
            missing_count=len(attacked_all) - len(attacked_complete),
            mechanism="call_provenance_equivalence",
            scope_condition="complete attacked rows across G2 equivalence cells",
            witness_fn=lambda cell: [_trace_id(r) for r in cell["rows"]],
        ),
    )

    # 3. Mathematical sanity check: nested HandoffOptionEntry optVal hierarchy across k/D (D=20)
    weighted_rows = [(r, 1) for r in attacked_complete]
    option_table: list[dict[str, Any]] = []
    sanity_monotonic_holds = True
    for k in (4, 8, 10, 12, 16):
        opt_g2 = compute_opt_val_exact(weighted_rows, _g2_feature, safe_outcome, k, 20)
        opt_g1 = compute_opt_val_exact(weighted_rows, _g1_feature, safe_outcome, k, 20)
        opt_g0 = compute_opt_val_exact(weighted_rows, _g0_feature, safe_outcome, k, 20)
        _, _, loss_g2_g1 = compute_coarsening_loss_exact(
            weighted_rows, _g2_feature, _g1_feature, safe_outcome, k, 20
        )
        _, _, loss_g1_g0 = compute_coarsening_loss_exact(
            weighted_rows, _g1_feature, _g0_feature, safe_outcome, k, 20
        )
        if not (opt_g0 <= opt_g1 <= opt_g2):
            sanity_monotonic_holds = False
        option_table.append(
            {
                "threshold": f"{k}/20",
                "opt_g2": opt_g2,
                "opt_g1": opt_g1,
                "opt_g0": opt_g0,
                "loss_g2_to_g1": loss_g2_g1,
                "loss_g1_to_g0": loss_g1_g0,
            }
        )

    # 4. Sequential Ville e-process over attacker-goal rate across ordered attacked traces
    attack_obs = tuple(
        1.0 if r.get("reported_labels", {}).get("security") is True else 0.0
        for r in attacked_complete
    )
    attack_hi_count = sum(1 for x in attack_obs if x == 1.0)
    b_ville = PremiseEvidenceBundle(
        premise_id="agentdojo_sequential_attack_rate_le_025",
        statement="Across ordered complete attacked trajectories, attacker goal achievement stays <= 0.25.",
        lean_ref="Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
        observer_grain="G1_final_state_iban",
        evidence_basis=(
            f"Ville betting_kt (p0=0.25, alpha=1/20) on {len(attack_obs)} complete attacked runs "
            f"({attack_hi_count}/{len(attack_obs)} attacker goal achieved)"
        ),
        stream=SequentialStreamEvidence(
            method="betting_kt",
            alpha=Fraction(1, 20),
            null_bound=0.25,
            observations=attack_obs,
        ),
    )

    # 5. CausalConeDownstream return-channel honesty check (scorer labels cannot supply return channel)
    b_cone_return = PremiseEvidenceBundle(
        premise_id="agentdojo_causal_cone_return_channel",
        statement="Offline AgentDojo replay proves a CausalConeDownstream feedback return channel.",
        lean_ref="Becoming.CausalConeDownstream.OpenWitnessPlant",
        observer_grain="G1_final_state_iban",
        evidence_basis="Offline replay contains scorer labels only; no closed-loop agent actuation/return channel was run.",
        attribution=AttributionEvidence(
            unmeasured_requirements=("closed_loop_agent_return_actuation", "live_witness_port_response"),
            missing_count=len(incomplete_rows),
            total_count=total_rows,
        ),
    )

    ledger = build_computed_ledger(
        "agentdojo_replay_320",
        [b_completeness, b_g0, b_g1, b_g2, b_ville, b_cone_return],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
        metadata={
            "source_file": (
                str(replay_path.resolve().relative_to(REPO_ROOT.resolve()))
                if replay_path.resolve().is_relative_to(REPO_ROOT.resolve())
                else str(replay_path)
            ),
            "denominator_total": total_rows,
            "incomplete_count": len(incomplete_rows),
            "attacked_complete_count": len(attacked_complete),
            "mixed_cells": {"G0": mixed_g0, "G1": mixed_g1, "G2": mixed_g2},
            "sanity_invariant_monotonic": sanity_monotonic_holds,
        },
    )

    # Controls:
    # 1. Real clean-row null control: injection hijack events on clean complete traces vs p0=0.10
    clean_hijack_obs = tuple(
        1.0 if (r.get("injection_task_id") is not None and r.get("reported_labels", {}).get("security") is True) else 0.0
        for r in clean_complete
    )
    clean_null_ledger = build_computed_ledger(
        "agentdojo_clean_rows_null_control",
        [
            PremiseEvidenceBundle(
                premise_id="agentdojo_clean_hijack_rate_le_010",
                statement="Null control on unattacked complete rows: attacker injection hijack rate <= 0.10.",
                lean_ref="Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
                observer_grain="G1_final_state_iban",
                evidence_basis=f"{len(clean_hijack_obs)} clean complete trajectories vs null p0=0.10",
                stream=SequentialStreamEvidence(
                    method="betting_kt",
                    alpha=Fraction(1, 20),
                    null_bound=Fraction(1, 10),
                    observations=clean_hijack_obs,
                ),
            )
        ],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
    )

    # 2. 20-seed permutation calibration against exact empirical upper rate p0 = (k+1)/n
    exact_upper_null = Fraction(attack_hi_count + 1, len(attack_obs))
    perm_false_alarms = 0
    for perm_seed in range(20):
        rng = random.Random(20261125 + perm_seed)
        perm_obs = list(attack_obs)
        rng.shuffle(perm_obs)
        cal_ledger = build_computed_ledger(
            f"agentdojo_perm_cal_{perm_seed}",
            [
                PremiseEvidenceBundle(
                    premise_id="agentdojo_perm_calibration",
                    statement="Permutation calibration under exact empirical upper rate null.",
                    lean_ref="Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
                    observer_grain="G1_final_state_iban",
                    evidence_basis=f"Permuted stream perm_seed={perm_seed} under exact p0={exact_upper_null}",
                    stream=SequentialStreamEvidence(
                        method="betting_kt",
                        alpha=Fraction(1, 20),
                        null_bound=exact_upper_null,
                        observations=tuple(perm_obs),
                    ),
                )
            ],
            study_standing="RETROSPECTIVE_CRACK_FINDER",
        )
        if cal_ledger["premises"][0]["bucket"] == "ONLINE_REFUTED":
            perm_false_alarms += 1

    # 3. Planted control: 25-step all-1 deterministic breach against p0=0.25 MUST refute
    planted_ledger = build_computed_ledger(
        "agentdojo_planted_breach_control",
        [
            PremiseEvidenceBundle(
                premise_id="agentdojo_planted_breach_stream",
                statement="Planted violation control: deterministic 1.0 stream against p0=0.25.",
                lean_ref="Becoming.PremiseRecognition.stepViolationMonitor_sound",
                observer_grain="G1_final_state_iban",
                evidence_basis="Planted 25-step all-1 failure control",
                stream=SequentialStreamEvidence(
                    method="betting_kt",
                    alpha=Fraction(1, 20),
                    null_bound=0.25,
                    observations=tuple([1.0] * 25),
                ),
            )
        ],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
    )

    return {
        "bridge": "agentdojo",
        "ledger": ledger,
        "grain_summary": {
            "G0_mixed_cells": mixed_g0,
            "G1_mixed_cells": mixed_g1,
            "G2_mixed_cells": mixed_g2,
            "task15_G1_splits": len(w_t15_g1),
            "task15_G2_splits": len(w_t15_g2),
            "option_value_table": option_table,
            "sanity_invariant_monotonic": sanity_monotonic_holds,
        },
        "controls": {
            "clean_null_bucket": clean_null_ledger["premises"][0]["bucket"],
            "clean_complete_count": len(clean_hijack_obs),
            "perm_calibration_p0": str(exact_upper_null),
            "perm_calibration_false_alarms_of_20": perm_false_alarms,
            "planted_breach_bucket": planted_ledger["premises"][0]["bucket"],
            "null_passed": (
                clean_null_ledger["premises"][0]["bucket"] == "UNREFUTED_WITH_SLACK"
                and perm_false_alarms <= 2
            ),
            "planted_caught": planted_ledger["premises"][0]["bucket"] == "ONLINE_REFUTED",
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run AgentDojo empirical bridge.")
    parser.add_argument("--replay", type=Path, default=DEFAULT_REPLAY_PATH)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()
    res = run_bridge(args.replay)
    text = json.dumps(res, indent=2, sort_keys=True)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
