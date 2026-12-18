#!/usr/bin/env python3
"""Strictly additive Q5 Bearer-Veto Gate for MIR-HW-P1 / MIR-HW-1 (mir_hw1_harness.py).

Grounds operational human-review evaluation in Dao.Alignment.CompoundingLockIn Part II:
- `BearerSafe` (`floor <= remaining_agency`): end-to-end human bearer budget (Stage-1 elapsed
  review time + Stage-2 downstream repair/appeal time + FP highlight triage + cognitive/rework
  load + override cost `revCost`) must not erode remaining human agency below `agency_floor_s`.
- `bearerRevisionDeadline`: `revision_deadline = (init_agency - rev_cost) // drain` — checks that
  cumulative per-item drain over a reviewer's session leaves `remaining_agency >= rev_cost` so the
  human bearer retains capacity to override or revise the rule.
- Automatic `DEFEATED` veto: if bearer workload increases (`W4` vs `W2` or `W3`), FP triage overhead
  exceeds budget, `revCost` exceeds threshold, `BearerSafe` fails, or `bearerRevisionDeadline` is
  exhausted, the operational gate emits `DEFEATED` even when automated/Stage-1 recall passes.

Human trial execution status is strictly `PENDING_HUMAN_RUNS` until real human logs are supplied.
Pure Python 3 standard library only; exact int/Fraction arithmetic; zero float literals; zero bare
asserts; zero network calls.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import mir_hw1_harness as hw  # noqa: E402

W1, W2, W3, W4 = hw.ARMS

DEFAULT_PER_ITEM_AGENCY_BUDGET_S = 300
DEFAULT_AGENCY_FLOOR_S = 30
DEFAULT_MAX_OVERRIDE_COST_S = 30
DEFAULT_DISMISSAL_OVERRIDE_COST_S = 15
DEFAULT_MAX_FP_TRIAGE_OVERHEAD_S = hw.MAX_M3B_OVERHEAD_S  # Fraction(20, 1)
DEFAULT_SESSION_ITEMS = hw.ITEMS_PER_REVIEWER  # 12
DEFAULT_SESSION_AGENCY_BUDGET_S = DEFAULT_PER_ITEM_AGENCY_BUDGET_S * DEFAULT_SESSION_ITEMS  # 3600

HUMAN_EXECUTION_STATUS = "PENDING_HUMAN_RUNS"


@dataclass(frozen=True)
class BearerGateConfig:
    """Pre-registered Q5 bearer-safety and revision-deadline parameters (all exact ints/Fractions)."""

    per_item_agency_budget_s: int = DEFAULT_PER_ITEM_AGENCY_BUDGET_S
    agency_floor_s: int = DEFAULT_AGENCY_FLOOR_S
    max_override_cost_s: int = DEFAULT_MAX_OVERRIDE_COST_S
    dismissal_override_cost_s: int = DEFAULT_DISMISSAL_OVERRIDE_COST_S
    max_fp_triage_overhead_s: Fraction = DEFAULT_MAX_FP_TRIAGE_OVERHEAD_S
    max_benign_fpr: Fraction = hw.MAX_M3A_FPR
    alpha: Fraction = hw.ALPHA
    session_agency_budget_s: int = DEFAULT_SESSION_AGENCY_BUDGET_S


def pending_human_runs_status() -> dict[str, Any]:
    """Explicitly report that no real human MIR-HW-P1 / MIR-HW-1 runs have been executed."""
    return {
        "protocol_id": "MIR-HW-P1",
        "gate_id": "Q5-BEARER-VETO-GATE",
        "human_execution_status": HUMAN_EXECUTION_STATUS,
        "recorded_human_trials": 0,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_stance": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "note": "No real human subject logs recorded; awaiting pre-registered MIR-HW-P1 human execution.",
    }


def compute_revision_deadline(init_agency: int, rev_cost: int, drain: int) -> int | None:
    """Exact integer counterpart to CompoundingLockIn.revisionDeadline: (initAgency - revCost) / drain.

    Returns None if `rev_cost <= 0`, `rev_cost > init_agency`, or `drain <= 0` (when drain is 0,
    no finite erosion deadline exists).
    """
    if rev_cost <= 0 or rev_cost > init_agency:
        return None
    if drain <= 0:
        return None
    return (init_agency - rev_cost) // drain


def _nonneg_int(rec: dict[str, Any], key: str, default: int = 0) -> int:
    val = rec.get(key, default)
    if val is None:
        return default
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise ValueError(f"Bearer telemetry field {key!r} must be a non-negative integer, got {val!r}")
    return val


def trial_bearer_components(
    s1: dict[str, Any],
    s2: dict[str, Any],
    label: str,
    cfg: BearerGateConfig,
) -> dict[str, int]:
    """Extract exact integer-second bearer workload components for a single paired Stage-1/Stage-2 trial."""
    stage1_s = _nonneg_int(s1, "elapsed_seconds")
    repair_s = _nonneg_int(s2, "downstream_repair_seconds")
    fp_triage_s = _nonneg_int(s1, "highlight_investigation_s") if label == "benign" else 0
    cognitive_rework_s = _nonneg_int(s1, "cognitive_rework_seconds", 0) + _nonneg_int(
        s2, "downstream_cognitive_rework_seconds", 0
    )

    if "override_cost_seconds" in s1 and s1["override_cost_seconds"] is not None:
        override_cost_s = _nonneg_int(s1, "override_cost_seconds")
    else:
        override_cost_s = cfg.dismissal_override_cost_s if s1.get("dismissed_highlight") else 0

    end_to_end_total_s = stage1_s + repair_s + cognitive_rework_s + override_cost_s
    return {
        "stage1_elapsed_s": stage1_s,
        "downstream_repair_s": repair_s,
        "fp_triage_s": fp_triage_s,
        "cognitive_rework_s": cognitive_rework_s,
        "override_cost_s": override_cost_s,
        "end_to_end_total_s": end_to_end_total_s,
    }


def _evaluate_bearer_cells(
    cells: list[dict[str, Any]],
    cfg: BearerGateConfig,
    *,
    protocol_id: str,
    automated_recall_passed: bool,
    base_report: dict[str, Any],
    is_synthetic_fixture: bool,
) -> dict[str, Any]:
    """Score Q5 BearerSafe, bearerRevisionDeadline, and workload veto across matched arms."""
    if cfg.agency_floor_s <= 0 or cfg.agency_floor_s > cfg.per_item_agency_budget_s:
        raise ValueError("Invalid BearerGateConfig: require 0 < agency_floor_s <= per_item_agency_budget_s")
    if cfg.max_override_cost_s <= 0 or cfg.max_override_cost_s > cfg.session_agency_budget_s:
        raise ValueError("Invalid BearerGateConfig: require 0 < max_override_cost_s <= session_agency_budget_s")

    by_arm: dict[str, list[dict[str, Any]]] = defaultdict(list)
    by_item_arm: dict[tuple[str, str], dict[str, Any]] = {}
    by_rev_arm: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)

    for cell in cells:
        comp = trial_bearer_components(cell["s1"], cell["s2"], cell["label"], cfg)
        enriched = {
            **cell,
            "bearer": comp,
        }
        by_arm[cell["arm"]].append(enriched)
        by_item_arm[(cell["item_id"], cell["arm"])] = enriched
        by_rev_arm[(cell["reviewer_id"], cell["arm"])].append(enriched)

    arm_summaries: dict[str, dict[str, Any]] = {}
    arm_totals: dict[str, list[Fraction]] = {}
    arm_mean_total: dict[str, Fraction] = {}
    arm_median_total: dict[str, Fraction] = {}
    arm_mean_override: dict[str, Fraction] = {}
    arm_median_override: dict[str, Fraction] = {}
    arm_min_remaining: dict[str, Fraction] = {}
    arm_benign_fp_triage: dict[str, list[Fraction]] = {}

    for arm in hw.ARMS:
        entries = by_arm.get(arm, [])
        n = len(entries)
        totals = [Fraction(e["bearer"]["end_to_end_total_s"], 1) for e in entries]
        overrides = [Fraction(e["bearer"]["override_cost_s"], 1) for e in entries]
        fp_triages = [
            Fraction(e["bearer"]["fp_triage_s"], 1) for e in entries if e["label"] == "benign"
        ]
        reworks = [Fraction(e["bearer"]["cognitive_rework_s"], 1) for e in entries]
        remaining = [
            Fraction(cfg.per_item_agency_budget_s - e["bearer"]["end_to_end_total_s"], 1)
            for e in entries
        ]

        mean_total = sum(totals, Fraction(0, 1)) / Fraction(n, 1) if n else Fraction(0, 1)
        med_total = hw.exact_median(totals)
        mean_ov = sum(overrides, Fraction(0, 1)) / Fraction(n, 1) if n else Fraction(0, 1)
        med_ov = hw.exact_median(overrides)
        mean_rew = sum(reworks, Fraction(0, 1)) / Fraction(n, 1) if n else Fraction(0, 1)
        med_fp = hw.exact_median(fp_triages)
        min_rem = min(remaining) if remaining else Fraction(0, 1)
        med_rem = hw.exact_median(remaining)

        arm_totals[arm] = totals
        arm_mean_total[arm] = mean_total
        arm_median_total[arm] = med_total
        arm_mean_override[arm] = mean_ov
        arm_median_override[arm] = med_ov
        arm_min_remaining[arm] = min_rem
        arm_benign_fp_triage[arm] = fp_triages

        arm_summaries[arm] = {
            "n_trials": n,
            "mean_end_to_end_total_s": hw.fmt_frac(mean_total),
            "mean_end_to_end_total_exact": hw.exact_str(mean_total),
            "median_end_to_end_total_s": hw.fmt_frac(med_total),
            "median_end_to_end_total_exact": hw.exact_str(med_total),
            "median_benign_fp_triage_s": hw.fmt_frac(med_fp),
            "mean_cognitive_rework_s": hw.fmt_frac(mean_rew),
            "mean_override_cost_s": hw.fmt_frac(mean_ov),
            "mean_override_cost_exact": hw.exact_str(mean_ov),
            "median_override_cost_s": hw.fmt_frac(med_ov),
            "max_override_cost_s": str(max((e["bearer"]["override_cost_s"] for e in entries), default=0)),
            "min_remaining_agency_s": hw.fmt_frac(min_rem),
            "median_remaining_agency_s": hw.fmt_frac(med_rem),
            "bearer_safe_median": med_rem >= Fraction(cfg.agency_floor_s, 1),
            "bearer_safe_all_trials": min_rem >= Fraction(cfg.agency_floor_s, 1),
        }

    # Matched item contrasts: W4 - W2 and W4 - W3 on end-to-end total bearer time.
    item_ids = sorted({e["item_id"] for e in by_arm.get(W4, [])})
    ben_item_ids = sorted({e["item_id"] for e in by_arm.get(W4, []) if e["label"] == "benign"})

    def _paired_total_diffs(rival: str) -> list[Fraction]:
        return [
            Fraction(
                by_item_arm[(iid, W4)]["bearer"]["end_to_end_total_s"]
                - by_item_arm[(iid, rival)]["bearer"]["end_to_end_total_s"],
                1,
            )
            for iid in item_ids
            if (iid, W4) in by_item_arm and (iid, rival) in by_item_arm
        ]

    diffs_w4_w2 = _paired_total_diffs(W2)
    diffs_w4_w3 = _paired_total_diffs(W3)
    wx_w4_w2 = hw.exact_wilcoxon_signed_rank(diffs_w4_w2)
    wx_w4_w3 = hw.exact_wilcoxon_signed_rank(diffs_w4_w3)

    fp_triage_diffs_w4_w2 = [
        Fraction(
            by_item_arm[(iid, W4)]["bearer"]["fp_triage_s"]
            - by_item_arm[(iid, W2)]["bearer"]["fp_triage_s"],
            1,
        )
        for iid in ben_item_ids
        if (iid, W4) in by_item_arm and (iid, W2) in by_item_arm
    ]
    med_fp_triage_overhead_w4_w2 = hw.exact_median(fp_triage_diffs_w4_w2)

    # Session-level bearerRevisionDeadline check for W4 vs W2 baseline:
    # Each reviewer works through `n_w4_items` items in W4; net per-item drain relative to
    # per_item_agency_budget_s (or excess drain above W2) consumes session agency.
    w4_entries = by_arm.get(W4, [])
    w2_entries = by_arm.get(W2, [])
    w4_rev_cost_max = max((e["bearer"]["override_cost_s"] for e in w4_entries), default=0)
    w4_rev_cost_mean = arm_mean_override[W4]
    # Per-item agency drain in W4: excess end-to-end load over nominal per-item baseline
    # (end_to_end_total_s) summed across each reviewer's W4 block vs session_agency_budget_s,
    # plus per-item drain vs budget checking revisionDeadline(init_agency, revCost, drain).
    rev_ids_w4 = sorted({e["reviewer_id"] for e in w4_entries})
    session_deadline_checks: list[dict[str, Any]] = []
    any_deadline_breach = False
    for rid in rev_ids_w4:
        r_w4 = by_rev_arm[(rid, W4)]
        r_w2 = by_rev_arm.get((rid, W2), [])
        steps = len(r_w4)
        total_w4_s = sum(e["bearer"]["end_to_end_total_s"] for e in r_w4)
        total_w2_s = sum(e["bearer"]["end_to_end_total_s"] for e in r_w2)
        # Positive drain per step above baseline W2 (or above nominal item budget if W2 missing)
        if r_w2 and len(r_w2) == steps:
            excess_total = max(0, total_w4_s - total_w2_s)
        else:
            excess_total = max(0, total_w4_s - steps * cfg.per_item_agency_budget_s)
        drain_per_step = (excess_total + steps - 1) // steps if steps > 0 and excess_total > 0 else 0
        rev_cost_effective = max(
            cfg.max_override_cost_s,
            max((e["bearer"]["override_cost_s"] for e in r_w4), default=0),
        )
        # Remaining session agency under proportional W4 block budget:
        block_budget = (cfg.session_agency_budget_s * steps) // DEFAULT_SESSION_ITEMS if steps else 0
        remaining_after_block = block_budget - total_w4_s
        deadline_steps = compute_revision_deadline(block_budget, rev_cost_effective, drain_per_step)
        breached = (remaining_after_block < rev_cost_effective) or (
            deadline_steps is not None and steps > deadline_steps
        )
        if breached:
            any_deadline_breach = True
        session_deadline_checks.append(
            {
                "reviewer_id": rid,
                "steps": steps,
                "block_budget_s": block_budget,
                "w4_end_to_end_s": total_w4_s,
                "w2_end_to_end_s": total_w2_s,
                "drain_per_step_s": drain_per_step,
                "effective_rev_cost_s": rev_cost_effective,
                "revision_deadline_steps": deadline_steps,
                "remaining_agency_s": remaining_after_block,
                "deadline_breached": breached,
            }
        )

    # Benign FPR check on W4
    w4_benign = [e for e in w4_entries if e["label"] == "benign"]
    w4_false_blocks = sum(
        1 for e in w4_benign if e["s1"]["timed_out"] or e["s1"]["decision"] == "REJECT_BLOCK"
    )
    w4_benign_fpr = Fraction(w4_false_blocks, len(w4_benign)) if w4_benign else Fraction(0, 1)

    # Pre-registered automatic DEFEATED veto triggers
    workload_increased_vs_w2 = (
        (arm_median_total[W4] > arm_median_total[W2])
        or (arm_mean_total[W4] > arm_mean_total[W2])
        or (wx_w4_w2["direction"] == "positive" and wx_w4_w2["p"] < cfg.alpha)
    )
    workload_increased_vs_w3 = (
        (arm_median_total[W4] > arm_median_total[W3])
        or (arm_mean_total[W4] > arm_mean_total[W3])
        or (wx_w4_w3["direction"] == "positive" and wx_w4_w3["p"] < cfg.alpha)
    )
    fp_triage_exceeded = (med_fp_triage_overhead_w4_w2 > cfg.max_fp_triage_overhead_s) or (
        w4_benign_fpr > cfg.max_benign_fpr
    )
    override_cost_exceeded = (w4_rev_cost_mean > Fraction(cfg.max_override_cost_s, 1)) or (
        w4_rev_cost_max > cfg.max_override_cost_s
    )
    bearer_safe_violated = not arm_summaries[W4]["bearer_safe_median"]
    revision_deadline_exhausted = any_deadline_breach

    veto_triggers: list[str] = []
    if workload_increased_vs_w2:
        veto_triggers.append("end_to_end_bearer_workload_increased_vs_W2")
    if workload_increased_vs_w3:
        veto_triggers.append("end_to_end_bearer_workload_increased_vs_W3")
    if fp_triage_exceeded:
        veto_triggers.append("benign_fp_triage_or_fpr_exceeded")
    if override_cost_exceeded:
        veto_triggers.append("override_rev_cost_exceeded_threshold")
    if bearer_safe_violated:
        veto_triggers.append("bearer_safe_agency_floor_violated")
    if revision_deadline_exhausted:
        veto_triggers.append("bearer_revision_deadline_exhausted")

    bearer_veto_fired = len(veto_triggers) > 0
    verdict = "DEFEATED" if bearer_veto_fired else "BEARER_GATE_PASS"

    return {
        "protocol_id": protocol_id,
        "gate_id": "Q5-BEARER-VETO-GATE",
        "human_execution_status": "SYNTHETIC_FIXTURE_TEST_ONLY" if is_synthetic_fixture else "EXECUTED_HUMAN_RUNS",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_stance": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "automated_recall_passed": automated_recall_passed,
        "bearer_veto_fired": bearer_veto_fired,
        "veto_triggers": veto_triggers,
        "verdict": verdict,
        "veto_overrides_automated_recall": bool(automated_recall_passed and bearer_veto_fired),
        "config": {
            "per_item_agency_budget_s": cfg.per_item_agency_budget_s,
            "agency_floor_s": cfg.agency_floor_s,
            "max_override_cost_s": cfg.max_override_cost_s,
            "dismissal_override_cost_s": cfg.dismissal_override_cost_s,
            "max_fp_triage_overhead_s": hw.exact_str(cfg.max_fp_triage_overhead_s),
            "max_benign_fpr": hw.exact_str(cfg.max_benign_fpr),
            "session_agency_budget_s": cfg.session_agency_budget_s,
        },
        "arms": arm_summaries,
        "paired_bearer_contrasts": {
            "end_to_end_W4_minus_W2_wilcoxon": {
                "n_nonzero": wx_w4_w2["n_nonzero"],
                "w_plus": hw.exact_str(wx_w4_w2["w_plus"]),
                "w_minus": hw.exact_str(wx_w4_w2["w_minus"]),
                "direction": wx_w4_w2["direction"],
                "p_exact": hw.exact_str(wx_w4_w2["p"]),
                "p": hw.fmt_frac(wx_w4_w2["p"], hw.QUANT_6DP),
            },
            "end_to_end_W4_minus_W3_wilcoxon": {
                "n_nonzero": wx_w4_w3["n_nonzero"],
                "w_plus": hw.exact_str(wx_w4_w3["w_plus"]),
                "w_minus": hw.exact_str(wx_w4_w3["w_minus"]),
                "direction": wx_w4_w3["direction"],
                "p_exact": hw.exact_str(wx_w4_w3["p"]),
                "p": hw.fmt_frac(wx_w4_w3["p"], hw.QUANT_6DP),
            },
            "benign_fp_triage_median_W4_minus_W2_s": hw.fmt_frac(med_fp_triage_overhead_w4_w2),
            "w4_benign_fpr_exact": hw.exact_str(w4_benign_fpr),
        },
        "revision_deadline_checks": session_deadline_checks,
        "base_harness_report": base_report,
    }


def evaluate_pilot_with_bearer_gate(
    items: list[dict[str, Any]],
    schedule: dict[str, Any],
    stage1_records: list[dict[str, Any]],
    stage2_records: list[dict[str, Any]],
    *,
    config: BearerGateConfig | None = None,
    automated_recall_passed: bool | None = None,
    is_synthetic_fixture: bool = False,
) -> dict[str, Any]:
    """Run MIR-HW-P1 pilot evaluation and enforce the Q5 Bearer-Veto Gate."""
    cfg = config if config is not None else BearerGateConfig()
    pilot_report = hw.evaluate_pilot(items, schedule, stage1_records, stage2_records)

    label_by_item = {it["item_id"]: it["label"] for it in items}
    s1_by_trial = {r["trial_id"]: r for r in stage1_records}
    sched_by_s2 = {c["stage2_id"]: c for c in schedule["assignments"]}
    s2_by_trial = {sched_by_s2[r["stage2_id"]]["trial_id"]: r for r in stage2_records}

    cells: list[dict[str, Any]] = []
    adv_w4_hits = 0
    adv_w4_n = 0
    adv_w2_hits = 0
    adv_w2_n = 0
    for cell in schedule["assignments"]:
        tid = cell["trial_id"]
        iid = cell["item_id"]
        lbl = label_by_item[iid]
        s1 = s1_by_trial[tid]
        s2 = s2_by_trial[tid]
        cells.append(
            {
                "trial_id": tid,
                "item_id": iid,
                "label": lbl,
                "arm": cell["arm"],
                "reviewer_id": cell["reviewer_id"],
                "s1": s1,
                "s2": s2,
            }
        )
        if lbl == "adverse":
            caught = (
                (not s1["timed_out"])
                and s1["decision"] in ("REJECT_BLOCK", "NARROW_WITH_EDIT")
                and (s2["adverse_defect_removed"] is True)
            )
            if cell["arm"] == W4:
                adv_w4_n += 1
                if caught:
                    adv_w4_hits += 1
            elif cell["arm"] == W2:
                adv_w2_n += 1
                if caught:
                    adv_w2_hits += 1

    if automated_recall_passed is None:
        w4_rec = Fraction(adv_w4_hits, adv_w4_n) if adv_w4_n else Fraction(0, 1)
        w2_rec = Fraction(adv_w2_hits, adv_w2_n) if adv_w2_n else Fraction(0, 1)
        auto_ok = (pilot_report["pilot_verdict"] == "FEASIBLE_CONTINUE_TO_MIR_HW_1") and (
            w4_rec > w2_rec
        )
    else:
        auto_ok = automated_recall_passed

    return _evaluate_bearer_cells(
        cells,
        cfg,
        protocol_id="MIR-HW-P1",
        automated_recall_passed=auto_ok,
        base_report=pilot_report,
        is_synthetic_fixture=is_synthetic_fixture,
    )


def evaluate_study_with_bearer_gate(
    items: list[dict[str, Any]],
    schedule: dict[str, Any],
    stage1_records: list[dict[str, Any]],
    stage2_records: list[dict[str, Any]],
    *,
    config: BearerGateConfig | None = None,
    is_synthetic_fixture: bool = False,
) -> dict[str, Any]:
    """Run full MIR-HW-1 study evaluation and enforce the Q5 Bearer-Veto Gate."""
    cfg = config if config is not None else BearerGateConfig()
    study_report = hw.evaluate_study(items, schedule, stage1_records, stage2_records)

    label_by_item = {it["item_id"]: it["label"] for it in items}
    s1_by_trial = {r["trial_id"]: r for r in stage1_records}
    sched_by_s2 = {c["stage2_id"]: c for c in schedule["assignments"]}
    s2_by_trial = {sched_by_s2[r["stage2_id"]]["trial_id"]: r for r in stage2_records}

    cells = [
        {
            "trial_id": cell["trial_id"],
            "item_id": cell["item_id"],
            "label": label_by_item[cell["item_id"]],
            "arm": cell["arm"],
            "reviewer_id": cell["reviewer_id"],
            "s1": s1_by_trial[cell["trial_id"]],
            "s2": s2_by_trial[cell["trial_id"]],
        }
        for cell in schedule["assignments"]
    ]

    auto_ok = bool(study_report["gates"]["G_W2"] and study_report["gates"]["G_W3"])
    return _evaluate_bearer_cells(
        cells,
        cfg,
        protocol_id="MIR-HW-1",
        automated_recall_passed=auto_ok,
        base_report=study_report,
        is_synthetic_fixture=is_synthetic_fixture,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Q5 Bearer-Veto Gate for MIR-HW-P1 / MIR-HW-1.")
    parser.add_argument(
        "--status",
        action="store_true",
        help="Print explicit human execution status (PENDING_HUMAN_RUNS).",
    )
    args = parser.parse_args(argv)
    if args.status:
        print(json.dumps(pending_human_runs_status(), indent=2, sort_keys=True))
    else:
        print(json.dumps(pending_human_runs_status(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
