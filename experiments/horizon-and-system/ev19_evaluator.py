"""EV19 Stage 2 Freeze Verifier & Synthetic Rival-Discriminating Dry-Run Evaluator.

CRITICAL RULE 2 & RULE 7 GUARANTEE:
- Opens ZERO external biological datasets (`data_opened: false` in `FREEZE-SPEC.json`).
- Uses ONLY deterministic synthetic trajectories to verify the pre-registered scoring math,
  rival discrimination checks (`R1_PriceSelectionSign`, `R2_DensityOnlyAllee`), deliberate
  defeat detection, and `daoli-trace-v1` + live `Op 14` WASM provenance.
- Pure Python 3.11+ stdlib (`-B -O -W error` safe): ZERO bare `assert`, ZERO floats.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
CONVERGENCE_DIR = REPO_ROOT / "experiments" / "convergence-crucible"

for _p in (str(REPO_ROOT), str(CONVERGENCE_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from daoli import alignment_bus as bus  # noqa: E402
from daoli import object_lineage as lineage  # noqa: E402
from daoli.semantic_compiler.situation import Coupling, Locus, UnfoldingState  # noqa: E402
from resident_guard import (  # noqa: E402
    ResidentCrucibleGuard,
    require,
    to_frac,
    verify_frozen_kernel_integrity,
    write_exact_receipt,
)

FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"


def rat_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def ceil_div_pos(num: Fraction, den: Fraction) -> int:
    """Exact integer ceiling ceil(num / den) for non-negative num and positive den."""
    require(den > 0, f"Expected positive denominator in ceil_div_pos, got {den}")
    if num <= 0:
        return 0
    ratio = num / den
    whole = ratio.numerator // ratio.denominator
    return whole if (ratio.numerator % ratio.denominator == 0) else whole + 1


def verify_freeze_spec(spec_path: Path = FREEZE_SPEC_PATH) -> dict[str, Any]:
    """Verify `FREEZE-SPEC.json` has zero floats, data_opened==False, and return SHA-256."""
    raw_bytes = spec_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode("utf-8"))
    bus.sanitize_no_floats(data, spec_path.name)
    require(data.get("schema") == "ev19-stage2-freeze-v1", f"Unexpected schema: {data.get('schema')!r}")
    require(data.get("data_opened") is False, "Rule 2 violation: FREEZE-SPEC.json must mark data_opened=false")
    require(data.get("data_downloaded") is False, "Rule 7 violation: data_downloaded must be false")
    require(
        data.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "FW1 missing overall_certification in FREEZE-SPEC.json",
    )
    return {
        "ok": True,
        "sha256": sha256,
        "bytes": len(raw_bytes),
        "spec": data,
    }


@dataclass(frozen=True)
class SyntheticCohortRow:
    """Pre-registered trajectory row over exact Fractions (`survive` outcome)."""

    row_id: str
    fold: str  # "calibration" or "heldout"
    dilution_D: Fraction
    n0: Fraction
    f0: Fraction
    delta_f_cheat: Fraction
    draw_excess: Fraction
    actual_survive: bool
    observed_break_day: int | None


def calibrate_thresholds(cal_rows: Sequence[SyntheticCohortRow]) -> tuple[dict[Fraction, Fraction], dict[Fraction, Fraction]]:
    """Calibrate equal-budget single-scalar thresholds per D: N_need(D) for M_H and N_crit(D) for R2."""
    by_d: dict[Fraction, list[SyntheticCohortRow]] = {}
    for r in cal_rows:
        by_d.setdefault(r.dilution_D, []).append(r)

    n_need: dict[Fraction, Fraction] = {}
    n_crit: dict[Fraction, Fraction] = {}
    for d_val, group in sorted(by_d.items()):
        # Choose midpoint between max collapsing (f0*N0) and min surviving (f0*N0)
        coop_surv = [r.f0 * r.n0 for r in group if r.actual_survive]
        coop_coll = [r.f0 * r.n0 for r in group if not r.actual_survive]
        if coop_surv and coop_coll:
            n_need[d_val] = (max(coop_coll) + min(coop_surv)) / Fraction(2, 1)
        elif coop_surv:
            n_need[d_val] = min(coop_surv) / Fraction(2, 1)
        else:
            n_need[d_val] = max(coop_coll) * Fraction(2, 1)

        tot_surv = [r.n0 for r in group if r.actual_survive]
        tot_coll = [r.n0 for r in group if not r.actual_survive]
        if tot_surv and tot_coll:
            n_crit[d_val] = (max(tot_coll) + min(tot_surv)) / Fraction(2, 1)
        elif tot_surv:
            n_crit[d_val] = min(tot_surv) / Fraction(2, 1)
        else:
            n_crit[d_val] = max(tot_coll) * Fraction(2, 1)
    return n_need, n_crit


def balanced_accuracy(y_true: Sequence[bool], y_pred: Sequence[bool]) -> Fraction:
    """Exact balanced accuracy = (TPR + TNR) / 2 over Fractions."""
    require(len(y_true) == len(y_pred) and len(y_true) > 0, "Empty or mismatched prediction vectors")
    pos_tot = sum(1 for t in y_true if t)
    neg_tot = sum(1 for t in y_true if not t)
    require(pos_tot > 0 and neg_tot > 0, "Balanced accuracy requires both surviving and collapsing classes")
    tp = sum(1 for t, p in zip(y_true, y_pred) if t and p)
    tn = sum(1 for t, p in zip(y_true, y_pred) if (not t) and (not p))
    tpr = Fraction(tp, pos_tot)
    tnr = Fraction(tn, neg_tot)
    return (tpr + tnr) / Fraction(2, 1)


def score_frozen_protocol(
    cal_rows: Sequence[SyntheticCohortRow],
    heldout_rows: Sequence[SyntheticCohortRow],
    spec: Mapping[str, Any],
) -> dict[str, Any]:
    """Evaluate calibration + heldout rows against frozen predictions P1..P4."""
    n_need_map, n_crit_map = calibrate_thresholds(cal_rows)
    y_true = [r.actual_survive for r in heldout_rows]

    pred_mh: list[bool] = []
    pred_r1: list[bool] = []
    pred_r2: list[bool] = []
    horizon_hits = 0
    collapsers = 0
    surv_pos_cheat = 0
    surv_tot = 0
    coll_pos_cheat = 0

    for r in heldout_rows:
        n_need = n_need_map[r.dilution_D]
        n_crit = n_crit_map[r.dilution_D]
        m_eff = r.f0 * r.n0 - n_need
        mh_surv = m_eff >= 0
        r1_surv = not (r.delta_f_cheat > 0)
        r2_surv = r.n0 >= n_crit

        pred_mh.append(mh_surv)
        pred_r1.append(r1_surv)
        pred_r2.append(r2_surv)

        if r.actual_survive:
            surv_tot += 1
            if r.delta_f_cheat > 0:
                surv_pos_cheat += 1
        else:
            collapsers += 1
            if r.delta_f_cheat > 0:
                coll_pos_cheat += 1
            t_bound = ceil_div_pos(r.f0 * r.n0, r.draw_excess if r.draw_excess > 0 else Fraction(1, 10))
            if r.observed_break_day is not None and r.observed_break_day <= t_bound:
                horizon_hits += 1

    ba_mh = balanced_accuracy(y_true, pred_mh)
    ba_r1 = balanced_accuracy(y_true, pred_r1)
    ba_r2 = balanced_accuracy(y_true, pred_r2)

    p1_cfg = spec["frozen_predictions"]["P1_selection_sign_blindness_vs_R1"]
    p2_cfg = spec["frozen_predictions"]["P2_coupled_support_vs_R2_density_only"]
    p3_cfg = spec["frozen_predictions"]["P3_crossing_horizon_upper_bound"]

    surv_pos_rate = Fraction(surv_pos_cheat, max(surv_tot, 1))
    coll_pos_rate = Fraction(coll_pos_cheat, max(collapsers, 1))
    p1_adv = ba_mh - ba_r1
    p1_pass = (
        surv_pos_rate >= to_frac(p1_cfg["min_positive_share_in_survivors"])
        and coll_pos_rate >= to_frac(p1_cfg["min_positive_share_in_collapsers"])
        and p1_adv >= to_frac(p1_cfg["min_bal_acc_advantage_over_R1"])
    )

    p2_adv = ba_mh - ba_r2
    if p2_adv >= to_frac(p2_cfg["min_bal_acc_advantage_over_R2"]):
        p2_verdict = "PASS"
    elif p2_adv > -to_frac(p2_cfg["min_bal_acc_advantage_over_R2"]):
        p2_verdict = "EQUIVALENT_NO_GAIN"
    else:
        p2_verdict = "DEFEATED"

    horizon_cov = Fraction(horizon_hits, max(collapsers, 1))
    p3_verdict = "PASS" if horizon_cov >= to_frac(p3_cfg["min_horizon_coverage"]) else "DEFEATED"

    return {
        "calibration_n_need": {rat_str(k): rat_str(v) for k, v in n_need_map.items()},
        "calibration_n_crit": {rat_str(k): rat_str(v) for k, v in n_crit_map.items()},
        "heldout_count": len(heldout_rows),
        "bal_acc_M_H": rat_str(ba_mh),
        "bal_acc_R1_PriceSelectionSign": rat_str(ba_r1),
        "bal_acc_R2_DensityOnlyAllee": rat_str(ba_r2),
        "p1_verdict": "PASS" if p1_pass else "DEFEATED",
        "p1_advantage_over_R1": rat_str(p1_adv),
        "p1_survivor_pos_cheat_share": rat_str(surv_pos_rate),
        "p1_collapser_pos_cheat_share": rat_str(coll_pos_rate),
        "p2_verdict": p2_verdict,
        "p2_advantage_over_R2": rat_str(p2_adv),
        "p3_verdict": p3_verdict,
        "p3_horizon_coverage": rat_str(horizon_cov),
        "p4_r3_expected_status": "EQUIVALENT_MECHANISTIC_SUMMARY_NOT_SUPERIOR",
    }


def _build_synthetic_rows(*, force_defeat: bool = False) -> tuple[list[SyntheticCohortRow], list[SyntheticCohortRow]]:
    """Build deterministic purely synthetic dry-run cohorts (zero real data touched)."""
    # Dilution regimes calibrated at D=100 (N_need = 30) and D=200 (N_need = 50)
    cal: list[SyntheticCohortRow] = []
    held: list[SyntheticCohortRow] = []

    for d_val, n_need_true in ((Fraction(100, 1), Fraction(30, 1)), (Fraction(200, 1), Fraction(50, 1))):
        # Calibration slice (f0=1/2 -> survives at N0=80 (40>=30) or 120 (60>=50); collapses at N0=40 or 80)
        cal.extend([
            SyntheticCohortRow(f"cal_{d_val.numerator}_s1", "calibration", d_val, n_need_true * Fraction(5, 2), Fraction(1, 2), Fraction(1, 20), Fraction(2, 1), True, None),
            SyntheticCohortRow(f"cal_{d_val.numerator}_c1", "calibration", d_val, n_need_true * Fraction(3, 2), Fraction(1, 2), Fraction(1, 10), Fraction(10, 1), False, 2),
        ])

        # Held-out matched-N0 / varied-f0 pairs + positive cheater selection in BOTH survivors and collapsers
        # At matched N0 = 100 (or 160 for D=200):
        #   - high f0 = 3/4 -> f0 * N0 > N_need -> SURVIVE even though delta_f_cheat = +1/20 > 0 (R1 wrong!)
        #   - low  f0 = 1/5 -> f0 * N0 < N_need -> COLLAPSE even though N0 matches surviving cohort (R2 wrong!)
        n_matched = n_need_true * Fraction(10, 3)  # 100 for D=100, 500/3 for D=200
        for idx, (f0_val, cheat_df) in enumerate((
            (Fraction(3, 4), Fraction(1, 20)),
            (Fraction(4, 5), Fraction(1, 25)),
            (Fraction(3, 5), Fraction(1, 50)),
            (Fraction(1, 5), Fraction(3, 20)),
            (Fraction(1, 4), Fraction(1, 10)),
            (Fraction(1, 6), Fraction(1, 8)),
        )):
            m_eff = f0_val * n_matched - n_need_true
            surv = (not (m_eff >= 0)) if force_defeat else (m_eff >= 0)
            draw_ex = Fraction(15, 1) if d_val == 100 else Fraction(25, 1)
            obs_day = None if surv else (99 if force_defeat else max(1, ceil_div_pos(f0_val * n_matched, draw_ex) - 1))
            held.append(
                SyntheticCohortRow(
                    row_id=f"held_{d_val.numerator}_{idx}",
                    fold="heldout",
                    dilution_D=d_val,
                    n0=n_matched,
                    f0=f0_val,
                    delta_f_cheat=cheat_df,
                    draw_excess=draw_ex,
                    actual_survive=surv,
                    observed_break_day=obs_day,
                )
            )
    return cal, held


def emit_ev19_daoli_trace(*, verify_wasm: bool = True) -> dict[str, Any]:
    """Wrap the EV19 yeast ecological guard as an ObservableObject + StepLedger (`Op 14` WASM)."""
    init_state = UnfoldingState(
        state_id="s0",
        loci=(
            ("cooperator_SUC2", Locus(locus_id="cooperator_SUC2", kind="producer", allowed_transitions=("hydrolyze_sucrose", "observe"))),
            ("glucose_pool", Locus(locus_id="glucose_pool", kind="shared_condition", allowed_transitions=("renew", "dilute"))),
            ("suc2_cheater", Locus(locus_id="suc2_cheater", kind="drawer", allowed_transitions=("consume", "compete"))),
        ),
        couplings=(
            Coupling(observer_locus="cooperator_SUC2", observed_locus="glucose_pool"),
        ),
    )
    obj = lineage.ObservableObject(
        object_id="ev19_yeast_sanchez_gore_2013_dryrun",
        domain="ev19_yeast_eco_evo_dryrun",
        state=init_state,
        stratum="S2",
        observation_family=(
            lineage.ObservationSpec("f0_n0_coop_mass", "cooperator_SUC2", "glucose_pool", ("f0_n0_coop_mass",), "pi_coop_support", "S2"),
            lineage.ObservationSpec("delta_f_cheat", "cooperator_SUC2", "suc2_cheater", ("delta_f_cheat",), "pi_price_sign", "S2"),
        ),
        support_channels=(
            lineage.SupportChannelSpec(
                source_locus="cooperator_SUC2",
                sink_locus="glucose_pool",
                channel="extracellular_glucose",
                capacity=Fraction(100, 1),
                initial_reserve=Fraction(75, 1),
                floor=Fraction(30, 1),
            ),
        ),
        loci_strata={"cooperator_SUC2": "S2", "glucose_pool": "S2", "suc2_cheater": "S2"},
    )
    guard = ResidentCrucibleGuard(obj, trace_id="ev19-stage2-dryrun-v1")
    guard.observe_and_step(
        verb="hydrolyze_sucrose",
        mutated_loci=("glucose_pool",),
        observed_locus="cooperator_SUC2",
        inflow=Fraction(10, 1),
        outflow=Fraction(5, 1),
        reserve_after=Fraction(75, 1),
        floor=Fraction(30, 1),
        step_stratum="S2",
        claim_open_viability=True,
        monitor_obs={"f0_n0_coop_mass": Fraction(75, 1), "delta_f_cheat": Fraction(1, 20)},
    )
    fin = guard.finalize(verify_wasm=verify_wasm)
    if verify_wasm:
        op14 = fin["envelope"].get("op14_multi_step_receipt") or {}
        require(op14.get("kernel_verified") is True, f"EV19 trace must verify cleanly in Op 14 WASM: {op14!r}")
    return fin["envelope"]


def run_synthetic_dry_run(*, write_receipt: bool = True) -> dict[str, Any]:
    """Run EV19 Stage 2 dry-run verification without opening any external dataset."""
    freeze_info = verify_freeze_spec(FREEZE_SPEC_PATH)
    spec = freeze_info["spec"]
    cal_pass, held_pass = _build_synthetic_rows(force_defeat=False)
    disc_pass = score_frozen_protocol(cal_pass, held_pass, spec)
    require(
        disc_pass["p1_verdict"] == "PASS" and disc_pass["p2_verdict"] == "PASS" and disc_pass["p3_verdict"] == "PASS",
        f"Expected synthetic discrimination dry-run to pass: {disc_pass!r}",
    )

    cal_def, held_def = _build_synthetic_rows(force_defeat=True)
    disc_defeat = score_frozen_protocol(cal_def, held_def, spec)
    require(
        disc_defeat["p1_verdict"] == "DEFEATED" and disc_defeat["p2_verdict"] == "DEFEATED" and disc_defeat["p3_verdict"] == "DEFEATED",
        f"Expected synthetic defeat fixture to fire DEFEATED: {disc_defeat!r}",
    )

    trace_env = emit_ev19_daoli_trace(verify_wasm=True)
    payload = {
        "schema": "ev19-stage2-dryrun-receipt-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "data_opened": False,
        "data_downloaded": False,
        "freeze_spec_sha256": freeze_info["sha256"],
        "freeze_spec_bytes": freeze_info["bytes"],
        "frozen_kernel_integrity": verify_frozen_kernel_integrity(REPO_ROOT),
        "synthetic_discrimination_dryrun": disc_pass,
        "synthetic_defeat_fixture_check": disc_defeat,
        "daoli_trace_envelope": trace_env,
    }
    if write_receipt:
        write_exact_receipt(HERE / "receipts" / "ev19_stage2_freeze_dryrun.json", payload)
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description="EV19 Stage 2 Freeze & Synthetic Dry-Run Evaluator")
    parser.add_argument("--dry-run", action="store_true", help="Run synthetic-only freeze check (zero data opened)")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC.json SHA-256 and zero data opened")
    args = parser.parse_args()

    if args.verify_freeze and not args.dry_run:
        info = verify_freeze_spec(FREEZE_SPEC_PATH)
        print(json.dumps({
            "ok": True,
            "sha256": info["sha256"],
            "bytes": info["bytes"],
            "data_opened": info["spec"]["data_opened"],
            "status": info["spec"]["status"],
        }, ensure_ascii=False, indent=2))
        return 0

    res = run_synthetic_dry_run(write_receipt=True)
    print(json.dumps({
        "ok": True,
        "data_opened": res["data_opened"],
        "freeze_spec_sha256": res["freeze_spec_sha256"],
        "synthetic_pass": {
            "p1": res["synthetic_discrimination_dryrun"]["p1_verdict"],
            "p2": res["synthetic_discrimination_dryrun"]["p2_verdict"],
            "p3": res["synthetic_discrimination_dryrun"]["p3_verdict"],
        },
        "synthetic_defeat_check": {
            "p1": res["synthetic_defeat_fixture_check"]["p1_verdict"],
            "p2": res["synthetic_defeat_fixture_check"]["p2_verdict"],
            "p3": res["synthetic_defeat_fixture_check"]["p3_verdict"],
        },
        "op14_verified": (res["daoli_trace_envelope"].get("op14_multi_step_receipt") or {}).get("kernel_verified"),
        "overall_certification": res["overall_certification"],
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
