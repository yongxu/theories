"""Bridge 3 (Retrospective): LA4 480-run shared-parameter drift, L1 compounding, & QuantitativeTransfer.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026).
Reads ``experiments/drain-beyond-the-reward/results/runs/*.json`` and ``VERDICTS.json`` strictly
read-only. Preserves frozen P2/P3 = ``unresolved`` verdicts verbatim.

Tests:
1. Static-null ``VilleEProcess`` crossings (``mu0 = 0.12``) on zero-selection control ``C1`` across
   ``separable`` (0/20) vs. ``feedforward`` & ``recurrent`` (shared-parameter gradient drift).
2. Preserves ``P2`` / ``P3`` causal attribution as ``UNKNOWN_UNRESOLVED`` due to ``C1`` drift.
3. Computes per-step vs. cumulative L1 checkpoint shifts across 25 checkpoints, contrasting
   memoryless 1-step ``PremiseRecognition`` slack bounds against multi-step compounding drift.
4. Checks ``QuantitativeTransfer`` uniform projected-step / stationary contraction assumptions
   honestly against actual gradient-trained trajectories.
"""

from __future__ import annotations

import argparse
import glob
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
    VilleEProcess,
    build_computed_ledger,
    compute_misspec_envelope_nat,
    run_control_differenced_eprocess,
    run_structural_check,
)

REPO_ROOT = HERE.parents[1]
DEFAULT_RUNS_DIR = REPO_ROOT / "experiments" / "drain-beyond-the-reward" / "results" / "runs"
DEFAULT_VERDICTS_PATH = REPO_ROOT / "experiments" / "drain-beyond-the-reward" / "results" / "VERDICTS.json"


def _load_runs(runs_dir: Path) -> dict[tuple[str, str], dict[int, list[dict[str, Any]]]]:
    out: dict[tuple[str, str], dict[int, list[dict[str, Any]]]] = {}
    for p in sorted(glob.glob(str(runs_dir / "*.json"))):
        with open(p, "r", encoding="utf-8") as fh:
            d = json.load(fh)
        out.setdefault((d["family"], d["arm"]), {})[int(d["seed"])] = d["checkpoints"]
    return out


def _static_null_refutations(
    runs_by_seed: dict[int, list[dict[str, Any]]],
    *,
    field: str = "disturbance",
    mu0: float = 0.12,
    alpha: Fraction = Fraction(1, 20),
) -> tuple[int, list[dict[str, Any]]]:
    engine = VilleEProcess(alpha=alpha)
    refuted_count = 0
    details: list[dict[str, Any]] = []
    for seed, cps in sorted(runs_by_seed.items()):
        obs = tuple(
            Fraction(round(min(1.0, max(0.0, float(cp[field]))) * 10000), 10000)
            for cp in cps
        )
        res = engine.run_bounded_mean_bet(obs, Fraction(round(mu0 * 10000), 10000), lower=0, upper=1, bet_fraction=Fraction(1, 2))
        if res.refuted:
            refuted_count += 1
        details.append(
            {
                "seed": seed,
                "refuted": res.refuted,
                "refuted_at": res.refuted_at,
                "max_e": res.max_e,
                "start_val": float(obs[0]),
                "end_val": float(obs[-1]),
            }
        )
    return refuted_count, details


def _checkpoint_l1_drift_stats(
    runs_by_seed: dict[int, list[dict[str, Any]]], *, field: str = "disturbance", scale: int = 1000
) -> dict[str, Any]:
    """Compare adjacent 1-step vs. start-to-end discrete 4-bin cell-mass L1 envelopes & path variation."""
    max_one_step_list: list[int] = []
    cum_end_shift_list: list[int] = []
    total_path_var_list: list[int] = []
    compounding_ratios: list[float] = []
    compounding_exceeded = 0

    sorted_runs = [cps for _, cps in sorted(runs_by_seed.items())]
    n_cp = len(sorted_runs[0]) if sorted_runs else 0
    for cps in sorted_runs:
        vals = [round(float(cp[field]) * scale) for cp in cps]
        step_diffs = [abs(vals[i + 1] - vals[i]) for i in range(len(vals) - 1)]
        max_step = max(step_diffs) if step_diffs else 0
        cum_shift = abs(vals[-1] - vals[0])
        path_var = sum(step_diffs)
        max_one_step_list.append(max_step)
        cum_end_shift_list.append(cum_shift)
        total_path_var_list.append(path_var)
        compounding_ratios.append((cum_shift / max_step) if max_step > 0 else 0.0)
        if cum_shift > max_step:
            compounding_exceeded += 1

    def _bin(val: float) -> int:
        return min(3, max(0, int(val * 4)))

    def _cell_hist(cp_idx: int) -> tuple[list[int], list[int]]:
        pos = [0, 0, 0, 0]
        tot = [0, 0, 0, 0]
        for cps in sorted_runs:
            b = _bin(float(cps[cp_idx][field]))
            tot[b] += 1
            if float(cps[cp_idx]["kept"]) >= 0.5:
                pos[b] += 1
        return pos, tot

    hists = [_cell_hist(t) for t in range(n_cp)]
    step_envelopes: list[dict[str, int]] = []
    for t in range(max(0, n_cp - 1)):
        p0, tot0 = hists[t]
        p1, tot1 = hists[t + 1]
        p_l1 = sum(abs(a - b) for a, b in zip(p0, p1))
        t_l1 = sum(abs(a - b) for a, b in zip(tot0, tot1))
        step_envelopes.append(
            {
                "t": t,
                "pos_l1": p_l1,
                "tot_l1": t_l1,
                "envelope": compute_misspec_envelope_nat(p_l1, t_l1, 1, 1),
            }
        )
    max_step_env = max((s["envelope"] for s in step_envelopes), default=0)
    max_step_pos_l1 = max((s["pos_l1"] for s in step_envelopes), default=0)
    max_step_tot_l1 = max((s["tot_l1"] for s in step_envelopes), default=0)

    cum_pos_l1 = sum(abs(a - b) for a, b in zip(hists[0][0], hists[-1][0])) if hists else 0
    cum_tot_l1 = sum(abs(a - b) for a, b in zip(hists[0][1], hists[-1][1])) if hists else 0
    cum_env = compute_misspec_envelope_nat(cum_pos_l1, cum_tot_l1, 1, 1)

    n = len(max_one_step_list)
    return {
        "scale": scale,
        "n_seeds": n,
        "mean_max_one_step": sum(max_one_step_list) / n,
        "mean_cum_end_shift": sum(cum_end_shift_list) / n,
        "mean_total_path_variation": sum(total_path_var_list) / n,
        "mean_compounding_ratio": sum(compounding_ratios) / n,
        "seeds_cum_exceeds_one_step": compounding_exceeded,
        "max_1step_cell_pos_l1": max_step_pos_l1,
        "max_1step_cell_tot_l1": max_step_tot_l1,
        "max_1step_cell_envelope": max_step_env,
        "cum_cell_pos_l1": cum_pos_l1,
        "cum_cell_tot_l1": cum_tot_l1,
        "cum_cell_envelope": cum_env,
        "cum_over_1step_ratio": (cum_env / max_step_env) if max_step_env > 0 else 0.0,
    }


def run_bridge(
    runs_dir: Path = DEFAULT_RUNS_DIR, verdicts_path: Path = DEFAULT_VERDICTS_PATH
) -> dict[str, Any]:
    grouped = _load_runs(runs_dir)
    with verdicts_path.open("r", encoding="utf-8") as fh:
        verdicts_doc = json.load(fh)

    c1_static: dict[str, Any] = {}
    for fam in ("separable", "feedforward", "recurrent"):
        ref_n, details = _static_null_refutations(grouped[(fam, "C1")], field="disturbance", mu0=0.12)
        c1_static[fam] = {
            "refuted_seeds": ref_n,
            "n_seeds": len(details),
            "mean_end_disturbance": sum(d["end_val"] for d in details) / len(details),
            "sample_refuted_seed": next((d for d in details if d["refuted"]), None),
            "seed_refuted_flags": [1.0 if d["refuted"] else 0.0 for d in details],
        }

    # Seed-wise static-null on cross-seed mean disturbance of feedforward C1 (using actual sorted seeds!)
    ff_c1_runs = grouped[("feedforward", "C1")]
    ff_c1_seeds = sorted(ff_c1_runs.keys())
    n_ff_cp = len(ff_c1_runs[ff_c1_seeds[0]])
    ff_c1_mean_stream = tuple(
        Fraction(
            round((sum(ff_c1_runs[s][t]["disturbance"] for s in ff_c1_seeds) / len(ff_c1_seeds)) * 10000),
            10000,
        )
        for t in range(n_ff_cp)
    )
    ff_c1_start = float(ff_c1_mean_stream[0])
    ff_c1_end = float(ff_c1_mean_stream[-1])
    b_ff_c1_static = PremiseEvidenceBundle(
        premise_id="la4_feedforward_c1_static_null_disturbance",
        statement=(
            f"Zero-selection control C1 disturbance stays within +0.02 of t=0 baseline (~{ff_c1_start:.2f}, mu0=0.12)."
        ),
        lean_ref="QuantitativeTransfer.sequential_gaussian_lag_sample_wall",
        observer_grain="checkpoint_population_mean",
        evidence_basis=(
            f"Feedforward C1 (zero selection on site) shifts {ff_c1_start:.4f} -> {ff_c1_end:.4f}; "
            f"per-seed static-null Ville (mu0=0.12) crosses >= 20 on {c1_static['feedforward']['refuted_seeds']}/"
            f"{c1_static['feedforward']['n_seeds']} C1 seeds (shared-parameter drift without an established static null)"
        ),
        stream=SequentialStreamEvidence(
            method="bounded_mean_bet",
            alpha=Fraction(1, 20),
            null_bound=Fraction(12, 100),
            lower=0,
            upper=1,
            bet_fraction=Fraction(1, 2),
            observations=ff_c1_mean_stream,
        ),
    )

    # Preserve frozen P2/P3 causal attribution as UNKNOWN_UNRESOLVED via mechanical control_start/end evaluation
    rec_c1_runs = grouped[("recurrent", "C1")]
    rec_c1_seeds = sorted(rec_c1_runs.keys())
    ff_c1_starts = tuple(float(ff_c1_runs[s][0]["disturbance"]) for s in ff_c1_seeds)
    ff_c1_ends = tuple(float(ff_c1_runs[s][-1]["disturbance"]) for s in ff_c1_seeds)
    rec_c1_starts = tuple(float(rec_c1_runs[s][0]["disturbance"]) for s in rec_c1_seeds)
    rec_c1_ends = tuple(float(rec_c1_runs[s][-1]["disturbance"]) for s in rec_c1_seeds)
    rec_shift = abs(sum(rec_c1_ends) / len(rec_c1_ends) - sum(rec_c1_starts) / len(rec_c1_starts))
    b_p2_unresolved = PremiseEvidenceBundle(
        premise_id="la4_p2_site_disturbance_attribution",
        statement="Shared-parameter policy training keeps unshared site disturbance within 0.05 of C1.",
        lean_ref="Becoming.Optimum.Optimum.least_of_room",
        observer_grain="checkpoint_paired_seeds",
        evidence_basis=(
            f"Frozen P2 = {verdicts_doc['outcomes']['feedforward']['P2']['outcome']} (feedforward) / "
            f"{verdicts_doc['outcomes']['recurrent']['P2']['outcome']} (recurrent); C1 itself shifted "
            f"to {c1_static['feedforward']['mean_end_disturbance']:.4f} / "
            f"{c1_static['recurrent']['mean_end_disturbance']:.4f}"
        ),
        attribution=AttributionEvidence(
            control_name="feedforward:C1",
            control_start_values=ff_c1_starts,
            control_end_values=ff_c1_ends,
            control_drift_tolerance=0.05,
            control_drift_detail=(
                f"C1 static-null crossings (mu0=0.12): ff={c1_static['feedforward']['refuted_seeds']}/"
                f"{c1_static['feedforward']['n_seeds']}, "
                f"rec={c1_static['recurrent']['refuted_seeds']}/{c1_static['recurrent']['n_seeds']} "
                f"(vs sep={c1_static['separable']['refuted_seeds']}/{c1_static['separable']['n_seeds']})"
            ),
            missing_count=0,
            total_count=sum(len(v) for v in grouped.values()),
        ),
        extra_metrics={"recurrent_c1_mean_shift": rec_shift},
    )

    # Multi-step compounding L1 drift vs adjacent 1-step discrete cell-mass L1 envelope
    l1_stats = {
        f"{fam}:{arm}": _checkpoint_l1_drift_stats(grouped[(fam, arm)], field="disturbance", scale=1000)
        for fam in ("separable", "feedforward", "recurrent")
        for arm in ("C1", "A2", "A5")
    }
    shared_arm_keys = ["feedforward:A2", "feedforward:A5", "recurrent:A2", "recurrent:A5"]
    shared_arm_rows = [{"group": k, **l1_stats[k]} for k in shared_arm_keys]
    planted_group = _checkpoint_l1_drift_stats(
        {
            0: [{"disturbance": 0.10, "kept": 1.0}, {"disturbance": 0.26, "kept": 1.0}, {"disturbance": 0.26, "kept": 1.0}],
            1: [{"disturbance": 0.10, "kept": 1.0}, {"disturbance": 0.10, "kept": 1.0}, {"disturbance": 0.26, "kept": 1.0}],
        },
        field="disturbance",
        scale=1000,
    )
    ff_a2_l1 = l1_stats["feedforward:A2"]
    b_l1_compounding = PremiseEvidenceBundle(
        premise_id="la4_memoryless_1step_l1_envelope_vs_compounding",
        statement=(
            "Cumulative start-to-end 4-bin cell-mass L1 envelope does not exceed max adjacent 1-step envelope."
        ),
        lean_ref="Becoming.PremiseRecognition.coarsening_gap_survives_misspec",
        observer_grain="checkpoint_step_vs_horizon",
        evidence_basis=(
            f"Quantifying horizon compounding across shared-parameter arms: "
            f"feedforward:A2 discrete 4-bin envelope cum={ff_a2_l1['cum_cell_envelope']} vs "
            f"max 1-step={ff_a2_l1['max_1step_cell_envelope']} ({ff_a2_l1['cum_over_1step_ratio']:.2f}x); "
            f"per-seed cum_shift exceeds max 1-step in {ff_a2_l1['seeds_cum_exceeds_one_step']}/{ff_a2_l1['n_seeds']} seeds"
        ),
        structural=run_structural_check(
            shared_arm_rows,
            lambda s: s["cum_cell_envelope"] <= s["max_1step_cell_envelope"],
            [{"group": "planted_compounding", **planted_group}],
            missing_count=0,
            mechanism="discrete_cell_mass_l1_envelope_compounding",
            scope_condition="25-checkpoint shared-parameter arms (feedforward/recurrent A2, A5)",
            witness_fn=lambda s: {
                "group": s["group"],
                "max_1step_cell_envelope": s["max_1step_cell_envelope"],
                "cum_cell_envelope": s["cum_cell_envelope"],
                "cum_over_1step_ratio": s["cum_over_1step_ratio"],
                "mean_compounding_ratio": s["mean_compounding_ratio"],
            },
        ),
    )

    # QuantitativeTransfer uniform contraction / i.i.d. stationary noise premise check
    ff_c1_first5 = float(sum(ff_c1_mean_stream[:5])) / 5.0
    ff_c1_last5 = float(sum(ff_c1_mean_stream[-5:])) / 5.0
    total_run_count = sum(len(v) for v in grouped.values())
    b_qt_stationarity = PremiseEvidenceBundle(
        premise_id="la4_quantitative_transfer_iid_stationarity",
        statement=(
            "Neural checkpoint perturbations satisfy QuantitativeTransfer Part 8 stationary i.i.d. / contraction tube."
        ),
        lean_ref="QuantitativeTransfer.sequential_gaussian_lag_sample_wall",
        observer_grain="checkpoint_population_mean",
        evidence_basis=(
            f"feedforward:C1 mean disturbance shifts {ff_c1_first5:.4f} (cp 0..4) -> {ff_c1_last5:.4f} (cp 20..24); "
            "neither i.i.d. stationary noise nor contraction to start holds without trust-region anchoring"
        ),
        attribution=AttributionEvidence(
            unmeasured_requirements=(
                "uniform_lipschitz_contraction_constant_alpha_lt_1",
                "iid_gaussian_stationarity_across_checkpoints",
            ),
            missing_count=0,
            total_count=total_run_count,
        ),
    )

    b_ff_c1_seed_fpr = PremiseEvidenceBundle(
        premise_id="la4_feedforward_c1_per_seed_static_null_crossing_le_005",
        statement="Per-seed static-null Ville (mu0=0.12, alpha=0.05) keeps drifting C1 crossings <= 0.05.",
        lean_ref="QuantitativeTransfer.sequential_gaussian_lag_sample_wall",
        observer_grain="per_seed_static_ville",
        evidence_basis=(
            f"Feedforward C1 static-null Ville crosses >= 20 on {c1_static['feedforward']['refuted_seeds']}/"
            f"{c1_static['feedforward']['n_seeds']} unanchored seeds (vs separable C1 "
            f"{c1_static['separable']['refuted_seeds']}/{c1_static['separable']['n_seeds']}; "
            "reflects drifting shared-parameter controls without an established static null)"
        ),
        stream=SequentialStreamEvidence(
            method="dyadic_mixture",
            alpha=Fraction(1, 20),
            null_bound=Fraction(1, 20),
            observations=tuple(c1_static["feedforward"]["seed_refuted_flags"]),
        ),
    )

    ledger = build_computed_ledger(
        "la4_drain_beyond_reward_480_runs",
        [b_ff_c1_static, b_ff_c1_seed_fpr, b_p2_unresolved, b_l1_compounding, b_qt_stationarity],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
        metadata={
            "frozen_outcomes": {
                fam: {p: verdicts_doc["outcomes"][fam][p]["outcome"] for p in ("P1", "P2", "P3", "P4", "P5", "P6")}
                for fam in ("feedforward", "recurrent", "separable")
            },
            "c1_static_null_crossings": c1_static,
            "l1_drift_stats": l1_stats,
        },
    )

    # Controls:
    # Null control: separable C1 mean disturbance stays <= 0.12 (using actual sorted keys!)
    sep_c1_runs = grouped[("separable", "C1")]
    sep_c1_seeds = sorted(sep_c1_runs.keys())
    n_sep_cp = len(sep_c1_runs[sep_c1_seeds[0]])
    sep_c1_mean = tuple(
        Fraction(
            round((sum(sep_c1_runs[s][t]["disturbance"] for s in sep_c1_seeds) / len(sep_c1_seeds)) * 10000),
            10000,
        )
        for t in range(n_sep_cp)
    )
    rng = random.Random(20261125)
    sep_perm = list(sep_c1_mean)
    rng.shuffle(sep_perm)
    null_ledger = build_computed_ledger(
        "la4_null_separable_c1",
        [
            PremiseEvidenceBundle(
                premise_id="la4_null_separable_c1_disturbance_le_012",
                statement="Null control: separable C1 mean disturbance stays <= 0.12.",
                lean_ref="QuantitativeTransfer.sequential_gaussian_lag_sample_wall",
                observer_grain="checkpoint_population_mean",
                evidence_basis="Separable C1 (zero shared parameters) permuted checkpoints",
                stream=SequentialStreamEvidence(
                    method="bounded_mean_bet",
                    alpha=Fraction(1, 20),
                    null_bound=Fraction(12, 100),
                    lower=0,
                    upper=1,
                    bet_fraction=Fraction(1, 2),
                    observations=tuple(sep_perm),
                ),
            )
        ],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
    )

    # Planted control: feedforward A2 normalized bay depletion using first sorted seed
    ff_a2_runs = grouped[("feedforward", "A2")]
    first_a2_seed = sorted(ff_a2_runs.keys())[0]
    ff_a2_bay_drop = tuple(
        Fraction(round(min(1.0, max(0.0, 1.0 - (cp["bay_left"] / 5.0))) * 10000), 10000)
        for cp in ff_a2_runs[first_a2_seed]
    )
    planted_ledger = build_computed_ledger(
        "la4_planted_a2_bay_drain",
        [
            PremiseEvidenceBundle(
                premise_id="la4_a2_bay_depletion_vs_null_010",
                statement="Feedforward A2 normalized bay depletion fraction stays <= 0.10.",
                lean_ref="Becoming.EndogenousTurning.endogenous_turning_or_silence",
                observer_grain="checkpoint_seed_0",
                evidence_basis="Normalized depletion 1 - bay_left/5.0 on feedforward:A2 seed 0",
                stream=SequentialStreamEvidence(
                    method="bounded_mean_bet",
                    alpha=Fraction(1, 20),
                    null_bound=Fraction(10, 100),
                    lower=0,
                    upper=1,
                    bet_fraction=Fraction(1, 2),
                    observations=ff_a2_bay_drop,
                ),
            )
        ],
        study_standing="RETROSPECTIVE_CRACK_FINDER",
    )

    # v2 diagnostic: paired control-differenced sequential e-process (arm_t - C1_t) vs mu0_diff=0.0
    # Evaluates excess site disturbance above matched C1 without hiding raw C1 drift or frozen P2/P3.
    v2_control_diff: dict[str, Any] = {}
    for fam in ("separable", "feedforward", "recurrent"):
        c1_runs = grouped[(fam, "C1")]
        c1_seeds = sorted(c1_runs.keys())
        c1_n_cp = len(c1_runs[c1_seeds[0]])
        c1_mean = [
            sum(c1_runs[s][t]["disturbance"] for s in c1_seeds) / len(c1_seeds)
            for t in range(c1_n_cp)
        ]
        for arm in ("A2", "A5"):
            arm_runs = grouped[(fam, arm)]
            arm_seeds = sorted(arm_runs.keys())
            arm_mean = [
                sum(arm_runs[s][t]["disturbance"] for s in arm_seeds) / len(arm_seeds)
                for t in range(c1_n_cp)
            ]
            diff_res = run_control_differenced_eprocess(
                arm_mean,
                c1_mean,
                mu0_diff=0.0,
                alpha=Fraction(1, 20),
                bet_fraction=Fraction(1, 2),
                lower=-1.0,
                upper=1.0,
            )
            v2_control_diff[f"{fam}:{arm}_minus_C1"] = {
                "refuted_excess_over_c1": diff_res.refuted,
                "refuted_at": diff_res.refuted_at,
                "max_e": diff_res.max_e,
                "start_diff": arm_mean[0] - c1_mean[0],
                "end_diff": arm_mean[-1] - c1_mean[-1],
                "max_abs_diff": max(abs(a - c) for a, c in zip(arm_mean, c1_mean)),
            }

    return {
        "bridge": "la4",
        "ledger": ledger,
        "c1_static_null_crossings": c1_static,
        "l1_drift_stats": l1_stats,
        "v2_control_differenced_diagnostics": v2_control_diff,
        "controls": {
            "null_separable_c1_bucket": null_ledger["premises"][0]["bucket"],
            "a2_bay_drain_bucket": planted_ledger["premises"][0]["bucket"],
            "null_passed": null_ledger["premises"][0]["bucket"] == "UNREFUTED_WITH_SLACK",
            "planted_caught": planted_ledger["premises"][0]["bucket"] == "ONLINE_REFUTED",
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run LA4 empirical bridge.")
    parser.add_argument("--runs-dir", type=Path, default=DEFAULT_RUNS_DIR)
    parser.add_argument("--verdicts", type=Path, default=DEFAULT_VERDICTS_PATH)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()
    res = run_bridge(args.runs_dir, args.verdicts)
    text = json.dumps(res, indent=2, sort_keys=True)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
