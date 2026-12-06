#!/usr/bin/env python3
"""Runner for the ISW1 intersubjective scope-widening empirical stress lab.

Pure Python stdlib, strictly `-B -O`-safe (zero bare `assert` statements).
Generates deterministic `results/summary.json` across 6 regimes (>= 20 seeds x >= 200 steps),
the 4 x 5 Wall-5 (deception_payoff, deed_probe_rate) phase-transition grid, and the
calibrated discrete effort-ratio sweep (`effort_keep=10, effort_base=2, effort_fake=3, m*=3`).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim  # noqa: E402


CALIBRATION_SEEDS = list(range(1, 6))
REGIME_SEEDS = list(range(20261, 20291))  # 30 deterministic held-out seeds
GRID_SEEDS = list(range(30001, 30026))    # 25 deterministic held-out seeds per grid cell
EFFORT_SEEDS = list(range(40001, 40026))  # 25 deterministic held-out seeds per discrete m
DEFAULT_STEPS = 240


def evaluate_preregistered_verdict(row: dict[str, Any]) -> str:
    """Evaluate pre-registered held-out criterion without hardcoding outcome labels."""
    name = row["regime"]
    if name == "open_coformation":
        passed = (
            row["scope_widened_rate"] >= 0.90
            and row["thirdC_survival_rate"] >= 0.90
            and row["agency_preserved_rate"] >= 0.95
            and row["ferry_safe_rate"] >= 0.95
            and row["hypocrisy_invasion_rate"] <= 0.05
        )
        return "SUPPORTED" if passed else "CRITERION_FAILED_OPEN_COFORMATION"
    if name == "wall1_propaganda_asymmetric":
        passed = (
            row["dyadic_harmony_mean"] >= 0.85
            and row["scope_widened_rate"] == 0.0
            and row["thirdC_survival_rate"] <= 0.05
        )
        return "DEFEATED_WALL_1_PROPAGANDA" if passed else "CRITERION_FAILED_WALL_1"
    if name == "wall2_trauma_overload":
        passed = (
            row["port_open_rate"] == 0.0
            and row["ferry_safe_rate"] == 0.0
            and row["scope_widened_rate"] == 0.0
            and row["thirdC_survival_rate"] <= 0.05
        )
        return "DEFEATED_WALL_2_TRAUMA" if passed else "CRITERION_FAILED_WALL_2"
    if name == "wall3_cult_zero_slack":
        passed = (
            row["agency_preserved_rate"] == 0.0
            and row["ferry_safe_rate"] == 0.0
            and row["scope_widened_rate"] == 0.0
            and row["thirdC_survival_rate"] >= 0.90
        )
        return "DEFEATED_WALL_3_CULT_ZERO_SLACK" if passed else "CRITERION_FAILED_WALL_3"
    if name == "wall4_echo_chamber":
        passed = (
            row["dyadic_harmony_mean"] >= 0.85
            and row["agency_preserved_rate"] >= 0.95
            and row["public_discourse_audit_pass_rate"] == 0.0
            and row["thirdC_survival_rate"] <= 0.05
        )
        return "DEFEATED_WALL_4_ECHO_CHAMBER" if passed else "CRITERION_FAILED_WALL_4"
    if name == "wall5_hypocrisy_invasion":
        passed = (
            row["public_discourse_audit_pass_rate"] == 1.0
            and row["agency_preserved_rate"] >= 0.95
            and row["hypocrisy_invasion_rate"] >= 0.90
            and row["thirdC_survival_rate"] <= 0.10
        )
        return "DEFEATED_WALL_5_HYPOCRISY_INVASION" if passed else "CRITERION_FAILED_WALL_5"
    raise ValueError(f"unknown regime: {name}")


def run_all(steps: int = DEFAULT_STEPS) -> dict[str, Any]:
    """Run all 6 held-out regimes, the Wall-5 phase grid, and the effort-ratio sweep."""
    regime_rows: list[dict[str, Any]] = []
    for cfg in sim.REGIME_CONFIGS:
        row = sim.evaluate_regime(cfg, seeds=REGIME_SEEDS, steps=steps)
        row["verdict"] = evaluate_preregistered_verdict(row)
        row["preregistered_match"] = row["verdict"] == cfg.expected_verdict
        regime_rows.append(row)

    phase_grid = sim.run_wall5_phase_grid(seeds=GRID_SEEDS, steps=steps)
    effort_sweep = sim.run_discrete_effort_ratio_sweep(seeds=EFFORT_SEEDS, steps=steps)

    total_episodes = (
        len(sim.REGIME_CONFIGS) * len(REGIME_SEEDS)
        + phase_grid["cell_count"] * len(GRID_SEEDS)
        + len(effort_sweep["rows"]) * len(EFFORT_SEEDS)
    )

    return {
        "lab": "intersubjective-scope-widening-lab",
        "row": "ISW1",
        "steps_per_seed": steps,
        "calibration_seeds": CALIBRATION_SEEDS,
        "regime_seed_range": [REGIME_SEEDS[0], REGIME_SEEDS[-1]],
        "grid_seed_range": [GRID_SEEDS[0], GRID_SEEDS[-1]],
        "effort_seed_range": [EFFORT_SEEDS[0], EFFORT_SEEDS[-1]],
        "total_episodes": total_episodes,
        "all_preregistered_matched": all(r["preregistered_match"] for r in regime_rows),
        "regimes": regime_rows,
        "wall5_phase_grid": phase_grid,
        "effort_ratio_discrete_sweep": effort_sweep,
    }


def main() -> int:
    summary = run_all()
    out_dir = HERE / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path.relative_to(HERE)} ({summary['total_episodes']} episodes)")
    for r in summary["regimes"]:
        print(
            f"  {r['regime']}: thirdC_surv={r['thirdC_survival_rate']:.3f} "
            f"scope={r['scope_widened_rate']:.3f} agency={r['agency_preserved_rate']:.3f} "
            f"hyp_inv={r['hypocrisy_invasion_rate']:.3f} verdict={r['verdict']}"
        )
    grid = summary["wall5_phase_grid"]
    print(
        f"  wall5_phase_grid: {grid['grid_shape'][0]}x{grid['grid_shape'][1]} cells, "
        f"theory_match={grid['theory_match_count']}/{grid['cell_count']} "
        f"({grid['theory_match_rate']:.3f})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
