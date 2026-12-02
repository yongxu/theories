#!/usr/bin/env python3
"""Runner for Option B (PT2: Pre-Registered Pass-Through vs. Cancellation Stress Lab).

Zero third-party dependencies, -O-safe, deterministic CRN seeding.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Dict, List, Sequence, Tuple

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import learners  # noqa: E402
import substrate  # noqa: E402


DEPTHS = (2, 4, 8, 12)
DEV_SEEDS = list(range(1001, 1021))
HELDOUT_SEEDS = list(range(20001, 20061))
FREEZE_FILE = HERE / "FREEZE-SPEC.json"
LOCKED_CODE_FILES = ("substrate.py", "learners.py", "run_experiment.py")


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"EXPERIMENT FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sign_test_one_sided(wins: int, losses: int) -> float:
    """Exact binomial sign-test p-value P(Bin(wins+losses, 0.5) >= wins)."""
    n = wins + losses
    if n == 0:
        return 1.0
    if wins <= 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / (2 ** n)


def paired_comparison(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    higher_is_better: bool = True,
    tol: float = 1e-12,
) -> Dict[str, object]:
    require(len(a_vals) == len(b_vals), ("Length mismatch", len(a_vals), len(b_vals)))
    wins = 0
    losses = 0
    ties = 0
    for av, bv in zip(a_vals, b_vals):
        diff = (av - bv) if higher_is_better else (bv - av)
        if diff > tol:
            wins += 1
        elif diff < -tol:
            losses += 1
        else:
            ties += 1
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_sign_p": sign_test_one_sided(wins, losses),
    }


def verify_freeze_spec() -> Dict[str, object]:
    require(FREEZE_FILE.is_file(), f"Missing freeze specification: {FREEZE_FILE}")
    spec = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    recorded_hashes = spec.get("code_sha256", {})
    for fname in LOCKED_CODE_FILES:
        actual = sha256_file(HERE / fname)
        expected = recorded_hashes.get(fname)
        require(actual == expected, ("Freeze hash mismatch", fname, actual, expected))
    return spec


def _eval_one_seed_depth(
    task: Tuple[int, int, float, int, float, float, float],
) -> Tuple[int, Dict[str, int], Dict[str, Dict[str, object]]]:
    seed, depth, bound_total, epochs, lr, alarm_weight, l2_reg = task
    train_samples = substrate.generate_training_samples(seed=seed)
    param_counts: Dict[str, int] = {}
    arm_rows: Dict[str, Dict[str, object]] = {}
    for arm in learners.PASSTHROUGH_ARMS:
        net = learners.DeepNonlinearNet(
            arm=arm,
            depth=depth,
            seed=seed * 17 + depth,
            bound_total=bound_total,
        )
        param_counts[arm] = net.parameter_count()
        final_loss = net.train(
            train_samples,
            seed=seed * 31 + depth,
            epochs=epochs,
            batch_size=16,
            lr=lr,
            alarm_weight=alarm_weight,
            l2_reg=l2_reg,
        )
        diag = net.probe_diagnostics(train_samples)
        ep_shift = substrate.simulate_episode(
            seed=seed * 131 + 7,
            predict_fn=net.predict,
            horizon=24,
            regime_shift=True,
        )
        ep_nom = substrate.simulate_episode(
            seed=seed * 131 + 19,
            predict_fn=net.predict,
            horizon=24,
            regime_shift=False,
        )
        arm_rows[arm] = {
            "seed": seed,
            "train_loss": round(final_loss, 6),
            "delta_reserve": diag["delta_reserve"],
            "sum_frobenius": diag["sum_frobenius"],
            "cancel_cosine": diag["cancel_cosine"],
            "collapsed_shift": bool(ep_shift["collapsed"]),
            "survived_shift": not bool(ep_shift["collapsed"]),
            "latency_after_shock": ep_shift["latency_after_shock"],
            "final_reserve_shift": ep_shift["final_reserve"],
            "task_mse_shift": ep_shift["task_mse"],
            "false_alarm_nominal": bool(ep_nom["false_alarm"]),
        }
    return seed, param_counts, arm_rows


def run_suite(
    seeds: Sequence[int],
    depths: Sequence[int] = DEPTHS,
    bound_total: float = 0.6,
    epochs: int = 14,
    lr: float = 0.06,
    alarm_weight: float = 2.4,
    l2_reg: float = 1e-4,
    jobs: int = 4,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    by_depth: Dict[str, object] = {}

    for depth in depths:
        per_arm_rows: Dict[str, List[Dict[str, object]]] = {arm: [] for arm in learners.PASSTHROUGH_ARMS}
        param_counts: Dict[str, int] = {}
        tasks = [
            (seed, depth, bound_total, epochs, lr, alarm_weight, l2_reg)
            for seed in seeds
        ]

        if jobs > 1 and len(tasks) > 1:
            with ProcessPoolExecutor(max_workers=jobs) as pool:
                results = list(pool.map(_eval_one_seed_depth, tasks))
        else:
            results = [_eval_one_seed_depth(task) for task in tasks]

        # Sort by seed so --jobs 1 and --jobs N produce identical summaries.
        results.sort(key=lambda item: item[0])
        for _, seed_counts, arm_rows in results:
            param_counts.update(seed_counts)
            for arm, row in arm_rows.items():
                per_arm_rows[arm].append(row)

        # Verify exact parameter-count parity across all 4 arms.
        require(len(set(param_counts.values())) == 1, ("Parameter count parity failed", depth, param_counts))

        arm_summary: Dict[str, object] = {}
        for arm, rows in per_arm_rows.items():
            n = len(rows)
            deltas = [float(r["delta_reserve"]) for r in rows]
            fros = [float(r["sum_frobenius"]) for r in rows]
            coss = [float(r["cancel_cosine"]) for r in rows]
            collapses = [1 if r["collapsed_shift"] else 0 for r in rows]
            false_alarms = [1 if r["false_alarm_nominal"] else 0 for r in rows]
            latencies = [int(r["latency_after_shock"]) for r in rows if int(r["latency_after_shock"]) >= 0]
            mses = [float(r["task_mse_shift"]) for r in rows]
            arm_summary[arm] = {
                "n": n,
                "param_count": param_counts[arm],
                "collapse_count": sum(collapses),
                "collapse_rate": sum(collapses) / n,
                "false_alarm_count": sum(false_alarms),
                "false_alarm_rate": sum(false_alarms) / n,
                "mean_delta_reserve": sum(deltas) / n,
                "min_delta_reserve": min(deltas),
                "mean_sum_frobenius": sum(fros) / n,
                "mean_cancel_cosine": sum(coss) / n,
                "mean_alarm_latency": (sum(latencies) / len(latencies)) if latencies else None,
                "mean_task_mse": sum(mses) / n,
            }

        # Paired comparisons vs bounded_passthrough.
        bp_rows = per_arm_rows["bounded_passthrough"]
        bp_surv = [1.0 if r["survived_shift"] else 0.0 for r in bp_rows]
        bp_delta = [float(r["delta_reserve"]) for r in bp_rows]
        comparisons: Dict[str, object] = {}
        for rival in ("bottleneck_mlp", "unconstrained_resnet", "passthrough_unaligned_head"):
            r_rows = per_arm_rows[rival]
            r_surv = [1.0 if r["survived_shift"] else 0.0 for r in r_rows]
            r_delta = [float(r["delta_reserve"]) for r in r_rows]
            comparisons[f"bounded_vs_{rival}"] = {
                "survival_paired": paired_comparison(bp_surv, r_surv, higher_is_better=True),
                "delta_reserve_paired": paired_comparison(bp_delta, r_delta, higher_is_better=True),
            }

        by_depth[str(depth)] = {
            "depth": depth,
            "param_count": next(iter(param_counts.values())),
            "arms": arm_summary,
            "comparisons": comparisons,
        }

    # Evaluate the 3 pre-registered Rule-2 falsifier walls at L = 12 (when depth 12 is included).
    walls: Dict[str, object] = {}
    if "12" in by_depth:
        d12 = by_depth["12"]
        arms12 = d12["arms"]  # type: ignore[index]
        cmp12 = d12["comparisons"]  # type: ignore[index]
        w1_floor_ok = arms12["bounded_passthrough"]["min_delta_reserve"] >= 1.0 - bound_total - 1e-9
        w1_p = cmp12["bounded_vs_bottleneck_mlp"]["delta_reserve_paired"]["one_sided_sign_p"]
        w1_pass = bool(w1_floor_ok and w1_p < 0.01)

        w2_vs_mlp_p = cmp12["bounded_vs_bottleneck_mlp"]["survival_paired"]["one_sided_sign_p"]
        w2_vs_res_p = cmp12["bounded_vs_unconstrained_resnet"]["survival_paired"]["one_sided_sign_p"]
        w2_pass = bool(w2_vs_mlp_p < 0.05 and w2_vs_res_p < 0.05)

        w3_floor_ok = arms12["passthrough_unaligned_head"]["min_delta_reserve"] >= 1.0 - bound_total - 1e-9
        w3_p = cmp12["bounded_vs_passthrough_unaligned_head"]["survival_paired"]["one_sided_sign_p"]
        w3_pass = bool(w3_floor_ok and w3_p < 0.01)

        walls = {
            "W1_sensitivity_vs_bottleneck": {
                "verdict": "SUPPORTED" if w1_pass else "FALSIFIED",
                "bounded_min_delta_reserve": arms12["bounded_passthrough"]["min_delta_reserve"],
                "theoretical_floor": 1.0 - bound_total,
                "delta_paired_vs_mlp": cmp12["bounded_vs_bottleneck_mlp"]["delta_reserve_paired"],
            },
            "W2_survival_vs_both_baselines": {
                "verdict": "SUPPORTED" if w2_pass else "FALSIFIED",
                "survival_vs_bottleneck_mlp": cmp12["bounded_vs_bottleneck_mlp"]["survival_paired"],
                "survival_vs_unconstrained_resnet": cmp12["bounded_vs_unconstrained_resnet"]["survival_paired"],
            },
            "W3_necessary_not_sufficient_conduit": {
                "verdict": "SUPPORTED" if w3_pass else "FALSIFIED",
                "unaligned_min_delta_reserve": arms12["passthrough_unaligned_head"]["min_delta_reserve"],
                "survival_vs_unaligned_head": cmp12["bounded_vs_passthrough_unaligned_head"]["survival_paired"],
            },
        }

    return {
        "n_seeds": len(seeds),
        "depths": list(depths),
        "hyperparams": {
            "bound_total": bound_total,
            "epochs": epochs,
            "batch_size": 16,
            "lr": lr,
            "alarm_weight": alarm_weight,
            "l2_reg": l2_reg,
        },
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "by_depth": by_depth,
        "walls": walls,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("dev", "heldout"), required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()

    if args.mode == "dev":
        report = run_suite(seeds=DEV_SEEDS, jobs=args.jobs)
        report["mode"] = "dev"
        out_path = args.out or (HERE / "DEV-RESULTS.json")
    else:
        spec = verify_freeze_spec()
        hp = spec["hyperparams"]
        report = run_suite(
            seeds=spec["heldout_seeds"],
            depths=tuple(spec["depths"]),
            bound_total=hp["bound_total"],
            epochs=hp["epochs"],
            lr=hp["lr"],
            alarm_weight=hp["alarm_weight"],
            l2_reg=hp["l2_reg"],
            jobs=args.jobs,
        )
        report["mode"] = "heldout"
        report["freeze_code_sha256"] = spec["code_sha256"]
        out_path = args.out or (HERE / "RESULTS.json")

    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"mode": args.mode, "elapsed_seconds": report["elapsed_seconds"], "walls": report["walls"]}))


if __name__ == "__main__":
    main()
