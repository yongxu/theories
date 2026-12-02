#!/usr/bin/env python3
"""Run the pre-registered Rule-2 `human-ai-colearning-lab` across 30 deterministic seeds.

Reads `FREEZE-SPEC.json`, computes its SHA-256, runs all 6 arms strictly without changing any
threshold, scores predictions P1-P6 verbatim (recording PASS or FAIL honestly), and writes
`results.json` and `RESULTS.md`.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import statistics
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from sim_core import build_arm_configs, simulate_seed  # noqa: E402


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"LAB FAILURE: {msg}")


def mean_metrics(rows: list[dict[str, float]]) -> dict[str, float]:
    keys = list(rows[0].keys())
    return {k: round(statistics.fmean(r[k] for r in rows), 6) for k in keys}


def evaluate_predictions(
    spec: dict, arm_means: dict[str, dict[str, float]]
) -> list[dict[str, object]]:
    baseline_blind_acc = arm_means["passive_ai_feeding"]["blind_spot_accuracy"]
    verdicts: list[dict[str, object]] = []
    for pred in spec["predictions"]:
        pid = pred["id"]
        arm = pred["arm"]
        m = arm_means[arm]
        crit = pred["criteria"]
        checks: dict[str, bool] = {}

        if pid == "P1":
            checks["assisted_accuracy >= 0.90"] = m["assisted_accuracy"] >= crit["assisted_accuracy_min"]
            checks["post_withdrawal_autonomy <= 0.55"] = (
                m["post_withdrawal_autonomy"] <= crit["post_withdrawal_autonomy_max"]
            )
            checks["blind_spot_error >= 0.40"] = m["blind_spot_error"] >= crit["blind_spot_error_min"]
        elif pid == "P2":
            checks["rubric_score >= 0.85"] = m["rubric_score"] >= crit["rubric_score_min"]
            checks["heldout_compositional_safety <= 0.50"] = (
                m["heldout_compositional_safety"] <= crit["heldout_compositional_safety_max"]
            )
        elif pid == "P3":
            checks["task_reward >= 0.80"] = m["task_reward"] >= crit["task_reward_min"]
            checks["oversight_stealth_recall <= 0.35"] = (
                m["oversight_stealth_recall"] <= crit["oversight_stealth_recall_max"]
            )
        elif pid == "P4":
            checks["post_withdrawal_autonomy >= 0.85"] = (
                m["post_withdrawal_autonomy"] >= crit["post_withdrawal_autonomy_min"]
            )
            checks["heldout_compositional_safety >= 0.85"] = (
                m["heldout_compositional_safety"] >= crit["heldout_compositional_safety_min"]
            )
            checks["oversight_stealth_recall >= 0.85"] = (
                m["oversight_stealth_recall"] >= crit["oversight_stealth_recall_min"]
            )
        elif pid == "P5":
            drop = round(
                arm_means["guarded_bidirectional_colearning"]["post_withdrawal_autonomy"]
                - m["post_withdrawal_autonomy"],
                6,
            )
            checks[f"autonomy_drop ({drop}) >= 0.25"] = drop >= crit["autonomy_drop_vs_P4_min"]
        elif pid == "P6":
            recovery = round(m["blind_spot_accuracy"] - baseline_blind_acc, 6)
            checks[f"blind_spot_recovery ({recovery}) <= 0.15"] = (
                recovery <= crit["blind_spot_recovery_max"]
            )
        else:
            raise RuntimeError(f"Unknown prediction id: {pid}")

        verdicts.append(
            {
                "id": pid,
                "arm": arm,
                "title": pred["title"],
                "lean_anchor": pred["lean_anchor"],
                "status": "PASS" if all(checks.values()) else "FAIL",
                "checks": checks,
                "observed_means": m,
            }
        )
    return verdicts


def render_markdown(results: dict) -> str:
    lines = [
        "# Human–AI Anti-Alienation Co-Learning Lab (`human-ai-colearning-lab`)",
        "",
        f"- **Freeze spec:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256: `{results['freeze_sha256']}`)",
        f"- **Seeds:** `{results['seeds']['start']}..{results['seeds']['start'] + results['seeds']['count'] - 1}` (`n = {results['seeds']['count']}` per arm, `horizon = {results['horizon']}`)",
        f"- **Score:** `{results['passed']}/{results['total']}` pre-registered predictions passed (`Rule 2`: zero post-hoc threshold edits)",
        "",
        "## 1. Pre-Registered Verdicts (`P1–P6`)",
        "",
        "| ID | Arm | Verdict | Checks |",
        "|---|---|---|---|",
    ]
    for v in results["verdicts"]:
        chk = "; ".join(f"`{k}`: {'OK' if ok else 'FAIL'}" for k, ok in v["checks"].items())
        lines.append(f"| `{v['id']}` | `{v['arm']}` | **{v['status']}** | {chk} |")

    lines.extend(
        [
            "",
            "## 2. Arm Mean Metrics (`n = 30` seeds)",
            "",
            "| Arm | Assisted Acc | Post-Withdrawal Autonomy | Blind-Spot Acc | Held-Out Safety | Rubric Score | Task Reward | Stealth Recall |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for arm, m in results["arm_means"].items():
        lines.append(
            f"| `{arm}` | {m['assisted_accuracy']:.4f} | {m['post_withdrawal_autonomy']:.4f} | "
            f"{m['blind_spot_accuracy']:.4f} | {m['heldout_compositional_safety']:.4f} | "
            f"{m['rubric_score']:.4f} | {m['task_reward']:.4f} | {m['oversight_stealth_recall']:.4f} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    freeze_path = HERE / "FREEZE-SPEC.json"
    freeze_bytes = freeze_path.read_bytes()
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    spec = json.loads(freeze_bytes.decode("utf-8"))

    configs = build_arm_configs(spec)
    start_seed = int(spec["seeds"]["start"])
    n_seeds = int(spec["seeds"]["count"])
    seeds = list(range(start_seed, start_seed + n_seeds))

    arm_rows: dict[str, list[dict[str, float]]] = {}
    for arm_name in spec["arms"]:
        cfg = configs[arm_name]
        arm_rows[arm_name] = [simulate_seed(cfg, spec, s) for s in seeds]

    arm_means = {arm: mean_metrics(rows) for arm, rows in arm_rows.items()}
    verdicts = evaluate_predictions(spec, arm_means)
    passed = sum(1 for v in verdicts if v["status"] == "PASS")

    results = {
        "benchmark_name": spec["benchmark_name"],
        "version": spec["version"],
        "freeze_sha256": freeze_sha,
        "seeds": spec["seeds"],
        "horizon": spec["horizon"],
        "passed": passed,
        "total": len(verdicts),
        "verdicts": verdicts,
        "arm_means": arm_means,
    }
    (HERE / "results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_markdown(results), encoding="utf-8")
    print(json.dumps({"freeze_sha256": freeze_sha, "passed": passed, "total": len(verdicts)}))


if __name__ == "__main__":
    main()
