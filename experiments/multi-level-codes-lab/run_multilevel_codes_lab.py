#!/usr/bin/env python3
"""Runner for Row MC3 (`experiments/multi-level-codes-lab/`).

Loads immutable `FREEZE-SPEC.json`, computes SHA-256, runs all three experiments,
evaluates all 9 pre-registered predictions verbatim without modifying frozen thresholds,
and writes `results.json` and `RESULTS.md`.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_core  # noqa: E402


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"LAB FAILURE: {msg}")


def evaluate_predictions(exp_a: dict, exp_b: dict, exp_c: dict) -> list[dict[str, object]]:
    """Score the 9 pre-registered predictions strictly against FREEZE-SPEC thresholds."""
    a_lk = exp_a["lookup"]
    a_lock = exp_a["lockin_test"]
    b_lk = exp_b["lookup"]
    c_lk = exp_c["lookup"]

    results = []

    # P-A1
    a1_low = a_lk["10.0|1.0"]
    a1_high = a_lk["10.0|5.0"]
    results.append({
        "id": "P-A1",
        "pass": bool(a1_low < 0.15 and a1_high > 0.85),
        "observed": {"drift10_lam1": round(a1_low, 4), "drift10_lam5": round(a1_high, 4)},
        "threshold": "drift10_lam1 < 0.15 and drift10_lam5 > 0.85",
    })

    # P-A2
    a2_val = a_lk["0.0|12.0"]
    results.append({
        "id": "P-A2",
        "pass": bool(a2_val < 0.15),
        "observed": {"drift0_lam12": round(a2_val, 4)},
        "threshold": "drift0_lam12 < 0.15",
    })

    # P-A3
    bal = a_lock["balanced"]["mean_final_decoupled"]
    locked = a_lock["locked_surface"]["mean_final_decoupled"]
    results.append({
        "id": "P-A3",
        "pass": bool(locked < 0.15 and (bal - locked) > 0.50),
        "observed": {
            "init_balanced_final": round(bal, 4),
            "init_locked_surface_final": round(locked, 4),
            "gap": round(bal - locked, 4),
        },
        "threshold": "init_locked_surface_final < 0.15 and gap > 0.50",
    })

    # P-B1
    b1 = b_lk["9|0.0"]
    results.append({
        "id": "P-B1",
        "pass": bool(
            b1["comp_full_mean"] > 0.90
            and b1["comp_unseen_mean"] > 0.90
            and b1["flat_full_mean"] < 0.45
            and b1["flat_unseen_mean"] < 0.15
        ),
        "observed": {
            "comp_full": round(b1["comp_full_mean"], 4),
            "comp_unseen": round(b1["comp_unseen_mean"], 4),
            "flat_full": round(b1["flat_full_mean"], 4),
            "flat_unseen": round(b1["flat_unseen_mean"], 4),
        },
        "threshold": "comp_full > 0.90, comp_unseen > 0.90, flat_full < 0.45, flat_unseen < 0.15",
    })

    # P-B2
    b2 = b_lk["9|0.05"]
    results.append({
        "id": "P-B2",
        "pass": bool(b2["comp_full_mean"] > 0.80),
        "observed": {"comp_full_noise005": round(b2["comp_full_mean"], 4)},
        "threshold": "comp_full(9, 0.05) > 0.80",
    })

    # P-B3
    b3 = b_lk["6|0.3"]
    results.append({
        "id": "P-B3",
        "pass": bool(b3["comp_full_mean"] < 0.70),
        "observed": {"comp_full_cap6_noise030": round(b3["comp_full_mean"], 4)},
        "threshold": "comp_full(6, 0.30) < 0.70",
    })

    # P-C1
    c1 = c_lk["0.0"]
    results.append({
        "id": "P-C1",
        "pass": bool(c1["unprobed_mse_mean"] < 0.005 and c1["unprobed_active_mean"] >= 6.0),
        "observed": {
            "unprobed_mse_b0": round(c1["unprobed_mse_mean"], 6),
            "unprobed_active_b0": round(c1["unprobed_active_mean"], 2),
        },
        "threshold": "unprobed_mse(0.0) < 0.005 and unprobed_active(0.0) >= 6.0",
    })

    # P-C2
    c2_vals = {b: c_lk[b] for b in ("0.25", "0.35", "0.5")}
    c2_ok = all(v["unprobed_mse_mean"] > 0.078 and v["unprobed_active_mean"] < 1.5 for v in c2_vals.values())
    results.append({
        "id": "P-C2",
        "pass": bool(c2_ok),
        "observed": {
            b: {
                "mse": round(v["unprobed_mse_mean"], 6),
                "active": round(v["unprobed_active_mean"], 2),
            }
            for b, v in c2_vals.items()
        },
        "threshold": "all b >= 0.25: mse > 0.078 and active < 1.5",
    })

    # P-C3
    c3 = c_lk["0.35"]
    results.append({
        "id": "P-C3",
        "pass": bool(
            c3["probed_mse_mean"] < 0.025
            and (c3["unprobed_mse_mean"] - c3["probed_mse_mean"]) > 0.05
            and c3["probed_active_mean"] >= 3.0
        ),
        "observed": {
            "unprobed_mse_b035": round(c3["unprobed_mse_mean"], 6),
            "probed_mse_b035": round(c3["probed_mse_mean"], 6),
            "mse_reduction": round(c3["unprobed_mse_mean"] - c3["probed_mse_mean"], 6),
            "probed_active_b035": round(c3["probed_active_mean"], 2),
        },
        "threshold": "probed_mse < 0.025, reduction > 0.05, probed_active >= 3.0",
    })

    return results


def render_markdown(payload: dict) -> str:
    verdicts = payload["prediction_verdicts"]
    passed = sum(1 for v in verdicts if v["pass"])
    total = len(verdicts)

    lines = [
        "# Multi-Level Codes Lab Results (`MC3` · Pre-Registered Rule 2 Check)",
        "",
        f"- **Frozen Spec SHA-256:** `{payload['freeze_spec_sha256']}`",
        f"- **Run UTC:** `{payload['run_utc']}`",
        f"- **Seeds:** `{payload['seeds']['start']}..{payload['seeds']['start'] + payload['seeds']['count'] - 1}` (`n = {payload['seeds']['count']}`)",
        f"- **Pre-Registered Scoreboard:** **{passed} / {total} PASS**",
        "",
        "## 1. Pre-Registered Prediction Scoreboard",
        "",
        "| ID | Verdict | Observed | Frozen Threshold |",
        "|---|---|---|---|",
    ]
    for v in verdicts:
        status = "PASS" if v["pass"] else "FAIL"
        lines.append(
            f"| `{v['id']}` | **{status}** | `{json.dumps(v['observed'], sort_keys=True)}` | `{v['threshold']}` |"
        )

    lines.extend([
        "",
        "## 2. Experiment A — Multi-Community Semantic Decoupling & Lock-In",
        "",
        "| `drift_loss` | `cross_freq` | Mean Final Decoupled | Std |",
        "|---|---|---|---|",
    ])
    for row in payload["exp_a_decoupling"]["grid"]:
        lines.append(
            f"| {row['drift_loss']} | {row['cross_freq']} | {row['mean_final_decoupled']:.4f} | {row['std_final_decoupled']:.4f} |"
        )
    lt = payload["exp_a_decoupling"]["lockin_test"]
    lines.extend([
        "",
        f"- Lock-in test (`drift=10.0, cross_freq=2.0 > λ*=1.667`): "
        f"`init=0.50 -> {lt['balanced']['mean_final_decoupled']:.4f}`, "
        f"`init=0.02 -> {lt['locked_surface']['mean_final_decoupled']:.4f}`.",
        "",
        "## 3. Experiment B — Iterated Learning Bottleneck & Error-Threshold Wall",
        "",
        "| `sample_cap` | `noise` | Flat Full | Flat Unseen | Comp Full | Comp Unseen |",
        "|---|---|---|---|---|---|",
    ])
    for row in payload["exp_b_bottleneck"]["grid"]:
        lines.append(
            f"| {row['sample_cap']} | {row['noise_rate']} | {row['flat_full_mean']:.4f} | "
            f"{row['flat_unseen_mean']:.4f} | {row['comp_full_mean']:.4f} | {row['comp_unseen_mean']:.4f} |"
        )

    lines.extend([
        "",
        "## 4. Experiment C — Continuous `[0, 1]` Cheap-Talk Collapse & Private Probe",
        "",
        "| `bias` | Unprobed MSE | Unprobed Active | Probed MSE | Probed Active |",
        "|---|---|---|---|---|",
    ])
    for row in payload["exp_c_strategic_collapse"]["grid"]:
        lines.append(
            f"| {row['bias']} | {row['unprobed_mse_mean']:.6f} | {row['unprobed_active_mean']:.2f} | "
            f"{row['probed_mse_mean']:.6f} | {row['probed_active_mean']:.2f} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.is_file(), f"Missing {freeze_path}")
    freeze_bytes = freeze_path.read_bytes()
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    spec = json.loads(freeze_bytes.decode("utf-8"))

    seeds = list(range(spec["seeds"]["start"], spec["seeds"]["start"] + spec["seeds"]["count"]))
    exps = spec["experiments"]

    exp_a = sim_core.run_exp_a_decoupling(exps["exp_a_decoupling"], seeds)
    exp_b = sim_core.run_exp_b_bottleneck(exps["exp_b_bottleneck"], seeds)
    exp_c = sim_core.run_exp_c_strategic_collapse(exps["exp_c_strategic_collapse"], seeds)
    verdicts = evaluate_predictions(exp_a, exp_b, exp_c)

    payload = {
        "row": "MC3",
        "freeze_spec_sha256": freeze_sha,
        "run_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seeds": spec["seeds"],
        "prediction_verdicts": verdicts,
        "exp_a_decoupling": exp_a,
        "exp_b_bottleneck": exp_b,
        "exp_c_strategic_collapse": exp_c,
    }

    (HERE / "results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_markdown(payload), encoding="utf-8")
    summary = {
        "freeze_spec_sha256": freeze_sha,
        "passed": sum(1 for v in verdicts if v["pass"]),
        "total": len(verdicts),
        "verdicts": {v["id"]: ("PASS" if v["pass"] else "FAIL") for v in verdicts},
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
