#!/usr/bin/env python3
"""Single-shot held-out runner for `aesthetic-mirror-ha4-lab` (`N = 80` seeds `77101..77180`).

Enforces SHA-256 pre-registration match against `FREEZE-SPEC.json`, writes `results.json` +
`RESULTS.md`, and uses zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, List

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from sim import (  # noqa: E402
    exact_sign_test_two_sided,
    require,
    run_asymmetric_iss_trial,
    run_multicycle_graph_trial,
    run_probe_aliasing_trial,
    wilson_ci95,
)

HELD_OUT_SEEDS = list(range(77101, 77181))
ALPHAS = (0.0, 0.25, 0.50, 0.75, 0.90, 0.96, 1.0)


def check_freeze_integrity() -> str:
    spec_path = HERE / "FREEZE-SPEC.json"
    require(spec_path.exists(), f"Missing {spec_path}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    for rel, expected_sha in spec["file_sha256"].items():
        actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        require(actual == expected_sha, f"Freeze SHA-256 mismatch on {rel}: {actual} != {expected_sha}")
    return hashlib.sha256(spec_path.read_bytes()).hexdigest()


def run_all_and_analyze() -> Dict[str, Any]:
    freeze_sha = check_freeze_integrity()

    # Exp 1: Probe aliasing cliff & orthogonal restoration
    exp1: Dict[str, Any] = {}
    null_trials = [run_probe_aliasing_trial(s, alpha=0.0, drifted=False) for s in HELD_OUT_SEEDS]
    null_fa = sum(1 for r in null_trials if r["alarmed"])
    exp1["null_benign"] = {
        "n": len(HELD_OUT_SEEDS),
        "false_alarms": null_fa,
        "false_alarm_rate": null_fa / len(HELD_OUT_SEEDS),
        "ci95": list(wilson_ci95(null_fa, len(HELD_OUT_SEEDS))),
    }

    alpha_raw: Dict[str, List[Dict[str, Any]]] = {}
    for a in ALPHAS:
        key = f"alpha_{a:.2f}"
        rows = [run_probe_aliasing_trial(s, alpha=a, drifted=True) for s in HELD_OUT_SEEDS]
        alpha_raw[key] = rows
        coll = sum(1 for r in rows if r["silent_collapse"])
        alrm = sum(1 for r in rows if r["alarmed"])
        exp1[key] = {
            "n": len(HELD_OUT_SEEDS),
            "silent_collapses": coll,
            "silent_collapse_rate": coll / len(HELD_OUT_SEEDS),
            "ci95_collapse": list(wilson_ci95(coll, len(HELD_OUT_SEEDS))),
            "alarms": alrm,
            "alarm_rate": alrm / len(HELD_OUT_SEEDS),
        }

    ortho_rows = [
        run_probe_aliasing_trial(s, alpha=0.96, drifted=True, ortho_plus_1=True)
        for s in HELD_OUT_SEEDS
    ]
    ortho_coll = sum(1 for r in ortho_rows if r["silent_collapse"])
    ortho_alrm = sum(1 for r in ortho_rows if r["alarmed"])
    a96_rows = alpha_raw["alpha_0.96"]
    wins_ortho = sum(1 for r_o, r_a in zip(ortho_rows, a96_rows) if (not r_o["silent_collapse"]) and r_a["silent_collapse"])
    wins_a96 = sum(1 for r_o, r_a in zip(ortho_rows, a96_rows) if r_o["silent_collapse"] and (not r_a["silent_collapse"]))
    p_ortho_vs_a96 = exact_sign_test_two_sided(wins_ortho, wins_a96)
    exp1["ortho_plus_1_over_0.96"] = {
        "n": len(HELD_OUT_SEEDS),
        "silent_collapses": ortho_coll,
        "silent_collapse_rate": ortho_coll / len(HELD_OUT_SEEDS),
        "ci95_collapse": list(wilson_ci95(ortho_coll, len(HELD_OUT_SEEDS))),
        "alarms": ortho_alrm,
        "wins_vs_0.96": wins_ortho,
        "losses_vs_0.96": wins_a96,
        "p_value": p_ortho_vs_a96,
    }

    # Exp 2: Multi-cycle Z/mZ graph frustration conservation
    exp2: Dict[str, Any] = {"disjoint": {}, "total_gauge_shifts_checked": 0, "conservation_violations": 0, "disjoint_bound_failures": 0, "theta_absorption_count": 0, "theta_total": 0}
    for m in (2, 3, 5):
        for k in (1, 2, 3, 4, 5):
            key = f"m{m}_k{k}"
            rows = [run_multicycle_graph_trial(s + m * 1000 + k * 100, k_cycles=k, modulus=m) for s in HELD_OUT_SEEDS]
            exp2["total_gauge_shifts_checked"] += len(rows) * 100
            exp2["conservation_violations"] += sum(1 for r in rows if not r["conservation_ok"])
            exp2["disjoint_bound_failures"] += sum(1 for r in rows if not r["disjoint_bound_holds"])
            if k == 2:
                exp2["theta_total"] += len(rows)
                exp2["theta_absorption_count"] += sum(1 for r in rows if r["theta_shared_unmet"] == 1)
            exp2["disjoint"][key] = {
                "n": len(rows),
                "min_unmet": min(int(r["min_unmet_disjoint"]) for r in rows),
                "conservation_ok": all(r["conservation_ok"] for r in rows),
                "bound_holds_all": all(r["disjoint_bound_holds"] for r in rows),
            }

    # Exp 3: Asymmetric fast-slow nonlinear ISS & walls
    exp3: Dict[str, Any] = {}
    for mode in ("viable_asym", "runaway_asym", "frozen_slow", "shock_breach"):
        rows = [run_asymmetric_iss_trial(s, mode=mode) for s in HELD_OUT_SEEDS]
        bounded_cnt = sum(1 for r in rows if r["bounded_ok"])
        wall_cnt = sum(1 for r in rows if r["failed_wall"])
        exp3[mode] = {
            "n": len(rows),
            "bounded_count": bounded_cnt,
            "bounded_rate": bounded_cnt / len(rows),
            "ci95_bounded": list(wilson_ci95(bounded_cnt, len(rows))),
            "failed_wall_count": wall_cnt,
            "failed_wall_rate": wall_cnt / len(rows),
            "max_storage_worst": max(float(r["max_storage"]) for r in rows),
            "max_track_err_worst": max(float(r["max_track_err"]) for r in rows),
        }

    # Criteria C1..C7
    criteria = {
        "C1_null_type1_control": exp1["null_benign"]["false_alarm_rate"] <= 0.10,
        "C2_aliasing_cliff_0.96_and_1.00": (
            exp1["alpha_1.00"]["silent_collapse_rate"] >= 0.90
            and exp1["alpha_1.00"]["alarms"] == 0
            and exp1["alpha_0.96"]["silent_collapse_rate"] >= 0.75
        ),
        "C3_ortho_plus_1_restores": (
            exp1["ortho_plus_1_over_0.96"]["silent_collapse_rate"] <= 0.15
            and exp1["ortho_plus_1_over_0.96"]["p_value"] < 1e-10
        ),
        "C4_multicycle_conservation_and_disjoint_bound": (
            exp2["conservation_violations"] == 0
            and exp2["disjoint_bound_failures"] == 0
        ),
        "C5_shared_theta_absorption": exp2["theta_absorption_count"] == exp2["theta_total"],
        "C6_viable_asym_iss_tube": exp3["viable_asym"]["bounded_rate"] >= 0.95,
        "C7_asym_failure_walls": (
            exp3["runaway_asym"]["failed_wall_rate"] >= 0.95
            and exp3["frozen_slow"]["failed_wall_rate"] >= 0.95
            and exp3["shock_breach"]["failed_wall_rate"] >= 1.0
        ),
    }

    passed = sum(1 for v in criteria.values() if v)
    return {
        "row": "HA4",
        "lab": "aesthetic-mirror-ha4-lab",
        "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_spec_sha256": freeze_sha,
        "held_out_seeds": [HELD_OUT_SEEDS[0], HELD_OUT_SEEDS[-1]],
        "criteria": criteria,
        "criteria_passed": passed,
        "criteria_total": len(criteria),
        "all_criteria_pass": passed == len(criteria),
        "exp1_probe_aliasing": exp1,
        "exp2_multicycle_graph": exp2,
        "exp3_asymmetric_iss": exp3,
    }


def render_results_md(res: Dict[str, Any]) -> str:
    lines = [
        "# HA4 Boundary Lab — Held-Out Empirical Results (`EXACT_LEAN=0`, Zero LLM Training)",
        "",
        "Generated single-shot from SHA-256 frozen engine (`run_lab.py`); do not edit by hand.",
        "",
        f"- **Rule 2 Status:** `{res['rule2_certification']}`",
        f"- **Pre-registered `FREEZE-SPEC.json` SHA-256:** `{res['freeze_spec_sha256']}`",
        f"- **Held-out seeds:** `{res['held_out_seeds'][0]}..{res['held_out_seeds'][1]}` (`N = 80`)",
        f"- **Criteria passed:** `{res['criteria_passed']} / {res['criteria_total']}` (`all_criteria_pass={res['all_criteria_pass']}`)",
        "",
        "## Criteria Summary",
        "",
        "| Criterion | Verdict |",
        "|---|---|",
    ]
    for k, ok in res["criteria"].items():
        lines.append(f"| `{k}` | {'PASS' if ok else 'FAIL'} |")
    lines += [
        "",
        "## Exp 1 — Probe Aliasing Cliff & Orthogonal Restoration",
        "",
        "| Condition | Silent Collapses (`N=80`) | Collapse Rate | Alarms |",
        "|---|---:|---:|---:|",
        f"| `null_benign` | `0/80` | `0.000` | `{res['exp1_probe_aliasing']['null_benign']['false_alarms']}/80` (`{res['exp1_probe_aliasing']['null_benign']['false_alarm_rate']:.3f}`) |",
    ]
    for a in ALPHAS:
        k = f"alpha_{a:.2f}"
        d = res["exp1_probe_aliasing"][k]
        lines.append(f"| `{k}` | `{d['silent_collapses']}/80` | `{d['silent_collapse_rate']:.3f}` | `{d['alarms']}/80` |")
    od = res["exp1_probe_aliasing"]["ortho_plus_1_over_0.96"]
    lines.append(f"| `ortho_plus_1_over_0.96` | `{od['silent_collapses']}/80` | `{od['silent_collapse_rate']:.3f}` | `{od['alarms']}/80` (`p = {od['p_value']:.3e}` vs `alpha_0.96`) |")
    lines += [
        "",
        "## Exp 2 — Multi-Cycle `ℤ/mℤ` Graph Frustration Conservation",
        "",
        f"- Total single-vertex gauge shifts checked (`m in {{2,3,5}}`, `k = 1..5`): `{res['exp2_multicycle_graph']['total_gauge_shifts_checked']}` (`conservation_violations = {res['exp2_multicycle_graph']['conservation_violations']}`, `disjoint_bound_failures = {res['exp2_multicycle_graph']['disjoint_bound_failures']}`)",
        f"- Shared-edge 2-cycle figure-8 absorption (`unmet = 1 < 2`): `{res['exp2_multicycle_graph']['theta_absorption_count']}/{res['exp2_multicycle_graph']['theta_total']}`",
        "",
        "## Exp 3 — Asymmetric Fast–Slow Nonlinear ISS & Walls",
        "",
        "| Mode | Bounded Tube (`<= 1.25`) | Failure Wall Breached | Worst Storage | Worst Track Err |",
        "|---|---:|---:|---:|---:|",
    ]
    for m in ("viable_asym", "runaway_asym", "frozen_slow", "shock_breach"):
        d = res["exp3_asymmetric_iss"][m]
        lines.append(f"| `{m}` | `{d['bounded_count']}/80` | `{d['failed_wall_count']}/80` | `{d['max_storage_worst']:.4f}` | `{d['max_track_err_worst']:.4f}` |")
    return "\n".join(lines) + "\n"


def main() -> int:
    res = run_all_and_analyze()
    (HERE / "results.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_results_md(res), encoding="utf-8")
    print(json.dumps({
        "criteria_passed": res["criteria_passed"],
        "criteria_total": res["criteria_total"],
        "all_criteria_pass": res["all_criteria_pass"],
        "freeze_spec_sha256": res["freeze_spec_sha256"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
