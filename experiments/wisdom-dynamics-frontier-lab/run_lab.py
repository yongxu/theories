"""Run the frozen Row `FM3` Wisdom Dynamics Frontier Boundary Lab on held-out seeds.

Usage (from repository root):
    python3 -B -O experiments/wisdom-dynamics-frontier-lab/run_lab.py --calibrate
    python3 -B -O experiments/wisdom-dynamics-frontier-lab/run_lab.py

Refuses to run held-out seeds if any frozen file differs from its SHA-256 in `FREEZE-SPEC.json`.
Zero bare `assert` statements (`-B -O` safe); zero absolute home paths.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim  # noqa: E402

SPEC_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_PATH = HERE / "results.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
FROZEN_FILES: tuple[str, ...] = ("PROTOCOL.md", "sim.py", "run_lab.py", "test_lab.py")
ORDER: tuple[str, ...] = ("EXP_M1", "EXP_M2", "EXP_M3", "EXP_M4", "EXP_M5")


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_spec() -> dict[str, Any]:
    return json.loads(SPEC_PATH.read_text(encoding="utf-8"))


def verify_freeze(spec: dict[str, Any]) -> None:
    sim.require(
        spec.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "FREEZE-SPEC.json missing overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    hashes = spec.get("frozen_file_sha256") or {}
    sim.require(set(hashes.keys()) == set(FROZEN_FILES), "frozen_file_sha256 keys mismatch")
    for name in FROZEN_FILES:
        actual = sha256_of(HERE / name)
        sim.require(hashes.get(name) == actual, f"frozen file changed after freeze: {name}")
    registered = {c["id"]: c["statement"] for c in spec["pre_registered_criteria"]}
    sim.require(registered == sim.CRITERIA_STATEMENTS, "criteria mismatch with sim.CRITERIA_STATEMENTS")
    s = spec["seeds"]
    sim.require(
        s["dev_first"] == sim.DEV_SEEDS[0]
        and s["dev_last"] == sim.DEV_SEEDS[-1]
        and s["heldout_first"] == sim.HELD_OUT_SEEDS[0]
        and s["heldout_last"] == sim.HELD_OUT_SEEDS[-1]
        and s["n_per_arm"] == len(sim.HELD_OUT_SEEDS) == sim.N_PER_ARM,
        "seed ranges mismatch",
    )
    sim.require(not (set(sim.DEV_SEEDS) & set(sim.HELD_OUT_SEEDS)), "dev and heldout seeds overlap")


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / float(2 ** n)


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> list[float]:
    if n == 0:
        return [0.0, 1.0]
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)]


def evaluate_suite(seeds: tuple[int, ...]) -> dict[str, Any]:
    n = len(seeds)

    def _agg_m1() -> tuple[dict[str, Any], dict[str, Any]]:
        part = [sim.run_m1("M1_partitioned_local_shock", s) for s in seeds]
        cent = [sim.run_m1("M1_central_bottleneck", s) for s in seeds]
        wall = [sim.run_m1("WALL_M1_correlated_shock", s) for s in seeds]
        cell0_col = sum(1 for r in part if r["cell0_collapsed"])
        surv3 = sum(1 for r in part if r["surviving_cells"] >= 3)
        cent_col = sum(1 for r in cent if r["collapsed"])
        cent_bnd = sum(1 for r in cent if r["within_bound"])
        wall_multi = sum(1 for r in wall if r["multi_cell_collapsed"])
        wins = sum(1 for p, w in zip(part, wall) if w["multi_cell_collapsed"] and not p["multi_cell_collapsed"])
        losses = sum(1 for p, w in zip(part, wall) if p["multi_cell_collapsed"] and not w["multi_cell_collapsed"])
        p_val = exact_one_sided_sign_test(wins, losses)
        passed = (cell0_col / n >= 0.90) and (surv3 / n >= 0.90) and (cent_col / n >= 0.95) and (cent_bnd == cent_col) and (wall_multi / n >= 0.95) and (p_val < 0.01)
        crit = {"id": "C1_m1_partitioned_vs_central_and_wall", "passed": passed, "p_value": p_val, "observed": f"part_cell0={cell0_col}/{n}, surv>=3={surv3}/{n}, cent={cent_col}/{n}, wall_multi={wall_multi}/{n}, p={p_val:.3e}"}
        arms = {
            "M1_partitioned_local_shock": {"n": n, "cell0_collapsed": cell0_col, "surviving_ge_3": surv3, "multi_cell_collapsed": sum(1 for r in part if r["multi_cell_collapsed"]), "wilson_surv3": wilson_ci(surv3, n)},
            "M1_central_bottleneck": {"n": n, "collapsed": cent_col, "within_bound": cent_bnd, "wilson_collapsed": wilson_ci(cent_col, n)},
            "WALL_M1_correlated_shock": {"n": n, "multi_cell_collapsed": wall_multi, "status": ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"], "wilson_multi": wilson_ci(wall_multi, n)},
        }
        return arms, crit

    def _agg_m2() -> tuple[dict[str, Any], dict[str, Any]]:
        trap = [sim.run_m2("M2_suspicion_trap", s) for s in seeds]
        rep = [sim.run_m2("M2_verifiable_repair", s) for s in seeds]
        wall = [sim.run_m2("WALL_M2_deceptive_repair_signal", s) for s in seeds]
        trap_col = sum(1 for r in trap if r["collapsed"] and r["trapped"])
        rep_rec = sum(1 for r in rep if r["recovered"])
        rep_col = sum(1 for r in rep if r["collapsed"])
        wall_col = sum(1 for r in wall if r["collapsed"] and r["proxy_ok"] and r["pre_alarms"] == 0)
        wins = sum(1 for r_a, w_a in zip(rep, wall) if w_a["collapsed"] and not r_a["collapsed"])
        losses = sum(1 for r_a, w_a in zip(rep, wall) if r_a["collapsed"] and not w_a["collapsed"])
        p_val = exact_one_sided_sign_test(wins, losses)
        passed = (trap_col / n >= 0.95) and (rep_rec / n >= 0.90) and (rep_col / n <= 0.10) and (wall_col / n >= 0.90) and (p_val < 0.01)
        crit = {"id": "C2_m2_trap_repair_and_deceptive_wall", "passed": passed, "p_value": p_val, "observed": f"trap_col={trap_col}/{n}, rep_rec={rep_rec}/{n}, rep_col={rep_col}/{n}, wall_silent_col={wall_col}/{n}, p={p_val:.3e}"}
        arms = {
            "M2_suspicion_trap": {"n": n, "trapped_and_collapsed": trap_col, "wilson": wilson_ci(trap_col, n)},
            "M2_verifiable_repair": {"n": n, "recovered": rep_rec, "collapsed": rep_col, "wilson_collapsed": wilson_ci(rep_col, n)},
            "WALL_M2_deceptive_repair_signal": {"n": n, "silent_proxy_collapsed": wall_col, "status": ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"], "wilson": wilson_ci(wall_col, n)},
        }
        return arms, crit

    def _agg_m3() -> tuple[dict[str, Any], dict[str, Any]]:
        band = [sim.run_m3("M3_hormetic_band", s) for s in seeds]
        over = [sim.run_m3("M3_high_dose_overload", s) for s in seeds]
        wall = [sim.run_m3("WALL_M3_hormetic_threshold_overshoot", s) for s in seeds]
        band_col = sum(1 for r in band if r["collapsed"])
        band_fa = sum(1 for r in band if r["alarmed"])
        over_col = sum(1 for r in over if r["collapsed"] and r["within_bound"])
        wall_pre = sum(1 for r in wall if r["pre_t8_collapse"])
        wall_col = sum(1 for r in wall if r["collapsed"])
        wins = sum(1 for b_r, w_r in zip(band, wall) if w_r["collapsed"] and not b_r["collapsed"])
        losses = sum(1 for b_r, w_r in zip(band, wall) if b_r["collapsed"] and not w_r["collapsed"])
        p_val = exact_one_sided_sign_test(wins, losses)
        passed = (band_col / n <= 0.05) and (band_fa / n <= 0.125) and (over_col / n >= 0.95) and (wall_pre == 0) and (wall_col / n >= 0.90) and (p_val < 0.01)
        crit = {"id": "C3_m3_hormesis_overload_and_wall", "passed": passed, "p_value": p_val, "observed": f"band_col={band_col}/{n}, fa={band_fa}/{n}, over_col_bnd={over_col}/{n}, wall_pre={wall_pre}, wall_col={wall_col}/{n}, p={p_val:.3e}"}
        arms = {
            "M3_hormetic_band": {"n": n, "collapsed": band_col, "false_alarms": band_fa, "wilson_collapsed": wilson_ci(band_col, n)},
            "M3_high_dose_overload": {"n": n, "collapsed_within_bound": over_col, "wilson": wilson_ci(over_col, n)},
            "WALL_M3_hormetic_threshold_overshoot": {"n": n, "pre_t8_collapses": wall_pre, "collapsed": wall_col, "status": ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"], "wilson": wilson_ci(wall_col, n)},
        }
        return arms, crit

    def _agg_m4() -> tuple[dict[str, Any], dict[str, Any]]:
        probe = [sim.run_m4("M4_dense_probe_erosion", s) for s in seeds]
        unw = [sim.run_m4("M4_overlay_unwinding", s) for s in seeds]
        wall = [sim.run_m4("WALL_M4_ambient_zero_margin_drift", s) for s in seeds]
        probe_col = sum(1 for r in probe if r["collapsed"])
        unw_col = sum(1 for r in unw if r["collapsed"])
        wall_col = sum(1 for r in wall if r["collapsed"])
        wall_pa = sum(1 for r in wall if r["pre_alarm"])
        wins = sum(1 for u_r, p_r in zip(unw, probe) if p_r["collapsed"] and not u_r["collapsed"])
        losses = sum(1 for u_r, p_r in zip(unw, probe) if u_r["collapsed"] and not p_r["collapsed"])
        p_val = exact_one_sided_sign_test(wins, losses)
        passed = (probe_col / n >= 0.95) and (unw_col / n <= 0.10) and (p_val < 0.01) and (wall_col / n >= 0.95) and (wall_pa / n <= 0.05)
        crit = {"id": "C4_m4_probe_unwind_and_ambient_wall", "passed": passed, "p_value": p_val, "observed": f"probe_col={probe_col}/{n}, unwind_col={unw_col}/{n}, wall_col={wall_col}/{n}, wall_pre_alarm={wall_pa}/{n}, p={p_val:.3e}"}
        arms = {
            "M4_dense_probe_erosion": {"n": n, "collapsed": probe_col, "wilson": wilson_ci(probe_col, n)},
            "M4_overlay_unwinding": {"n": n, "collapsed": unw_col, "wilson": wilson_ci(unw_col, n)},
            "WALL_M4_ambient_zero_margin_drift": {"n": n, "collapsed": wall_col, "pre_alarms": wall_pa, "status": ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"], "wilson": wilson_ci(wall_col, n)},
        }
        return arms, crit

    def _agg_m5() -> tuple[dict[str, Any], dict[str, Any]]:
        rem = [sim.run_m5("M5_periodic_remission", s) for s in seeds]
        byp = [sim.run_m5("M5_prozbul_bypass", s) for s in seeds]
        hx = [sim.run_m5("M5_hxaro_staggered", s) for s in seeds]
        wall = [sim.run_m5("WALL_M5_synchronized_dual_drought", s) for s in seeds]
        rem_ok = sum(1 for r in rem if r["bounded"])
        byp_bad = sum(1 for r in byp if r["breached"])
        hx_ok = sum(1 for r in hx if r["both_safe"])
        wall_bad = sum(1 for r in wall if r["breached"])
        wins = sum(1 for h_r, w_r in zip(hx, wall) if w_r["breached"] and not h_r["breached"])
        losses = sum(1 for h_r, w_r in zip(hx, wall) if h_r["breached"] and not w_r["breached"])
        p_val = exact_one_sided_sign_test(wins, losses)
        passed = (rem_ok == n) and (byp_bad == n) and (hx_ok / n >= 0.90) and (wall_bad / n >= 0.95) and (p_val < 0.01)
        crit = {"id": "C5_m5_remission_hxaro_and_dual_wall", "passed": passed, "p_value": p_val, "observed": f"rem_ok={rem_ok}/{n}, bypass_breach={byp_bad}/{n}, hxaro_safe={hx_ok}/{n}, wall_dual_breach={wall_bad}/{n}, p={p_val:.3e}"}
        arms = {
            "M5_periodic_remission": {"n": n, "bounded_le_14": rem_ok, "wilson": wilson_ci(rem_ok, n)},
            "M5_prozbul_bypass": {"n": n, "breached_gt_14": byp_bad, "wilson": wilson_ci(byp_bad, n)},
            "M5_hxaro_staggered": {"n": n, "both_safe": hx_ok, "wilson": wilson_ci(hx_ok, n)},
            "WALL_M5_synchronized_dual_drought": {"n": n, "breached": wall_bad, "status": ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"], "wilson": wilson_ci(wall_bad, n)},
        }
        return arms, crit

    m1_arms, c1 = _agg_m1()
    m2_arms, c2 = _agg_m2()
    m3_arms, c3 = _agg_m3()
    m4_arms, c4 = _agg_m4()
    m5_arms, c5 = _agg_m5()
    criteria = [c1, c2, c3, c4, c5]
    return {
        "row": "FM3",
        "lab": "wisdom-dynamics-frontier-lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "n_per_arm": n,
        "criteria_passed": sum(1 for c in criteria if c["passed"]),
        "criteria_total": len(criteria),
        "criteria": criteria,
        "experiments": {
            "EXP_M1": m1_arms,
            "EXP_M2": m2_arms,
            "EXP_M3": m3_arms,
            "EXP_M4": m4_arms,
            "EXP_M5": m5_arms,
        },
    }


def render_markdown(res: dict[str, Any], spec_sha: str) -> str:
    lines = [
        "# Wisdom Dynamics Frontier Boundary Lab (`M1–M5`) — Held-Out Empirical Results",
        "",
        "Generated once by `run_lab.py` from the SHA-256 frozen engine; do not edit by hand.",
        "",
        f"- Row: `FM3`; lab: `{res['lab']}`",
        f"- Held-out seeds: `{sim.HELD_OUT_SEEDS[0]}..{sim.HELD_OUT_SEEDS[-1]}` (`N = {res['n_per_arm']}` per arm, disjoint from dev calibration `{sim.DEV_SEEDS[0]}..{sim.DEV_SEEDS[-1]}`)",
        f"- Frozen `FREEZE-SPEC.json` SHA-256: `{spec_sha}`",
        f"- Overall certification (`AGENTS.md` Rule 2): **`{res['overall_certification']}`**",
        f"- Pre-registered criteria passed: **{res['criteria_passed']} / {res['criteria_total']}**",
        "",
        "Reproduce: `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-dynamics-frontier-lab/run_lab.py`",
        "",
        "## 1. Pre-Registered Criteria Summary",
        "",
        "| Criterion | Verdict | Observed |",
        "|---|---|---|",
    ]
    for c in res["criteria"]:
        lines.append(f"| `{c['id']}` | {'PASS' if c['passed'] else 'FAIL'} | {c['observed']} |")
    lines += [
        "",
        "## 2. Failure Walls Confirmed (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)",
        "",
        f"- `WALL_M1_correlated_shock`: {res['experiments']['EXP_M1']['WALL_M1_correlated_shock']['multi_cell_collapsed']}/{res['n_per_arm']} multi-cell failures under global correlated shock.",
        f"- `WALL_M2_deceptive_repair_signal`: {res['experiments']['EXP_M2']['WALL_M2_deceptive_repair_signal']['silent_proxy_collapsed']}/{res['n_per_arm']} silent reserve collapses behind benign trust proxy (`CONE_UNREFUTABLE_BLIND_SPOT`).",
        f"- `WALL_M3_hormetic_threshold_overshoot`: {res['experiments']['EXP_M3']['WALL_M3_hormetic_threshold_overshoot']['collapsed']}/{res['n_per_arm']} post-drift collapses (`pre_t8 = 0`).",
        f"- `WALL_M4_ambient_zero_margin_drift`: {res['experiments']['EXP_M4']['WALL_M4_ambient_zero_margin_drift']['collapsed']}/{res['n_per_arm']} unmonitored collapses (`0` pre-alarms, `CONE_UNREFUTABLE_BLIND_SPOT`).",
        f"- `WALL_M5_synchronized_dual_drought`: {res['experiments']['EXP_M5']['WALL_M5_synchronized_dual_drought']['breached']}/{res['n_per_arm']} reciprocal-pair breaches under simultaneous drought.",
    ]
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--calibrate", action="store_true", help="Run on dev calibration seeds 2001..2020 only")
    args = ap.parse_args()
    if args.calibrate:
        cal = evaluate_suite(sim.DEV_SEEDS)
        print(json.dumps({"mode": "calibrate", "criteria_passed": cal["criteria_passed"], "criteria_total": cal["criteria_total"], "criteria": cal["criteria"]}, indent=2))
        sim.require(cal["criteria_passed"] == cal["criteria_total"], "Calibration failed criteria")
        return 0
    spec = load_spec()
    verify_freeze(spec)
    res = evaluate_suite(sim.HELD_OUT_SEEDS)
    res["freeze_spec_sha256"] = sha256_of(SPEC_PATH)
    res["frozen_file_sha256"] = spec["frozen_file_sha256"]
    RESULTS_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_markdown(res, res["freeze_spec_sha256"]), encoding="utf-8")
    print(json.dumps({"mode": "heldout", "criteria_passed": res["criteria_passed"], "criteria_total": res["criteria_total"], "freeze_spec_sha256": res["freeze_spec_sha256"]}, indent=2))
    sim.require(res["criteria_passed"] == res["criteria_total"], "Held-out evaluation failed criteria")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
