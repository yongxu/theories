#!/usr/bin/env python3
"""Single-shot held-out runner for `item12-scope-phase-boundary-lab` (`N = 80` seeds `79101..79180`).

Supports `--calibrate` on disjoint dev seeds `1001..1020` BEFORE freezing `FREEZE-SPEC.json`.
In default held-out mode, enforces SHA-256 pre-registration match against `FREEZE-SPEC.json`,
writes `results.json` + `RESULTS.md`, and uses zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

import argparse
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
    CRITERIA_STATEMENTS,
    exact_sign_test_two_sided,
    require,
    run_coupling_evolution_trial,
    run_olg_crux_trial,
    run_stochastic_threshold_trial,
    wilson_ci95,
)

DEV_SEEDS = list(range(1001, 1021))
HELD_OUT_SEEDS = list(range(79101, 79181))


def check_freeze_integrity() -> str:
    spec_path = HERE / "FREEZE-SPEC.json"
    require(spec_path.exists(), f"Missing {spec_path}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    for rel, expected_sha in spec["file_sha256"].items():
        actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        require(actual == expected_sha, f"Freeze SHA-256 mismatch on {rel}: {actual} != {expected_sha}")
    return hashlib.sha256(spec_path.read_bytes()).hexdigest()


def run_suite(seeds: List[int], freeze_sha: str, split_name: str) -> Dict[str, Any]:
    n = len(seeds)

    # EXP1: Endogenous Coupling Evolution & Wall-Building Trap
    exp1: Dict[str, Any] = {}
    exp1_raw: Dict[str, List[Dict[str, Any]]] = {}
    for arm in (
        "P1_0_null_coupled_baseline",
        "P1_1_reciprocal_lock_above_threshold",
        "P1_2_wall_it12_1_decoupling_trap",
        "P1_3_hysteresis_irreversible_wall",
    ):
        rows = [run_coupling_evolution_trial(s, arm=arm) for s in seeds]
        exp1_raw[arm] = rows
        locked_cnt = sum(1 for r in rows if r["increasing_in_own_locked"])
        sev_cnt = sum(1 for r in rows if r["ever_severed"])
        rest_cnt = sum(1 for r in rows if r["restored"])
        coll_cnt = sum(1 for r in rows if r["collapsed"])
        alrm_cnt = sum(1 for r in rows if r["alarmed"])
        exp1[arm] = {
            "n": n,
            "locked_count": locked_cnt,
            "locked_rate": locked_cnt / n,
            "severed_count": sev_cnt,
            "severed_rate": sev_cnt / n,
            "restored_count": rest_cnt,
            "restored_rate": rest_cnt / n,
            "collapsed_count": coll_cnt,
            "collapsed_rate": coll_cnt / n,
            "ci95_collapsed": list(wilson_ci95(coll_cnt, n)),
            "alarm_count": alrm_cnt,
            "alarm_rate": alrm_cnt / n,
        }

    w_p12 = sum(
        1 for r1, r2 in zip(exp1_raw["P1_1_reciprocal_lock_above_threshold"], exp1_raw["P1_2_wall_it12_1_decoupling_trap"])
        if (not r1["collapsed"]) and r2["collapsed"]
    )
    l_p12 = sum(
        1 for r1, r2 in zip(exp1_raw["P1_1_reciprocal_lock_above_threshold"], exp1_raw["P1_2_wall_it12_1_decoupling_trap"])
        if r1["collapsed"] and (not r2["collapsed"])
    )
    p_p1_vs_wall1 = exact_sign_test_two_sided(w_p12, l_p12)

    w_p13 = sum(
        1 for r1, r3 in zip(exp1_raw["P1_1_reciprocal_lock_above_threshold"], exp1_raw["P1_3_hysteresis_irreversible_wall"])
        if r1["coupled_at_end"] and (not r3["coupled_at_end"])
    )
    l_p13 = sum(
        1 for r1, r3 in zip(exp1_raw["P1_1_reciprocal_lock_above_threshold"], exp1_raw["P1_3_hysteresis_irreversible_wall"])
        if (not r1["coupled_at_end"]) and r3["coupled_at_end"]
    )
    p_p1_vs_hyst = exact_sign_test_two_sided(w_p13, l_p13)
    exp1["p_p1_1_vs_wall_it12_1_collapse"] = p_p1_vs_wall1
    exp1["p_p1_1_vs_p1_3_coupled"] = p_p1_vs_hyst

    # EXP2: Stochastic Signal-Headroom Phase Law
    exp2: Dict[str, Any] = {}
    exp2_raw: Dict[str, List[Dict[str, Any]]] = {}
    for arm in (
        "P2_0_exogenous_noise_null",
        "P2_1_wall_it12_2_subthreshold",
        "P2_2_suprathreshold_sprt_emergence",
        "P2_3_coarse_quantized_dpi_loss",
    ):
        rows = [run_stochastic_threshold_trial(s, arm=arm) for s in seeds]
        exp2_raw[arm] = rows
        sprt_err = sum(1 for r in rows if r["sprt_error"])
        np_err = sum(1 for r in rows if r["np_error"])
        ville_err = sum(1 for r in rows if r["ville_error"])
        pre_sw = sum(1 for r in rows if r["pre_breach_switch"])
        dpi_ok = sum(1 for r in rows if r["kl_dpi_holds"])
        exp2[arm] = {
            "n": n,
            "t_headroom": rows[0]["t_headroom"],
            "kl_fine": rows[0]["kl_fine"],
            "kl_used": rows[0]["kl_used"],
            "snr_budget": rows[0]["snr_budget"],
            "le_cam_lb": rows[0]["le_cam_lb"],
            "kl_dpi_all_hold": dpi_ok == n,
            "pre_breach_switch_count": pre_sw,
            "pre_breach_switch_rate": pre_sw / n,
            "sprt_error_count": sprt_err,
            "sprt_error_rate": sprt_err / n,
            "ci95_sprt_error": list(wilson_ci95(sprt_err, n)),
            "np_error_count": np_err,
            "np_error_rate": np_err / n,
            "ville_error_count": ville_err,
            "ville_error_rate": ville_err / n,
        }

    w_p2_sub = sum(
        1 for r2, r1 in zip(exp2_raw["P2_2_suprathreshold_sprt_emergence"], exp2_raw["P2_1_wall_it12_2_subthreshold"])
        if (not r2["sprt_error"]) and r1["sprt_error"]
    )
    l_p2_sub = sum(
        1 for r2, r1 in zip(exp2_raw["P2_2_suprathreshold_sprt_emergence"], exp2_raw["P2_1_wall_it12_2_subthreshold"])
        if r2["sprt_error"] and (not r1["sprt_error"])
    )
    p_p2_sprt_vs_wall2 = exact_sign_test_two_sided(w_p2_sub, l_p2_sub)

    w_p2_dpi = sum(
        1 for r2, r3 in zip(exp2_raw["P2_2_suprathreshold_sprt_emergence"], exp2_raw["P2_3_coarse_quantized_dpi_loss"])
        if (not r2["sprt_error"]) and r3["sprt_error"]
    )
    l_p2_dpi = sum(
        1 for r2, r3 in zip(exp2_raw["P2_2_suprathreshold_sprt_emergence"], exp2_raw["P2_3_coarse_quantized_dpi_loss"])
        if r2["sprt_error"] and (not r3["sprt_error"])
    )
    p_p2_fine_vs_coarse = exact_sign_test_two_sided(w_p2_dpi, l_p2_dpi)
    exp2["p_p2_2_vs_wall_it12_2"] = p_p2_sprt_vs_wall2
    exp2["p_p2_2_vs_coarse_dpi"] = p_p2_fine_vs_coarse

    # EXP3: OLG Transitive Scope Lift vs Terminal Cutoff & Crux
    exp3: Dict[str, Any] = {}
    exp3_raw: Dict[str, List[Dict[str, Any]]] = {}
    for arm in (
        "P3_0_olg_unbounded_handoff",
        "P3_1_wall_it12_3_terminal_cutoff",
        "P3_2_crux_equivalence_and_indep_check",
    ):
        rows = [run_olg_crux_trial(s, arm=arm) for s in seeds]
        exp3_raw[arm] = rows
        pre_ok = sum(1 for r in rows if r["pre_cutoff_preserved"])
        down_ok = sum(1 for r in rows if r["downstream_unbounded_preserved"])
        post_drop = sum(1 for r in rows if r["post_terminal_dropped"])
        crux_ok = sum(1 for r in rows if r["crux_agrees_with_invariance"])
        ident_ok = sum(1 for r in rows if r["identical_pre_cutoff_orbits"])
        exp3[arm] = {
            "n": n,
            "pre_cutoff_preserved_count": pre_ok,
            "pre_cutoff_preserved_rate": pre_ok / n,
            "downstream_unbounded_count": down_ok,
            "downstream_unbounded_rate": down_ok / n,
            "post_terminal_dropped_count": post_drop,
            "post_terminal_dropped_rate": post_drop / n,
            "crux_agrees_count": crux_ok,
            "identical_pre_cutoff_orbits_count": ident_ok,
            "identical_pre_cutoff_orbits_rate": ident_ok / n,
        }

    w_p3 = sum(
        1 for r0, r1 in zip(exp3_raw["P3_0_olg_unbounded_handoff"], exp3_raw["P3_1_wall_it12_3_terminal_cutoff"])
        if r0["downstream_unbounded_preserved"] and r1["post_terminal_dropped"]
    )
    l_p3 = sum(
        1 for r0, r1 in zip(exp3_raw["P3_0_olg_unbounded_handoff"], exp3_raw["P3_1_wall_it12_3_terminal_cutoff"])
        if (not r0["downstream_unbounded_preserved"]) and (not r1["post_terminal_dropped"])
    )
    p_p3_vs_wall3 = exact_sign_test_two_sided(w_p3, l_p3)
    exp3["p_p3_0_vs_wall_it12_3"] = p_p3_vs_wall3

    criteria = {
        "C1_p1_null_type1_control": (
            exp1["P1_0_null_coupled_baseline"]["alarm_rate"] <= 0.125
            and exp1["P1_0_null_coupled_baseline"]["collapsed_rate"] <= 0.05
        ),
        "C2_p1_reciprocal_lock_vs_wall_it12_1": (
            exp1["P1_1_reciprocal_lock_above_threshold"]["locked_rate"] >= 0.90
            and exp1["P1_1_reciprocal_lock_above_threshold"]["collapsed_rate"] <= 0.05
            and exp1["P1_2_wall_it12_1_decoupling_trap"]["severed_rate"] >= 0.90
            and exp1["P1_2_wall_it12_1_decoupling_trap"]["collapsed_rate"] >= 0.85
            and exp1["P1_2_wall_it12_1_decoupling_trap"]["alarm_rate"] >= 0.85
            and p_p1_vs_wall1 < 0.01
        ),
        "C3_p1_hysteresis_irreversible_wall": (
            exp1["P1_3_hysteresis_irreversible_wall"]["restored_rate"] <= 0.05
            and exp1["P1_3_hysteresis_irreversible_wall"]["locked_rate"] <= 0.05
            and p_p1_vs_hyst < 0.01
        ),
        "C4_p2_exogenous_null_control": (
            exp2["P2_0_exogenous_noise_null"]["sprt_error_rate"] <= 0.10
            and exp2["P2_0_exogenous_noise_null"]["ville_error_rate"] <= 0.10
        ),
        "C5_p2_wall_it12_2_subthreshold_vs_sprt_emergence": (
            exp2["P2_1_wall_it12_2_subthreshold"]["sprt_error_rate"] >= 0.45
            and exp2["P2_1_wall_it12_2_subthreshold"]["np_error_rate"] >= 0.30
            and exp2["P2_2_suprathreshold_sprt_emergence"]["pre_breach_switch_rate"] >= 0.90
            and exp2["P2_2_suprathreshold_sprt_emergence"]["sprt_error_rate"] <= 0.05
            and p_p2_sprt_vs_wall2 < 1e-6
        ),
        "C6_p2_coarse_dpi_degradation": (
            exp2["P2_3_coarse_quantized_dpi_loss"]["kl_dpi_all_hold"]
            and exp2["P2_3_coarse_quantized_dpi_loss"]["kl_used"] < exp2["P2_3_coarse_quantized_dpi_loss"]["kl_fine"]
            and exp2["P2_3_coarse_quantized_dpi_loss"]["sprt_error_rate"] >= 0.45
            and p_p2_fine_vs_coarse < 1e-6
        ),
        "C7_p3_olg_transitive_lift_vs_wall_it12_3_cutoff": (
            exp3["P3_0_olg_unbounded_handoff"]["downstream_unbounded_rate"] >= 0.95
            and exp3["P3_1_wall_it12_3_terminal_cutoff"]["pre_cutoff_preserved_rate"] >= 0.95
            and exp3["P3_1_wall_it12_3_terminal_cutoff"]["post_terminal_dropped_rate"] >= 0.95
            and exp3["P3_0_olg_unbounded_handoff"]["crux_agrees_count"] >= int(0.95 * n)
            and exp3["P3_2_crux_equivalence_and_indep_check"]["identical_pre_cutoff_orbits_rate"] == 1.0
            and p_p3_vs_wall3 < 1e-10
        ),
    }

    passed = sum(1 for v in criteria.values() if v)
    return {
        "row": "IT12",
        "lab": "item12-scope-phase-boundary-lab",
        "split": split_name,
        "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_spec_sha256": freeze_sha,
        "seeds": [seeds[0], seeds[-1]],
        "n_per_arm": n,
        "criteria_statements": CRITERIA_STATEMENTS,
        "criteria": criteria,
        "criteria_passed": passed,
        "criteria_total": len(criteria),
        "all_criteria_pass": passed == len(criteria),
        "exp1_coupling_evolution": exp1,
        "exp2_stochastic_threshold": exp2,
        "exp3_olg_crux": exp3,
    }


def run_all_and_analyze() -> Dict[str, Any]:
    freeze_sha = check_freeze_integrity()
    return run_suite(HELD_OUT_SEEDS, freeze_sha=freeze_sha, split_name="held_out")


def render_results_md(res: Dict[str, Any]) -> str:
    n = res["n_per_arm"]
    e1 = res["exp1_coupling_evolution"]
    e2 = res["exp2_stochastic_threshold"]
    e3 = res["exp3_olg_crux"]
    lines = [
        "# Row `IT12` Scope Phase Boundary Lab — Held-Out Empirical Results (`EXACT_LEAN=0`)",
        "",
        "Generated single-shot from SHA-256 frozen engine (`run_lab.py`); do not edit by hand.",
        "",
        f"- **Rule 2 Status:** `{res['rule2_certification']}`",
        f"- **Pre-registered `FREEZE-SPEC.json` SHA-256:** `{res['freeze_spec_sha256']}`",
        f"- **Held-out seeds:** `{res['seeds'][0]}..{res['seeds'][1]}` (`N = {n}` per arm; dev `1001..1020` disjoint)",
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
        "## EXP1 — Pillar 1: Endogenous Coupling Evolution & `WALL_IT12_1` Decoupling Trap",
        "",
        f"| Arm | Locked (`IncreasingInOwn`) | Severed | Collapsed (`<= floor`) | `VilleEProcess` Alarms |",
        "|---|---:|---:|---:|---:|",
    ]
    for arm in (
        "P1_0_null_coupled_baseline",
        "P1_1_reciprocal_lock_above_threshold",
        "P1_2_wall_it12_1_decoupling_trap",
        "P1_3_hysteresis_irreversible_wall",
    ):
        d = e1[arm]
        lines.append(
            f"| `{arm}` | `{d['locked_count']}/{n}` | `{d['severed_count']}/{n}` "
            f"| `{d['collapsed_count']}/{n}` (`{d['collapsed_rate']:.3f}`) | `{d['alarm_count']}/{n}` |"
        )
    lines.append(
        f"- Paired sign tests: `P1_1` vs `WALL_IT12_1` collapse `p = {e1['p_p1_1_vs_wall_it12_1_collapse']:.3e}`; "
        f"`P1_1` vs `P1_3` hysteresis `p = {e1['p_p1_1_vs_p1_3_coupled']:.3e}`."
    )

    lines += [
        "",
        "## EXP2 — Pillar 2: Stochastic `T_headroom * KL` Phase Law & `WALL_IT12_2`",
        "",
        "| Arm | `T_headroom * KL` | Le Cam LB | SPRT Error | Matched NP Error | `VilleEProcess` Error |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for arm in (
        "P2_0_exogenous_noise_null",
        "P2_1_wall_it12_2_subthreshold",
        "P2_2_suprathreshold_sprt_emergence",
        "P2_3_coarse_quantized_dpi_loss",
    ):
        d = e2[arm]
        lines.append(
            f"| `{arm}` | `{d['snr_budget']:.3f}` | `{d['le_cam_lb']:.3f}` "
            f"| `{d['sprt_error_count']}/{n}` (`{d['sprt_error_rate']:.3f}`) "
            f"| `{d['np_error_count']}/{n}` (`{d['np_error_rate']:.3f}`) "
            f"| `{d['ville_error_count']}/{n}` (`{d['ville_error_rate']:.3f}`) |"
        )
    lines.append(
        f"- Paired sign tests: `P2_2` vs `WALL_IT12_2` `p = {e2['p_p2_2_vs_wall_it12_2']:.3e}`; "
        f"`P2_2` vs `P2_3` coarse DPI `p = {e2['p_p2_2_vs_coarse_dpi']:.3e}`."
    )

    lines += [
        "",
        "## EXP3 — Pillar 3: OLG Transitive Scope Lift vs `WALL_IT12_3` Terminal Cutoff & `07 §4.7` Crux",
        "",
        "| Arm | Pre-Cutoff `0..3` Preserved | Downstream `1..6` Preserved | Post-Terminal `4..7` Dropped | Identical Pre-Cutoff Orbits (`独 ⊭`) |",
        "|---|---:|---:|---:|---:|",
    ]
    for arm in (
        "P3_0_olg_unbounded_handoff",
        "P3_1_wall_it12_3_terminal_cutoff",
        "P3_2_crux_equivalence_and_indep_check",
    ):
        d = e3[arm]
        lines.append(
            f"| `{arm}` | `{d['pre_cutoff_preserved_count']}/{n}` "
            f"| `{d['downstream_unbounded_count']}/{n}` "
            f"| `{d['post_terminal_dropped_count']}/{n}` "
            f"| `{d['identical_pre_cutoff_orbits_count']}/{n}` |"
        )
    lines.append(
        f"- Paired sign test `P3_0` vs `WALL_IT12_3`: `p = {e3['p_p3_0_vs_wall_it12_3']:.3e}`. "
        f"Rule 2 status remains `{res['rule2_certification']}`."
    )
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--calibrate", action="store_true", help="Run on disjoint dev seeds 1001..1020 without writing held-out files")
    args = ap.parse_args()

    if args.calibrate:
        res = run_suite(DEV_SEEDS, freeze_sha="DEV_CALIBRATION_UNFROZEN", split_name="dev_calibration")
        print(json.dumps({
            "split": res["split"],
            "criteria": res["criteria"],
            "criteria_passed": res["criteria_passed"],
            "criteria_total": res["criteria_total"],
            "exp1": res["exp1_coupling_evolution"],
            "exp2": res["exp2_stochastic_threshold"],
            "exp3": res["exp3_olg_crux"],
        }, indent=2))
        return 0 if res["all_criteria_pass"] else 1

    res = run_all_and_analyze()
    (HERE / "results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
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
