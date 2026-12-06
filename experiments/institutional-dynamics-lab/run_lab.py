"""Run the frozen Row `FM2` Institutional Dynamics Boundary Lab on held-out seeds.

Usage (from repository root):
    python3 -B -O experiments/institutional-dynamics-lab/run_lab.py --calibrate
    python3 -B -O experiments/institutional-dynamics-lab/run_lab.py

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
ORDER: tuple[str, ...] = ("EXP1", "EXP2")


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_spec() -> dict[str, Any]:
    return json.loads(SPEC_PATH.read_text(encoding="utf-8"))


def spec_sha256() -> str:
    return sha256_of(SPEC_PATH)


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
        "seed ranges mismatch with sim.py",
    )
    sim.require(
        not (set(sim.DEV_SEEDS) & set(sim.HELD_OUT_SEEDS)),
        "dev and heldout seeds must be strictly disjoint",
    )


def _round(obj: Any) -> Any:
    if isinstance(obj, float):
        return float(f"{obj:.9g}") if math.isfinite(obj) else obj
    if isinstance(obj, dict):
        return {k: _round(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_round(v) for v in obj]
    return obj


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    """Exact one-sided binomial p-value P(Bin(wins + losses, 0.5) >= wins)."""
    n = wins + losses
    if n == 0:
        return 1.0
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return total / float(2 ** n)


def paired_better_contrast(a_vals: list[float], b_vals: list[float]) -> dict[str, Any]:
    """Paired sign test for `a_vals < b_vals` (lower collapse / unchecked capture is better)."""
    sim.require(len(a_vals) == len(b_vals) and len(a_vals) > 0, "paired lengths must match")
    wins = sum(1 for a, b in zip(a_vals, b_vals) if a < b)
    losses = sum(1 for a, b in zip(a_vals, b_vals) if a > b)
    ties = len(a_vals) - wins - losses
    return {
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "one_sided_p": exact_one_sided_sign_test(wins, losses),
    }


def wilson_ci_95(k: int, n: int) -> list[float]:
    sim.require(n > 0 and 0 <= k <= n, f"invalid Wilson args k={k}, n={n}")
    z = 1.959963984540054
    p = k / float(n)
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)]


def _criterion(cid: str, passed: bool, observed: str, details: dict[str, Any]) -> dict[str, Any]:
    return {
        "id": cid,
        "statement": sim.CRITERIA_STATEMENTS[cid],
        "passed": bool(passed),
        "observed": observed,
        "details": details,
    }


def run_records(spec: dict[str, Any], seeds: list[int]) -> dict[str, list[dict[str, Any]]]:
    out: dict[str, list[dict[str, Any]]] = {}
    for name in ORDER:
        params = spec["experiments"][name]["params"]
        runner = sim.RUNNERS[name]
        out[name] = [{"seed": s, **_round(runner(s, params))} for s in seeds]
    return out


def analyze_exp1(recs: list[dict[str, Any]], exp_spec: dict[str, Any]) -> dict[str, Any]:
    n = len(recs)
    pr = exp_spec["predictions"]
    arms_summary: dict[str, Any] = {}
    for arm in sim.EXP1_ARMS:
        coll_k = sum(1 for r in recs if r[arm]["collapsed"])
        trig_k = sum(1 for r in recs if r[arm]["reform_triggered"])
        unch_k = sum(1 for r in recs if r[arm]["unchecked_capture"])
        alrm_k = sum(1 for r in recs if r[arm]["alarm_fired"])
        pre_k = sum(1 for r in recs if r[arm]["pre_collapse_alarm"])
        bnd_k = sum(1 for r in recs if r[arm]["bound_respected"])
        t_alarms = [r[arm]["first_alarm_step"] for r in recs if r[arm]["first_alarm_step"] is not None]
        arms_summary[arm] = {
            "collapse_count": coll_k,
            "collapse_frac": coll_k / n,
            "collapse_ci95": wilson_ci_95(coll_k, n),
            "reform_triggered_count": trig_k,
            "reform_triggered_frac": trig_k / n,
            "unchecked_capture_count": unch_k,
            "unchecked_capture_frac": unch_k / n,
            "alarm_count": alrm_k,
            "alarm_frac": alrm_k / n,
            "pre_collapse_alarm_count": pre_k,
            "pre_collapse_alarm_frac": pre_k / n,
            "bound_respected_count": bnd_k,
            "bound_respected_frac": bnd_k / n,
            "median_first_alarm_step": sim.median(t_alarms) if t_alarms else None,
            "median_min_reserve": sim.median([r[arm]["min_reserve"] for r in recs]),
            "median_final_reserve": sim.median([r[arm]["final_reserve"] for r in recs]),
            "median_max_e": sim.median([r[arm]["max_e"] for r in recs]),
        }

    e0 = arms_summary["E0_healthy_baseline"]
    e1 = arms_summary["E1_monopoly_blocked_voice"]
    e2 = arms_summary["E2_credible_exit_reform"]
    w1 = arms_summary["WALL_ID1_excess_friction"]
    w2 = arms_summary["WALL_ID2_aliased_voice_and_exit"]

    c_e2_vs_e1_unch = paired_better_contrast(
        [1.0 if r["E2_credible_exit_reform"]["unchecked_capture"] else 0.0 for r in recs],
        [1.0 if r["E1_monopoly_blocked_voice"]["unchecked_capture"] else 0.0 for r in recs],
    )
    c_e2_vs_w1_coll = paired_better_contrast(
        [1.0 if r["E2_credible_exit_reform"]["collapsed"] else 0.0 for r in recs],
        [1.0 if r["WALL_ID1_excess_friction"]["collapsed"] else 0.0 for r in recs],
    )

    p_max = pr["sign_test_p_max"]
    c1_ok = (
        e1["unchecked_capture_frac"] >= pr["e1_unchecked_min"]
        and e1["reform_triggered_count"] == 0
        and e2["reform_triggered_frac"] >= pr["e2_reform_min"]
        and e2["bound_respected_frac"] >= 1.0
        and e2["collapse_frac"] <= pr["e2_collapse_max"]
        and c_e2_vs_e1_unch["one_sided_p"] < p_max
    )
    c2_ok = e0["alarm_frac"] <= pr["e0_false_alarm_max"] and e0["collapse_frac"] <= pr["e0_collapse_max"]
    c3_ok = (
        w1["alarm_frac"] >= pr["wall1_alarm_min"]
        and w1["collapse_frac"] >= pr["wall1_collapse_min"]
        and c_e2_vs_w1_coll["one_sided_p"] < p_max
    )
    c4_ok = (
        w2["unchecked_capture_frac"] >= pr["wall2_unchecked_min"]
        and w2["pre_collapse_alarm_frac"] <= pr["wall2_pre_alarm_max"]
    )

    wall1_status = ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"] if c3_ok else ["UNCONFIRMED"]
    wall2_status = (
        ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"]
        if c4_ok
        else ["UNCONFIRMED"]
    )

    criteria = [
        _criterion(
            "C1_exp1_monopoly_vs_credible_exit",
            c1_ok,
            f"E1 unchecked={e1['unchecked_capture_count']}/{n} (reforms={e1['reform_triggered_count']}), "
            f"E2 reforms={e2['reform_triggered_count']}/{n} (bound={e2['bound_respected_count']}/{n}, "
            f"collapse={e2['collapse_count']}/{n}, p={c_e2_vs_e1_unch['one_sided_p']:.3e})",
            {"e2_vs_e1_unchecked": c_e2_vs_e1_unch},
        ),
        _criterion(
            "C2_exp1_healthy_null_control",
            c2_ok,
            f"E0 false_alarm={e0['alarm_count']}/{n} ({e0['alarm_frac']:.3f}), collapse={e0['collapse_count']}/{n}",
            {"e0_alarm_frac": e0["alarm_frac"], "e0_collapse_frac": e0["collapse_frac"]},
        ),
        _criterion(
            "C3_exp1_wall_id1_excess_friction",
            c3_ok,
            f"WALL_ID1 alarm={w1['alarm_count']}/{n}, collapse={w1['collapse_count']}/{n} "
            f"(vs E2 p={c_e2_vs_w1_coll['one_sided_p']:.3e}); status={wall1_status}",
            {"e2_vs_wall1_collapse": c_e2_vs_w1_coll, "status": wall1_status},
        ),
        _criterion(
            "C4_exp1_wall_id2_aliased_silent_capture",
            c4_ok,
            f"WALL_ID2 unchecked={w2['unchecked_capture_count']}/{n}, pre_alarm={w2['pre_collapse_alarm_count']}/{n}; "
            f"status={wall2_status}",
            {"status": wall2_status},
        ),
    ]

    return {
        "arms": arms_summary,
        "contrasts": {
            "e2_vs_e1_unchecked": c_e2_vs_e1_unch,
            "e2_vs_wall1_collapse": c_e2_vs_w1_coll,
        },
        "wall_id1_status": wall1_status,
        "wall_id2_status": wall2_status,
        "criteria": criteria,
    }


def analyze_exp2(recs: list[dict[str, Any]], exp_spec: dict[str, Any]) -> dict[str, Any]:
    n = len(recs)
    pr = exp_spec["predictions"]
    arms_summary: dict[str, Any] = {}
    for arm in sim.EXP2_ARMS:
        coll_k = sum(1 for r in recs if r[arm]["collapsed"])
        alrm_k = sum(1 for r in recs if r[arm]["alarm_fired"])
        pre_k = sum(1 for r in recs if r[arm].get("pre_collapse_alarm", False))
        bnd_k = sum(1 for r in recs if r[arm]["bound_respected"])
        t_alarms = [r[arm]["first_alarm_step"] for r in recs if r[arm]["first_alarm_step"] is not None]
        t_colls = [r[arm]["collapse_step"] for r in recs if r[arm]["collapse_step"] is not None]
        arms_summary[arm] = {
            "collapse_count": coll_k,
            "collapse_frac": coll_k / n,
            "collapse_ci95": wilson_ci_95(coll_k, n),
            "alarm_count": alrm_k,
            "alarm_frac": alrm_k / n,
            "pre_collapse_alarm_count": pre_k,
            "pre_collapse_alarm_frac": pre_k / n,
            "bound_respected_count": bnd_k,
            "bound_respected_frac": bnd_k / n,
            "median_first_alarm_step": sim.median(t_alarms) if t_alarms else None,
            "median_collapse_step": sim.median(t_colls) if t_colls else None,
            "median_min_reserve": sim.median([r[arm]["min_reserve"] for r in recs]),
            "median_final_reserve": sim.median([r[arm]["final_reserve"] for r in recs]),
            "median_max_e": sim.median([r[arm]["max_e"] for r in recs]),
        }
        if arm == "K1_khaldun_generational_erosion":
            arms_summary[arm]["pre_onset_collapse_count"] = sum(
                1 for r in recs if r[arm]["pre_onset_collapse"]
            )
        if arm == "H1_hong_mouths_vs_fields":
            arms_summary[arm]["initial_surplus_count"] = sum(
                1 for r in recs if r[arm]["initial_surplus"]
            )
            arms_summary[arm]["crossover_respected_count"] = sum(
                1 for r in recs if r[arm]["crossover_respected"]
            )

    k0 = arms_summary["K0_sustainable_inflow"]
    k1 = arms_summary["K1_khaldun_generational_erosion"]
    h1 = arms_summary["H1_hong_mouths_vs_fields"]
    h2 = arms_summary["H2_ville_mitigated_renewal"]
    w3 = arms_summary["WALL_ID3_late_mitigation_overshoot"]

    c_h2_vs_k1_coll = paired_better_contrast(
        [1.0 if r["H2_ville_mitigated_renewal"]["collapsed"] else 0.0 for r in recs],
        [1.0 if r["K1_khaldun_generational_erosion"]["collapsed"] else 0.0 for r in recs],
    )
    c_h2_vs_w3_coll = paired_better_contrast(
        [1.0 if r["H2_ville_mitigated_renewal"]["collapsed"] else 0.0 for r in recs],
        [1.0 if r["WALL_ID3_late_mitigation_overshoot"]["collapsed"] else 0.0 for r in recs],
    )

    p_max = pr["sign_test_p_max"]
    c5_ok = k0["alarm_frac"] <= pr["k0_false_alarm_max"] and k0["collapse_frac"] <= pr["k0_collapse_max"]
    c6_ok = (
        k1["pre_onset_collapse_count"] == 0
        and k1["collapse_frac"] >= pr["k1_collapse_min"]
        and k1["bound_respected_count"] == n
    )
    c7_ok = (
        h1["initial_surplus_count"] == n
        and h1["crossover_respected_count"] == n
        and h1["collapse_frac"] >= pr["h1_collapse_min"]
        and h1["bound_respected_count"] == n
    )
    c8_ok = (
        h2["pre_collapse_alarm_frac"] >= pr["h2_pre_alarm_min"]
        and h2["collapse_frac"] <= pr["h2_collapse_max"]
        and c_h2_vs_k1_coll["one_sided_p"] < p_max
        and w3["pre_collapse_alarm_frac"] >= pr["wall3_pre_alarm_min"]
        and w3["collapse_frac"] >= pr["wall3_collapse_min"]
        and c_h2_vs_w3_coll["one_sided_p"] < p_max
    )

    wall3_status = ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"] if c8_ok else ["UNCONFIRMED"]

    criteria = [
        _criterion(
            "C5_exp2_sustainable_null_control",
            c5_ok,
            f"K0 false_alarm={k0['alarm_count']}/{n} ({k0['alarm_frac']:.3f}), collapse={k0['collapse_count']}/{n}",
            {"k0_alarm_frac": k0["alarm_frac"], "k0_collapse_frac": k0["collapse_frac"]},
        ),
        _criterion(
            "C6_exp2_khaldun_early_prefix_and_bound",
            c6_ok,
            f"K1 pre_onset_collapse={k1['pre_onset_collapse_count']}/{n}, collapse={k1['collapse_count']}/{n}, "
            f"bound_respected={k1['bound_respected_count']}/{n}",
            {"k1_collapse_frac": k1["collapse_frac"], "k1_bound_respected": k1["bound_respected_count"]},
        ),
        _criterion(
            "C7_exp2_hong_crossover_and_depletion",
            c7_ok,
            f"H1 surplus={h1['initial_surplus_count']}/{n}, crossover_ok={h1['crossover_respected_count']}/{n}, "
            f"collapse={h1['collapse_count']}/{n}, bound_respected={h1['bound_respected_count']}/{n}",
            {"h1_collapse_frac": h1["collapse_frac"], "h1_bound_respected": h1["bound_respected_count"]},
        ),
        _criterion(
            "C8_exp2_ville_mitigation_vs_wall_id3",
            c8_ok,
            f"H2 pre_alarm={h2['pre_collapse_alarm_count']}/{n}, collapse={h2['collapse_count']}/{n} "
            f"(vs K1 p={c_h2_vs_k1_coll['one_sided_p']:.3e}); "
            f"WALL_ID3 pre_alarm={w3['pre_collapse_alarm_count']}/{n}, collapse={w3['collapse_count']}/{n} "
            f"(vs H2 p={c_h2_vs_w3_coll['one_sided_p']:.3e}); status={wall3_status}",
            {"h2_vs_k1": c_h2_vs_k1_coll, "h2_vs_wall3": c_h2_vs_w3_coll, "status": wall3_status},
        ),
    ]

    return {
        "arms": arms_summary,
        "contrasts": {
            "h2_vs_k1_collapse": c_h2_vs_k1_coll,
            "h2_vs_wall3_collapse": c_h2_vs_w3_coll,
        },
        "wall_id3_status": wall3_status,
        "criteria": criteria,
    }


def analyze(spec: dict[str, Any], records: dict[str, list[dict[str, Any]]]) -> dict[str, Any]:
    ex = spec["experiments"]
    e1 = analyze_exp1(records["EXP1"], ex["EXP1"])
    e2 = analyze_exp2(records["EXP2"], ex["EXP2"])
    all_criteria = e1["criteria"] + e2["criteria"]
    return {
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "EXP1": e1,
        "EXP2": e2,
        "criteria": all_criteria,
        "all_criteria_pass": all(c["passed"] for c in all_criteria),
    }


def render_results_md(spec: dict[str, Any], results: dict[str, Any]) -> str:
    s = results["summary"]
    e1 = s["EXP1"]
    e2 = s["EXP2"]
    n = results["seeds"]["n"]
    passed = sum(1 for c in s["criteria"] if c["passed"])
    total = len(s["criteria"])

    lines = [
        "# Institutional Dynamics Boundary Lab — Held-Out Empirical Results",
        "",
        "Generated once by `run_lab.py` from the SHA-256 frozen engine; do not edit by hand.",
        "",
        f"- Row: `{sim.ROW}`; lab: `{sim.LAB}`",
        f"- Held-out seeds: `{results['seeds']['first']}..{results['seeds']['last']}` (`N = {n}` per arm, paired across arms; disjoint from dev calibration `1001..1020`)",
        f"- Frozen `FREEZE-SPEC.json` SHA-256: `{results['spec_sha256']}`",
        f"- Overall certification (`AGENTS.md` Rule 2): **`{s['overall_certification']}`**",
        f"- Pre-registered criteria passed: **{passed} / {total}**",
        "",
        "Reproduce: `python3 -B -O experiments/institutional-dynamics-lab/run_lab.py`",
        "",
        "---",
        "",
        "## 1. Confirmed Failure Walls & Rule 2 Boundaries Upfront",
        "",
        f"1. **`WALL_ID1_excess_friction` (Reform Lag `L_act = 6 > 3.75` Headroom):** Status `{' / '.join(e1['wall_id1_status'])}`. "
        f"Credible exit triggers reform and `VilleEProcess` alarms in `{e1['arms']['WALL_ID1_excess_friction']['alarm_count']}/{n}` seeds, "
        f"yet `WALL_ID1_excess_friction` breaches `ruin_floor = 4.0` in **`{e1['arms']['WALL_ID1_excess_friction']['collapse_count']}/{n}`** seeds "
        f"(vs `E2_credible_exit_reform`: `{e1['arms']['E2_credible_exit_reform']['collapse_count']}/{n}`, `p = {e1['contrasts']['e2_vs_wall1_collapse']['one_sided_p']:.3e}`).",
        f"2. **`WALL_ID2_aliased_voice_and_exit` (Blocked Exit + `95%` Probe Aliasing):** Status `{' / '.join(e1['wall_id2_status'])}`. "
        f"Unchecked capture persists in **`{e1['arms']['WALL_ID2_aliased_voice_and_exit']['unchecked_capture_count']}/{n}`** seeds with only "
        f"**`{e1['arms']['WALL_ID2_aliased_voice_and_exit']['pre_collapse_alarm_count']}/{n}`** pre-collapse `VilleEProcess` alarms.",
        f"3. **`WALL_ID3_late_mitigation_overshoot` (Post-Alarm Lag `L_act = 7` Exceeding Headroom):** Status `{' / '.join(e2['wall_id3_status'])}`. "
        f"Despite `{e2['arms']['WALL_ID3_late_mitigation_overshoot']['pre_collapse_alarm_count']}/{n}` pre-collapse `VilleEProcess` alarms, "
        f"`WALL_ID3_late_mitigation_overshoot` exhausts `reserve <= 5` in **`{e2['arms']['WALL_ID3_late_mitigation_overshoot']['collapse_count']}/{n}`** seeds "
        f"(vs `H2_ville_mitigated_renewal`: `{e2['arms']['H2_ville_mitigated_renewal']['collapse_count']}/{n}`, `p = {e2['contrasts']['h2_vs_wall3_collapse']['one_sided_p']:.3e}`).",
        "4. **Rule 2 Scope Boundary (`验 ⊭` / `独 ⊭`):** Finite `N = 80` passing checks never certify eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamic counts entail no normative prescription.",
        "",
        "---",
        "",
        "## 2. Pre-Registered Criteria Summary",
        "",
        "| Criterion | Verdict | Observed |",
        "|---|---|---|",
    ]
    for c in s["criteria"]:
        verdict = "PASS" if c["passed"] else "FAIL"
        lines.append(f"| `{c['id']}` | {verdict} | {c['observed']} |")

    lines += [
        "",
        "---",
        "",
        "## 3. Experiment 1 — Hirschman Exit-vs-Voice Feedback (`ExitVsVoiceFeedback`)",
        "",
        "| Arm | Ruin (`< 4.0`) | 95% Wilson CI | Unchecked Capture | Reforms Triggered | Pre-Collapse Alarms | Med Min Reserve | Med Max `E_t` |",
        "|---|---:|---|---:|---:|---:|---:|---:|",
    ]
    for arm in sim.EXP1_ARMS:
        a = e1["arms"][arm]
        lines.append(
            f"| `{arm}` | {a['collapse_count']}/{n} ({a['collapse_frac']:.3f}) | "
            f"[{a['collapse_ci95'][0]:.3f}, {a['collapse_ci95'][1]:.3f}] | "
            f"{a['unchecked_capture_count']}/{n} | {a['reform_triggered_count']}/{n} | "
            f"{a['pre_collapse_alarm_count']}/{n} | {a['median_min_reserve']:.2f} | {a['median_max_e']:.2f} |"
        )

    lines += [
        "",
        "---",
        "",
        "## 4. Experiment 2 — Ibn Khaldun Erosion & Hong Liangji Rate Race (`GenerationalRateRace`)",
        "",
        "| Arm | Exhausted (`<= 5`) | 95% Wilson CI | Bound Respected | Pre-Collapse Alarms | Med Collapse Step | Med Min Reserve | Med Max `E_t` |",
        "|---|---:|---|---:|---:|---:|---:|---:|",
    ]
    for arm in sim.EXP2_ARMS:
        a = e2["arms"][arm]
        mc = "-" if a["median_collapse_step"] is None else f"{a['median_collapse_step']:.1f}"
        lines.append(
            f"| `{arm}` | {a['collapse_count']}/{n} ({a['collapse_frac']:.3f}) | "
            f"[{a['collapse_ci95'][0]:.3f}, {a['collapse_ci95'][1]:.3f}] | "
            f"{a['bound_respected_count']}/{n} | {a['pre_collapse_alarm_count']}/{n} | "
            f"{mc} | {a['median_min_reserve']:.2f} | {a['median_max_e']:.2f} |"
        )

    lines += [
        "",
        "---",
        "",
        "## 5. Frozen File SHA-256 Manifest",
        "",
    ]
    for name in FROZEN_FILES:
        lines.append(f"- `{name}`: `{spec['frozen_file_sha256'][name]}`")
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Row FM2 Institutional Dynamics Boundary Lab")
    parser.add_argument(
        "--calibrate",
        action="store_true",
        help="Run ONLY disjoint dev calibration seeds (1001..1020) without writing results files.",
    )
    args = parser.parse_args(argv)
    spec = load_spec()

    if args.calibrate:
        seeds = list(sim.DEV_SEEDS)
        records = run_records(spec, seeds)
        summary = _round(analyze(spec, records))
        print(f"CALIBRATION (dev seeds {seeds[0]}..{seeds[-1]}, n={len(seeds)}):")
        for c in summary["criteria"]:
            print(("PASS " if c["passed"] else "FAIL ") + c["id"] + " :: " + c["observed"])
        print("all_criteria_pass =", summary["all_criteria_pass"])
        return 0 if summary["all_criteria_pass"] else 1

    verify_freeze(spec)
    seeds = list(sim.HELD_OUT_SEEDS)
    records = run_records(spec, seeds)
    summary = _round(analyze(spec, records))
    results = {
        "row": sim.ROW,
        "lab": sim.LAB,
        "spec_sha256": spec_sha256(),
        "frozen_file_sha256": dict(spec["frozen_file_sha256"]),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "seeds": {"first": seeds[0], "last": seeds[-1], "n": len(seeds)},
        "summary": summary,
        "records": records,
    }
    RESULTS_PATH.write_text(
        json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    RESULTS_MD_PATH.write_text(render_results_md(spec, results), encoding="utf-8")
    for c in summary["criteria"]:
        print(("PASS " if c["passed"] else "FAIL ") + c["id"] + " :: " + c["observed"])
    print("all_criteria_pass =", summary["all_criteria_pass"])
    return 0 if summary["all_criteria_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
