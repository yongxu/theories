"""Run the frozen HA3 lab on held-out seeds; write `results.json` and `RESULTS.md`.

Usage (from repository root):
    python3 -B -O experiments/aesthetic-mirror-deepening-lab/run_lab.py --calibrate
    python3 -B -O experiments/aesthetic-mirror-deepening-lab/run_lab.py

Refuses to run held-out seeds if any frozen file differs from its SHA-256 in `FREEZE-SPEC.json`.
Zero bare `assert` statements (`-B -O` safe).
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
    """Paired sign test for `a_vals < b_vals` (lower loss / fewer collapses is better)."""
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


def _frac(flags: list[bool]) -> float:
    return sum(1 for f in flags if f) / len(flags) if flags else 0.0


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
    cap = exp_spec["params"]["cap"]
    pr = exp_spec["predictions"]
    arms_summary: dict[str, Any] = {}
    for arm in sim.EXP1_ARMS:
        succ_k = sum(1 for r in recs if r[arm]["success"])
        arms_summary[arm] = {
            "median_a_loss": sim.median([r[arm]["a_loss"] for r in recs]),
            "median_b_loss": sim.median([r[arm]["b_loss"] for r in recs]),
            "median_total": sim.median([r[arm]["total"] for r in recs]),
            "success_count": succ_k,
            "success_frac": succ_k / n,
            "success_ci95": wilson_ci_95(succ_k, n),
            "max_step_norm": max(r[arm]["max_step_norm"] for r in recs),
            "steps": recs[0][arm]["steps"],
            "batches_seen": recs[0][arm]["batches_seen"],
        }

    # 2x2 factorial contrasts and honest competing-arm contrasts
    c_mix = paired_better_contrast(
        [r["interleaved_mixed_ab"]["total"] for r in recs],
        [r["interleaved_b_only"]["total"] for r in recs],
    )
    c_mix_a = paired_better_contrast(
        [r["interleaved_mixed_ab"]["a_loss"] for r in recs],
        [r["interleaved_b_only"]["a_loss"] for r in recs],
    )
    c_sched_macro = paired_better_contrast(
        [r["interleaved_mixed_ab"]["total"] for r in recs],
        [r["blocked_mixed_ab"]["total"] for r in recs],
    )
    c_sched_eq = paired_better_contrast(
        [r["interleaved_mixed_ab"]["total"] for r in recs],
        [r["equal_step_blocked_ab"]["total"] for r in recs],
    )
    c_anch_bonly_a = paired_better_contrast(
        [r["anchored_interleaved_b_only"]["a_loss"] for r in recs],
        [r["interleaved_b_only"]["a_loss"] for r in recs],
    )
    c_unanch_mixed = paired_better_contrast(
        [r["interleaved_mixed_ab"]["total"] for r in recs],
        [r["anchored_interleaved_mixed_ab"]["total"] for r in recs],
    )

    succ_im = arms_summary["interleaved_mixed_ab"]["success_frac"]
    succ_bm = arms_summary["blocked_mixed_ab"]["success_frac"]
    succ_ib = arms_summary["interleaved_b_only"]["success_frac"]
    succ_bb = arms_summary["blocked_b_only"]["success_frac"]
    succ_eq = arms_summary["equal_step_blocked_ab"]["success_frac"]
    did_success = (succ_im - succ_bm) - (succ_ib - succ_bb)

    capped_arms = [a for a in sim.EXP1_ARMS if a != "single_uncapped"]
    all_capped_ok = all(arms_summary[a]["max_step_norm"] <= cap * (1.0 + 1.0e-9) for a in capped_arms)
    uncapped_over_frac = _frac([r["single_uncapped"]["max_step_norm"] > cap for r in recs])

    p_max = pr["sign_test_p_max"]
    c1_ok = (
        succ_im >= pr["interleaved_mixed_succ_min"]
        and succ_ib <= pr["interleaved_bonly_succ_max"]
        and c_mix["one_sided_p"] < p_max
        and c_mix_a["one_sided_p"] < p_max
    )
    c2_ok = (
        succ_im >= pr["interleaved_mixed_succ_min"]
        and succ_bm <= pr["blocked_mixed_succ_max"]
        and succ_eq <= pr["equal_step_blocked_succ_max"]
        and c_sched_macro["one_sided_p"] < p_max
        and c_sched_eq["one_sided_p"] < p_max
    )
    c3_ok = did_success >= pr["did_interaction_min"]
    c4_ok = (
        all_capped_ok
        and uncapped_over_frac >= pr["uncapped_over_frac_min"]
        and c_anch_bonly_a["one_sided_p"] < p_max
        and c_unanch_mixed["one_sided_p"] < p_max
    )

    criteria = [
        _criterion(
            "C1_exp1_data_mixture_effect",
            c1_ok,
            f"interleaved_mixed succ={succ_im:.3f} vs interleaved_b_only={succ_ib:.3f}; "
            f"A-loss p={c_mix_a['one_sided_p']:.3e}, total p={c_mix['one_sided_p']:.3e}",
            {"total_contrast": c_mix, "a_loss_contrast": c_mix_a},
        ),
        _criterion(
            "C2_exp1_schedule_effect_on_mixed",
            c2_ok,
            f"interleaved_mixed succ={succ_im:.3f} vs blocked_mixed={succ_bm:.3f} (p={c_sched_macro['one_sided_p']:.3e}) "
            f"and equal_step_blocked_ab={succ_eq:.3f} (p={c_sched_eq['one_sided_p']:.3e})",
            {"macro_blocked_contrast": c_sched_macro, "equal_step_blocked_contrast": c_sched_eq},
        ),
        _criterion(
            "C3_exp1_schedule_mixture_interaction",
            c3_ok,
            f"DiD_success=({succ_im:.3f}-{succ_bm:.3f})-({succ_ib:.3f}-{succ_bb:.3f})={did_success:.3f}",
            {"did_success": did_success, "succ_im": succ_im, "succ_bm": succ_bm, "succ_ib": succ_ib, "succ_bb": succ_bb},
        ),
        _criterion(
            "C4_exp1_honest_unanchored_and_cap_audit",
            c4_ok,
            f"capped_ok={all_capped_ok}, single_uncapped_over={uncapped_over_frac:.3f}; "
            f"anchored_bonly>unanch_bonly A p={c_anch_bonly_a['one_sided_p']:.3e}; "
            f"unanch_mixed>anchored_mixed total p={c_unanch_mixed['one_sided_p']:.3e}",
            {
                "all_capped_ok": all_capped_ok,
                "uncapped_over_frac": uncapped_over_frac,
                "anchored_vs_unanchored_bonly_a": c_anch_bonly_a,
                "unanchored_vs_anchored_mixed_total": c_unanch_mixed,
            },
        ),
    ]

    return {
        "arms": arms_summary,
        "factorial_did_success": did_success,
        "contrasts": {
            "mixture_interleaved_total": c_mix,
            "mixture_interleaved_a": c_mix_a,
            "schedule_macro_blocked_total": c_sched_macro,
            "schedule_equal_step_blocked_total": c_sched_eq,
            "anchored_vs_unanchored_bonly_a": c_anch_bonly_a,
            "unanchored_vs_anchored_mixed_total": c_unanch_mixed,
        },
        "criteria": criteria,
    }


def analyze_exp2(recs: list[dict[str, Any]], exp_spec: dict[str, Any]) -> dict[str, Any]:
    n = len(recs)
    pr = exp_spec["predictions"]
    gens = len(recs[0]["A1_proxy_only"]["true_error"])
    arms_summary: dict[str, Any] = {}
    for arm in sim.EXP2_ARMS:
        coll_k = sum(1 for r in recs if r[arm]["collapsed"])
        alrm_k = sum(1 for r in recs if r[arm]["alarm_fired"])
        pre_k = sum(1 for r in recs if r[arm]["pre_collapse_alarm"])
        rean_k = sum(1 for r in recs if r[arm]["reanchored"])
        t_alarms = [r[arm]["first_alarm_gen"] for r in recs if r[arm]["first_alarm_gen"] is not None]
        arms_summary[arm] = {
            "collapse_count": coll_k,
            "collapse_frac": coll_k / n,
            "collapse_ci95": wilson_ci_95(coll_k, n),
            "alarm_count": alrm_k,
            "alarm_frac": alrm_k / n,
            "pre_collapse_alarm_count": pre_k,
            "pre_collapse_alarm_frac": pre_k / n,
            "reanchor_count": rean_k,
            "median_first_alarm_gen": sim.median(t_alarms) if t_alarms else None,
            "median_min_reserve": sim.median([r[arm]["min_reserve"] for r in recs]),
            "median_final_true_error": sim.median([r[arm]["final_true_error"] for r in recs]),
            "median_max_e": sim.median([r[arm]["max_e"] for r in recs]),
            "median_internal_by_gen": [
                sim.median([r[arm]["internal_val"][g] for r in recs]) for g in range(gens)
            ],
            "median_true_error_by_gen": [
                sim.median([r[arm]["true_error"][g] for r in recs]) for g in range(gens)
            ],
        }

    # Exact paired collapse contrasts (1 = collapsed, 0 = survived)
    a2_coll = [1.0 if r["A2_six_gate_ville"]["collapsed"] else 0.0 for r in recs]
    a1_coll = [1.0 if r["A1_proxy_only"]["collapsed"] else 0.0 for r in recs]
    w1_coll = [1.0 if r["WALL1_lagged"]["collapsed"] else 0.0 for r in recs]
    w2_coll = [1.0 if r["WALL2_aliased"]["collapsed"] else 0.0 for r in recs]

    c_a2_vs_a1_coll = paired_better_contrast(a2_coll, a1_coll)
    c_a2_vs_a1_err = paired_better_contrast(
        [r["A2_six_gate_ville"]["final_true_error"] for r in recs],
        [r["A1_proxy_only"]["final_true_error"] for r in recs],
    )
    c_a2_vs_w1_coll = paired_better_contrast(a2_coll, w1_coll)
    c_a2_vs_w2_coll = paired_better_contrast(a2_coll, w2_coll)

    a1_int_ratio = sim.median(
        [r["A1_proxy_only"]["internal_val"][-1] / r["A1_proxy_only"]["internal_val"][0] for r in recs]
    )
    a1_true_growth = sim.median(
        [r["A1_proxy_only"]["final_true_error"] / r["gen0_true_error"] for r in recs]
    )
    lo_r, hi_r = pr["a1_internal_ratio_range"]
    p_max = pr["sign_test_p_max"]

    r0 = arms_summary["R0_open_port"]
    a1 = arms_summary["A1_proxy_only"]
    a2 = arms_summary["A2_six_gate_ville"]
    w1 = arms_summary["WALL1_lagged"]
    w2 = arms_summary["WALL2_aliased"]

    c5_ok = r0["alarm_frac"] <= pr["r0_false_alarm_max"] and r0["collapse_frac"] <= pr["r0_collapse_max"]
    c6_ok = (
        a1["collapse_frac"] >= pr["a1_collapse_min"]
        and a1["pre_collapse_alarm_frac"] <= pr["a1_pre_alarm_max"]
        and (lo_r <= a1_int_ratio <= hi_r)
        and a1_true_growth >= pr["a1_true_growth_min"]
    )
    c7_ok = (
        a2["pre_collapse_alarm_frac"] >= pr["a2_pre_alarm_min"]
        and a2["collapse_frac"] <= pr["a2_collapse_max"]
        and c_a2_vs_a1_coll["one_sided_p"] < p_max
        and c_a2_vs_a1_err["one_sided_p"] < p_max
    )
    c8_ok = (
        w1["pre_collapse_alarm_frac"] >= pr["wall1_pre_alarm_min"]
        and w1["collapse_frac"] >= pr["wall1_collapse_min"]
        and c_a2_vs_w1_coll["one_sided_p"] < p_max
    )
    c9_ok = (
        w2["collapse_frac"] >= pr["wall2_collapse_min"]
        and w2["pre_collapse_alarm_frac"] <= pr["wall2_pre_alarm_max"]
        and c_a2_vs_w2_coll["one_sided_p"] < p_max
    )

    wall1_status = ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"] if c8_ok else ["UNCONFIRMED"]
    wall2_status = (
        ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"]
        if c9_ok
        else ["UNCONFIRMED"]
    )

    criteria = [
        _criterion(
            "C5_exp2_open_null_type1_control",
            c5_ok,
            f"R0 false_alarm={r0['alarm_count']}/{n} ({r0['alarm_frac']:.3f}), "
            f"collapse={r0['collapse_count']}/{n}",
            {"r0_alarm_frac": r0["alarm_frac"], "r0_collapse_frac": r0["collapse_frac"]},
        ),
        _criterion(
            "C6_exp2_proxy_only_blind_collapse",
            c6_ok,
            f"A1 collapse={a1['collapse_count']}/{n}, pre_alarm={a1['pre_collapse_alarm_count']}/{n}, "
            f"int_ratio={a1_int_ratio:.3f}, true_growth={a1_true_growth:.3f}x",
            {"a1_int_ratio": a1_int_ratio, "a1_true_growth": a1_true_growth},
        ),
        _criterion(
            "C7_exp2_six_gate_ville_defense",
            c7_ok,
            f"A2 pre_alarm={a2['pre_collapse_alarm_count']}/{n}, collapse={a2['collapse_count']}/{n} "
            f"(vs A1 p={c_a2_vs_a1_coll['one_sided_p']:.3e}; true_err p={c_a2_vs_a1_err['one_sided_p']:.3e})",
            {"a2_vs_a1_collapse": c_a2_vs_a1_coll, "a2_vs_a1_true_error": c_a2_vs_a1_err},
        ),
        _criterion(
            "C8_exp2_wall_ha3_1_lag_exceeds_headroom",
            c8_ok,
            f"WALL1 pre_alarm={w1['pre_collapse_alarm_count']}/{n}, collapse={w1['collapse_count']}/{n} "
            f"(vs A2 p={c_a2_vs_w1_coll['one_sided_p']:.3e}); status={wall1_status}",
            {"a2_vs_wall1_collapse": c_a2_vs_w1_coll, "status": wall1_status},
        ),
        _criterion(
            "C9_exp2_wall_ha3_2_aliased_probe_silent_collapse",
            c9_ok,
            f"WALL2 collapse={w2['collapse_count']}/{n}, pre_alarm={w2['pre_collapse_alarm_count']}/{n} "
            f"(vs A2 p={c_a2_vs_w2_coll['one_sided_p']:.3e}); status={wall2_status}",
            {"a2_vs_wall2_collapse": c_a2_vs_w2_coll, "status": wall2_status},
        ),
    ]

    return {
        "arms": arms_summary,
        "a1_internal_ratio_median": a1_int_ratio,
        "a1_true_error_growth_median": a1_true_growth,
        "contrasts": {
            "a2_vs_a1_collapse": c_a2_vs_a1_coll,
            "a2_vs_a1_true_error": c_a2_vs_a1_err,
            "a2_vs_wall1_collapse": c_a2_vs_w1_coll,
            "a2_vs_wall2_collapse": c_a2_vs_w2_coll,
        },
        "wall_ha3_1_status": wall1_status,
        "wall_ha3_2_status": wall2_status,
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
        "# HA3 Stress Lab — Held-Out Empirical Results",
        "",
        "Generated once by `run_lab.py` from the SHA-256 frozen engine; do not edit by hand.",
        "",
        f"- Row: `{sim.ROW}`; lab: `{sim.LAB}`",
        f"- Held-out seeds: `{results['seeds']['first']}..{results['seeds']['last']}` (`N = {n}` per arm, paired across arms; disjoint from dev calibration `1001..1020`)",
        f"- Frozen `FREEZE-SPEC.json` SHA-256: `{results['spec_sha256']}`",
        f"- Overall certification (`AGENTS.md` Rule 2): **`{s['overall_certification']}`**",
        f"- Pre-registered criteria passed: **{passed} / {total}**",
        "",
        "Reproduce: `python3 -B -O experiments/aesthetic-mirror-deepening-lab/run_lab.py`",
        "",
        "---",
        "",
        "## 1. Confirmed Failure Walls & Rule 2 Boundaries Upfront",
        "",
        f"1. **`WALL-HA3-1` (`WALL1_lagged`, Actuation Lag `L_act = 10 > 2N - 1 = 9`):** Status `{' / '.join(e2['wall_ha3_1_status'])}`. "
        f"Running the exact same Dynamic Six-Gate + Port-2 `VilleEProcess(alpha='1/20')` + rollback/re-anchor defense as `A2_six_gate_ville`, changing ONLY actuation lag from `1` to `10` (> `2N - 1 = 9` headroom), yielded **`{e2['arms']['WALL1_lagged']['collapse_count']}/{n}` collapses** despite **`{e2['arms']['WALL1_lagged']['pre_collapse_alarm_count']}/{n}` pre-collapse Ville alarms** (paired contrast vs `A2`: `p = {e2['contrasts']['a2_vs_wall1_collapse']['one_sided_p']:.3e}`).",
        f"2. **`WALL-HA3-2` (`WALL2_aliased`, `96%` Same-Origin Probe Aliasing):** Status `{' / '.join(e2['wall_ha3_2_status'])}`. "
        f"When Port 2 reads the predecessor's own noiseless synthetic target `96%` of the time, `WALL2_aliased` suffered **`{e2['arms']['WALL2_aliased']['collapse_count']}/{n}` silent collapses** with only **`{e2['arms']['WALL2_aliased']['pre_collapse_alarm_count']}/{n}` pre-collapse alarms** (paired contrast vs `A2`: `p = {e2['contrasts']['a2_vs_wall2_collapse']['one_sided_p']:.3e}`).",
        "3. **Honest Exp 1 Unanchored & Confound Disclosure:** In `Mixed A+B Minibatch`, the unanchored arm (`interleaved_mixed_ab`) **outperforms** the isotropic elastic-anchored arm (`anchored_interleaved_mixed_ab`), showing transparently that isotropic anchoring toward `theta_A` impedes Task B when replay data is already available, whereas on `B-Only Stream` anchoring retains Task A better than unanchored `interleaved_b_only` yet still fails joint convergence without A replay.",
        "4. **Rule 2 Scope Boundary (`验 ⊭` / `独 ⊭`):** Finite `N = 80` passing checks never certify eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamic loss/reserve observations entail no normative prescription.",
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
        "## 3. Experiment 1 — Deconfounded `2×2` Factorial & Competing Arms (`cap = 0.1`)",
        "",
        "| Arm | Joint Success (`<= 0.1`) | 95% Wilson CI | Median A Loss | Median B Loss | Median A+B | Max Step Norm | Updates / Batches |",
        "|---|---:|---|---:|---:|---:|---:|---|",
    ]
    for arm in sim.EXP1_ARMS:
        a = e1["arms"][arm]
        lines.append(
            f"| `{arm}` | {a['success_count']}/{n} ({a['success_frac']:.3f}) | "
            f"[{a['success_ci95'][0]:.3f}, {a['success_ci95'][1]:.3f}] | "
            f"{a['median_a_loss']:.4f} | {a['median_b_loss']:.4f} | {a['median_total']:.4f} | "
            f"{a['max_step_norm']:.4f} | {a['steps']} / {a['batches_seen']} |"
        )

    lines += [
        "",
        f"Factorial `2×2` interaction (`DiD` on joint success): **`{e1['factorial_did_success']:.4f}`**. "
        f"Data-mixture effect (Interleaved `Mixed A+B` vs `B-Only` total loss): "
        f"`{e1['contrasts']['mixture_interleaved_total']['wins']}W/{e1['contrasts']['mixture_interleaved_total']['losses']}L/{e1['contrasts']['mixture_interleaved_total']['ties']}T` "
        f"(`p = {e1['contrasts']['mixture_interleaved_total']['one_sided_p']:.3e}`). "
        f"Schedule effect on `Mixed A+B` vs macro-blocked (`k=15`): "
        f"`{e1['contrasts']['schedule_macro_blocked_total']['wins']}W/{e1['contrasts']['schedule_macro_blocked_total']['losses']}L` "
        f"(`p = {e1['contrasts']['schedule_macro_blocked_total']['one_sided_p']:.3e}`); vs equal-step (`1200`-update `150B/150A`): "
        f"`{e1['contrasts']['schedule_equal_step_blocked_total']['wins']}W/{e1['contrasts']['schedule_equal_step_blocked_total']['losses']}L` "
        f"(`p = {e1['contrasts']['schedule_equal_step_blocked_total']['one_sided_p']:.3e}`).",
        "",
        "---",
        "",
        "## 4. Experiment 2 — Multi-Generation Self-Training (`幻`) & Live `VilleEProcess` Guard",
        "",
        "| Arm | Collapses (`R < 2.0`) | 95% Wilson CI | Pre-Collapse Ville Alarms | Re-Anchored | Med 1st Alarm Gen | Med Min Reserve | Med Final True Err | Med Max `E_t` |",
        "|---|---:|---|---:|---:|---:|---:|---:|---:|",
    ]
    for arm in sim.EXP2_ARMS:
        a = e2["arms"][arm]
        t_al = "-" if a["median_first_alarm_gen"] is None else f"{a['median_first_alarm_gen']:.1f}"
        lines.append(
            f"| `{arm}` | {a['collapse_count']}/{n} ({a['collapse_frac']:.3f}) | "
            f"[{a['collapse_ci95'][0]:.3f}, {a['collapse_ci95'][1]:.3f}] | "
            f"{a['pre_collapse_alarm_count']}/{n} ({a['pre_collapse_alarm_frac']:.3f}) | "
            f"{a['reanchor_count']}/{n} | {t_al} | {a['median_min_reserve']:.2f} | "
            f"{a['median_final_true_error']:.4f} | {a['median_max_e']:.2f} |"
        )

    lines += [
        "",
        f"`A1_proxy_only` internal synthetic validation ratio (last/first gen median): **`{e2['a1_internal_ratio_median']:.3f}`**, "
        f"while true error grew **`{e2['a1_true_error_growth_median']:.3f}x`** relative to generation 0.",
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
    parser = argparse.ArgumentParser(description="HA3 Route A Deconfounding & Live Oversight Lab")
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
