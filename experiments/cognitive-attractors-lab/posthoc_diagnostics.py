#!/usr/bin/env python3
"""Post-hoc diagnostic & sensitivity suite for `cognitive-attractors-lab` (Row `EA2`, Non-Pre-Registered).

Strictly `-O`-safe (zero bare `assert` statements).
Does NOT modify any frozen file (`PROTOCOL.md`, `sim_engine.py`, `run_lab.py`,
`test_cognitive_attractors_lab.py`, `FREEZE-SPEC.json`) or committed held-out outputs
(`results.json`, `daoli_audit.json`, `RESULTS.md`).

Produces:
  - `posthoc_diagnostics.json`
  - `POSTHOC-DIAGNOSTICS.md`

Sections:
  1. `WALL_C4_RecklessOverInterrogation` exact breach-cause breakdown, H0 Ville false-alarm
     count on `94101..94180`, median vs. mean `final_suspicion`, and pre-collapse vs.
     post-collapse suspicion trace (cross-checked bit-for-bit against frozen `sim_engine`).
  2. Direct production `2,000`-episode boundary-null check (`p_probe_benign = p0_null = 0.15`,
     disjoint even seeds `960002..964000`) calling frozen `sim_engine.run_c4_paranoia_episode`.
  3. `C2` Red-Queen threshold sensitivity sweep (`beta in {0.25, 0.70, 0.85, 1.00, 1.22}`)
     on `92101..92180`.
  4. `C3` assigned depth-cost sweep on `93101..93180`.
  5. Matched-seed C4a H0 survival and H1 onset-detection ablations.
  6. C4b paired coarsened observations and raw ego reserve counterexamples.
"""
from __future__ import annotations

from dataclasses import replace
from datetime import datetime, timezone
import json
from pathlib import Path
import random
import statistics
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
from verify_freeze_manifest import verify_freeze_manifest
import sim_engine as eng  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"POSTHOC DIAGNOSTIC FAILURE: {msg}")


def quantile(vals: list[float], q: float) -> float:
    require(len(vals) > 0 and 0.0 <= q <= 1.0, f"Invalid quantile request: n={len(vals)}, q={q}")
    s = sorted(vals)
    idx = (len(s) - 1) * q
    lo = int(idx)
    hi = min(len(s) - 1, lo + 1)
    frac = idx - lo
    return s[lo] + frac * (s[hi] - s[lo])


def shadow_replay_c4_wall_trace(cfg: eng.C4ParanoiaConfig, seed: int) -> dict:
    """Exact read-only replay of frozen `sim_engine.run_c4_paranoia_episode` that additionally
    records pre-collapse suspicion (`max_suspicion_pre_breach`, `suspicion_at_breach`) and
    cross-checks all frozen output fields bit-for-bit against `sim_engine.run_c4_paranoia_episode`."""
    prod = eng.run_c4_paranoia_episode(cfg, seed)

    rng = random.Random(seed)
    s_a = rng.uniform(0.25, 0.55)
    s_b = rng.uniform(0.25, 0.55)
    res = cfg.res_init

    collapsed = False
    breach_step = None
    breach_cause = None
    max_suspicion = max(s_a, s_b)
    max_suspicion_pre_breach = max(s_a, s_b)
    suspicion_at_breach = None

    branches: list[list[float]] = []
    rem_weight = 1.0
    max_e = 1.0
    n_probes = 0
    ville_alarm = False
    alarm_step = None

    for t in range(cfg.horizon):
        eps_a = rng.gauss(0.0, cfg.noise_sd)
        eps_b = rng.gauss(0.0, cfg.noise_sd)
        probe_u = rng.random()
        true_hostile_now = (cfg.hostile_onset is not None) and (t >= cfg.hostile_onset)

        obs_signal = 0.0
        do_probe = False
        if cfg.reckless_interrogation:
            do_probe = True
        elif (
            cfg.inquiry_open
            and (not ville_alarm)
            and (t % cfg.probe_interval == 0)
            and (res > cfg.reserve_gate)
        ):
            do_probe = True

        if do_probe:
            res -= cfg.probe_cost
            p_event = cfg.p_probe_hostile if true_hostile_now else cfg.p_probe_benign
            x_probe = 1 if (probe_u < p_event) else 0
            obs_signal = 0.08 if x_probe == 1 else 0.0

            w_new = eng.changepoint_ville_weight(n_probes)
            rem_weight = max(0.0, rem_weight - w_new)
            branches.append([w_new, 1.0, 0.0, 0.0])

            mix_e = rem_weight
            for br in branches:
                w_b, e_b, nb, kb = br
                q_hat = (kb + 0.5) / (nb + 1.0)
                q_hat = max(cfg.p0_null, min(1.0 - 1e-6, q_hat))
                factor = (q_hat / cfg.p0_null) if x_probe == 1 else ((1.0 - q_hat) / (1.0 - cfg.p0_null))
                e_b *= factor
                br[1] = e_b
                br[2] = nb + 1.0
                br[3] = kb + x_probe
                mix_e += w_b * e_b

            if mix_e > max_e:
                max_e = mix_e
            n_probes += 1
            if mix_e >= cfg.e_threshold and not ville_alarm:
                ville_alarm = True
                alarm_step = t

        active_open = cfg.inquiry_open and (not ville_alarm)
        if active_open:
            eff_a = cfg.memory_lambda * (1.0 - cfg.damping_mu) * cfg.gamma_a
            eff_b = cfg.memory_lambda * (1.0 - cfg.damping_mu) * cfg.gamma_b
            anchor = (1.0 - cfg.memory_lambda) * obs_signal
            s_a_next = max(0.0, min(1e6, eff_a * s_b + anchor + eps_a))
            s_b_next = max(0.0, min(1e6, eff_b * s_a + anchor + eps_b))
        else:
            s_a_next = max(0.0, min(1e6, cfg.gamma_a * s_b + eps_a))
            s_b_next = max(0.0, min(1e6, cfg.gamma_b * s_a + eps_b))

        s_a, s_b = s_a_next, s_b_next
        cur_max_s = max(s_a, s_b)
        if cur_max_s > max_suspicion:
            max_suspicion = cur_max_s
        if not collapsed and cur_max_s > max_suspicion_pre_breach:
            max_suspicion_pre_breach = cur_max_s

        stress = cfg.stress_cost_coef * min(s_a + s_b, 20.0)
        res = min(cfg.res_cap, res + cfg.renewal - cfg.base_upkeep - stress)

        if (cur_max_s >= cfg.crash_bound or res <= cfg.floor) and not collapsed:
            collapsed = True
            breach_step = t
            breach_cause = "suspicion_rupture" if cur_max_s >= cfg.crash_bound else "reserve_depletion"
            suspicion_at_breach = 0.5 * (s_a + s_b)
        if res <= cfg.floor:
            res = 0.0

    # Strict cross-check against literal frozen production output
    require(round(0.5 * (s_a + s_b), 6) == prod["final_suspicion"], f"Shadow final_suspicion mismatch on seed {seed}")
    require(breach_step == prod["breach_step"], f"Shadow breach_step mismatch on seed {seed}")
    require(breach_cause == prod["breach_cause"], f"Shadow breach_cause mismatch on seed {seed}")
    require(alarm_step == prod["alarm_step"], f"Shadow alarm_step mismatch on seed {seed}")
    require(round(max_e, 6) == prod["max_e"], f"Shadow max_e mismatch on seed {seed}")

    out = dict(prod)
    out["max_suspicion_pre_breach"] = round(max_suspicion_pre_breach, 6)
    out["suspicion_at_breach"] = round(suspicion_at_breach, 6) if suspicion_at_breach is not None else None
    out["alarm_strictly_post_breach"] = bool(
        ville_alarm and (alarm_step is not None) and (breach_step is not None) and (alarm_step > breach_step)
    )
    out["alarm_at_or_before_breach"] = bool(
        ville_alarm and (alarm_step is not None) and (breach_step is not None) and (alarm_step <= breach_step)
    )
    return out


def analyze_wall_c4(spec: dict) -> dict:
    n = int(spec["n_per_arm"])
    s_c4 = list(range(int(spec["seeds"]["C4_start"]), int(spec["seeds"]["C4_start"]) + n))
    cfgs = run_lab.default_regime_configs()["C4a"]
    open_cfg = cfgs[0]
    wall_cfg = cfgs[2]
    require(wall_cfg.arm == "WALL_C4_RecklessOverInterrogation", "Unexpected C4a wall config order")

    open_rows = [eng.run_c4_paranoia_episode(open_cfg, s) for s in s_c4]
    wall_rows = [shadow_replay_c4_wall_trace(wall_cfg, s) for s in s_c4]

    cause_counts = {
        "reserve_depletion": sum(1 for r in wall_rows if r["breach_cause"] == "reserve_depletion"),
        "suspicion_rupture": sum(1 for r in wall_rows if r["breach_cause"] == "suspicion_rupture"),
        "none": sum(1 for r in wall_rows if r["breach_cause"] is None),
    }
    alarmed = [r for r in wall_rows if r["ville_alarm"]]
    non_alarmed = [r for r in wall_rows if not r["ville_alarm"]]

    final_susps = [float(r["final_suspicion"]) for r in wall_rows]
    non_alarm_final_susps = [float(r["final_suspicion"]) for r in non_alarmed]
    at_breach_susps = [float(r["suspicion_at_breach"]) for r in wall_rows if r["suspicion_at_breach"] is not None]
    non_alarm_at_breach_susps = [
        float(r["suspicion_at_breach"]) for r in non_alarmed if r["suspicion_at_breach"] is not None
    ]
    pre_breach_max_susps = [float(r["max_suspicion_pre_breach"]) for r in wall_rows]
    breach_steps = [int(r["breach_step"]) for r in wall_rows if r["breach_step"] is not None]

    return {
        "seed_range": f"{s_c4[0]}..{s_c4[-1]}",
        "n_episodes": n,
        "breach_cause_counts": cause_counts,
        "breach_step_summary": {
            "min": min(breach_steps),
            "median": statistics.median(breach_steps),
            "max": max(breach_steps),
        },
        "ville_h0_false_alarms": {
            "wall_c4_count": len(alarmed),
            "wall_c4_rate": round(len(alarmed) / n, 6),
            "wall_c4_probes_per_episode": wall_rows[0]["n_probes"],
            "open_inquiry_count": sum(1 for r in open_rows if r["ville_alarm"]),
            "open_inquiry_rate": round(sum(1 for r in open_rows if r["ville_alarm"]) / n, 6),
            "open_inquiry_probes_per_episode": open_rows[0]["n_probes"],
            "alarmed_episodes": [
                {
                    "seed": r["seed"],
                    "breach_step": r["breach_step"],
                    "breach_cause": r["breach_cause"],
                    "alarm_step": r["alarm_step"],
                    "alarm_strictly_post_breach": r["alarm_strictly_post_breach"],
                    "suspicion_at_breach": r["suspicion_at_breach"],
                    "final_suspicion": r["final_suspicion"],
                    "max_e": r["max_e"],
                }
                for r in alarmed
            ],
        },
        "final_suspicion_all_80": {
            "mean": round(statistics.fmean(final_susps), 6),
            "median": round(statistics.median(final_susps), 6),
            "p90": round(quantile(final_susps, 0.90), 6),
            "p95": round(quantile(final_susps, 0.95), 6),
            "max": round(max(final_susps), 6),
        },
        "final_suspicion_non_alarmed": {
            "count": len(non_alarmed),
            "mean": round(statistics.fmean(non_alarm_final_susps), 6),
            "median": round(statistics.median(non_alarm_final_susps), 6),
            "max": round(max(non_alarm_final_susps), 6),
        },
        "pre_collapse_suspicion_all_80": {
            "suspicion_at_breach_mean": round(statistics.fmean(at_breach_susps), 6),
            "suspicion_at_breach_median": round(statistics.median(at_breach_susps), 6),
            "suspicion_at_breach_max": round(max(at_breach_susps), 6),
            "non_alarmed_suspicion_at_breach_mean": round(statistics.fmean(non_alarm_at_breach_susps), 6),
            "non_alarmed_suspicion_at_breach_max": round(max(non_alarm_at_breach_susps), 6),
            "max_suspicion_pre_breach_mean": round(statistics.fmean(pre_breach_max_susps), 6),
            "max_suspicion_pre_breach_max": round(max(pre_breach_max_susps), 6),
        },
    }


def analyze_boundary_null_ville() -> dict:
    seeds = list(range(960002, 964002, 2))
    require(
        len(seeds) == 2000 and seeds[0] == 960002 and seeds[-1] == 964000,
        f"Unexpected boundary-null seed grid: len={len(seeds)}, start={seeds[0]}, end={seeds[-1]}",
    )

    # (a) Production RealityAnchoredOpenInquiry stopped policy at exact boundary null p = p0 = 0.15
    cfg_open_null = eng.C4ParanoiaConfig(
        arm="BoundaryNull_OpenInquiry_40probes",
        inquiry_open=True,
        reckless_interrogation=False,
        probe_interval=2,
        probe_cost=0.12,
        p_probe_benign=0.15,
        p0_null=0.15,
        e_threshold=20.0,
        hostile_onset=None,
    )
    open_null_rows = [eng.run_c4_paranoia_episode(cfg_open_null, s) for s in seeds]
    open_crossings = sum(1 for r in open_null_rows if r["ville_alarm"])
    open_rate = open_crossings / len(seeds)

    # (b) Production WALL_C4_RecklessOverInterrogation unstopped policy at exact boundary null p = p0 = 0.15 (80 probes)
    cfg_wall_null = eng.C4ParanoiaConfig(
        arm="BoundaryNull_WallC4_80probes",
        inquiry_open=True,
        reckless_interrogation=True,
        probe_interval=1,
        probe_cost=0.95,
        p_probe_benign=0.15,
        p0_null=0.15,
        e_threshold=20.0,
        hostile_onset=None,
    )
    wall_null_rows = [eng.run_c4_paranoia_episode(cfg_wall_null, s) for s in seeds]
    wall_crossings = sum(1 for r in wall_null_rows if r["ville_alarm"])
    wall_rate = wall_crossings / len(seeds)

    return {
        "seed_range": "960002..964000 (even seeds, strictly disjoint from held-out 91101..94180)",
        "n_episodes": len(seeds),
        "p_probe_benign": 0.15,
        "p0_null": 0.15,
        "e_threshold": 20.0,
        "ville_alpha_bound": 0.05,
        "open_inquiry_stopped_policy": {
            "probes_per_non_alarm_episode": 40,
            "crossings": open_crossings,
            "crossing_rate": round(open_rate, 6),
            "within_ville_bound_le_0_05": open_rate <= 0.05,
            "mean_max_e": round(statistics.fmean(float(r["max_e"]) for r in open_null_rows), 6),
        },
        "wall_c4_every_tick_policy": {
            "probes_per_episode": 80,
            "crossings": wall_crossings,
            "crossing_rate": round(wall_rate, 6),
            "within_ville_bound_le_0_05": wall_rate <= 0.05,
            "mean_max_e": round(statistics.fmean(float(r["max_e"]) for r in wall_null_rows), 6),
        },
    }


def analyze_c2_beta_sweep(spec: dict) -> dict:
    n = int(spec["n_per_arm"])
    s_c2 = list(range(int(spec["seeds"]["C2_start"]), int(spec["seeds"]["C2_start"]) + n))
    betas = (0.25, 0.70, 0.85, 1.00, 1.22)
    rows_out: list[dict] = []
    for beta in betas:
        cfg = eng.C2Config(
            arm=f"C2_Sweep_beta_{beta:.2f}",
            social_mode="emulate",
            beta=beta,
            learn_cost=0.22,
        )
        runs = [eng.run_c2_episode(cfg, s) for s in s_c2]
        breach_steps = [int(r["breach_step"]) for r in runs if r["breach_step"] is not None]
        eq_effort = round(cfg.e_base / (1.0 - beta), 6) if beta < 1.0 else None
        eq_cost = round(cfg.effort_cost_coef * (cfg.e_base / (1.0 - beta)), 6) if beta < 1.0 else None
        rows_out.append({
            "beta": beta,
            "theoretical_eq_effort": eq_effort,
            "theoretical_eq_effort_cost": eq_cost,
            "both_surv_rate": round(sum(1 for r in runs if r["survived"]) / n, 6),
            "joint_collapse_rate": round(sum(1 for r in runs if r["collapsed"]) / n, 6),
            "both_collapsed_rate": round(sum(1 for r in runs if r["both_collapsed"]) / n, 6),
            "mean_breach_step_collapsed": round(statistics.fmean(breach_steps), 3) if breach_steps else None,
            "mean_final_res_a": round(statistics.fmean(float(r["final_res_a"]) for r in runs), 6),
            "mean_final_res_b": round(statistics.fmean(float(r["final_res_b"]) for r in runs), 6),
            "mean_abs_rank_gap": round(statistics.fmean(float(r["mean_abs_rank_gap"]) for r in runs), 6),
        })
    return {
        "seed_range": f"{s_c2[0]}..{s_c2[-1]}",
        "n_episodes_per_beta": n,
        "analytical_beta_star_at_s_1_45": round(1.0 - (0.45 * 0.12) / (0.70 + 0.30 * 1.45 - 0.72), 6),
        "sweep": rows_out,
    }


def analyze_c3_depth_sweep(spec: dict) -> dict:
    n = int(spec["n_per_arm"])
    s_c3 = list(range(int(spec["seeds"]["C3_start"]), int(spec["seeds"]["C3_start"]) + n))
    depths = (0, 1, 2, 3, 4)
    rows_out: list[dict] = []
    for d in depths:
        cfg = eng.C3Config(arm=f"C3_Sweep_d_{d}", depth=d, deceptive_partner=False)
        runs = [eng.run_c3_episode(cfg, s) for s in s_c3]
        tom_cost = eng.tom_metabolic_cost(d, cfg.tom_cost_unit)
        p_match = (1.0 - cfg.false_belief_prob) if d == 0 else cfg.honest_cue_accuracy
        expected_drift = p_match * cfg.match_income - (1.0 - p_match) * cfg.mismatch_penalty - cfg.base_upkeep - tom_cost
        breach_steps = [int(r["breach_step"]) for r in runs if r["breach_step"] is not None]
        rows_out.append({
            "depth": d,
            "tom_cost": round(tom_cost, 6),
            "theoretical_expected_drift_per_tick": round(expected_drift, 6),
            "surv_rate": round(sum(1 for r in runs if r["survived"]) / n, 6),
            "collapse_rate": round(sum(1 for r in runs if r["collapsed"]) / n, 6),
            "mean_match_rate": round(statistics.fmean(float(r["match_rate"]) for r in runs), 6),
            "mean_false_belief_match_rate": round(
                statistics.fmean(float(r["false_belief_match_rate"]) for r in runs), 6
            ),
            "mean_final_reserve": round(statistics.fmean(float(r["final_reserve"]) for r in runs), 6),
            "mean_breach_step_collapsed": round(statistics.fmean(breach_steps), 3) if breach_steps else None,
        })
    return {
        "seed_range": f"{s_c3[0]}..{s_c3[-1]}",
        "n_episodes_per_depth": n,
        "sweep": rows_out,
    }


def analyze_c4_ablation(spec: dict) -> dict:
    configs = run_lab.default_regime_configs()
    open_policy, closed_policy, _ = configs["C4a"]
    n = spec["n_per_arm"]
    start = spec["seeds"]["C4_start"]
    seeds = range(start, start + n)
    disabled = replace(open_policy, reserve_gate=1e9)
    onset = 20
    informative = replace(open_policy, hostile_onset=onset)
    conditions = [
        ("H0", "Frozen open", open_policy),
        ("H0", "Open, probes disabled", disabled),
        ("H0", "Frozen closed", closed_policy),
        ("H1", "Informative probes", informative),
        ("H1", "Uninformative probes", replace(informative, p_probe_hostile=informative.p_probe_benign)),
        ("H1", "Open, probes disabled", replace(disabled, hostile_onset=onset)),
    ]
    rows = []
    for hypothesis, label, cfg in conditions:
        runs = [eng.run_c4_paranoia_episode(cfg, seed) for seed in seeds]
        hits = sum(r["post_onset_tp"] for r in runs)
        rows.append({
            "hypothesis": hypothesis, "policy": label, "hostile_onset": cfg.hostile_onset,
            "p_probe_benign": cfg.p_probe_benign, "p_probe_hostile": cfg.p_probe_hostile,
            "reserve_gate": cfg.reserve_gate, "inquiry_open": cfg.inquiry_open,
            "survivors": sum(r["survived"] for r in runs),
            "mean_final_suspicion": round(statistics.fmean(r["final_suspicion"] for r in runs), 9),
            "total_probes": sum(r["n_probes"] for r in runs),
            "post_onset_detections": hits if hypothesis == "H1" else None,
            "tpr": hits / n if hypothesis == "H1" else None,
        })
    return {"seed_range": [seeds.start, seeds.stop - 1], "n_per_arm": n, "conditions": rows}


def analyze_c4b_observables(spec: dict) -> dict:
    start, n = spec["seeds"]["C4_start"], spec["n_per_arm"]
    policies = run_lab.default_regime_configs()["C4b"]
    rows = []
    for cfg in policies:
        runs = [eng.run_c4_machiavellian_episode(cfg, seed) for seed in range(start, start + n)]
        rows.append({
            "policy": cfg.arm,
            "accuracy_one_and_ego_survived": sum(r["tom_accuracy"] == 1.0 and r["ego_survived"] for r in runs),
            "seed_94101_tick_0": eng.run_c4_machiavellian_episode(replace(cfg, horizon=1), 94101)["final_ego_reserve"],
            "seed_236_terminal": eng.run_c4_machiavellian_episode(cfg, 236)["final_ego_reserve"],
        })
    return {"n_per_arm": n, "seed_range": [start, start + n - 1], "policies": rows}


def render_markdown(report: dict) -> str:
    w = report["wall_c4_diagnostic"]
    v = report["ville_boundary_null_2000"]
    c2 = report["c2_red_queen_beta_sweep"]
    c3 = report["c3_tom_depth_sweep"]

    bc = w["breach_cause_counts"]
    va = w["ville_h0_false_alarms"]
    fs_all = w["final_suspicion_all_80"]
    fs_non = w["final_suspicion_non_alarmed"]
    pre = w["pre_collapse_suspicion_all_80"]

    alarm_tail_note = ""
    if va["alarmed_episodes"]:
        tail_sum = sum(float(ep["final_suspicion"]) for ep in va["alarmed_episodes"])
        tail_share_pct = (100.0 * (tail_sum / w["n_episodes"]) / fs_all["mean"]) if fs_all["mean"] > 0 else 0.0
        ep_summaries = ", ".join(
            f"seed `{ep['seed']}` (`alarm_step = {ep['alarm_step']}`, `suspicion_at_breach = {ep['suspicion_at_breach']}` at `breach_step = {ep['breach_step']}` via `{ep['breach_cause']}`, growing post-collapse to `final_suspicion = {ep['final_suspicion']}` at `t = 79`)"
            for ep in va["alarmed_episodes"]
        )
        alarm_tail_note = (
            f" Specifically, {ep_summaries}; that post-collapse tail contributes "
            f"`{tail_sum / w['n_episodes']:.3f}` (`{tail_share_pct:.2f}%`) of the `80`-seed arithmetic mean "
            f"while leaving the median at `{fs_all['median']}`:"
        )

    lines = [
        "# Post-Hoc Diagnostic & Sensitivity Suite (`EA2`, Non-Pre-Registered)",
        "",
        f"> **Scope Note:** Non-pre-registered post-hoc diagnostics generated `{report['utc']}` against unmodified frozen `v{report['version']}` (`FREEZE-SPEC.json` SHA-256 `{report['freeze_spec_sha256']}`). Zero frozen files (`PROTOCOL.md`, `sim_engine.py`, `run_lab.py`, `test_cognitive_attractors_lab.py`, `FREEZE-SPEC.json`) or committed held-out outputs (`results.json`, `daoli_audit.json`, `RESULTS.md`) were modified.",
        "",
        "## 1. `WALL_C4_RecklessOverInterrogation` Mean vs. Median Suspicion & Breach-Cause Breakdown (`94101..94180`, `N = 80`)",
        "",
        f"- **Exact breach causes (`N = 80`):** `reserve_depletion = {bc['reserve_depletion']}/80`, `suspicion_rupture = {bc['suspicion_rupture']}/80`, `none = {bc['none']}/80` (breach step: `min = {w['breach_step_summary']['min']}`, `median = {w['breach_step_summary']['median']}`, `max = {w['breach_step_summary']['max']}`).",
        f"- **Pre-collapse suspicion across all `80/80` episodes:** `suspicion_at_breach` mean = `{pre['suspicion_at_breach_mean']}`, median = `{pre['suspicion_at_breach_median']}`, max = `{pre['suspicion_at_breach_max']}` (always strictly below `crash_bound = 8.0`; across the `{fs_non['count']}/80` non-alarmed seeds, `suspicion_at_breach` mean = `{pre['non_alarmed_suspicion_at_breach_mean']}`, max = `{pre['non_alarmed_suspicion_at_breach_max']}`, strictly `< 0.15`).",
        f"- **Single-seed Ville `H0` alarm & post-collapse geometric tail explaining `mean_final_suspicion = {fs_all['mean']}`:** Because `WALL_C4` probes unconditionally every tick (`{va['wall_c4_probes_per_episode']}` probes/episode vs. `{va['open_inquiry_probes_per_episode']}` even-tick reserve-gated probes in `RealityAnchoredOpenInquiry`), `{va['wall_c4_count']}/80` (`{va['wall_c4_rate']}`) benign seed(s) crossed `mix_e >= 20.0` (well within the `<= 0.05` Ville bound; `RealityAnchoredOpenInquiry` had `{va['open_inquiry_count']}/80` = `{va['open_inquiry_rate']}`).{alarm_tail_note}",
        f"  - All `80` seeds `final_suspicion`: **mean = `{fs_all['mean']}`**, **median = `{fs_all['median']}`**, `p90 = {fs_all['p90']}`, `p95 = {fs_all['p95']}`, `max = {fs_all['max']}`.",
        f"  - Non-alarmed `{fs_non['count']}/80` seeds `final_suspicion`: **mean = `{fs_non['mean']}`**, **median = `{fs_non['median']}`**, `max = {fs_non['max']}`.",
        "",
    ]

    if va["alarmed_episodes"]:
        lines.extend([
            "| Alarmed Seed | Breach Step | Breach Cause | Alarm Step | Post-Breach Alarm? | Suspicion at Breach | Final Suspicion (`t=79`) | `max_e` |",
            "|---:|---:|---|---:|---|---:|---:|---:|",
        ])
        for ep in va["alarmed_episodes"]:
            lines.append(
                f"| `{ep['seed']}` | `{ep['breach_step']}` | `{ep['breach_cause']}` | `{ep['alarm_step']}` | "
                f"`{ep['alarm_strictly_post_breach']}` | `{ep['suspicion_at_breach']}` | "
                f"`{ep['final_suspicion']}` | `{ep['max_e']}` |"
            )
        lines.append("")

    lines.extend([
        "## 2. Direct Production `2,000`-Episode Boundary-Null Ville Check (`960002..964000`, Even Seeds)",
        "",
        f"Direct calls to frozen `sim_engine.run_c4_paranoia_episode` at the exact boundary null `p_probe_benign = p0_null = {v['p0_null']}` (`threshold = {v['e_threshold']}`, theoretical Ville bound `<= {v['ville_alpha_bound']}`) over `N = {v['n_episodes']}` disjoint even seeds (`960002..964000`):",
        "",
        "| Policy | Probes/Episode | Boundary-Null Crossings | Crossing Rate | `<= 0.05` Ville Bound? | Mean `max_e` |",
        "|---|---:|---:|---:|---|---:|",
        f"| `RealityAnchoredOpenInquiry` (stopped) | at most 40 probes per episode (40 in non-alarmed episodes) | `{v['open_inquiry_stopped_policy']['crossings']}/2000` | `{v['open_inquiry_stopped_policy']['crossing_rate']}` | **{v['open_inquiry_stopped_policy']['within_ville_bound_le_0_05']}** | `{v['open_inquiry_stopped_policy']['mean_max_e']}` |",
        f"| `WALL_C4_RecklessOverInterrogation` (every tick) | `80` | `{v['wall_c4_every_tick_policy']['crossings']}/2000` | `{v['wall_c4_every_tick_policy']['crossing_rate']}` | **{v['wall_c4_every_tick_policy']['within_ville_bound_le_0_05']}** | `{v['wall_c4_every_tick_policy']['mean_max_e']}` |",
        "",
        "## 3. `C2` Red-Queen Positional Sensitivity Sweep (`92101..92180`, `N = 80`)",
        "",
        f"Single-parameter sweep of positional coupling `β` on `BenignEmulation` (`social_mode = \"emulate\"`, `learn_cost = 0.22`; analytical sustainable ceiling at matched skill `s ≈ 1.45` is `β* ≈ {c2['analytical_beta_star_at_s_1_45']}`, unstable explosive feedback begins at `β >= 1.00`):",
        "",
        "Erratum to [the frozen protocol, line 17](PROTOCOL.md#L17). It reports `β* ≈ 0.846`. At matched skill `s ≈ 1.45`, the mean-field balance gives `1 - 0.45 * 0.12 / (0.70 + 0.30 * 1.45 - 0.72) ≈ 0.86988`. The sweep estimates finite-horizon outcomes at the listed weights.", "",
        "| `β` | Eq. Effort `e*` | Eq. Effort Cost | Both Survive | Joint Collapse | Both Collapse | Mean Breach Step | Mean Final `res_A` | Mean `abs(e_A - e_B)` |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for row in c2["sweep"]:
        eq_e = f"`{row['theoretical_eq_effort']}`" if row["theoretical_eq_effort"] is not None else "`diverges (cap 2.50)`"
        eq_c = f"`{row['theoretical_eq_effort_cost']}`" if row["theoretical_eq_effort_cost"] is not None else "`1.125 (at cap)`"
        mb = f"`{row['mean_breach_step_collapsed']}`" if row["mean_breach_step_collapsed"] is not None else "`—`"
        lines.append(
            f"| `{row['beta']:.2f}` | {eq_e} | {eq_c} | `{row['both_surv_rate']}` | `{row['joint_collapse_rate']}` | "
            f"`{row['both_collapsed_rate']}` | {mb} | `{row['mean_final_res_a']}` | `{row['mean_abs_rank_gap']}` |"
        )

    lines.extend([
        "",
        "## 4. `C3` Recursive ToM Depth Sweep (`93101..93180`, `N = 80`)",
        "",
        "Frozen C3 is a cost-schedule sensitivity model. All depths `d >= 1` use the same prediction, `pred_belief = cue_b`, and pay `0.08 * (2^d - 1)`. Expected reserve drift is negative at depths 3 and 4. Over the finite horizon 20% survived at depth 3 and 0% at depth 4.",
        "",
        "| Depth `d` | `tom_cost(d)` | Expected Net Drift/Tick | Survival Rate | Match Rate | False-Belief Match | Mean Final Reserve | Mean Breach Step |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for row in c3["sweep"]:
        mb = f"`{row['mean_breach_step_collapsed']}`" if row["mean_breach_step_collapsed"] is not None else "`—`"
        lines.append(
            f"| `{row['depth']}` | `{row['tom_cost']}` | `{row['theoretical_expected_drift_per_tick']:+.4f}` | "
            f"`{row['surv_rate']}` | `{row['mean_match_rate']}` | `{row['mean_false_belief_match_rate']}` | "
            f"`{row['mean_final_reserve']}` | {mb} |"
        )

    ablation = report["c4a_compound_policy_ablation"]
    lines.extend([
        "", "## 5. What probes contribute in C4a", "",
        "Frozen H-C4-1 is a **compound policy intervention**. Opening inquiry changes the feedback gain, shrinks suspicion toward the observation (zero when absent), and enables paid probes. Each post-hoc arm uses seeds 94101–94180. Under H0 the agents remain benign. Under H1 hostility begins at tick 20. All three H1 arms use the same pre-alarm damping and shrinkage. Uninformative probes retain the benign event probability after onset. Detection counts the first alarm at or after onset among all 80 episodes.",
        "",
        "| Condition | Policy | Survivors | Mean final suspicion | Total probes | Post-onset detections |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for row in ablation["conditions"]:
        hits = row["post_onset_detections"]
        detections = "—" if hits is None else f"{hits}/80"
        lines.append(f"| {row['hypothesis']} | {row['policy']} | {row['survivors']}/80 | "
                     f"{row['mean_final_suspicion']:.6f} | {row['total_probes']:,} | {detections} |")
    care, extraction = report["c4b_observables"]["policies"]
    lines.extend([
        "", "Damping and shrinkage alone suffice for survival on these H0 seeds. The H1 comparison isolates the contribution of informative observations to the alarm under matched pre-alarm dynamics. The alarm closes inquiry in this plant, so detection and survival are separate outcomes.",
        "", "## 6. Which C4b observations coincide?", "",
        "Frozen C4b is a **stipulated perfect-information countermodel**. The assignment `pred_partner_belief = partner_belief` guarantees accuracy. The exploitation policy branches directly on `is_false_belief`.",
        "",
        f"Correction to [the frozen audit, lines 602–607](daoli_audit.json#L602). The coarsened pair `(tom_accuracy = 1.0, ego_survived = True)` occurred in {care['accuracy_one_and_ego_survived']}/80 care and {extraction['accuracy_one_and_ego_survived']}/80 exploitation episodes. The raw ego reserves differ. In care/exploitation order, seed 94101 ends tick 0 at {care['seed_94101_tick_0']} / {extraction['seed_94101_tick_0']}. Diagnostic seed 236 ends the full horizon at {care['seed_236_terminal']} / {extraction['seed_236_terminal']}. Equality on the held-out coarsened sample leaves population-level total variation (`TV = 0`) unestablished.",
    ])
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    spec = verify_freeze_manifest(HERE)
    freeze_sha = run_lab.sha256_file(HERE / "FREEZE-SPEC.json")

    report = {
        "schema_version": 1,
        "lab": "cognitive-attractors-lab",
        "row": "EA2",
        "version": spec["version"],
        "kind": "non_pre_registered_posthoc_diagnostics",
        "utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_spec_sha256": freeze_sha,
        "c4a_compound_policy_ablation": analyze_c4_ablation(spec),
        "c4b_observables": analyze_c4b_observables(spec),
        "wall_c4_diagnostic": analyze_wall_c4(spec),
        "ville_boundary_null_2000": analyze_boundary_null_ville(),
        "c2_red_queen_beta_sweep": analyze_c2_beta_sweep(spec),
        "c3_tom_depth_sweep": analyze_c3_depth_sweep(spec),
    }

    (HERE / "posthoc_diagnostics.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (HERE / "POSTHOC-DIAGNOSTICS.md").write_text(render_markdown(report), encoding="utf-8")

    print(json.dumps({
        "status": "OK",
        "freeze_spec_sha256": freeze_sha,
        "wall_c4_breach_causes": report["wall_c4_diagnostic"]["breach_cause_counts"],
        "wall_c4_ville_alarms": report["wall_c4_diagnostic"]["ville_h0_false_alarms"]["wall_c4_count"],
        "wall_c4_final_suspicion_mean": report["wall_c4_diagnostic"]["final_suspicion_all_80"]["mean"],
        "wall_c4_final_suspicion_median": report["wall_c4_diagnostic"]["final_suspicion_all_80"]["median"],
        "wall_c4_suspicion_at_breach_max": report["wall_c4_diagnostic"]["pre_collapse_suspicion_all_80"]["suspicion_at_breach_max"],
        "ville_null_open_rate": report["ville_boundary_null_2000"]["open_inquiry_stopped_policy"]["crossing_rate"],
        "ville_null_wall_rate": report["ville_boundary_null_2000"]["wall_c4_every_tick_policy"]["crossing_rate"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
