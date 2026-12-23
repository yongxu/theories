#!/usr/bin/env python3
"""Single-shot held-out evaluation runner for `signal-channel-emergence-v1`.

Pure Python 3 stdlib only. Zero bare `assert` statements (safe under `python3 -B -O`).
Refuses to run if `FREEZE-SPEC.json` verification fails or if `RESULTS.json` already exists.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Dict, List

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import freeze as freeze_mod  # noqa: E402
import sim_emergence as em  # noqa: E402
import sim_noc_routing as noc  # noqa: E402

RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_JSON_PATH = HERE / "status.json"

STAGE_A_BASE_SEED = 71000
STAGE_B_BASE_SEED = 72000
STAGE_B_REPLICATES = 3
STAGE_B_POP = 32
STAGE_B_GENS = 60
CTRL_SEED_BASE = 72500
PREDICTOR_SEED = 73000
FDM_CAL_SEED = 74001
FDM_EVAL_SEED = 74002


def json_safe(obj: object) -> object:
    if isinstance(obj, float):
        if math.isinf(obj):
            return "inf" if obj > 0 else "-inf"
        if math.isnan(obj):
            return "nan"
        return obj
    if isinstance(obj, dict):
        return {str(k): json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [json_safe(v) for v in obj]
    if hasattr(obj, "__dict__"):
        return json_safe(obj.__dict__)
    return obj


def _mean(vals: List[float]) -> float:
    return sum(vals) / len(vals) if vals else 0.0


def _git_head() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=str(HERE), text=True, stderr=subprocess.DEVNULL
        )
        return out.strip()
    except Exception:
        return "UNKNOWN"


def _git_main() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "main"], cwd=str(HERE), text=True, stderr=subprocess.DEVNULL
        )
        return out.strip()
    except Exception:
        return "UNKNOWN"


def _canonical_wired_genome(cfg: em.RegimeConfig) -> em.OrganismGenome:
    return em.OrganismGenome(
        ligands=((0.5, 0.5),),
        receptors=tuple((0.5, 0.5) for _ in range(cfg.n_cells)),
        broadcasts=(),
        wires=(
            em.WireLink(0, 3, 0, 2.5),
            em.WireLink(1, 4, 0, 2.5),
            em.WireLink(2, 5, 0, 2.5),
        ),
        cell_gain=tuple(2.0 for _ in range(cfg.n_cells)),
        cell_mod_gain=tuple(0.0 for _ in range(cfg.n_cells)),
        cell_bias=tuple(0.0 for _ in range(cfg.n_cells)),
        mod_emit=0.0,
    )


def _canonical_mod_genome(cfg: em.RegimeConfig) -> em.OrganismGenome:
    return em.OrganismGenome(
        ligands=((0.5, 0.5),),
        receptors=tuple((0.5, 0.5) for _ in range(cfg.n_cells)),
        broadcasts=(),
        wires=(
            em.WireLink(0, 3, 0, 2.5),
            em.WireLink(1, 4, 0, 2.5),
            em.WireLink(2, 5, 0, 2.5),
        ),
        cell_gain=tuple(2.0 for _ in range(cfg.n_cells)),
        cell_mod_gain=tuple(-6.0 for _ in range(cfg.n_cells)),
        cell_bias=tuple(0.0 for _ in range(cfg.n_cells)),
        mod_emit=1.2,
    )


def evaluate_stage_a() -> Dict[str, object]:
    xs, ws = em.make_stage_a_cues(dim=1, spread=0.8)
    var = em.max_directional_variance(xs, ws)
    beta_crit = 0.5 / var

    crit_losses = {
        str(eps): em.exact_split_delta_loss(xs, ws, beta_crit, eps, c0=0.0)
        for eps in (0.01, 0.05, 0.1, 0.3)
    }
    beta_hi = 4.0
    small_split_blocked = em.exact_split_delta_loss(xs, ws, beta_hi, 0.02, c0=0.05)
    large_split_profit = em.exact_split_delta_loss(xs, ws, beta_hi, 0.50, c0=0.05)
    h1_pass = (
        all(v > 0.0 for v in crit_losses.values())
        and small_split_blocked > 0.0
        and large_split_profit < 0.0
    )

    c0_saddle = 0.005
    saddle_checks: List[Dict[str, object]] = []
    parents = [
        ("K=1", [((0.0,), (0.0,), 1.0)], 0),
        ("K=2", [((-0.4,), (-0.35,), 0.3), ((0.5,), (0.45,), 0.7)], 1),
        ("K=3", [((-0.6,), (-0.5,), 0.2), ((0.0,), (0.05,), 0.3), ((0.6,), (0.55,), 0.5)], 2),
    ]
    for label, parent, idx in parents:
        dup = em._duplicate_channel(parent, idx, jitter=0.0, rng=random.Random(STAGE_A_BASE_SEED))
        l_p = em.evaluate_stage_a_genome(parent, xs, ws, 3.0, c0_saddle)
        l_d = em.evaluate_stage_a_genome(dup, xs, ws, 3.0, c0_saddle)
        diff = l_d - l_p
        saddle_checks.append({
            "label": label,
            "k_before": len(parent),
            "k_after": len(dup),
            "loss_parent": l_p,
            "loss_dup": l_d,
            "delta_loss": diff,
            "error_vs_c0": abs(diff - c0_saddle),
            "pass": abs(diff - c0_saddle) < 1e-12,
        })
    h2_pass = all(bool(row["pass"]) for row in saddle_checks)

    sweep = em.stage_a_sweep(
        n_e_values=(16, 60, 180),
        c0_values=(0.005, 0.03, 0.08),
        beta=4.0,
        cue_spread=0.8,
        n_generations=140,
        n_replicates=5,
        s_scale=2.0,
        include_shuffled_null=True,
        base_seed=STAGE_A_BASE_SEED,
    )
    rows = sweep["sweep"]
    null_rows = sweep["shuffled_null"]
    by_key = {(r["n_e"], r["c0"]): r for r in rows}
    all_null_zero = all(float(nr["emergence_rate"]) == 0.0 for nr in null_rows)
    h3_row = by_key[(180, 0.005)]
    h3_pass = float(h3_row["delta_emergence_vs_null"]) > 0.0 and all_null_zero

    r_16_lo = float(by_key[(16, 0.005)]["emergence_rate"])
    r_180_lo = float(by_key[(180, 0.005)]["emergence_rate"])
    unprof_rows = [r for r in rows if not bool(r["deterministically_profitable"])]
    unprof_all_zero = all(float(r["emergence_rate"]) == 0.0 for r in unprof_rows)
    h4_pass = (r_180_lo > r_16_lo) and unprof_all_zero

    return {
        "analytic": {
            "max_var": var,
            "beta_crit": beta_crit,
            "two_beta_crit_var": 2.0 * beta_crit * var,
            "crit_delta_losses_c0_0": crit_losses,
            "beta_hi": beta_hi,
            "small_split_eps_0_02_c0_0_05": small_split_blocked,
            "large_split_eps_0_50_c0_0_05": large_split_profit,
            "neutral_saddles": saddle_checks,
        },
        "sweep": sweep,
        "hypotheses": {
            "SA-H1": {"passed": h1_pass, "desc": "2*beta*Var==1 boundary & c0 valley barrier"},
            "SA-H2": {"passed": h2_pass, "desc": "Exact neutral duplication saddle for K=1,2,3 (jitter=0)"},
            "SA-H3": {
                "passed": h3_pass,
                "desc": "delta_emergence_vs_null > 0 at (180, 0.005) and all 9 shuffled_null rates == 0",
                "delta_180_0005": h3_row["delta_emergence_vs_null"],
                "all_null_zero": all_null_zero,
            },
            "SA-H4": {
                "passed": h4_pass,
                "desc": "Reachability separation at c0=0.005 (Ne=180 > Ne=16) and 0 emergence on unprofitable cells",
                "rate_16_0005": r_16_lo,
                "rate_180_0005": r_180_lo,
                "unprofitable_cells_all_zero": unprof_all_zero,
                "unprofitable_count": len(unprof_rows),
            },
        },
    }


def evaluate_stage_b() -> Dict[str, object]:
    regimes = em.default_regimes()

    # SB-H1: bias_only silent chance across all 7 regimes
    bias_only_results: Dict[str, Dict[str, float]] = {}
    h1_pass = True
    for name, cfg in regimes.items():
        silent = em.OrganismGenome(
            ligands=((0.5, 0.5),),
            receptors=tuple((0.5, 0.5) for _ in range(cfg.n_cells)),
            broadcasts=(),
            wires=(),
            cell_gain=tuple(0.0 for _ in range(cfg.n_cells)),
            cell_mod_gain=tuple(0.0 for _ in range(cfg.n_cells)),
            cell_bias=tuple(1.5 if i % 2 == 0 else -1.5 for i in range(cfg.n_cells)),
            mod_emit=0.0,
        )
        ev = em.evaluate_organism(silent, cfg, rng_seed=CTRL_SEED_BASE)
        ok = abs(ev["task_score"] - 0.5) < 1e-6 and ev["hit_rate"] == 0.0
        if not ok:
            h1_pass = False
        bias_only_results[name] = {"task_score": ev["task_score"], "hit_rate": ev["hit_rate"], "pass": 1.0 if ok else 0.0}

    # SB-H2: hidden-context invariance & physical modulator delay
    ns_cfg = regimes["nonstationary_motile"]
    mod_ref = _canonical_mod_genome(ns_cfg)
    t_a = [em.TaskEvent(src=0, dst=3, cue=1.0, target=1.0, env_mod_cue=0.0, hidden_label=0)]
    t_b = [em.TaskEvent(src=0, dst=3, cue=1.0, target=1.0, env_mod_cue=0.0, hidden_label=99)]
    ev_a = em.evaluate_organism(mod_ref, ns_cfg, tasks_override=t_a)
    ev_b = em.evaluate_organism(mod_ref, ns_cfg, tasks_override=t_b)
    ctx_invariance = ev_a == ev_b

    t_ctx = [em.TaskEvent(src=0, dst=3, cue=1.0, target=-1.0, env_mod_cue=1.0)]
    slow_mod_cfg = em.RegimeConfig(**{**ns_cfg.__dict__, "mod_deadline": 0.01})
    ev_fast_mod = em.evaluate_organism(mod_ref, ns_cfg, tasks_override=t_ctx)
    ev_slow_mod = em.evaluate_organism(mod_ref, slow_mod_cfg, tasks_override=t_ctx)
    mod_delay_ok = ev_fast_mod["task_score"] > 0.8 and ev_slow_mod["task_score"] < 0.2
    h2_pass = ctx_invariance and mod_delay_ok

    # Evolve all 7 dimensionless ecological regimes (3 held-out replicates each)
    regime_summaries: Dict[str, Dict[str, object]] = {}
    for i, (name, cfg) in enumerate(regimes.items()):
        reps: List[Dict[str, object]] = []
        for r in range(STAGE_B_REPLICATES):
            seed = STAGE_B_BASE_SEED + i * 101 + r * 1009
            res = em.evolve_stage_b(cfg, pop_size=STAGE_B_POP, n_generations=STAGE_B_GENS, seed=seed)
            reps.append({
                "seed": seed,
                "post_hoc_label": res["post_hoc_label"],
                "n_ligands": res["n_ligands"],
                "n_wires": res["n_wires"],
                "n_broadcasts": res["n_broadcasts"],
                "mod_emit": res["mod_emit"],
                "final_pop_mean_fitness": res["final_pop_mean_fitness"],
                "final_pop_mean_task_score": res["final_pop_mean_task_score"],
                "best_metrics": res["best_metrics"],
            })
        regime_summaries[name] = {
            "ratios": cfg.dimensionless_ratios(),
            "replicates": reps,
            "mean_n_wires": _mean([float(x["n_wires"]) for x in reps]),
            "mean_n_broadcasts": _mean([float(x["n_broadcasts"]) for x in reps]),
            "mean_n_ligands": _mean([float(x["n_ligands"]) for x in reps]),
            "mean_mod_emit": _mean([float(x["mod_emit"]) for x in reps]),
            "mean_task_score": _mean([float(x["best_metrics"]["task_score"]) for x in reps]),
            "mean_hit_rate": _mean([float(x["best_metrics"]["hit_rate"]) for x in reps]),
            "mean_fitness": _mean([float(x["best_metrics"]["fitness"]) for x in reps]),
            "mean_final_pop_fitness": _mean([float(x["final_pop_mean_fitness"]) for x in reps]),
            "mean_e_total": _mean([float(x["best_metrics"]["e_total"]) for x in reps]),
            "mean_starved": _mean([float(x["best_metrics"]["starved"]) for x in reps]),
            "labels": [str(x["post_hoc_label"]) for x in reps],
        }

    ani_sum = regime_summaries["large_motile_animal"]
    starv_sum = regime_summaries["starvation_crash"]
    plant_sum = regime_summaries["large_sessile_plant"]
    micro_sum = regime_summaries["unicellular_micro"]
    h3_checks = {
        "animal_wires_ge_1": float(ani_sum["mean_n_wires"]) >= 1.0,
        "animal_score_gt_0_65": float(ani_sum["mean_task_score"]) > 0.65,
        "starvation_fewer_wires_than_animal": float(starv_sum["mean_n_wires"]) < float(ani_sum["mean_n_wires"]),
        "plant_broadcasts_ge_wires": float(plant_sum["mean_n_broadcasts"]) >= float(plant_sum["mean_n_wires"]),
        "micro_zero_wires": float(micro_sum["mean_n_wires"]) == 0.0,
    }
    h3_pass = all(h3_checks.values())

    # SB-H4: All 11 mandatory controls
    ani_cfg = regimes["large_motile_animal"]
    plant_cfg = regimes["large_sessile_plant"]
    wired_ref = _canonical_wired_genome(ani_cfg)

    c_no_comm = em.control_no_comm(wired_ref, ani_cfg, seed=CTRL_SEED_BASE + 1)
    c_const_bc = em.control_constant_broadcast(ani_cfg, dose=1.0, seed=CTRL_SEED_BASE + 2)
    c_fixed_dec = em.control_fixed_decoder(ani_cfg, pop_size=STAGE_B_POP, n_generations=STAGE_B_GENS, seed=CTRL_SEED_BASE + 3)
    c_rand_time = em.control_randomized_timing(wired_ref, ani_cfg, n_samples=16, seed=CTRL_SEED_BASE + 4)
    c_rewired = em.control_rewired_axons(wired_ref, ani_cfg, seed=CTRL_SEED_BASE + 5)
    c_eq_energy = em.control_equal_energy_broadcast(wired_ref, ani_cfg, seed=CTRL_SEED_BASE + 6)
    c_shuffled = em.control_shuffled_fitness(ani_cfg, pop_size=STAGE_B_POP, n_generations=STAGE_B_GENS, seed=CTRL_SEED_BASE + 7)
    c_uniform_evo = em.control_uniform_demand(ani_cfg, pop_size=STAGE_B_POP, n_generations=STAGE_B_GENS, seed=CTRL_SEED_BASE + 8)
    uni_bc_probe = em.OrganismGenome(
        ligands=((0.5, 0.5),),
        receptors=tuple((0.5, 0.5) for _ in range(plant_cfg.n_cells)),
        broadcasts=(em.BroadcastLink(0, 0, 1.5),),
        wires=(),
        cell_gain=tuple(2.0 for _ in range(plant_cfg.n_cells)),
        cell_mod_gain=tuple(0.0 for _ in range(plant_cfg.n_cells)),
        cell_bias=tuple(0.0 for _ in range(plant_cfg.n_cells)),
        mod_emit=0.0,
    )
    uni_probe_eval = em.evaluate_organism(uni_bc_probe, plant_cfg, rng_seed=CTRL_SEED_BASE + 9)
    c_slow_act = em.control_slow_actuator(ani_cfg, pop_size=STAGE_B_POP, n_generations=STAGE_B_GENS, seed=CTRL_SEED_BASE + 10)
    c_runaway = em.control_runaway_excitation(wired_ref, ani_cfg, gain_multiplier=8.0, seed=CTRL_SEED_BASE + 11)
    c_mod_cap = em.control_modulator_capture(mod_ref, ns_cfg, spoof_strength=1.0, seed=CTRL_SEED_BASE + 12)

    ctrl_checks = {
        "control_no_comm": float(c_no_comm["task_score_drop"]) > 0.25,
        "control_constant_broadcast": abs(float(c_const_bc["constant_broadcast"]["task_score"]) - 0.5) < 1e-6,
        "control_fixed_decoder": float(c_fixed_dec["best_metrics"]["fitness"]) < float(ani_sum["mean_fitness"]),
        "control_randomized_timing": (
            float(c_rand_time["task_score_drop"]) > 0.15
            and float(c_rand_time["mean_jittered_hit_rate"]) < float(c_rand_time["original"]["hit_rate"])
        ),
        "control_rewired_axons": bool(c_rewired["endpoints_changed"]) and float(c_rewired["task_score_drop"]) > 0.30,
        "control_equal_energy_broadcast": (
            abs(float(c_eq_energy["budget_residual"])) < 1e-9
            and float(c_eq_energy["original"]["task_score"]) > float(c_eq_energy["equal_energy_broadcast"]["task_score"])
        ),
        "control_shuffled_fitness": float(c_shuffled["final_pop_mean_fitness"]) < float(ani_sum["mean_final_pop_fitness"]),
        "control_uniform_demand": float(uni_probe_eval["crosstalk_load"]) == 0.0,
        "control_slow_actuator": (
            float(c_slow_act["best_metrics"]["hit_rate"]) == 0.0
            and abs(float(c_slow_act["best_metrics"]["task_score"]) - 0.5) < 0.05
        ),
        "control_runaway_excitation": (
            float(c_runaway["energy_spike"]) > 5.0
            and float(c_runaway["fitness_drop"]) > 0.40
        ),
        "control_modulator_capture": float(c_mod_cap["task_score_drop"]) > 0.25,
    }
    h4_pass = all(ctrl_checks.values())

    # Strip raw genome dataclasses for compact clean JSON while keeping all metrics
    def _strip_evo(res: Dict[str, object]) -> Dict[str, object]:
        return {k: v for k, v in res.items() if k != "best_genome"}

    return {
        "bias_only": bias_only_results,
        "hidden_context_invariance": {
            "exact_equal": ctx_invariance,
            "fast_mod_task_score": ev_fast_mod["task_score"],
            "slow_mod_task_score": ev_slow_mod["task_score"],
            "mod_delay_ok": mod_delay_ok,
        },
        "regimes": regime_summaries,
        "controls": {
            "control_no_comm": c_no_comm,
            "control_constant_broadcast": c_const_bc,
            "control_fixed_decoder": _strip_evo(c_fixed_dec),
            "control_randomized_timing": c_rand_time,
            "control_rewired_axons": c_rewired,
            "control_equal_energy_broadcast": c_eq_energy,
            "control_shuffled_fitness": _strip_evo(c_shuffled),
            "control_uniform_demand": {
                "evolved": _strip_evo(c_uniform_evo),
                "uniform_broadcast_probe": uni_probe_eval,
            },
            "control_slow_actuator": _strip_evo(c_slow_act),
            "control_runaway_excitation": c_runaway,
            "control_modulator_capture": c_mod_cap,
            "checks": ctrl_checks,
        },
        "hypotheses": {
            "SB-H1": {"passed": h1_pass, "desc": "bias_only silent genome scores exact 0.50 (hit_rate 0) across all 7 regimes"},
            "SB-H2": {"passed": h2_pass, "desc": "hidden_label invariance & physical modulator diffusion delay"},
            "SB-H3": {"passed": h3_pass, "desc": "Endogenous ecological separation across regimes", "checks": h3_checks},
            "SB-H4": {"passed": h4_pass, "desc": "All 11 controls pass falsifier criteria", "checks": ctrl_checks},
        },
    }


def evaluate_noc() -> Dict[str, object]:
    regs = noc.reversal_regimes()
    all_results: Dict[str, Dict[str, Dict[str, object]]] = {}
    winners: Dict[str, str] = {}
    ledger_ok = True
    metrics_split_ok = True

    for rname, (sub, msgs) in regs.items():
        res = noc.run_all_arms(sub, msgs)
        all_results[rname] = res
        winners[rname] = noc.pick_winner(res)
        for arm, row in res.items():
            if "transport_metrics" not in row or "delivery_metrics" not in row:
                metrics_split_ok = False
            parts = (
                float(row["e_wire"])
                + float(row["e_tap"])
                + float(row["e_router"])
                + float(row["e_serdes"])
                + float(row["e_filter"])
                + float(row["e_static"])
            )
            tot = float(row["e_total"])
            if abs(parts - tot) > max(1e-24, 1e-12 * abs(tot)):
                ledger_ok = False
            if math.isfinite(sub.e_budget) and tot > sub.e_budget + 1e-20:
                ledger_ok = False

    r1 = all_results["small_n_short_wire"]
    r2 = all_results["global_broadcast"]
    r3 = all_results["sparse_starvation"]
    r4 = all_results["mesh_wins_high_load"]
    s5, w5 = regs["high_rent_congestion"]
    r5_tight = all_results["high_rent_congestion"]["noc_mesh"]
    r5_free = noc.run_noc_mesh(noc.SubstrateConfig(**{**s5.__dict__, "v_max": math.inf}), w5)
    r6 = all_results["cheating_physics_null"]
    r7 = all_results["nonstationary_reconfig"]

    nc_h1_checks = {
        "small_n_short_wire": (
            float(r1["bus"]["mean_latency"]) < float(r1["noc_mesh"]["mean_latency"])
            and float(r1["bus"]["on_time_bits_per_joule"]) > float(r1["noc_mesh"]["on_time_bits_per_joule"])
        ),
        "global_broadcast": (
            float(r2["bus"]["on_time_bits_per_joule"]) > 5.0 * float(r2["noc_mesh"]["on_time_bits_per_joule"])
            and float(r2["bus"]["deadline_hit_rate"]) >= float(r2["fdm"]["deadline_hit_rate"])
        ),
        "sparse_starvation": (
            float(r3["tdm"]["on_time_bits_per_joule"]) > float(r3["noc_mesh"]["on_time_bits_per_joule"])
            and float(r3["tdm"]["on_time_bits_per_joule"]) > float(r3["fdm"]["on_time_bits_per_joule"])
        ),
        "mesh_wins_high_load": (
            float(r4["noc_mesh"]["deadline_hit_rate"]) > float(r4["bus"]["deadline_hit_rate"])
            and float(r4["noc_mesh"]["deadline_hit_rate"]) > float(r4["tdm"]["deadline_hit_rate"])
            and float(r4["noc_mesh"]["on_time_bits_per_joule"]) > float(r4["fdm"]["on_time_bits_per_joule"])
        ),
        "high_rent_congestion": (
            float(r5_tight["inflation_factor"]) > 1.5
            and float(r5_tight["deadline_hit_rate"]) < float(r5_free["deadline_hit_rate"])
        ),
        "cheating_physics_null": all(
            float(row["e_static"]) == 0.0
            and float(row["e_tap"]) == 0.0
            and float(row["inflation_factor"]) == 1.0
            for row in r6.values()
        ),
        "nonstationary_reconfig": (
            float(r7["noc_ctrl"]["reconfig_latency"]) < float(r7["noc_mesh"]["reconfig_latency"])
            and float(r7["noc_ctrl"]["reconfig_energy"]) < float(r7["noc_mesh"]["reconfig_energy"])
        ),
    }
    h1_pass = all(nc_h1_checks.values())

    # Dark-silicon unaffordable single-message admission probe
    tight_sub = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=5.0e-3, e_budget=1.0e-13, p_static_scale=0.0)
    one_msg = [noc.Message(0, 0, (7,), 64, 0.0, 1.0e-6)]
    ds_probe: Dict[str, Dict[str, object]] = {}
    ds_ok = True
    for arm, fn in (("bus", noc.run_bus), ("tdm", noc.run_tdm), ("noc_mesh", noc.run_noc_mesh)):
        res = fn(tight_sub, one_msg)
        ok = (
            int(res["on_time_bits"]) == 0
            and float(res["throttled_dark_silicon_frac"]) == 1.0
            and float(res["e_total"]) <= tight_sub.e_budget + 1e-24
        )
        if not ok:
            ds_ok = False
        ds_probe[arm] = {
            "on_time_bits": res["on_time_bits"],
            "throttled_dark_silicon_frac": res["throttled_dark_silicon_frac"],
            "e_total": res["e_total"],
            "pass": ok,
        }
    h2_pass = ledger_ok and metrics_split_ok and ds_ok

    # NC-H3: Strict < CutAt boundary & TDM non-overlap
    sub_b = noc.SubstrateConfig(n_nodes=16, dim=2, box_side=4.0e-3)
    base_res = noc.run_bus(sub_b, [noc.Message(0, 0, (1,), 64, 0.0, 1.0)])
    t_arr = float(base_res["mean_latency"])
    eps = 1.0e-14
    bits_hi = int(noc.run_bus(sub_b, [noc.Message(0, 0, (1,), 64, 0.0, t_arr + eps)])["on_time_bits"])
    bits_eq = int(noc.run_bus(sub_b, [noc.Message(0, 0, (1,), 64, 0.0, t_arr)])["on_time_bits"])
    bits_lo = int(noc.run_bus(sub_b, [noc.Message(0, 0, (1,), 64, 0.0, t_arr - eps)])["on_time_bits"])
    cutat_ok = (bits_hi == 64 and bits_eq == 0 and bits_lo == 0)

    sub_t = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=1.0e-3, serial_bw_bps=1.0e10)
    m0 = noc.Message(0, 0, (1,), 64, 0.0, 1.0e-6)
    m1 = noc.Message(1, 2, (3,), 64, 0.0, 1.0e-6)
    r_single = noc.run_tdm(sub_t, [m0])
    r_pair = noc.run_tdm(sub_t, [m0, m1])
    slot_dur = (64 + 3) / 1.0e10
    tdm_nonoverlap_ok = float(r_pair["mean_latency"]) >= float(r_single["mean_latency"]) + 0.5 * slot_dur - 1e-15
    h3_pass = cutat_ok and tdm_nonoverlap_ok

    # NC-H4: Held-out FDM k_ch calibration & interior optimum
    fdm_sub = noc.SubstrateConfig(
        n_nodes=16,
        dim=2,
        box_side=2.0e-3,
        p_ch_static=5.0e-5,
        p_tx=5.0e-3,
        w_ch=1.0e9,
        eps_xtalk=0.02,
        t_epoch=1.0e-6,
    )
    cal_msgs = noc.generate_workload(fdm_sub, pattern="uniform", n_messages=32, msg_bits=64, deadline=1.5e-8, epoch_span=2.0e-8, seed=FDM_CAL_SEED)
    eval_msgs = noc.generate_workload(fdm_sub, pattern="uniform", n_messages=32, msg_bits=64, deadline=1.5e-8, epoch_span=2.0e-8, seed=FDM_EVAL_SEED)
    fdm_cal = noc.run_fdm(fdm_sub, eval_msgs, calibration_messages=cal_msgs)
    k_opt = int(fdm_cal["optimal_k_ch"])
    h4_pass = (fdm_cal["fdm_k_source"] == "calibrated_held_out") and (1 < k_opt < 16)

    # NC-H5: Exploratory factorial winner predictor comparison
    pred = noc.compare_winner_predictors(seed=PREDICTOR_SEED)
    h5_pass = (
        int(pred["n_samples"]) == 18
        and float(pred["acc_joint_entropy_deadline"]) > float(pred["acc_majority_baseline"])
        and float(pred["acc_joint_entropy_deadline"]) >= float(pred["acc_node_count_only"])
    )

    return {
        "reversal_regimes": all_results,
        "reversal_winners": winners,
        "high_rent_free_baseline": r5_free,
        "dark_silicon_probe": ds_probe,
        "cutat_boundary_probe": {"t_arr": t_arr, "eps": eps, "bits_hi": bits_hi, "bits_eq": bits_eq, "bits_lo": bits_lo},
        "tdm_nonoverlap_probe": {
            "single_mean_latency": r_single["mean_latency"],
            "pair_mean_latency": r_pair["mean_latency"],
            "slot_dur": slot_dur,
            "pass": tdm_nonoverlap_ok,
        },
        "fdm_held_out_calibration": fdm_cal,
        "winner_predictors": pred,
        "hypotheses": {
            "NC-H1": {"passed": h1_pass, "desc": "All 7 reversal regimes incl. mesh_wins_high_load & global_broadcast", "checks": nc_h1_checks},
            "NC-H2": {
                "passed": h2_pass,
                "desc": "Exact energy ledger conservation, transport_metrics/delivery_metrics split, dark-silicon admission",
                "ledger_ok": ledger_ok,
                "metrics_split_ok": metrics_split_ok,
                "dark_silicon_ok": ds_ok,
            },
            "NC-H3": {"passed": h3_pass, "desc": "Strict < CutAt boundary & TDM non-overlap", "cutat_ok": cutat_ok, "tdm_nonoverlap_ok": tdm_nonoverlap_ok},
            "NC-H4": {"passed": h4_pass, "desc": "Held-out FDM k_ch calibration yields interior optimum 1 < K* < 16", "optimal_k_ch": k_opt},
            "NC-H5": {
                "passed": h5_pass,
                "desc": "Joint (entropy, deadline) LOO > majority baseline & >= node_count_only",
                "acc_majority": pred["acc_majority_baseline"],
                "acc_node_count_only": pred["acc_node_count_only"],
                "acc_joint_entropy_deadline": pred["acc_joint_entropy_deadline"],
            },
        },
    }


def render_markdown(results: Dict[str, object]) -> str:
    lines: List[str] = []
    lines.append("# Single-Shot Held-Out Results: `signal-channel-emergence-v1`")
    lines.append("")
    lines.append("- **Provenance**: `author-built-synthetic`")
    lines.append("- **Epistemic boundaries**: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`)")
    lines.append(f"- **Freeze commit**: `{results['freeze_commit']}`")
    lines.append(f"- **Freeze spec SHA-256**: `{results['freeze_spec_sha256']}`")
    lines.append(f"- **External empirical validation**: `false`")
    lines.append(f"- **Elapsed**: `{results['elapsed_seconds']:.2f}s`")
    lines.append(f"- **Hypotheses passed**: **{results['hypotheses_passed']} / {results['hypotheses_total']}**")
    lines.append("")
    lines.append("## Hypothesis Verdict Summary (Verbatim)")
    lines.append("")
    lines.append("| ID | Verdict | Description |")
    lines.append("| --- | --- | --- |")
    for section in ("stage_a", "stage_b", "noc_routing"):
        hyps = results[section]["hypotheses"]
        for hid, info in hyps.items():
            verdict = "PASS" if info["passed"] else "DEFEAT"
            lines.append(f"| `{hid}` | **{verdict}** | {info['desc']} |")

    lines.append("")
    lines.append("## Stage A — Profit vs. Reachability (`base_seed=71000`)")
    lines.append("")
    lines.append("| `N_e` | `c0` | `N_e*s*c0` | Det. Profitable | Sel. Rate | Null Rate | `delta_vs_null` | Mean Loss |")
    lines.append("| ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |")
    sw_rows = results["stage_a"]["sweep"]["sweep"]
    nl_rows = results["stage_a"]["sweep"]["shuffled_null"]
    for sr, nr in zip(sw_rows, nl_rows):
        lines.append(
            f"| {sr['n_e']} | {sr['c0']:.3f} | {sr['ne_s_c0']:.2f} | "
            f"{'yes' if sr['deterministically_profitable'] else 'no'} | "
            f"{sr['emergence_rate']:.2f} | {nr['emergence_rate']:.2f} | "
            f"{sr['delta_emergence_vs_null']:+.2f} | {sr['mean_loss']:.4f} |"
        )

    lines.append("")
    lines.append("## Stage B — 7 Ecological Regimes (mean of 3 held-out replicates, `base_seed=72000`)")
    lines.append("")
    lines.append("| Regime | Mean Wires | Mean BCs | Mean Ligands | Mean Mod | Task Score | Hit Rate | Starved | Post-Hoc Labels |")
    lines.append("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |")
    for rname, rs in results["stage_b"]["regimes"].items():
        labels = ", ".join(rs["labels"])
        lines.append(
            f"| `{rname}` | {rs['mean_n_wires']:.2f} | {rs['mean_n_broadcasts']:.2f} | "
            f"{rs['mean_n_ligands']:.2f} | {rs['mean_mod_emit']:.2f} | "
            f"{rs['mean_task_score']:.3f} | {rs['mean_hit_rate']:.3f} | "
            f"{rs['mean_starved']:.2f} | `{labels}` |"
        )

    lines.append("")
    lines.append("### Stage B — 11 Mandatory Controls (`SB-H4`)")
    lines.append("")
    lines.append("| Control | Verdict |")
    lines.append("| --- | --- |")
    for cname, passed in results["stage_b"]["controls"]["checks"].items():
        lines.append(f"| `{cname}` | **{'PASS' if passed else 'DEFEAT'}** |")

    lines.append("")
    lines.append("## NoC Routing — 7 Reversal Regimes (5 Arms)")
    lines.append("")
    lines.append("| Regime | Winner (`pick_winner`) | `NC-H1` Sub-Check |")
    lines.append("| --- | --- | --- |")
    for rname, winner in results["noc_routing"]["reversal_winners"].items():
        ok = results["noc_routing"]["hypotheses"]["NC-H1"]["checks"][rname]
        lines.append(f"| `{rname}` | `{winner}` | **{'PASS' if ok else 'DEFEAT'}** |")

    lines.append("")
    lines.append("### NoC — Held-Out FDM Calibration & Factorial Predictor Check")
    lines.append("")
    fdm = results["noc_routing"]["fdm_held_out_calibration"]
    pred = results["noc_routing"]["winner_predictors"]
    lines.append(f"- **Held-out FDM `k_ch`**: `{fdm['optimal_k_ch']}` (`fdm_k_source={fdm['fdm_k_source']}`, hits `{fdm['deadline_hit_rate']:.3f}`, bpj `{fdm['on_time_bits_per_joule']:.3e}`)")
    lines.append(f"- **Winner predictors (`seed=73000`, `n=18`)**: majority `{pred['acc_majority_baseline']:.3f}`, node-count-only `{pred['acc_node_count_only']:.3f}`, joint `(entropy, deadline)` `{pred['acc_joint_entropy_deadline']:.3f}`")
    lines.append("- **Note on `transport_metrics` vs `delivery_metrics`**: P1-12 intentionally renamed `functional_metrics` → `delivery_metrics` because on-time bits measure delivery, not downstream receiver decisions.")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    rc = freeze_mod.verify_manifest()
    if rc != 0:
        print("ABORT: FREEZE-SPEC.json verification failed.", file=sys.stderr)
        return rc
    if RESULTS_JSON_PATH.exists():
        print(f"ABORT: refusing to overwrite existing {RESULTS_JSON_PATH}", file=sys.stderr)
        return 3

    spec_sha = freeze_mod.sha256_file(freeze_mod.FREEZE_FILE)
    freeze_commit = _git_head()
    base_commit = _git_main()
    t0 = time.monotonic()

    sa = evaluate_stage_a()
    sb = evaluate_stage_b()
    nc = evaluate_noc()
    elapsed = time.monotonic() - t0

    all_hyps: List[bool] = []
    for sec in (sa, sb, nc):
        for info in sec["hypotheses"].values():
            all_hyps.append(bool(info["passed"]))
    n_passed = sum(1 for x in all_hyps if x)
    n_total = len(all_hyps)

    results: Dict[str, object] = {
        "schema_version": 1,
        "suite": "signal-channel-emergence-v1",
        "status": "COMPLETED_SINGLE_SHOT",
        "provenance": "author-built-synthetic",
        "external_empirical_validation": False,
        "post_hoc_tuning": False,
        "epistemic_boundaries": [
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        ],
        "base_commit": base_commit,
        "freeze_commit": freeze_commit,
        "freeze_spec_sha256": spec_sha,
        "elapsed_seconds": elapsed,
        "hypotheses_passed": n_passed,
        "hypotheses_total": n_total,
        "all_passed": (n_passed == n_total),
        "stage_a": sa,
        "stage_b": sb,
        "noc_routing": nc,
    }

    safe_results = json_safe(results)
    RESULTS_JSON_PATH.write_text(json.dumps(safe_results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_markdown(safe_results), encoding="utf-8")

    status = {
        "suite": "signal-channel-emergence-v1",
        "status": "COMPLETED_SINGLE_SHOT",
        "provenance": "author-built-synthetic",
        "branch": "feat/signal-channel-emergence-1223",
        "base_commit": base_commit,
        "freeze_commit": freeze_commit,
        "freeze_spec_sha256": spec_sha,
        "hypotheses_passed": n_passed,
        "hypotheses_total": n_total,
        "all_passed": (n_passed == n_total),
        "post_hoc_tuning": False,
        "epistemic_boundaries": [
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        ],
        "external_empirical_validation": False,
    }
    STATUS_JSON_PATH.write_text(json.dumps(status, indent=2) + "\n", encoding="utf-8")

    print(f"DONE single-shot: {n_passed}/{n_total} passed in {elapsed:.2f}s (freeze={freeze_commit[:10]})")
    for sec_name, sec in (("stage_a", sa), ("stage_b", sb), ("noc_routing", nc)):
        for hid, info in sec["hypotheses"].items():
            print(f"  {sec_name}.{hid}: {'PASS' if info['passed'] else 'DEFEAT'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
