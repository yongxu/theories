"""Quantitative experiments for the non-tautological sheaf cancer lab.

Runs four multi-seed experiments and persists all summary statistics and
raw arrays needed for publication figures into results/metrics_summary.json
and results/fig_data.npz.
"""

from __future__ import annotations

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "1")

import json
import time
from pathlib import Path
from typing import Any, Dict, List
import numpy as np

from sheaf_cancer_sim import (
    SimConfig,
    assemble_sheaf_laplacian,
    build_so2_gauge_sheaf,
    build_topology,
    run_covariant_gradient_flow,
    run_simulation,
    sheaf_spectral_metrics,
)


ROOT_DIR = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT_DIR / "results"


def ci95(arr: np.ndarray) -> float:
    """95% confidence half-width (1.96 * SEM)."""
    n = len(arr)
    if n <= 1:
        return 0.0
    return float(1.96 * np.std(arr, ddof=1) / np.sqrt(n))


def summarize_runs(runs: List[Dict[str, Any]], keys: List[str]) -> Dict[str, Dict[str, float]]:
    """Compute mean, std, and 95% CI across seeds for requested scalar metrics."""
    summary: Dict[str, Dict[str, float]] = {}
    for k in keys:
        vals = np.array([float(r[k]) for r in runs], dtype=np.float64)
        summary[k] = {
            "mean": float(np.mean(vals)),
            "std": float(np.std(vals, ddof=1)) if len(vals) > 1 else 0.0,
            "ci95": ci95(vals),
        }
    return summary


def run_exp1_phase_diagram(n_seeds: int = 4) -> Dict[str, Any]:
    """2D phase scan of coupling conductance g vs surveillance sensitivity p (nu > 0)."""
    g_vals = np.geomspace(0.06, 3.6, 10)
    p_vals = np.linspace(0.05, 0.90, 10)

    ng, np_len = len(g_vals), len(p_vals)
    surv_grid = np.zeros((ng, np_len))
    track_grid = np.zeros((ng, np_len))
    rogue_grid = np.zeros((ng, np_len))
    sen_grid = np.zeros((ng, np_len))

    for ig, g_val in enumerate(g_vals):
        for ip, p_val in enumerate(p_vals):
            runs = [
                run_simulation(
                    SimConfig(
                        n_steps=150,
                        g_base=float(g_val),
                        p_inspect=float(p_val),
                        init_type1=2,
                        mut_rate_type1=0.002,
                        seed=1000 + ig * 100 + ip * 10 + s,
                    ),
                    record_history=False,
                )
                for s in range(n_seeds)
            ]
            surv_grid[ig, ip] = np.mean([r["survived"] for r in runs])
            track_grid[ig, ip] = np.mean([r["final_tracking_acc"] for r in runs])
            rogue_grid[ig, ip] = np.mean([r["final_rogue_frac"] for r in runs])
            sen_grid[ig, ip] = np.mean([r["final_senescent_frac"] for r in runs])

    # Identify emergent regime fractions
    viable_mask = surv_grid >= 0.75
    cancer_mask = (~viable_mask) & (rogue_grid >= 0.30)
    sclerotic_mask = (~viable_mask) & (~cancer_mask)

    best_idx = np.unravel_index(int(np.argmax(surv_grid * track_grid)), surv_grid.shape)
    return {
        "g_vals": g_vals.tolist(),
        "p_vals": p_vals.tolist(),
        "n_seeds": n_seeds,
        "survival_grid": surv_grid.tolist(),
        "tracking_grid": track_grid.tolist(),
        "rogue_grid": rogue_grid.tolist(),
        "senescent_grid": sen_grid.tolist(),
        "viable_fraction_of_grid": float(np.mean(viable_mask)),
        "cancer_fraction_of_grid": float(np.mean(cancer_mask)),
        "sclerotic_fraction_of_grid": float(np.mean(sclerotic_mask)),
        "peak_corridor_point": {
            "g": float(g_vals[best_idx[0]]),
            "p": float(p_vals[best_idx[1]]),
            "survival": float(surv_grid[best_idx]),
            "tracking_acc": float(track_grid[best_idx]),
        },
    }


def run_exp2_early_warning(n_seeds: int = 16) -> Dict[str, Any]:
    """Time-series early warning lead time from lambda_2(L_F) and gluing defect E_F."""
    n_steps = 180
    lam2_t1 = np.zeros((n_seeds, n_steps))
    ef_t1 = np.zeros((n_seeds, n_steps))
    rogue_t1 = np.zeros((n_seeds, n_steps))
    r_t1 = np.zeros((n_seeds, n_steps))

    lead_lam2: List[int] = []
    lead_ef: List[int] = []
    t_warn_lam2_list: List[int] = []
    t_warn_ef_list: List[int] = []
    t_takeover_list: List[int] = []
    t_collapse_list: List[int] = []

    for s in range(n_seeds):
        res = run_simulation(
            SimConfig(
                n_steps=n_steps,
                g_base=0.85,
                p_inspect=0.10,
                init_type1=1,
                mut_rate_type1=0.002,
                seed_step=18,
                seed=2000 + s,
            ),
            record_history=True,
        )
        h = res["history"]
        lam2_t1[s] = h["lambda2"]
        ef_t1[s] = h["gluing_energy"]
        rogue_t1[s] = h["rogue_frac"]
        r_t1[s] = h["R"]

        # Baseline before seeding (t in 5..17)
        lam0 = float(np.mean(h["lambda2"][5:17]))
        ef_base = float(np.mean(h["gluing_energy"][5:17]))
        ef_std = float(np.std(h["gluing_energy"][5:17]))

        # Warning thresholds:
        # 1) Algebraic connectivity drops >= 20% below pre-seed baseline
        warn_lam_idx = np.where((np.arange(n_steps) >= 18) & (h["lambda2"] <= 0.80 * lam0))[0]
        # 2) Gluing energy spikes >= baseline + max(0.35, 3*std)
        warn_ef_idx = np.where((np.arange(n_steps) >= 18) & (h["gluing_energy"] >= ef_base + max(0.35, 3.0 * ef_std)))[0]
        # Macro takeover: rogue_frac >= 0.35
        take_idx = np.where(h["rogue_frac"] >= 0.35)[0]
        coll_idx = np.where(h["R"] <= 0.02)[0]

        if len(take_idx) > 0:
            t_take = int(take_idx[0])
            t_takeover_list.append(t_take)
            if len(warn_lam_idx) > 0:
                tw_l = int(warn_lam_idx[0])
                t_warn_lam2_list.append(tw_l)
                lead_lam2.append(t_take - tw_l)
            if len(warn_ef_idx) > 0:
                tw_e = int(warn_ef_idx[0])
                t_warn_ef_list.append(tw_e)
                lead_ef.append(t_take - tw_e)
        if len(coll_idx) > 0:
            t_collapse_list.append(int(coll_idx[0]))

    # Contrast: Type II static gluing energy (blind) vs kinetic proofreading discrepancy
    n_t2 = 8
    ef_t2_static = np.zeros((n_t2, n_steps))
    proof_t2 = np.zeros((n_t2, n_steps))
    rogue_t2 = np.zeros((n_t2, n_steps))
    for s in range(n_t2):
        res2 = run_simulation(
            SimConfig(
                n_steps=n_steps,
                g_base=0.85,
                p_inspect=0.04,
                proofreading_depth=3,
                probe_sigma=4.20,
                probe_threshold=0.42,
                probe_noise=0.070,
                init_type2=4,
                mut_rate_type1=0.0,
                mut_rate_type2=0.003,
                seed_step=18,
                seed=2500 + s,
            ),
            record_history=True,
        )
        h2 = res2["history"]
        ef_t2_static[s] = h2["gluing_energy"]
        proof_t2[s] = h2["proofread_discrepancy"]
        rogue_t2[s] = h2["rogue_frac"]

    return {
        "n_seeds": n_seeds,
        "n_steps": n_steps,
        "type1_traces": {
            "lambda2_mean": np.mean(lam2_t1, axis=0).tolist(),
            "lambda2_std": np.std(lam2_t1, axis=0).tolist(),
            "gluing_energy_mean": np.mean(ef_t1, axis=0).tolist(),
            "gluing_energy_std": np.std(ef_t1, axis=0).tolist(),
            "rogue_frac_mean": np.mean(rogue_t1, axis=0).tolist(),
            "rogue_frac_std": np.std(rogue_t1, axis=0).tolist(),
            "R_mean": np.mean(r_t1, axis=0).tolist(),
            "R_std": np.std(r_t1, axis=0).tolist(),
        },
        "type2_contrast": {
            "gluing_energy_mean": np.mean(ef_t2_static, axis=0).tolist(),
            "proofread_discrepancy_mean": np.mean(proof_t2, axis=0).tolist(),
            "rogue_frac_mean": np.mean(rogue_t2, axis=0).tolist(),
        },
        "lead_time_lambda2_steps": lead_lam2,
        "lead_time_ef_steps": lead_ef,
        "lead_time_lambda2_mean": float(np.mean(lead_lam2)) if lead_lam2 else 0.0,
        "lead_time_lambda2_ci95": ci95(np.array(lead_lam2)) if lead_lam2 else 0.0,
        "lead_time_ef_mean": float(np.mean(lead_ef)) if lead_ef else 0.0,
        "lead_time_ef_ci95": ci95(np.array(lead_ef)) if lead_ef else 0.0,
        "mean_takeover_step": float(np.mean(t_takeover_list)) if t_takeover_list else float(n_steps),
        "mean_collapse_step": float(np.mean(t_collapse_list)) if t_collapse_list else float(n_steps),
    }


def run_exp3_proofreading(n_seeds: int = 12) -> Dict[str, Any]:
    """Kinetic proofreading depth sweep m in {1..5} against Type II spoofers."""
    depths = [1, 2, 3, 4, 5]
    metrics_keys = [
        "survived",
        "spoofer_detection_rate",
        "false_kill_rate",
        "final_senescent_frac",
        "total_proof_energy",
        "proof_power_per_step",
        "final_type2_frac",
        "final_R",
        "final_tracking_acc",
    ]
    per_depth: Dict[str, Any] = {}

    for m in depths:
        runs = [
            run_simulation(
                SimConfig(
                    n_steps=180,
                    proofreading_depth=m,
                    init_type2=5,
                    mut_rate_type1=0.0,
                    mut_rate_type2=0.0015,
                    p_inspect=0.38,
                    g_base=0.85,
                    probe_threshold=0.42,
                    probe_sigma=4.20,
                    probe_noise=0.070,
                    c_proof=0.062,
                    moran_rate=0.45,
                    pred_advantage=1.25,
                    seed=3000 + m * 100 + s,
                ),
                record_history=False,
            )
            for s in range(n_seeds)
        ]
        per_depth[str(m)] = summarize_runs(runs, metrics_keys)

    # Optimal depth m* maximizing net host survival (tie-break by final_R)
    best_m = max(
        depths,
        key=lambda m: (
            per_depth[str(m)]["survived"]["mean"],
            per_depth[str(m)]["final_R"]["mean"],
        ),
    )
    return {
        "depths": depths,
        "n_seeds": n_seeds,
        "by_depth": per_depth,
        "optimal_m_star": int(best_m),
    }


def run_exp4_strategy_ablation(n_seeds: int = 12) -> Dict[str, Any]:
    """Multi-seed ablation comparing 7 defense strategies under mixed Type I/II/Resistant threat."""
    base_kwargs = dict(
        n_steps=180,
        g_base=0.85,
        init_type1=2,
        init_type2=2,
        init_resistant=1,
        mut_rate_type1=0.002,
        mut_rate_type2=0.0015,
        mut_rate_resistant=0.0005,
        moran_rate=0.40,
        pred_advantage=1.20,
        resistant_cost=0.52,
        probe_threshold=0.42,
        probe_sigma=4.20,
        probe_noise=0.070,
        c_proof=0.028,
    )

    strategies = [
        ("baseline_none", "No Defense Baseline", dict(p_inspect=0.0, proofreading_depth=0)),
        ("mtd_culling", "MTD Extreme Culling", dict(p_inspect=0.68, proofreading_depth=1, mtd_mode=True)),
        ("horizon_recoupling", "Horizon Recoupling", dict(p_inspect=0.36, horizon_recouple_rate=0.45)),
        ("crypt_flushing", "Crypt Flushing Topology", dict(p_inspect=0.36, topology="crypt", crypt_flush_rate=0.42)),
        ("kinetic_proofreading", "Kinetic Proofreading (m=3)", dict(p_inspect=0.36, proofreading_depth=3)),
        (
            "adaptive_containment",
            "Adaptive Ecological Containment",
            dict(p_inspect=0.28, proofreading_depth=2, adaptive_containment=True, adaptive_tol=0.24, adaptive_gain=0.9),
        ),
        (
            "full_homeorhetic_stack",
            "Full Homeorhetic Stack (L1-L6)",
            dict(
                p_inspect=0.48,
                proofreading_depth=3,
                topology="crypt",
                crypt_flush_rate=0.52,
                horizon_recouple_rate=0.40,
                adaptive_containment=True,
                adaptive_tol=0.14,
                adaptive_gain=1.2,
                plasticity_control=True,
            ),
        ),
    ]

    metrics_keys = [
        "survived",
        "survival_time_frac",
        "final_R",
        "final_rogue_frac",
        "final_type1_frac",
        "final_type2_frac",
        "final_resistant_frac",
        "final_senescent_frac",
        "final_tracking_acc",
        "false_kill_rate",
    ]

    results_by_strat: Dict[str, Any] = {}
    for key, label, strat_kw in strategies:
        runs = [
            run_simulation(
                SimConfig(**base_kwargs, **strat_kw, seed=4000 + s),
                record_history=False,
            )
            for s in range(n_seeds)
        ]
        summary = summarize_runs(runs, metrics_keys)
        summary["label"] = label
        results_by_strat[key] = summary

    return {
        "n_seeds": n_seeds,
        "strategy_order": [s[0] for s in strategies],
        "strategies": results_by_strat,
    }


def run_exp5_so2_gauge_and_frustration(n_seeds: int = 12) -> Dict[str, Any]:
    """Exp 5: Non-identity SO(2) gauge sheaf, holonomy frustration, Hodge flow & vector early warning."""
    edges, _, _ = build_topology(6, 6, "torus")
    n_nodes = 36
    g_unit = np.ones(edges.shape[0], dtype=np.float64)

    # Panel (a): Prop 1 & 2A on non-identity SO(2) flat sheaf
    p_u_flat, p_v_flat, _ = build_so2_gauge_sheaf(edges, n_nodes, seed=11, holonomy_angle=0.0)
    l_flat = assemble_sheaf_laplacian(n_nodes, edges, g_unit, p_u_flat, p_v_flat)
    _, dim_h0_flat = sheaf_spectral_metrics(l_flat, stalk_dim=2)

    c_nodes = {r * 6 + c for r in range(3) for c in range(3)}
    cut_mask = np.array([(int(u) in c_nodes) != (int(v) in c_nodes) for u, v in edges], dtype=bool)
    cut_size = int(np.sum(cut_mask))
    bound_factor = (cut_size * n_nodes) / (len(c_nodes) * (n_nodes - len(c_nodes)))

    eps_vals = np.linspace(0.0, 1.0, 21)
    lam_d1_eps = []
    bound_eps = []
    for eps in eps_vals:
        g_eps = np.where(cut_mask, float(eps), 1.0)
        l_eps = assemble_sheaf_laplacian(n_nodes, edges, g_eps, p_u_flat, p_v_flat)
        lam_d1, _ = sheaf_spectral_metrics(l_eps, stalk_dim=2)
        lam_d1_eps.append(float(lam_d1))
        bound_eps.append(float(eps * bound_factor))

    # Panel (b): Prop 1 holonomy frustration sweep theta_hol in [0, pi]
    hol_angles = np.linspace(0.0, np.pi, 21)
    lam1_hol = []
    lam_d1_hol = []
    dim_h0_hol = []
    for theta in hol_angles:
        p_uh, p_vh, _ = build_so2_gauge_sheaf(edges, n_nodes, seed=11, holonomy_angle=float(theta))
        l_h = assemble_sheaf_laplacian(n_nodes, edges, g_unit, p_uh, p_vh)
        evals = np.maximum(np.linalg.eigvalsh(l_h), 0.0)
        lam1_hol.append(float(evals[0]))
        lam_d1_hol.append(float(evals[2]))
        dim_h0_hol.append(int(np.sum(evals <= 1e-8)))

    # Panel (c): Prop 3 covariant gradient flow convergence to Hodge harmonic residual
    rng = np.random.default_rng(2026)
    p_u_fr, p_v_fr, _ = build_so2_gauge_sheaf(edges, n_nodes, seed=11, holonomy_angle=0.8)
    b_vec = rng.normal(0.0, 1.0, size=2 * edges.shape[0])
    flow_res = run_covariant_gradient_flow(
        n_nodes, edges, g_unit, p_u_fr, p_v_fr, b_vec, n_flow_steps=600, dt_flow=0.50
    )

    # Panel (d): Full vector 2N x 2N lambda_{d+1}(L_F) early warning on non-identity SO(2) gauge tissue
    n_steps = 150
    lam_vec_traces = np.zeros((n_seeds, n_steps))
    ef_traces = np.zeros((n_seeds, n_steps))
    rog_traces = np.zeros((n_seeds, n_steps))
    lead_times = []
    for s in range(n_seeds):
        res = run_simulation(
            SimConfig(
                n_steps=n_steps,
                g_base=0.85,
                p_inspect=0.10,
                init_type1=1,
                mut_rate_type1=0.002,
                seed_step=18,
                so2_gauge_frames=True,
                use_vector_lambda2=True,
                seed=5000 + s,
            ),
            record_history=True,
        )
        h = res["history"]
        lam_vec_traces[s] = h["lambda2"]
        ef_traces[s] = h["gluing_energy"]
        rog_traces[s] = h["rogue_frac"]

        lam0 = float(np.mean(h["lambda2"][5:17]))
        warn_idx = np.where((np.arange(n_steps) >= 18) & (h["lambda2"] <= 0.80 * lam0))[0]
        take_idx = np.where(h["rogue_frac"] >= 0.35)[0]
        if len(warn_idx) > 0 and len(take_idx) > 0:
            lead_times.append(int(take_idx[0]) - int(warn_idx[0]))

    return {
        "n_seeds": n_seeds,
        "dim_h0_flat": int(dim_h0_flat),
        "cut_size": cut_size,
        "bound_factor": float(bound_factor),
        "eps_vals": eps_vals.tolist(),
        "lambda_d1_vs_eps": lam_d1_eps,
        "prop2a_bound_vs_eps": bound_eps,
        "max_bound_violation": float(np.max(np.array(lam_d1_eps) - np.array(bound_eps))),
        "holonomy_angles": hol_angles.tolist(),
        "lambda1_vs_holonomy": lam1_hol,
        "lambda_d1_vs_holonomy": lam_d1_hol,
        "dim_h0_vs_holonomy": dim_h0_hol,
        "hodge_harmonic_energy": float(flow_res["harmonic_energy"]),
        "hodge_final_energy": float(flow_res["final_energy"]),
        "hodge_final_error": float(flow_res["final_error"]),
        "flow_steps": list(range(len(flow_res["energy_trace"]))),
        "flow_energy_trace": flow_res["energy_trace"].tolist(),
        "flow_excess_trace": flow_res["excess_trace"].tolist(),
        "so2_early_warning": {
            "n_steps": n_steps,
            "lambda_vec_mean": np.mean(lam_vec_traces, axis=0).tolist(),
            "lambda_vec_std": np.std(lam_vec_traces, axis=0).tolist(),
            "ef_mean": np.mean(ef_traces, axis=0).tolist(),
            "rogue_mean": np.mean(rog_traces, axis=0).tolist(),
            "rogue_std": np.std(rog_traces, axis=0).tolist(),
            "lead_times": lead_times,
            "lead_time_mean": float(np.mean(lead_times)) if lead_times else 0.0,
            "lead_time_ci95": ci95(np.array(lead_times)) if lead_times else 0.0,
        },
    }


def main() -> None:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    exp1 = run_exp1_phase_diagram(n_seeds=3)
    t1 = time.perf_counter()
    print(f"[Exp 1] Phase diagram done in {t1 - t0:.2f}s | peak corridor={exp1['peak_corridor_point']}")

    exp2 = run_exp2_early_warning(n_seeds=16)
    t2 = time.perf_counter()
    print(
        f"[Exp 2] Early warning done in {t2 - t1:.2f}s | "
        f"lead(lambda2)={exp2['lead_time_lambda2_mean']:.1f} steps, lead(E_F)={exp2['lead_time_ef_mean']:.1f} steps"
    )

    exp3 = run_exp3_proofreading(n_seeds=12)
    t3 = time.perf_counter()
    print(f"[Exp 3] Proofreading sweep done in {t3 - t2:.2f}s | optimal m*={exp3['optimal_m_star']}")

    exp4 = run_exp4_strategy_ablation(n_seeds=12)
    t4 = time.perf_counter()
    print(f"[Exp 4] Strategy ablation done in {t4 - t3:.2f}s")

    exp5 = run_exp5_so2_gauge_and_frustration(n_seeds=12)
    t5 = time.perf_counter()
    print(
        f"[Exp 5] SO(2) gauge & frustration done in {t5 - t4:.2f}s (total {t5 - t0:.2f}s) | "
        f"Hodge err={exp5['hodge_final_error']:.2e}, SO(2) lead={exp5['so2_early_warning']['lead_time_mean']:.1f} steps"
    )

    summary_payload = {
        "runtime_seconds": float(t5 - t0),
        "exp1_phase_diagram": exp1,
        "exp2_early_warning": {k: v for k, v in exp2.items() if k not in ("type1_traces", "type2_contrast")},
        "exp3_proofreading": exp3,
        "exp4_strategy_ablation": exp4,
        "exp5_so2_gauge": {
            k: v
            for k, v in exp5.items()
            if k not in ("flow_steps", "flow_energy_trace", "flow_excess_trace", "so2_early_warning")
        }
        | {
            "so2_early_warning_lead_mean": exp5["so2_early_warning"]["lead_time_mean"],
            "so2_early_warning_lead_ci95": exp5["so2_early_warning"]["lead_time_ci95"],
            "so2_early_warning_lead_times": exp5["so2_early_warning"]["lead_times"],
        },
    }
    with open(RESULTS_DIR / "metrics_summary.json", "w", encoding="utf-8") as f:
        json.dump(summary_payload, f, indent=2)

    # Save full experiment payload (including Exp 2 & Exp 5 traces) for plotting.py
    full_payload = {
        "exp1_phase_diagram": exp1,
        "exp2_early_warning": exp2,
        "exp3_proofreading": exp3,
        "exp4_strategy_ablation": exp4,
        "exp5_so2_gauge": exp5,
    }
    with open(RESULTS_DIR / "full_experiment_data.json", "w", encoding="utf-8") as f:
        json.dump(full_payload, f)


if __name__ == "__main__":
    main()
