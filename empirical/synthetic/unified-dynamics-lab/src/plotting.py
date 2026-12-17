"""Publication-grade figure generation for the unified dynamics sheaf lab.

Reads results/full_experiment_data.json and produces 5 high-resolution (300 dpi)
PNG figures and vector PDF figures in results/:
  - fig1_phase_diagram.png / .pdf
  - fig2_early_warning.png / .pdf
  - fig3_proofreading_vs_spoofer.png / .pdf
  - fig4_strategy_ablation.png / .pdf
  - fig5_gauge_sheaf_frustration.png / .pdf
"""

from __future__ import annotations

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "1")

import json
from pathlib import Path
from typing import Any, Dict
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap


def save_dual(fig: plt.Figure, out_png: Path) -> None:
    """Save figure as both 300-DPI PNG and vector PDF."""
    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    fig.savefig(out_png.with_suffix(".pdf"), bbox_inches="tight")


ROOT_DIR = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT_DIR / "results"

plt.rcParams.update(
    {
        "font.size": 10,
        "axes.titlesize": 11.5,
        "axes.titleweight": "bold",
        "axes.labelsize": 10,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.facecolor": "white",
        "axes.facecolor": "#fafafa",
    }
)


def plot_fig1_phase_diagram(exp1: Dict[str, Any], out_path: Path) -> None:
    """2D phase diagram (g vs p) showing Type I Cancer, Homeorhetic Corridor, and Sclerosis."""
    g_vals = np.array(exp1["g_vals"])
    p_vals = np.array(exp1["p_vals"])
    surv = np.array(exp1["survival_grid"])
    track = np.array(exp1["tracking_grid"])
    rogue = np.array(exp1["rogue_grid"])
    sen = np.array(exp1["senescent_grid"])

    p_edges = np.linspace(p_vals[0], p_vals[-1], len(p_vals) + 1)
    # Log-spaced bin edges for g
    log_g = np.log10(g_vals)
    dlog = (log_g[-1] - log_g[0]) / (len(g_vals) - 1)
    g_edges = 10 ** np.linspace(log_g[0] - 0.5 * dlog, log_g[-1] + 0.5 * dlog, len(g_vals) + 1)
    p_grid_edges = np.linspace(p_vals[0] - 0.5 * (p_vals[1] - p_vals[0]), p_vals[-1] + 0.5 * (p_vals[1] - p_vals[0]), len(p_vals) + 1)

    fig, axes = plt.subplots(1, 3, figsize=(16.2, 5.1), constrained_layout=True)

    # Panel A: Host Survival Rate + Regime Contours
    ax = axes[0]
    cm_surv = ax.pcolormesh(p_grid_edges, g_edges, surv, cmap="RdYlGn", vmin=0.0, vmax=1.0, shading="flat")
    ax.contour(p_vals, g_vals, surv, levels=[0.65], colors=["#111111"], linewidths=1.8, linestyles="--")
    ax.set_yscale("log")
    ax.set_xlabel("Surveillance Sensitivity $p$")
    ax.set_ylabel("Coupling Conductance $g$ (log scale)")
    ax.set_title("(a) Host Survival Rate & Emergent Regimes")
    cb = fig.colorbar(cm_surv, ax=ax, shrink=0.92, pad=0.03)
    cb.set_label("Survival Rate")

    # Regime annotations
    ax.text(0.14, 0.30, "Type I\nCancer", color="white", fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.25", fc="#7f1d1d", alpha=0.82, ec="none"))
    peak = exp1["peak_corridor_point"]
    ax.scatter([peak["p"]], [peak["g"]], marker="*", s=160, color="#0f172a", edgecolor="white", linewidth=0.9, zorder=5)
    ax.text(0.36, 0.90, "Homeorhetic\nViable Corridor", color="#052e16", fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.25", fc="#dcfce7", alpha=0.88, ec="#166534", lw=0.8))
    ax.text(0.75, 1.35, "Sclerotic\nCollapse", color="white", fontweight="bold", ha="center", va="center",
            bbox=dict(boxstyle="round,pad=0.25", fc="#334155", alpha=0.85, ec="none"))

    # Panel B: Tracking Accuracy
    ax = axes[1]
    cm_tr = ax.pcolormesh(p_grid_edges, g_edges, track, cmap="viridis", vmin=0.0, vmax=0.9, shading="flat")
    ax.contour(p_vals, g_vals, surv, levels=[0.65], colors=["white"], linewidths=1.5, linestyles="--")
    ax.set_yscale("log")
    ax.set_xlabel("Surveillance Sensitivity $p$")
    ax.set_ylabel("Coupling Conductance $g$ (log scale)")
    ax.set_title("(b) Environmental Tracking Accuracy")
    cb2 = fig.colorbar(cm_tr, ax=ax, shrink=0.92, pad=0.03)
    cb2.set_label("Mean Tracking Accuracy")

    # Panel C: Failure Mode Separation (Rogue Fraction - Senescent Fraction)
    # Positive = Cancer Takeover (red), Negative = Sclerotic Senescence (slate/blue), Zero = Viable (cream/green)
    ax = axes[2]
    diff_fail = rogue - sen
    cmap_div = LinearSegmentedColormap.from_list("fail_sep", ["#1e3a8a", "#e2e8f0", "#b91c1c"])
    cm_fail = ax.pcolormesh(p_grid_edges, g_edges, diff_fail, cmap=cmap_div, vmin=-1.0, vmax=1.0, shading="flat")
    ax.contour(p_vals, g_vals, surv, levels=[0.65], colors=["#052e16"], linewidths=1.8, linestyles="--")
    ax.set_yscale("log")
    ax.set_xlabel("Surveillance Sensitivity $p$")
    ax.set_ylabel("Coupling Conductance $g$ (log scale)")
    ax.set_title("(c) Collapse Signature: Rogue vs. Senescence")
    cb3 = fig.colorbar(cm_fail, ax=ax, shrink=0.92, pad=0.03)
    cb3.set_label("Rogue Frac. $-$ Senescent Frac.")
    ax.text(0.14, 0.28, "Rogue\nTakeover (+1)", color="white", fontsize=8.5, fontweight="bold", ha="center")
    ax.text(0.75, 0.65, "Senescent\nExhaustion (-1)", color="white", fontsize=8.5, fontweight="bold", ha="center")

    fig.suptitle(
        f"Emergent Phase Diagram Under Environmental Drift ($\\nu = 0.32$, {exp1['n_seeds']} seeds/point)",
        fontsize=13,
        fontweight="bold",
    )
    save_dual(fig, out_path)
    plt.close(fig)


def plot_fig2_early_warning(exp2: Dict[str, Any], out_path: Path) -> None:
    """Early warning lead-time of lambda_2(L_F) & E_F, plus Type I vs Type II contrast."""
    tr1 = exp2["type1_traces"]
    tr2 = exp2["type2_contrast"]
    t = np.arange(exp2["n_steps"])

    lam2_m = np.array(tr1["lambda2_mean"])
    lam2_s = np.array(tr1["lambda2_std"])
    lam0 = max(np.mean(lam2_m[5:17]), 1e-8)
    lam2_norm_m = lam2_m / lam0
    lam2_norm_s = lam2_s / lam0

    ef_m = np.array(tr1["gluing_energy_mean"])
    ef_s = np.array(tr1["gluing_energy_std"])
    ef_scale = max(np.max(ef_m), 1e-8)
    ef_norm_m = ef_m / ef_scale
    ef_norm_s = ef_s / ef_scale

    rog_m = np.array(tr1["rogue_frac_mean"])
    rog_s = np.array(tr1["rogue_frac_std"])
    r_m = np.array(tr1["R_mean"])
    r_norm_m = r_m / 1.50

    fig, axes = plt.subplots(1, 3, figsize=(16.5, 5.0), constrained_layout=True)

    # Panel A: Type I Early Warning Time-Series
    ax = axes[0]
    ax.plot(t, lam2_norm_m, color="#0284c7", lw=2.2, label="$\\lambda_2(L_{\\mathcal{F}}) / \\lambda_2(0)$")
    ax.fill_between(t, np.clip(lam2_norm_m - lam2_norm_s, 0, 1.4), lam2_norm_m + lam2_norm_s, color="#0284c7", alpha=0.16)

    ax.plot(t, ef_norm_m, color="#d97706", lw=2.0, label="Normalized Gluing Energy $E_{\\mathcal{F}}$")
    ax.fill_between(t, np.clip(ef_norm_m - ef_norm_s, 0, 1.4), np.clip(ef_norm_m + ef_norm_s, 0, 1.5), color="#d97706", alpha=0.16)

    ax.plot(t, rog_m, color="#dc2626", lw=2.2, ls="-", label="Rogue Fraction")
    ax.fill_between(t, np.clip(rog_m - rog_s, 0, 1), np.clip(rog_m + rog_s, 0, 1), color="#dc2626", alpha=0.14)

    ax.plot(t, r_norm_m, color="#16a34a", lw=2.0, ls="--", label="Host Energy $R(t)/R_{\\max}$")

    t_take = exp2["mean_takeover_step"]
    t_coll = exp2["mean_collapse_step"]
    t_warn = t_take - exp2["lead_time_lambda2_mean"]
    ax.axvline(18, color="#64748b", ls=":", lw=1.2, label="Seeding ($t=18$)")
    ax.axvline(t_warn, color="#0284c7", ls="--", lw=1.4)
    ax.axvline(t_take, color="#dc2626", ls="--", lw=1.4)
    ax.annotate(
        f"$\\Delta t_{{\\mathrm{{lead}}}} \\approx {exp2['lead_time_lambda2_mean']:.1f}$ steps",
        xy=((t_warn + t_take) / 2.0, 0.96),
        xytext=(max(t_take + 8, 55), 0.96),
        arrowprops=dict(arrowstyle="->", color="#0f172a", lw=1.1),
        fontsize=8.8,
        fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#cbd5e1"),
    )
    ax.set_xlim(0, 120)
    ax.set_ylim(-0.02, 1.15)
    ax.set_xlabel("Time Step $t$")
    ax.set_ylabel("Normalized Observable")
    ax.set_title("(a) Type I Spectral & Gluing Early Warning")
    ax.legend(loc="center right", frameon=True, framealpha=0.92)

    # Panel B: Lead-Time Distribution Across Seeds
    ax = axes[1]
    l_lam = exp2["lead_time_lambda2_steps"]
    l_ef = exp2["lead_time_ef_steps"]
    bp = ax.boxplot([l_lam, l_ef], positions=[1, 2], widths=0.45, patch_artist=True,
                    medianprops=dict(color="#0f172a", lw=1.8))
    colors_bp = ["#bae6fd", "#fde68a"]
    edge_bp = ["#0284c7", "#d97706"]
    for patch, fc, ec in zip(bp["boxes"], colors_bp, edge_bp):
        patch.set_facecolor(fc)
        patch.set_edgecolor(ec)
        patch.set_linewidth(1.5)
    rng_jit = np.random.default_rng(0)
    for pos, vals, col in ((1, l_lam, "#0369a1"), (2, l_ef, "#b45309")):
        jit = rng_jit.uniform(-0.10, 0.10, size=len(vals))
        ax.scatter(np.full(len(vals), pos) + jit, vals, color=col, s=22, alpha=0.75, zorder=4)
    ax.axhline(0, color="#64748b", ls=":", lw=1.1)
    ax.set_xticks([1, 2])
    ax.set_xticklabels(["$\\lambda_2(L_{\\mathcal{F}})$ Drop\n($-20\\%$)", "Gluing Energy $E_{\\mathcal{F}}$\nSpike ($+3\\sigma$)"])
    ax.set_ylabel("Lead Time Before Takeover (steps)")
    ax.set_title(f"(b) Lead-Time Distribution ($n={exp2['n_seeds']}$ seeds)")
    ax.text(1, max(l_lam) + 1.5, f"Mean: {exp2['lead_time_lambda2_mean']:.1f} $\\pm$ {exp2['lead_time_lambda2_ci95']:.1f}",
            ha="center", fontsize=8.5, fontweight="bold", color="#0369a1")
    ax.text(2, max(l_ef) + 1.5, f"Mean: {exp2['lead_time_ef_mean']:.1f} $\\pm$ {exp2['lead_time_ef_ci95']:.1f}",
            ha="center", fontsize=8.5, fontweight="bold", color="#b45309")
    ax.set_ylim(-2, max(max(l_lam), max(l_ef)) + 5)

    # Panel C: Type I vs Type II Static Observability Blindness
    ax = axes[2]
    ef_t2 = np.array(tr2["gluing_energy_mean"])
    proof_t2 = np.array(tr2["proofread_discrepancy_mean"])
    rog_t2 = np.array(tr2["rogue_frac_mean"])

    ax.plot(t, ef_m, color="#d97706", lw=2.0, label="Type I: Static $E_{\\mathcal{F}}$ (detects decoupling)")
    ax.plot(t, ef_t2, color="#7c3aed", lw=2.0, ls="-.", label="Type II: Static $E_{\\mathcal{F}}$ (spoofed / blind)")
    ax.plot(t, proof_t2 * 5.0, color="#059669", lw=2.2, label="Type II: Proofreading Probe (5x score)")
    ax.plot(t, rog_t2 * 1.5, color="#94a3b8", lw=1.6, ls=":", label="Type II Rogue Fraction (1.5x)")
    ax.set_xlim(0, 120)
    ax.set_ylim(-0.05, 3.60)
    ax.set_xlabel("Time Step $t$")
    ax.set_ylabel("Diagnostic Signal Magnitude")
    ax.set_title("(c) Proposition 2: Static Blindness to Type II Spoofing")
    ax.legend(loc="upper right", frameon=True, framealpha=0.94)

    fig.suptitle("Early Warning Signals & Type I / Type II Observability Dichotomy", fontsize=13, fontweight="bold")
    save_dual(fig, out_path)
    plt.close(fig)


def plot_fig3_proofreading_vs_spoofer(exp3: Dict[str, Any], out_path: Path) -> None:
    """Kinetic proofreading depth sweep m in {1..5} against Type II strategic spoofers."""
    depths = np.array(exp3["depths"])
    by_d = exp3["by_depth"]

    surv_m = np.array([by_d[str(m)]["survived"]["mean"] for m in depths])
    surv_ci = np.array([by_d[str(m)]["survived"]["ci95"] for m in depths])

    det_m = np.array([by_d[str(m)]["spoofer_detection_rate"]["mean"] for m in depths])
    det_ci = np.array([by_d[str(m)]["spoofer_detection_rate"]["ci95"] for m in depths])

    sen_m = np.array([by_d[str(m)]["final_senescent_frac"]["mean"] for m in depths])
    sen_ci = np.array([by_d[str(m)]["final_senescent_frac"]["ci95"] for m in depths])

    fk_m = np.array([by_d[str(m)]["false_kill_rate"]["mean"] * 100.0 for m in depths])
    fk_ci = np.array([by_d[str(m)]["false_kill_rate"]["ci95"] * 100.0 for m in depths])

    eng_m = np.array([by_d[str(m)]["proof_power_per_step"]["mean"] for m in depths])
    eng_ci = np.array([by_d[str(m)]["proof_power_per_step"]["ci95"] for m in depths])

    t2_m = np.array([by_d[str(m)]["final_type2_frac"]["mean"] for m in depths])
    t2_ci = np.array([by_d[str(m)]["final_type2_frac"]["ci95"] for m in depths])

    m_star = exp3["optimal_m_star"]

    fig, axes = plt.subplots(1, 2, figsize=(13.6, 5.2), constrained_layout=True)

    # Panel A: Survival, Detection, and Senescence Trade-off
    ax = axes[0]
    ax.axvspan(m_star - 0.32, m_star + 0.32, color="#bbf7d0", alpha=0.45, label=f"Optimal Depth $m^*={m_star}$")
    ax.errorbar(depths, surv_m, yerr=surv_ci, marker="o", ms=7, lw=2.4, capsize=4, color="#16a34a", label="Net Host Survival Rate")
    ax.errorbar(depths, det_m, yerr=det_ci, marker="s", ms=6, lw=2.0, capsize=4, color="#2563eb", label="Spoofer Detection Rate")
    ax.errorbar(depths, sen_m, yerr=sen_ci, marker="^", ms=6, lw=2.0, capsize=4, ls="--", color="#dc2626", label="Senescent Exhaustion Fraction")
    ax.set_xticks(depths)
    ax.set_ylim(-0.05, 1.32)
    ax.set_xlabel("Kinetic Proofreading Depth $m$")
    ax.set_ylabel("Rate / Fraction")
    ax.set_title("(a) Security vs. Senescence Trade-Off Across $m$")
    ax.legend(loc="upper right", frameon=True, framealpha=0.94)

    # Panel B: Linear Energy Dissipation vs False-Kill Rate & Spoofer Residual
    ax = axes[1]
    ax.axvspan(m_star - 0.32, m_star + 0.32, color="#bbf7d0", alpha=0.35)
    l1 = ax.errorbar(depths, eng_m, yerr=eng_ci, marker="D", ms=6, lw=2.2, capsize=4, color="#7c3aed", label="Mean Proofreading Power ($E/T_{\\mathrm{alive}}$)")
    ax.set_xticks(depths)
    ax.set_xlabel("Kinetic Proofreading Depth $m$")
    ax.set_ylabel("Proofreading Energy Rate per Step", color="#7c3aed")
    ax.tick_params(axis="y", labelcolor="#7c3aed")

    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    l2 = ax2.errorbar(depths, fk_m, yerr=fk_ci, marker="v", ms=6, lw=2.0, capsize=4, ls="--", color="#ea580c", label="False-Kill Rate ($\\%$ per cell-step)")
    l3 = ax2.errorbar(depths, t2_m * 100.0, yerr=t2_ci * 100.0, marker="o", ms=5, lw=1.8, capsize=3, ls=":", color="#0f172a", label="Final Type II Spoofer ($\\%$)")
    ax2.set_ylabel("Percentage ($\\%$)", color="#ea580c")
    ax2.tick_params(axis="y", labelcolor="#ea580c")
    ax.set_title("(b) Linear Dissipation Cost vs. Spoofer Escape")

    lines = [l1, l2, l3]
    labels = [l.get_label() for l in lines]
    ax.legend(lines, labels, loc="upper left", frameon=True, framealpha=0.92)

    fig.suptitle(
        f"Dissipative Kinetic Proofreading Against Type II Spoofers ($n={exp3['n_seeds']}$ seeds/depth)",
        fontsize=13,
        fontweight="bold",
    )
    save_dual(fig, out_path)
    plt.close(fig)


def plot_fig4_strategy_ablation(exp4: Dict[str, Any], out_path: Path) -> None:
    """Multi-seed ablation across 7 defense strategies showing competitive release and full stack gain."""
    order = exp4["strategy_order"]
    strats = exp4["strategies"]
    labels = [strats[k]["label"] for k in order]
    y = np.arange(len(order))

    def extract(metric: str):
        m = np.array([strats[k][metric]["mean"] for k in order])
        c = np.array([strats[k][metric]["ci95"] for k in order])
        return m, c

    surv_m, surv_c = extract("survived")
    r_m, r_c = extract("final_R")
    tr_m, tr_c = extract("final_tracking_acc")
    res_m, res_c = extract("final_resistant_frac")
    rog_m, rog_c = extract("final_rogue_frac")
    sen_m, sen_c = extract("final_senescent_frac")

    palette = ["#64748b", "#dc2626", "#f59e0b", "#0ea5e9", "#6366f1", "#14b8a6", "#16a34a"]

    fig, axes = plt.subplots(2, 2, figsize=(15.5, 8.8), constrained_layout=True)

    # Panel A: Survival Rate
    ax = axes[0, 0]
    ax.barh(y, surv_m, xerr=surv_c, color=palette, alpha=0.90, capsize=3.5, edgecolor="#1e293b", linewidth=0.7)
    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.invert_yaxis()
    ax.set_xlim(0, 1.24)
    ax.set_xlabel("Host Survival Rate")
    ax.set_title("(a) Host Survival Rate ($\\pm 95\\%$ CI)")
    for idx, val in enumerate(surv_m):
        ax.text(val + surv_c[idx] + 0.02, idx, f"{val:.2f}", va="center", fontsize=8.5, fontweight="bold")

    # Panel B: Final Host Energy & Tracking Accuracy
    ax = axes[0, 1]
    h_bar = 0.36
    ax.barh(y - h_bar / 2, r_m / 1.5, height=h_bar, xerr=r_c / 1.5, color="#2563eb", alpha=0.88, capsize=3, label="Normalized Energy $R(T)/R_{\\max}$")
    ax.barh(y + h_bar / 2, tr_m, height=h_bar, xerr=tr_c, color="#10b981", alpha=0.88, capsize=3, label="Tracking Accuracy")
    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.invert_yaxis()
    ax.set_xlim(0, 1.18)
    ax.set_xlabel("Normalized Performance")
    ax.set_title("(b) Final Host Energy & Tracking Accuracy")
    ax.legend(loc="upper right", frameon=True, framealpha=0.94)

    # Panel C: Competitive Release (Resistant Subclone vs Total Rogues)
    ax = axes[1, 0]
    ax.barh(y - h_bar / 2, rog_m, height=h_bar, xerr=rog_c, color="#f97316", alpha=0.88, capsize=3, label="Total Rogue Fraction")
    ax.barh(y + h_bar / 2, res_m, height=h_bar, xerr=res_c, color="#991b1b", alpha=0.92, capsize=3, label="Resistant Subclone Fraction")
    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.invert_yaxis()
    ax.set_xlim(0, 1.18)
    ax.set_xlabel("Final Clone Fraction")
    ax.set_title("(c) Rogue Burden & Competitive Release")
    ax.legend(loc="lower right", frameon=True, framealpha=0.94)

    # Panel D: Senescent / Digital Sclerosis Exhaustion
    ax = axes[1, 1]
    ax.barh(y, sen_m, xerr=sen_c, color="#475569", alpha=0.88, capsize=3.5, edgecolor="#0f172a", linewidth=0.7)
    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.invert_yaxis()
    ax.set_xlim(0, 1.22)
    ax.set_xlabel("Final Senescent / Exhausted Fraction")
    ax.set_title("(d) Sclerotic Exhaustion ($p53^{+/m}$ Cost)")
    for idx, val in enumerate(sen_m):
        ax.text(val + sen_c[idx] + 0.02, idx, f"{val:.2f}", va="center", fontsize=8.5)

    fig.suptitle(
        f"Multi-Strategy Ablation Under Mixed Type I / Type II / Resistant Threat ($n={exp4['n_seeds']}$ seeds)",
        fontsize=13,
        fontweight="bold",
    )
    save_dual(fig, out_path)
    plt.close(fig)


def plot_fig5_gauge_sheaf_frustration(exp5: Dict[str, Any], out_path: Path) -> None:
    """SO(2) non-identity gauge sheaf, Prop 2A bound, holonomy frustration, Hodge flow & vector early warning."""
    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.2), constrained_layout=True)

    # Panel (a): Prop 1 & 2A spectral bound on SO(2) flat sheaf
    ax = axes[0, 0]
    eps = np.array(exp5["eps_vals"])
    lam_d1 = np.array(exp5["lambda_d1_vs_eps"])
    bound = np.array(exp5["prop2a_bound_vs_eps"])
    ax.plot(eps, lam_d1, marker="o", ms=4.5, lw=2.3, color="#0284c7", label="Exact Vector $\\lambda_{d+1}(L_{\\mathcal{F}})$")
    ax.plot(eps, bound, ls="--", lw=2.0, color="#dc2626", label=f"Prop 2A Upper Bound $\\varepsilon \\cdot {exp5['bound_factor']:.2f}$")
    ax.fill_between(eps, lam_d1, bound, color="#bae6fd", alpha=0.35)
    ax.set_xlabel("Cut Conductance $\\varepsilon$ Across Rogue Boundary $\\partial C$")
    ax.set_ylabel("Algebraic Connectivity $\\lambda_{d+1}(L_{\\mathcal{F}})$")
    ax.set_title(f"(a) Prop 1 & 2A: $SO(2)$ Flat Gauge ($\\dim H^0 = {exp5['dim_h0_flat']}$)")
    ax.legend(loc="upper left", frameon=True, framealpha=0.94)

    # Panel (b): Prop 1 topological frustration vs holonomy angle
    ax = axes[0, 1]
    theta = np.array(exp5["holonomy_angles"]) / np.pi
    lam1 = np.array(exp5["lambda1_vs_holonomy"])
    dim_h0 = np.array(exp5["dim_h0_vs_holonomy"])
    l1 = ax.plot(theta, lam1, marker="s", ms=4.5, lw=2.2, color="#7c3aed", label="$\\lambda_1(L_{\\mathcal{F}})$ (Spectral Floor)")
    ax.set_xlabel("Injected Holonomy Angle $\\theta_{\\mathrm{hol}} / \\pi$")
    ax.set_ylabel("Smallest Eigenvalue $\\lambda_1(L_{\\mathcal{F}})$", color="#7c3aed")
    ax.tick_params(axis="y", labelcolor="#7c3aed")

    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    l2 = ax2.step(theta, dim_h0, where="post", lw=2.0, ls="--", color="#ea580c", label="$\\dim H^0(G; \\mathcal{F})$")
    ax2.set_ylabel("Global Section Dimension $\\dim H^0$", color="#ea580c")
    ax2.set_yticks([0, 1, 2])
    ax2.set_ylim(-0.15, 2.35)
    ax2.tick_params(axis="y", labelcolor="#ea580c")
    ax.set_title("(b) Prop 1: Holonomy Frustration Destroys Full Picture")
    lines_b = l1 + l2
    ax.legend(lines_b, [ln.get_label() for ln in lines_b], loc="center right", frameon=True, framealpha=0.94)

    # Panel (c): Prop 3 covariant gradient flow exponential convergence to Hodge harmonic residual
    ax = axes[1, 0]
    steps = np.array(exp5["flow_steps"])
    excess = np.array(exp5["flow_excess_trace"])
    ax.semilogy(steps, excess, lw=2.3, color="#059669", label="Excess Energy $E(t) - \\frac{1}{2}\\|\\mathrm{proj}_{\\mathcal{H}^1}(b)\\|^2$")
    ax.axhline(1e-10, color="#64748b", ls=":", lw=1.2, label="Convergence Tolerance $10^{-10}$")
    ax.set_xlabel("Covariant Gradient Flow Step")
    ax.set_ylabel("Excess Gluing Energy (log scale)")
    ax.set_title("(c) Prop 3: Covariant Flow to Hodge Harmonic Residual")
    ax.text(
        0.96,
        0.84,
        f"$\\frac{{1}}{{2}}\\|\\mathrm{{proj}}_{{\\mathcal{{H}}^1}}(b)\\|^2 = {exp5['hodge_harmonic_energy']:.3f}$\nFinal Error = {exp5['hodge_final_error']:.2e}",
        transform=ax.transAxes,
        ha="right",
        va="top",
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.28", fc="white", ec="#cbd5e1"),
    )
    ax.legend(loc="lower left", frameon=True, framealpha=0.94)

    # Panel (d): Full vector 2N x 2N lambda_{d+1}(L_F) Type I early warning on SO(2) gauge tissue
    ax = axes[1, 1]
    ew = exp5["so2_early_warning"]
    t_ew = np.arange(ew["n_steps"])
    lam_v = np.array(ew["lambda_vec_mean"])
    lam_vs = np.array(ew["lambda_vec_std"])
    lam_v0 = max(float(np.mean(lam_v[5:17])), 1e-8)
    lam_vn = lam_v / lam_v0
    lam_vsn = lam_vs / lam_v0
    rog_m = np.array(ew["rogue_mean"])
    rog_s = np.array(ew["rogue_std"])

    ax.plot(t_ew, lam_vn, lw=2.3, color="#0284c7", label="Vector $\\lambda_{d+1}(L_{\\mathcal{F}}) / \\lambda_{d+1}(0)$ ($2N\\times 2N$)")
    ax.fill_between(t_ew, np.clip(lam_vn - lam_vsn, 0, 1.3), np.clip(lam_vn + lam_vsn, 0, 1.3), color="#0284c7", alpha=0.16)
    ax.plot(t_ew, rog_m, lw=2.2, color="#dc2626", label="Type I Rogue Fraction")
    ax.fill_between(t_ew, np.clip(rog_m - rog_s, 0, 1), np.clip(rog_m + rog_s, 0, 1), color="#dc2626", alpha=0.14)
    ax.axvline(18, color="#64748b", ls=":", lw=1.2, label="Seeding ($t=18$)")
    ax.set_xlim(0, 110)
    ax.set_ylim(-0.02, 1.12)
    ax.set_xlabel("Time Step $t$")
    ax.set_ylabel("Normalized Observable")
    ax.set_title(
        f"(d) Vector $\\lambda_{{d+1}}(L_{{\\mathcal{{F}}}})$ Warning on $SO(2)$ Tissue (Lead: {ew['lead_time_mean']:.1f} $\\pm$ {ew['lead_time_ci95']:.1f} steps)"
    )
    ax.legend(loc="center right", frameon=True, framealpha=0.94)

    fig.suptitle(
        "Non-Identity $SO(2)$ Gauge Sheaf, Holonomy Frustration & Vector Laplacian Verification",
        fontsize=13,
        fontweight="bold",
    )
    save_dual(fig, out_path)
    plt.close(fig)


def main() -> None:
    with open(RESULTS_DIR / "full_experiment_data.json", "r", encoding="utf-8") as f:
        data = json.load(f)

    plot_fig1_phase_diagram(data["exp1_phase_diagram"], RESULTS_DIR / "fig1_phase_diagram.png")
    plot_fig2_early_warning(data["exp2_early_warning"], RESULTS_DIR / "fig2_early_warning.png")
    plot_fig3_proofreading_vs_spoofer(data["exp3_proofreading"], RESULTS_DIR / "fig3_proofreading_vs_spoofer.png")
    plot_fig4_strategy_ablation(data["exp4_strategy_ablation"], RESULTS_DIR / "fig4_strategy_ablation.png")
    plot_fig5_gauge_sheaf_frustration(data["exp5_so2_gauge"], RESULTS_DIR / "fig5_gauge_sheaf_frustration.png")
    print("Generated all 5 PNG + PDF publication figures in", RESULTS_DIR)


if __name__ == "__main__":
    main()
