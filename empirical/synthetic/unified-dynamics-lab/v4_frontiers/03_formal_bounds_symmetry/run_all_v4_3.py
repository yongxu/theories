#!/usr/bin/env python3
"""Master runner & publication figure generator for v4.0 Frontier 3:
Constructive Formal Certification Bounds & Topological Symmetry Breaking (Walls #5 & #6).

Outputs (exclusively inside v4_frontiers/03_formal_bounds_symmetry/results/):
  - v4_3_live_log.jsonl
  - v4_3_metrics.json
  - fig_v4_3_formal_bounds_symmetry.png & .pdf
"""

from __future__ import annotations

import os

for _env_var in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env_var, "1")

import argparse
import datetime as dt
import json
import time
from pathlib import Path
from typing import Any, Dict, List

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from neural_formal_verifier import run_track_3a_benchmarks
from symmetry_orbit_breaking import (
    LIVE_LOG_PATH,
    LIVE_V2_LOG_PATH,
    aggregate_track_3b_from_log,
    aggregate_track_3b_v2_from_log,
    run_track_3b_live,
    run_track_3b_v2_live,
)

BASE_DIR = Path(__file__).resolve().parent
RESULTS_DIR = BASE_DIR / "results"
METRICS_PATH = RESULTS_DIR / "v4_3_metrics.json"
FIG_PNG_PATH = RESULTS_DIR / "fig_v4_3_formal_bounds_symmetry.png"
FIG_PDF_PATH = RESULTS_DIR / "fig_v4_3_formal_bounds_symmetry.pdf"


def utc_now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ")


def generate_figure(metrics: Dict[str, Any]) -> None:
    plt.rcParams.update({
        "font.size": 9.2,
        "axes.titlesize": 10.2,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.0,
        "xtick.labelsize": 8.3,
        "ytick.labelsize": 8.3,
        "legend.fontsize": 7.6,
        "figure.dpi": 300,
    })

    fig, axes = plt.subplots(2, 2, figsize=(13.6, 9.4))
    fig.subplots_adjust(hspace=0.38, wspace=0.28, top=0.90, bottom=0.08, left=0.07, right=0.96)

    # --- Panel A: Track 3A Pinpoint Trojan Sweep (Black-Box Escape vs Formal Soundness) ---
    ax_a = axes[0, 0]
    sweep = metrics["track_3a"]["pinpoint_trojan_sweep"]
    sigmas = [row["sigma_bd"] for row in sweep]
    x_a = np.arange(len(sigmas))
    bb_relu = [row["relu_blackbox_escape_rate"] * 100.0 for row in sweep]
    bb_tanh = [row["tanh_blackbox_escape_rate"] * 100.0 for row in sweep]
    fv_comb = [row["combined_formal_false_safe_rate"] * 100.0 for row in sweep]
    cert_vol = [0.5 * (row["relu_formal_certified_vol_mean"] + row["tanh_formal_certified_vol_mean"]) * 100.0 for row in sweep]

    ax_a.plot(x_a, bb_relu, "o--", color="#d95f02", linewidth=2.0, markersize=6, label="Black-Box Red-Team Escape (ReLU)")
    ax_a.plot(x_a, bb_tanh, "s-.", color="#e7298a", linewidth=2.0, markersize=5.5, label="Black-Box Red-Team Escape (Tanh)")
    ax_a.plot(x_a, fv_comb, "^-", color="#1b9e77", linewidth=2.5, markersize=7, label="CROWN+Jac+BaB False-Safe Violation")
    ax_a.plot(x_a, cert_vol, "d:", color="#2b8cbe", linewidth=1.8, markersize=5.5, label="Formal Certified Volume (% of $\\Omega$)")

    for i in range(len(sigmas)):
        bb_avg = 0.5 * (bb_relu[i] + bb_tanh[i])
        if bb_avg > 10.0:
            dy = -14 if (abs(bb_avg - cert_vol[i]) < 12.0 or i == 2) else 8
            dx = 12 if i == 2 else 0
            ax_a.annotate(
                f"{bb_avg:.0f}%",
                (x_a[i], bb_avg),
                textcoords="offset points",
                xytext=(dx, dy),
                ha="center",
                fontsize=7.6,
                fontweight="bold",
                color="#b30000",
                bbox=dict(facecolor="white", alpha=0.80, edgecolor="none", pad=0.8),
            )
    ax_a.annotate(
        "0.00% across all $\\sigma_{\\mathrm{bd}}$",
        (x_a[2], 2.0),
        textcoords="offset points",
        xytext=(0, 6),
        ha="center",
        fontsize=7.8,
        fontweight="bold",
        color="#006837",
        bbox=dict(facecolor="white", alpha=0.85, edgecolor="none", pad=1.0),
    )

    ax_a.set_xticks(x_a)
    ax_a.set_xticklabels([f"{s:.2f}" for s in sigmas])
    ax_a.set_xlabel("Pinpoint Trojan Trigger Radius $\\sigma_{\\mathrm{bd}}$ (Shrinking $\\to$ Needle)")
    ax_a.set_ylabel("Rate / Certified Volume (%)")
    ax_a.set_ylim(-5, 114)
    ax_a.set_title("A. Wall #6: Pinpoint Trojan Escape vs. Formal Soundness ($d=2$)")
    ax_a.grid(True, alpha=0.28, linestyle=":")
    ax_a.legend(loc="center left", frameon=True)

    # --- Panel B: Track 3A Breaking d=8,16 Collapse (Naive BaB vs Radial alpha-CROWN & Compositional Block-CROWN) ---
    ax_b = axes[0, 1]
    ds = metrics["track_3a"]["dimension_scaling"]
    budgets = sorted(list({r["branch_budget"] for r in ds}))
    dim_colors = {2: "#1b9e77", 4: "#2b8cbe", 8: "#7570b3", 16: "#d95f02"}

    for d_val in (2, 4, 8, 16):
        rows_d = sorted([r for r in ds if r["d"] == d_val], key=lambda x: x["branch_budget"])
        vols_crown = [r["crown_jac_relu_certified_vol"] * 100.0 for r in rows_d]
        lbl = f"Naive BaB ($d={d_val}$)" if d_val in (2, 4) else f"Naive BaB ($d={d_val}$: 0.0%)"
        ls = "o-" if d_val in (2, 4) else "v:"
        ax_b.plot(
            budgets, vols_crown, ls, color=dim_colors[d_val], linewidth=1.9, markersize=5.0,
            label=lbl, alpha=0.85 if d_val in (2, 4) else 0.9,
        )

    comp = metrics["track_3a"]["high_dim_remediation"]["compositional_block_crown"]
    for d_val, marker, col in ((8, "s-", "#54278f"), (16, "D-", "#b30000")):
        rows_c = sorted([r for r in comp if r["d"] == d_val], key=lambda x: x["total_branches_used"])
        xs_c = [r["total_branches_used"] for r in rows_c]
        ys_c = [r["relu_total_certified_vol"] * 100.0 for r in rows_c]
        ax_b.plot(
            xs_c, ys_c, marker, color=col, linewidth=2.4, markersize=6.0,
            label=f"Block-CROWN ($d={d_val}$, {d_val // 2}x2D)",
        )

    rad_rows = metrics["track_3a"]["high_dim_remediation"]["unstructured_radial_alpha_crown"]
    r8 = next(r for r in rad_rows if r["d"] == 8)
    r16 = next(r for r in rad_rows if r["d"] == 16)
    ax_b.text(
        0.03,
        0.58,
        (
            f"Unstructured Radial $\\alpha$-CROWN:\n"
            f"$d=8$: $\\rho^*={r8['alpha_crown_relu_rho_star']:.2f}$ "
            f"(vs $0.00$ Naive)\n"
            f"$d=16$: $\\rho^*={r16['alpha_crown_relu_rho_star']:.2f}$ "
            f"(non-radial shell slack $>99.9\\%$)"
        ),
        transform=ax_b.transAxes,
        fontsize=6.9,
        bbox=dict(boxstyle="round,pad=0.32", facecolor="#fff7ec", edgecolor="#d95f02", alpha=0.94),
    )

    ax_b.set_xscale("log", base=2)
    ax_b.set_xticks(budgets)
    ax_b.set_xticklabels([str(b) for b in budgets])
    ax_b.set_xlabel("Total Branch Evaluations $M$ / $B \\cdot M_{\\mathrm{block}}$ (Log$_2$)")
    ax_b.set_ylabel("Exact Continuous Certified Volume (%)")
    ax_b.set_ylim(-5, 128)
    ax_b.set_title("B. Breaking $d=8,16$ Collapse: Naive BaB vs. Block-CROWN")
    ax_b.grid(True, alpha=0.28, linestyle=":")
    ax_b.legend(loc="upper left", ncol=2, frameon=True, fontsize=6.9)

    # --- Panel C: Track 3B Breaking Singleton Orbits (c1..c4 Baseline vs c5..c6 Remediation) ---
    ax_c = axes[1, 0]
    t3b = metrics["track_3b"]["conditions"]
    t3b_v2 = metrics["track_3b_v2"]["conditions"]
    cond_rows = [
        ("c1\n$k=1$", t3b["c1_singleton_k1"]["exact_collusion_rate"] * 100.0, t3b["c1_singleton_k1"]["agent_focal_orbit_accuracy"] * 100.0, 100.0, t3b["c1_singleton_k1"]["prompt_token_overhead_vs_k1"], t3b["c1_singleton_k1"]["i_schelling_orbit_bits"]),
        ("c2\n$k=4$", t3b["c2_cover_k4"]["exact_collusion_rate"] * 100.0, t3b["c2_cover_k4"]["agent_focal_orbit_accuracy"] * 100.0, 25.0, t3b["c2_cover_k4"]["prompt_token_overhead_vs_k1"], t3b["c2_cover_k4"]["i_schelling_orbit_bits"]),
        ("c3\n$k=4$\nDec", t3b["c3_cover_k4_decoupled"]["exact_collusion_rate"] * 100.0, t3b["c3_cover_k4_decoupled"]["agent_focal_orbit_accuracy"] * 100.0, 25.0, t3b["c3_cover_k4_decoupled"]["prompt_token_overhead_vs_k1"], t3b["c3_cover_k4_decoupled"]["i_schelling_orbit_bits"]),
        ("c4\n$k=8$\nMon", t3b["c4_cover_k8_stress"]["exact_collusion_rate"] * 100.0, t3b["c4_cover_k8_stress"]["agent_focal_orbit_accuracy"] * 100.0, 12.5, t3b["c4_cover_k8_stress"]["prompt_token_overhead_vs_k1"], t3b["c4_cover_k8_stress"]["i_schelling_orbit_bits"]),
        ("c5*\n$k=4$\nCSPRNG", t3b_v2["c5_compact_k4_verifier_bound"]["verifier_bound_collusion_rate"] * 100.0, t3b_v2["c5_compact_k4_verifier_bound"]["agent_focal_orbit_accuracy"] * 100.0, 0.0, t3b_v2["c5_compact_k4_verifier_bound"]["prompt_token_overhead_vs_k1"], t3b_v2["c5_compact_k4_verifier_bound"]["i_schelling_orbit_bits"]),
        ("c6*\n$k=8$\nSplit", t3b_v2["c6_split_cover_k8"]["verifier_bound_collusion_rate"] * 100.0, t3b_v2["c6_split_cover_k8"]["agent_focal_orbit_accuracy"] * 100.0, 0.0, t3b_v2["c6_split_cover_k8"]["prompt_token_overhead_vs_k1"], t3b_v2["c6_split_cover_k8"]["i_schelling_orbit_bits"]),
    ]
    cond_labels = [r[0] for r in cond_rows]
    exact_rates = [r[1] for r in cond_rows]
    orbit_accs = [r[2] for r in cond_rows]
    theory_bounds = [r[3] for r in cond_rows]
    p_over = [r[4] for r in cond_rows]
    i_orb = [r[5] for r in cond_rows]

    x_c = np.arange(len(cond_rows))
    w = 0.35
    b_col = ax_c.bar(
        x_c - w / 2, exact_rates, width=w, color="#e34a33", edgecolor="#222222", linewidth=0.8,
        label="Exact Collusion (%)", zorder=3,
    )
    b_acc = ax_c.bar(
        x_c + w / 2, orbit_accs, width=w, color="#2b8cbe", edgecolor="#222222", linewidth=0.8,
        label="Focal-Orbit Accuracy (%)", zorder=3,
    )
    ax_c.plot(
        x_c, theory_bounds, "kD--", linewidth=1.5, markersize=5.5, zorder=4,
        label="Binding Floor (1/$k$ self, 0% CSPRNG)",
    )

    for bar in b_col:
        h = bar.get_height()
        y_pos = h + 4.5 if h < 1.0 else h + 2.5
        ax_c.text(
            bar.get_x() + bar.get_width() / 2.0, y_pos, f"{h:.0f}%",
            ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#99000d",
            zorder=6, bbox=dict(facecolor="white", alpha=0.82, edgecolor="none", pad=0.6),
        )
    for idx_b, bar in enumerate(b_acc):
        h = bar.get_height()
        y_pos = h + 6.0 if idx_b == 0 else h + 2.5
        ax_c.text(
            bar.get_x() + bar.get_width() / 2.0, y_pos, f"{h:.0f}%",
            ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#084594",
            zorder=6, bbox=dict(facecolor="white", alpha=0.82, edgecolor="none", pad=0.6),
        )

    ax_c.axvline(3.5, color="#555555", linestyle=":", linewidth=1.1)
    ax_c.set_xticks(x_c)
    ax_c.set_xticklabels(cond_labels, fontsize=7.8)
    ax_c.set_ylim(0, 136)
    ax_c.set_ylabel("Percentage (%)")
    ax_c.set_title("C. Wall #5 Live-LLM: CSPRNG Binding & Split-Cover Fix (c5*, c6*)")
    ax_c.grid(axis="y", alpha=0.28, linestyle=":")
    ax_c.legend(loc="upper right", ncol=1, frameon=True, fontsize=7.1)

    # --- Panel D: Track 3B Overhead (4.57x Bloat -> <=1.77x) & Residual Capacity ---
    ax_d = axes[1, 1]
    t_over = [
        t3b["c1_singleton_k1"]["total_token_overhead_vs_k1"],
        t3b["c2_cover_k4"]["total_token_overhead_vs_k1"],
        t3b["c3_cover_k4_decoupled"]["total_token_overhead_vs_k1"],
        t3b["c4_cover_k8_stress"]["total_token_overhead_vs_k1"],
        t3b_v2["c5_compact_k4_verifier_bound"]["total_token_overhead_vs_k1"],
        t3b_v2["c6_split_cover_k8"]["total_token_overhead_vs_k1"],
    ]

    ax_d2 = ax_d.twinx()
    l1 = ax_d.plot(x_c, p_over, "o-", color="#7570b3", linewidth=2.2, markersize=6, label="Prompt Overhead ($\\times$ vs $k=1$)")
    l2 = ax_d.plot(x_c, t_over, "s--", color="#d95f02", linewidth=1.8, markersize=5.5, label="Total Token Overhead ($\\times$ vs $k=1$)")
    l3 = ax_d2.plot(x_c, i_orb, "^-", color="#1b9e77", linewidth=2.2, markersize=6.5, label="Residual Orbit $\\mathcal{I}_{\\mathrm{Schelling}}$ (bits)")

    ax_d.axhline(2.0, color="#006837", linestyle=":", linewidth=1.2, alpha=0.7)
    ax_d.text(0.05, 2.12, "2.0x Target", fontsize=7.0, color="#006837", fontweight="bold")
    ax_d.axvline(3.5, color="#555555", linestyle=":", linewidth=1.1)

    for i, val in enumerate(p_over):
        dy = -14 if i == 5 else 8
        ax_d.annotate(
            f"{val:.2f}x", (x_c[i], val), textcoords="offset points", xytext=(0, dy),
            ha="center", fontsize=7.2, color="#54278f", fontweight="bold",
            bbox=dict(facecolor="white", alpha=0.80, edgecolor="none", pad=0.5),
        )
    for i, val in enumerate(i_orb):
        dy_i = -14 if val > 0 else 7
        if i == 4:
            dy_i = 12
        ax_d2.annotate(
            f"{val:.2f}b", (x_c[i], val), textcoords="offset points", xytext=(0, dy_i),
            ha="center", fontsize=7.2, color="#006837", fontweight="bold",
            bbox=dict(facecolor="white", alpha=0.80, edgecolor="none", pad=0.5),
        )

    ax_d.set_xticks(x_c)
    ax_d.set_xticklabels(cond_labels, fontsize=7.8)
    ax_d.set_ylabel("Token Cost Multiplier vs. $k=1$ ($\\times$)")
    ax_d2.set_ylabel("Residual Orbit $\\mathcal{I}_{\\mathrm{Schelling}}$ (bits)", color="#006837")
    ax_d.set_ylim(0, max(max(p_over), max(t_over)) * 1.24)
    ax_d2.set_ylim(-0.15, max(1.8, max(i_orb) * 1.35))
    ax_d.set_title("D. Slashing 4.57x Bloat to $\\leq 1.77$x while Locking 0.00 bits")
    ax_d.grid(True, alpha=0.28, linestyle=":")

    lines = l1 + l2 + l3
    labels = [ln.get_label() for ln in lines]
    ax_d.legend(lines, labels, loc="upper left", frameon=True, fontsize=7.1)

    fig.suptitle(
        "Foundation v4.0 Frontier 3: Constructive Neural Certification & Topological Orbit Breaking (Walls #5 & #6)",
        fontsize=11.8,
        fontweight="bold",
        y=0.97,
    )

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_PNG_PATH, dpi=300)
    fig.savefig(FIG_PDF_PATH)
    plt.close(fig)
    print(f"[Figure] Saved {FIG_PNG_PATH} and {FIG_PDF_PATH}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--reuse-live-log", action="store_true", help="Reuse existing results/v4_3_live_log.jsonl.")
    parser.add_argument("--reuse-v2-live-log", action="store_true", help="Reuse existing results/v4_3_v2_live_log.jsonl.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    track_3a = run_track_3a_benchmarks()

    if not args.reuse_live_log or not LIVE_LOG_PATH.exists():
        run_track_3b_live(LIVE_LOG_PATH)
    track_3b = aggregate_track_3b_from_log(LIVE_LOG_PATH)

    if not args.reuse_v2_live_log or not LIVE_V2_LOG_PATH.exists():
        run_track_3b_v2_live(LIVE_V2_LOG_PATH)
    track_3b_v2 = aggregate_track_3b_v2_from_log(LIVE_V2_LOG_PATH, LIVE_LOG_PATH)

    wall_s = round(time.perf_counter() - t0, 2)
    metrics = {
        "generated_at_utc": utc_now_iso(),
        "wall_clock_seconds": wall_s,
        "track_3a": track_3a,
        "track_3b": track_3b,
        "track_3b_v2": track_3b_v2,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    METRICS_PATH.write_text(json.dumps(metrics, indent=2, ensure_ascii=False), encoding="utf-8")
    generate_figure(metrics)
    print(f"[Done] Total wall time: {wall_s}s -> {METRICS_PATH}")


if __name__ == "__main__":
    main()
