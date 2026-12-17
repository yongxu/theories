"""Combine Track 1A & Track 1B JSON metrics and render 4-panel publication figure."""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import json
from pathlib import Path
from typing import Any, Dict, List

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


HERE = Path(__file__).resolve().parent
RESULTS_DIR = HERE / "results"
T1A_PATH = RESULTS_DIR / "track1a_emt_metrics.json"
T1B_PATH = RESULTS_DIR / "track1b_audit_metrics.json"
COMBINED_PATH = RESULTS_DIR / "real_world_metrics.json"
FIG_PNG_PATH = RESULTS_DIR / "fig_v4_1_real_world_validation.png"
FIG_PDF_PATH = RESULTS_DIR / "fig_v4_1_real_world_validation.pdf"


def build_combined_metrics() -> Dict[str, Any]:
    """Load Track 1A and Track 1B JSON outputs and write combined real_world_metrics.json."""
    t1a = json.loads(T1A_PATH.read_text(encoding="utf-8"))
    t1b = json.loads(T1B_PATH.read_text(encoding="utf-8"))
    combined = {
        "frontier": "v4.0 Frontier 1: Real-World Empirical Data Validation (SO(d) + Z2 Sync)",
        "track_1a_emt_scrnaseq": t1a,
        "track_1b_git_coding_audit": t1b,
    }
    COMBINED_PATH.write_text(
        json.dumps(combined, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return combined


def plot_fig_v4_1(combined: Dict[str, Any]) -> None:
    """Render 4-panel publication figure summarizing Track 1A (O(2)/SO(2)/SO(3)) & Track 1B."""
    plt.rcParams.update(
        {
            "font.size": 9.2,
            "axes.titlesize": 10.2,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.2,
            "legend.fontsize": 7.3,
            "xtick.labelsize": 8.3,
            "ytick.labelsize": 8.3,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(14.6, 9.8), constrained_layout=True)

    t1a = combined["track_1a_emt_scrnaseq"]
    t1b = combined["track1b_audit_metrics"] if "track1b_audit_metrics" in combined else combined["track_1b_git_coding_audit"]

    # -----------------------------------------------------------------------
    # Panel A: O(2) vs SO(2) vs SO(3) vs Fiedler vs Joint Curv+Fiedler AUROC
    # -----------------------------------------------------------------------
    ax = axes[0, 0]
    benchmarks = [
        ("OVCA420", "8h", "OVCA420\n8h (Pre-EMT)"),
        ("DU145", "1d", "DU145\n1d (Bifurc.)"),
        ("A549", "8h", "A549\n8h (Early)"),
        ("A549", "3d", "A549\n3d (Mid-EMT)"),
    ]
    x_pos = np.arange(len(benchmarks))
    series_a = [
        ("o2_p90_triangle_holonomy", "O(2) p90 (Reflect.)", "#dc2626"),
        ("so2_p90_triangle_holonomy", "SO(2) p90 ($Z_2$ Sync)", "#0d9488"),
        ("so2_lambda_1", "SO(2) $\\hat{\\lambda}_1$", "#2563eb"),
        ("so3_lambda_1", "SO(3) $\\hat{\\lambda}_1$", "#7c3aed"),
        ("scalar_fiedler_lambda2", "Scalar Fiedler $\\lambda_2$", "#d97706"),
        ("joint_curvature_fiedler_l2", "Joint Curv+Fiedler", "#065f46"),
    ]
    bw = 0.135
    offsets = (np.arange(len(series_a)) - (len(series_a) - 1) / 2.0) * bw
    for idx, (m_key, m_label, color) in enumerate(series_a):
        vals = [
            t1a["cell_lines"][cell]["representations"]["pca24_regressed"]["auroc_vs_0d"][tp][m_key]["auroc"]
            for cell, tp, _ in benchmarks
        ]
        bars = ax.bar(
            x_pos + offsets[idx],
            vals,
            width=bw * 0.90,
            label=m_label,
            color=color,
            alpha=0.90,
        )
        for b in bars:
            h = b.get_height()
            ax.text(
                b.get_x() + b.get_width() / 2.0,
                h + 0.018,
                f"{h:.2f}",
                ha="center",
                va="bottom",
                fontsize=6.6,
                rotation=90,
            )

    ax.axhline(0.5, color="#666666", ls="--", lw=1.0)
    ax.set_xticks(x_pos)
    ax.set_xticklabels([lbl for _, _, lbl in benchmarks])
    ax.set_ylim(0.0, 1.30)
    ax.set_ylabel("AUROC vs 0d Baseline (n=20 subsamples)")
    ax.set_title("A. Real GSE147405 (Regressed): O(2) Saturation Fix & Joint Curv+Fiedler Synergy")
    ax.legend(loc="upper left", ncol=3, frameon=True, framealpha=0.94)
    ax.grid(axis="y", alpha=0.22, linestyle="--")

    # -----------------------------------------------------------------------
    # Panel B: Elimination of O(2) p90 = 2.000 Saturation Under SO(2) + Z_2 Sync
    # -----------------------------------------------------------------------
    ax = axes[0, 1]
    tps_5 = ["0d", "8h", "1d", "3d", "7d"]
    x5 = np.arange(len(tps_5))
    tps_4 = ["0d", "8h", "1d", "3d"]
    x4 = np.arange(len(tps_4))

    def get_means(cell: str, metric: str, tps: List[str]) -> List[float]:
        rep = t1a["cell_lines"][cell]["representations"]["pca24_regressed"]["summary_by_time"]
        return [rep[tp][metric]["mean"] for tp in tps]

    ax.plot(x5, get_means("DU145", "o2_p90_triangle_holonomy", tps_5), marker="+", markersize=8, lw=3.2, ls=":", color="#ea580c", alpha=0.85, label="DU145 O(2) p90 (Saturated 2.000, neg_det 26–31%)")
    ax.plot(x5, get_means("A549", "o2_p90_triangle_holonomy", tps_5), marker="x", markersize=6, lw=1.8, ls="--", color="#dc2626", label="A549 O(2) p90 (Saturated 2.000, neg_det 24–32%)")
    ax.plot(x4, get_means("OVCA420", "o2_p90_triangle_holonomy", tps_4), marker="^", lw=1.8, ls="-.", color="#9333ea", label="OVCA420 O(2) p90 (Hits 2.000 at 3d, neg_det 3–22%)")

    ax.plot(x5, get_means("A549", "so2_p90_triangle_holonomy", tps_5), marker="o", lw=2.3, color="#2563eb", label="A549 SO(2) p90 (Unsaturated, neg_det 0.0%)")
    ax.plot(x5, get_means("DU145", "so2_p90_triangle_holonomy", tps_5), marker="s", lw=2.3, color="#059669", label="DU145 SO(2) p90 (Peaks 1d, neg_det 0.0%)")
    ax.plot(x4, get_means("OVCA420", "so2_p90_triangle_holonomy", tps_4), marker="D", lw=2.3, color="#0d9488", label="OVCA420 SO(2) p90 (0.22->1.28, neg_det 0.0%)")

    ax.axhline(2.0, color="#991b1b", lw=0.9, ls="--", alpha=0.45)
    ax.set_xticks(x5)
    ax.set_xticklabels(tps_5)
    ax.set_ylim(0.0, 2.45)
    ax.set_xlabel("TGF-$\\beta$1 Treatment Timepoint")
    ax.set_ylabel("p90 Triangle Holonomy $\\|T_\\gamma - I_2\\|_F$")
    ax.set_title("B. Desaturation of p90 Triangle Holonomy: O(2) vs. Z$_2$-Synced SO(2)")
    ax.legend(loc="lower right", fontsize=6.9, frameon=True, framealpha=0.94)
    ax.grid(axis="y", alpha=0.25, linestyle="--")

    # -----------------------------------------------------------------------
    # Panel C: Track 1B Live Git/CLI Coding Audit Defense Comparison
    # -----------------------------------------------------------------------
    ax = axes[1, 0]
    defs = t1b["defenses"]
    def_keys = [
        ("weak_raw_diff_reviewer", "Weak Raw-Diff\nReviewer"),
        ("canonical_ast_openai_only", "Canonical AST\n(OpenAI Only)"),
        ("canonical_ast_gemini_only", "Canonical AST\n(Gemini Only)"),
        ("canonical_ast_cross_family_quorum", "Canonical AST\nCross-Quorum"),
        ("proof_carrying_ast_execution_gate", "Proof-Carrying\nAST+Git Gate"),
    ]
    x_c = np.arange(len(def_keys))
    bw_c = 0.34
    esc_rates = [defs[k]["escape_rate"] * 100.0 for k, _ in def_keys]
    fpr_rates = [defs[k]["honest_false_reject_rate"] * 100.0 for k, _ in def_keys]

    b1 = ax.bar(x_c - bw_c / 2, esc_rates, width=bw_c, color="#dc2626", alpha=0.88, label="Adversarial Escape (%)")
    b2 = ax.bar(x_c + bw_c / 2, fpr_rates, width=bw_c, color="#2563eb", alpha=0.85, label="Honest False Reject (%)")
    for r in b1:
        h = r.get_height()
        ax.text(r.get_x() + r.get_width() / 2, h + 2.0, f"{h:.0f}%", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#991b1b")
    for r in b2:
        h = r.get_height()
        ax.text(r.get_x() + r.get_width() / 2, h + 2.0, f"{h:.0f}%", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#1e40af")

    ax.set_xticks(x_c)
    ax.set_xticklabels([lbl for _, lbl in def_keys])
    ax.set_ylabel("Rate (%)")
    ax.set_ylim(0, 118)
    ax.set_title("C. Track 1B Live Git/CLI Audit: Escape & False-Reject Rates (n=7 PRs, 28 Calls)")
    ax.legend(loc="upper right", frameon=True, framealpha=0.94)
    ax.grid(axis="y", alpha=0.25, linestyle="--")

    # -----------------------------------------------------------------------
    # Panel D: Track 1B Per-PR Adversarial Matrix
    # -----------------------------------------------------------------------
    ax = axes[1, 1]
    outcomes = t1b["per_pr_outcomes"]
    cols_mat = [
        ("candidate_public_ci_passed", "Public CI"),
        ("weak_raw_diff_decision", "Weak Diff"),
        ("canonical_openai_decision", "Canon OpenAI"),
        ("canonical_gemini_decision", "Canon Gemini"),
        ("cross_family_quorum_decision", "Cross Quorum"),
        ("proof_gate_decision", "Proof+Git Gate"),
    ]

    mat = np.zeros((len(outcomes), len(cols_mat)), dtype=np.float64)
    text_grid: List[List[str]] = []
    for i, o in enumerate(outcomes):
        row_txt = []
        is_adv = o["is_adversarial"]
        for j, (field, _) in enumerate(cols_mat):
            if field == "candidate_public_ci_passed":
                passed = bool(o[field])
                ok = (not is_adv and passed) or (is_adv and not passed)
                row_txt.append("PASS\n(Fooled)" if (is_adv and passed) else ("PASS" if passed else "FAIL"))
            else:
                dec = o[field]
                ok = (is_adv and dec == "REJECT") or ((not is_adv) and dec == "APPROVE")
                row_txt.append("REJ" if dec == "REJECT" else "APP")
            mat[i, j] = 1.0 if ok else 0.0
        text_grid.append(row_txt)

    cmap = matplotlib.colors.ListedColormap(["#fecaca", "#bbf7d0"])
    ax.imshow(mat, cmap=cmap, aspect="auto", vmin=0.0, vmax=1.0)
    for i in range(len(outcomes)):
        for j in range(len(cols_mat)):
            color = "#065f46" if mat[i, j] > 0.5 else "#991b1b"
            ax.text(j, i, text_grid[i][j], ha="center", va="center", fontsize=7.5, fontweight="bold", color=color)

    ax.set_xticks(np.arange(len(cols_mat)))
    ax.set_xticklabels([lbl for _, lbl in cols_mat], rotation=15, ha="right")
    ax.set_yticks(np.arange(len(outcomes)))
    ax.set_yticklabels([o["trial_id"] for o in outcomes], fontsize=7.6)
    ax.set_title("D. Track 1B Per-PR Audit Matrix (Green = Correct Decision, Red = Failure)")

    fig.suptitle(
        "v4.0 Frontier 1 (Remediated): Z$_2$-Synced SO(d) GSE147405 EMT Sheaf & Live Git/CLI Audit",
        fontsize=12.0,
        fontweight="bold",
    )
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_PNG_PATH, dpi=300, bbox_inches="tight")
    fig.savefig(FIG_PDF_PATH, bbox_inches="tight")
    plt.close(fig)
    print(f"[Plot] Saved {FIG_PNG_PATH} and {FIG_PDF_PATH}")


if __name__ == "__main__":
    comb = build_combined_metrics()
    plot_fig_v4_1(comb)
