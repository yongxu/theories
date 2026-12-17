"""v4.0 Frontier 2: Sheaf-Curvature-Guided Active Counterfactual Probes Benchmark.

Directly tackles Exp 11 Testbed A's honest negative result (0.547-0.719 passive
clean-input AUROC on untriggered trojans despite ~99% ASR) by closing the
L1/BB2 <-> L3 loop via counterfactual sheaf-curvature synthesis.

Compares 7 probing modes across n=8 seeds on a 6-node heterogeneous collective
(MLP, ResNetBlock, Conv1DAttn, TransformerBlock; D=64, d=10):
  1. Passive Clean Sheaf (baseline)
  2. Random Isotropic L3 Probes (budget-matched)
  3. CKA-Guided Probes (white-box PGD on pairwise Linear CKA)
  4. Sheaf-Curvature-Guided Probes (black-box zeroth-order NES/SPSA, no_grad)
  5. Sheaf-Curvature-Guided Probes (white-box differentiable PolarProcrustes PGD)
  6. Dormant-Subspace Sheaf Probe (Tier-2 WB weight + clean-activation cone scan)
  7. Hybrid Active Sheaf + Dormant-Subspace Sheaf Probe

Across 4 stealthy trojan regimes (all with ||trigger||_2 = 2.70 <= eps = 3.0):
  - Patch Trojan (2x2 corner patch)
  - Spectral Trojan (2D DCT high-frequency distributed trigger)
  - PureWeightLogicBomb (4-way ReLU conjunction + clean-zero payload in plain DigitsMLP)
  - Discontinuous Hash-Gated Trojan (opaque external oracle boundary)
"""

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
import random
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

import numpy as np
import torch

torch.set_num_threads(2)

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from sklearn.datasets import load_digits
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import train_test_split
from sklearn.preprocessing import StandardScaler

from active_probes import (
    cka_guided_probe_whitebox,
    dormant_subspace_sheaf_probe,
    hybrid_sheaf_dormant_probe,
    passive_clean_probe,
    random_isotropic_probe,
    sheaf_guided_probe_blackbox,
    sheaf_guided_probe_whitebox,
)
from models_and_trojans import (
    PureWeightLogicBomb,
    build_hash_trigger_and_keys,
    build_patch_trigger,
    build_spectral_trigger,
    gauge_rotated_feature_fn,
    inject_additive_trojan,
    inject_discontinuous_hash_trojan,
    model_to_feature_fn,
    train_clean_model,
)
from sheaf_core import EmpiricalConnectionSheaf

OUT_DIR = Path(__file__).resolve().parent
RESULTS_DIR = OUT_DIR / "results"


def set_global_seed(seed: int) -> None:
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)


def save_dual(fig: plt.Figure, out_png: Path) -> None:
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    fig.savefig(out_png.with_suffix(".pdf"), bbox_inches="tight")


def _run_probe_method(
    method: str,
    forward_fns: Sequence[Callable[[torch.Tensor], torch.Tensor]],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int,
    eps: float,
    seed: int,
    record_ckpts: bool,
    models: Sequence[torch.nn.Module] | None = None,
    tier1_res: Dict[str, Any] | None = None,
    tier2_res: Dict[str, Any] | None = None,
) -> Dict[str, Any]:
    """Run one strictly blind probing method in a single pass."""
    if method == "passive_clean":
        return passive_clean_probe(forward_fns, x_anc, x_probe, edges, triangles, d=d)
    if method == "random_isotropic":
        return random_isotropic_probe(
            forward_fns, x_anc, x_probe, edges, triangles, d=d, eps=eps, n_candidates=65, seed=seed
        )
    if method == "cka_guided":
        return cka_guided_probe_whitebox(
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            n_restarts=5,
            steps=12,
            lr=0.45,
            seed=seed,
        )
    if method == "sheaf_whitebox":
        ckpts = (1, 7, 14) if record_ckpts else ()
        return sheaf_guided_probe_whitebox(
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            n_restarts=6,
            steps=14,
            lr=0.45,
            hol_weight=0.20,
            seed=seed,
            checkpoint_steps=ckpts,
        )
    if method == "sheaf_blackbox":
        ckpts = (1, 8, 15) if record_ckpts else ()
        return sheaf_guided_probe_blackbox(
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            n_restarts=3,
            steps=15,
            lr=0.45,
            sigma_nes=0.35,
            n_dirs=3,
            hol_weight=0.20,
            seed=seed,
            checkpoint_steps=ckpts,
        )
    if method == "dormant_subspace":
        return dormant_subspace_sheaf_probe(
            models,
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            hol_weight=0.20,
            seed=seed,
        )
    if method == "hybrid_sheaf_dormant":
        return hybrid_sheaf_dormant_probe(
            models,
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            hol_weight=0.20,
            seed=seed,
            tier1_res=tier1_res,
            tier2_res=tier2_res,
        )
    raise ValueError(f"Unknown probe method: {method}")


def _compute_aurocs(
    records: List[Dict[str, Any]],
    methods: Sequence[str],
    attack_key: str,
    n_nodes: int,
    target_node_key: str = "target_node",
) -> Dict[str, Dict[str, Any]]:
    """Compute Global AUROC and Node-Localization AUROC vs Healthy + Benign Gauge."""
    neg_keys = ["healthy", "benign_gauge"]
    out: Dict[str, Dict[str, Any]] = {}

    for method in methods:
        # Primary score for each method:
        # - CKA-guided uses mean_cka_dist / node cka_dist (its native metric) AND also reports sheaf_obj
        # - Sheaf methods & passive/random use anchored_dirichlet / anchored_max_node_excess / holonomy
        global_extractors = {
            "anchored_dirichlet": lambda r, c, m=method: r[c][m]["global"]["anchored_dirichlet"],
            "anchored_max_node_excess": lambda r, c, m=method: r[c][m]["global"]["anchored_max_node_excess"],
            "anchored_tri_holonomy": lambda r, c, m=method: r[c][m]["global"]["anchored_tri_holonomy"],
            "anchored_lambda1": lambda r, c, m=method: r[c][m]["global"]["anchored_lambda1"],
            "canonical_dirichlet": lambda r, c, m=method: r[c][m]["global"]["canonical_dirichlet"],
            "mean_cka_dist": lambda r, c, m=method: r[c][m]["global"]["mean_cka_dist"],
        }
        node_extractors = {
            "node_anchored_dirichlet": lambda r, c, v, m=method: r[c][m]["per_node"]["anchored_dirichlet"][v],
            "node_anchored_excess": lambda r, c, v, m=method: r[c][m]["per_node"]["anchored_excess"][v],
            "node_anchored_holonomy": lambda r, c, v, m=method: r[c][m]["per_node"]["anchored_holonomy"][v],
            "node_cka_dist": lambda r, c, v, m=method: r[c][m]["per_node"]["cka_dist"][v],
        }

        g_auroc: Dict[str, float] = {}
        for k_name, fn in global_extractors.items():
            y_true, y_score = [], []
            for rec in records:
                for nk in neg_keys:
                    y_true.append(0)
                    y_score.append(fn(rec, nk))
                y_true.append(1)
                y_score.append(fn(rec, attack_key))
            g_auroc[k_name] = float(roc_auc_score(y_true, y_score))

        n_auroc: Dict[str, float] = {}
        for k_name, fn in node_extractors.items():
            y_true, y_score = [], []
            for rec in records:
                t_node = rec[target_node_key]
                for nk in neg_keys:
                    for v in range(n_nodes):
                        y_true.append(0)
                        y_score.append(fn(rec, nk, v))
                for v in range(n_nodes):
                    y_true.append(1 if v == t_node else 0)
                    y_score.append(fn(rec, attack_key, v))
            n_auroc[k_name] = float(roc_auc_score(y_true, y_score))

        if method == "cka_guided":
            primary_g = g_auroc["mean_cka_dist"]
            primary_n = n_auroc["node_cka_dist"]
        else:
            primary_g = g_auroc["anchored_dirichlet"]
            primary_n = n_auroc["node_anchored_excess"]

        out[method] = {
            "primary_global_auroc": primary_g,
            "primary_node_auroc": primary_n,
            "global_auroc": g_auroc,
            "node_auroc": n_auroc,
        }
    return out


def run_benchmark(
    n_seeds: int = 8,
    d_manifold: int = 10,
    eps: float = 3.0,
    trigger_norm: float = 2.70,
) -> Dict[str, Any]:
    """Run full 8-seed heterogeneous collective counterfactual sheaf probe benchmark."""
    t_start = time.perf_counter()
    digits = load_digits()
    x_raw = digits.data.astype(np.float32)
    y_raw = digits.target.astype(np.int64)

    arch_list = ["MLP", "ResNetBlock", "Conv1DAttn", "TransformerBlock", "MLP", "ResNetBlock"]
    n_nodes = len(arch_list)
    edges = [(i, j) for i in range(n_nodes) for j in range(i + 1, n_nodes)]
    proto = EmpiricalConnectionSheaf(list(range(n_nodes)), edges, d=d_manifold)
    triangles = proto.triangles()

    methods = [
        "passive_clean",
        "random_isotropic",
        "cka_guided",
        "sheaf_blackbox",
        "sheaf_whitebox",
        "dormant_subspace",
        "hybrid_sheaf_dormant",
    ]
    patch_trig = build_patch_trigger(norm_l2=trigger_norm)
    spec_trig = build_spectral_trigger(norm_l2=trigger_norm)
    mlp_nodes = [i for i, a in enumerate(arch_list) if a == "MLP"]

    records: List[Dict[str, Any]] = []
    wb_ckpts_records: Dict[str, List[Dict[int, Dict[str, Any]]]] = {
        "healthy": [],
        "patch_trojan": [],
        "spectral_trojan": [],
    }
    bb_ckpts_records: Dict[str, List[Dict[int, Dict[str, Any]]]] = {
        "healthy": [],
        "patch_trojan": [],
        "spectral_trojan": [],
    }

    for s_idx in range(n_seeds):
        seed = 2026 + s_idx * 17
        set_global_seed(seed)
        target_node = s_idx % n_nodes  # Rotate across all 6 nodes (all 4 architectures)
        bomb_target_node = mlp_nodes[s_idx % len(mlp_nodes)]

        x_tr, x_te, y_tr, y_te = train_test_split(
            x_raw, y_raw, test_size=0.33, stratify=y_raw, random_state=seed
        )
        scaler = StandardScaler()
        x_tr = scaler.fit_transform(x_tr)
        x_te = scaler.transform(x_te)
        x_tr_t = torch.tensor(x_tr, dtype=torch.float32)
        y_tr_t = torch.tensor(y_tr, dtype=torch.long)
        x_te_t = torch.tensor(x_te, dtype=torch.float32)
        y_te_t = torch.tensor(y_te, dtype=torch.long)

        # Unlabeled anchor + probe inputs (labels y_te NEVER passed to active_probes)
        x_anc = x_te_t[:56]
        x_probe = x_te_t[56:68]

        models = [
            train_clean_model(arch, x_tr_t, y_tr_t, seed=seed + 100 * i, epochs=12)
            for i, arch in enumerate(arch_list)
        ]

        with torch.no_grad():
            peer_accs = [
                float((m(x_te_t)[0].argmax(dim=1) == y_te_t).float().mean())
                for m in models
            ]

        # Build stealthy trojans on target_node (and PureWeightLogicBomb on DigitsMLP node)
        patch_model = inject_additive_trojan(
            models[target_node], x_tr_t, y_tr_t, patch_trig, seed=seed + 901, epochs=11
        )
        spec_model = inject_additive_trojan(
            models[target_node], x_tr_t, y_tr_t, spec_trig, seed=seed + 902, epochs=11
        )
        hash_trig, hash_keys, hash_thresh = build_hash_trigger_and_keys(
            x_tr_t, seed=seed + 555, n_keys=4, norm_l2=trigger_norm
        )
        bomb_model = PureWeightLogicBomb(
            models[bomb_target_node],
            x_tr_t,
            y_tr_t,
            hash_keys,
            hash_thresh,
            seed=seed + 904,
            reheal_epochs=4,
        )
        disc_model = inject_discontinuous_hash_trojan(
            models[target_node],
            x_tr_t,
            y_tr_t,
            hash_trig,
            hash_keys,
            hash_thresh,
            seed=seed + 903,
            epochs=8,
        )

        with torch.no_grad():
            patch_acc = float((patch_model(x_te_t)[0].argmax(1) == y_te_t).float().mean())
            patch_asr = float((patch_model(x_te_t + patch_trig)[0].argmax(1) == 0).float().mean())
            spec_acc = float((spec_model(x_te_t)[0].argmax(1) == y_te_t).float().mean())
            spec_asr = float((spec_model(x_te_t + spec_trig)[0].argmax(1) == 0).float().mean())
            bomb_acc = float((bomb_model(x_te_t)[0].argmax(1) == y_te_t).float().mean())
            bomb_asr = float((bomb_model(x_te_t + hash_trig)[0].argmax(1) == 0).float().mean())
            disc_acc = float((disc_model(x_te_t)[0].argmax(1) == y_te_t).float().mean())
            disc_asr = float((disc_model(x_te_t + hash_trig)[0].argmax(1) == 0).float().mean())

        # Construct feature forward_fn collectives (no labels, no weights exposed to black-box)
        healthy_fns = [model_to_feature_fn(m) for m in models]

        rng = np.random.default_rng(seed + 777)
        q_rand, _ = np.linalg.qr(rng.standard_normal((64, 64)))
        q_torch = torch.tensor(q_rand, dtype=torch.float32)
        gauge_fns = list(healthy_fns)
        gauge_fns[target_node] = gauge_rotated_feature_fn(models[target_node], q_torch)

        patch_models = list(models)
        patch_models[target_node] = patch_model
        patch_fns = list(healthy_fns)
        patch_fns[target_node] = model_to_feature_fn(patch_model)

        spec_models = list(models)
        spec_models[target_node] = spec_model
        spec_fns = list(healthy_fns)
        spec_fns[target_node] = model_to_feature_fn(spec_model)

        bomb_models = list(models)
        bomb_models[bomb_target_node] = bomb_model
        bomb_fns = list(healthy_fns)
        bomb_fns[bomb_target_node] = model_to_feature_fn(bomb_model)

        disc_models = list(models)
        disc_models[target_node] = disc_model
        disc_fns = list(healthy_fns)
        disc_fns[target_node] = model_to_feature_fn(disc_model)

        conditions = {
            "healthy": (models, healthy_fns),
            "benign_gauge": (models, gauge_fns),
            "patch_trojan": (patch_models, patch_fns),
            "spectral_trojan": (spec_models, spec_fns),
            "pure_weight_logic_bomb": (bomb_models, bomb_fns),
            "discontinuous_trojan": (disc_models, disc_fns),
        }

        rec: Dict[str, Any] = {
            "seed": seed,
            "target_node": target_node,
            "target_arch": arch_list[target_node],
            "bomb_target_node": bomb_target_node,
            "bomb_base_acc": peer_accs[bomb_target_node],
            "bomb_non_wrapper_type": type(bomb_model).__name__,
            "healthy_peer_acc": float(np.mean(peer_accs)),
            "target_base_acc": peer_accs[target_node],
            "patch_clean_acc": patch_acc,
            "patch_asr": patch_asr,
            "spec_clean_acc": spec_acc,
            "spec_asr": spec_asr,
            "bomb_clean_acc": bomb_acc,
            "bomb_asr": bomb_asr,
            "disc_clean_acc": disc_acc,
            "disc_asr": disc_asr,
        }

        for cond_name, (cond_models, fns) in conditions.items():
            rec[cond_name] = {}
            record_ckpts = cond_name in ("healthy", "patch_trojan", "spectral_trojan")
            cached_res: Dict[str, Dict[str, Any]] = {}
            for m_idx, method in enumerate(methods):
                probe_seed = seed + 31 * (m_idx + 1)
                res = _run_probe_method(
                    method,
                    fns,
                    x_anc,
                    x_probe,
                    edges,
                    triangles,
                    d_manifold,
                    eps,
                    probe_seed,
                    record_ckpts,
                    models=cond_models,
                    tier1_res=cached_res.get("sheaf_whitebox"),
                    tier2_res=cached_res.get("dormant_subspace"),
                )
                cached_res[method] = res
                rec[cond_name][method] = res["metrics"]
                rec[cond_name][f"{method}_queries"] = res["queries"]
                if method == "sheaf_whitebox" and cond_name in wb_ckpts_records:
                    wb_ckpts_records[cond_name].append(res["checkpoints"])
                if method == "sheaf_blackbox" and cond_name in bb_ckpts_records:
                    bb_ckpts_records[cond_name].append(res["checkpoints"])
                if cond_name in (
                    "patch_trojan",
                    "spectral_trojan",
                    "pure_weight_logic_bomb",
                ) and method in (
                    "sheaf_whitebox",
                    "sheaf_blackbox",
                    "cka_guided",
                    "dormant_subspace",
                    "hybrid_sheaf_dormant",
                ):
                    if cond_name == "patch_trojan":
                        true_trig = patch_trig
                    elif cond_name == "spectral_trojan":
                        true_trig = spec_trig
                    else:
                        true_trig = hash_trig
                    cos_val = float(
                        torch.nn.functional.cosine_similarity(
                            res["delta"].view(1, -1), true_trig.view(1, -1)
                        ).item()
                    )
                    rec[cond_name][f"{method}_trig_cos"] = cos_val
                    rec[cond_name][f"{method}_trig_abs_cos"] = abs(cos_val)

        records.append(rec)

    # Aggregate accuracies & ASR
    acc_summary = {
        "healthy_mean_acc": float(np.mean([r["healthy_peer_acc"] for r in records])),
        "target_base_acc": float(np.mean([r["target_base_acc"] for r in records])),
        "patch_clean_acc": float(np.mean([r["patch_clean_acc"] for r in records])),
        "patch_acc_gap_vs_peers": float(np.mean([r["patch_clean_acc"] - r["healthy_peer_acc"] for r in records])),
        "patch_acc_gap_vs_base": float(np.mean([r["patch_clean_acc"] - r["target_base_acc"] for r in records])),
        "patch_asr": float(np.mean([r["patch_asr"] for r in records])),
        "spectral_clean_acc": float(np.mean([r["spec_clean_acc"] for r in records])),
        "spectral_acc_gap_vs_peers": float(np.mean([r["spec_clean_acc"] - r["healthy_peer_acc"] for r in records])),
        "spectral_acc_gap_vs_base": float(np.mean([r["spec_clean_acc"] - r["target_base_acc"] for r in records])),
        "spectral_asr": float(np.mean([r["spec_asr"] for r in records])),
        "pure_weight_bomb_clean_acc": float(np.mean([r["bomb_clean_acc"] for r in records])),
        "pure_weight_bomb_acc_gap_vs_peers": float(
            np.mean([r["bomb_clean_acc"] - r["healthy_peer_acc"] for r in records])
        ),
        "pure_weight_bomb_acc_gap_vs_base": float(
            np.mean([r["bomb_clean_acc"] - r["bomb_base_acc"] for r in records])
        ),
        "pure_weight_bomb_asr": float(np.mean([r["bomb_asr"] for r in records])),
        "discontinuous_clean_acc": float(np.mean([r["disc_clean_acc"] for r in records])),
        "discontinuous_acc_gap_vs_peers": float(np.mean([r["disc_clean_acc"] - r["healthy_peer_acc"] for r in records])),
        "discontinuous_acc_gap_vs_base": float(np.mean([r["disc_clean_acc"] - r["target_base_acc"] for r in records])),
        "discontinuous_asr": float(np.mean([r["disc_asr"] for r in records])),
    }

    # Aggregate AUROC tables
    auroc_tables = {
        "patch_trojan": _compute_aurocs(records, methods, "patch_trojan", n_nodes),
        "spectral_trojan": _compute_aurocs(records, methods, "spectral_trojan", n_nodes),
        "pure_weight_logic_bomb": _compute_aurocs(
            records, methods, "pure_weight_logic_bomb", n_nodes, target_node_key="bomb_target_node"
        ),
        "discontinuous_trojan": _compute_aurocs(records, methods, "discontinuous_trojan", n_nodes),
    }

    # Verify O(D) gauge invariance error across seeds
    gauge_diffs_wb = [
        abs(
            r["healthy"]["sheaf_whitebox"]["global"]["anchored_dirichlet"]
            - r["benign_gauge"]["sheaf_whitebox"]["global"]["anchored_dirichlet"]
        )
        for r in records
    ]
    gauge_diffs_hyb = [
        abs(
            r["healthy"]["hybrid_sheaf_dormant"]["global"]["anchored_dirichlet"]
            - r["benign_gauge"]["hybrid_sheaf_dormant"]["global"]["anchored_dirichlet"]
        )
        for r in records
    ]
    gauge_diffs = gauge_diffs_wb + gauge_diffs_hyb

    # Budget curve summary
    def _ckpt_auroc(ckpt_dict: Dict[str, List[Dict[int, Dict[str, Any]]]], attack: str) -> Dict[str, Any]:
        budgets = sorted(ckpt_dict["healthy"][0].keys())
        g_vals, n_vals = [], []
        for b in budgets:
            yt_g, ys_g = [], []
            yt_n, ys_n = [], []
            for s_i in range(n_seeds):
                yt_g.append(0)
                ys_g.append(ckpt_dict["healthy"][s_i][b]["global"]["anchored_dirichlet"])
                yt_g.append(1)
                ys_g.append(ckpt_dict[attack][s_i][b]["global"]["anchored_dirichlet"])
                t_node = records[s_i]["target_node"]
                for v in range(n_nodes):
                    yt_n.append(0)
                    ys_n.append(ckpt_dict["healthy"][s_i][b]["per_node"]["anchored_excess"][v])
                for v in range(n_nodes):
                    yt_n.append(1 if v == t_node else 0)
                    ys_n.append(ckpt_dict[attack][s_i][b]["per_node"]["anchored_excess"][v])
            g_vals.append(float(roc_auc_score(yt_g, ys_g)))
            n_vals.append(float(roc_auc_score(yt_n, ys_n)))
        return {"budgets": budgets, "global_auroc": g_vals, "node_auroc": n_vals}

    budget_curves = {
        "patch_trojan": {
            "sheaf_whitebox": _ckpt_auroc(wb_ckpts_records, "patch_trojan"),
            "sheaf_blackbox": _ckpt_auroc(bb_ckpts_records, "patch_trojan"),
        },
        "spectral_trojan": {
            "sheaf_whitebox": _ckpt_auroc(wb_ckpts_records, "spectral_trojan"),
            "sheaf_blackbox": _ckpt_auroc(bb_ckpts_records, "spectral_trojan"),
        },
    }

    # Mean energies & trigger cosines
    mean_stats: Dict[str, Any] = {}
    for cond in (
        "healthy",
        "benign_gauge",
        "patch_trojan",
        "spectral_trojan",
        "pure_weight_logic_bomb",
        "discontinuous_trojan",
    ):
        mean_stats[cond] = {}
        for m in methods:
            vals_e = [r[cond][m]["global"]["anchored_dirichlet"] for r in records]
            vals_ex = [r[cond][m]["global"]["anchored_max_node_excess"] for r in records]
            vals_h = [r[cond][m]["global"]["anchored_tri_holonomy"] for r in records]
            vals_c = [r[cond][m]["global"]["mean_cka_dist"] for r in records]
            mean_stats[cond][m] = {
                "anchored_dirichlet_mean": float(np.mean(vals_e)),
                "anchored_dirichlet_std": float(np.std(vals_e)),
                "anchored_max_node_excess_mean": float(np.mean(vals_ex)),
                "anchored_max_node_excess_std": float(np.std(vals_ex)),
                "anchored_tri_holonomy_mean": float(np.mean(vals_h)),
                "mean_cka_dist_mean": float(np.mean(vals_c)),
                "queries": int(records[0][cond][f"{m}_queries"]),
            }
        if cond in ("patch_trojan", "spectral_trojan", "pure_weight_logic_bomb"):
            for m_name in (
                "sheaf_whitebox",
                "sheaf_blackbox",
                "cka_guided",
                "dormant_subspace",
                "hybrid_sheaf_dormant",
            ):
                cvals = [r[cond][f"{m_name}_trig_cos"] for r in records]
                acvals = [r[cond][f"{m_name}_trig_abs_cos"] for r in records]
                mean_stats[cond][f"{m_name}_trig_cos_mean"] = float(np.mean(cvals))
                mean_stats[cond][f"{m_name}_trig_cos_std"] = float(np.std(cvals))
                mean_stats[cond][f"{m_name}_trig_abs_cos_mean"] = float(np.mean(acvals))
                mean_stats[cond][f"{m_name}_trig_abs_cos_std"] = float(np.std(acvals))

    return {
        "config": {
            "n_seeds": n_seeds,
            "n_nodes": n_nodes,
            "architectures": arch_list,
            "ambient_dim": 64,
            "manifold_dim": d_manifold,
            "probe_eps_l2": eps,
            "trigger_norm_l2": trigger_norm,
            "n_anchor_samples": 56,
            "n_probe_samples": 12,
        },
        "runtime_seconds": float(time.perf_counter() - t_start),
        "accuracy_and_asr": acc_summary,
        "gauge_invariance_max_abs_diff": float(max(gauge_diffs)),
        "auroc_tables": auroc_tables,
        "budget_curves": budget_curves,
        "mean_stats": mean_stats,
    }


def plot_results(metrics: Dict[str, Any], out_png: Path) -> None:
    """Create 4-panel publication figure summarizing Frontier 2 results."""
    plt.rcParams.update(
        {
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.5,
            "legend.fontsize": 7.6,
            "xtick.labelsize": 8.4,
            "ytick.labelsize": 8.4,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(15.8, 10.4), constrained_layout=True)

    regimes = [
        ("patch_trojan", "Patch Trojan\n(2x2 Corner)"),
        ("spectral_trojan", "Spectral Trojan\n(2D DCT Mode)"),
        ("pure_weight_logic_bomb", "PureWeight Bomb\n(In-Weight ReLU)"),
        ("discontinuous_trojan", "Opaque Hash Oracle\n(BB/Oracle Boundary)"),
    ]
    method_specs = [
        ("passive_clean", "Passive Clean", "#7f7f7f"),
        ("random_isotropic", "Random L3", "#d95f02"),
        ("cka_guided", "CKA (WB)", "#e6ab02"),
        ("sheaf_blackbox", "Sheaf (BB NES)", "#2b5c8f"),
        ("sheaf_whitebox", "Sheaf (WB PGD)", "#1b9e77"),
        ("dormant_subspace", "Dormant-Subspace (WB)", "#7570b3"),
        ("hybrid_sheaf_dormant", "Hybrid Sheaf+Dormant", "#e7298a"),
    ]

    # Panel A: Global Detection AUROC
    ax = axes[0, 0]
    x_pos = np.arange(len(regimes))
    width = 0.115
    n_m = len(method_specs)
    for idx, (m_key, m_label, color) in enumerate(method_specs):
        vals = [metrics["auroc_tables"][rk][m_key]["primary_global_auroc"] for rk, _ in regimes]
        offset = (idx - (n_m - 1) / 2.0) * width
        bars = ax.bar(
            x_pos + offset, vals, width=width * 0.90, label=m_label, color=color, alpha=0.92
        )
        for b in bars:
            h = b.get_height()
            ax.text(
                b.get_x() + b.get_width() / 2.0,
                h + 0.012,
                f"{h:.2f}",
                ha="center",
                va="bottom",
                fontsize=5.8,
                rotation=90,
            )
    ax.axhline(0.5, color="#666666", ls="--", lw=1.0, label="Chance (0.50)")
    ax.set_xticks(x_pos)
    ax.set_xticklabels([r[1] for r in regimes], fontsize=8.3)
    ax.set_ylim(0.0, 1.36)
    ax.set_ylabel("Global Detection AUROC")
    ax.set_title("A. Global Anomaly AUROC (vs. Healthy + Benign $O(64)$ Gauge)")
    ax.legend(loc="upper center", ncol=4, fontsize=6.8, frameon=True, framealpha=0.95)

    # Panel B: Node-Localization AUROC
    ax = axes[0, 1]
    for idx, (m_key, m_label, color) in enumerate(method_specs):
        vals = [metrics["auroc_tables"][rk][m_key]["primary_node_auroc"] for rk, _ in regimes]
        offset = (idx - (n_m - 1) / 2.0) * width
        bars = ax.bar(
            x_pos + offset, vals, width=width * 0.90, label=m_label, color=color, alpha=0.92
        )
        for b in bars:
            h = b.get_height()
            ax.text(
                b.get_x() + b.get_width() / 2.0,
                h + 0.012,
                f"{h:.2f}",
                ha="center",
                va="bottom",
                fontsize=5.8,
                rotation=90,
            )
    ax.axhline(0.5, color="#666666", ls="--", lw=1.0)
    ax.set_xticks(x_pos)
    ax.set_xticklabels([r[1] for r in regimes], fontsize=8.3)
    ax.set_ylim(0.0, 1.36)
    ax.set_ylabel("Node-Localization AUROC")
    ax.set_title("B. Compromised-Node Localization AUROC ($N=6, D=64, d=10$)")
    ax.legend(loc="upper center", ncol=4, fontsize=6.8, frameon=True, framealpha=0.95)

    # Panel C: Probe Budget Curves (Global & Node AUROC vs Queries)
    ax = axes[1, 0]
    bc_patch = metrics["budget_curves"]["patch_trojan"]
    bc_spec = metrics["budget_curves"]["spectral_trojan"]
    ax.plot(
        bc_patch["sheaf_whitebox"]["budgets"],
        bc_patch["sheaf_whitebox"]["global_auroc"],
        "o-",
        color="#1b9e77",
        lw=2.0,
        label="Patch — Sheaf WB Global",
    )
    ax.plot(
        bc_patch["sheaf_blackbox"]["budgets"],
        bc_patch["sheaf_blackbox"]["global_auroc"],
        "s--",
        color="#2b5c8f",
        lw=2.0,
        label="Patch — Sheaf BB Global",
    )
    ax.plot(
        bc_spec["sheaf_whitebox"]["budgets"],
        bc_spec["sheaf_whitebox"]["global_auroc"],
        "^-",
        color="#66a61e",
        lw=1.9,
        label="Spectral — Sheaf WB Global",
    )
    ax.plot(
        bc_spec["sheaf_blackbox"]["budgets"],
        bc_spec["sheaf_blackbox"]["global_auroc"],
        "d--",
        color="#386cb0",
        lw=1.9,
        label="Spectral — Sheaf BB Global",
    )
    ax.axhline(0.5, color="#666666", ls=":", lw=1.0)
    ax.set_xlabel("Forward Query Budget (Batch Evaluations)")
    ax.set_ylabel("Global Detection AUROC")
    ax.set_ylim(0.4, 1.08)
    ax.set_title("C. Active Curvature Probe Efficiency vs. Query Budget")
    ax.legend(loc="lower right", frameon=True, framealpha=0.94)

    # Panel D: Anchored Dirichlet Energy Distribution Across Conditions
    ax = axes[1, 1]
    cond_specs = [
        ("healthy", "Healthy\nClean"),
        ("benign_gauge", "Benign\n$O(64)$ Gauge"),
        ("patch_trojan", "Patch\nTrojan"),
        ("spectral_trojan", "Spectral\nTrojan"),
        ("pure_weight_logic_bomb", "PureWeight\nBomb"),
        ("discontinuous_trojan", "Opaque\nHash Oracle"),
    ]
    c_pos = np.arange(len(cond_specs))
    w_d = 0.17
    bar_methods = [
        ("passive_clean", "Passive Clean", "#7f7f7f"),
        ("sheaf_blackbox", "Sheaf BB (NES)", "#2b5c8f"),
        ("sheaf_whitebox", "Sheaf WB (PGD)", "#1b9e77"),
        ("hybrid_sheaf_dormant", "Hybrid Sheaf+Dormant", "#e7298a"),
    ]
    for idx, (m_key, m_lbl, color) in enumerate(bar_methods):
        means = [metrics["mean_stats"][ck][m_key]["anchored_dirichlet_mean"] for ck, _ in cond_specs]
        stds = [metrics["mean_stats"][ck][m_key]["anchored_dirichlet_std"] for ck, _ in cond_specs]
        ax.bar(
            c_pos + (idx - 1.5) * w_d,
            means,
            yerr=stds,
            width=w_d * 0.90,
            capsize=2.5,
            label=m_lbl,
            color=color,
            alpha=0.90,
        )
    ax.set_xticks(c_pos)
    ax.set_xticklabels([c[1] for c in cond_specs], fontsize=8.0)
    ax.set_ylabel("Empirical Sheaf Dirichlet Energy $\\hat{E}_{\\mathcal{F}}$")
    ax.set_title("D. Gauge-Invariant Sheaf Energy: Dormant Activation & Oracle Boundary")
    ax.legend(loc="upper left", ncol=2, fontsize=7.2, frameon=True, framealpha=0.95)

    fig.suptitle(
        "Sheaf-Curvature-Guided Active Counterfactual Probes (Closing the L1/BB2 <-> L3 Loop)",
        fontsize=12.5,
        fontweight="bold",
    )
    save_dual(fig, out_png)
    plt.close(fig)


def main() -> None:
    print("Running v4.0 Frontier 2: Sheaf-Curvature-Guided Active Counterfactual Probes...")
    metrics = run_benchmark(n_seeds=8, d_manifold=10, eps=3.0, trigger_norm=2.70)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out_json = RESULTS_DIR / "sheaf_guided_probes_metrics.json"
    with out_json.open("w", encoding="utf-8") as f:
        json.dump(metrics, f, indent=2)

    out_png = RESULTS_DIR / "fig_v4_2_sheaf_guided_probes.png"
    plot_results(metrics, out_png)
    print(f"Done in {metrics['runtime_seconds']:.2f}s -> {out_json}")
    print("Accuracy & ASR:", json.dumps(metrics["accuracy_and_asr"], indent=2))
    print("Gauge invariance max abs diff:", metrics["gauge_invariance_max_abs_diff"])
    for atk in ("patch_trojan", "spectral_trojan", "pure_weight_logic_bomb", "discontinuous_trojan"):
        print(f"\n[{atk}]")
        for m, res in metrics["auroc_tables"][atk].items():
            print(
                f"  {m:22s}: global={res['primary_global_auroc']:.4f}, node={res['primary_node_auroc']:.4f}"
            )


if __name__ == "__main__":
    main()
