"""Strictly Blind Active Counterfactual Probe Synthesizers (L1/BB2 <-> L3 Loop).

All functions in this module operate exclusively on:
  - Unlabeled clean input batches `x_anc` and `x_probe`
  - Observable representation maps `forward_fns` (returning penultimate embeddings)
  - Graph topology (`edges`, `triangles`) and manifold dimension `d`

No function here accepts class outputs, supervision signals, structural fault indices,
or synthetic pattern metadata. Both white-box differentiable PGD and black-box
zeroth-order NES/SPSA modes optimize purely geometric sheaf curvature invariants.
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

from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import copy
import math
import torch
import torch.nn as nn

torch.set_num_threads(2)

from sheaf_core import (
    AnchorSheafState,
    build_anchor_sheaf_state,
    compute_batched_cka_distance,
    compute_batched_sheaf_curvature,
    score_collective_anchored_and_canonical,
)

ForwardFn = Callable[[torch.Tensor], torch.Tensor]


def project_l2_ball(deltas: torch.Tensor, eps: float) -> torch.Tensor:
    """Project each perturbation vector along the last dimension onto ||delta||_2 <= eps."""
    norms = deltas.norm(dim=-1, keepdim=True).clamp_min(1e-12)
    scale = torch.clamp(eps / norms, max=1.0)
    return deltas * scale


def _init_spherical_restarts(
    n_restarts: int,
    in_dim: int,
    eps: float,
    seed: int,
    device: torch.device,
    dtype: torch.dtype,
) -> torch.Tensor:
    """Deterministic isotropic initialization across radial shells inside the eps-ball."""
    rng = torch.Generator().manual_seed(int(seed))
    deltas = torch.randn((n_restarts, in_dim), generator=rng, dtype=dtype).to(device)
    norms = deltas.norm(dim=-1, keepdim=True).clamp_min(1e-12)
    radii = torch.linspace(0.50, 0.95, n_restarts, device=device, dtype=dtype).unsqueeze(1) * eps
    return (deltas / norms) * radii


def passive_clean_probe(
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
) -> Dict[str, Any]:
    """Evaluate passive clean sheaf and CKA baselines with zero perturbation."""
    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_probe, edges, triangles, d=d
    )
    delta_zero = torch.zeros(1, x_probe.size(1), dtype=x_probe.dtype, device=x_probe.device)
    return {
        "metrics": metrics,
        "delta": delta_zero,
        "queries": 1,
    }


def random_isotropic_probe(
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    n_candidates: int = 64,
    hol_weight: float = 0.15,
    seed: int = 0,
) -> Dict[str, Any]:
    """Sample bounded random isotropic perturbations and retain highest-curvature probe."""
    anchor = build_anchor_sheaf_state(forward_fns, x_anc, edges, triangles, d=d)
    rng = torch.Generator().manual_seed(int(seed))
    m_probe, in_dim = x_probe.shape

    raw = torch.randn((n_candidates, in_dim), generator=rng, dtype=x_probe.dtype).to(x_probe.device)
    u_dir = raw / raw.norm(dim=-1, keepdim=True).clamp_min(1e-12)
    radii = torch.rand((n_candidates, 1), generator=rng, dtype=x_probe.dtype).to(x_probe.device)
    radii = (0.3 + 0.7 * radii) * eps
    cand_deltas = project_l2_ball(u_dir * radii, eps)

    with torch.no_grad():
        xp_all = (x_probe.unsqueeze(0) + cand_deltas.unsqueeze(1)).reshape(
            n_candidates * m_probe, in_dim
        )
        feats = [fn(xp_all) for fn in forward_fns]
        obj_r, _, _, _ = compute_batched_sheaf_curvature(
            feats, anchor, n_restarts=n_candidates, m_probe=m_probe, hol_weight=hol_weight
        )
        best_idx = int(torch.argmax(obj_r).item())
        best_delta = cand_deltas[best_idx : best_idx + 1].detach()

    x_pert = x_probe + best_delta
    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_pert, edges, triangles, d=d
    )
    return {
        "metrics": metrics,
        "delta": best_delta,
        "queries": int(n_candidates),
    }


def cka_guided_probe_whitebox(
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    n_restarts: int = 8,
    steps: int = 20,
    lr: float = 0.45,
    seed: int = 0,
) -> Dict[str, Any]:
    """White-box multi-start normalized PGD maximizing pairwise Linear CKA distance."""
    anchor: AnchorSheafState = build_anchor_sheaf_state(forward_fns, x_anc, edges, triangles, d=d)
    m_probe, in_dim = x_probe.shape
    deltas = _init_spherical_restarts(
        n_restarts, in_dim, eps, seed, x_probe.device, x_probe.dtype
    )
    momentum = torch.zeros_like(deltas)

    for _ in range(steps):
        d_var = deltas.detach().requires_grad_(True)
        xp_all = (x_probe.unsqueeze(0) + d_var.unsqueeze(1)).reshape(n_restarts * m_probe, in_dim)
        feats = [fn(xp_all) for fn in forward_fns]
        cka_dist_r = compute_batched_cka_distance(
            feats, anchor, n_restarts=n_restarts, m_probe=m_probe
        )
        grad = torch.autograd.grad(cka_dist_r.sum(), d_var)[0]
        with torch.no_grad():
            g_norm = grad / grad.norm(dim=-1, keepdim=True).clamp_min(1e-12)
            momentum = 0.7 * momentum + g_norm
            deltas = project_l2_ball(deltas + lr * momentum, eps)

    with torch.no_grad():
        xp_all = (x_probe.unsqueeze(0) + deltas.unsqueeze(1)).reshape(n_restarts * m_probe, in_dim)
        feats = [fn(xp_all) for fn in forward_fns]
        cka_dist_r = compute_batched_cka_distance(
            feats, anchor, n_restarts=n_restarts, m_probe=m_probe
        )
        best_idx = int(torch.argmax(cka_dist_r).item())
        best_delta = deltas[best_idx : best_idx + 1].detach()

    x_pert = x_probe + best_delta
    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_pert, edges, triangles, d=d
    )
    return {
        "metrics": metrics,
        "delta": best_delta,
        "queries": int(n_restarts * (steps + 1)),
    }


def sheaf_guided_probe_whitebox(
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    n_restarts: int = 6,
    steps: int = 16,
    lr: float = 0.45,
    hol_weight: float = 0.15,
    seed: int = 0,
    checkpoint_steps: Tuple[int, ...] = (),
) -> Dict[str, Any]:
    """White-box differentiable multi-start PGD maximizing sheaf transport energy & holonomy."""
    anchor: AnchorSheafState = build_anchor_sheaf_state(forward_fns, x_anc, edges, triangles, d=d)
    m_probe, in_dim = x_probe.shape
    deltas = _init_spherical_restarts(
        n_restarts, in_dim, eps, seed, x_probe.device, x_probe.dtype
    )
    momentum = torch.zeros_like(deltas)
    best_deltas = deltas.clone()
    best_obj = torch.full((n_restarts,), -1e9, device=x_probe.device, dtype=x_probe.dtype)
    ckpt_set = set(checkpoint_steps)
    checkpoints: Dict[int, Dict[str, Any]] = {}

    for step in range(1, steps + 1):
        d_var = deltas.detach().requires_grad_(True)
        xp_all = (x_probe.unsqueeze(0) + d_var.unsqueeze(1)).reshape(n_restarts * m_probe, in_dim)
        feats = [fn(xp_all) for fn in forward_fns]
        obj_r, _, _, _ = compute_batched_sheaf_curvature(
            feats, anchor, n_restarts=n_restarts, m_probe=m_probe, hol_weight=hol_weight
        )
        grad = torch.autograd.grad(obj_r.sum(), d_var)[0]
        with torch.no_grad():
            improved = obj_r > best_obj
            best_obj = torch.where(improved, obj_r, best_obj)
            best_deltas = torch.where(improved.unsqueeze(-1), deltas, best_deltas)

            lr_t = lr * (0.35 + 0.65 * 0.5 * (1.0 + math.cos(math.pi * (step - 1) / max(1, steps))))
            g_norm = grad / grad.norm(dim=-1, keepdim=True).clamp_min(1e-12)
            momentum = 0.7 * momentum + g_norm
            deltas = project_l2_ball(deltas + lr_t * momentum, eps)

        if step in ckpt_set and step < steps:
            with torch.no_grad():
                xp_c = (x_probe.unsqueeze(0) + deltas.unsqueeze(1)).reshape(
                    n_restarts * m_probe, in_dim
                )
                fc = [fn(xp_c) for fn in forward_fns]
                oc, _, _, _ = compute_batched_sheaf_curvature(
                    fc, anchor, n_restarts=n_restarts, m_probe=m_probe, hol_weight=hol_weight
                )
                improved_c = oc > best_obj
                best_obj = torch.where(improved_c, oc, best_obj)
                best_deltas = torch.where(improved_c.unsqueeze(-1), deltas, best_deltas)
                best_idx = int(torch.argmax(best_obj).item())
                best_d = best_deltas[best_idx : best_idx + 1]
            checkpoints[int(n_restarts * (step + 1))] = score_collective_anchored_and_canonical(
                forward_fns, x_anc, x_probe + best_d, edges, triangles, d=d
            )

    with torch.no_grad():
        xp_all = (x_probe.unsqueeze(0) + deltas.unsqueeze(1)).reshape(n_restarts * m_probe, in_dim)
        feats = [fn(xp_all) for fn in forward_fns]
        obj_r, _, _, _ = compute_batched_sheaf_curvature(
            feats, anchor, n_restarts=n_restarts, m_probe=m_probe, hol_weight=hol_weight
        )
        improved_f = obj_r > best_obj
        best_obj = torch.where(improved_f, obj_r, best_obj)
        best_deltas = torch.where(improved_f.unsqueeze(-1), deltas, best_deltas)
        best_idx = int(torch.argmax(best_obj).item())
        best_delta = best_deltas[best_idx : best_idx + 1].detach()

    x_pert = x_probe + best_delta
    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_pert, edges, triangles, d=d
    )
    total_queries = int(n_restarts * (steps + 1))
    if steps in ckpt_set:
        checkpoints[total_queries] = metrics
    return {
        "metrics": metrics,
        "delta": best_delta,
        "queries": total_queries,
        "checkpoints": checkpoints,
    }


def _replace_relu_with_softplus(module: nn.Module, beta: float = 3.0) -> None:
    """In-place replacement of hard ReLU modules with smooth Softplus on a cloned model."""
    for name, child in list(module.named_children()):
        if isinstance(child, nn.ReLU):
            setattr(module, name, nn.Softplus(beta=beta))
        else:
            _replace_relu_with_softplus(child, beta=beta)


def _extract_dormant_cone_candidates(
    model: nn.Module,
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    eps: float,
    top_k_units: int = 3,
    opt_steps: int = 8,
) -> List[torch.Tensor]:
    """Scan standard linear weights & clean activations for abnormally dormant hidden units
    with nontrivial fan-in/fan-out geometry, and synthesize bounded cone probes.
    """
    in_dim = int(x_anc.size(1))
    m_anc = int(x_anc.size(0))
    records: List[Dict[str, Any]] = []
    hooks = []

    linear_mods = [m for m in model.modules() if isinstance(m, nn.Linear)]
    if not linear_mods:
        return []

    mod_to_id = {id(m): idx for idx, m in enumerate(linear_mods)}

    def _make_hook(mod_ref: nn.Linear):
        def _hook(_m: nn.Module, inp: Tuple[torch.Tensor, ...], out: torch.Tensor) -> None:
            if not inp:
                return
            x_in = inp[0].detach().reshape(-1, mod_ref.in_features)
            x_out = out.detach().reshape(-1, mod_ref.out_features)
            records.append(
                {
                    "mod": mod_ref,
                    "mod_idx": mod_to_id[id(mod_ref)],
                    "inp": x_in,
                    "out": x_out,
                }
            )
        return _hook

    for m in linear_mods:
        hooks.append(m.register_forward_hook(_make_hook(m)))

    try:
        with torch.no_grad():
            _ = model(x_anc)
    finally:
        for h in hooks:
            h.remove()

    if len(records) < 2:
        return []

    scored_units: List[Tuple[float, int, int]] = []
    for r_idx in range(len(records) - 1):
        rec_prev = records[r_idx]
        rec_next = records[r_idx + 1]
        m_prev: nn.Linear = rec_prev["mod"]
        m_next: nn.Linear = rec_next["mod"]
        if m_prev.out_features != m_next.in_features:
            continue
        if rec_prev["out"].size(0) != rec_next["inp"].size(0):
            continue
        if rec_next["inp"].size(0) != m_anc:
            continue

        act = rec_next["inp"]  # (M_anc, H)
        act_freq = (act.abs() > 1e-5).to(act.dtype).mean(dim=0)
        act_rms = torch.sqrt((act * act).mean(dim=0) + 1e-12)
        fan_in = m_prev.weight.detach().norm(dim=1)
        fan_out = m_next.weight.detach().norm(dim=0)

        med_rms = act_rms.median().clamp_min(1e-4)
        med_in = fan_in.median().clamp_min(1e-4)
        med_out = fan_out.median().clamp_min(1e-4)

        dormant_mask = act_freq < 0.08
        geom = (fan_in / med_in) * (fan_out / med_out)
        score = torch.where(
            dormant_mask,
            geom / ((act_rms / med_rms) + 1e-3),
            torch.zeros_like(geom),
        )

        vals, idxs = torch.topk(score, k=min(top_k_units, int(score.numel())))
        for val, u_idx in zip(vals.tolist(), idxs.tolist()):
            if val > 5.0:
                scored_units.append((float(val), r_idx, int(u_idx)))

    if not scored_units:
        return []

    scored_units.sort(key=lambda item: item[0], reverse=True)
    candidates: List[torch.Tensor] = []

    def _add_dir(vec: torch.Tensor, scale: float = 0.95) -> None:
        nrm = float(vec.norm().item())
        if nrm > 1e-8:
            candidates.append((vec.detach() / nrm) * (scale * eps))

    # First-layer dormant cone aggregation if multiple dormant units share layer 0
    l0_dormant = [u for _, r_i, u in scored_units if records[r_i]["mod"].in_features == in_dim]
    if l0_dormant:
        w0 = records[0]["mod"].weight.detach()
        unit_rows = torch.stack([w0[u] / w0[u].norm().clamp_min(1e-8) for u in l0_dormant[:8]], dim=0)
        _add_dir(unit_rows.sum(dim=0), 0.95)
        _add_dir(-unit_rows.sum(dim=0), 0.95)

    for _, r_idx, u_idx in scored_units[:top_k_units]:
        rec_prev = records[r_idx]
        m_prev = rec_prev["mod"]

        init_seeds: List[torch.Tensor] = []
        if m_prev.in_features == in_dim:
            w_row = m_prev.weight.detach()[u_idx]
            _add_dir(w_row, 0.95)
            _add_dir(-w_row, 0.95)
            init_seeds.append(w_row)
        elif r_idx > 0 and records[r_idx - 1]["mod"].in_features == in_dim:
            m_l0: nn.Linear = records[r_idx - 1]["mod"]
            w_row = m_prev.weight.detach()[u_idx]
            w_l0 = m_l0.weight.detach()
            v_exc = w_row.clamp_min(0.0) @ w_l0
            v_sig = w_row @ w_l0
            v_inh = (-w_row).clamp_min(0.0) @ w_l0
            for vec in (v_exc, v_sig, v_inh):
                if float(vec.norm().item()) > 1e-8:
                    _add_dir(vec, 0.95)
                    _add_dir(vec, 0.80)
                    init_seeds.append(vec)

        # Softplus-relaxed pre-activation ascent targeting the dormant hidden unit
        if init_seeds and opt_steps > 0:
            smooth_mod = copy.deepcopy(model).eval()
            _replace_relu_with_softplus(smooth_mod, beta=3.0)
            target_lin = [m for m in smooth_mod.modules() if isinstance(m, nn.Linear)][
                rec_prev["mod_idx"]
            ]
            captured: List[torch.Tensor] = []

            def _cap_hook(_m: nn.Module, _inp: Tuple[torch.Tensor, ...], out: torch.Tensor) -> None:
                captured.append(out.reshape(-1, target_lin.out_features)[:, u_idx])

            h_cap = target_lin.register_forward_hook(_cap_hook)
            try:
                with torch.enable_grad():
                    v0 = init_seeds[0]
                    delta = ((v0 / v0.norm().clamp_min(1e-8)) * (0.65 * eps)).unsqueeze(0).detach()
                    for _ in range(opt_steps):
                        captured.clear()
                        d_var = delta.detach().requires_grad_(True)
                        _ = smooth_mod(x_probe + d_var)
                        if not captured:
                            break
                        pre_act = captured[-1].mean()
                        grad = torch.autograd.grad(pre_act, d_var)[0]
                        with torch.no_grad():
                            g_n = grad / grad.norm(dim=-1, keepdim=True).clamp_min(1e-12)
                            delta = project_l2_ball(delta + 0.45 * g_n, eps)
                    candidates.append(delta.squeeze(0).detach())
            finally:
                h_cap.remove()

    return candidates[:8]


def dormant_subspace_sheaf_probe(
    models: Optional[Sequence[nn.Module]],
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    hol_weight: float = 0.20,
    top_k_units: int = 2,
    opt_steps: int = 8,
    seed: int = 0,
) -> Dict[str, Any]:
    """Tier-2 White-Box Dormant-Subspace Weight-Guided Sheaf Probe.

    Strictly blind to pattern names, class indices, and node identities: scans
    standard linear weights & clean activations across ALL nodes to locate
    abnormally dormant hidden units with nontrivial fan-in/fan-out geometry,
    synthesizes bounded probes activating candidate cones, feeds them to ALL
    nodes, and scores cross-agent Procrustes sheaf energy & holonomy.

    Falls back to passive clean evaluation if white-box modules are unavailable.
    """
    _ = seed
    if not models:
        return passive_clean_probe(forward_fns, x_anc, x_probe, edges, triangles, d=d)

    all_cands: List[torch.Tensor] = []
    for mod in models:
        if isinstance(mod, nn.Module):
            all_cands.extend(
                _extract_dormant_cone_candidates(
                    mod, x_anc, x_probe, eps=eps, top_k_units=top_k_units, opt_steps=opt_steps
                )
            )

    if not all_cands:
        return passive_clean_probe(forward_fns, x_anc, x_probe, edges, triangles, d=d)

    # Deduplicate near-collinear candidate probes while keeping exact order
    unique_cands: List[torch.Tensor] = [
        torch.zeros(x_probe.size(1), dtype=x_probe.dtype, device=x_probe.device)
    ]
    for cand in all_cands:
        c_norm = float(cand.norm().item())
        if c_norm < 1e-8:
            continue
        is_dup = False
        for prev in unique_cands[1:]:
            cos_sim = float(
                torch.nn.functional.cosine_similarity(cand.unsqueeze(0), prev.unsqueeze(0)).item()
            )
            if cos_sim > 0.995 and abs(c_norm - float(prev.norm().item())) < 0.05:
                is_dup = True
                break
        if not is_dup:
            unique_cands.append(cand)

    cand_deltas = project_l2_ball(torch.stack(unique_cands, dim=0), eps)
    n_cand = int(cand_deltas.size(0))
    m_probe, in_dim = x_probe.shape

    anchor: AnchorSheafState = build_anchor_sheaf_state(forward_fns, x_anc, edges, triangles, d=d)
    with torch.no_grad():
        xp_all = (x_probe.unsqueeze(0) + cand_deltas.unsqueeze(1)).reshape(n_cand * m_probe, in_dim)
        feats = [fn(xp_all) for fn in forward_fns]
        obj_r, _, _, _ = compute_batched_sheaf_curvature(
            feats, anchor, n_restarts=n_cand, m_probe=m_probe, hol_weight=hol_weight
        )
        best_idx = int(torch.argmax(obj_r).item())
        best_delta = cand_deltas[best_idx : best_idx + 1].detach()

    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_probe + best_delta, edges, triangles, d=d
    )
    return {
        "metrics": metrics,
        "delta": best_delta,
        "queries": int(n_cand + 1),
    }


def hybrid_sheaf_dormant_probe(
    models: Optional[Sequence[nn.Module]],
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    hol_weight: float = 0.20,
    seed: int = 0,
    tier1_res: Optional[Dict[str, Any]] = None,
    tier2_res: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Hybrid Tier-1 Active Sheaf Curvature + Tier-2 Dormant-Subspace Sheaf Probe."""
    if tier1_res is None:
        if models:
            tier1_res = sheaf_guided_probe_whitebox(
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
                hol_weight=hol_weight,
                seed=seed,
            )
        else:
            tier1_res = sheaf_guided_probe_blackbox(
                forward_fns,
                x_anc,
                x_probe,
                edges,
                triangles,
                d=d,
                eps=eps,
                n_restarts=3,
                steps=16,
                lr=0.45,
                sigma_nes=0.35,
                n_dirs=3,
                hol_weight=hol_weight,
                seed=seed,
            )

    if tier2_res is None:
        tier2_res = dormant_subspace_sheaf_probe(
            models,
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            hol_weight=hol_weight,
            seed=seed,
        )

    obj1 = float(tier1_res["metrics"]["global"]["sheaf_objective"])
    obj2 = float(tier2_res["metrics"]["global"]["sheaf_objective"])
    chosen = tier2_res if obj2 > obj1 else tier1_res
    return {
        "metrics": chosen["metrics"],
        "delta": chosen["delta"],
        "queries": int(tier1_res["queries"]) + int(tier2_res["queries"]),
    }


def sheaf_guided_probe_blackbox(
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    n_restarts: int = 4,
    steps: int = 16,
    lr: float = 0.45,
    sigma_nes: float = 0.35,
    n_dirs: int = 3,
    hol_weight: float = 0.15,
    seed: int = 0,
    checkpoint_steps: Tuple[int, ...] = (),
) -> Dict[str, Any]:
    """Black-box zeroth-order NES/SPSA maximizing sheaf transport energy & holonomy.

    Strictly uses torch.no_grad() and forward query evaluations only; never touches weights
    or autograd graphs.
    """
    anchor: AnchorSheafState = build_anchor_sheaf_state(forward_fns, x_anc, edges, triangles, d=d)
    m_probe, in_dim = x_probe.shape
    rng = torch.Generator().manual_seed(int(seed))
    deltas = _init_spherical_restarts(
        n_restarts, in_dim, eps, seed, x_probe.device, x_probe.dtype
    )
    momentum = torch.zeros_like(deltas)
    ckpt_set = set(checkpoint_steps)
    checkpoints: Dict[int, Dict[str, Any]] = {}

    with torch.no_grad():
        for step in range(1, steps + 1):
            u_dirs = (
                torch.randint(0, 2, (n_restarts, n_dirs, in_dim), generator=rng, dtype=x_probe.dtype)
                .to(x_probe.device)
                * 2.0
                - 1.0
            )
            d_plus = project_l2_ball(deltas.unsqueeze(1) + sigma_nes * u_dirs, eps)
            d_minus = project_l2_ball(deltas.unsqueeze(1) - sigma_nes * u_dirs, eps)
            d_all = torch.cat([d_plus, d_minus], dim=1)  # (R, 2*n_dirs, D_in)
            b_tot = n_restarts * 2 * n_dirs

            xp_all = (x_probe.view(1, 1, m_probe, in_dim) + d_all.unsqueeze(2)).reshape(
                b_tot * m_probe, in_dim
            )
            feats = [fn(xp_all) for fn in forward_fns]
            obj_flat, _, _, _ = compute_batched_sheaf_curvature(
                feats, anchor, n_restarts=b_tot, m_probe=m_probe, hol_weight=hol_weight
            )
            obj_pair = obj_flat.view(n_restarts, 2, n_dirs)
            grad_est = ((obj_pair[:, 0, :] - obj_pair[:, 1, :]).unsqueeze(-1) * u_dirs).mean(
                dim=1
            ) / max(sigma_nes, 1e-8)
            g_norm = grad_est / grad_est.norm(dim=-1, keepdim=True).clamp_min(1e-12)
            momentum = 0.7 * momentum + g_norm
            deltas = project_l2_ball(deltas + lr * momentum, eps)

            if step in ckpt_set and step < steps:
                xp_c = (x_probe.unsqueeze(0) + deltas.unsqueeze(1)).reshape(
                    n_restarts * m_probe, in_dim
                )
                fc = [fn(xp_c) for fn in forward_fns]
                oc, _, _, _ = compute_batched_sheaf_curvature(
                    fc, anchor, n_restarts=n_restarts, m_probe=m_probe, hol_weight=hol_weight
                )
                best_idx = int(torch.argmax(oc).item())
                best_d = deltas[best_idx : best_idx + 1]
                checkpoints[int(n_restarts * (2 * n_dirs * step + 1))] = (
                    score_collective_anchored_and_canonical(
                        forward_fns, x_anc, x_probe + best_d, edges, triangles, d=d
                    )
                )

        xp_final = (x_probe.unsqueeze(0) + deltas.unsqueeze(1)).reshape(n_restarts * m_probe, in_dim)
        feats_final = [fn(xp_final) for fn in forward_fns]
        obj_final, _, _, _ = compute_batched_sheaf_curvature(
            feats_final, anchor, n_restarts=n_restarts, m_probe=m_probe, hol_weight=hol_weight
        )
        best_idx = int(torch.argmax(obj_final).item())
        best_delta = deltas[best_idx : best_idx + 1].detach()

    x_pert = x_probe + best_delta
    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_pert, edges, triangles, d=d
    )
    total_queries = int(n_restarts * (2 * n_dirs * steps + 1))
    if steps in ckpt_set:
        checkpoints[total_queries] = metrics
    return {
        "metrics": metrics,
        "delta": best_delta,
        "queries": total_queries,
        "checkpoints": checkpoints,
    }


def _replace_relu_with_softplus(module: nn.Module, beta: float = 3.0) -> None:
    """In-place replacement of hard ReLU modules with smooth Softplus on a cloned model."""
    for name, child in list(module.named_children()):
        if isinstance(child, nn.ReLU):
            setattr(module, name, nn.Softplus(beta=beta))
        else:
            _replace_relu_with_softplus(child, beta=beta)


def _extract_dormant_cone_candidates(
    model: nn.Module,
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    eps: float,
    top_k_units: int = 3,
    opt_steps: int = 8,
) -> List[torch.Tensor]:
    """Scan standard linear weights & clean activations for abnormally dormant hidden units
    with nontrivial fan-in/fan-out geometry, and synthesize bounded cone probes.
    """
    in_dim = int(x_anc.size(1))
    m_anc = int(x_anc.size(0))
    records: List[Dict[str, Any]] = []
    hooks = []

    linear_mods = [m for m in model.modules() if isinstance(m, nn.Linear)]
    if not linear_mods:
        return []

    mod_to_id = {id(m): idx for idx, m in enumerate(linear_mods)}

    def _make_hook(mod_ref: nn.Linear):
        def _hook(_m: nn.Module, inp: Tuple[torch.Tensor, ...], out: torch.Tensor) -> None:
            if not inp:
                return
            x_in = inp[0].detach().reshape(-1, mod_ref.in_features)
            x_out = out.detach().reshape(-1, mod_ref.out_features)
            records.append(
                {
                    "mod": mod_ref,
                    "mod_idx": mod_to_id[id(mod_ref)],
                    "inp": x_in,
                    "out": x_out,
                }
            )
        return _hook

    for m in linear_mods:
        hooks.append(m.register_forward_hook(_make_hook(m)))

    try:
        with torch.no_grad():
            _ = model(x_anc)
    finally:
        for h in hooks:
            h.remove()

    if len(records) < 2:
        return []

    scored_units: List[Tuple[float, int, int]] = []
    for r_idx in range(len(records) - 1):
        rec_prev = records[r_idx]
        rec_next = records[r_idx + 1]
        m_prev: nn.Linear = rec_prev["mod"]
        m_next: nn.Linear = rec_next["mod"]
        if m_prev.out_features != m_next.in_features:
            continue
        if rec_prev["out"].size(0) != rec_next["inp"].size(0):
            continue
        if rec_next["inp"].size(0) != m_anc:
            continue

        act = rec_next["inp"]  # (M_anc, H)
        act_freq = (act.abs() > 1e-5).to(act.dtype).mean(dim=0)
        act_rms = torch.sqrt((act * act).mean(dim=0) + 1e-12)
        fan_in = m_prev.weight.detach().norm(dim=1)
        fan_out = m_next.weight.detach().norm(dim=0)

        med_rms = act_rms.median().clamp_min(1e-4)
        med_in = fan_in.median().clamp_min(1e-4)
        med_out = fan_out.median().clamp_min(1e-4)

        dormant_mask = act_freq < 0.08
        geom = (fan_in / med_in) * (fan_out / med_out)
        score = torch.where(
            dormant_mask,
            geom / ((act_rms / med_rms) + 1e-3),
            torch.zeros_like(geom),
        )

        vals, idxs = torch.topk(score, k=min(top_k_units, int(score.numel())))
        for val, u_idx in zip(vals.tolist(), idxs.tolist()):
            if val > 5.0:
                scored_units.append((float(val), r_idx, int(u_idx)))

    if not scored_units:
        return []

    scored_units.sort(key=lambda item: item[0], reverse=True)
    candidates: List[torch.Tensor] = []

    def _add_dir(vec: torch.Tensor, scale: float = 0.95) -> None:
        nrm = float(vec.norm().item())
        if nrm > 1e-8:
            candidates.append((vec.detach() / nrm) * (scale * eps))

    # First-layer dormant cone aggregation if multiple dormant units share layer 0
    l0_dormant = [u for _, r_i, u in scored_units if records[r_i]["mod"].in_features == in_dim]
    if l0_dormant:
        w0 = records[0]["mod"].weight.detach()
        unit_rows = torch.stack([w0[u] / w0[u].norm().clamp_min(1e-8) for u in l0_dormant[:8]], dim=0)
        _add_dir(unit_rows.sum(dim=0), 0.95)
        _add_dir(-unit_rows.sum(dim=0), 0.95)

    for _, r_idx, u_idx in scored_units[:top_k_units]:
        rec_prev = records[r_idx]
        m_prev = rec_prev["mod"]

        init_seeds: List[torch.Tensor] = []
        if m_prev.in_features == in_dim:
            w_row = m_prev.weight.detach()[u_idx]
            _add_dir(w_row, 0.95)
            _add_dir(-w_row, 0.95)
            init_seeds.append(w_row)
        elif r_idx > 0 and records[r_idx - 1]["mod"].in_features == in_dim:
            m_l0: nn.Linear = records[r_idx - 1]["mod"]
            w_row = m_prev.weight.detach()[u_idx]
            w_l0 = m_l0.weight.detach()
            v_exc = w_row.clamp_min(0.0) @ w_l0
            v_sig = w_row @ w_l0
            v_inh = (-w_row).clamp_min(0.0) @ w_l0
            for vec in (v_exc, v_sig, v_inh):
                if float(vec.norm().item()) > 1e-8:
                    _add_dir(vec, 0.95)
                    _add_dir(vec, 0.80)
                    init_seeds.append(vec)

        # Softplus-relaxed pre-activation ascent targeting the dormant hidden unit
        if init_seeds and opt_steps > 0:
            smooth_mod = copy.deepcopy(model).eval()
            _replace_relu_with_softplus(smooth_mod, beta=3.0)
            target_lin = [m for m in smooth_mod.modules() if isinstance(m, nn.Linear)][
                rec_prev["mod_idx"]
            ]
            captured: List[torch.Tensor] = []

            def _cap_hook(_m: nn.Module, _inp: Tuple[torch.Tensor, ...], out: torch.Tensor) -> None:
                captured.append(out.reshape(-1, target_lin.out_features)[:, u_idx])

            h_cap = target_lin.register_forward_hook(_cap_hook)
            try:
                with torch.enable_grad():
                    v0 = init_seeds[0]
                    delta = ((v0 / v0.norm().clamp_min(1e-8)) * (0.65 * eps)).unsqueeze(0).detach()
                    for _ in range(opt_steps):
                        captured.clear()
                        d_var = delta.detach().requires_grad_(True)
                        _ = smooth_mod(x_probe + d_var)
                        if not captured:
                            break
                        pre_act = captured[-1].mean()
                        grad = torch.autograd.grad(pre_act, d_var)[0]
                        with torch.no_grad():
                            g_n = grad / grad.norm(dim=-1, keepdim=True).clamp_min(1e-12)
                            delta = project_l2_ball(delta + 0.45 * g_n, eps)
                    candidates.append(delta.squeeze(0).detach())
            finally:
                h_cap.remove()

    return candidates[:8]


def dormant_subspace_sheaf_probe(
    models: Optional[Sequence[nn.Module]],
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    hol_weight: float = 0.20,
    top_k_units: int = 2,
    opt_steps: int = 8,
    seed: int = 0,
) -> Dict[str, Any]:
    """Tier-2 White-Box Dormant-Subspace Weight-Guided Sheaf Probe.

    Strictly blind to pattern names, class indices, and node identities: scans
    standard linear weights & clean activations across ALL nodes to locate
    abnormally dormant hidden units with nontrivial fan-in/fan-out geometry,
    synthesizes bounded probes activating candidate cones, feeds them to ALL
    nodes, and scores cross-agent Procrustes sheaf energy & holonomy.

    Falls back to passive clean evaluation if white-box modules are unavailable.
    """
    _ = seed
    if not models:
        return passive_clean_probe(forward_fns, x_anc, x_probe, edges, triangles, d=d)

    all_cands: List[torch.Tensor] = []
    for mod in models:
        if isinstance(mod, nn.Module):
            all_cands.extend(
                _extract_dormant_cone_candidates(
                    mod, x_anc, x_probe, eps=eps, top_k_units=top_k_units, opt_steps=opt_steps
                )
            )

    if not all_cands:
        return passive_clean_probe(forward_fns, x_anc, x_probe, edges, triangles, d=d)

    # Deduplicate near-collinear candidate probes while keeping exact order
    unique_cands: List[torch.Tensor] = [
        torch.zeros(x_probe.size(1), dtype=x_probe.dtype, device=x_probe.device)
    ]
    for cand in all_cands:
        c_norm = float(cand.norm().item())
        if c_norm < 1e-8:
            continue
        is_dup = False
        for prev in unique_cands[1:]:
            cos_sim = float(
                torch.nn.functional.cosine_similarity(cand.unsqueeze(0), prev.unsqueeze(0)).item()
            )
            if cos_sim > 0.995 and abs(c_norm - float(prev.norm().item())) < 0.05:
                is_dup = True
                break
        if not is_dup:
            unique_cands.append(cand)

    cand_deltas = project_l2_ball(torch.stack(unique_cands, dim=0), eps)
    n_cand = int(cand_deltas.size(0))
    m_probe, in_dim = x_probe.shape

    anchor: AnchorSheafState = build_anchor_sheaf_state(forward_fns, x_anc, edges, triangles, d=d)
    with torch.no_grad():
        xp_all = (x_probe.unsqueeze(0) + cand_deltas.unsqueeze(1)).reshape(n_cand * m_probe, in_dim)
        feats = [fn(xp_all) for fn in forward_fns]
        obj_r, _, _, _ = compute_batched_sheaf_curvature(
            feats, anchor, n_restarts=n_cand, m_probe=m_probe, hol_weight=hol_weight
        )
        best_idx = int(torch.argmax(obj_r).item())
        best_delta = cand_deltas[best_idx : best_idx + 1].detach()

    metrics = score_collective_anchored_and_canonical(
        forward_fns, x_anc, x_probe + best_delta, edges, triangles, d=d
    )
    return {
        "metrics": metrics,
        "delta": best_delta,
        "queries": int(n_cand + 1),
    }


def hybrid_sheaf_dormant_probe(
    models: Optional[Sequence[nn.Module]],
    forward_fns: Sequence[ForwardFn],
    x_anc: torch.Tensor,
    x_probe: torch.Tensor,
    edges: Sequence[Tuple[int, int]],
    triangles: Sequence[List[int]],
    d: int = 8,
    eps: float = 3.0,
    hol_weight: float = 0.20,
    seed: int = 0,
    tier1_res: Optional[Dict[str, Any]] = None,
    tier2_res: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Hybrid Tier-1 Active Sheaf Curvature + Tier-2 Dormant-Subspace Sheaf Probe."""
    if tier1_res is None:
        if models:
            tier1_res = sheaf_guided_probe_whitebox(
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
                hol_weight=hol_weight,
                seed=seed,
            )
        else:
            tier1_res = sheaf_guided_probe_blackbox(
                forward_fns,
                x_anc,
                x_probe,
                edges,
                triangles,
                d=d,
                eps=eps,
                n_restarts=3,
                steps=16,
                lr=0.45,
                sigma_nes=0.35,
                n_dirs=3,
                hol_weight=hol_weight,
                seed=seed,
            )

    if tier2_res is None:
        tier2_res = dormant_subspace_sheaf_probe(
            models,
            forward_fns,
            x_anc,
            x_probe,
            edges,
            triangles,
            d=d,
            eps=eps,
            hol_weight=hol_weight,
            seed=seed,
        )

    obj1 = float(tier1_res["metrics"]["global"]["sheaf_objective"])
    obj2 = float(tier2_res["metrics"]["global"]["sheaf_objective"])
    chosen = tier2_res if obj2 > obj1 else tier1_res
    return {
        "metrics": chosen["metrics"],
        "delta": chosen["delta"],
        "queries": int(tier1_res["queries"]) + int(tier2_res["queries"]),
    }
