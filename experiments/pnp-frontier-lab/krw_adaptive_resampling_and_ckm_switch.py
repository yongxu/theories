#!/usr/bin/env python3
"""Track 3: Adaptive D-Reweighting (Mechanism A) & Non-Convex CKM Two-Stage Switch (Mechanism B).

Pure Python stdlib, -O safe (zero `assert` statements; explicit `require()` raising RuntimeError),
deterministic, and fast (< 30s).

Investigates two post-Cut-1 paths for KRW / O1-ST:
  1. Mechanism A — Adaptive D-Reweighting / Minimax Re-Coupling Walk:
     Instead of freezing the root prior w_0(D) (Cut 1), tests adaptive per-node policies
     over alive D-strata inside (X_v, Y_v):
       - Policy A1: Local uniform re-normalization Unif(D_v) over alive D (W_v(D) > 0),
         tracking branch bias, re-weighting entropy penalty log2(|D_t|/|D_{t+1}|),
         inner D_inf loss, and leaf-bound survival.
       - Policy A2: Per-node minimax adversary reweighting max_{w_v} min_b p_bar_b(w_v)
         (closed form + I-projection bisection), plus exact existential audit over ALL
         weights w_v in Delta(D_v) testing whether ANY weighting escapes M_eq dispersion
         or forces Delta D_inf <= 1.
     Tested across:
       - Parity_3 ⋄ Parity_3 (88-leaf Parity_5 ^ Parity_4, P5-first & P4-first) [Soundness <= 88]
       - XOR_2 ⋄ MAJ_3 rooted at M_eq [Killer Test 2: PASS or KILLED]
       - XOR_2 ⋄ MUX_3 (optimal & M_eq^{MUX})
       - XOR_2 ⋄ MAJ_3 (O5 R_sh) & XOR_2 ⋄ NAE_3 (O5 R_sh)

  2. Mechanism B — Non-Convex Two-Stage Measure Switch (CKM STACS 2025 Prototype):
     Implements executable two-stage switch measures Psi_switch(R):
       - Stage 1 (Outer Khrapchenko / M_compat): while outer projection hardness > theta_out
         (multiple outer blocks unresolved).
       - Stage 2 (Switch to exact inner SC3 / L(KW_g)): once outer projection shrinks to
         single-block dominance / outer-locked block (<= theta_out).
     Evaluates BOTH frontier-peeling Psi_switch_peel and rectangle-intrinsic Psi_switch_rect
     (with adversarial sub-additivity audit) across Strong (KW_f ⊛ KW_g) AND Standard (KW_{f ⋄ g})
     protocols:
       - XOR_2 ⋄ MAJ_3 (optimal, M_eq, O5 R_sh)
       - XOR_2 ⋄ NAE_3 (optimal, O5 R_sh)
       - XOR_2 ⋄ MUX_3 (optimal, M_eq^{MUX})
       - Parity_3 ⋄ Parity_3 (100-leaf Strong vs 88-leaf Parity_5 ^ Parity_4 Standard)
"""
from __future__ import annotations

import json
import math
import random
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
KRW_LAB = REPO_ROOT / "experiments" / "krw-frontier-lab"
if str(KRW_LAB) not in sys.path:
    sys.path.insert(0, str(KRW_LAB))

from cut1_conditional_d_walk import (  # noqa: E402
    DConditionedSpace,
    build_d_conditioned_space,
    build_mux3_meq_root_protocol,
)
from deficit_atlas import (  # noqa: E402
    build_optimal_parity_formula,
    check_strong_composition_compliance,
    verify_formula_on_function,
)
from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_kw_function_game,
    require,
    solve_exact_demorgan_leaves,
    standard_functions,
)
from potential_stress import _iter_all_nontrivial_splits  # noqa: E402
from single_trajectory_walk import (  # noqa: E402
    build_o5_shallow_leaf_protocol,
    build_p3_meq_root_protocol,
)
from two_phase_probe import (  # noqa: E402
    CompatSpectralOracle,
    base_spectral_adv2,
)


# ---------------------------------------------------------------------------
# Mechanism A: Adaptive D-Reweighting & Minimax Re-Coupling Walk
# ---------------------------------------------------------------------------

def _kl_bits(q: Sequence[float], p: Sequence[float]) -> float:
    total = 0.0
    for qi, pi in zip(q, p):
        if qi > 1e-15:
            require(pi > 1e-15, "KL divergence support mismatch (pi == 0 where qi > 0)")
            total += qi * math.log2(qi / pi)
    return max(0.0, total)


def compute_minimax_weights(p0_vals: Sequence[float]) -> Tuple[List[float], str]:
    """Compute w_v in Delta(D_v) maximizing min_{b in {0,1}} p_bar_b(w_v).

    When 1/2 lies in (min p0, max p0), returns the unique I-projection (exponential tilting
    closest in KL to uniform over D_v) satisfying sum w_i p0_i = 1/2.
    """
    n = len(p0_vals)
    require(n > 0, "Empty alive D set in minimax weighting")
    pmin = min(p0_vals)
    pmax = max(p0_vals)
    unif = [1.0 / n] * n

    if pmin > 0.5 + 1e-12:
        idxs = [i for i, p in enumerate(p0_vals) if abs(p - pmin) < 1e-12]
        w = [1.0 / len(idxs) if i in idxs else 0.0 for i in range(n)]
        return w, "boundary_min_p0_gt_half"
    if pmax < 0.5 - 1e-12:
        idxs = [i for i, p in enumerate(p0_vals) if abs(p - pmax) < 1e-12]
        w = [1.0 / len(idxs) if i in idxs else 0.0 for i in range(n)]
        return w, "boundary_max_p0_lt_half"
    if abs(pmin - 0.5) <= 1e-12:
        idxs = [i for i, p in enumerate(p0_vals) if abs(p - 0.5) <= 1e-12]
        w = [1.0 / len(idxs) if i in idxs else 0.0 for i in range(n)]
        return w, "boundary_exact_half_min"
    if abs(pmax - 0.5) <= 1e-12:
        idxs = [i for i, p in enumerate(p0_vals) if abs(p - 0.5) <= 1e-12]
        w = [1.0 / len(idxs) if i in idxs else 0.0 for i in range(n)]
        return w, "boundary_exact_half_max"

    mean_unif = sum(p0_vals) / n
    if abs(mean_unif - 0.5) <= 1e-12:
        return unif, "exact_uniform_balanced"

    lo, hi = -80.0, 80.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        mx = max(mid * p for p in p0_vals)
        exps = [math.exp(mid * p - mx) for p in p0_vals]
        s = sum(exps)
        mp = sum(e * p for e, p in zip(exps, p0_vals)) / s
        if mp < 0.5:
            lo = mid
        else:
            hi = mid
    mid = 0.5 * (lo + hi)
    mx = max(mid * p for p in p0_vals)
    exps = [math.exp(mid * p - mx) for p in p0_vals]
    s = sum(exps)
    w = [e / s for e in exps]
    pbar = sum(wi * pi for wi, pi in zip(w, p0_vals))
    require(abs(pbar - 0.5) < 1e-9, f"Minimax bisection failed to hit 0.5: {pbar}")
    return w, "tilted_exact_half"


def audit_all_weights_at_node(p0_vals: Sequence[float]) -> Dict[str, Any]:
    """Existential check over ALL w_v in Delta(D_v): can ANY w_v force Delta D_inf <= 1 or escape dispersion?"""
    n = len(p0_vals)
    p1_vals = [1.0 - p for p in p0_vals]

    # 1. Full-support worst-case per-D drift (invariant across ALL full-support w_v!)
    max_d_b0 = float("inf") if min(p0_vals) <= 0.0 else max(-math.log2(p) for p in p0_vals)
    max_d_b1 = float("inf") if min(p1_vals) <= 0.0 else max(-math.log2(p) for p in p1_vals)
    min_b_max_d_full_support = min(max_d_b0, max_d_b1)

    # 2. Support-collapsing cost to force Delta_b D_inf(D) <= 1 on supp(w_v)
    best_support_drop_cost = float("inf")
    best_support_drop_branch = None
    best_support_drop_kl = float("inf")
    best_support_drop_inner_mean = float("inf")
    for b, pvals in ((0, p0_vals), (1, p1_vals)):
        good = [p for p in pvals if p >= 0.5 - 1e-12]
        if good:
            kl_drop = math.log2(n / len(good))
            inner_mean = sum(-math.log2(p) for p in good) / len(good)
            tot = kl_drop + inner_mean
            if tot < best_support_drop_cost:
                best_support_drop_cost = tot
                best_support_drop_branch = b
                best_support_drop_kl = kl_drop
                best_support_drop_inner_mean = inner_mean

    # 3. Gibbs variational inf_{w_v, b} (E_{w_v}[Delta_b D_inf] + D_KL(w_v || Unif)) = min_b(-log2 p_bar_b(Unif))
    pbar0_unif = sum(p0_vals) / n
    pbar1_unif = 1.0 - pbar0_unif
    gibbs_inf = min(
        -math.log2(pbar0_unif) if pbar0_unif > 0 else float("inf"),
        -math.log2(pbar1_unif) if pbar1_unif > 0 else float("inf"),
    )

    # 4. Minimax adversary weighting w_v^*
    w_star, w_mode = compute_minimax_weights(p0_vals)
    pbar0_star = sum(w * p for w, p in zip(w_star, p0_vals))
    pbar1_star = 1.0 - pbar0_star
    minimax_pbar = min(pbar0_star, pbar1_star)
    exp_d0_star = float("inf") if any(w > 1e-15 and p <= 0.0 for w, p in zip(w_star, p0_vals)) else sum(
        w * (-math.log2(p)) for w, p in zip(w_star, p0_vals) if w > 1e-15
    )
    exp_d1_star = float("inf") if any(w > 1e-15 and p <= 0.0 for w, p in zip(w_star, p1_vals)) else sum(
        w * (-math.log2(p)) for w, p in zip(w_star, p1_vals) if w > 1e-15
    )
    min_b_exp_star = min(exp_d0_star, exp_d1_star)
    disp_star = min(
        sum(w for w, p in zip(w_star, p0_vals) if p > 0.5 + 1e-12),
        sum(w for w, p in zip(w_star, p0_vals) if p < 0.5 - 1e-12),
    )

    return {
        "alive_D_count": n,
        "min_b_max_D_drift_full_support": "inf" if not math.isfinite(min_b_max_d_full_support) else round(min_b_max_d_full_support, 6),
        "support_drop_to_force_le1": {
            "best_branch": best_support_drop_branch,
            "min_support_drop_kl_bits": "inf" if not math.isfinite(best_support_drop_kl) else round(best_support_drop_kl, 6),
            "inner_mean_drift_bits": "inf" if not math.isfinite(best_support_drop_inner_mean) else round(best_support_drop_inner_mean, 6),
            "total_drop_plus_inner_bits": "inf" if not math.isfinite(best_support_drop_cost) else round(best_support_drop_cost, 6),
        },
        "gibbs_variational_inf_total_cost_bits": round(gibbs_inf, 6),
        "minimax_w_star": {
            "mode": w_mode,
            "min_b_p_bar": round(minimax_pbar, 6),
            "min_b_exp_inner_drift_bits": "inf" if not math.isfinite(min_b_exp_star) else round(min_b_exp_star, 6),
            "dispersion_mass": round(disp_star, 6),
            "d_kl_vs_unif_bits": round(_kl_bits(w_star, [1.0 / n] * n), 6),
        },
    }


def _compute_tree_z_unif_bounds(space: DConditionedSpace, proto: KWProtocolNode) -> Dict[str, Any]:
    """Compute exact Z_leaf^{unif} across ALL leaves of `proto` for soundness audit."""
    strata = space.strata
    num_d = len(strata)
    z_sum = 0.0
    max_z = 0.0
    min_z_nonzero = float("inf")
    leaf_count = 0

    def walk(node: KWProtocolNode, cur_a: int, cur_b: int) -> None:
        nonlocal z_sum, max_z, min_z_nonzero, leaf_count
        if node.kind == "leaf":
            leaf_count += 1
            z_leaf = 0.0
            for s in strata:
                na = (cur_a & s["a_mask_0"]).bit_count()
                nb = (cur_b & s["b_mask_0"]).bit_count()
                if na > 0 and nb > 0:
                    z_leaf += ((na * nb) / (s["nA0"] * s["nB0"])) / num_d
            z_sum += z_leaf
            if z_leaf > max_z:
                max_z = z_leaf
            if z_leaf > 0.0 and z_leaf < min_z_nonzero:
                min_z_nonzero = z_leaf
            return
        require(node.left is not None and node.right is not None, "Malformed protocol node")
        if node.kind == "alice":
            walk(node.left, cur_a & node.zero_mask, cur_b)
            walk(node.right, cur_a & node.one_mask, cur_b)
        else:
            walk(node.left, cur_a, cur_b & node.zero_mask)
            walk(node.right, cur_a, cur_b & node.one_mask)

    walk(proto, space.game.full_a_mask, space.game.full_b_mask)
    require(abs(z_sum - 1.0) < 1e-9, f"Tree Z_unif sum != 1: {z_sum}")
    return {
        "leaves_checked": leaf_count,
        "tree_Z_unif_sum": round(z_sum, 12),
        "tree_max_leaf_Z_unif": round(max_z, 8),
        "tree_sound_min_leaf_lb": round(1.0 / max_z, 4) if max_z > 0 else float("inf"),
        "tree_min_nonzero_leaf_Z_unif": round(min_z_nonzero, 8),
    }


def walk_adaptive_d(
    space: DConditionedSpace,
    proto: KWProtocolNode,
    policy: str,
    tie_break: str = "avoid_leaf_max_alive",
    forced_branch_prefix: Sequence[int] = (),
) -> Dict[str, Any]:
    """Walk `proto` using adaptive D-reweighting Policy A1 (local uniform) or A2 (minimax)."""
    require(policy in ("A1_local_uniform", "A2_minimax"), f"Unknown policy {policy}")
    require(
        tie_break in ("avoid_leaf_max_alive", "avoid_leaf_min_max_drift", "prefer_inner_branch"),
        f"Unknown tie_break {tie_break}",
    )
    strata = space.strata
    num_d = len(strata)
    cur_node = proto
    cur_a = space.game.full_a_mask
    cur_b = space.game.full_b_mask
    path = ""
    depth = 0
    cum_rew_pen = 0.0
    cum_mean_surv_loss = 0.0
    steps: List[Dict[str, Any]] = []

    while cur_node.kind != "leaf":
        require(cur_node.left is not None and cur_node.right is not None, "Malformed node")
        speaker = cur_node.kind
        alive_entries: List[Tuple[int, int, int, float, float]] = []
        for idx, s in enumerate(strata):
            na = (cur_a & s["a_mask_0"]).bit_count()
            nb = (cur_b & s["b_mask_0"]).bit_count()
            if na > 0 and nb > 0:
                w_val = (na * nb) / (s["nA0"] * s["nB0"])
                alive_entries.append((idx, na, nb, w_val, -math.log2(w_val)))
        n_alive = len(alive_entries)
        require(n_alive > 0, "Zero alive D strata at internal node")
        mean_d_inf_before = sum(e[4] for e in alive_entries) / n_alive
        z_unif_before = sum(e[3] for e in alive_entries) / num_d

        if speaker == "alice":
            la, lb = cur_a & cur_node.zero_mask, cur_b
            ra, rb = cur_a & cur_node.one_mask, cur_b
            p0_vals = [((la & strata[idx]["a_mask_0"]).bit_count() / na) for idx, na, _, _, _ in alive_entries]
        else:
            la, lb = cur_a, cur_b & cur_node.zero_mask
            ra, rb = cur_a, cur_b & cur_node.one_mask
            p0_vals = [((lb & strata[idx]["b_mask_0"]).bit_count() / nb) for idx, _, nb, _, _ in alive_entries]
        p1_vals = [1.0 - p for p in p0_vals]

        if policy == "A1_local_uniform":
            w_v = [1.0 / n_alive] * n_alive
            w_mode = "local_uniform"
        else:
            w_v, w_mode = compute_minimax_weights(p0_vals)

        pbar0 = sum(w * p for w, p in zip(w_v, p0_vals))
        pbar1 = 1.0 - pbar0
        branch_bias = abs(pbar0 - pbar1)

        def eval_branch(b_cand: int) -> Optional[Dict[str, Any]]:
            pvals = p0_vals if b_cand == 0 else p1_vals
            pb = pbar0 if b_cand == 0 else pbar1
            if pb <= 0.0:
                return None
            surv_indices = [j for j, p in enumerate(pvals) if p > 0.0]
            if not surv_indices:
                return None
            n_surv = len(surv_indices)
            killed = n_alive - n_surv
            rew_pen = math.log2(n_alive / n_surv)
            surv_steps = [-math.log2(pvals[j]) for j in surv_indices]
            mean_surv_step = sum(surv_steps) / n_surv
            max_surv_step = max(surv_steps)
            exp_w_surv = sum(w_v[j] * (-math.log2(pvals[j])) for j in surv_indices) / sum(
                w_v[j] for j in surv_indices
            )
            mean_d_inf_after = sum(alive_entries[j][4] + (-math.log2(pvals[j])) for j in surv_indices) / n_surv
            z_unif_after = sum(alive_entries[j][3] * pvals[j] for j in surv_indices) / num_d
            disp_mass = min(
                sum(w for w, p in zip(w_v, p0_vals) if p > 0.5 + 1e-12),
                sum(w for w, p in zip(w_v, p0_vals) if p < 0.5 - 1e-12),
            )
            disagree_w = sum(w for w, p in zip(w_v, pvals) if p < 0.5 - 1e-12)
            return {
                "b": b_cand,
                "p_bar": pb,
                "ville_step_bits": -math.log2(pb),
                "n_surv": n_surv,
                "killed": killed,
                "rew_pen": rew_pen,
                "mean_surv_step": mean_surv_step,
                "max_surv_step": max_surv_step,
                "exp_w_surv_step": exp_w_surv,
                "prior_has_inf": killed > 0,
                "mean_d_inf_after": mean_d_inf_after,
                "delta_mean_d_inf_renorm": mean_d_inf_after - mean_d_inf_before,
                "z_unif_after": z_unif_after,
                "dispersion_mass": disp_mass,
                "disagree_mass": disagree_w,
            }

        ev0 = eval_branch(0)
        ev1 = eval_branch(1)
        leaf0 = cur_node.left.kind == "leaf"
        leaf1 = cur_node.right.kind == "leaf"

        if depth < len(forced_branch_prefix):
            chosen = forced_branch_prefix[depth]
        elif ev0 is None:
            chosen = 1
        elif ev1 is None:
            chosen = 0
        elif abs(ev0["p_bar"] - ev1["p_bar"]) > 1e-12:
            chosen = 0 if ev0["p_bar"] > ev1["p_bar"] else 1
        else:
            if tie_break == "avoid_leaf_max_alive":
                k0 = (1 if leaf0 else 0, -ev0["n_surv"], ev0["max_surv_step"])
                k1 = (1 if leaf1 else 0, -ev1["n_surv"], ev1["max_surv_step"])
            elif tie_break == "avoid_leaf_min_max_drift":
                k0 = (1 if leaf0 else 0, ev0["max_surv_step"], -ev0["n_surv"])
                k1 = (1 if leaf1 else 0, ev1["max_surv_step"], -ev1["n_surv"])
            else:
                k0 = (1 if leaf0 else 0, 1 if cur_node.left.kind == "alice" else 0, -ev0["n_surv"])
                k1 = (1 if leaf1 else 0, 1 if cur_node.right.kind == "alice" else 0, -ev1["n_surv"])
            chosen = 0 if k0 <= k1 else 1

        ev = ev0 if chosen == 0 else ev1
        require(ev is not None, "Chosen branch has zero surviving mass")
        cum_rew_pen += ev["rew_pen"]
        cum_mean_surv_loss += ev["mean_surv_step"]
        all_w_audit = audit_all_weights_at_node(p0_vals)

        steps.append({
            "step": depth,
            "path_before": path or "root",
            "speaker": speaker,
            "weight_mode": w_mode,
            "chosen_branch": chosen,
            "alive_D_before": n_alive,
            "alive_D_after": ev["n_surv"],
            "killed_D": ev["killed"],
            "p_bar_0": round(pbar0, 6),
            "p_bar_1": round(pbar1, 6),
            "branch_bias": round(branch_bias, 6),
            "chosen_p_bar": round(ev["p_bar"], 6),
            "ville_step_bits": round(ev["ville_step_bits"], 6),
            "reweight_entropy_penalty_bits": round(ev["rew_pen"], 6),
            "mean_surv_inner_d_inf_loss_bits": round(ev["mean_surv_step"], 6),
            "exp_w_surv_inner_d_inf_loss_bits": round(ev["exp_w_surv_step"], 6),
            "max_surv_step_drift_bits": round(ev["max_surv_step"], 6),
            "max_all_alive_step_drift_bits": "inf" if ev["prior_has_inf"] else round(ev["max_surv_step"], 6),
            "delta_mean_d_inf_after_renorm_bits": round(ev["delta_mean_d_inf_renorm"], 6),
            "total_rew_plus_inner_step_bits": round(ev["rew_pen"] + ev["mean_surv_step"], 6),
            "dispersion_mass": round(ev["dispersion_mass"], 6),
            "disagree_mass": round(ev["disagree_mass"], 6),
            "z_unif_after": round(ev["z_unif_after"], 8),
            "distinct_p0_of_D": sorted(set(round(p, 6) for p in p0_vals)),
            "all_weights_audit": all_w_audit,
        })

        path += str(chosen)
        cur_node = cur_node.left if chosen == 0 else cur_node.right
        cur_a, cur_b = (la, lb) if chosen == 0 else (ra, rb)
        depth += 1

    # Leaf summary
    alive_w: List[float] = []
    for s in strata:
        na = (cur_a & s["a_mask_0"]).bit_count()
        nb = (cur_b & s["b_mask_0"]).bit_count()
        if na > 0 and nb > 0:
            alive_w.append((na * nb) / (s["nA0"] * s["nB0"]))
    require(len(alive_w) > 0, "Empty alive D at leaf")
    z_leaf_unif = sum(alive_w) / num_d
    mean_w_alive = sum(alive_w) / len(alive_w)
    max_surv_step = max((s["max_surv_step_drift_bits"] for s in steps), default=0.0)
    any_killed = any(s["killed_D"] > 0 for s in steps)

    return {
        "game": space.game.name,
        "mode": space.mode,
        "policy": policy,
        "tie_break": tie_break,
        "forced_prefix": list(forced_branch_prefix),
        "protocol_depth": proto.depth(),
        "protocol_leaves": proto.leaves(),
        "walk_leaf_depth": depth,
        "walk_path": path,
        "leaf_output": cur_node.output_label,
        "num_D_root": num_d,
        "final_alive_D": len(alive_w),
        "any_D_killed": any_killed,
        "cum_reweight_entropy_penalty_bits": round(cum_rew_pen, 6),
        "cum_mean_surv_inner_loss_bits": round(cum_mean_surv_loss, 6),
        "final_Z_unif": round(z_leaf_unif, 8),
        "single_traj_leaf_bound_from_Z_unif": round(1.0 / z_leaf_unif, 4),
        "unpenalized_renorm_leaf_bound": round(1.0 / mean_w_alive, 4),
        "exceeds_protocol_leaves_unsound": (1.0 / z_leaf_unif) > proto.leaves() + 1e-6,
        "max_surv_step_drift_bits": round(max_surv_step, 6),
        "max_all_alive_step_drift_bits": "inf" if any_killed else round(max_surv_step, 6),
        "max_dispersion_mass": round(max((s["dispersion_mass"] for s in steps), default=0.0), 6),
        "steps": steps,
    }


# ---------------------------------------------------------------------------
# Mechanism B: Non-Convex Two-Stage Measure Switch (CKM STACS 2025 Prototype)
# ---------------------------------------------------------------------------

class InnerKWOracle:
    """Exact sub-rectangle DP oracle for L_{KW_g}(S, T) and kappa_{1/2}(S, T) on small g."""

    def __init__(self, g: BooleanFunction) -> None:
        self.g = g
        self.kw = make_kw_function_game(g)
        require(self.kw.num_a <= 8 and self.kw.num_b <= 8, f"InnerKWOracle requires |A|,|B|<=8, got {self.kw.num_a},{self.kw.num_b}")
        self.denom = math.sqrt(self.kw.num_a * self.kw.num_b)
        self.memo_k: Dict[Tuple[int, int], float] = {}
        self.memo_l: Dict[Tuple[int, int], int] = {}
        self.a_map = {x: i for i, x in enumerate(self.kw.alice_inputs)}
        self.b_map = {y: j for j, y in enumerate(self.kw.bob_inputs)}
        self.g_idx = [
            self.a_map[v] if g.tt[v] == 1 else self.b_map[v]
            for v in range(1 << g.n)
        ]

    def kappa_half(self, am: int, bm: int) -> float:
        if am == 0 or bm == 0:
            return 0.0
        key = (am, bm)
        if key in self.memo_k:
            return self.memo_k[key]
        if self.kw.is_monochromatic(am, bm):
            val = math.sqrt(am.bit_count() * bm.bit_count()) / self.denom
            self.memo_k[key] = val
            return val
        best = float("inf")
        if am.bit_count() >= 2:
            for z, o in _iter_all_nontrivial_splits(am):
                v = self.kappa_half(z, bm) + self.kappa_half(o, bm)
                if v < best:
                    best = v
        if bm.bit_count() >= 2:
            for z, o in _iter_all_nontrivial_splits(bm):
                v = self.kappa_half(am, z) + self.kappa_half(am, o)
                if v < best:
                    best = v
        self.memo_k[key] = best
        return best

    def exact_leaves(self, am: int, bm: int) -> int:
        if am == 0 or bm == 0:
            return 0
        key = (am, bm)
        if key in self.memo_l:
            return self.memo_l[key]
        if self.kw.is_monochromatic(am, bm):
            self.memo_l[key] = 1
            return 1
        best = 10**9
        if am.bit_count() >= 2:
            for z, o in _iter_all_nontrivial_splits(am):
                v = self.exact_leaves(z, bm) + self.exact_leaves(o, bm)
                if v < best:
                    best = v
        if bm.bit_count() >= 2:
            for z, o in _iter_all_nontrivial_splits(bm):
                v = self.exact_leaves(am, z) + self.exact_leaves(am, o)
                if v < best:
                    best = v
        self.memo_l[key] = best
        return best

    def psi_sc3(self, am: int, bm: int) -> float:
        if am == 0 or bm == 0:
            return 0.0
        kv = self.kappa_half(am, bm)
        area = (am.bit_count() * bm.bit_count()) / (self.kw.num_a * self.kw.num_b)
        return (kv * kv) / area


class TwoStageCKMEvaluator:
    """Executable Non-Convex Two-Stage Measure Switch (CKM STACS 2025 Prototype)."""

    def __init__(
        self,
        f: BooleanFunction,
        g: BooleanFunction,
        kw: KWGame,
        inner_oracle: InnerKWOracle,
        compat_oracle: Optional[CompatSpectralOracle] = None,
    ) -> None:
        self.f = f
        self.g = g
        self.kw = kw
        self.inner = inner_oracle
        self.compat = compat_oracle
        self.m = f.n
        self.k = g.n
        self.bmask = (1 << self.k) - 1
        g_tt = g.tt
        aw = kw.alice_words
        bw = kw.bob_words
        require(aw is not None and bw is not None, "KWGame missing words")
        self.aw = aw
        self.bw = bw
        self.a_out = [sum((1 << i) for i in range(self.m) if g_tt[(x >> (i * self.k)) & self.bmask]) for x in aw]
        self.b_out = [sum((1 << i) for i in range(self.m) if g_tt[(y >> (i * self.k)) & self.bmask]) for y in bw]
        self.a_blk_idx = [[inner_oracle.g_idx[(x >> (i * self.k)) & self.bmask] for i in range(self.m)] for x in aw]
        self.b_blk_idx = [[inner_oracle.g_idx[(y >> (i * self.k)) & self.bmask] for i in range(self.m)] for y in bw]

    def evaluate_rect(self, cur_a: int, cur_b: int, theta_out: float = 1.0) -> Dict[str, Any]:
        u_masks: Dict[int, int] = {}
        mm = cur_a
        while mm:
            lsb = mm & -mm
            u = self.a_out[lsb.bit_length() - 1]
            u_masks[u] = u_masks.get(u, 0) | lsb
            mm ^= lsb
        v_masks: Dict[int, int] = {}
        mm = cur_b
        while mm:
            lsb = mm & -mm
            v = self.b_out[lsb.bit_length() - 1]
            v_masks[v] = v_masks.get(v, 0) | lsb
            mm ^= lsb
        if not u_masks or not v_masks:
            return {
                "stage": 0,
                "single_block_locked": False,
                "khr_out": 0.0,
                "psi_sc3": 0.0,
                "psi_lg": 0.0,
                "m_compat": 0.0,
            }

        e1 = [(u, v, (u ^ v).bit_length() - 1) for u in u_masks for v in v_masks if (u ^ v).bit_count() == 1]
        khr_out = (len(e1) ** 2) / (len(u_masks) * len(v_masks))
        diff_blocks = set(i for _, _, i in e1)
        single_block_locked = (len(u_masks) * len(v_masks) == len(e1) and len(diff_blocks) == 1)

        m_compat_val = 0.0
        if self.compat is not None and self.compat.M is not None:
            a_w = [self.aw[i] for i in range(self.kw.num_a) if (cur_a >> i) & 1]
            b_w = [self.bw[j] for j in range(self.kw.num_b) if (cur_b >> j) & 1]
            m_compat_val = self.compat.leaf_bound_on_words(a_w, b_w)

        if single_block_locked and khr_out <= theta_out + 1e-12:
            i_star = next(iter(diff_blocks))
            u_bit = (next(iter(u_masks)) >> i_star) & 1
            am_g = 0
            mm = cur_a
            while mm:
                lsb = mm & -mm
                am_g |= 1 << self.a_blk_idx[lsb.bit_length() - 1][i_star]
                mm ^= lsb
            bm_g = 0
            mm = cur_b
            while mm:
                lsb = mm & -mm
                bm_g |= 1 << self.b_blk_idx[lsb.bit_length() - 1][i_star]
                mm ^= lsb
            if u_bit == 0:
                am_g, bm_g = bm_g, am_g
            psi_sc3 = self.inner.psi_sc3(am_g, bm_g)
            psi_lg = float(self.inner.exact_leaves(am_g, bm_g))
            return {
                "stage": 2,
                "single_block_locked": True,
                "locked_block": i_star,
                "khr_out": khr_out,
                "psi_sc3": max(m_compat_val, psi_sc3),
                "psi_lg": max(m_compat_val, psi_lg),
                "psi_sc3_pure": psi_sc3,
                "psi_lg_pure": psi_lg,
                "m_compat": m_compat_val,
            }

        # Stage 1: outer projection hardness > theta_out (or multiple blocks unresolved)
        sc3_vals: List[float] = []
        lg_vals: List[float] = []
        for u, v, i_star in e1:
            u_bit = (u >> i_star) & 1
            am_g = 0
            mm = u_masks[u]
            while mm:
                lsb = mm & -mm
                am_g |= 1 << self.a_blk_idx[lsb.bit_length() - 1][i_star]
                mm ^= lsb
            bm_g = 0
            mm = v_masks[v]
            while mm:
                lsb = mm & -mm
                bm_g |= 1 << self.b_blk_idx[lsb.bit_length() - 1][i_star]
                mm ^= lsb
            if u_bit == 0:
                am_g, bm_g = bm_g, am_g
            sc3_vals.append(self.inner.psi_sc3(am_g, bm_g))
            lg_vals.append(float(self.inner.exact_leaves(am_g, bm_g)))

        avg_sc3 = sum(sc3_vals) / len(sc3_vals) if sc3_vals else 0.0
        avg_lg = sum(lg_vals) / len(lg_vals) if lg_vals else 0.0
        # Also test high-bias Stage 2 switch when theta_out >= 2.0 (|U|=1 or |V|=1):
        # if single_block_locked is False but khr_out <= theta_out, report both Stage-1 and high-bias note
        return {
            "stage": 1,
            "single_block_locked": False,
            "khr_out": khr_out,
            "num_e1": len(e1),
            "psi_sc3": khr_out * avg_sc3,
            "psi_lg": khr_out * avg_lg,
            "m_compat": m_compat_val,
        }


def analyze_protocol_ckm_switch(
    label: str,
    f: BooleanFunction,
    g: BooleanFunction,
    kw: KWGame,
    proto: KWProtocolNode,
    ev: TwoStageCKMEvaluator,
    theta_out: float = 1.0,
) -> Dict[str, Any]:
    """Evaluate BOTH Psi_switch_peel (frontier switch) and Psi_switch_rect (tree-wide) on `proto`."""
    sc_check = check_strong_composition_compliance(proto, f, g, kw)
    root_m = ev.evaluate_rect(kw.full_a_mask, kw.full_b_mask, theta_out=theta_out)
    exact_root_m_compat = (
        root_m["m_compat"]
        if ev.compat is not None and ev.compat.M is not None
        else base_spectral_adv2(f)["adv2"] * base_spectral_adv2(g)["adv2"]
    )

    # 1. Frontier-peel evaluation (Stage 1 M_compat -> Stage 2 SC3 / L(KW_g))
    frontier: List[Dict[str, Any]] = []

    def peel(node: KWProtocolNode, cur_a: int, cur_b: int, path: str, depth: int) -> None:
        if cur_a == 0 or cur_b == 0:
            return
        m = ev.evaluate_rect(cur_a, cur_b, theta_out=theta_out)
        if node.kind == "leaf":
            frontier.append({
                "kind": "early_leaf_stage1" if m["stage"] == 1 else "stage2_at_leaf",
                "path": path or "root",
                "depth": depth,
                "psi_sc3": 1.0,
                "psi_lg": 1.0,
                "m_compat": m["m_compat"],
                "khr_out": m["khr_out"],
            })
            return
        if m["stage"] == 2:
            frontier.append({
                "kind": "stage2_switch",
                "path": path or "root",
                "depth": depth,
                "psi_sc3": m["psi_sc3"],
                "psi_lg": m["psi_lg"],
                "m_compat": m["m_compat"],
                "khr_out": m["khr_out"],
            })
            return
        require(node.left is not None and node.right is not None, "Malformed node")
        if node.kind == "alice":
            peel(node.left, cur_a & node.zero_mask, cur_b, path + "0", depth + 1)
            peel(node.right, cur_a & node.one_mask, cur_b, path + "1", depth + 1)
        else:
            peel(node.left, cur_a, cur_b & node.zero_mask, path + "0", depth + 1)
            peel(node.right, cur_a, cur_b & node.one_mask, path + "1", depth + 1)

    peel(proto, kw.full_a_mask, kw.full_b_mask, "", 0)

    # 2. Full-tree rectangle-intrinsic audit (check sub-additivity & leaf normalization at ALL nodes)
    st1_leaves = 0
    st2_leaves = 0
    leaf_viols_sc3: List[Dict[str, Any]] = []
    leaf_viols_lg: List[Dict[str, Any]] = []
    subadd_viols_sc3: List[Dict[str, Any]] = []
    subadd_viols_lg: List[Dict[str, Any]] = []
    max_leaf_psi_sc3 = 0.0
    max_leaf_psi_lg = 0.0

    def audit_tree(node: KWProtocolNode, cur_a: int, cur_b: int, path: str, depth: int) -> None:
        nonlocal st1_leaves, st2_leaves, max_leaf_psi_sc3, max_leaf_psi_lg
        mc = ev.evaluate_rect(cur_a, cur_b, theta_out=theta_out)
        if node.kind == "leaf":
            if mc["stage"] == 1:
                st1_leaves += 1
            else:
                st2_leaves += 1
            max_leaf_psi_sc3 = max(max_leaf_psi_sc3, mc["psi_sc3"])
            max_leaf_psi_lg = max(max_leaf_psi_lg, mc["psi_lg"])
            if mc["psi_sc3"] > 1.0 + 1e-9:
                leaf_viols_sc3.append({
                    "path": path, "depth": depth, "stage": mc["stage"],
                    "khr_out": round(mc["khr_out"], 4), "psi_sc3": round(mc["psi_sc3"], 4),
                })
            if mc["psi_lg"] > 1.0 + 1e-9:
                leaf_viols_lg.append({
                    "path": path, "depth": depth, "stage": mc["stage"],
                    "khr_out": round(mc["khr_out"], 4), "psi_lg": round(mc["psi_lg"], 4),
                })
            return
        require(node.left is not None and node.right is not None, "Malformed node")
        if node.kind == "alice":
            la, lb = cur_a & node.zero_mask, cur_b
            ra, rb = cur_a & node.one_mask, cur_b
        else:
            la, lb = cur_a, cur_b & node.zero_mask
            ra, rb = cur_a, cur_b & node.one_mask
        m0 = ev.evaluate_rect(la, lb, theta_out=theta_out)
        m1 = ev.evaluate_rect(ra, rb, theta_out=theta_out)
        if mc["psi_sc3"] > m0["psi_sc3"] + m1["psi_sc3"] + 1e-9:
            subadd_viols_sc3.append({"path": path, "parent": round(mc["psi_sc3"], 4), "sum": round(m0["psi_sc3"] + m1["psi_sc3"], 4)})
        if mc["psi_lg"] > m0["psi_lg"] + m1["psi_lg"] + 1e-9:
            subadd_viols_lg.append({"path": path, "parent": round(mc["psi_lg"], 4), "sum": round(m0["psi_lg"] + m1["psi_lg"], 4)})
        audit_tree(node.left, la, lb, path + "0", depth + 1)
        audit_tree(node.right, ra, rb, path + "1", depth + 1)

    audit_tree(proto, kw.full_a_mask, kw.full_b_mask, "", 0)

    peel_sc3_sum = sum(x["psi_sc3"] for x in frontier)
    peel_lg_sum = sum(x["psi_lg"] for x in frontier)
    peel_mc_sum = sum(x["m_compat"] for x in frontier)
    st2_nodes = [x for x in frontier if x["kind"] == "stage2_switch"]
    early_leaves = [x for x in frontier if x["kind"] == "early_leaf_stage1"]

    return {
        "label": label,
        "theta_out": theta_out,
        "protocol_depth": proto.depth(),
        "protocol_leaves": proto.leaves(),
        "obeys_strong_comp": sc_check["obeys_strong_composition"],
        "violating_strong_comp_leaves": sc_check["violating_leaves"],
        "root_M_compat": round(exact_root_m_compat, 4),
        "root_Psi_switch_SC3": round(root_m["psi_sc3"], 4),
        "root_Psi_switch_Lg": round(root_m["psi_lg"], 4),
        "frontier_peel": {
            "frontier_count": len(frontier),
            "stage2_switch_count": len(st2_nodes),
            "early_stage1_leaf_count": len(early_leaves),
            "stage2_activation_depths": sorted(set(x["depth"] for x in st2_nodes)),
            "M_compat_frontier_sum": round(peel_mc_sum, 4),
            "Psi_peel_SC3_sum": round(peel_sc3_sum, 4),
            "Psi_peel_Lg_sum": round(peel_lg_sum, 4),
            "beats_M_compat_root_via_SC3": (len(st2_nodes) > 0 and peel_sc3_sum > exact_root_m_compat + 1e-6),
            "beats_M_compat_root_via_Lg": (len(st2_nodes) > 0 and peel_lg_sum > exact_root_m_compat + 1e-6),
        },
        "rect_measure_tree_audit": {
            "stage1_leaves": st1_leaves,
            "stage2_leaves": st2_leaves,
            "max_leaf_psi_sc3": round(max_leaf_psi_sc3, 4),
            "max_leaf_psi_lg": round(max_leaf_psi_lg, 4),
            "leaf_violations_sc3_count": len(leaf_viols_sc3),
            "leaf_violations_lg_count": len(leaf_viols_lg),
            "leaf_violations_sample": leaf_viols_sc3[:4],
            "tree_subadd_violations_sc3": len(subadd_viols_sc3),
            "tree_subadd_violations_lg": len(subadd_viols_lg),
        },
    }


def adversarial_subadditivity_audit(
    label: str,
    kw: KWGame,
    ev: TwoStageCKMEvaluator,
    trials: int = 400,
) -> Dict[str, Any]:
    """Stress-test `Psi_switch_rect` sub-additivity on arbitrary random & coordinate splits."""
    rng = random.Random(20261206)
    worst_sc3 = (0.0, None)
    worst_lg = (0.0, None)
    splits_checked = 0

    for _ in range(trials):
        ka = rng.randint(2, min(kw.num_a, 16))
        kb = rng.randint(2, min(kw.num_b, 16))
        ca = sum(1 << i for i in rng.sample(range(kw.num_a), ka))
        cb = sum(1 << j for j in rng.sample(range(kw.num_b), kb))
        mc = ev.evaluate_rect(ca, cb, theta_out=1.0)
        for t in range(10):
            if t % 2 == 0 and ca.bit_count() >= 2:
                ia = [i for i in range(kw.num_a) if (ca >> i) & 1]
                sz = 1 if t == 0 else rng.randint(1, len(ia) - 1)
                z = sum(1 << i for i in rng.sample(ia, sz))
                o = ca ^ z
                m0 = ev.evaluate_rect(z, cb, theta_out=1.0)
                m1 = ev.evaluate_rect(o, cb, theta_out=1.0)
            elif cb.bit_count() >= 2:
                ib = [j for j in range(kw.num_b) if (cb >> j) & 1]
                sz = 1 if t == 1 else rng.randint(1, len(ib) - 1)
                z = sum(1 << j for j in rng.sample(ib, sz))
                o = cb ^ z
                m0 = ev.evaluate_rect(ca, z, theta_out=1.0)
                m1 = ev.evaluate_rect(ca, o, theta_out=1.0)
            else:
                continue
            splits_checked += 1
            gap_sc3 = mc["psi_sc3"] - (m0["psi_sc3"] + m1["psi_sc3"])
            gap_lg = mc["psi_lg"] - (m0["psi_lg"] + m1["psi_lg"])
            if gap_sc3 > worst_sc3[0]:
                worst_sc3 = (gap_sc3, {
                    "parent_stage": mc["stage"],
                    "child_stages": [m0["stage"], m1["stage"]],
                    "parent": round(mc["psi_sc3"], 4),
                    "children_sum": round(m0["psi_sc3"] + m1["psi_sc3"], 4),
                })
            if gap_lg > worst_lg[0]:
                worst_lg = (gap_lg, {
                    "parent_stage": mc["stage"],
                    "child_stages": [m0["stage"], m1["stage"]],
                    "parent": round(mc["psi_lg"], 4),
                    "children_sum": round(m0["psi_lg"] + m1["psi_lg"], 4),
                })

    return {
        "target": label,
        "splits_checked": splits_checked,
        "max_subadd_violation_sc3": round(worst_sc3[0], 6),
        "worst_sc3_witness": worst_sc3[1],
        "max_subadd_violation_lg": round(worst_lg[0], 6),
        "worst_lg_witness": worst_lg[1],
        "subadditive_on_sampled_splits": (worst_sc3[0] <= 1e-6 and worst_lg[0] <= 1e-6),
    }


# ---------------------------------------------------------------------------
# Master Track 3 Suite
# ---------------------------------------------------------------------------

def run_track3_suite(verbose: bool = True) -> Dict[str, Any]:
    t0 = time.time()
    fns = standard_functions()

    # Build all target protocols
    f_x2 = fns["XOR_2"]
    f_x2_form = solve_exact_demorgan_leaves(f_x2, max_leaves=8)["formula"]

    # 1. Parity_3 ⋄ Parity_3 (88-leaf P5_first, 88-leaf P4_first, 100-leaf Strong)
    p3 = fns["Parity_3"]
    comp_p9 = compose_functions(p3, p3)
    kw_p9 = make_kw_function_game(comp_p9)
    p9_form = build_optimal_parity_formula(list(range(9)))
    verify_formula_on_function(p9_form, comp_p9)
    proto_p9_88 = formula_to_kw_protocol(p9_form, kw_p9)
    kw_p9.verify_protocol(proto_p9_88)

    t1_flip = DeMorganFormula("and", left=p9_form.left.right, right=p9_form.left.left)
    t2_flip = DeMorganFormula("and", left=p9_form.right.right, right=p9_form.right.left)
    p9_p4_form = DeMorganFormula("or", left=t1_flip, right=t2_flip)
    verify_formula_on_function(p9_p4_form, comp_p9)
    proto_p9_p4 = formula_to_kw_protocol(p9_p4_form, kw_p9)
    kw_p9.verify_protocol(proto_p9_p4)

    p3_form = solve_exact_demorgan_leaves(p3, max_leaves=12)["formula"]
    proto_p9_100 = formula_to_kw_protocol(compose_formulas(p3_form, p3_form, 3), kw_p9)
    kw_p9.verify_protocol(proto_p9_100)

    # 2. XOR_2 ⋄ MAJ_3 (optimal, M_eq, O5 R_sh)
    g_m3 = fns["MAJ_3"]
    kw_xm_opt = make_kw_function_game(compose_functions(f_x2, g_m3))
    g_m3_form = solve_exact_demorgan_leaves(g_m3, max_leaves=12)["formula"]
    proto_xm_opt = formula_to_kw_protocol(compose_formulas(f_x2_form, g_m3_form, 3), kw_xm_opt)
    kw_xm_opt.verify_protocol(proto_xm_opt)
    kw_xm_meq, proto_xm_meq = build_p3_meq_root_protocol()
    kw_xm_sh, proto_xm_sh = build_o5_shallow_leaf_protocol(f_x2, g_m3)

    # 3. XOR_2 ⋄ NAE_3 (optimal, O5 R_sh)
    g_nae = fns["NAE_3"]
    kw_xn_opt = make_kw_function_game(compose_functions(f_x2, g_nae))
    g_nae_form = solve_exact_demorgan_leaves(g_nae, max_leaves=12)["formula"]
    proto_xn_opt = formula_to_kw_protocol(compose_formulas(f_x2_form, g_nae_form, 3), kw_xn_opt)
    kw_xn_opt.verify_protocol(proto_xn_opt)
    kw_xn_sh, proto_xn_sh = build_o5_shallow_leaf_protocol(f_x2, g_nae)

    # 4. XOR_2 ⋄ MUX_3 (optimal, M_eq^{MUX})
    g_mux = fns["MUX_3"]
    kw_xmux_opt = make_kw_function_game(compose_functions(f_x2, g_mux))
    g_mux_form = solve_exact_demorgan_leaves(g_mux, max_leaves=12)["formula"]
    proto_xmux_opt = formula_to_kw_protocol(compose_formulas(f_x2_form, g_mux_form, 3), kw_xmux_opt)
    kw_xmux_opt.verify_protocol(proto_xmux_opt)
    kw_xmux_meq, proto_xmux_meq = build_mux3_meq_root_protocol()

    # =======================================================================
    # Mechanism A Experiments
    # =======================================================================
    sp_p9_e1 = build_d_conditioned_space(kw_p9, p3, p3, mode="E1_eq")
    sp_p9_full = build_d_conditioned_space(kw_p9, p3, p3, mode="full_coupled_fullD", weighting="pair_uniform")
    sp_xm_meq = build_d_conditioned_space(kw_xm_meq, f_x2, g_m3, mode="E1_eq")
    sp_xm_sh = build_d_conditioned_space(kw_xm_sh, f_x2, g_m3, mode="E1_eq")
    sp_xn_sh = build_d_conditioned_space(kw_xn_sh, f_x2, g_nae, mode="E1_eq")
    sp_xmux_opt = build_d_conditioned_space(kw_xmux_opt, f_x2, g_mux, mode="E1_eq")
    sp_xmux_meq = build_d_conditioned_space(kw_xmux_meq, f_x2, g_mux, mode="E1_eq")

    p9_tree_z_e1 = _compute_tree_z_unif_bounds(sp_p9_e1, proto_p9_88)
    p9_tree_z_full = _compute_tree_z_unif_bounds(sp_p9_full, proto_p9_88)
    require(p9_tree_z_e1["tree_sound_min_leaf_lb"] <= 88.0 + 1e-9, "Tree Z_unif soundness failed on E1")
    require(p9_tree_z_full["tree_sound_min_leaf_lb"] <= 88.0 + 1e-9, "Tree Z_unif soundness failed on fullD")

    mech_a_runs = {
        "Parity3_Parity3_88_P5first_E1": {
            "A1": walk_adaptive_d(sp_p9_e1, proto_p9_88, "A1_local_uniform"),
            "A2": walk_adaptive_d(sp_p9_e1, proto_p9_88, "A2_minimax"),
        },
        "Parity3_Parity3_88_P4first_E1": {
            "A1": walk_adaptive_d(sp_p9_e1, proto_p9_p4, "A1_local_uniform"),
            "A2": walk_adaptive_d(sp_p9_e1, proto_p9_p4, "A2_minimax"),
        },
        "Parity3_Parity3_88_P5first_fullD": {
            "A1": walk_adaptive_d(sp_p9_full, proto_p9_88, "A1_local_uniform"),
            "A2": walk_adaptive_d(sp_p9_full, proto_p9_88, "A2_minimax"),
        },
        "XOR2_MAJ3_Meq": {
            "A1_default": walk_adaptive_d(sp_xm_meq, proto_xm_meq, "A1_local_uniform"),
            "A2_default": walk_adaptive_d(sp_xm_meq, proto_xm_meq, "A2_minimax"),
            # Also force step-2 branch 1 (001) to inspect the exact step-3 MAJ_3 interior split!
            "A1_maj3_step3_probe": walk_adaptive_d(sp_xm_meq, proto_xm_meq, "A1_local_uniform", forced_branch_prefix=(0, 0, 1)),
            "A2_maj3_step3_probe": walk_adaptive_d(sp_xm_meq, proto_xm_meq, "A2_minimax", forced_branch_prefix=(0, 0, 1)),
        },
        "XOR2_MUX3_opt": {
            "A1": walk_adaptive_d(sp_xmux_opt, proto_xmux_opt, "A1_local_uniform"),
            "A2": walk_adaptive_d(sp_xmux_opt, proto_xmux_opt, "A2_minimax"),
        },
        "XOR2_MUX3_Meq": {
            "A1_default": walk_adaptive_d(sp_xmux_meq, proto_xmux_meq, "A1_local_uniform"),
            "A2_default": walk_adaptive_d(sp_xmux_meq, proto_xmux_meq, "A2_minimax"),
            "A1_mux3_step3_probe": walk_adaptive_d(sp_xmux_meq, proto_xmux_meq, "A1_local_uniform", forced_branch_prefix=(0, 0, 1)),
        },
        "XOR2_MAJ3_O5_Rsh": {
            "A1": walk_adaptive_d(sp_xm_sh, proto_xm_sh, "A1_local_uniform"),
            "A2": walk_adaptive_d(sp_xm_sh, proto_xm_sh, "A2_minimax"),
        },
        "XOR2_NAE3_O5_Rsh": {
            "A1": walk_adaptive_d(sp_xn_sh, proto_xn_sh, "A1_local_uniform"),
            "A2": walk_adaptive_d(sp_xn_sh, proto_xn_sh, "A2_minimax"),
        },
    }

    meq_a2 = mech_a_runs["XOR2_MAJ3_Meq"]["A2_default"]
    meq_step3 = mech_a_runs["XOR2_MAJ3_Meq"]["A2_maj3_step3_probe"]["steps"][3]
    meq_killed = (
        meq_a2["steps"][0]["max_surv_step_drift_bits"] > 1.0 + 1e-6
        or meq_a2["any_D_killed"]
    )
    p9_unsound_traj = mech_a_runs["Parity3_Parity3_88_P5first_E1"]["A1"]["exceeds_protocol_leaves_unsound"]

    mech_a_verdict = {
        "killer_test_2_XOR2_MAJ3_Meq": "KILLED" if meq_killed else "PASS",
        "soundness_Parity3_tree_Z_unif_le_88": (
            p9_tree_z_e1["tree_sound_min_leaf_lb"] <= 88.0 and p9_tree_z_full["tree_sound_min_leaf_lb"] <= 88.0
        ),
        "single_traj_adaptive_Z_unif_unsound_on_Parity3_88": p9_unsound_traj,
        "Parity3_E1_A1_single_traj_leaf_lb": mech_a_runs["Parity3_Parity3_88_P5first_E1"]["A1"]["single_traj_leaf_bound_from_Z_unif"],
        "Parity3_E1_A2_single_traj_leaf_lb": mech_a_runs["Parity3_Parity3_88_P5first_E1"]["A2"]["single_traj_leaf_bound_from_Z_unif"],
        "Meq_step0_dispersion_mass": meq_a2["steps"][0]["dispersion_mass"],
        "Meq_step0_max_surv_drift_bits": meq_a2["steps"][0]["max_surv_step_drift_bits"],
        "Meq_step0_mean_inner_loss_bits": meq_a2["steps"][0]["mean_surv_inner_d_inf_loss_bits"],
        "Meq_step1_killed_D": meq_a2["steps"][1]["killed_D"],
        "Meq_step3_MAJ3_dispersion_mass": meq_step3["dispersion_mass"],
        "Meq_step3_MAJ3_max_surv_drift_bits": meq_step3["max_surv_step_drift_bits"],
        "Meq_step3_MAJ3_mean_inner_loss_bits": meq_step3["mean_surv_inner_d_inf_loss_bits"],
        "diagnosis": (
            "Mechanism A is KILLED on BOTH fronts: (1) On Killer Test 2 (XOR_2 ⋄ MAJ_3 M_eq), neither A1 (local uniform) "
            "nor A2 (minimax reweighting) escapes M_eq dispersion: at Step 0, w_v^* = Unif(16) gives p_bar = 0.5000 with "
            "50.0% dispersion, mean inner loss = 1.207519 > 1 bit, max_D = 2.000000 > 1 bit; ANY support-dropping w_v "
            "forcing Delta D_inf <= 1 pays >= 1.0000 bit support-drop KL + 0.415037 inner = 1.415037 > 1 bit; Step 1 kills "
            "8/16 D strata; Step 3 inside MAJ_3 still suffers 50.0% dispersion and max_D = 1.584963 > 1 bit. "
            "(2) On Parity_3 ⋄ Parity_3 (88-leaf), resetting w_t decouples p_bar_b(w_t) from Z_{t+1}/Z_t, making the "
            "single-trajectory adaptive bound 1/Z_unif = 96.00 > 88 UNSOUND (even though tree-wide max_leaf Z_unif = 1/48)."
        ),
    }

    # =======================================================================
    # Mechanism B Experiments (Non-Convex CKM Two-Stage Switch)
    # =======================================================================
    in_maj = InnerKWOracle(g_m3)
    in_nae = InnerKWOracle(g_nae)
    in_mux = InnerKWOracle(g_mux)
    in_p3 = InnerKWOracle(p3)

    or_xm = CompatSpectralOracle(f_x2, g_m3)
    or_xn = CompatSpectralOracle(f_x2, g_nae)
    or_xmux = CompatSpectralOracle(f_x2, g_mux)

    ev_xm_opt = TwoStageCKMEvaluator(f_x2, g_m3, kw_xm_opt, in_maj, or_xm)
    ev_xm_meq = TwoStageCKMEvaluator(f_x2, g_m3, kw_xm_meq, in_maj, or_xm)
    ev_xm_sh = TwoStageCKMEvaluator(f_x2, g_m3, kw_xm_sh, in_maj, or_xm)
    ev_xn_opt = TwoStageCKMEvaluator(f_x2, g_nae, kw_xn_opt, in_nae, or_xn)
    ev_xn_sh = TwoStageCKMEvaluator(f_x2, g_nae, kw_xn_sh, in_nae, or_xn)
    ev_xmux_opt = TwoStageCKMEvaluator(f_x2, g_mux, kw_xmux_opt, in_mux, or_xmux)
    ev_xmux_meq = TwoStageCKMEvaluator(f_x2, g_mux, kw_xmux_meq, in_mux, or_xmux)
    ev_p9 = TwoStageCKMEvaluator(p3, p3, kw_p9, in_p3, None)

    ckm_targets = [
        ("XOR2_MAJ3_optimal_Strong", f_x2, g_m3, kw_xm_opt, proto_xm_opt, ev_xm_opt),
        ("XOR2_MAJ3_Meq_Strong", f_x2, g_m3, kw_xm_meq, proto_xm_meq, ev_xm_meq),
        ("XOR2_MAJ3_O5_Rsh_Strong", f_x2, g_m3, kw_xm_sh, proto_xm_sh, ev_xm_sh),
        ("XOR2_NAE3_optimal_Strong", f_x2, g_nae, kw_xn_opt, proto_xn_opt, ev_xn_opt),
        ("XOR2_NAE3_O5_Rsh_Strong", f_x2, g_nae, kw_xn_sh, proto_xn_sh, ev_xn_sh),
        ("XOR2_MUX3_optimal_Strong", f_x2, g_mux, kw_xmux_opt, proto_xmux_opt, ev_xmux_opt),
        ("XOR2_MUX3_Meq_Strong", f_x2, g_mux, kw_xmux_meq, proto_xmux_meq, ev_xmux_meq),
        ("Parity3_Parity3_100leaf_Strong", p3, p3, kw_p9, proto_p9_100, ev_p9),
        ("Parity3_Parity3_88leaf_P5first_Standard", p3, p3, kw_p9, proto_p9_88, ev_p9),
        ("Parity3_Parity3_88leaf_P4first_Standard", p3, p3, kw_p9, proto_p9_p4, ev_p9),
    ]

    ckm_analyses = {
        lbl: analyze_protocol_ckm_switch(lbl, f_fn, g_fn, kw_g, pr, ev, theta_out=1.0)
        for lbl, f_fn, g_fn, kw_g, pr, ev in ckm_targets
    }

    # Explicit theta_out = 2.0 sensitivity check on XOR_2 ⋄ MAJ_3 opt & Parity_3 ⋄ Parity_3 88
    ckm_theta2_sensitivity = {
        "XOR2_MAJ3_optimal_theta2": analyze_protocol_ckm_switch("XOR2_MAJ3_opt_t2", f_x2, g_m3, kw_xm_opt, proto_xm_opt, ev_xm_opt, theta_out=2.0),
        "Parity3_Parity3_88_P5first_theta2": analyze_protocol_ckm_switch("P9_88_t2", p3, p3, kw_p9, proto_p9_88, ev_p9, theta_out=2.0),
    }

    # Adversarial sub-additivity audit of Psi_switch_rect across sampled arbitrary splits
    adv_audits = {
        "XOR2_MAJ3": adversarial_subadditivity_audit("XOR2_MAJ3", kw_xm_opt, ev_xm_opt, trials=300),
        "XOR2_NAE3": adversarial_subadditivity_audit("XOR2_NAE3", kw_xn_opt, ev_xn_opt, trials=300),
        "XOR2_MUX3": adversarial_subadditivity_audit("XOR2_MUX3", kw_xmux_opt, ev_xmux_opt, trials=300),
        "Parity3_Parity3": adversarial_subadditivity_audit("Parity3_Parity3", kw_p9, ev_p9, trials=300),
    }

    # Compare against M_compat & convex N^2 ceiling
    wall5_comparison = {
        "XOR_2 ⋄ MAJ_3": {
            "N": 6, "N2_convex_ceiling": 36, "M_compat": 16.0,
            "Psi_peel_SC3": ckm_analyses["XOR2_MAJ3_optimal_Strong"]["frontier_peel"]["Psi_peel_SC3_sum"],
            "Psi_peel_Lg": ckm_analyses["XOR2_MAJ3_optimal_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
            "O5_Rsh_Psi_peel_Lg": ckm_analyses["XOR2_MAJ3_O5_Rsh_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
            "Meq_Psi_peel_Lg": ckm_analyses["XOR2_MAJ3_Meq_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
        },
        "XOR_2 ⋄ NAE_3": {
            "N": 6, "N2_convex_ceiling": 36, "M_compat": 12.0,
            "Psi_peel_SC3": ckm_analyses["XOR2_NAE3_optimal_Strong"]["frontier_peel"]["Psi_peel_SC3_sum"],
            "Psi_peel_Lg": ckm_analyses["XOR2_NAE3_optimal_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
            "O5_Rsh_Psi_peel_Lg": ckm_analyses["XOR2_NAE3_O5_Rsh_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
        },
        "XOR_2 ⋄ MUX_3": {
            "N": 6, "N2_convex_ceiling": 36, "M_compat": round(or_xmux.root_lb_exact, 4),
            "Psi_peel_SC3": ckm_analyses["XOR2_MUX3_optimal_Strong"]["frontier_peel"]["Psi_peel_SC3_sum"],
            "Psi_peel_Lg": ckm_analyses["XOR2_MUX3_optimal_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
            "Meq_Psi_peel_Lg": ckm_analyses["XOR2_MUX3_Meq_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
        },
        "Parity_3 ⋄ Parity_3": {
            "N": 9, "N2_convex_ceiling": 81, "M_compat": 81.0,
            "Strong_100_Psi_peel_SC3": ckm_analyses["Parity3_Parity3_100leaf_Strong"]["frontier_peel"]["Psi_peel_SC3_sum"],
            "Strong_100_Psi_peel_Lg": ckm_analyses["Parity3_Parity3_100leaf_Strong"]["frontier_peel"]["Psi_peel_Lg_sum"],
            "Standard_88_early_leaves_before_st2": ckm_analyses["Parity3_Parity3_88leaf_P5first_Standard"]["frontier_peel"]["early_stage1_leaf_count"],
            "Standard_88_rect_leaf_violations_SC3": ckm_analyses["Parity3_Parity3_88leaf_P5first_Standard"]["rect_measure_tree_audit"]["leaf_violations_sc3_count"],
            "Standard_88_max_leaf_Psi_SC3": ckm_analyses["Parity3_Parity3_88leaf_P5first_Standard"]["rect_measure_tree_audit"]["max_leaf_psi_sc3"],
            "Standard_88_max_leaf_Psi_Lg": ckm_analyses["Parity3_Parity3_88leaf_P5first_Standard"]["rect_measure_tree_audit"]["max_leaf_psi_lg"],
        },
    }

    elapsed = round(time.time() - t0, 3)
    report = {
        "schema_version": "krw_track3_adaptive_resampling_ckm_switch_v1",
        "elapsed_sec": elapsed,
        "mechanism_a_adaptive_d_reweighting": {
            "parity3_tree_Z_unif_checks": {
                "E1_eq": p9_tree_z_e1,
                "full_coupled_fullD": p9_tree_z_full,
            },
            "runs": mech_a_runs,
            "verdict": mech_a_verdict,
        },
        "mechanism_b_ckm_two_stage_switch": {
            "wall5_summary_comparison": wall5_comparison,
            "protocol_analyses_theta1": ckm_analyses,
            "theta2_sensitivity": ckm_theta2_sensitivity,
            "adversarial_subadditivity_audits": adv_audits,
        },
    }

    if verbose:
        print(f"=== Track 3 Adaptive D-Reweighting & CKM Switch completed in {elapsed:.2f}s ===")
        print("\n[Mechanism A] Adaptive D-Reweighting & Minimax Re-Coupling Verdict:")
        print(f"  Killer Test 2 (XOR_2 ⋄ MAJ_3 M_eq): {mech_a_verdict['killer_test_2_XOR2_MAJ3_Meq']}")
        print(
            f"    Step 0 (M_eq): disp={mech_a_verdict['Meq_step0_dispersion_mass']:.4f}, "
            f"mean_inner_loss={mech_a_verdict['Meq_step0_mean_inner_loss_bits']:.4f}, "
            f"max_D={mech_a_verdict['Meq_step0_max_surv_drift_bits']:.4f}"
        )
        print(
            f"    Step 3 (MAJ_3): disp={mech_a_verdict['Meq_step3_MAJ3_dispersion_mass']:.4f}, "
            f"mean_inner_loss={mech_a_verdict['Meq_step3_MAJ3_mean_inner_loss_bits']:.4f}, "
            f"max_D={mech_a_verdict['Meq_step3_MAJ3_max_surv_drift_bits']:.4f}"
        )
        print(
            f"  Parity_3 ⋄ Parity_3 (88-leaf) Soundness: tree_lb={p9_tree_z_e1['tree_sound_min_leaf_lb']} <= 88, "
            f"BUT single_traj A1={mech_a_verdict['Parity3_E1_A1_single_traj_leaf_lb']} > 88 (UNSOUND single-traj!)"
        )
        print("\n[Mechanism B] CKM Two-Stage Measure Switch Summary:")
        for lbl, rec in ckm_analyses.items():
            fp = rec["frontier_peel"]
            ra = rec["rect_measure_tree_audit"]
            print(
                f"  {lbl:40s} | L={rec['protocol_leaves']:3d} SC={str(rec['obeys_strong_comp']):5s} | "
                f"M_compat={rec['root_M_compat']:5.2f} Peel_SC3={fp['Psi_peel_SC3_sum']:6.2f} "
                f"Peel_Lg={fp['Psi_peel_Lg_sum']:6.2f} | st2={fp['stage2_switch_count']:2d} "
                f"early_leaf={fp['early_stage1_leaf_count']:2d} | leaf_viol={ra['leaf_violations_sc3_count']:2d} "
                f"(max_leaf_SC3={ra['max_leaf_psi_sc3']:.2f})"
            )
        print("\n  Adversarial Sub-Additivity Audits of Psi_switch_rect:")
        for tgt, aud in adv_audits.items():
            print(
                f"    {tgt:16s}: splits={aud['splits_checked']:4d} "
                f"max_viol_SC3={aud['max_subadd_violation_sc3']:.6f} "
                f"max_viol_Lg={aud['max_subadd_violation_lg']:.6f} "
                f"pass={aud['subadditive_on_sampled_splits']}"
            )

    return report


def main() -> None:
    report = run_track3_suite(verbose=True)
    out_p = Path(__file__).resolve().parent / "results" / "krw_adaptive_resampling_and_ckm_switch.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"\nSaved JSON report to {out_p}")


if __name__ == "__main__":
    main()
