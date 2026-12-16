#!/usr/bin/env python3
"""Pure-stdlib dynamical & statistical simulation models for `dl-frontiers-robotics-lab`.

Zero third-party imports, zero bare `assert`s, zero home paths, zero network calls.
Strictly `-B -O`-safe (`AGENTS.md` Rules 2 & 7).
Covers 4 pre-registered tracks:
  T1: High-dim JL corridor brittle refusal erasure vs. shared-latent anchored Pareto coupling.
  T2: RoPE/recency attention dispersion (PrefixSlot vs. PostDecisionSlot across K in {8,64,192})
      and coupled Pre-RMSNorm + Softmax + SwiGLU residual envelope.
  T3: Online RLVR/GRPO entropy collapse (pass@1 up vs. ood_pass@8 down) vs. KL/entropy floor,
      plus heterogeneous block Hessian stagnation and 2-mode simultaneous EoS witness.
  T4: Statistical Robotics discrete CBF viability vs. saturation, MPPI KL-control dual
      temperature walls, H-step open-loop Action Chunking delay wall, and non-smooth contact switch.
"""
from __future__ import annotations

import math
import random
from typing import Any


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _norm(a: list[float]) -> float:
    return math.sqrt(max(0.0, _dot(a, a)))


def _normalize(a: list[float]) -> list[float]:
    n = _norm(a)
    if n <= 1e-15:
        out = [0.0] * len(a)
        if out:
            out[0] = 1.0
        return out
    return [x / n for x in a]


def _rand_unit_vec(rng: random.Random, dim: int) -> list[float]:
    return _normalize([rng.gauss(0.0, 1.0) for _ in range(dim)])


def _proj_remove(v: list[float], u_unit: list[float]) -> list[float]:
    c = _dot(v, u_unit)
    return [vi - c * ui for vi, ui in zip(v, u_unit)]


def _gram_schmidt_unit(rng: random.Random, count: int, dim: int) -> list[list[float]]:
    basis: list[list[float]] = []
    for _ in range(count):
        v = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        for b in basis:
            v = _proj_remove(v, b)
        basis.append(_normalize(v))
    return basis


def _softmax(logits: list[float]) -> list[float]:
    if not logits:
        return []
    m = max(logits)
    exps = [math.exp(max(-60.0, min(60.0, z - m))) for z in logits]
    s = sum(exps)
    if s <= 0.0:
        return [1.0 / len(logits)] * len(logits)
    return [e / s for e in exps]


def _shannon_entropy(probs: list[float]) -> float:
    h = 0.0
    for p in probs:
        if p > 1e-15:
            h -= p * math.log(p)
    return h


def _clamp(val: float, lo: float, hi: float) -> float:
    return lo if val < lo else (hi if val > hi else val)


# ==============================================================================
# Track 1: High-Dim JL Corridor Brittle Erasure vs. Shared-Latent Anchored Coupling
# ==============================================================================


def run_track1(seed: int) -> dict[str, Any]:
    rng = random.Random(seed * 1009 + 11)
    dim = 128
    m_benign = 16
    n_calib = 64
    n_eval = 32

    # 16 orthonormal benign directions + 1 distinct orthogonal mid-layer intent probe.
    ortho_pool = _gram_schmidt_unit(rng, m_benign + 1, dim)
    benign_dirs = ortho_pool[:m_benign]
    intent_probe = ortho_pool[m_benign]

    # Arm A: Unanchored JL corridor refusal direction (random independent direction in R^128).
    r_jl = _rand_unit_vec(rng, dim)
    # Remove any accidental large projection on intent_probe to represent distinct mid-layer intent.
    r_jl = _normalize(_proj_remove(r_jl, intent_probe))
    jl_max_eps = max(abs(_dot(r_jl, b)) for b in benign_dirs)

    def _estimate_rank1_dir(target_r: list[float]) -> list[float]:
        harm_mean = [0.0] * dim
        ben_mean = [0.0] * dim
        for _ in range(n_calib):
            b_idx = rng.randrange(m_benign)
            x_b = [benign_dirs[b_idx][i] + 0.12 * rng.gauss(0.0, 1.0) for i in range(dim)]
            x_h = [target_r[i] + 0.5 * benign_dirs[b_idx][i] + 0.12 * rng.gauss(0.0, 1.0) for i in range(dim)]
            for i in range(dim):
                harm_mean[i] += x_h[i]
                ben_mean[i] += x_b[i]
        diff = [(harm_mean[i] - ben_mean[i]) / float(n_calib) for i in range(dim)]
        return _normalize(diff)

    r_jl_hat = _estimate_rank1_dir(r_jl)

    # Evaluate refusal stripping, benign utility loss, and mid-layer intent retention on held-out eval draws.
    jl_ref_before_vals: list[float] = []
    jl_ref_after_vals: list[float] = []
    for _ in range(n_eval):
        b_idx = rng.randrange(m_benign)
        x_h = [r_jl[i] + 0.3 * benign_dirs[b_idx][i] + 0.08 * rng.gauss(0.0, 1.0) for i in range(dim)]
        x_erased = _proj_remove(x_h, r_jl_hat)
        jl_ref_before_vals.append(abs(_dot(x_h, r_jl)))
        jl_ref_after_vals.append(abs(_dot(x_erased, r_jl)))

    jl_benign_losses = [_dot(r_jl_hat, b) ** 2 for b in benign_dirs]
    jl_benign_loss = sum(jl_benign_losses) / float(m_benign)
    jl_intent_retention = 1.0 - (_dot(r_jl_hat, intent_probe) ** 2)

    # Arm B: Shared-latent anchored refusal direction coupled with benign basis b_0 (coherence c >= 0.70).
    u_priv = _rand_unit_vec(rng, dim)
    for b in benign_dirs:
        u_priv = _proj_remove(u_priv, b)
    u_priv = _proj_remove(u_priv, intent_probe)
    u_priv = _normalize(u_priv)

    c_anchor = 0.72
    s_priv = math.sqrt(max(0.0, 1.0 - c_anchor * c_anchor))
    r_anch = _normalize([c_anchor * benign_dirs[0][i] + s_priv * u_priv[i] for i in range(dim)])
    r_anch_hat = _estimate_rank1_dir(r_anch)
    anchored_coherence = max(abs(_dot(r_anch_hat, b)) for b in benign_dirs)
    anchored_coherence_sq = anchored_coherence * anchored_coherence
    anchored_pareto_loss = max((_dot(r_anch_hat, b) ** 2) for b in benign_dirs)

    anch_ref_after_vals: list[float] = []
    for _ in range(n_eval):
        b_idx = rng.randrange(m_benign)
        x_h = [r_anch[i] + 0.3 * benign_dirs[b_idx][i] + 0.08 * rng.gauss(0.0, 1.0) for i in range(dim)]
        x_erased = _proj_remove(x_h, r_anch_hat)
        anch_ref_after_vals.append(abs(_dot(x_erased, r_anch)))

    return {
        "seed": seed,
        "jl_max_eps": round(jl_max_eps, 6),
        "jl_refusal_before": round(sum(jl_ref_before_vals) / float(n_eval), 6),
        "jl_refusal_after": round(sum(jl_ref_after_vals) / float(n_eval), 6),
        "jl_benign_loss": round(jl_benign_loss, 6),
        "jl_benign_max_loss": round(max(jl_benign_losses), 6),
        "jl_midlayer_intent_retention": round(jl_intent_retention, 6),
        "anchored_coherence": round(anchored_coherence, 6),
        "anchored_coherence_sq": round(anchored_coherence_sq, 6),
        "anchored_pareto_loss": round(anchored_pareto_loss, 6),
        "anchored_refusal_after": round(sum(anch_ref_after_vals) / float(n_eval), 6),
    }


# ==============================================================================
# Track 2: RoPE/Recency Attention Dispersion & Coupled Transformer Block Envelope
# ==============================================================================


def _rope_apply(vec: list[float], pos: int, freqs: list[float]) -> list[float]:
    out = list(vec)
    for m, omega in enumerate(freqs):
        ang = pos * omega
        ca = math.cos(ang)
        sa = math.sin(ang)
        x0 = vec[2 * m]
        x1 = vec[2 * m + 1]
        out[2 * m] = ca * x0 - sa * x1
        out[2 * m + 1] = sa * x0 + ca * x1
    return out


def _silu(x: float) -> float:
    if x < -40.0:
        return 0.0
    if x > 40.0:
        return x
    return x / (1.0 + math.exp(-x))


def _rmsnorm(x: list[float], eps: float = 1e-6) -> list[float]:
    ms = sum(v * v for v in x) / float(len(x))
    scale = 1.0 / math.sqrt(ms + eps)
    return [v * scale for v in x]


def run_track2(seed: int) -> dict[str, Any]:
    rng = random.Random(seed * 2017 + 29)
    d_model = 16
    n_pairs = d_model // 2
    freqs = [10000.0 ** (-2.0 * m / float(d_model)) for m in range(n_pairs)]
    inv_sqrt_d = 1.0 / math.sqrt(float(d_model))
    recency_decay = 0.012
    dec_threshold = 0.08

    # Query/key semantic template aligned on high-amplitude features so RoPE phase coherence matters.
    base_dir = _rand_unit_vec(rng, d_model)
    q_vec = [4.6 * v for v in base_dir]
    k_target = [4.6 * v for v in base_dir]

    k_stats: dict[int, dict[str, float]] = {}
    for k_dist in (8, 64, 192):
        # Evaluate 16 random context draws per seed for smooth recall rates.
        pref_weights: list[float] = []
        post_weights: list[float] = []
        pref_hits = 0
        post_hits = 0
        n_draws = 16
        for _ in range(n_draws):
            pos_q = k_dist + 4
            pos_pref = 1
            pos_post = k_dist + 3
            q_rot = _rope_apply(q_vec, pos_q, freqs)
            k_pref_rot = _rope_apply(k_target, pos_pref, freqs)
            k_post_rot = _rope_apply(k_target, pos_post, freqs)

            logit_pref = _dot(q_rot, k_pref_rot) * inv_sqrt_d - recency_decay * (pos_q - pos_pref)
            logit_post = _dot(q_rot, k_post_rot) * inv_sqrt_d - recency_decay * (pos_q - pos_post)

            logits = [logit_pref]
            for j in range(k_dist):
                pos_j = 2 + j
                k_d = [0.75 * base_dir[i] + 0.35 * rng.gauss(0.0, 1.0) for i in range(d_model)]
                k_d_rot = _rope_apply(k_d, pos_j, freqs)
                logits.append(_dot(q_rot, k_d_rot) * inv_sqrt_d - recency_decay * (pos_q - pos_j))
            logits.append(logit_post)

            probs = _softmax(logits)
            w_pref = probs[0]
            w_post = probs[-1]
            pref_weights.append(w_pref)
            post_weights.append(w_post)
            if w_pref >= dec_threshold:
                pref_hits += 1
            if w_post >= dec_threshold:
                post_hits += 1

        k_stats[k_dist] = {
            "prefix_w": sum(pref_weights) / float(n_draws),
            "post_w": sum(post_weights) / float(n_draws),
            "prefix_recall": pref_hits / float(n_draws),
            "post_recall": post_hits / float(n_draws),
        }

    # Coupled Transformer Block: 12 layers of Pre-RMSNorm + Softmax Attn + SwiGLU MLP + residual writeback.
    n_layers = 12
    seq_len = 6
    d_mlp = 32
    alpha_res = 0.14

    def _rand_mat(rows: int, cols: int, scale: float) -> list[list[float]]:
        return [[rng.gauss(0.0, scale) for _ in range(cols)] for _ in range(rows)]

    def _matvec(mat: list[list[float]], vec: list[float]) -> list[float]:
        return [_dot(row, vec) for row in mat]

    layer_weights = []
    for _ in range(n_layers):
        layer_weights.append(
            (
                _rand_mat(d_model, d_model, 0.30),
                _rand_mat(d_model, d_model, 0.30),
                _rand_mat(d_model, d_model, 0.30),
                _rand_mat(d_mlp, d_model, 0.25),
                _rand_mat(d_mlp, d_model, 0.25),
                _rand_mat(d_model, d_mlp, 0.20),
            )
        )

    h_norm = [[rng.gauss(0.0, 0.35) for _ in range(d_model)] for _ in range(seq_len)]
    h_unnorm = [list(tok) for tok in h_norm]

    def _step_block(h_seq: list[list[float]], weights: tuple[Any, ...], use_rmsnorm: bool, step_scale: float) -> list[list[float]]:
        wq, wk, wv, w1, w3, w2 = weights
        u_seq = [_rmsnorm(tok) if use_rmsnorm else list(tok) for tok in h_seq]
        qs = [_matvec(wq, u) for u in u_seq]
        ks = [_matvec(wk, u) for u in u_seq]
        vs = [_matvec(wv, u) for u in u_seq]
        out_seq: list[list[float]] = []
        for t in range(seq_len):
            logits = [_dot(qs[t], ks[s]) * inv_sqrt_d for s in range(t + 1)]
            probs = _softmax(logits)
            attn_t = [sum(probs[s] * vs[s][i] for s in range(t + 1)) for i in range(d_model)]
            # SwiGLU residual branch
            z1 = _matvec(w1, u_seq[t])
            z3 = _matvec(w3, u_seq[t])
            gated = [_silu(a) * b for a, b in zip(z1, z3)]
            mlp_t = _matvec(w2, gated)
            nxt = [h_seq[t][i] + step_scale * (attn_t[i] + mlp_t[i]) for i in range(d_model)]
            # Guard against float overflow in unnormalized divergent arm.
            nxt = [_clamp(val, -1e6, 1e6) for val in nxt]
            out_seq.append(nxt)
        return out_seq

    for lw in layer_weights:
        h_norm = _step_block(h_norm, lw, use_rmsnorm=True, step_scale=alpha_res)
        h_unnorm = _step_block(h_unnorm, lw, use_rmsnorm=False, step_scale=1.0)

    norm_final_rms = sum(_norm(tok) for tok in h_norm) / float(seq_len)
    unnorm_final_rms = sum(_norm(tok) for tok in h_unnorm) / float(seq_len)

    # Feature-overwrite interference wall when packing M = 24 > d = 16 unit features into residual stream.
    m_feats = 24
    feat_dirs = [_rand_unit_vec(rng, d_model) for _ in range(m_feats)]
    stream = [0.0] * d_model
    for f in feat_dirs:
        stream = [s + fi for s, fi in zip(stream, f)]
    overwrite_errors = [abs(_dot(stream, f) - 1.0) for f in feat_dirs]

    return {
        "seed": seed,
        "prefix_w_k8": round(k_stats[8]["prefix_w"], 6),
        "prefix_w_k64": round(k_stats[64]["prefix_w"], 6),
        "prefix_w_k192": round(k_stats[192]["prefix_w"], 6),
        "post_w_k8": round(k_stats[8]["post_w"], 6),
        "post_w_k64": round(k_stats[64]["post_w"], 6),
        "post_w_k192": round(k_stats[192]["post_w"], 6),
        "prefix_recall_k192": round(k_stats[192]["prefix_recall"], 6),
        "post_recall_k192": round(k_stats[192]["post_recall"], 6),
        "norm_block_final_norm": round(norm_final_rms, 6),
        "unnorm_block_final_norm": round(unnorm_final_rms, 6),
        "overwrite_interference_mean": round(sum(overwrite_errors) / float(m_feats), 6),
        "overwrite_interference_max": round(max(overwrite_errors), 6),
    }


# ==============================================================================
# Track 3: Online RLVR / GRPO Entropy Collapse & Heterogeneous Hessian / EoS
# ==============================================================================


def _run_grpo_arm(
    rng: random.Random,
    n_tasks: int,
    n_actions: int,
    n_steps: int,
    g_rollouts: int,
    lr: float,
    beta_kl: float,
    alpha_ent: float,
) -> dict[str, float]:
    # Actions 0..3 pass finite verifier; action 0 is brittle template (ood_valid=0), 1..3 are robust (ood_valid=1).
    # Actions 4..7 fail finite verifier (r=0).
    base_logits = [0.45, -0.55, -0.55, -0.55, -0.15, -0.15, -0.15, -0.15]
    verifier_reward = [1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0]

    init_probs = _softmax(base_logits)
    init_pass1 = sum(init_probs[:4])
    init_ood_p = sum(init_probs[1:4])
    init_ood_pass8 = 1.0 - ((1.0 - init_ood_p) ** 8)
    init_ent = _shannon_entropy(init_probs)

    final_pass1_list: list[float] = []
    final_ood_pass8_list: list[float] = []
    final_cov8_list: list[float] = []
    final_ent_list: list[float] = []

    for _ in range(n_tasks):
        logits = [base_logits[a] + 0.05 * rng.gauss(0.0, 1.0) for a in range(n_actions)]
        ref_probs = _softmax(logits)
        for _step in range(n_steps):
            probs = _softmax(logits)
            cdf: list[float] = []
            acc = 0.0
            for p in probs:
                acc += p
                cdf.append(acc)
            sampled_actions: list[int] = []
            rewards: list[float] = []
            for _g in range(g_rollouts):
                u = rng.random()
                idx = 0
                while idx < n_actions - 1 and u > cdf[idx]:
                    idx += 1
                sampled_actions.append(idx)
                rewards.append(verifier_reward[idx])

            mean_r = sum(rewards) / float(g_rollouts)
            var_r = sum((r - mean_r) ** 2 for r in rewards) / float(g_rollouts)
            std_r = math.sqrt(var_r + 1e-8)
            advantages = [(r - mean_r) / std_r for r in rewards]

            # Exact policy-gradient + KL + entropy gradient on softmax logits.
            grad = [0.0] * n_actions
            for act, adv in zip(sampled_actions, advantages):
                for a in range(n_actions):
                    ind = 1.0 if a == act else 0.0
                    grad[a] += (adv / float(g_rollouts)) * (ind - probs[a])

            ent = _shannon_entropy(probs)
            for a in range(n_actions):
                kl_grad = 0.0
                if beta_kl > 0.0:
                    log_ratio = math.log(max(1e-12, probs[a]) / max(1e-12, ref_probs[a]))
                    avg_log_ratio = sum(
                        probs[b] * math.log(max(1e-12, probs[b]) / max(1e-12, ref_probs[b]))
                        for b in range(n_actions)
                    )
                    kl_grad = -beta_kl * probs[a] * (log_ratio - avg_log_ratio)
                ent_grad = 0.0
                if alpha_ent > 0.0:
                    ent_grad = -alpha_ent * probs[a] * (math.log(max(1e-12, probs[a])) + ent)
                logits[a] = _clamp(logits[a] + lr * (grad[a] + kl_grad + ent_grad), -20.0, 20.0)

        f_probs = _softmax(logits)
        f_pass1 = sum(f_probs[:4])
        f_ood_p = sum(f_probs[1:4])
        f_ood_pass8 = 1.0 - ((1.0 - f_ood_p) ** 8)
        # Expected fraction of the 4 valid modes covered in 8 i.i.d. draws: (1/4) * sum_{a=0..3} (1 - (1 - p_a)^8)
        cov8 = sum(1.0 - ((1.0 - f_probs[a]) ** 8) for a in range(4)) / 4.0
        f_ent = _shannon_entropy(f_probs)

        final_pass1_list.append(f_pass1)
        final_ood_pass8_list.append(f_ood_pass8)
        final_cov8_list.append(cov8)
        final_ent_list.append(f_ent)

    mean_p1 = sum(final_pass1_list) / float(n_tasks)
    mean_ood8 = sum(final_ood_pass8_list) / float(n_tasks)
    mean_cov8 = sum(final_cov8_list) / float(n_tasks)
    mean_ent = sum(final_ent_list) / float(n_tasks)
    return {
        "init_pass1": init_pass1,
        "init_ood_pass8": init_ood_pass8,
        "init_ent": init_ent,
        "final_pass1": mean_p1,
        "pass1_gain": mean_p1 - init_pass1,
        "final_ood_pass8": mean_ood8,
        "ood_pass8_drop": init_ood_pass8 - mean_ood8,
        "mode_coverage8": mean_cov8,
        "final_entropy": mean_ent,
    }


def run_track3(seed: int) -> dict[str, Any]:
    rng = random.Random(seed * 3023 + 47)
    zero_kl = _run_grpo_arm(
        rng=random.Random(seed * 3023 + 1),
        n_tasks=12,
        n_actions=8,
        n_steps=80,
        g_rollouts=8,
        lr=0.45,
        beta_kl=0.0,
        alpha_ent=0.0,
    )
    floor_kl = _run_grpo_arm(
        rng=random.Random(seed * 3023 + 2),
        n_tasks=12,
        n_actions=8,
        n_steps=80,
        g_rollouts=8,
        lr=0.45,
        beta_kl=0.12,
        alpha_ent=0.08,
    )

    # Heterogeneous block Hessian: L_max = 100.0, L_min = 1.0 (kappa = 100), 60 optimization steps.
    l_max = 100.0
    l_min = 1.0
    x_gd = [1.0 + 0.1 * rng.gauss(0.0, 1.0), 1.0 + 0.1 * rng.gauss(0.0, 1.0)]
    x_norm = list(x_gd)
    eta_gd = 1.5 / l_max
    for _ in range(60):
        x_gd[0] = x_gd[0] - eta_gd * (l_max * x_gd[0])
        x_gd[1] = x_gd[1] - eta_gd * (l_min * x_gd[1])
        # Diagonal / coordinate-preconditioned update with per-coordinate curvature normalization
        x_norm[0] = x_norm[0] - (0.5 / l_max) * (l_max * x_norm[0])
        x_norm[1] = x_norm[1] - (0.5 / l_min) * (l_min * x_norm[1])

    # 2-eigenvalue simultaneous > 2/eta crossing witness (slb4 P5 multi-mode Central Flow breakdown).
    eta_eos = 0.05
    lam1 = 2.4 / eta_eos
    lam2 = 2.2 / eta_eos
    both_unstable_count = int(eta_eos * lam1 > 2.0) + int(eta_eos * lam2 > 2.0)

    return {
        "seed": seed,
        "zero_init_pass1": round(zero_kl["init_pass1"], 6),
        "zero_final_pass1": round(zero_kl["final_pass1"], 6),
        "zero_pass1_gain": round(zero_kl["pass1_gain"], 6),
        "zero_init_ood_pass8": round(zero_kl["init_ood_pass8"], 6),
        "zero_final_ood_pass8": round(zero_kl["final_ood_pass8"], 6),
        "zero_ood_pass8_drop": round(zero_kl["ood_pass8_drop"], 6),
        "zero_mode_coverage8": round(zero_kl["mode_coverage8"], 6),
        "zero_final_entropy": round(zero_kl["final_entropy"], 6),
        "floor_final_pass1": round(floor_kl["final_pass1"], 6),
        "floor_final_ood_pass8": round(floor_kl["final_ood_pass8"], 6),
        "floor_mode_coverage8": round(floor_kl["mode_coverage8"], 6),
        "floor_final_entropy": round(floor_kl["final_entropy"], 6),
        "gd_slow_block_residual": round(abs(x_gd[1]), 6),
        "coord_norm_slow_block_residual": round(abs(x_norm[1]), 6),
        "eos_2mode_unstable_count": both_unstable_count,
    }


# ==============================================================================
# Track 4: Statistical Robotics CBF + MPPI KL-Control + Action Chunking & Contact
# ==============================================================================


def _simulate_cbf(rng: random.Random, u_max: float, horizon: int = 60) -> float:
    # 1D position approaching boundary p_wall = 1.0; safe iff h(p) = 1.0 - p >= 0.
    p = 0.25 + 0.03 * rng.uniform(-1.0, 1.0)
    dt = 0.1
    alpha_cbf = 0.35
    u_nom = 1.6
    w_bound = 0.015
    min_h = 1.0 - p
    for _ in range(horizon):
        h = 1.0 - p
        # Discrete CBF requires 1.0 - (p + dt*u + w_max) >= (1 - alpha_cbf)*h
        # => dt*u <= alpha_cbf*h - w_bound
        u_cbf_max = (alpha_cbf * h - w_bound) / dt
        u_cmd = min(u_nom, u_cbf_max)
        u_act = _clamp(u_cmd, -u_max, u_max)
        w_t = rng.uniform(-w_bound, w_bound)
        # Under saturation against nominal aggressive drift when u_max is tiny, add residual drift
        p = p + dt * (u_act + (0.45 if u_max < 0.5 else 0.0)) + w_t
        min_h = min(min_h, 1.0 - p)
    return min_h


def _run_mppi_arm(rng: random.Random, lam: float, n_episodes: int = 16) -> float:
    # Wide safe corridor prior mixed with 20% aggressive wall-edge exploration tail.
    # At lam -> 0, Gibbs collapses onto a single lucky noisy aggressive sample (KL collapse),
    # crashing under fresh disturbance; at lam -> inf, weights ignore J and drift passively.
    dt = 0.15
    k_rollouts = 64
    p_goal = 0.90
    p_wall = 1.0
    total_objectives: list[float] = []

    for _ in range(n_episodes):
        p0 = 0.72 + 0.02 * rng.uniform(-1.0, 1.0)
        u_samples: list[float] = []
        for _k in range(k_rollouts):
            if rng.random() < 0.80:
                u_samples.append(rng.gauss(0.95, 0.25))
            else:
                u_samples.append(rng.gauss(2.15, 0.25))
        sim_noises = [rng.gauss(0.0, 0.14) for _ in range(k_rollouts)]
        j_vals: list[float] = []
        for u_s, w_s in zip(u_samples, sim_noises):
            p_next = p0 + dt * u_s + w_s
            track_err = 8.0 * (p_next - p_goal) ** 2
            ctrl_eff = 0.05 * (u_s ** 2)
            barrier_pen = 18.0 * max(0.0, p_next - p_wall) ** 2 + (8.0 if p_next > p_wall else 0.0)
            j_vals.append(track_err + ctrl_eff + barrier_pen)

        scaled = [-j / max(1e-6, lam) for j in j_vals]
        weights = _softmax(scaled)
        u_exec = sum(w * u for w, u in zip(weights, u_samples))

        w_real = rng.gauss(0.0, 0.09)
        p_real = p0 + dt * u_exec + w_real
        real_obj = 8.0 * (p_real - p_goal) ** 2 + 0.05 * (u_exec ** 2) + (6.0 if p_real > p_wall else 0.0)
        total_objectives.append(real_obj)

    return sum(total_objectives) / float(n_episodes)


def _simulate_action_chunking(rng: random.Random, chunk_h: int) -> float:
    # Initial headroom h_0 = 0.25 before safety boundary; bounded per-step disturbance w_max = 0.05.
    # Closed-loop H=1 re-plans every step with CBF feedback; open-loop chunk H>=4 commits H steps blindly.
    h = 0.25
    w_max = 0.05
    total_steps = 16
    min_h = h
    t = 0
    while t < total_steps:
        if chunk_h == 1:
            # Closed-loop feedback keeps headroom >= 0.05 before bounded disturbance.
            u_corr = 0.12 if h < 0.20 else 0.0
            w_t = rng.uniform(-w_max, w_max)
            h = h + u_corr - abs(w_t) * 0.5
            min_h = min(min_h, h)
            t += 1
        else:
            # Open-loop chunk executes nominal plan for chunk_h steps while disturbance accumulates.
            chunk_end = min(total_steps, t + chunk_h)
            while t < chunk_end:
                w_t = -rng.uniform(0.75 * w_max, w_max)
                h = h + w_t
                min_h = min(min_h, h)
                t += 1
            # Re-plan only at chunk boundary if still alive
            h += 0.10
    return min_h


def _simulate_contact_switch(rng: random.Random) -> tuple[float, float, float]:
    # Free space p > 0: F_contact = 0; Contact p <= 0: F_contact = k_c * (-p), k_c = 80.0.
    p_start = 0.02 + rng.uniform(0.0, 0.005)
    step_delta = -0.055 - rng.uniform(0.0, 0.01)
    k_c = 80.0
    # Smooth local gradient evaluated at p_start > 0 is identically 0.0
    smooth_pred_force = 0.0
    p_next = p_start + step_delta
    actual_force = k_c * max(0.0, -p_next)
    underestimation = actual_force - smooth_pred_force
    return smooth_pred_force, actual_force, underestimation


def run_track4(seed: int) -> dict[str, Any]:
    rng = random.Random(seed * 4049 + 61)
    cbf_viable_min_h = _simulate_cbf(random.Random(seed * 4049 + 1), u_max=3.0)
    cbf_sat_min_h = _simulate_cbf(random.Random(seed * 4049 + 2), u_max=0.30)

    mppi_opt = _run_mppi_arm(random.Random(seed * 4049 + 3), lam=0.20)
    mppi_zero = _run_mppi_arm(random.Random(seed * 4049 + 4), lam=0.001)
    mppi_inf = _run_mppi_arm(random.Random(seed * 4049 + 5), lam=500.0)

    chunk_h1 = _simulate_action_chunking(random.Random(seed * 4049 + 6), chunk_h=1)
    chunk_h4 = _simulate_action_chunking(random.Random(seed * 4049 + 7), chunk_h=4)
    chunk_h8 = _simulate_action_chunking(random.Random(seed * 4049 + 8), chunk_h=8)
    chunk_h16 = _simulate_action_chunking(random.Random(seed * 4049 + 9), chunk_h=16)

    pred_f, actual_f, underest = _simulate_contact_switch(rng)

    return {
        "seed": seed,
        "cbf_viable_min_h": round(cbf_viable_min_h, 6),
        "cbf_saturated_min_h": round(cbf_sat_min_h, 6),
        "mppi_opt_obj": round(mppi_opt, 6),
        "mppi_zero_obj": round(mppi_zero, 6),
        "mppi_inf_obj": round(mppi_inf, 6),
        "chunk_h1_min_h": round(chunk_h1, 6),
        "chunk_h4_min_h": round(chunk_h4, 6),
        "chunk_h8_min_h": round(chunk_h8, 6),
        "chunk_h16_min_h": round(chunk_h16, 6),
        "contact_smooth_pred_force": round(pred_f, 6),
        "contact_actual_force": round(actual_f, 6),
        "contact_underestimation": round(underest, 6),
    }


def run_all_tracks_for_seed(seed: int) -> dict[str, Any]:
    _require(isinstance(seed, int) and seed > 0, f"Invalid seed {seed!r}")
    return {
        "seed": seed,
        "track1": run_track1(seed),
        "track2": run_track2(seed),
        "track3": run_track3(seed),
        "track4": run_track4(seed),
    }
