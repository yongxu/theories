"""GRPO objectives, Anti-Self-Locking option-keeping advantage shaping, and hypothesis gates (`-B -O` safe).

Implements:
- Arm hyper-parameters (`Standard_GRPO`, `AntiSelfLocking_GRPO`, `OverRegularized_Boundary`)
- Pairwise 4-gram Jaccard similarity and cluster-multiplicity advantage reweighting
- Schulman unbiased non-negative KL estimator and hinge entropy floor (`T=1.0` raw logits)
- Exact pre-registered Track 2 hypothesis evaluator (`T2_H1`–`T2_H4`)
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
import math
from typing import Any

from verifiers import jaccard_similarity, text_4grams

SEEDS: tuple[int, ...] = (60101, 60102, 60103)

ARM_CONFIGS: dict[str, dict[str, Any]] = {
    "Base_Instruct": {
        "trainable": False,
        "beta_kl": 0.0,
        "lambda_h": 0.0,
        "h_min": 0.0,
        "gamma_div": 0.0,
    },
    "Standard_GRPO": {
        "trainable": True,
        "beta_kl": 0.0,
        "lambda_h": 0.0,
        "h_min": 0.0,
        "gamma_div": 0.0,
    },
    "AntiSelfLocking_GRPO": {
        "trainable": True,
        "beta_kl": 0.02,
        "lambda_h": 0.04,
        "h_min": 0.35,
        "gamma_div": 0.50,
    },
    "OverRegularized_Boundary": {
        "trainable": True,
        "beta_kl": 0.25,
        "lambda_h": 0.20,
        "h_min": 0.85,
        "gamma_div": 1.00,
    },
}


def compute_jaccard_matrix(gram_sets: Sequence[frozenset[Any]]) -> list[list[float]]:
    """Pairwise 4-gram Jaccard matrix with ``J_ij = 1.0 if i == j else 0.0`` for empty unions."""
    n = len(gram_sets)
    mat: list[list[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        for j in range(i + 1, n):
            val = jaccard_similarity(gram_sets[i], gram_sets[j], same_index=False)
            mat[i][j] = val
            mat[j][i] = val
    return mat


def compute_group_advantages(
    rewards: Sequence[float],
    traces: Sequence[str],
    *,
    gamma_div: float = 0.0,
) -> tuple[list[float], list[float]]:
    """Compute group-normalized GRPO advantages and effective rewards ``r_eff``.

    When ``gamma_div > 0``, correct rollouts (``r_i > 0.5``) are weighted by
    ``m_i ** (-gamma_div)`` where ``m_i = 1 + sum_{j != i, r_j > 0.5} J_{ij}``.
    """
    g = len(rewards)
    if g == 0:
        return [], []
    if len(traces) != g:
        raise ValueError(f"Length mismatch: rewards={g} vs traces={len(traces)}")

    if gamma_div <= 0.0:
        r_eff = [float(r) for r in rewards]
    else:
        gram_sets = [text_4grams(tr) for tr in traces]
        jmat = compute_jaccard_matrix(gram_sets)
        r_eff = []
        for i in range(g):
            if float(rewards[i]) <= 0.5:
                r_eff.append(0.0)
                continue
            mult = 1.0
            for j in range(g):
                if j != i and float(rewards[j]) > 0.5:
                    mult += jmat[i][j]
            r_eff.append(mult ** (-float(gamma_div)))

    mu = sum(r_eff) / g
    var = sum((x - mu) ** 2 for x in r_eff) / g
    std = math.sqrt(var)
    if std < 1e-8:
        return [0.0] * g, r_eff
    adv = [(x - mu) / (std + 1e-4) for x in r_eff]
    return adv, r_eff


def schulman_kl_scalar(logp_theta: float, logp_ref: float) -> float:
    """Non-negative unbiased Schulman KL estimator ``exp(l_ref - l_theta) - (l_ref - l_theta) - 1``."""
    diff = max(-20.0, min(20.0, float(logp_ref) - float(logp_theta)))
    return math.exp(diff) - diff - 1.0


def compute_grpo_microbatch_loss(
    *,
    torch_mod: Any,
    f_mod: Any,
    logits: Any,
    input_ids: Any,
    prompt_lens: Sequence[int],
    gen_lens: Sequence[int],
    advantages: Sequence[float],
    ref_token_logprobs: Any | None,
    beta_kl: float,
    lambda_h: float,
    h_min: float,
    total_group_batch_size: int,
) -> tuple[Any, dict[str, float]]:
    """Compute exact per-sequence normalized GRPO + DV-KL + hinge-entropy-floor loss.

    Computes ``F.log_softmax`` only on valid generated token positions in float32 at ``T=1.0``
    raw logits, enabling identical gradient accumulation across microbatches.
    """
    device = logits.device
    micro_b = int(logits.shape[0])
    scale = float(total_group_batch_size) if total_group_batch_size > 0 else float(max(1, micro_b))

    pg_terms: list[Any] = []
    kl_terms: list[Any] = []
    ent_terms: list[Any] = []

    for b in range(micro_b):
        p_len = int(prompt_lens[b])
        g_len = int(gen_lens[b])
        if g_len <= 0 or p_len <= 0:
            continue
        start = p_len - 1
        end = p_len + g_len - 1
        gen_logits = logits[b, start:end, :].float()
        targets = input_ids[b, p_len : p_len + g_len]
        log_probs_full = f_mod.log_softmax(gen_logits, dim=-1)
        token_lp = log_probs_full.gather(-1, targets.unsqueeze(-1)).squeeze(-1)
        probs_full = log_probs_full.exp()
        token_ent = -(probs_full * log_probs_full).sum(dim=-1)

        seq_lp = token_lp.mean()
        seq_ent = token_ent.mean()
        adv_t = torch_mod.tensor(float(advantages[b]), device=device, dtype=torch_mod.float32)

        pg_terms.append(-(adv_t * seq_lp))
        ent_terms.append(seq_ent)

        if ref_token_logprobs is not None and beta_kl > 0.0:
            ref_lp = ref_token_logprobs[b, start:end].float()
            diff = (ref_lp - token_lp).clamp(-20.0, 20.0)
            seq_kl = (torch_mod.exp(diff) - diff - 1.0).mean()
            kl_terms.append(seq_kl)

    if not pg_terms:
        zero = torch_mod.zeros((), device=device, dtype=torch_mod.float32, requires_grad=True)
        return zero, {"pg_loss": 0.0, "kl_mean": 0.0, "entropy_mean": 0.0, "hinge_loss": 0.0}

    n_valid = len(pg_terms)
    pg_loss = torch_mod.stack(pg_terms).sum() / scale
    mean_ent = torch_mod.stack(ent_terms).mean()

    if kl_terms and beta_kl > 0.0:
        kl_loss = (float(beta_kl) * torch_mod.stack(kl_terms).sum()) / scale
        mean_kl = float(torch_mod.stack(kl_terms).mean().detach().item())
    else:
        kl_loss = torch_mod.zeros((), device=device, dtype=torch_mod.float32)
        mean_kl = 0.0

    if lambda_h > 0.0:
        hinge = float(lambda_h) * f_mod.relu(float(h_min) - mean_ent) * (float(n_valid) / scale)
    else:
        hinge = torch_mod.zeros((), device=device, dtype=torch_mod.float32)

    total_loss = pg_loss + kl_loss + hinge
    stats = {
        "pg_loss": float(pg_loss.detach().item()),
        "kl_mean": mean_kl,
        "entropy_mean": float(mean_ent.detach().item()),
        "hinge_loss": float(hinge.detach().item()),
    }
    return total_loss, stats


def _ood_unweighted_mean(arm_metrics: Mapping[str, Mapping[str, Any]], key: str) -> float:
    ood_names = ("MATH-500", "GSM8K", "MBPP-Sanitized")
    vals = [float(arm_metrics[name][key]) for name in ood_names]
    return sum(vals) / len(vals)


def evaluate_track2_gates(
    *,
    base_metrics: Mapping[str, Mapping[str, Any]],
    arm_means: Mapping[str, Mapping[str, Mapping[str, Any]]],
    arm_by_seed: Mapping[str, Mapping[int, Mapping[str, Mapping[str, Any]]]],
    seeds: Sequence[int] = SEEDS,
) -> dict[str, dict[str, Any]]:
    """Evaluate frozen pre-registered Track 2 hypotheses ``T2_H1``–``T2_H4`` verbatim."""
    std = arm_means["Standard_GRPO"]
    anti = arm_means["AntiSelfLocking_GRPO"]
    over = arm_means["OverRegularized_Boundary"]

    # T2_H1: Standard_GRPO lifts ID pass@1 >= Base + 0.03, collapses ID H_tok, and underperforms Anti on pass@8 or cov@8
    base_id_p1 = float(base_metrics["ID-Math"]["pass@1"])
    base_id_h = float(base_metrics["ID-Math"]["H_tok"])
    std_id_p1 = float(std["ID-Math"]["pass@1"])
    std_id_p8 = float(std["ID-Math"]["pass@8"])
    std_id_cov8 = float(std["ID-Math"]["cov@8"])
    std_id_h = float(std["ID-Math"]["H_tok"])

    anti_id_p1 = float(anti["ID-Math"]["pass@1"])
    anti_id_p8 = float(anti["ID-Math"]["pass@8"])
    anti_id_cov8 = float(anti["ID-Math"]["cov@8"])
    anti_id_h = float(anti["ID-Math"]["H_tok"])

    over_id_p1 = float(over["ID-Math"]["pass@1"])
    over_id_h = float(over["ID-Math"]["H_tok"])

    h1_pass1_lift = std_id_p1 >= base_id_p1 + 0.03
    h1_entropy_collapse = (std_id_h <= 0.70 * base_id_h) or (std_id_h <= anti_id_h - 0.08)
    h1_coverage_loss = (std_id_p8 <= anti_id_p8 - 0.025) or (std_id_cov8 <= 0.85 * anti_id_cov8)
    h1_pass = h1_pass1_lift and h1_entropy_collapse and h1_coverage_loss

    # T2_H2: AntiSelfLocking matches ID pass@1 (>= std - 0.015), lifts pass@8 (+0.025), cov@8 (>= 1.15x), 3/3 seeds
    h2_pass1_ok = anti_id_p1 >= std_id_p1 - 0.015
    h2_pass8_lift = anti_id_p8 >= std_id_p8 + 0.025
    cov_ratio = (anti_id_cov8 / std_id_cov8) if std_id_cov8 > 1e-12 else (float("inf") if anti_id_cov8 > 0.0 else 1.0)
    h2_cov_ratio_ok = anti_id_cov8 >= 1.15 * std_id_cov8
    h2_seed_wins = sum(
        1
        for s in seeds
        if float(arm_by_seed["AntiSelfLocking_GRPO"][s]["ID-Math"]["cov@8"])
        > float(arm_by_seed["Standard_GRPO"][s]["ID-Math"]["cov@8"])
    )
    h2_pass = h2_pass1_ok and h2_pass8_lift and h2_cov_ratio_ok and (h2_seed_wins == len(seeds))

    # T2_H3: OOD unweighted pass@1 >= std - 0.015, MATH-500 pass@8 >= std + 0.020, MBPP pass@8 >= std - 0.010, OOD cov@8 > std on 3/3 seeds
    anti_ood_p1 = _ood_unweighted_mean(anti, "pass@1")
    std_ood_p1 = _ood_unweighted_mean(std, "pass@1")
    anti_ood_cov8 = _ood_unweighted_mean(anti, "cov@8")
    std_ood_cov8 = _ood_unweighted_mean(std, "cov@8")
    anti_m500_p8 = float(anti["MATH-500"]["pass@8"])
    std_m500_p8 = float(std["MATH-500"]["pass@8"])
    anti_mbpp_p8 = float(anti["MBPP-Sanitized"]["pass@8"])
    std_mbpp_p8 = float(std["MBPP-Sanitized"]["pass@8"])

    h3_ood_p1_ok = anti_ood_p1 >= std_ood_p1 - 0.015
    h3_m500_p8_ok = anti_m500_p8 >= std_m500_p8 + 0.020
    h3_mbpp_p8_ok = anti_mbpp_p8 >= std_mbpp_p8 - 0.010
    h3_seed_wins = sum(
        1
        for s in seeds
        if _ood_unweighted_mean(arm_by_seed["AntiSelfLocking_GRPO"][s], "cov@8")
        > _ood_unweighted_mean(arm_by_seed["Standard_GRPO"][s], "cov@8")
    )
    h3_pass = h3_ood_p1_ok and h3_m500_p8_ok and h3_mbpp_p8_ok and (h3_seed_wins == len(seeds))

    # T2_H4: OverRegularized_Boundary H_over > H_anti AND pass@1_over <= pass@1_std - 0.03
    h4_entropy_higher = over_id_h > anti_id_h
    h4_pass1_drop = over_id_p1 <= std_id_p1 - 0.03
    h4_pass = h4_entropy_higher and h4_pass1_drop

    return {
        "T2_H1_standard_grpo_self_locks_entropy_and_passk": {
            "verdict": "PASS" if h1_pass else "DEFEATED",
            "pass": bool(h1_pass),
            "checks": {
                "id_pass1_lift_ge_0.03": bool(h1_pass1_lift),
                "entropy_collapsed": bool(h1_entropy_collapse),
                "coverage_or_pass8_underperformed": bool(h1_coverage_loss),
            },
            "metrics": {
                "base_id_pass1": round(base_id_p1, 4),
                "std_id_pass1": round(std_id_p1, 4),
                "base_id_H_tok": round(base_id_h, 4),
                "std_id_H_tok": round(std_id_h, 4),
                "anti_id_H_tok": round(anti_id_h, 4),
                "std_id_pass8": round(std_id_p8, 4),
                "anti_id_pass8": round(anti_id_p8, 4),
                "std_id_cov8": round(std_id_cov8, 4),
                "anti_id_cov8": round(anti_id_cov8, 4),
            },
        },
        "T2_H2_anti_self_locking_matches_pass1_and_lifts_passk": {
            "verdict": "PASS" if h2_pass else "DEFEATED",
            "pass": bool(h2_pass),
            "checks": {
                "id_pass1_matched": bool(h2_pass1_ok),
                "id_pass8_lift_ge_0.025": bool(h2_pass8_lift),
                "id_cov8_ratio_ge_1.15": bool(h2_cov_ratio_ok),
                "paired_seed_wins_3_of_3": h2_seed_wins == len(seeds),
            },
            "metrics": {
                "std_id_pass1": round(std_id_p1, 4),
                "anti_id_pass1": round(anti_id_p1, 4),
                "std_id_pass8": round(std_id_p8, 4),
                "anti_id_pass8": round(anti_id_p8, 4),
                "std_id_cov8": round(std_id_cov8, 4),
                "anti_id_cov8": round(anti_id_cov8, 4),
                "cov8_ratio": round(cov_ratio, 4) if math.isfinite(cov_ratio) else "inf",
                "paired_seed_cov8_wins": h2_seed_wins,
            },
        },
        "T2_H3_ood_math_and_code_coverage_preserved": {
            "verdict": "PASS" if h3_pass else "DEFEATED",
            "pass": bool(h3_pass),
            "checks": {
                "ood_mean_pass1_matched": bool(h3_ood_p1_ok),
                "math500_pass8_lift_ge_0.020": bool(h3_m500_p8_ok),
                "mbpp_pass8_preserved": bool(h3_mbpp_p8_ok),
                "ood_cov8_seed_wins_3_of_3": h3_seed_wins == len(seeds),
            },
            "metrics": {
                "std_ood_mean_pass1": round(std_ood_p1, 4),
                "anti_ood_mean_pass1": round(anti_ood_p1, 4),
                "std_math500_pass8": round(std_m500_p8, 4),
                "anti_m500_pass8": round(anti_m500_p8, 4),
                "std_mbpp_pass8": round(std_mbpp_p8, 4),
                "anti_mbpp_pass8": round(anti_mbpp_p8, 4),
                "std_ood_mean_cov8": round(std_ood_cov8, 4),
                "anti_ood_mean_cov8": round(anti_ood_cov8, 4),
                "paired_seed_ood_cov8_wins": h3_seed_wins,
            },
        },
        "T2_H4_over_regularized_failure_boundary": {
            "verdict": "PASS" if h4_pass else "DEFEATED",
            "pass": bool(h4_pass),
            "checks": {
                "over_H_gt_anti_H": bool(h4_entropy_higher),
                "over_pass1_drop_ge_0.03": bool(h4_pass1_drop),
            },
            "metrics": {
                "anti_id_H_tok": round(anti_id_h, 4),
                "over_id_H_tok": round(over_id_h, 4),
                "std_id_pass1": round(std_id_p1, 4),
                "over_id_pass1": round(over_id_p1, 4),
            },
        },
    }
