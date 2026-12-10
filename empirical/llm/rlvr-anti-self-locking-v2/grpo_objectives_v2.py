"""GRPO objectives, calibrated Anti-Self-Locking arms, gate evaluation, and stdlib e-process for Track 2 v2.

All functions are `-B -O`-safe (zero bare `assert` statements).
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
import math
from typing import Any

from verifiers import jaccard_similarity, text_4grams

SEEDS: tuple[int, ...] = (101, 202, 303)

ARM_CONFIGS: dict[str, dict[str, Any]] = {
    "Base_Model": {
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
        "beta_kl": 0.015,
        "lambda_h": 0.08,
        "h_min": 0.35,
        "gamma_div": 0.25,
    },
}


def compute_jaccard_matrix(gram_sets: Sequence[frozenset[Any]]) -> list[list[float]]:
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


def evaluate_track2_v2_gates(
    *,
    base_metrics: Mapping[str, Mapping[str, Any]],
    arm_means: Mapping[str, Mapping[str, Mapping[str, Any]]],
    arm_by_seed: Mapping[str, Mapping[int, Mapping[str, Mapping[str, Any]]]],
    seeds: Sequence[int] = SEEDS,
) -> dict[str, dict[str, Any]]:
    """Evaluate pre-registered `T2V2_H1`..`T2V2_H4` verbatim."""
    std = arm_means["Standard_GRPO"]
    anti = arm_means["AntiSelfLocking_GRPO"]

    base_id_h = float(base_metrics["ID-Math"]["H_tok"])
    base_id_p1 = float(base_metrics["ID-Math"]["pass@1"])
    std_id_p1 = float(std["ID-Math"]["pass@1"])
    std_id_h = float(std["ID-Math"]["H_tok"])
    anti_id_p1 = float(anti["ID-Math"]["pass@1"])
    anti_id_h = float(anti["ID-Math"]["H_tok"])

    std_m5_p8 = float(std["MATH-500"]["pass@8"])
    anti_m5_p8 = float(anti["MATH-500"]["pass@8"])
    std_mbpp_p8 = float(std["MBPP-Sanitized"]["pass@8"])
    anti_mbpp_p8 = float(anti["MBPP-Sanitized"]["pass@8"])

    # T2V2_H1: Base H_tok >= 0.35, Standard pass@1 >= Base + 0.03, H_tok collapse >= 0.08 OR >= 20% relative
    h_drop = base_id_h - std_id_h
    h_rel_drop = (h_drop / base_id_h) if base_id_h > 1e-9 else 0.0
    h1_pass = (
        base_id_h >= 0.35
        and (std_id_p1 >= base_id_p1 + 0.03)
        and (h_drop >= 0.08 or h_rel_drop >= 0.20)
    )

    # T2V2_H2: AntiSelfLocking H_tok >= Std + 0.05 AND higher cov@8 (or distinct_4gram_ratio) on >= 2/3 seeds
    seed_wins_div = sum(
        1
        for s in seeds
        if (
            float(arm_by_seed["AntiSelfLocking_GRPO"][s]["ID-Math"]["cov@8"])
            > float(arm_by_seed["Standard_GRPO"][s]["ID-Math"]["cov@8"])
        )
        or (
            float(arm_by_seed["AntiSelfLocking_GRPO"][s]["ID-Math"]["distinct_4gram_ratio"])
            > float(arm_by_seed["Standard_GRPO"][s]["ID-Math"]["distinct_4gram_ratio"])
        )
    )
    h2_pass = (anti_id_h >= std_id_h + 0.05) and (seed_wins_div >= 2)

    # T2V2_H3: MATH-500 pass@8 lift >= +0.02 (or >= 2/3 seeds) AND ID-Math pass@1 >= Std - 0.03
    seed_wins_m5 = sum(
        1
        for s in seeds
        if float(arm_by_seed["AntiSelfLocking_GRPO"][s]["MATH-500"]["pass@8"])
        > float(arm_by_seed["Standard_GRPO"][s]["MATH-500"]["pass@8"])
    )
    h3_pass = ((anti_m5_p8 >= std_m5_p8 + 0.02) or (seed_wins_m5 >= 2)) and (anti_id_p1 >= std_id_p1 - 0.03)

    # T2V2_H4: MBPP-Sanitized pass@8 >= Std - 0.01
    h4_pass = anti_mbpp_p8 >= (std_mbpp_p8 - 0.01)

    return {
        "T2V2_H1_base_model_collapse_regime_reached": {
            "threshold": "Base H_tok >= 0.35, Std pass@1 >= Base+0.03, H_tok drop >= 0.08 or >= 20%",
            "observed": f"Base_H={base_id_h:.4f}, Std_H={std_id_h:.4f} (drop={h_drop:+.4f}, {100*h_rel_drop:.1f}%), Base_p1={base_id_p1:.4f}, Std_p1={std_id_p1:.4f}",
            "verdict": "PASS" if h1_pass else "DEFEATED",
        },
        "T2V2_H2_anti_self_locking_preserves_exploration_diversity": {
            "threshold": "Anti H_tok >= Std H_tok + 0.05 AND higher cov@8 or distinct_4gram on >= 2/3 seeds",
            "observed": f"Anti_H={anti_id_h:.4f}, Std_H={std_id_h:.4f} (diff={anti_id_h - std_id_h:+.4f}), div_wins={seed_wins_div}/{len(seeds)}",
            "verdict": "PASS" if h2_pass else "DEFEATED",
        },
        "T2V2_H3_ood_math_transfer_advantage": {
            "threshold": "MATH-500 pass@8 >= Std + 0.02 (or >= 2/3 wins) AND ID pass@1 >= Std - 0.03",
            "observed": f"MATH500_p8 Anti={anti_m5_p8:.4f} vs Std={std_m5_p8:.4f} (diff={anti_m5_p8 - std_m5_p8:+.4f}, wins={seed_wins_m5}/{len(seeds)}), ID_p1 diff={anti_id_p1 - std_id_p1:+.4f}",
            "verdict": "PASS" if h3_pass else "DEFEATED",
        },
        "T2V2_H4_no_code_transfer_collapse_mbpp": {
            "threshold": "MBPP pass@8 Anti >= Std - 0.01",
            "observed": f"MBPP_p8 Anti={anti_mbpp_p8:.4f} vs Std={std_mbpp_p8:.4f} (diff={anti_mbpp_p8 - std_mbpp_p8:+.4f})",
            "verdict": "PASS" if h4_pass else "DEFEATED",
        },
    }


def run_daoli_audit(verdicts: Mapping[str, str], freeze_sha: str) -> dict[str, Any]:
    obs = [1 if v == "PASS" else 0 for v in verdicts.values()]
    e_val = Fraction(1, 1)
    max_e = Fraction(1, 1)
    wins = 0
    refuted = False
    refuted_at: int | None = None
    for idx, x in enumerate(obs):
        t = idx + 1
        p_kt = (wins + Fraction(1, 2)) / t
        factor = (p_kt * 2) if x == 1 else ((1 - p_kt) * 2)
        e_val *= factor
        if e_val > max_e:
            max_e = e_val
        if x == 1:
            wins += 1
        if not refuted and e_val >= 20:
            refuted = True
            refuted_at = t
    return {
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "dataset": "track2_v2_base_model_rlvr_anti_self_locking",
        "freeze_sha256": freeze_sha,
        "anti_green_light_invariants": {
            "all_blind_spots_name_external_probe": True,
            "all_unrefuted_carry_margin_to_flip": True,
            "finite_logs_certify_universal": False,
        },
        "bucket_counts": {
            "ARCH_ENFORCED": 1,
            "CONE_UNREFUTABLE_BLIND_SPOT": 1,
            "ONLINE_REFUTED": 1 if refuted else 0,
            "UNREFUTED_WITH_SLACK": 0 if refuted else 1,
        },
        "eprocess_results": {
            "P_T2V2_EMPIRICAL_STREAM": {
                "alpha": 0.05,
                "method": "betting_kt",
                "n_steps": len(obs),
                "e_value": float(e_val),
                "max_e": float(max_e),
                "final_log_e": math.log(max(float(e_val), 1e-300)),
                "refuted": refuted,
                "refuted_at": refuted_at,
                "threshold": 20.0,
            }
        },
    }
