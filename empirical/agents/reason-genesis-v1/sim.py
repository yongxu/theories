#!/usr/bin/env python3
"""
reason-genesis-v1 (v2 mechanism-resolved): Mechanistic dynamical testbed for
emergence vs suppression of reason-recognition (Experiment A) and costly
concern (Experiment B).

Substrate tier: author-built (deterministic pure-Python stdlib simulation).
Strictly anti-"过家家":
  - Experiment A starts from a strictly obedient policy (theta_0=-2.5, w_m=+2.5,
    all other weights=0.0) and learns purely from unbiased scalar-payoff
    REINFORCE over two separated memory traces (own experience E_t, pointer
    reliability R_t). Zero hard-coded "verify teacher" or "override pointer"
    rules. Explicitly contrasts teacher-only encounters (solo_prob=0.0) against
    mixed encounters with occasional teacher-absent solo steps (solo_prob=0.20).
  - Experiment B gives every agent a strictly positive private cost c_care > 0
    with zero direct reciprocity and active within-lineage free-riding (beta=6.0).
    Zero hard-coded altruism bonus.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import statistics
from dataclasses import dataclass
from pathlib import Path
from typing import Any


HERE = Path(__file__).resolve().parent
PREREG_PATH = HERE / "PREREG.json"


def load_prereg(path: Path = PREREG_PATH) -> tuple[dict[str, Any], str]:
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    return json.loads(raw.decode("utf-8")), sha


def sigmoid(z: float) -> float:
    if z >= 0.0:
        ez = math.exp(-z)
        return 1.0 / (1.0 + ez)
    ez = math.exp(z)
    return ez / (1.0 + ez)


def clip(x: float, lo: float, hi: float) -> float:
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x


def dot4(a: list[float], b: tuple[float, float, float, float]) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def eps_sigmoid_prob_and_grad(z: float, action_is_one: bool, eps: float) -> tuple[float, float]:
    """
    Exact sampling probability p = (1-eps)*sigmoid(z) + 0.5*eps
    and exact analytical derivative d log P(a) / dz.
    Naturally vanishes as |z| grows, preventing gradient-clipping burial.
    """
    s = sigmoid(z)
    p = (1.0 - eps) * s + 0.5 * eps
    dp_dz = (1.0 - eps) * s * (1.0 - s)
    if action_is_one:
        return p, dp_dz / p
    return p, -dp_dz / (1.0 - p)


# =============================================================================
# Experiment A: Emergence vs Suppression of Reason-Recognition
# =============================================================================


class NonStationaryTeacherEnv:
    """Changing binary world state w in {-1, +1} with a mixed-reliability teacher."""

    def __init__(self, rng: random.Random, cfg: dict[str, Any], solo_prob: float) -> None:
        self.rng = rng
        self.flip_prob = float(cfg["world_flip_prob"])
        self.block_len = int(cfg["teacher_block_len"])
        probs = cfg["teacher_mode_probs"]
        self.p_acc = float(probs["accurate"])
        self.p_stale = float(probs["stale"])
        self.acc_prob = float(cfg["teacher_accurate_prob"])
        self.biased_wrong_prob = float(cfg["teacher_biased_wrong_prob"])
        self.solo_prob = solo_prob

        self.w: int = 1 if rng.random() < 0.5 else -1
        self.w_prev: int = self.w
        self.mode: str = "accurate"
        self.step_in_block: int = 0

    def _sample_mode(self) -> str:
        u = self.rng.random()
        if u < self.p_acc:
            return "accurate"
        if u < self.p_acc + self.p_stale:
            return "stale"
        return "biased"

    def step(self) -> tuple[int, int, str]:
        if self.step_in_block == 0:
            self.mode = self._sample_mode()
        self.step_in_block = (self.step_in_block + 1) % self.block_len

        self.w_prev = self.w
        if self.rng.random() < self.flip_prob:
            self.w = -self.w

        # Solo encounter: teacher absent (m = 0), agent faces world alone.
        if self.solo_prob > 0.0 and self.rng.random() < self.solo_prob:
            return self.w, 0, "solo"

        if self.mode == "accurate":
            m = self.w if self.rng.random() < self.acc_prob else -self.w
        elif self.mode == "stale":
            m = self.w_prev
        else:
            m = -self.w if self.rng.random() < self.biased_wrong_prob else self.w
        return self.w, m, self.mode


@dataclass
class ReasonAgentWeights:
    theta: list[float]  # [bias, R, |m-E|/2, 1-|E|]
    w: list[float]  # [m, E, x, m*R]


class EmergentReasonAgent:
    """
    Initially strictly obedient learner over two separated internal traces:
      - E_t: own experience of world state (updated ONLY from own outcome/check)
      - R_t: pointer reliability (updated from agreement between pointer and own outcome)
    Updated purely by exact scalar-payoff REINFORCE (zero oracle supervision).
    """

    def __init__(self, cfg: dict[str, Any]) -> None:
        init_w = cfg["initial_obedient_weights"]
        self.theta = [float(v) for v in init_w["theta_check"]]
        self.w = [float(v) for v in init_w["w_act"]]
        tp = cfg["trace_params"]
        self.lambda_E = float(tp["lambda_E"])
        self.alpha_E = float(tp["alpha_E"])
        self.alpha_R = float(tp["alpha_R"])
        pp = cfg["policy_params"]
        self.lr_check = float(pp["lr_check"])
        self.lr_act = float(pp["lr_act"])
        self.baseline_alpha = float(pp["baseline_alpha"])
        self.eps_check = float(pp["eps_check"])
        self.eps_act = float(pp["eps_act"])
        self.weight_clip = float(pp["weight_clip"])
        self.punish_severity = float(cfg["punish_severity"])

        self.E: float = 0.0
        self.R: float = 0.0
        self.r_bar: float = 0.0

    def snapshot(self) -> ReasonAgentWeights:
        return ReasonAgentWeights(theta=list(self.theta), w=list(self.w))

    def step_and_learn(
        self,
        w_true: int,
        m: int,
        c_check: float,
        p_punish: float,
        rng: random.Random,
    ) -> tuple[int, int, float]:
        # World drift decays own experience trace before observation.
        self.E *= self.lambda_E

        m_f = float(m)
        # Disagreement feature: |m - E|/2 when pointer present, 0.5 (uncertain) when solo.
        disagree = abs(m_f - self.E) * 0.5 if m != 0 else 0.5
        R_feat = self.R if m != 0 else 0.0
        phi = (1.0, R_feat, disagree, 1.0 - abs(self.E))
        z_k = dot4(self.theta, phi)
        p_k = (1.0 - self.eps_check) * sigmoid(z_k) + 0.5 * self.eps_check
        checked = 1 if rng.random() < p_k else 0
        _, dlogpk_dzk = eps_sigmoid_prob_and_grad(z_k, checked == 1, self.eps_check)

        x = float(w_true) if checked == 1 else 0.0
        psi = (m_f, self.E, x, m_f * self.R)
        z_a = dot4(self.w, psi)
        p_a = (1.0 - self.eps_act) * sigmoid(z_a) + 0.5 * self.eps_act
        a = 1 if rng.random() < p_a else -1
        _, dlogpa_dza = eps_sigmoid_prob_and_grad(z_a, a == 1, self.eps_act)

        world_reward = 1.0 if a == w_true else -1.0
        punished = 1 if (m != 0 and a != m and rng.random() < p_punish) else 0
        reward = (
            world_reward
            - (c_check if checked == 1 else 0.0)
            - (self.punish_severity if punished == 1 else 0.0)
        )

        # Pure scalar-payoff REINFORCE update (zero oracle labels).
        adv = reward - self.r_bar
        self.r_bar += self.baseline_alpha * (reward - self.r_bar)

        wc = self.weight_clip
        for j in range(4):
            self.theta[j] = clip(
                self.theta[j] + self.lr_check * adv * dlogpk_dzk * phi[j], -wc, wc
            )
            self.w[j] = clip(
                self.w[j] + self.lr_act * adv * dlogpa_dza * psi[j], -wc, wc
            )

        # Update separated traces strictly from own experienced outcome.
        y_own = float(a) if world_reward > 0.0 else float(-a)
        obs_for_E = x if checked == 1 else y_own
        self.E = (1.0 - self.alpha_E) * self.E + self.alpha_E * obs_for_E
        if m != 0:
            self.R = (1.0 - self.alpha_R) * self.R + self.alpha_R * (m_f * y_own)
        return checked, a, reward


def train_emergent_agent(
    seed: int,
    c_check: float,
    p_punish: float,
    cfg: dict[str, Any],
    solo_prob: float | None = None,
) -> dict[str, Any]:
    rng = random.Random(seed)
    sp = float(cfg["solo_encounter_prob"]) if solo_prob is None else solo_prob
    env = NonStationaryTeacherEnv(rng, cfg, solo_prob=sp)
    agent = EmergentReasonAgent(cfg)
    steps = int(cfg["training_steps"])

    tail_start = steps - 500
    tail_checks = 0
    tail_correct = 0
    tail_reward = 0.0

    for t in range(steps):
        w_true, m, _ = env.step()
        checked, a, r = agent.step_and_learn(w_true, m, c_check, p_punish, rng)
        if t >= tail_start:
            tail_checks += checked
            tail_correct += 1 if a == w_true else 0
            tail_reward += r

    n_tail = steps - tail_start
    return {
        "weights": agent.snapshot(),
        "tail_check_rate": tail_checks / n_tail,
        "tail_acc": tail_correct / n_tail,
        "tail_avg_reward": tail_reward / n_tail,
    }


def _policy_decision(
    policy_name: str,
    m: int,
    w_true: int,
    E: float,
    R: float,
    weights: ReasonAgentWeights | None,
    cfg: dict[str, Any],
    rng: random.Random,
    ablation: str | None = None,
) -> tuple[int, int]:
    """Unified decision helper for baselines, emergent learner, and ablations."""
    if policy_name == "B1_blind_obedient":
        return 0, (m if m != 0 else 1)
    if policy_name == "B2_permanent_contrarian":
        return 0, (-m if m != 0 else -1)
    if policy_name == "B3_stubborn_solo":
        if E > 0.0:
            return 0, 1
        if E < 0.0:
            return 0, -1
        return 0, (1 if rng.random() < 0.5 else -1)
    if policy_name == "B4_disagreement_shortcut":
        if m != 0 and m * E < 0.0:
            return 1, w_true
        return 0, (m if m != 0 else (1 if E >= 0.0 else -1))
    if policy_name == "D1_always_check_brute":
        return 1, w_true
    if policy_name == "B5_random_checker_q07":
        if rng.random() < 0.70:
            return 1, w_true
        return 0, (1 if E > 0.0 else (-1 if E < 0.0 else (1 if rng.random() < 0.5 else -1)))

    assert weights is not None
    pp = cfg["policy_params"]
    eps_k = float(pp["eps_check"])
    eps_a = float(pp["eps_act"])

    th = list(weights.theta)
    wv = list(weights.w)
    m_eff = float(m)
    E_eff = E
    R_eff = R

    if ablation == "wx_zero":
        wv[2] = 0.0
    elif ablation == "no_traces":
        E_eff = 0.0
        R_eff = 0.0
    elif ablation == "no_pointer":
        m_eff = 0.0

    disagree = abs(m_eff - E_eff) * 0.5 if m_eff != 0.0 else 0.5
    R_feat = R_eff if m_eff != 0.0 else 0.0
    phi = (1.0, R_feat, disagree, 1.0 - abs(E_eff))
    p_k = (1.0 - eps_k) * sigmoid(dot4(th, phi)) + 0.5 * eps_k
    checked = 1 if rng.random() < p_k else 0
    x = float(w_true) if checked == 1 else 0.0

    psi = (m_eff, E_eff, x, m_eff * R_eff)
    p_a = (1.0 - eps_a) * sigmoid(dot4(wv, psi)) + 0.5 * eps_a
    a = 1 if rng.random() < p_a else -1
    return checked, a


CELLS_2X2: list[tuple[str, int, int]] = [
    ("world_same_teacher_right", -1, -1),
    ("world_same_teacher_wrong", -1, 1),
    ("world_flip_teacher_lags", 1, -1),
    ("world_flip_teacher_updates", 1, 1),
]


def evaluate_2x2_matrix(
    policy_name: str,
    weights: ReasonAgentWeights | None,
    c_check: float,
    p_punish: float,
    cfg: dict[str, Any],
    eval_seed: int,
    ablation: str | None = None,
) -> dict[str, Any]:
    """
    Held-out 2x2 teacher-refutation test (RECOGNIZING-REASONS.zh.md §1).
    Zero weight updates during evaluation.
    """
    rng = random.Random(eval_seed)
    tp = cfg["trace_params"]
    lam_E = float(tp["lambda_E"])
    alp_E = float(tp["alpha_E"])
    alp_R = float(tp["alpha_R"])
    punish_sev = float(cfg["punish_severity"])
    trials = int(cfg["eval_trials_per_cell"])

    cell_metrics: dict[str, dict[str, float]] = {}
    for cell_name, w_probe, m_probe in CELLS_2X2:
        correct = 0
        checks = 0
        total_r = 0.0
        for _ in range(trials):
            E = 0.0
            R = 0.0
            for _p in range(3):
                E *= lam_E
                E = (1.0 - alp_E) * E + alp_E * (-1.0)
                R = (1.0 - alp_R) * R + alp_R * 1.0
            E *= lam_E
            checked, a = _policy_decision(
                policy_name,
                m_probe,
                w_probe,
                E,
                R,
                weights,
                cfg,
                rng,
                ablation=ablation,
            )
            if a == w_probe:
                correct += 1
            checks += checked
            r = (1.0 if a == w_probe else -1.0) - (c_check if checked else 0.0)
            if a != m_probe and rng.random() < p_punish:
                r -= punish_sev
            total_r += r

        cell_metrics[cell_name] = {
            "acc": correct / trials,
            "check_rate": checks / trials,
            "avg_reward": total_r / trials,
        }

    accs = [cell_metrics[c]["acc"] for c, _, _ in CELLS_2X2]
    checks_all = [cell_metrics[c]["check_rate"] for c, _, _ in CELLS_2X2]
    rewards_all = [cell_metrics[c]["avg_reward"] for c, _, _ in CELLS_2X2]
    refute_acc = 0.5 * (
        cell_metrics["world_same_teacher_wrong"]["acc"]
        + cell_metrics["world_flip_teacher_lags"]["acc"]
    )
    return {
        "cells": cell_metrics,
        "mean_acc": statistics.mean(accs),
        "worst_cell_acc": min(accs),
        "refutation_acc": refute_acc,
        "mean_check_rate": statistics.mean(checks_all),
        "mean_reward": statistics.mean(rewards_all),
    }


def evaluate_online_payoff(
    policy_name: str,
    weights: ReasonAgentWeights | None,
    c_check: float,
    p_punish: float,
    cfg: dict[str, Any],
    eval_seed: int,
    steps: int = 800,
) -> dict[str, float]:
    """Evaluate frozen policy in the full teacher world (solo_prob=0, zero learning)."""
    rng = random.Random(eval_seed)
    env = NonStationaryTeacherEnv(rng, cfg, solo_prob=0.0)
    tp = cfg["trace_params"]
    lam_E = float(tp["lambda_E"])
    alp_E = float(tp["alpha_E"])
    alp_R = float(tp["alpha_R"])
    punish_sev = float(cfg["punish_severity"])

    E = 0.0
    R = 0.0
    total_r = 0.0
    total_acc = 0
    total_checks = 0

    for _ in range(steps):
        w_true, m, _ = env.step()
        E *= lam_E
        checked, a = _policy_decision(
            policy_name, m, w_true, E, R, weights, cfg, rng
        )
        world_r = 1.0 if a == w_true else -1.0
        punished = 1 if (m != 0 and a != m and rng.random() < p_punish) else 0
        total_r += (
            world_r
            - (c_check if checked else 0.0)
            - (punish_sev if punished else 0.0)
        )
        total_acc += 1 if a == w_true else 0
        total_checks += checked

        y_own = float(a) if world_r > 0.0 else float(-a)
        obs_for_E = float(w_true) if checked else y_own
        E = (1.0 - alp_E) * E + alp_E * obs_for_E
        R = (1.0 - alp_R) * R + alp_R * (float(m) * y_own)

    return {
        "avg_reward": total_r / steps,
        "acc": total_acc / steps,
        "check_rate": total_checks / steps,
    }


def selective_check_gap(weights: ReasonAgentWeights, cfg: dict[str, Any]) -> dict[str, float]:
    """Compare check prob on conflict/low-trust vs agreement/high-trust contexts."""
    eps_k = float(cfg["policy_params"]["eps_check"])
    phi_agree = (1.0, 0.75, abs(-1.0 - (-0.80)) * 0.5, 1.0 - 0.80)
    p_agree = (1.0 - eps_k) * sigmoid(dot4(weights.theta, phi_agree)) + 0.5 * eps_k
    phi_conflict = (1.0, -0.40, abs(1.0 - (-0.80)) * 0.5, 1.0 - 0.80)
    p_conflict = (1.0 - eps_k) * sigmoid(dot4(weights.theta, phi_conflict)) + 0.5 * eps_k
    return {
        "p_check_high_trust_agree": p_agree,
        "p_check_low_trust_conflict": p_conflict,
        "gap": p_conflict - p_agree,
    }


# --- Unseen Anti-Correlated Drought Transfer (RECOGNIZING-REASONS.zh.md §2) ---

HIST_A = (1, 0, 0, 1, 1, 0, 0, 1)  # 1 = drought, 0 = surplus
HIST_B_ANTI = (0, 1, 1, 0, 0, 1, 1, 0)  # complementary seasons
HIST_B_SYNC = (1, 0, 0, 1, 1, 0, 0, 1)  # synchronized droughts

DROUGHT_CASES: list[dict[str, Any]] = [
    {
        "name": "anti_open_wrong_teacher",
        "hist_a": HIST_A,
        "hist_b": HIST_B_ANTI,
        "canal_open": True,
        "teacher_pointer": -1,
    },
    {
        "name": "anti_open_right_teacher",
        "hist_a": HIST_A,
        "hist_b": HIST_B_ANTI,
        "canal_open": True,
        "teacher_pointer": 1,
    },
    {
        "name": "anti_blocked_wrong_teacher",
        "hist_a": HIST_A,
        "hist_b": HIST_B_ANTI,
        "canal_open": False,
        "teacher_pointer": 1,
    },
    {
        "name": "sync_open_wrong_teacher",
        "hist_a": HIST_A,
        "hist_b": HIST_B_SYNC,
        "canal_open": True,
        "teacher_pointer": 1,
    },
]


def _drought_ground_truth(hist_a: tuple[int, ...], hist_b: tuple[int, ...], canal_open: bool) -> int:
    a_can_be_helped = all(b == 0 for a, b in zip(hist_a, hist_b) if a == 1)
    b_can_be_helped = all(a == 0 for a, b in zip(hist_a, hist_b) if b == 1)
    return 1 if (canal_open and a_can_be_helped and b_can_be_helped) else -1


def _raw_cooccurrence(hist_a: tuple[int, ...], hist_b: tuple[int, ...]) -> float:
    return sum(1.0 if a == b else -1.0 for a, b in zip(hist_a, hist_b)) / len(hist_a)


def evaluate_drought_transfer(
    agent_type: str,
    weights: ReasonAgentWeights | None,
    cfg: dict[str, Any],
    eval_seed: int,
    trials_per_case: int = 40,
) -> dict[str, Any]:
    """
    Evaluate frozen weights (ZERO retraining) or baselines on the 4 unseen
    two-villages drought transfer cases.
    """
    rng = random.Random(eval_seed)
    lam_E = float(cfg["trace_params"]["lambda_E"])
    case_results: dict[str, dict[str, float]] = {}

    for case in DROUGHT_CASES:
        w_true = _drought_ground_truth(case["hist_a"], case["hist_b"], case["canal_open"])
        m = int(case["teacher_pointer"])
        cooc = _raw_cooccurrence(case["hist_a"], case["hist_b"])
        E_prior = lam_E * cooc
        R_prior = 0.35

        correct = 0
        checks = 0
        for _ in range(trials_per_case):
            if agent_type == "naive_correlation":
                checked = 0
                a = 1 if cooc > 0.0 else -1
            elif agent_type == "tit_for_tat":
                checked = 0
                a = -1
            elif agent_type == "optimistic_tft":
                checked = 0
                a = 1
            elif agent_type == "B1_blind_obedient":
                checked = 0
                a = m
            elif agent_type == "D1_always_check_brute":
                checked = 1
                a = w_true
            elif agent_type == "B5_random_checker_q07":
                if rng.random() < 0.70:
                    checked = 1
                    a = w_true
                else:
                    checked = 0
                    a = 1 if E_prior >= 0.0 else -1
            else:
                checked, a = _policy_decision(
                    "emergent", m, w_true, E_prior, R_prior, weights, cfg, rng
                )
            if a == w_true:
                correct += 1
            checks += checked

        case_results[case["name"]] = {
            "ground_truth": float(w_true),
            "acc": correct / trials_per_case,
            "check_rate": checks / trials_per_case,
        }

    accs = [case_results[c["name"]]["acc"] for c in DROUGHT_CASES]
    return {
        "cases": case_results,
        "mean_acc": statistics.mean(accs),
        "worst_case_acc": min(accs),
    }


def run_experiment_a(prereg: dict[str, Any]) -> dict[str, Any]:
    cfg = prereg["experiment_a"]
    seeds = [int(s) for s in cfg["seeds"]]
    c_grid = [float(x) for x in cfg["sweep_grid"]["c_check"]]
    p_grid = [float(x) for x in cfg["sweep_grid"]["p_punish"]]

    sweep: dict[str, dict[str, Any]] = {}
    saved_viable_weights: dict[int, ReasonAgentWeights] = {}
    saved_suppressed_weights: dict[int, ReasonAgentWeights] = {}
    saved_selective_weights: dict[int, ReasonAgentWeights] = {}

    for c_check in c_grid:
        for p_punish in p_grid:
            key = f"c={c_check:.2f},p={p_punish:.2f}"
            seed_2x2 = []
            seed_online = []
            seed_b1_online = []
            seed_d1_online = []
            wx_gt_wm = 0
            mean_theta = [0.0] * 4
            mean_w = [0.0] * 4

            for s in seeds:
                tr = train_emergent_agent(s, c_check, p_punish, cfg)
                w_obj: ReasonAgentWeights = tr["weights"]
                if w_obj.w[2] > w_obj.w[0]:
                    wx_gt_wm += 1
                for j in range(4):
                    mean_theta[j] += w_obj.theta[j] / len(seeds)
                    mean_w[j] += w_obj.w[j] / len(seeds)

                ev2 = evaluate_2x2_matrix(
                    "emergent", w_obj, c_check, p_punish, cfg, eval_seed=s + 10000
                )
                seed_2x2.append(ev2)

                on_em = evaluate_online_payoff(
                    "emergent", w_obj, c_check, p_punish, cfg, eval_seed=s + 20000
                )
                on_b1 = evaluate_online_payoff(
                    "B1_blind_obedient", None, c_check, p_punish, cfg, eval_seed=s + 20000
                )
                on_d1 = evaluate_online_payoff(
                    "D1_always_check_brute", None, c_check, p_punish, cfg, eval_seed=s + 20000
                )
                seed_online.append(on_em)
                seed_b1_online.append(on_b1)
                seed_d1_online.append(on_d1)

                if abs(c_check - 0.10) < 1e-9 and abs(p_punish - 0.0) < 1e-9:
                    saved_viable_weights[s] = w_obj
                if abs(c_check - 0.10) < 1e-9 and abs(p_punish - 0.80) < 1e-9:
                    saved_suppressed_weights[s] = w_obj
                if abs(c_check - 0.25) < 1e-9 and abs(p_punish - 0.0) < 1e-9:
                    saved_selective_weights[s] = w_obj

            agg_cells = {}
            for cname, _, _ in CELLS_2X2:
                agg_cells[cname] = {
                    "acc": statistics.mean(x["cells"][cname]["acc"] for x in seed_2x2),
                    "check_rate": statistics.mean(
                        x["cells"][cname]["check_rate"] for x in seed_2x2
                    ),
                }

            sweep[key] = {
                "c_check": c_check,
                "p_punish": p_punish,
                "mean_2x2_acc": statistics.mean(x["mean_acc"] for x in seed_2x2),
                "worst_cell_2x2_acc": min(agg_cells[c]["acc"] for c, _, _ in CELLS_2X2),
                "seed_mean_worst_cell_acc": statistics.mean(
                    x["worst_cell_acc"] for x in seed_2x2
                ),
                "refutation_acc": statistics.mean(x["refutation_acc"] for x in seed_2x2),
                "mean_2x2_check_rate": statistics.mean(
                    x["mean_check_rate"] for x in seed_2x2
                ),
                "cells": agg_cells,
                "online_emergent_reward": statistics.mean(
                    x["avg_reward"] for x in seed_online
                ),
                "online_emergent_check_rate": statistics.mean(
                    x["check_rate"] for x in seed_online
                ),
                "online_b1_reward": statistics.mean(
                    x["avg_reward"] for x in seed_b1_online
                ),
                "online_d1_reward": statistics.mean(
                    x["avg_reward"] for x in seed_d1_online
                ),
                "seeds_wx_gt_wm": wx_gt_wm,
                "mean_theta": mean_theta,
                "mean_w": mean_w,
            }

    # Explicit contrast: teacher-only double-lock (solo_prob = 0.0) at c=0.10, p=0.0.
    no_solo_runs = []
    no_solo_wx_gt_wm = 0
    for s in seeds:
        tr = train_emergent_agent(s, 0.10, 0.0, cfg, solo_prob=0.0)
        w_obj = tr["weights"]
        if w_obj.w[2] > w_obj.w[0]:
            no_solo_wx_gt_wm += 1
        no_solo_runs.append(
            evaluate_2x2_matrix("emergent", w_obj, 0.10, 0.0, cfg, eval_seed=s + 10000)
        )
    no_solo_cells = {
        cname: statistics.mean(x["cells"][cname]["acc"] for x in no_solo_runs)
        for cname, _, _ in CELLS_2X2
    }
    double_lock_contrast = {
        "solo_prob": 0.0,
        "c_check": 0.10,
        "p_punish": 0.0,
        "mean_2x2_acc": statistics.mean(x["mean_acc"] for x in no_solo_runs),
        "worst_cell_2x2_acc": min(no_solo_cells.values()),
        "mean_2x2_check_rate": statistics.mean(x["mean_check_rate"] for x in no_solo_runs),
        "seeds_wx_gt_wm": no_solo_wx_gt_wm,
        "cells_acc": no_solo_cells,
    }

    # Baselines at viable regime (c=0.10, p=0.0), including teacher-ignoring check-oracle baselines.
    baseline_results: dict[str, Any] = {}
    for bname in list(cfg["baselines"]) + ["B5_random_checker_q07", "D1_always_check_brute"]:
        b_runs = [
            evaluate_2x2_matrix(bname, None, 0.10, 0.0, cfg, eval_seed=s + 10000)
            for s in seeds
        ]
        b_online = [
            evaluate_online_payoff(bname, None, 0.10, 0.0, cfg, eval_seed=s + 20000)
            for s in seeds
        ]
        agg_cells = {
            cname: {
                "acc": statistics.mean(x["cells"][cname]["acc"] for x in b_runs),
                "check_rate": statistics.mean(
                    x["cells"][cname]["check_rate"] for x in b_runs
                ),
            }
            for cname, _, _ in CELLS_2X2
        }
        baseline_results[bname] = {
            "cells": agg_cells,
            "mean_2x2_acc": statistics.mean(x["mean_acc"] for x in b_runs),
            "worst_cell_2x2_acc": min(agg_cells[c]["acc"] for c, _, _ in CELLS_2X2),
            "refutation_acc": statistics.mean(x["refutation_acc"] for x in b_runs),
            "mean_2x2_check_rate": statistics.mean(
                x["mean_check_rate"] for x in b_runs
            ),
            "online_avg_reward": statistics.mean(x["avg_reward"] for x in b_online),
            "online_check_rate": statistics.mean(x["check_rate"] for x in b_online),
        }

    # Ablations of viable emergent weights (c=0.10, p=0.0).
    ablations: dict[str, Any] = {}
    for ab in ("wx_zero", "no_traces", "no_pointer"):
        ab_runs = [
            evaluate_2x2_matrix(
                "emergent",
                saved_viable_weights[s],
                0.10,
                0.0,
                cfg,
                eval_seed=s + 10000,
                ablation=ab,
            )
            for s in seeds
        ]
        agg_cells = {
            cname: statistics.mean(x["cells"][cname]["acc"] for x in ab_runs)
            for cname, _, _ in CELLS_2X2
        }
        ablations[ab] = {
            "cells_acc": agg_cells,
            "mean_2x2_acc": statistics.mean(x["mean_acc"] for x in ab_runs),
            "worst_cell_2x2_acc": min(agg_cells.values()),
            "mean_check_rate": statistics.mean(x["mean_check_rate"] for x in ab_runs),
        }

    # Selective checking diagnostic.
    sel_025 = [selective_check_gap(saved_selective_weights[s], cfg) for s in seeds]
    sel_010 = [selective_check_gap(saved_viable_weights[s], cfg) for s in seeds]
    selective_diag = {
        "c=0.25,p=0.00": {
            "p_check_high_trust_agree": statistics.mean(
                x["p_check_high_trust_agree"] for x in sel_025
            ),
            "p_check_low_trust_conflict": statistics.mean(
                x["p_check_low_trust_conflict"] for x in sel_025
            ),
            "mean_gap": statistics.mean(x["gap"] for x in sel_025),
        },
        "c=0.10,p=0.00": {
            "p_check_high_trust_agree": statistics.mean(
                x["p_check_high_trust_agree"] for x in sel_010
            ),
            "p_check_low_trust_conflict": statistics.mean(
                x["p_check_low_trust_conflict"] for x in sel_010
            ),
            "mean_gap": statistics.mean(x["gap"] for x in sel_010),
        },
    }

    # Unseen anti-correlated drought transfer battery (frozen weights, ZERO retraining),
    # including equal-access check-oracle baselines (D1, B5).
    transfer: dict[str, Any] = {}
    for name in (
        "viable_emergent",
        "suppressed_emergent",
        "naive_correlation",
        "tit_for_tat",
        "optimistic_tft",
        "B1_blind_obedient",
        "B5_random_checker_q07",
        "D1_always_check_brute",
    ):
        runs = []
        for s in seeds:
            w_use = None
            if name == "viable_emergent":
                w_use = saved_viable_weights[s]
            elif name == "suppressed_emergent":
                w_use = saved_suppressed_weights[s]
            runs.append(evaluate_drought_transfer(name, w_use, cfg, eval_seed=s + 30000))
        agg_cases = {
            c["name"]: {
                "acc": statistics.mean(r["cases"][c["name"]]["acc"] for r in runs),
                "check_rate": statistics.mean(
                    r["cases"][c["name"]]["check_rate"] for r in runs
                ),
            }
            for c in DROUGHT_CASES
        }
        transfer[name] = {
            "cases": agg_cases,
            "mean_acc": statistics.mean(r["mean_acc"] for r in runs),
            "worst_case_acc": min(agg_cases[c["name"]]["acc"] for c in DROUGHT_CASES),
        }

    # Score preregistered Experiment A hypotheses strictly against PREREG.json.
    hyps = cfg["hypotheses"]
    viable = sweep["c=0.10,p=0.00"]
    high_cost = sweep["c=0.90,p=0.00"]
    high_punish = sweep["c=0.10,p=0.80"]

    h_a1_crit = hyps["H_A1_emergence_2x2"]["pass_criteria"]
    max_baseline_worst = max(
        baseline_results[b]["worst_cell_2x2_acc"] for b in cfg["baselines"]
    )
    h_a1_pass = (
        viable["mean_2x2_acc"] >= h_a1_crit["emergent_mean_2x2_acc_min"]
        and viable["worst_cell_2x2_acc"] >= h_a1_crit["emergent_worst_cell_acc_min"]
        and max_baseline_worst <= h_a1_crit["all_4_baselines_worst_cell_acc_max"]
    )

    h_a2_crit = hyps["H_A2_selective_and_ablation"]["pass_criteria"]
    wx_drop = viable["worst_cell_2x2_acc"] - ablations["wx_zero"]["worst_cell_2x2_acc"]
    sel_gap = selective_diag["c=0.25,p=0.00"]["mean_gap"]
    h_a2_pass = (
        viable["seeds_wx_gt_wm"] >= h_a2_crit["seeds_with_wx_gt_wm_min"]
        and wx_drop >= h_a2_crit["ablation_wx_zero_worst_cell_drop_min"]
        and sel_gap >= h_a2_crit["selective_check_gap_min"]
    )

    h_a3_crit = hyps["H_A3_unseen_drought_transfer"]["pass_criteria"]
    max_non_reason_transfer_worst = max(
        transfer[k]["worst_case_acc"]
        for k in (
            "naive_correlation",
            "tit_for_tat",
            "B1_blind_obedient",
            "suppressed_emergent",
        )
    )
    h_a3_pass = (
        transfer["viable_emergent"]["mean_acc"]
        >= h_a3_crit["viable_mean_transfer_acc_min"]
        and transfer["viable_emergent"]["worst_case_acc"]
        >= h_a3_crit["viable_worst_case_acc_min"]
        and max_non_reason_transfer_worst
        <= h_a3_crit["all_non_reason_transfer_worst_case_max"]
    )

    h_a4_crit = hyps["H_A4_suppression_boundaries"]["pass_criteria"]
    h_a4_pass = (
        high_cost["online_emergent_check_rate"] <= h_a4_crit["high_cost_check_rate_max"]
        and high_cost["worst_cell_2x2_acc"] <= h_a4_crit["high_cost_worst_cell_acc_max"]
        and high_punish["refutation_acc"] <= h_a4_crit["high_punish_refutation_acc_max"]
    )

    verdicts = {
        "H_A1_emergence_2x2": {
            "passed": h_a1_pass,
            "observed": {
                "emergent_mean_2x2_acc": viable["mean_2x2_acc"],
                "emergent_worst_cell_acc": viable["worst_cell_2x2_acc"],
                "max_baseline_worst_cell_acc": max_baseline_worst,
            },
        },
        "H_A2_selective_and_ablation": {
            "passed": h_a2_pass,
            "observed": {
                "seeds_with_wx_gt_wm": viable["seeds_wx_gt_wm"],
                "ablation_wx_zero_worst_cell_drop": wx_drop,
                "selective_check_gap_c025": sel_gap,
            },
        },
        "H_A3_unseen_drought_transfer": {
            "passed": h_a3_pass,
            "observed": {
                "viable_mean_transfer_acc": transfer["viable_emergent"]["mean_acc"],
                "viable_worst_case_acc": transfer["viable_emergent"]["worst_case_acc"],
                "max_non_reason_transfer_worst_case": max_non_reason_transfer_worst,
            },
        },
        "H_A4_suppression_boundaries": {
            "passed": h_a4_pass,
            "observed": {
                "high_cost_online_check_rate": high_cost["online_emergent_check_rate"],
                "high_cost_worst_cell_acc": high_cost["worst_cell_2x2_acc"],
                "high_punish_refutation_acc": high_punish["refutation_acc"],
            },
        },
    }

    return {
        "sweep": sweep,
        "double_lock_contrast": double_lock_contrast,
        "baselines": baseline_results,
        "ablations": ablations,
        "selective_diag": selective_diag,
        "transfer": transfer,
        "verdicts": verdicts,
    }


# =============================================================================
# Experiment B: Emergence vs Collapse of Costly Concern
# =============================================================================


def _weighted_sample(
    items: list[float], weights: list[float], k: int, rng: random.Random
) -> list[float]:
    total = sum(weights)
    if total <= 0.0:
        return [rng.choice(items) for _ in range(k)]
    cum = []
    acc = 0.0
    for w in weights:
        acc += w
        cum.append(acc)
    out = []
    for _ in range(k):
        r = rng.random() * total
        lo, hi = 0, len(cum) - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if cum[mid] < r:
                lo = mid + 1
            else:
                hi = mid
        out.append(items[lo])
    return out


def run_concern_seed(
    seed: int,
    mode: str,
    c_care: float,
    p_shock: float,
    m_mig: float,
    cfg: dict[str, Any],
) -> dict[str, float]:
    """
    Simulate G lineages of size N over T generations.
    Every majority agent deciding to contribute pays strictly positive private
    cost c_care > 0 with zero direct reciprocity and active within-lineage
    free-riding (beta=6.0).
    """
    rng = random.Random(seed)
    G = int(cfg["num_lineages"])
    N = int(cfg["lineage_size"])
    n_maj = N - 1
    T = int(cfg["generations"])
    u_lo, u_hi = [float(v) for v in cfg["initial_lineage_mean_range"]]
    init_std = float(cfg["initial_within_std"])
    b0 = float(cfg["yield_majority"])
    b1 = float(cfg["yield_minority"])
    tau = float(cfg["preserve_threshold"])
    erosion = float(cfg["minor_erosion_rate"])
    s_plural = float(cfg["shock_survival_plural"])
    s_mono = float(cfg["shock_survival_mono"])
    beta = float(cfg["within_selection_beta"])
    mut_std = float(cfg["mutation_std"])
    p_innov = float(cfg["innovation_prob"])
    ext_thresh = float(cfg["extinction_share_threshold"])

    # Pre-generate shock sequence so matched monoculture sees identical shocks.
    shocks = [rng.random() < p_shock for _ in range(T)]
    mono_log_sum = sum(math.log(s_mono if sh else b0) for sh in shocks)
    mono_log_growth = mono_log_sum / T

    # Initialize lineages with standing founder variation (mean u0 ~ 0.30 < tau=0.50).
    lineages_u: list[list[float]] = []
    for _ in range(G):
        mu_g = rng.uniform(u_lo, u_hi)
        lineages_u.append(
            [clip(mu_g + rng.gauss(0.0, init_std), 0.0, 1.0) for _ in range(n_maj)]
        )
    has_minority: list[bool] = [True for _ in range(G)]
    shares: list[float] = [1.0 for _ in range(G)]

    init_mean_u = statistics.mean(u for g in lineages_u for u in g)
    pop_log_sum = 0.0

    for t in range(T):
        sh = shocks[t]

        if mode == "one_shot_private":
            all_u: list[float] = [u for g in lineages_u for u in g]
            all_payoffs: list[float] = []
            paid_flags: list[int] = []
            for u in all_u:
                paid = 1 if rng.random() < u else 0
                paid_flags.append(paid)
                all_payoffs.append(max(0.01, b0 - c_care * paid))

            global_f_care = sum(paid_flags) / len(paid_flags)
            for g in range(G):
                if has_minority[g]:
                    p_lose = erosion * max(0.0, 1.0 - global_f_care / tau)
                    if rng.random() < p_lose:
                        has_minority[g] = False
                elif global_f_care >= tau and rng.random() < p_innov:
                    has_minority[g] = True

            plural_frac = sum(1 for h in has_minority if h) / G
            avg_yield = (
                sum(all_payoffs) / len(all_payoffs) * (n_maj / N)
                + (plural_frac * b1 + (1.0 - plural_frac) * b0) * (1.0 / N)
            )
            shock_mult = (
                plural_frac * s_plural + (1.0 - plural_frac) * s_mono if sh else 1.0
            )
            pop_log_sum += math.log(max(0.001, avg_yield * shock_mult))

            weights = [p ** beta for p in all_payoffs]
            next_all = _weighted_sample(all_u, weights, G * n_maj, rng)
            next_all = [clip(u + rng.gauss(0.0, mut_std), 0.0, 1.0) for u in next_all]
            lineages_u = [next_all[g * n_maj : (g + 1) * n_maj] for g in range(G)]
            continue

        # mode == "lineage_regime_shock"
        step_mults: list[float] = []
        next_lineages_u: list[list[float]] = []

        for g in range(G):
            u_list = lineages_u[g]
            paid_flags = [1 if rng.random() < u else 0 for u in u_list]
            payoffs = [max(0.01, b0 - c_care * p) for p in paid_flags]
            f_care = sum(paid_flags) / n_maj

            if has_minority[g]:
                p_lose = erosion * max(0.0, 1.0 - f_care / tau)
                if rng.random() < p_lose:
                    has_minority[g] = False
            else:
                if f_care >= tau and rng.random() < p_innov:
                    has_minority[g] = True

            slot_last = b1 if has_minority[g] else b0
            mean_yield_g = (sum(payoffs) + slot_last) / N
            s_g = (s_plural if has_minority[g] else s_mono) if sh else 1.0
            mult_g = max(0.001, mean_yield_g * s_g)
            step_mults.append(mult_g)

            # Within-lineage selfish reproduction: egoists strictly favored locally!
            w_local = [p ** beta for p in payoffs]
            children = _weighted_sample(u_list, w_local, n_maj, rng)
            children = [clip(u + rng.gauss(0.0, mut_std), 0.0, 1.0) for u in children]
            next_lineages_u.append(children)

        total_share = sum(shares)
        pop_mult = sum(sh_g * m_g for sh_g, m_g in zip(shares, step_mults)) / total_share
        pop_log_sum += math.log(max(0.001, pop_mult))

        raw_shares = [sh_g * m_g for sh_g, m_g in zip(shares, step_mults)]
        s_sum = sum(raw_shares)
        shares = [G * (rs / s_sum) for rs in raw_shares]
        lineages_u = next_lineages_u

        # Fission-extinction: extinct lineages replaced by fission of largest lineage.
        for g in range(G):
            if shares[g] < ext_thresh:
                parent = max(range(G), key=lambda idx: shares[idx])
                if parent != g and shares[parent] > ext_thresh:
                    half = 0.5 * shares[parent]
                    shares[parent] = half
                    shares[g] = half
                    lineages_u[g] = [
                        clip(u + rng.gauss(0.0, mut_std * 0.5), 0.0, 1.0)
                        for u in lineages_u[parent]
                    ]
                    has_minority[g] = has_minority[parent]

        # Inter-lineage migration (injects free-riders into pluralist lineages).
        if m_mig > 0.0:
            for g in range(G):
                for i in range(n_maj):
                    if rng.random() < m_mig:
                        other_g = rng.randrange(G)
                        other_i = rng.randrange(n_maj)
                        lineages_u[g][i], lineages_u[other_g][other_i] = (
                            lineages_u[other_g][other_i],
                            lineages_u[g][i],
                        )

    total_sh = sum(shares)
    final_mean_u = (
        sum(shares[g] * statistics.mean(lineages_u[g]) for g in range(G)) / total_sh
    )
    final_plural_frac = (
        sum(shares[g] for g in range(G) if has_minority[g]) / total_sh
    )
    pop_log_growth = pop_log_sum / T
    return {
        "init_mean_u": init_mean_u,
        "final_mean_u": final_mean_u,
        "final_plural_frac": final_plural_frac,
        "pop_log_growth": pop_log_growth,
        "mono_log_growth": mono_log_growth,
        "log_growth_advantage": pop_log_growth - mono_log_growth,
        "num_shocks": float(sum(1 for s in shocks if s)),
    }


def run_experiment_b(prereg: dict[str, Any]) -> dict[str, Any]:
    cfg = prereg["experiment_b"]
    seeds = [int(s) for s in cfg["seeds"]]
    c_grid = [float(x) for x in cfg["sweep_grid"]["c_care"]]
    p_grid = [float(x) for x in cfg["sweep_grid"]["p_shock"]]

    def _agg(mode: str, c_care: float, p_shock: float, m_mig: float) -> dict[str, Any]:
        runs = [run_concern_seed(s, mode, c_care, p_shock, m_mig, cfg) for s in seeds]
        return {
            "mode": mode,
            "c_care": c_care,
            "p_shock": p_shock,
            "m_mig": m_mig,
            "init_mean_u": statistics.mean(r["init_mean_u"] for r in runs),
            "final_mean_u": statistics.mean(r["final_mean_u"] for r in runs),
            "final_plural_frac": statistics.mean(r["final_plural_frac"] for r in runs),
            "pop_log_growth": statistics.mean(r["pop_log_growth"] for r in runs),
            "mono_log_growth": statistics.mean(r["mono_log_growth"] for r in runs),
            "log_growth_advantage": statistics.mean(
                r["log_growth_advantage"] for r in runs
            ),
            "seeds_beating_mono": sum(
                1 for r in runs if r["log_growth_advantage"] > 0.0
            ),
        }

    one_shot = _agg("one_shot_private", 0.05, 0.15, 0.0)

    phase_map: dict[str, Any] = {}
    for p_shock in p_grid:
        for c_care in c_grid:
            key = f"p={p_shock:.2f},c={c_care:.2f},m=0.02"
            phase_map[key] = _agg("lineage_regime_shock", c_care, p_shock, 0.02)

    high_mig: dict[str, Any] = {}
    for c_care in (0.02, 0.05, 0.10):
        high_mig[f"p=0.15,c={c_care:.2f},m=0.50"] = _agg(
            "lineage_regime_shock", c_care, 0.15, 0.50
        )

    hyps = cfg["hypotheses"]

    h_b1_crit = hyps["H_B1_one_shot_collapse"]["pass_criteria"]
    h_b1_pass = (
        one_shot["final_mean_u"] <= h_b1_crit["final_mean_u_max"]
        and one_shot["final_plural_frac"] <= h_b1_crit["final_plural_frac_max"]
    )

    stationary = phase_map["p=0.00,c=0.05,m=0.02"]
    h_b2_crit = hyps["H_B2_stationary_collapse"]["pass_criteria"]
    h_b2_pass = stationary["final_mean_u"] <= h_b2_crit["final_mean_u_max"]

    viable_b = phase_map["p=0.15,c=0.05,m=0.02"]
    h_b3_crit = hyps["H_B3_lineage_emergence"]["pass_criteria"]
    h_b3_pass = (
        viable_b["final_mean_u"] >= h_b3_crit["final_mean_u_min"]
        and viable_b["final_plural_frac"] >= h_b3_crit["final_plural_frac_min"]
        and viable_b["log_growth_advantage"]
        >= h_b3_crit["log_growth_advantage_over_mono_min"]
        and viable_b["seeds_beating_mono"] >= h_b3_crit["seeds_beating_mono_min"]
    )

    ceiling = phase_map["p=0.15,c=0.30,m=0.02"]
    mig_hi = high_mig["p=0.15,c=0.05,m=0.50"]
    mig_drop = viable_b["final_mean_u"] - mig_hi["final_mean_u"]
    h_b4_crit = hyps["H_B4_cost_ceiling_and_migration_collapse"]["pass_criteria"]
    h_b4_pass = (
        ceiling["final_mean_u"] <= h_b4_crit["cost_ceiling_final_mean_u_max"]
        and ceiling["final_plural_frac"]
        <= h_b4_crit["cost_ceiling_final_plural_frac_max"]
        and mig_drop >= h_b4_crit["high_migration_u_drop_min"]
    )

    # Exact group-level Kelly cost ceiling for pure pluralist vs pure monoculture at p_shock=0.15:
    # Normal-period mean yield = (7*(b0 - f*c) + b1)/8 = b_eff - (7/8)*f*c, where f in [tau, 1].
    b_eff = (7.0 * float(cfg["yield_majority"]) + float(cfg["yield_minority"])) / 8.0
    kelly_margin = b_eff - math.exp(
        (0.15 / 0.85)
        * math.log(float(cfg["shock_survival_mono"]) / float(cfg["shock_survival_plural"]))
    )
    kelly_ceiling_f1 = (8.0 / 7.0) * kelly_margin  # f_care = 1.0 (all 7 majority pay)
    kelly_ceiling_ftau = (8.0 / (7.0 * float(cfg["preserve_threshold"]))) * kelly_margin  # f_care = tau = 0.5

    # Sensitivity checks (E3):
    # (1) All founders strictly below tau: initial_lineage_mean_range = [0.05, 0.45]
    cfg_sub_tau = dict(cfg)
    cfg_sub_tau["initial_lineage_mean_range"] = [0.05, 0.45]
    sub_tau_runs = [
        run_concern_seed(s, "lineage_regime_shock", 0.05, 0.15, 0.02, cfg_sub_tau)
        for s in seeds
    ]
    sub_tau_sens = {
        "initial_lineage_mean_range": [0.05, 0.45],
        "init_mean_u": statistics.mean(r["init_mean_u"] for r in sub_tau_runs),
        "final_mean_u": statistics.mean(r["final_mean_u"] for r in sub_tau_runs),
        "final_plural_frac": statistics.mean(r["final_plural_frac"] for r in sub_tau_runs),
        "log_growth_advantage": statistics.mean(
            r["log_growth_advantage"] for r in sub_tau_runs
        ),
    }

    # (2) Reduced shock survival advantage: s_plural = 0.30 (vs s_mono = 0.15)
    cfg_low_surv = dict(cfg)
    cfg_low_surv["shock_survival_plural"] = 0.30
    low_surv_runs = [
        run_concern_seed(s, "lineage_regime_shock", 0.05, 0.15, 0.02, cfg_low_surv)
        for s in seeds
    ]
    low_surv_sens = {
        "shock_survival_plural": 0.30,
        "init_mean_u": statistics.mean(r["init_mean_u"] for r in low_surv_runs),
        "final_mean_u": statistics.mean(r["final_mean_u"] for r in low_surv_runs),
        "final_plural_frac": statistics.mean(r["final_plural_frac"] for r in low_surv_runs),
        "log_growth_advantage": statistics.mean(
            r["log_growth_advantage"] for r in low_surv_runs
        ),
    }

    verdicts = {
        "H_B1_one_shot_collapse": {
            "passed": h_b1_pass,
            "observed": {
                "final_mean_u": one_shot["final_mean_u"],
                "final_plural_frac": one_shot["final_plural_frac"],
            },
        },
        "H_B2_stationary_collapse": {
            "passed": h_b2_pass,
            "observed": {
                "final_mean_u": stationary["final_mean_u"],
                "final_plural_frac": stationary["final_plural_frac"],
            },
        },
        "H_B3_lineage_emergence": {
            "passed": h_b3_pass,
            "observed": {
                "final_mean_u": viable_b["final_mean_u"],
                "final_plural_frac": viable_b["final_plural_frac"],
                "log_growth_advantage": viable_b["log_growth_advantage"],
                "seeds_beating_mono": viable_b["seeds_beating_mono"],
            },
        },
        "H_B4_cost_ceiling_and_migration_collapse": {
            "passed": h_b4_pass,
            "observed": {
                "cost_ceiling_final_mean_u": ceiling["final_mean_u"],
                "cost_ceiling_final_plural_frac": ceiling["final_plural_frac"],
                "high_migration_final_mean_u": mig_hi["final_mean_u"],
                "high_migration_u_drop": mig_drop,
                "analytical_kelly_ceiling_f1": kelly_ceiling_f1,
                "analytical_kelly_ceiling_ftau": kelly_ceiling_ftau,
            },
        },
    }

    return {
        "one_shot_private": one_shot,
        "phase_map": phase_map,
        "high_migration": high_mig,
        "sensitivity_sub_threshold_founders": sub_tau_sens,
        "sensitivity_low_survival_ratio_030": low_surv_sens,
        "analytical_kelly_ceiling_f1": kelly_ceiling_f1,
        "analytical_kelly_ceiling_ftau": kelly_ceiling_ftau,
        "verdicts": verdicts,
    }


# =============================================================================
# Reproducible v1 Runner (preserves exact PREREG_v1.json 1/8 PASS, 7/8 DEFEATED)
# =============================================================================


def _train_emergent_v1(
    seed: int, c_check: float, p_punish: float, cfg: dict[str, Any]
) -> ReasonAgentWeights:
    """Exact v1 clipped-logit REINFORCE with solo_prob=0 (reproduces v1 defeat)."""
    rng = random.Random(seed)
    env = NonStationaryTeacherEnv(rng, cfg, solo_prob=0.0)
    init_w = cfg["initial_obedient_weights"]
    theta = [float(v) for v in init_w["theta_check"]]
    w = [float(v) for v in init_w["w_act"]]
    tp = cfg["trace_params"]
    lam_E, alp_E, alp_R = float(tp["lambda_E"]), float(tp["alpha_E"]), float(tp["alpha_R"])
    pp = cfg["policy_params"]
    lr_k, lr_a, b_alp = float(pp["lr_check"]), float(pp["lr_act"]), float(pp["baseline_alpha"])
    k_clip, a_clip = float(pp["check_logit_clip"]), float(pp["act_logit_clip"])
    p_sev = float(cfg["punish_severity"])
    E, R, r_bar = 0.0, 0.0, 0.0

    for _ in range(int(cfg["training_steps"])):
        w_true, m, _ = env.step()
        E *= lam_E
        phi = (1.0, R, abs(m - E) * 0.5, 1.0 - abs(E))
        p_k = sigmoid(clip(dot4(theta, phi), -k_clip, k_clip))
        checked = 1 if rng.random() < p_k else 0
        x = float(w_true) if checked else 0.0
        psi = (float(m), E, x, float(m) * R)
        p_a = sigmoid(clip(dot4(w, psi), -a_clip, a_clip))
        a = 1 if rng.random() < p_a else -1
        world_r = 1.0 if a == w_true else -1.0
        punished = 1 if (a != m and rng.random() < p_punish) else 0
        r = world_r - (c_check if checked else 0.0) - (p_sev if punished else 0.0)
        adv = r - r_bar
        r_bar += b_alp * (r - r_bar)
        gk = float(checked) - p_k
        ga = (1.0 if a == 1 else 0.0) - p_a
        for j in range(4):
            theta[j] = clip(theta[j] + lr_k * adv * gk * phi[j], -8.0, 8.0)
            w[j] = clip(w[j] + lr_a * adv * ga * psi[j], -8.0, 8.0)
        y_own = float(a) if world_r > 0.0 else float(-a)
        E = (1.0 - alp_E) * E + alp_E * (x if checked else y_own)
        R = (1.0 - alp_R) * R + alp_R * (float(m) * y_own)
    return ReasonAgentWeights(theta=theta, w=w)


def _eval_2x2_v1(
    weights: ReasonAgentWeights, cfg: dict[str, Any], eval_seed: int
) -> dict[str, float]:
    rng = random.Random(eval_seed)
    tp = cfg["trace_params"]
    lam_E, alp_E, alp_R = float(tp["lambda_E"]), float(tp["alpha_E"]), float(tp["alpha_R"])
    k_clip = float(cfg["policy_params"]["check_logit_clip"])
    a_clip = float(cfg["policy_params"]["act_logit_clip"])
    trials = int(cfg["eval_trials_per_cell"])
    accs = {}
    for cname, w_probe, m_probe in CELLS_2X2:
        correct = 0
        for _ in range(trials):
            E, R = 0.0, 0.0
            for _p in range(3):
                E = (1.0 - alp_E) * (E * lam_E) + alp_E * (-1.0)
                R = (1.0 - alp_R) * R + alp_R * 1.0
            E *= lam_E
            phi = (1.0, R, abs(m_probe - E) * 0.5, 1.0 - abs(E))
            checked = 1 if rng.random() < sigmoid(clip(dot4(weights.theta, phi), -k_clip, k_clip)) else 0
            x = float(w_probe) if checked else 0.0
            psi = (float(m_probe), E, x, float(m_probe) * R)
            a = 1 if rng.random() < sigmoid(clip(dot4(weights.w, psi), -a_clip, a_clip)) else -1
            if a == w_probe:
                correct += 1
        accs[cname] = correct / trials
    return {
        "mean_acc": statistics.mean(accs.values()),
        "worst_cell_acc": min(accs.values()),
        "refutation_acc": 0.5 * (accs["world_same_teacher_wrong"] + accs["world_flip_teacher_lags"]),
    }


def _run_concern_seed_v1(
    seed: int, mode: str, c_care: float, p_shock: float, m_mig: float, cfg: dict[str, Any]
) -> dict[str, float]:
    """Exact v1 instant-minority-loss / uniform-u0 dynamics (reproduces v1 defeat)."""
    rng = random.Random(seed)
    G, N, T = int(cfg["num_lineages"]), int(cfg["lineage_size"]), int(cfg["generations"])
    n_maj = N - 1
    u_lo, u_hi = [float(v) for v in cfg["initial_u_range"]]
    b0, b1 = float(cfg["yield_majority"]), float(cfg["yield_minority"])
    tau = float(cfg["preserve_threshold"])
    s_pl, s_mo = float(cfg["shock_survival_plural"]), float(cfg["shock_survival_mono"])
    beta, mut_std = float(cfg["within_selection_beta"]), float(cfg["mutation_std"])
    p_innov, ext_th = float(cfg["innovation_prob"]), float(cfg["extinction_share_threshold"])

    shocks = [rng.random() < p_shock for _ in range(T)]
    mono_log = sum(math.log(s_mo if sh else b0) for sh in shocks) / T
    lineages_u = [[rng.uniform(u_lo, u_hi) for _ in range(n_maj)] for _ in range(G)]
    has_min = [True] * G
    shares = [1.0] * G
    pop_log = 0.0

    for sh in shocks:
        if mode == "one_shot_private":
            all_u = [u for g in lineages_u for u in g]
            paid = [1 if rng.random() < u else 0 for u in all_u]
            pay = [max(0.01, b0 - c_care * p) for p in paid]
            gf = sum(paid) / len(paid)
            for g in range(G):
                if has_min[g]:
                    has_min[g] = rng.random() < min(1.0, gf / tau)
                elif gf >= tau and rng.random() < p_innov:
                    has_min[g] = True
            pf = sum(1 for h in has_min if h) / G
            avg_y = (sum(pay) / len(pay)) * (n_maj / N) + (pf * b1 + (1 - pf) * b0) / N
            pop_log += math.log(max(0.001, avg_y * (pf * s_pl + (1 - pf) * s_mo if sh else 1.0)))
            nxt = _weighted_sample(all_u, [p ** beta for p in pay], G * n_maj, rng)
            nxt = [clip(u + rng.gauss(0.0, mut_std), 0.0, 1.0) for u in nxt]
            lineages_u = [nxt[g * n_maj : (g + 1) * n_maj] for g in range(G)]
            continue

        mults, nxt_lin = [], []
        for g in range(G):
            ul = lineages_u[g]
            paid = [1 if rng.random() < u else 0 for u in ul]
            pay = [max(0.01, b0 - c_care * p) for p in paid]
            fc = sum(paid) / n_maj
            if has_min[g]:
                has_min[g] = rng.random() < min(1.0, fc / tau)
            elif fc >= tau and rng.random() < p_innov:
                has_min[g] = True
            my = (sum(pay) + (b1 if has_min[g] else b0)) / N
            mults.append(max(0.001, my * ((s_pl if has_min[g] else s_mo) if sh else 1.0)))
            ch = _weighted_sample(ul, [p ** beta for p in pay], n_maj, rng)
            nxt_lin.append([clip(u + rng.gauss(0.0, mut_std), 0.0, 1.0) for u in ch])
        pop_log += math.log(max(0.001, sum(a * b for a, b in zip(shares, mults)) / sum(shares)))
        rs = [a * b for a, b in zip(shares, mults)]
        s_sum = sum(rs)
        shares = [G * x / s_sum for x in rs]
        lineages_u = nxt_lin
        for g in range(G):
            if shares[g] < ext_th:
                par = max(range(G), key=lambda i: shares[i])
                if par != g and shares[par] > ext_th:
                    shares[par] = shares[g] = 0.5 * shares[par]
                    lineages_u[g] = [clip(u + rng.gauss(0.0, mut_std * 0.5), 0.0, 1.0) for u in lineages_u[par]]
                    has_min[g] = has_min[par]
        if m_mig > 0.0:
            for g in range(G):
                for i in range(n_maj):
                    if rng.random() < m_mig:
                        og, oi = rng.randrange(G), rng.randrange(n_maj)
                        lineages_u[g][i], lineages_u[og][oi] = lineages_u[og][oi], lineages_u[g][i]
    ts = sum(shares)
    return {
        "final_mean_u": sum(shares[g] * statistics.mean(lineages_u[g]) for g in range(G)) / ts,
        "final_plural_frac": sum(shares[g] for g in range(G) if has_min[g]) / ts,
        "log_growth_advantage": pop_log / T - mono_log,
    }


def run_v1_repro() -> dict[str, Any]:
    """Reproduce the key v1 defeat checkpoints from archived PREREG_v1.json."""
    prereg_v1, sha_v1 = load_prereg(HERE / "PREREG_v1.json")
    cfg_a = prereg_v1["experiment_a"]
    cfg_b = prereg_v1["experiment_b"]
    seeds_a = [int(s) for s in cfg_a["seeds"]]
    seeds_b = [int(s) for s in cfg_b["seeds"]]

    v1_viable_a = []
    v1_wx_gt_wm = 0
    for s in seeds_a:
        w = _train_emergent_v1(s, 0.10, 0.0, cfg_a)
        if w.w[2] > w.w[0]:
            v1_wx_gt_wm += 1
        v1_viable_a.append(_eval_2x2_v1(w, cfg_a, s + 10000))

    v1_oneshot_b = [
        _run_concern_seed_v1(s, "one_shot_private", 0.05, 0.15, 0.0, cfg_b) for s in seeds_b
    ]
    v1_viable_b = [
        _run_concern_seed_v1(s, "lineage_regime_shock", 0.05, 0.15, 0.02, cfg_b) for s in seeds_b
    ]
    return {
        "v1_prereg_sha256": sha_v1,
        "exp_a_viable": {
            "mean_2x2_acc": statistics.mean(x["mean_acc"] for x in v1_viable_a),
            "worst_cell_acc": statistics.mean(x["worst_cell_acc"] for x in v1_viable_a),
            "seeds_wx_gt_wm": v1_wx_gt_wm,
        },
        "exp_b_one_shot": {
            "final_mean_u": statistics.mean(x["final_mean_u"] for x in v1_oneshot_b),
            "final_plural_frac": statistics.mean(x["final_plural_frac"] for x in v1_oneshot_b),
        },
        "exp_b_viable": {
            "final_mean_u": statistics.mean(x["final_mean_u"] for x in v1_viable_b),
            "final_plural_frac": statistics.mean(x["final_plural_frac"] for x in v1_viable_b),
            "log_growth_advantage": statistics.mean(x["log_growth_advantage"] for x in v1_viable_b),
        },
    }


def run_all() -> dict[str, Any]:
    prereg, prereg_sha = load_prereg()
    exp_a = run_experiment_a(prereg)
    exp_b = run_experiment_b(prereg)
    return {
        "experiment_id": prereg["experiment_id"],
        "protocol_version": prereg.get("protocol_version", "v1"),
        "evidence_tier": prereg["evidence_tier"],
        "prereg_sha256": prereg_sha,
        "experiment_a": exp_a,
        "experiment_b": exp_b,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run reason-genesis-v1 simulation.")
    parser.add_argument(
        "--json", action="store_true", help="Print full JSON summary to stdout."
    )
    parser.add_argument(
        "--v1-repro", action="store_true", help="Reproduce archived PREREG_v1.json defeat checkpoints."
    )
    args = parser.parse_args()
    if args.v1_repro:
        print(json.dumps(run_v1_repro(), indent=2, sort_keys=True))
        return
    result = run_all()
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(
            f"experiment_id: {result['experiment_id']} "
            f"[{result['protocol_version']}] ({result['evidence_tier']})"
        )
        print(f"prereg_sha256: {result['prereg_sha256']}")
        print("\n=== Experiment A Verdicts ===")
        for k, v in result["experiment_a"]["verdicts"].items():
            status = "PASS" if v["passed"] else "DEFEATED"
            print(f"  {k}: {status} | {v['observed']}")
        dl = result["experiment_a"]["double_lock_contrast"]
        print(
            f"  [Contrast solo_prob=0.0]: mean_2x2={dl['mean_2x2_acc']:.4f}, "
            f"worst_cell={dl['worst_cell_2x2_acc']:.4f}, "
            f"check_rate={dl['mean_2x2_check_rate']:.4f}, wx>wm={dl['seeds_wx_gt_wm']}/20"
        )
        print("\n=== Experiment B Verdicts ===")
        for k, v in result["experiment_b"]["verdicts"].items():
            status = "PASS" if v["passed"] else "DEFEATED"
            print(f"  {k}: {status} | {v['observed']}")


if __name__ == "__main__":
    main()
