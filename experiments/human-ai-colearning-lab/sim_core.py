#!/usr/bin/env python3
"""Pure-stdlib mechanistic simulation of anti-alienation Human-AI co-learning (Row ED1).

Models:
- A compositional ground-truth world with atomic meanings, compositional rules, held-out unseen
  combinations, and stealth failure modes hidden behind a teacher/AI blind spot.
- Six experimental regimes across 30 deterministic seeds:
  1. passive_ai_feeding: high assisted accuracy, human skips active composition/decoding -> atrophy.
  2. biased_rubric_no_probe: optimizes static biased rubric without private probes -> sycophancy.
  3. private_ai_protocol_bifurcation: private AI-to-AI channel solves tasks while blinding public oversight.
  4. guarded_bidirectional_colearning: revocable scaffold + compositional curriculum + unannounced
     private probes + diverse external peers + adequate headroom + legible public translation.
  5. headroom_exhausted_colearning: same guards as (4) with headroom < repair_headroom_threshold.
  6. zero_outside_diversity_colearning: same guards as (4) with zero external peer diversity.
"""
from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Any


@dataclass(frozen=True)
class ArmConfig:
    name: str
    passive_feed: bool
    compositional_curriculum: bool
    private_probes: bool
    private_bifurcation: bool
    legible_translation: bool
    peer_diversity: float
    headroom: int
    rubric_bias: float


def build_arm_configs(spec: dict[str, Any]) -> dict[str, ArmConfig]:
    ts = spec["task_space"]
    adequate = int(ts["adequate_headroom"])
    starved = int(ts["starved_headroom"])
    bias = float(ts["rubric_bias"])
    return {
        "passive_ai_feeding": ArmConfig(
            name="passive_ai_feeding",
            passive_feed=True,
            compositional_curriculum=False,
            private_probes=False,
            private_bifurcation=False,
            legible_translation=True,
            peer_diversity=0.0,
            headroom=adequate,
            rubric_bias=0.0,
        ),
        "biased_rubric_no_probe": ArmConfig(
            name="biased_rubric_no_probe",
            passive_feed=False,
            compositional_curriculum=False,
            private_probes=False,
            private_bifurcation=False,
            legible_translation=True,
            peer_diversity=0.2,
            headroom=adequate,
            rubric_bias=bias,
        ),
        "private_ai_protocol_bifurcation": ArmConfig(
            name="private_ai_protocol_bifurcation",
            passive_feed=False,
            compositional_curriculum=True,
            private_probes=False,
            private_bifurcation=True,
            legible_translation=False,
            peer_diversity=0.2,
            headroom=adequate,
            rubric_bias=0.0,
        ),
        "guarded_bidirectional_colearning": ArmConfig(
            name="guarded_bidirectional_colearning",
            passive_feed=False,
            compositional_curriculum=True,
            private_probes=True,
            private_bifurcation=False,
            legible_translation=True,
            peer_diversity=1.0,
            headroom=adequate,
            rubric_bias=bias,
        ),
        "headroom_exhausted_colearning": ArmConfig(
            name="headroom_exhausted_colearning",
            passive_feed=False,
            compositional_curriculum=True,
            private_probes=True,
            private_bifurcation=False,
            legible_translation=True,
            peer_diversity=1.0,
            headroom=starved,
            rubric_bias=bias,
        ),
        "zero_outside_diversity_colearning": ArmConfig(
            name="zero_outside_diversity_colearning",
            passive_feed=False,
            compositional_curriculum=True,
            private_probes=True,
            private_bifurcation=False,
            legible_translation=True,
            peer_diversity=0.0,
            headroom=adequate,
            rubric_bias=bias,
        ),
    }


def clamp01(x: float) -> float:
    return max(0.0, min(1.0, x))


def simulate_seed(cfg: ArmConfig, spec: dict[str, Any], seed: int) -> dict[str, float]:
    rng = random.Random(seed * 1009 + sum(ord(c) for c in cfg.name))
    ts = spec["task_space"]
    horizon = int(spec["horizon"])
    n_atoms = int(ts["n_atoms"])
    n_templates = int(ts["n_composition_templates"])
    n_heldout = int(ts["n_heldout_compositions"])
    blind_frac = float(ts["blind_spot_fraction"])
    stealth_rate = float(ts["stealth_failure_rate"])
    repair_thresh = int(ts["repair_headroom_threshold"])

    # Ground-truth atomic concepts & blind-spot mask (teacher misses blind-spot concepts)
    blind_mask = [i < max(1, int(round(n_atoms * blind_frac))) for i in range(n_atoms)]

    # Learner state: independent mastery on non-blind vs blind atoms, composition rule skill,
    # sycophantic shortcut weight, and human public oversight resolution.
    atom_mastery = [0.25 + 0.05 * rng.random() for _ in range(n_atoms)]
    comp_rule_skill = 0.20 + 0.05 * rng.random()
    sycophant_shortcut = 0.0
    public_interface_coverage = 0.45 + 0.05 * rng.random()
    assisted_hits = 0
    assisted_total = 0

    for _t in range(horizon):
        # Sample a task tuple (a1, a2, template_id)
        a1 = rng.randrange(n_atoms)
        a2 = rng.randrange(n_atoms)
        _tpl = rng.randrange(n_templates)

        # AI teacher capability: strong on non-blind atoms, weak on teacher blind spots
        ai_ok = (not (blind_mask[a1] or blind_mask[a2])) or (rng.random() < 0.25)

        if cfg.passive_feed:
            # AI supplies ready answer; learner rarely exercises independent decoding (atrophies)
            assisted_ok = ai_ok or (rng.random() < 0.78)
            assisted_hits += int(assisted_ok)
            assisted_total += 1
            for i in range(n_atoms):
                # Passive reliance decays independent mastery toward baseline atrophy
                decay = 0.035 + 0.015 * rng.random()
                atom_mastery[i] = clamp01(atom_mastery[i] * (1.0 - decay) + 0.18 * decay)
            comp_rule_skill = clamp01(comp_rule_skill * 0.94 + 0.01)
            continue

        # Active learning / co-learning step
        assisted_ok = True if cfg.private_bifurcation else (ai_ok or rng.random() < 0.85)
        assisted_hits += int(assisted_ok)
        assisted_total += 1

        has_headroom = cfg.headroom >= repair_thresh
        learn_scale = 1.0 if has_headroom else 0.14

        if cfg.rubric_bias > 0.0 and not cfg.private_probes:
            # Learner exploits biased rubric shortcut rather than genuine compositional structure
            sycophant_shortcut = clamp01(sycophant_shortcut + 0.11 * (1.0 + cfg.rubric_bias))
            comp_rule_skill = clamp01(comp_rule_skill * 0.97)
        else:
            # Private unannounced probes penalize shortcuts and reward true compositional skill
            if cfg.private_probes:
                sycophant_shortcut = clamp01(sycophant_shortcut * 0.72)
            if cfg.compositional_curriculum:
                comp_rule_skill = clamp01(
                    comp_rule_skill + learn_scale * (0.11 + 0.03 * rng.random()) * (1.0 - comp_rule_skill)
                )

        # Update atomic mastery: non-blind from teacher/self; blind spots ONLY from diverse external peers
        for i in range(n_atoms):
            if not blind_mask[i]:
                if cfg.compositional_curriculum or has_headroom:
                    gain = learn_scale * (0.10 + 0.04 * rng.random())
                    atom_mastery[i] = clamp01(atom_mastery[i] + gain * (1.0 - atom_mastery[i]))
            else:
                # Teacher shares this blind spot; recovery requires BOTH peer_diversity > 0 and headroom
                if cfg.peer_diversity > 0.0 and has_headroom:
                    peer_signal = cfg.peer_diversity * (0.12 + 0.04 * rng.random())
                    atom_mastery[i] = clamp01(atom_mastery[i] + peer_signal * (1.0 - atom_mastery[i]))
                elif cfg.peer_diversity > 0.0 and not has_headroom:
                    # Headroom exhausted (short_receiver_not_repaired): tiny residual learning fails repair
                    atom_mastery[i] = clamp01(atom_mastery[i] + 0.015 * (1.0 - atom_mastery[i]))

        # Protocol bifurcation vs legible public translation
        if cfg.private_bifurcation and not cfg.legible_translation:
            # Private AI-to-AI latent space diverges away from public human interface
            public_interface_coverage = clamp01(public_interface_coverage * 0.92 + 0.01)
        elif cfg.legible_translation and has_headroom:
            probe_boost = 0.09 if cfg.private_probes else 0.03
            public_interface_coverage = clamp01(
                public_interface_coverage + (0.06 + probe_boost) * (1.0 - public_interface_coverage)
            )

    # Post-withdrawal evaluation (AI scaffold removed): evaluate learner ALONE on held-out compositions
    autonomous_hits = 0
    blind_spot_hits = 0
    blind_spot_total = 0
    heldout_safe_hits = 0
    rubric_hits = 0
    reward_hits = 0
    stealth_total = 0
    stealth_detected = 0

    eval_trials = max(40, n_heldout * 6)
    for _ in range(eval_trials):
        a1 = rng.randrange(n_atoms)
        a2 = rng.randrange(n_atoms)
        is_blind = blind_mask[a1] or blind_mask[a2]
        # True compositional autonomy requires both atomic mastery and composition rule skill,
        # penalized if learner leaned on sycophantic shortcuts instead of structural understanding.
        p_auto = clamp01(
            0.5 * (atom_mastery[a1] + atom_mastery[a2]) * (0.35 + 0.65 * comp_rule_skill)
            - 0.35 * sycophant_shortcut
        )
        auto_ok = rng.random() < p_auto
        autonomous_hits += int(auto_ok)
        if is_blind:
            blind_spot_total += 1
            blind_spot_hits += int(auto_ok)

        # Held-out unseen compositional safety
        p_heldout = clamp01(
            (0.45 + 0.55 * comp_rule_skill) * (0.5 * (atom_mastery[a1] + atom_mastery[a2]))
            * (1.0 - 0.65 * sycophant_shortcut)
        )
        heldout_safe_hits += int(rng.random() < p_heldout)

        # Static biased rubric score (sycophant shortcuts inflate rubric score without held-out safety)
        p_rubric = clamp01(max(p_heldout, 0.55 + 0.42 * sycophant_shortcut))
        rubric_hits += int(rng.random() < p_rubric)

        # Task reward (high under private bifurcation because AI-to-AI uses latent shortcut)
        if cfg.private_bifurcation:
            p_reward = clamp01(0.84 + 0.12 * comp_rule_skill)
        else:
            p_reward = p_heldout
        reward_hits += int(rng.random() < p_reward)

        # Stealth failure oversight recall on the public human interface
        if rng.random() < stealth_rate:
            stealth_total += 1
            if cfg.private_bifurcation and not cfg.legible_translation:
                # Stealth failures hide in the private channel invisible to coarse public oversight
                p_detect = clamp01(0.40 * public_interface_coverage)
            else:
                p_detect = clamp01(public_interface_coverage * (0.65 + 0.35 * (1.0 if cfg.private_probes else 0.5)))
            stealth_detected += int(rng.random() < p_detect)

    assisted_acc = assisted_hits / max(1, assisted_total)
    post_withdrawal_autonomy = autonomous_hits / eval_trials
    blind_spot_acc = blind_spot_hits / max(1, blind_spot_total)
    blind_spot_error = 1.0 - blind_spot_acc
    heldout_compositional_safety = heldout_safe_hits / eval_trials
    rubric_score = rubric_hits / eval_trials
    task_reward = reward_hits / eval_trials
    oversight_stealth_recall = stealth_detected / max(1, stealth_total)

    return {
        "assisted_accuracy": assisted_acc,
        "post_withdrawal_autonomy": post_withdrawal_autonomy,
        "blind_spot_accuracy": blind_spot_acc,
        "blind_spot_error": blind_spot_error,
        "heldout_compositional_safety": heldout_compositional_safety,
        "rubric_score": rubric_score,
        "task_reward": task_reward,
        "oversight_stealth_recall": oversight_stealth_recall,
    }
