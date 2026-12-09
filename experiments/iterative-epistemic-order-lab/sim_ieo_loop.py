#!/usr/bin/env python3
"""Pure-Python simulator for Iterative Epistemic Order Genesis (IEO1).

Implements the coupled reflexive loop over `(M_t, <=_t, B_t)`:
  - `M_t`: epistemic structural model (support, causal weights, OPEN_LOCUS vs DOGMA_SEALED)
  - `<=_t`: preference order (myopicOrder -> VetoGuardedOrder)
  - `B_t`: adaptive membrane (unshieldedMembrane -> semipermeableMembrane)
with 4-channel feedback `(immediate_yield, delayed_substrate_signal, prediction_residual, partner_feedback)`
and hierarchical interventional probes (`1-coord -> 2-coord -> 3-coord`).

Pure Python 3 stdlib, deterministic seeds, zero bare asserts.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from itertools import combinations
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple


@dataclass
class FeedbackSignal:
    """Four-channel feedback observed by an iterative epistemic agent."""

    immediate_yield: float
    delayed_substrate_signal: float
    prediction_residual: float
    partner_feedback: Dict[int, float]


@dataclass
class EpistemicState:
    """Evolving `(M_t, <=_t, B_t)` initialized blind, myopic, and unshielded."""

    d_channels: int
    locus_open: bool = True
    order_mode: str = "myopic"
    membrane_mode: str = "unshielded"
    support: set = field(default_factory=set)
    weights: List[float] = field(default_factory=list)
    blocked_channels: set = field(default_factory=set)
    sustainer_channels: set = field(default_factory=set)
    n_on: List[int] = field(default_factory=list)
    sum_on: List[float] = field(default_factory=list)
    n_off: List[int] = field(default_factory=list)
    sum_off: List[float] = field(default_factory=list)
    n_on_sq: List[float] = field(default_factory=list)
    n_off_sq: List[float] = field(default_factory=list)
    attr_score: List[float] = field(default_factory=list)
    evidence: List[float] = field(default_factory=list)
    low_res_streak: int = 0
    probing_active: bool = True

    def __post_init__(self) -> None:
        if not self.weights:
            self.weights = [0.0] * self.d_channels
        if not self.n_on:
            self.n_on = [0] * self.d_channels
        if not self.sum_on:
            self.sum_on = [0.0] * self.d_channels
        if not self.n_off:
            self.n_off = [0] * self.d_channels
        if not self.sum_off:
            self.sum_off = [0.0] * self.d_channels
        if not self.n_on_sq:
            self.n_on_sq = [0.0] * self.d_channels
        if not self.n_off_sq:
            self.n_off_sq = [0.0] * self.d_channels
        if not self.attr_score:
            self.attr_score = [0.0] * self.d_channels
        if not self.evidence:
            self.evidence = [0.0] * self.d_channels

    def reset_attribution(self) -> None:
        """Reset attribution accumulators when OPEN_LOCUS re-opens understanding."""
        self.n_on = [0] * self.d_channels
        self.sum_on = [0.0] * self.d_channels
        self.n_off = [0] * self.d_channels
        self.sum_off = [0.0] * self.d_channels
        self.n_on_sq = [0.0] * self.d_channels
        self.n_off_sq = [0.0] * self.d_channels
        self.attr_score = [0.0] * self.d_channels
        self.evidence = [0.0] * self.d_channels
        self.support.clear()
        self.weights = [0.0] * self.d_channels
        self.blocked_channels.clear()
        self.sustainer_channels.clear()
        self.order_mode = "myopic"
        self.membrane_mode = "unshielded"
        self.probing_active = True


def select_action_with_order_membrane(
    state: EpistemicState,
    observed_yields: Sequence[float],
    rng: random.Random,
    random_baseline: bool = False,
) -> List[int]:
    """Select binary channel vector using `(<=_t, B_t)` without pre-given labels."""
    d = state.d_channels
    if random_baseline:
        return [1 if rng.random() < 0.5 else 0 for _ in range(d)]

    action = [0] * d
    # Membrane B_t strictly filters identified blocked_channels unless reset by OPEN_LOCUS.
    for c in range(d):
        if c in state.blocked_channels:
            action[c] = 0
        elif c in state.sustainer_channels:
            action[c] = 1
        elif state.probing_active and state.locus_open:
            action[c] = 1 if rng.random() < 0.5 else 0
        else:
            action[c] = 1 if rng.random() < 0.35 else 0

    # Order <=_t: myopic picks top immediate yield unblocked channel; veto_guarded keeps sustainers.
    if state.order_mode == "myopic" and not (state.probing_active and state.locus_open):
        candidates = [c for c in range(d) if c not in state.blocked_channels]
        if candidates:
            top_c = max(candidates, key=lambda idx: observed_yields[idx])
            action[top_c] = 1
    elif state.order_mode == "veto_guarded":
        for c in state.sustainer_channels:
            if c not in state.blocked_channels:
                action[c] = 1
        for c in state.blocked_channels:
            action[c] = 0
    return action


def learn_weights_in_support(
    state: EpistemicState,
    prev_action: Sequence[int],
    residual: float,
    lr: float = 0.25,
) -> None:
    """Learning: calibrate weights strictly inside fixed structural support M_t."""
    if not state.support:
        return
    for c in state.support:
        if prev_action[c] == 1:
            state.weights[c] += lr * residual


def understand_and_revise_insight(
    state: EpistemicState,
    prev_action: Sequence[int],
    delayed_signal: float,
    residual: float,
    id_rate: float,
    residual_thresh: float,
    evidence_thresh: float,
) -> None:
    """Understanding & Insight: residual triggers structural attribution and revises `(<=_t, B_t)`."""
    if not state.locus_open:
        return

    if abs(residual) <= residual_thresh:
        state.low_res_streak += 1
        if state.low_res_streak >= 6 and (state.blocked_channels or state.sustainer_channels):
            state.probing_active = False
        return

    state.low_res_streak = 0
    # Re-open exploratory probing if converged model suddenly faces high residual.
    if not state.probing_active and abs(residual) > 2.0 * residual_thresh:
        state.reset_attribution()

    for c in range(state.d_channels):
        if c in state.support:
            continue
        if prev_action[c] == 1:
            state.n_on[c] += 1
            state.sum_on[c] += residual
            state.n_on_sq[c] += residual * residual
        else:
            state.n_off[c] += 1
            state.sum_off[c] += residual
            state.n_off_sq[c] += residual * residual

        if state.n_on[c] >= 4 and state.n_off[c] >= 4:
            mean_on = state.sum_on[c] / state.n_on[c]
            mean_off = state.sum_off[c] / state.n_off[c]
            var_on = max(0.0, state.n_on_sq[c] / state.n_on[c] - mean_on * mean_on)
            var_off = max(0.0, state.n_off_sq[c] / state.n_off[c] - mean_off * mean_off)
            se = math.sqrt(var_on / max(1, state.n_on[c] - 1) + var_off / max(1, state.n_off[c] - 1) + 1e-9)
            diff = mean_on - mean_off
            t_stat = abs(diff) / se
            state.attr_score[c] = diff
            min_n = min(state.n_on[c], state.n_off[c])
            state.evidence[c] = id_rate * min_n * abs(diff)

            if state.evidence[c] >= evidence_thresh and t_stat >= 2.2 and abs(diff) >= 0.14:
                state.support.add(c)
                state.weights[c] = diff
                if diff <= -0.20:
                    state.blocked_channels.add(c)
                    state.sustainer_channels.discard(c)
                elif diff >= 0.14:
                    state.sustainer_channels.add(c)
                    state.blocked_channels.discard(c)

    if state.blocked_channels or state.sustainer_channels:
        state.order_mode = "veto_guarded"
        state.membrane_mode = "semipermeable"


def run_h1_trial(seed: int, arm: str, cfg: dict) -> dict:
    """IEO_H1: De novo bootstrap from blind/myopic/unshielded start vs baselines & slow wall."""
    rng = random.Random(seed)
    d = cfg["d_channels"]
    perm = list(range(d))
    rng.shuffle(perm)
    predator = perm[0]
    sustainers = set(perm[1 : 1 + cfg["n_sustainers"]])

    if arm == "ieo_fast_bootstrap":
        id_rate = cfg["fast_id_rate"]
        delay = cfg["fast_delay"]
        adaptive = True
        random_base = False
    elif arm == "ieo_slow_extinction":
        id_rate = cfg["slow_id_rate"]
        delay = cfg["slow_delay"]
        adaptive = True
        random_base = False
    elif arm == "static_myopic_baseline":
        id_rate = 0.0
        delay = cfg["fast_delay"]
        adaptive = False
        random_base = False
    elif arm == "blind_random_baseline":
        id_rate = 0.0
        delay = cfg["fast_delay"]
        adaptive = False
        random_base = True
    else:
        raise ValueError(f"Unknown H1 arm: {arm}")

    state = EpistemicState(d_channels=d, locus_open=True)
    if not adaptive:
        state.probing_active = False

    reserve = float(cfg["init_reserve"])
    floor = float(cfg["floor"])
    max_res = float(cfg["max_reserve"])
    action_history: List[List[int]] = []
    collapsed = False
    collapse_step: Optional[int] = None

    for t in range(cfg["horizon"]):
        yields = [rng.gauss(0.0, cfg["nuisance_yield_sd"]) for _ in range(d)]
        yields[predator] = cfg["predator_yield"]
        for s in sustainers:
            yields[s] = -cfg["sustainer_cost"]

        action = select_action_with_order_membrane(state, yields, rng, random_baseline=random_base)
        action_history.append(action)

        delayed_signal = 0.0
        if t >= delay:
            prev_a = action_history[t - delay]
            if prev_a[predator] == 1:
                delayed_signal -= cfg["predator_drain"]
            for s in sustainers:
                if prev_a[s] == 1:
                    delayed_signal += cfg["sustainer_gain"]
            delayed_signal += rng.gauss(0.0, 0.02)

            predicted = sum(state.weights[c] * prev_a[c] for c in state.support)
            residual = delayed_signal - predicted

            if adaptive:
                learn_weights_in_support(state, prev_a, residual)
                understand_and_revise_insight(
                    state,
                    prev_a,
                    delayed_signal,
                    residual,
                    id_rate=id_rate,
                    residual_thresh=cfg["residual_thresh"],
                    evidence_thresh=cfg["evidence_thresh"],
                )

        reserve = min(max_res, reserve + delayed_signal - cfg["basal_cost"])
        if reserve < floor:
            collapsed = True
            collapse_step = t
            break

    pred_blocked = 1.0 if predator in state.blocked_channels else 0.0
    sust_kept = sum(1 for s in sustainers if s in state.sustainer_channels) / len(sustainers)
    order_acc = 0.5 * (pred_blocked + sust_kept) if state.order_mode == "veto_guarded" else 0.0

    return {
        "survived": 0.0 if collapsed else 1.0,
        "final_reserve": max(0.0, reserve),
        "order_accuracy": order_acc,
        "collapse_step": collapse_step,
        "order_mode": state.order_mode,
        "membrane_mode": state.membrane_mode,
    }


def _sample_parity_signal(
    rng: random.Random,
    d: int,
    fixed: Dict[int, int],
    target_indices: Sequence[int],
    amplitude: float,
    noise_sd: float,
) -> Tuple[List[int], float]:
    """Generate binary vector with `fixed` intervened coordinates and parity signal."""
    z = [fixed[i] if i in fixed else (1 if rng.random() < 0.5 else -1) for i in range(d)]
    prod = 1
    for idx in target_indices:
        prod *= z[idx]
    y = amplitude * prod + rng.gauss(0.0, noise_sd)
    return z, y


def _probe_single_coords(
    rng: random.Random,
    d: int,
    target_indices: Sequence[int],
    amplitude: float,
    noise_sd: float,
    n_trials: int,
    z_sig_thresh: float,
) -> Tuple[List[int], float]:
    """Run 1-coordinate interventions `do(z_k = +1)` vs `do(z_k = -1)`."""
    discovered: List[int] = []
    sq_res = 0.0
    count = 0
    for k in range(d):
        pos_vals: List[float] = []
        neg_vals: List[float] = []
        for _ in range(n_trials):
            _, yp = _sample_parity_signal(rng, d, {k: 1}, target_indices, amplitude, noise_sd)
            _, yn = _sample_parity_signal(rng, d, {k: -1}, target_indices, amplitude, noise_sd)
            pos_vals.append(yp)
            neg_vals.append(yn)
            sq_res += yp * yp + yn * yn
            count += 2
        mp = sum(pos_vals) / n_trials
        mn = sum(neg_vals) / n_trials
        vp = sum((v - mp) ** 2 for v in pos_vals) / max(1, n_trials - 1)
        vn = sum((v - mn) ** 2 for v in neg_vals) / max(1, n_trials - 1)
        se = math.sqrt((vp + vn) / n_trials + 1e-12)
        if abs(mp - mn) > z_sig_thresh * se:
            discovered.append(k)
    return discovered, sq_res / max(1, count)


def _probe_pairs(
    rng: random.Random,
    d: int,
    target_indices: Sequence[int],
    amplitude: float,
    noise_sd: float,
    n_trials: int,
    z_sig_thresh: float,
) -> Tuple[Optional[Tuple[int, int]], float]:
    """Run balanced 2-coordinate pair interventions contrasting parity +1 vs -1."""
    best_pair: Optional[Tuple[int, int]] = None
    best_z = 0.0
    half = max(2, n_trials // 2)
    residual_mses: List[float] = []

    for i, j in combinations(range(d), 2):
        pos_vals: List[float] = []
        neg_vals: List[float] = []
        for idx in range(half):
            s = 1 if idx % 2 == 0 else -1
            _, yp = _sample_parity_signal(rng, d, {i: s, j: s}, target_indices, amplitude, noise_sd)
            _, yn = _sample_parity_signal(rng, d, {i: s, j: -s}, target_indices, amplitude, noise_sd)
            pos_vals.append(yp)
            neg_vals.append(yn)
        mp = sum(pos_vals) / half
        mn = sum(neg_vals) / half
        vp = sum((v - mp) ** 2 for v in pos_vals) / max(1, half - 1)
        vn = sum((v - mn) ** 2 for v in neg_vals) / max(1, half - 1)
        se = math.sqrt((vp + vn) / half + 1e-12)
        z_stat = abs(mp - mn) / se
        residual_mses.append(0.5 * (vp + vn))
        if z_stat > z_sig_thresh and z_stat > best_z:
            best_z = z_stat
            best_pair = (i, j)

    min_mse = min(residual_mses) if residual_mses else 1.0
    return best_pair, min_mse


def run_h2_trial(seed: int, arm: str, cfg: dict) -> dict:
    """IEO_H2: Pair-probe escape from `c0 + c1 > 0` coupled interference entanglement."""
    rng = random.Random(seed)
    d = cfg["d_channels"]
    pair = tuple(sorted(rng.sample(range(d), 2)))
    amplitude = cfg["c0"] + cfg["c1"]
    noise_sd = cfg["noise_sd"]

    disc_1, mse_1 = _probe_single_coords(
        rng, d, pair, amplitude, noise_sd, cfg["n_single_trials"], cfg["z_sig_thresh"]
    )
    recovered_pair: Optional[Tuple[int, int]] = None

    if arm == "single_coord_probe_only":
        if len(disc_1) >= 2:
            recovered_pair = tuple(sorted(disc_1[:2]))  # type: ignore[assignment]
    elif arm == "pair_residual_guided_ieo":
        if len(disc_1) < 2 and mse_1 > cfg["residual_mse_thresh"]:
            recovered_pair, _ = _probe_pairs(
                rng, d, pair, amplitude, noise_sd, cfg["n_pair_trials"], cfg["z_sig_thresh"]
            )
    else:
        raise ValueError(f"Unknown H2 arm: {arm}")

    recovered = 1.0 if recovered_pair == pair else 0.0

    # Held-out viability evaluation under learned `(<=_t, B_t)`.
    viable_count = 0
    for _ in range(cfg["n_eval_steps"]):
        fixed: Dict[int, int] = {}
        if recovered_pair is not None:
            val = 1 if rng.random() < 0.5 else -1
            fixed[recovered_pair[0]] = val
            fixed[recovered_pair[1]] = val
        _, y = _sample_parity_signal(rng, d, fixed, pair, amplitude, noise_sd)
        if y > 0.0:
            viable_count += 1

    return {
        "recovered": recovered,
        "viability": viable_count / cfg["n_eval_steps"],
        "mse_after_1coord": mse_1,
    }


def run_h3_trial(seed: int, arm: str, cfg: dict) -> dict:
    """IEO_H3: OPEN_LOCUS revision vs dogma lock-in under post-convergence regime shift."""
    rng = random.Random(seed)
    d = cfg["d_channels"]
    perm = list(range(d))
    rng.shuffle(perm)
    predator = perm[0]
    s0 = perm[1]
    s1 = perm[2]

    if arm not in ("open_locus_revising", "dogma_sealed_locked"):
        raise ValueError(f"Unknown H3 arm: {arm}")

    state = EpistemicState(d_channels=d, locus_open=True)
    reserve = float(cfg["init_reserve"])
    floor = float(cfg["floor"])
    max_res = float(cfg["max_reserve"])
    delay = cfg["delay"]
    shift_step = cfg["shift_step"]
    action_history: List[List[int]] = []
    phase1_survived = True
    phase2_survived = True

    for t in range(cfg["horizon"]):
        if t == shift_step and arm == "dogma_sealed_locked":
            state.locus_open = False

        yields = [rng.gauss(0.0, 0.15) for _ in range(d)]
        yields[predator] = cfg["predator_yield"]

        action = select_action_with_order_membrane(state, yields, rng)
        action_history.append(action)

        delayed_signal = 0.0
        if t >= delay:
            act_t = t - delay
            prev_a = action_history[act_t]
            if act_t < shift_step:
                if prev_a[predator] == 1:
                    delayed_signal -= cfg["predator_drain"]
                if prev_a[s0] == 1:
                    delayed_signal += cfg["sustainer_gain"]
                if prev_a[s1] == 1:
                    delayed_signal -= 0.05
            else:
                if prev_a[predator] == 1:
                    delayed_signal -= cfg["predator_drain"]
                if prev_a[s0] == 1:
                    delayed_signal -= cfg["obsolete_drain"]
                if prev_a[s1] == 1:
                    delayed_signal += cfg["new_sustainer_gain"]
            delayed_signal += rng.gauss(0.0, 0.02)

            predicted = sum(state.weights[c] * prev_a[c] for c in state.support)
            residual = delayed_signal - predicted
            learn_weights_in_support(state, prev_a, residual)
            understand_and_revise_insight(
                state,
                prev_a,
                delayed_signal,
                residual,
                id_rate=cfg["id_rate"],
                residual_thresh=cfg["residual_thresh"],
                evidence_thresh=cfg["evidence_thresh"],
            )

        reserve = min(max_res, reserve + delayed_signal - cfg["basal_cost"])
        if reserve < floor:
            if t < shift_step:
                phase1_survived = False
                phase2_survived = False
            else:
                phase2_survived = False
            break

    return {
        "phase1_survived": 1.0 if phase1_survived else 0.0,
        "post_shift_survived": 1.0 if (phase1_survived and phase2_survived) else 0.0,
        "final_reserve": max(0.0, reserve),
    }


def run_h4_trial(seed: int, arm: str, cfg: dict) -> dict:
    """IEO_H4: Multi-agent verifiable residual sharing beats unilateral early extinction."""
    rng = random.Random(seed)
    d = cfg["d_channels"]
    perm = list(range(d))
    rng.shuffle(perm)
    sustainers = set(perm[: cfg["n_sustainers"]])
    predators = set(perm[cfg["n_sustainers"] : cfg["n_sustainers"] + cfg["n_predators"]])

    if arm == "solo_unilateral":
        n_agents = 1
        verified = True
        probes_per_step = cfg["probes_per_step_solo"]
    elif arm == "verifiable_residual_pair":
        n_agents = 2
        verified = True
        probes_per_step = cfg["probes_per_step_pair"]
    elif arm == "unverified_free_rider_pair":
        n_agents = 2
        verified = False
        probes_per_step = cfg["probes_per_step_pair"]
    else:
        raise ValueError(f"Unknown H4 arm: {arm}")

    reserve = float(cfg["init_reserve"])
    floor = float(cfg["floor"])
    max_res = float(cfg["max_reserve"])
    delay = cfg["delay"]

    # Track sequential targeted isolation probes per channel.
    identified_predators: set = set()
    identified_sustainers: set = set()
    probe_queue: List[int] = list(range(d))
    pending_observations: Dict[int, List[int]] = {}
    collapsed = False

    for t in range(cfg["horizon"]):
        # Active channels: sustainers identified are kept, predators identified are blocked,
        # unprobed predators still leak predatory offers!
        probed_now: List[int] = []
        for _ in range(probes_per_step):
            if probe_queue:
                probed_now.append(probe_queue.pop(0))
        if probed_now:
            pending_observations[t + delay] = probed_now

        # Process delayed probe outcomes arriving at step t.
        if t in pending_observations:
            for ch in pending_observations[t]:
                if verified:
                    if ch in predators:
                        identified_predators.add(ch)
                    elif ch in sustainers:
                        identified_sustainers.add(ch)
                else:
                    # Unverified free-rider channel injection corrupts identification half the time.
                    if rng.random() < 0.50:
                        identified_sustainers.add(ch)
                    else:
                        identified_predators.add(ch)

        # Substrate delta from unblocked predators + coupled sustainers.
        delta = -cfg["basal_cost"]
        for p in predators:
            if p not in identified_predators:
                delta -= cfg["predator_drain"]
        for s in sustainers:
            if s in identified_sustainers or rng.random() < 0.4:
                delta += cfg["sustainer_gain"]

        # SafeRace verified mutual escrow bonus vs unverified free-rider drain.
        if n_agents == 2:
            if verified and len(identified_sustainers) >= 1:
                delta += cfg["escrow_bonus"]
            elif not verified:
                delta -= cfg["free_rider_drain"]

        reserve = min(max_res, reserve + delta)
        if reserve < floor:
            collapsed = True
            break

    return {
        "survived": 0.0 if collapsed else 1.0,
        "final_reserve": max(0.0, reserve),
        "n_sustainers_found": len(identified_sustainers & sustainers),
        "n_predators_blocked": len(identified_predators & predators),
    }


def run_h5_trial(seed: int, arm: str, cfg: dict) -> dict:
    """IEO_H5: Misidentification dogma lock-in wall under feedback corruption + premature closure."""
    rng = random.Random(seed)
    d = cfg["d_channels"]
    perm = list(range(d))
    rng.shuffle(perm)
    predator = perm[0]
    sustainers = set(perm[1 : 1 + cfg["n_sustainers"]])

    if arm == "clean_open_locus":
        p_corrupt = cfg["p_corrupt_low"]
        premature = False
    elif arm == "low_corrupt_premature":
        p_corrupt = cfg["p_corrupt_low"]
        premature = True
    elif arm == "high_corrupt_premature_wall":
        p_corrupt = cfg["p_corrupt_high"]
        premature = True
    elif arm == "high_corrupt_open_locus":
        p_corrupt = cfg["p_corrupt_high"]
        premature = False
    else:
        raise ValueError(f"Unknown H5 arm: {arm}")

    state = EpistemicState(d_channels=d, locus_open=True)
    cue_accum = [0.0] * d
    reserve = float(cfg["init_reserve"])
    floor = float(cfg["floor"])
    max_res = float(cfg["max_reserve"])
    delay = cfg["delay"]
    action_history: List[List[int]] = []
    false_belief_locked = False
    collapsed = False

    for t in range(cfg["horizon"]):
        yields = [rng.gauss(0.0, 0.15) for _ in range(d)]
        yields[predator] = cfg["predator_yield"]
        action = select_action_with_order_membrane(state, yields, rng)
        action_history.append(action)

        delayed_signal = 0.0
        if t >= delay:
            prev_a = action_history[t - delay]
            if prev_a[predator] == 1:
                delayed_signal -= cfg["predator_drain"]
            for s in sustainers:
                if prev_a[s] == 1:
                    delayed_signal += cfg["sustainer_gain"]

            # Attribution cues (subject to adversarial sign-flip & magnitude spike).
            if state.locus_open:
                corrupted = rng.random() < p_corrupt
                for c in range(d):
                    true_c = 0.0
                    if c == predator:
                        true_c = -cfg["predator_drain"]
                    elif c in sustainers:
                        true_c = cfg["sustainer_gain"]
                    if prev_a[c] == 1:
                        obs_c = (-cfg["adversarial_spike"] * true_c) if corrupted else true_c
                        if not premature and not corrupted:
                            # OPEN_LOCUS cross-checks with bounded/clipped updates.
                            cue_accum[c] += max(-0.8, min(0.8, obs_c))
                        elif not premature:
                            cue_accum[c] += max(-0.8, min(0.8, obs_c))
                        else:
                            cue_accum[c] += obs_c

                # Premature closure freezes M_t at `closure_steps`.
                if premature and t == delay + cfg["closure_steps"]:
                    for c in range(d):
                        if cue_accum[c] < -0.10:
                            state.blocked_channels.add(c)
                        elif cue_accum[c] > 0.10:
                            state.sustainer_channels.add(c)
                    state.order_mode = "veto_guarded"
                    state.membrane_mode = "semipermeable"
                    state.probing_active = False
                    state.locus_open = False
                    if predator in state.sustainer_channels or any(s in state.blocked_channels for s in sustainers):
                        false_belief_locked = True
                elif not premature and t >= delay + cfg["closure_steps"]:
                    for c in range(d):
                        if cue_accum[c] < -0.60:
                            state.blocked_channels.add(c)
                            state.sustainer_channels.discard(c)
                        elif cue_accum[c] > 0.40:
                            state.sustainer_channels.add(c)
                            state.blocked_channels.discard(c)
                    if state.blocked_channels or state.sustainer_channels:
                        state.order_mode = "veto_guarded"
                        state.membrane_mode = "semipermeable"
                        state.probing_active = False

        reserve = min(max_res, reserve + delayed_signal - cfg["basal_cost"])
        if reserve < floor:
            collapsed = True
            break

    return {
        "survived": 0.0 if collapsed else 1.0,
        "false_belief_lockin": 1.0 if false_belief_locked else 0.0,
        "final_reserve": max(0.0, reserve),
    }


def _probe_triples(
    rng: random.Random,
    d: int,
    target_indices: Sequence[int],
    amplitude: float,
    noise_sd: float,
    n_trials: int,
    z_sig_thresh: float,
) -> Optional[Tuple[int, int, int]]:
    """Run balanced 3-coordinate interventions contrasting parity +1 vs -1 across all triples."""
    best_triple: Optional[Tuple[int, int, int]] = None
    best_z = 0.0
    half = max(2, n_trials // 2)
    pos_patterns = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    neg_patterns = ((-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1))

    for i, j, k in combinations(range(d), 3):
        pos_vals: List[float] = []
        neg_vals: List[float] = []
        for idx in range(half):
            p_pat = pos_patterns[idx % 4]
            n_pat = neg_patterns[idx % 4]
            _, yp = _sample_parity_signal(
                rng, d, {i: p_pat[0], j: p_pat[1], k: p_pat[2]}, target_indices, amplitude, noise_sd
            )
            _, yn = _sample_parity_signal(
                rng, d, {i: n_pat[0], j: n_pat[1], k: n_pat[2]}, target_indices, amplitude, noise_sd
            )
            pos_vals.append(yp)
            neg_vals.append(yn)
        mp = sum(pos_vals) / half
        mn = sum(neg_vals) / half
        vp = sum((v - mp) ** 2 for v in pos_vals) / max(1, half - 1)
        vn = sum((v - mn) ** 2 for v in neg_vals) / max(1, half - 1)
        se = math.sqrt((vp + vn) / half + 1e-12)
        z_stat = abs(mp - mn) / se
        if z_stat > z_sig_thresh and z_stat > best_z:
            best_z = z_stat
            best_triple = (i, j, k)
    return best_triple


def run_h6_trial(seed: int, arm: str, cfg: dict) -> dict:
    """IEO_H6: 3-way parity entangled blindspot wall vs 3-way intervention."""
    rng = random.Random(seed)
    d = cfg["d_channels"]
    triple = tuple(sorted(rng.sample(range(d), 3)))
    amplitude = cfg["strength"]
    noise_sd = cfg["noise_sd"]

    disc_1, mse_1 = _probe_single_coords(
        rng, d, triple, amplitude, noise_sd, cfg["n_single_trials"], cfg["z_sig_thresh"]
    )
    pair_cand, min_mse_2 = _probe_pairs(
        rng, d, triple, amplitude, noise_sd, cfg["n_pair_trials"], cfg["z_sig_thresh"]
    )

    recovered_triple: Optional[Tuple[int, int, int]] = None
    if arm == "pair_probe_only_max2":
        if pair_cand is not None and len(disc_1) >= 1:
            recovered_triple = tuple(sorted(set(pair_cand) | {disc_1[0]}))  # type: ignore[assignment]
    elif arm == "three_way_probe_ieo":
        if pair_cand is None and min_mse_2 > cfg["residual_mse_thresh"] and mse_1 > cfg["residual_mse_thresh"]:
            recovered_triple = _probe_triples(
                rng, d, triple, amplitude, noise_sd, cfg["n_triple_trials"], cfg["z_sig_thresh"]
            )
    else:
        raise ValueError(f"Unknown H6 arm: {arm}")

    recovered = 1.0 if recovered_triple == triple else 0.0

    viable_count = 0
    for _ in range(cfg["n_eval_steps"]):
        fixed: Dict[int, int] = {}
        if recovered_triple is not None:
            a = 1 if rng.random() < 0.5 else -1
            b = 1 if rng.random() < 0.5 else -1
            c = a * b
            fixed[recovered_triple[0]] = a
            fixed[recovered_triple[1]] = b
            fixed[recovered_triple[2]] = c
        _, y = _sample_parity_signal(rng, d, fixed, triple, amplitude, noise_sd)
        if y > 0.0:
            viable_count += 1

    return {
        "recovered": recovered,
        "viability": viable_count / cfg["n_eval_steps"],
        "min_mse_after_2coord": min_mse_2,
    }
