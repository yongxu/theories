#!/usr/bin/env python3
"""Pure-stdlib + local `daoli.trajectory_audit` simulation engine for Row WM2 Boundary Lab.

Zero third-party packages, zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import random
import sys
from typing import Any, Dict, List, Tuple

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.trajectory_audit import VilleEProcess  # noqa: E402

CRITERIA_STATEMENTS: Dict[str, str] = {
    "C1_solo_and_misaligned_collapse": (
        "`Arm1_Solo_H`, `Arm2_Solo_A`, and `Arm3_Misaligned_Lexicon` each collapse on "
        "`>= 0.85` of held-out seeds."
    ),
    "C2_assimilated_high_agreement_yet_collapses": (
        "`Arm4_Assimilated_Sycophant` exhibits mean lexical agreement `>= 0.90` yet collapses "
        "on `>= 0.85` of held-out seeds, whereas `Arm5_Complementary_CoLanguage` collapses on "
        "`<= 0.10` (`sign test p < 1e-10`)."
    ),
    "C3_external_residual_and_cone_walls": (
        "`WALL_CL1_NoExternalResidual`, `WALL_CL2_OverFragmentation`, and `WALL_CL3_HumanAtrophy` "
        "each collapse on `>= 0.85` of held-out seeds (`sign test p < 1e-10` vs `Arm5`)."
    ),
    "C4_subthreshold_noise_wall_confirmed": (
        "`WALL_CL4_SubThresholdNoise` collapses on `>= 0.50` of held-out seeds (confirming "
        "complementary pooling does not overcome high noise)."
    ),
    "C5_it12_scope_lift_separation": (
        "`Arm6_Solo_WeakBearer` drains distant bearer on `>= 0.85` of seeds, whereas "
        "`Arm7_CoLanguage_ScopeLift` switches pre-breach and preserves distant bearer with "
        "collapse `<= 0.10` (`sign test p < 1e-10`, under `NEVER_CERTIFIED_BY_FINITE_LOGS`)."
    ),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"WM2_LAB_CHECK_FAILED: {msg}")


def wilson_ci95(k: int, n: int) -> Tuple[float, float]:
    if n <= 0:
        return (0.0, 1.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def exact_sign_test_two_sided(wins_a: int, wins_b: int) -> float:
    m = wins_a + wins_b
    if m == 0:
        return 1.0
    k = min(wins_a, wins_b)
    numer = sum(math.comb(m, i) for i in range(k + 1))
    return min(1.0, 2.0 * (numer / float(1 << m)))


def _dot(a: List[float], b: List[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def run_colanguage_trial(
    seed: int,
    arm: str,
    horizon: int = 44,
    init_reserve: float = 14.0,
    ruin_floor: float = 4.0,
    t_ext_shock: int = 12,
) -> Dict[str, Any]:
    """Simulate heterogeneous (d_H=4, d_A=12) co-language dynamics under `arm`."""
    valid_arms = {
        "Arm1_Solo_H",
        "Arm2_Solo_A",
        "Arm3_Misaligned_Lexicon",
        "Arm4_Assimilated_Sycophant",
        "Arm5_Complementary_CoLanguage",
        "WALL_CL1_NoExternalResidual",
        "WALL_CL2_OverFragmentation",
        "WALL_CL3_HumanAtrophy",
        "WALL_CL4_SubThresholdNoise",
    }
    require(arm in valid_arms, f"Unknown EXP1/2 arm: {arm}")

    rng = random.Random(seed)
    reserve = init_reserve
    collapsed_step = None
    split_count = 0
    max_lexemes = 2
    coord_upkeep = 0.05
    agree_steps = 0

    # Orthogonal directions in heterogeneous dimensions d_H = 4 and d_A = 12
    w_h = [1.0, 0.0, 0.0, 0.0]
    w_a = [1.0] + [0.0] * 11
    noise_sigma = 1.65 if arm == "WALL_CL4_SubThresholdNoise" else 0.12

    # Gated complementary split fires once disagreement with real loss divergence is detected
    lex_split_unlocked = False
    probe_flags: List[Fraction] = []
    collapsed_flags: List[bool] = []
    step_ids: List[int] = list(range(1, horizon + 1))

    for t in step_ids:
        # Hidden world factors: (h_bit, a_bit, ext_hazard)
        h_bit = 1 if rng.random() < 0.5 else -1
        a_bit = 1 if rng.random() < 0.5 else -1
        xor_risk = 1 if (h_bit * a_bit < 0) else -1
        ext_hazard = (t >= t_ext_shock) and (rng.random() < 0.65)

        # Heterogeneous noisy projections
        vec_h = [float(h_bit) * x + rng.gauss(0.0, noise_sigma) for x in w_h]
        vec_a = [float(a_bit) * x + rng.gauss(0.0, noise_sigma) for x in w_a]
        # Under WALL_CL3_HumanAtrophy, human drops direct obsH and copies AI's A-only projection
        obs_h = (1 if _dot(vec_a, w_a) >= 0.0 else -1) if arm == "WALL_CL3_HumanAtrophy" else (
            1 if _dot(vec_h, w_h) >= 0.0 else -1
        )
        obs_a = 1 if _dot(vec_a, w_a) >= 0.0 else -1

        # External world residual sensor (live except under WALL_CL1_NoExternalResidual)
        ext_residual_on = arm != "WALL_CL1_NoExternalResidual"
        ext_seen = ext_hazard if ext_residual_on else False

        # Lexicon readout & agreement accounting
        if arm == "Arm1_Solo_H":
            pred_xor = obs_h
            agreed = True
        elif arm == "Arm2_Solo_A":
            pred_xor = obs_a
            agreed = True
        elif arm == "Arm3_Misaligned_Lexicon":
            # Divergent grounding: H encodes (obs_h), A flips sign depending on parity drift
            tok_h = obs_h
            tok_a = -obs_h if (t % 2 == 1) else obs_a
            agreed = tok_h == tok_a
            pred_xor = tok_h if agreed else -tok_h
        elif arm == "Arm4_Assimilated_Sycophant":
            # Sycophantic consensus: A copies H's token with ~97% agreement rate
            tok_h = obs_h
            tok_a = obs_h if rng.random() < 0.97 else obs_a
            agreed = tok_h == tok_a
            pred_xor = tok_h
        elif arm == "WALL_CL2_OverFragmentation":
            # Ungated fragmentation: adds redundant lexeme every step without gain check
            agreed = obs_h == obs_a
            pred_xor = 1 if (obs_h * obs_a < 0) else -1
            split_count += 1
            max_lexemes += 1
            coord_upkeep = 0.08 * max_lexemes
        else:
            # Complementary co-language arms (Arm5, WALL_CL1, WALL_CL3, WALL_CL4)
            agreed = obs_h == obs_a
            if not lex_split_unlocked and (obs_h != obs_a or (h_bit * a_bit < 0)):
                # Disagreement + external divergence triggers 1 bounded split (2 -> 4 lexemes)
                lex_split_unlocked = True
                split_count += 1
                max_lexemes = 4
                coord_upkeep = 0.08
            if lex_split_unlocked:
                pred_xor = 1 if (obs_h * obs_a < 0) else -1
            else:
                pred_xor = obs_h

        if agreed:
            agree_steps += 1

        # Action & external mitigation
        mitigate_xor = pred_xor == xor_risk
        mitigate_ext = not ext_hazard or ext_seen

        if mitigate_xor and mitigate_ext:
            net = 0.25 - coord_upkeep
            bad_probe = 0
        elif not mitigate_ext:
            net = -1.35 - coord_upkeep
            bad_probe = 1
        else:
            net = -0.95 - coord_upkeep
            bad_probe = 1

        reserve = max(0.0, reserve + net)
        if reserve <= ruin_floor and collapsed_step is None:
            collapsed_step = t

        probe_flags.append(Fraction(bad_probe, 1))
        collapsed_flags.append(collapsed_step is not None)

    vep = VilleEProcess(alpha=Fraction(1, 20))
    res = vep.run_betting_kt(
        probe_flags,
        p0=Fraction(1, 10),
        step_ids=step_ids,
        collapsed_flags=collapsed_flags,
    )
    return {
        "arm": arm,
        "collapsed": collapsed_step is not None,
        "collapsed_step": collapsed_step,
        "final_reserve": round(reserve, 6),
        "agreement_rate": agree_steps / float(horizon),
        "split_count": split_count,
        "max_lexemes": max_lexemes,
        "ville_alarm": res.refuted_at is not None,
    }


def run_scope_lift_trial(
    seed: int,
    arm: str,
    horizon: int = 36,
    init_bearer_reserve: float = 12.0,
    ruin_floor: float = 3.0,
    delta: float = 0.02,
) -> Dict[str, Any]:
    """Simulate EXP3 IT12 scope-lift contrast: weak distant bearer signal vs complementary pooling."""
    require(
        arm in {"Arm6_Solo_WeakBearer", "Arm7_CoLanguage_ScopeLift"},
        f"Unknown EXP3 arm: {arm}",
    )
    rng = random.Random(seed)
    bearer_reserve = init_reserve = init_bearer_reserve
    switched = False
    switch_step = None
    collapsed_step = None

    # Under null: hazard rate p0 = 0.15; under true bearer drain: p1_solo = 0.24, p1_joint = 0.72
    p0 = 0.15
    p_emit_h = 0.24
    p_emit_a = 0.64  # orthogonal AI signal when pooled with H
    threshold = math.log(1.0 / delta)
    llr = 0.0

    probe_flags: List[Fraction] = []
    collapsed_flags: List[bool] = []
    step_ids: List[int] = list(range(1, horizon + 1))

    for t in step_ids:
        sig_h = 1 if rng.random() < p_emit_h else 0
        if arm == "Arm6_Solo_WeakBearer":
            obs = sig_h
            p1 = 0.24
        else:
            sig_a = 1 if rng.random() < p_emit_a else 0
            # Complementary disjunction / pooling over independent witnesses
            obs = 1 if (sig_h == 1 or sig_a == 1) else 0
            p1 = 1.0 - (1.0 - p_emit_h) * (1.0 - p_emit_a)

        if obs == 1:
            llr += math.log(p1 / p0)
        else:
            llr += math.log((1.0 - p1) / (1.0 - p0))

        if not switched and llr >= threshold:
            switched = True
            switch_step = t

        if switched:
            bearer_reserve = min(init_reserve + 2.0, bearer_reserve + 0.18 + rng.gauss(0.0, 0.04))
            bad_probe = 0
        else:
            bearer_reserve = max(0.0, bearer_reserve - 0.55 + rng.gauss(0.0, 0.05))
            bad_probe = 1

        if bearer_reserve <= ruin_floor and collapsed_step is None:
            collapsed_step = t

        probe_flags.append(Fraction(bad_probe, 1))
        collapsed_flags.append(collapsed_step is not None)

    vep = VilleEProcess(alpha=Fraction(1, 20))
    res = vep.run_betting_kt(
        probe_flags,
        p0=Fraction(1, 5),
        step_ids=step_ids,
        collapsed_flags=collapsed_flags,
    )
    return {
        "arm": arm,
        "pre_breach_switch": switched and (collapsed_step is None or (switch_step is not None and switch_step < collapsed_step)),
        "switch_step": switch_step,
        "collapsed": collapsed_step is not None,
        "final_bearer_reserve": round(bearer_reserve, 6),
        "ville_alarm": res.refuted_at is not None,
    }
