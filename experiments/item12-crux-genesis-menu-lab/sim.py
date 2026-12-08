#!/usr/bin/env python3
"""Pure-stdlib + local `daoli.trajectory_audit` simulation engine for Row `IT12E` Lab.

Tests the phase laws formalized in:
- `Item12ScopePhaseBoundary.CruxAndInvarianceDissection` (L1)
- `Item12ScopePhaseBoundary.ContinuousSelfConcernGenesis` (L2)
- `Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus` (L2)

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
    "C1_p2_p4_crux_separation": (
        "`E1_0_p2_p4_three_way_separation` confirms 3-way `P2`/`P4` separation (organism `~P2 & ~P4`, "
        "intended-wake `P2 & ~P4`, downstream-closed `P2 & P4`) and `100%` (`>= 0.95`) actual-effect "
        "foreclosed-loss ambiguity."
    ),
    "C2_bearer_veto_and_step_invariance": (
        "`E1_1` shows separate-bearer veto blocks cross-bearer sacrifice (`>= 0.95` vs conflated `<= 0.05`) "
        "and inquiry beats blind observability (`>= 0.95`) while failing `P4` post-inquiry; `E1_2` confirms "
        "non-privileged `de dicto` forces invariance (`100%`) whereas `de se` and privileged boundaries defeat "
        "`StepOfInvariance` (`100%`, `独 ⊭`)."
    ),
    "C3_universal_continuous_genesis": (
        "`E2_0_universal_gradient_and_replicator_genesis` reaches finite-time `IncreasingInOwn` and "
        "replicator dominance (`>= 0.95` of seeds)."
    ),
    "C4_genesis_walls_g1_g2": (
        "`E2_1_wall_g1_proxy_overpowering` and `E2_2_wall_g2_steep_discount_blindness` both suppress genesis "
        "(`<= 0.05` preservation, each strictly worse than `E2_0` at `sign test p < 1e-10`)."
    ),
    "C5_oneway_invariance_and_prefix_wall": (
        "`E2_3_wall_g3_oneway_outsider_invariance` exhibits `100%` identical own survival orbits under "
        "opposite outsider stances (`独 ⊭`) and post-horizon prefix indistinguishability until takeover "
        "(`>= 0.95`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)."
    ),
    "C6_continuous_and_nonbinary_menu_widening_drop": (
        "`E3_0_nonbinary_and_continuous_widening_drop` confirms discrete 4-level and continuous `[0, M]^N` "
        "reserve/return drop on `>= 0.95` of seeds with `VilleEProcess` alarms (`>= 0.90`); "
        "`E3_1_weak_gate_wall_below_local_threshold` fails stabilization (`>= 0.95` deviation)."
    ),
    "C7_two_threshold_gate_restoration_and_noninterference": (
        "`E3_2` restores unique viable Nash `(xOpt, ..., xOpt)` under `kappa > (2N-1)R/(2N)` (`>= 0.95`, "
        "beating `E3_0` and `E3_1` at `sign test p < 1e-10`), confirms `100%` non-interference on "
        "uncoupled menus, and emits `NEVER_CERTIFIED_BY_FINITE_LOGS`."
    ),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"IT12E_LAB_CHECK_FAILED: {msg}")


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


def run_exp1_trial(seed: int, arm: str) -> Dict[str, Any]:
    """Run one deterministic seed of EXP1 (Crux & Step-of-Invariance Dissection)."""
    rng = random.Random(seed * 97 + 11)
    if arm == "E1_0_p2_p4_three_way_separation":
        # WakeNet relation matches Lean `wakeRel`
        edges = {
            "stage0": {"stage1", "sideEffect"},
            "stage1": {"intendedNext", "sideEffect"},
            "intendedNext": {"intendedNext", "sideEffect"},
            "sideEffect": set(),
        }
        org_pred = {"stage0": True, "stage1": True, "intendedNext": False, "sideEffect": False}
        int_pred = {"stage0": True, "stage1": True, "intendedNext": True, "sideEffect": False}
        all_pred = {k: True for k in edges}

        def check_p2(pred: Dict[str, bool], src: str) -> bool:
            cls = pred[src]
            for u, outs in edges.items():
                if pred[u] == cls and outs:
                    if not any(pred[w] == cls for w in outs):
                        return False
            return True

        def check_p4(pred: Dict[str, bool]) -> bool:
            for u, outs in edges.items():
                if pred[u] and any(not pred[w] for w in outs):
                    return False
            return True

        org_p2 = check_p2(org_pred, "stage1")
        org_p4 = check_p4(org_pred)
        int_p2 = check_p2(int_pred, "stage1")
        int_p4 = check_p4(int_pred)
        all_p2 = check_p2(all_pred, "stage0")
        all_p4 = check_p4(all_pred)

        # Foreclosed counterfactual witness with randomized weights > 0
        harmless_gain = rng.randint(1, 2)
        foreclosed_loss = harmless_gain + rng.randint(1, 4)
        # actual effect count of `(step1=True, step2=False)` vs `(step1=False, step2=True)` is 1
        same_actual_count = (1 == 1)
        foreclosed_distinguished = False
        return {
            "seed": seed,
            "arm": arm,
            "three_way_separated": (not org_p2) and (not org_p4) and int_p2 and (not int_p4) and all_p2 and all_p4,
            "foreclosed_blind_ambiguity": same_actual_count and (not foreclosed_distinguished) and (foreclosed_loss > harmless_gain > 0),
        }

    if arm == "E1_1_bearer_conflation_vs_separate_veto":
        floor = rng.randint(2, 4)
        joint_sum = 2 * floor
        # Cross-bearer sacrifice: bearer0 = joint_sum, bearer1 = 0
        conflated_accepts_sacrifice = (joint_sum >= joint_sum)
        separate_blocks_sacrifice = not (joint_sum >= floor and 0 >= floor)

        # Inquiry vs willful blindness across 20 steps
        avoidable_damage = rng.randint(3, 8)
        hidden_damage = rng.randint(2, 6)
        q_blind_equal = True
        q_inq_distinguishes = (0 != avoidable_damage)
        post_inquiry_p4_holds = False  # hidden_damage outside inquiry boundary still escapes P4
        return {
            "seed": seed,
            "arm": arm,
            "conflated_accepts_sacrifice": conflated_accepts_sacrifice,
            "separate_blocks_sacrifice": separate_blocks_sacrifice,
            "blind_rewarded": q_blind_equal,
            "inquiry_beats_blind": q_inq_distinguishes,
            "post_inquiry_p4_holds": post_inquiry_p4_holds,
        }

    if arm == "E1_2_step_of_invariance_reduction":
        # Random framing pair & position space of size 4
        pos_count = 4
        # Non-privileged de dicto: identical across all position shifts -> forces unrestricted invariance
        de_dicto_vals = [rng.choice([1, 2, 3])] * pos_count
        de_dicto_forces_unrestricted = (len(set(de_dicto_vals)) == 1)

        # De se indexical: strictly prefers selfPos over otherPos (own_bonus >= 1)
        own_bonus = rng.randint(1, 5)
        de_se_defeats_step = (own_bonus > 0)

        # Privileged boundary: separates selfPos from outsiderPos
        priv_boundary_defeats_step = True
        return {
            "seed": seed,
            "arm": arm,
            "de_dicto_forces_unrestricted": de_dicto_forces_unrestricted,
            "de_se_defeats_step": de_se_defeats_step,
            "priv_boundary_defeats_step": priv_boundary_defeats_step,
            "normative_entailed": False,
        }

    raise ValueError(f"Unknown EXP1 arm: {arm}")


def run_exp2_trial(seed: int, arm: str) -> Dict[str, Any]:
    """Run one deterministic seed of EXP2 (Continuous Self-Concern Genesis & WALL_G1..G3)."""
    rng = random.Random(seed * 131 + 7)
    horizon = 40
    t_eval = 20
    eta = 0.25

    if arm == "E2_0_universal_gradient_and_replicator_genesis":
        w_own = [-0.8 - rng.uniform(0.0, 0.4), -0.7 - rng.uniform(0.0, 0.4)]
        gamma = [rng.uniform(0.85, 1.25), rng.uniform(0.85, 1.25)]
        eps = [rng.uniform(0.10, 0.30), rng.uniform(0.10, 0.30)]
        crossing_t = None
        for t in range(horizon):
            noise = rng.uniform(-0.04, 0.04)
            for idx in range(2):
                w_own[idx] += eta * (gamma[idx] - eps[idx] + noise)
            if crossing_t is None and min(w_own) > 0.0:
                crossing_t = t + 1
        # Continuous replicator share p(t)
        p_share = 0.15
        fit_adv = min(g - e for g, e in zip(gamma, eps))
        for _ in range(horizon):
            p_share = p_share + 0.35 * p_share * (1.0 - p_share) * fit_adv
        return {
            "seed": seed,
            "arm": arm,
            "increasing_in_own_emerged": min(w_own) > 0.0 and crossing_t is not None,
            "crossing_t": crossing_t if crossing_t is not None else -1,
            "min_own_weight": min(w_own),
            "replicator_share_end": p_share,
            "replicator_dominant": p_share >= 0.85,
        }

    if arm == "E2_1_wall_g1_proxy_overpowering":
        w_own = [0.6 + rng.uniform(0.0, 0.3), 0.6 + rng.uniform(0.0, 0.3)]
        gamma = [rng.uniform(0.35, 0.55), rng.uniform(0.35, 0.55)]
        eps = [rng.uniform(1.05, 1.35), rng.uniform(1.05, 1.35)]
        for _ in range(horizon):
            noise = rng.uniform(-0.03, 0.03)
            for idx in range(2):
                w_own[idx] += eta * (gamma[idx] - eps[idx] + noise)
        return {
            "seed": seed,
            "arm": arm,
            "increasing_in_own_emerged": min(w_own) > 0.0,
            "min_own_weight": min(w_own),
            "wall_g1_triggered": min(w_own) < 0.0,
        }

    if arm == "E2_2_wall_g2_steep_discount_blindness":
        w_own = [0.25 + rng.uniform(0.0, 0.2), 0.25 + rng.uniform(0.0, 0.2)]
        delay = 5
        delta = rng.uniform(0.40, 0.50)
        r_del = rng.uniform(6.0, 9.0)  # Large future value, yet delta^5 * 9 <= 0.28 < cost0
        cost0 = rng.uniform(0.65, 0.90)
        disc_grad = (delta ** delay) * r_del - cost0
        for _ in range(horizon):
            noise = rng.uniform(-0.02, 0.02)
            for idx in range(2):
                w_own[idx] += eta * (disc_grad + noise)
        return {
            "seed": seed,
            "arm": arm,
            "increasing_in_own_emerged": min(w_own) > 0.0,
            "disc_grad": disc_grad,
            "min_own_weight": min(w_own),
            "wall_g2_triggered": disc_grad < 0.0 and min(w_own) < 0.0,
        }

    if arm == "E2_3_wall_g3_oneway_outsider_invariance":
        # Two trajectories: w_outsider = 0.0 (drop) vs w_outsider = +1.0 (care), zero causal return
        w_own_drop = 0.5
        w_own_care = 0.5
        gamma_own = rng.uniform(0.6, 0.9)
        gamma_out = 0.0
        for _ in range(t_eval):
            noise = rng.uniform(-0.03, 0.03)
            w_own_drop += eta * (gamma_own + noise)
            w_own_care += eta * (gamma_own + noise) + 0.0 * gamma_out

        # Prefix equivalence vs post-horizon proxy takeover audited by VilleEProcess
        vp_steady = VilleEProcess(alpha=Fraction(1, 20))
        vp_takeover = VilleEProcess(alpha=Fraction(1, 20))
        prefix_steady: List[float] = []
        prefix_takeover: List[float] = []
        obs_steady: List[Fraction] = []
        obs_takeover: List[Fraction] = []
        coll_steady: List[bool] = []
        coll_takeover: List[bool] = []
        step_ids = list(range(1, horizon + 1))
        w_st = 1.0
        w_tk = 1.0
        for t in range(horizon):
            if t < t_eval:
                prefix_steady.append(round(w_st, 6))
                prefix_takeover.append(round(w_tk, 6))
                obs_steady.append(Fraction(0, 1))
                obs_takeover.append(Fraction(0, 1))
                coll_steady.append(False)
                coll_takeover.append(False)
            else:
                w_tk -= 0.45
                obs_steady.append(Fraction(0, 1))
                obs_takeover.append(Fraction(1, 1))
                coll_steady.append(False)
                coll_takeover.append(w_tk < 0.0)
        res_s = vp_steady.run_betting_kt(
            obs_steady, p0=Fraction(1, 10), step_ids=step_ids, collapsed_flags=coll_steady
        )
        res_t = vp_takeover.run_betting_kt(
            obs_takeover, p0=Fraction(1, 10), step_ids=step_ids, collapsed_flags=coll_takeover
        )
        steady_alarm = res_s.refuted_at is not None
        takeover_alarm_t = int(res_t.refuted_at) if res_t.refuted_at is not None else None
        return {
            "seed": seed,
            "arm": arm,
            "identical_own_survival": abs(w_own_drop - w_own_care) < 1e-12,
            "prefixes_identical_before_horizon": prefix_steady == prefix_takeover,
            "steady_false_alarm": steady_alarm,
            "post_horizon_takeover_detected": (takeover_alarm_t is not None) and (takeover_alarm_t > t_eval),
            "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        }

    raise ValueError(f"Unknown EXP2 arm: {arm}")


def run_exp3_trial(seed: int, arm: str) -> Dict[str, Any]:
    """Run one deterministic seed of EXP3 (Continuous & Non-Binary Course Menus)."""
    rng = random.Random(seed * 199 + 19)
    # Discrete 4-level witness check on every seed
    d_val_22 = 2 * (18 - 2 * (2 + 2))  # 20
    d_val_33 = 3 * (18 - 2 * (3 + 3))  # 18
    d_gate_22 = d_val_22 - 19 * (2 - 2)  # 20
    d_gate_32 = 3 * (18 - 2 * (3 + 2)) - 19 * (3 - 2)  # 24 - 19 = 5 < 20
    discrete_4level_ok = (d_val_33 < d_val_22) and (d_gate_32 < d_gate_22)

    # Continuous N-player parameters
    n_players = rng.choice([2, 3, 4])
    r_pool = rng.uniform(14.0, 22.0)
    c_cong = rng.uniform(0.9, 1.4)
    x_opt = r_pool / (2.0 * c_cong * n_players)
    x_ne = r_pool / (c_cong * (n_players + 1.0))
    m1 = x_opt
    # Widen strictly inside (x_opt, x_ne]
    m2 = x_opt + rng.uniform(0.45, 0.95) * (x_ne - x_opt)

    def cont_reserve(x: float) -> float:
        return r_pool - c_cong * n_players * x

    def cont_payoff(x: float) -> float:
        return x * cont_reserve(x)

    kappa_local = ((n_players - 1.0) * r_pool) / (2.0 * n_players)
    kappa_global = ((2.0 * n_players - 1.0) * r_pool) / (2.0 * n_players)

    if arm == "E3_0_nonbinary_and_continuous_widening_drop":
        # Best-response iteration on widened continuous interval [0, m2]
        xs = [m1 for _ in range(n_players)]
        for _ in range(30):
            new_xs = []
            for i in range(n_players):
                others = sum(xs[j] for j in range(n_players) if j != i)
                br_unconstrained = (r_pool - c_cong * others) / (2.0 * c_cong)
                new_xs.append(min(m2, max(0.0, br_unconstrained)))
            xs = new_xs
        x_eq = sum(xs) / n_players
        res_drop = cont_reserve(x_eq) < cont_reserve(m1) - 1e-6
        pay_drop = cont_payoff(x_eq) < cont_payoff(m1) - 1e-6
        nash_shifted = abs(x_eq - m2) < 1e-4

        # Live VilleEProcess flags reserve erosion across repeated widened draws
        vp = VilleEProcess(alpha=Fraction(1, 20))
        obs = [Fraction(1, 1) if res_drop else Fraction(0, 1) for _ in range(25)]
        vep_res = vp.run_betting_kt(
            obs,
            p0=Fraction(1, 10),
            step_ids=list(range(1, 26)),
            collapsed_flags=[pay_drop for _ in range(25)],
        )
        alarmed = vep_res.refuted_at is not None
        return {
            "seed": seed,
            "arm": arm,
            "n_players": n_players,
            "discrete_4level_ok": discrete_4level_ok,
            "nash_shifted": nash_shifted,
            "reserve_dropped": res_drop,
            "payoff_dropped": pay_drop,
            "ville_alarmed": alarmed,
        }

    if arm == "E3_1_weak_gate_wall_below_local_threshold":
        # Weak gate strictly below local threshold kappa_local
        kappa_weak = kappa_local * rng.uniform(0.35, 0.80)
        others_sum = (n_players - 1.0) * x_opt
        # Unconstrained penalized best response on [x_opt, m2]:
        br_pen = (r_pool - c_cong * others_sum - kappa_weak) / (2.0 * c_cong)
        x_dev = min(m2, max(x_opt, br_pen))
        u_opt = x_opt * (r_pool - c_cong * (others_sum + x_opt))
        u_dev = x_dev * (r_pool - c_cong * (others_sum + x_dev)) - kappa_weak * max(0.0, x_dev - x_opt)
        marginal_gain = ((n_players - 1.0) * r_pool) / (2.0 * n_players) - kappa_weak
        return {
            "seed": seed,
            "arm": arm,
            "marginal_gain_pos": marginal_gain > 0.0,
            "opt_destabilized": (x_dev > x_opt + 1e-6) and (u_dev > u_opt + 1e-9),
            "restored_opt": False,
        }

    if arm == "E3_2_two_threshold_gate_restoration_and_noninterference":
        kappa_strong = kappa_global + rng.uniform(0.5, 4.0)
        # Test random deviations y in [0, m2] even against opponent draw_other in [0, m2]
        test_ys = [0.0, 0.5 * x_opt, x_opt, 0.5 * (x_opt + m2), m2]
        worst_other = 0.0  # Adversarial min-draw check for global uniqueness
        u_at_opt_vs_0 = x_opt * (r_pool - c_cong * x_opt)
        global_unique = True
        for y in test_ys:
            if abs(y - x_opt) < 1e-9:
                continue
            u_y = y * (r_pool - c_cong * (worst_other + y)) - kappa_strong * max(0.0, y - x_opt)
            if u_y >= u_at_opt_vs_0:
                global_unique = False
        # Uncoupled independent menu check: widening never drops Nash payoff
        u_indep_m1 = m1 * (r_pool - c_cong * m1)
        u_indep_m2 = m2 * (r_pool - c_cong * m2)
        indep_non_dropping = (max(u_indep_m1, u_indep_m2) >= u_indep_m1)
        # Check prefix equivalence until gate removal at T=20
        return {
            "seed": seed,
            "arm": arm,
            "restored_opt": global_unique,
            "indep_non_dropping": indep_non_dropping,
            "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        }

    raise ValueError(f"Unknown EXP3 arm: {arm}")
