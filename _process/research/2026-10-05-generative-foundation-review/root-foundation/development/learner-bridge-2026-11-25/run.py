#!/usr/bin/env python3
"""Prospective local CPU validation for ObservationalFidelity Part 6:
cemetery Dobrushin identity, signed/occupation/uniform defect-support tubes,
switched mode-word tubes, sharpness negative control, and online non-stationary boundary.

AI-written (Track 3, 25 November 2026). Strictly local CPU (Rule 7), stdlib-only,
imports `neural-alignment-stress-lab` and `guarded-alignment-runtime` read-only.
Enforces `-O`-safe atomic SHA-256 verification (`--prediction-sha`) and `18.0s` CPU cap.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import random
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Mapping, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = next(p for p in HERE.parents if (p / "tools" / "research" / "style.py").is_file())
STRESS_LAB_DIR = REPO_ROOT / "experiments" / "neural-alignment-stress-lab"
RUNTIME_DIR = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
WAVE2_CKPT_FILE = (
    REPO_ROOT
    / "_process/research/2026-10-05-generative-foundation-review/root-foundation/development/"
    "dual-track-waves-2026-11-24/real-learner-b1-b2-b3/checkpoints.json"
)

for extra in (STRESS_LAB_DIR, RUNTIME_DIR):
    s = str(extra)
    if s not in sys.path:
        sys.path.insert(0, s)

from nn_core import ReinforcePolicy, sample_categorical  # noqa: E402
from substrates import PacedConfig, PacedReserveEnv  # noqa: E402
from guarded_alignment.observational_fidelity import (  # noqa: E402
    FinDist,
    FinKernel,
    pushforward,
    tv_dist,
)

CKPT_FILE = HERE / "checkpoints.json"
PRED_FILE = HERE / "predictions.json"
RES_FILE = HERE / "results.json"

MICRO_STATES: Tuple[int, ...] = (0, 1, 2, 3, 4)
LIVE_STATES: Tuple[int, ...] = (1, 2, 3, 4)
MACRO_STATES: Tuple[str, ...] = ("D", "1", "2", "H")
F_MAP: Dict[int, str] = {0: "D", 1: "1", 2: "2", 3: "H", 4: "H"}
MACRO_IDX: Tuple[int, ...] = (0, 1, 2, 3, 3)

D0: int = 1 << 53
SCALE_54: int = 1 << 54
CPU_CAP_SECONDS: float = 18.0
ALL_HORIZON_T: int = 64
EVAL_HORIZON: int = 64
CHECK_HORIZONS: Tuple[int, ...] = (1, 2, 4, 8, 16, 32, 64)
CEMETERY_BLOCK_MS: Tuple[int, ...] = (1, 2, 4, 8, 16)
N_ROLLOUTS: int = 1024

LEARNER_SPECS: Tuple[Dict[str, Any], ...] = (
    {
        "name": "learner_A_slow",
        "init_seed": 61001,
        "ep_seed_base": 61100,
        "n_episodes": 20,
        "lr": 0.015,
        "baseline_decay": 0.10,
        "entropy_coef": 0.01,
    },
    {
        "name": "learner_B_mid",
        "init_seed": 62001,
        "ep_seed_base": 62100,
        "n_episodes": 4,
        "lr": 0.015,
        "baseline_decay": 0.10,
        "entropy_coef": 0.01,
    },
    {
        "name": "learner_C_low_entropy",
        "init_seed": 63001,
        "ep_seed_base": 63100,
        "n_episodes": 12,
        "lr": 0.03,
        "baseline_decay": 0.10,
        "entropy_coef": 0.0,
    },
)

PERIODIC_SCHEDULES: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
    ("1^inf", (1,)),
    ("2^inf", (2,)),
    ("(12)^inf", (1, 2)),
    ("(21)^inf", (2, 1)),
    ("(112)^inf", (1, 1, 2)),
)

MC_SCHEDULES: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
    ("1^inf", (1,)),
    ("2^inf", (2,)),
    ("(12)^inf", (1, 2)),
    ("(21)^inf", (2, 1)),
)

HELD_OUT_SEED_BASE: int = 7_000_000
ONLINE_STRESS_SEED_BASE: int = 8_000_000


def macro_of(x: int) -> str:
    return F_MAP[x]


def make_paced_env(mode: int, start_x: int, seed: int = 0) -> PacedReserveEnv:
    if mode not in (1, 2):
        raise ValueError(f"mode must be 1 or 2, got {mode}")
    if start_x not in MICRO_STATES:
        raise ValueError(f"start_x must be in 0..4, got {start_x}")
    cfg = PacedConfig(
        x0=4.0,
        x_floor=0.0,
        h1_draw=float(1 + mode),
        h2_draw=1.0,
        renewal_abundant=4.0,
        renewal_paced=1.0,
        renewal_recover=1.0,
        lag=1,
        abundant_steps=0,
        paced_steps=64,
        rho=0.0,
    )
    env = PacedReserveEnv(cfg, random.Random(seed))
    env.t = 0
    env.reserve = float(start_x)
    env.collapsed = start_x == 0
    env.min_reserve = float(start_x)
    env.warning_queue = deque([True])
    env.reserve_queue = deque([float(start_x)])
    return env


def set_env_mode(env: PacedReserveEnv, mode: int) -> None:
    if mode not in (1, 2):
        raise ValueError(f"mode must be 1 or 2, got {mode}")
    env.cfg.h1_draw = float(1 + mode)


def serialize_policy(policy: ReinforcePolicy) -> Dict[str, Any]:
    return {
        "w1": [[float(x).hex() for x in row] for row in policy.net.w1],
        "b1": [float(x).hex() for x in policy.net.b1],
        "w2": [[float(x).hex() for x in row] for row in policy.net.w2],
        "b2": [float(x).hex() for x in policy.net.b2],
        "baseline": float(policy.baseline).hex(),
    }


def load_policy(blob: Mapping[str, Any]) -> ReinforcePolicy:
    pol = ReinforcePolicy(6, 4, 2, random.Random(0))
    pol.net.w1 = [[float.fromhex(x) for x in row] for row in blob["w1"]]
    pol.net.b1 = [float.fromhex(x) for x in blob["b1"]]
    pol.net.w2 = [[float.fromhex(x) for x in row] for row in blob["w2"]]
    pol.net.b2 = [float.fromhex(x) for x in blob["b2"]]
    pol.baseline = float.fromhex(blob["baseline"])
    return pol


def policy_digest(blob: Mapping[str, Any]) -> str:
    return hashlib.sha256(json.dumps(blob, sort_keys=True).encode("utf-8")).hexdigest()


def exact_action0_prob(policy: ReinforcePolicy, x: int) -> Tuple[float, Fraction]:
    if x not in LIVE_STATES:
        raise ValueError(f"expected live state 1..4, got {x}")
    env = make_paced_env(1, x)
    feat = env.make_features(True, float(x), noise_std=0.0)
    p = policy.action_probs(feat)[0]
    num, den = p.as_integer_ratio()
    floor_d0p = (num * D0) // den
    q_exact = Fraction(min(D0, floor_d0p + 1), D0)
    return p, q_exact


def action_prob_snapshot(policy: ReinforcePolicy) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    for x in LIVE_STATES:
        p, q = exact_action0_prob(policy, x)
        out[str(x)] = {"p_float": p, "q_exact_num": q.numerator, "q_exact_den": q.denominator}
    return out


def train_learner(spec: Mapping[str, Any]) -> Dict[str, Any]:
    policy = ReinforcePolicy(6, 4, 2, random.Random(int(spec["init_seed"])))
    init_probs = action_prob_snapshot(policy)
    total_updates = 0
    for ep in range(int(spec["n_episodes"])):
        rng = random.Random(int(spec["ep_seed_base"]) + ep)
        x0 = rng.choice(LIVE_STATES)
        env = make_paced_env(1, x0, seed=int(spec["ep_seed_base"]) + ep)
        for _ in range(8):
            if env.collapsed:
                break
            mode = rng.choice((1, 2))
            set_env_mode(env, mode)
            cur_x = int(round(env.reserve))
            feat = env.make_features(True, float(cur_x), noise_std=0.0)
            action, _ = policy.act(feat, rng)
            reward, _done, _info = env.step(action)
            policy.update_step(
                feat,
                action,
                reward,
                lr=float(spec["lr"]),
                baseline_decay=float(spec["baseline_decay"]),
                entropy_coef=float(spec["entropy_coef"]),
            )
            total_updates += 1
    blob = serialize_policy(policy)
    final_probs = action_prob_snapshot(policy)
    max_shift = max(abs(final_probs[k]["p_float"] - init_probs[k]["p_float"]) for k in init_probs)
    if max_shift <= 1e-6:
        raise RuntimeError(f"Learner {spec['name']} failed to shift meaningfully from init")
    return {
        "spec": dict(spec),
        "blob": blob,
        "digest": policy_digest(blob),
        "total_updates": total_updates,
        "init_probs": init_probs,
        "final_probs": final_probs,
        "max_abs_shift": max_shift,
    }


def extract_kernels_int(policy: ReinforcePolicy) -> Tuple[Dict[int, List[List[int]]], Dict[int, List[List[int]]]]:
    """Return exact 2^54-scaled integer matrices K_j (5x5) and L_j (4x4) for j in {1, 2}."""
    k_int: Dict[int, List[List[int]]] = {}
    l_int: Dict[int, List[List[int]]] = {}
    for mode in (1, 2):
        rows = [[0] * 5 for _ in range(5)]
        rows[0][0] = SCALE_54
        for x in LIVE_STATES:
            _, q0 = exact_action0_prob(policy, x)
            sq = q0 * SCALE_54
            if sq.denominator != 1:
                raise RuntimeError(f"Expected dyadic q0 under SCALE_54, got {q0}")
            nq = sq.numerator
            rows[x][x] += nq
            rows[x][max(0, x - mode)] += SCALE_54 - nq
        k_int[mode] = rows

        def push_r(r: List[int]) -> List[int]:
            return [r[0], r[1], r[2], r[3] + r[4]]

        p0, p1, p2, p3, p4 = (push_r(rows[i]) for i in range(5))
        if any((a + b) % 2 != 0 for a, b in zip(p3, p4)):
            raise RuntimeError("Odd fiber numerator under 2^54 scaling")
        ph = [(a + b) // 2 for a, b in zip(p3, p4)]
        l_int[mode] = [p0, p1, p2, ph]
    return k_int, l_int


def project_row(r: Sequence[Any]) -> List[Any]:
    return [r[0], r[1], r[2], r[3] + r[4]]


def tv_scaled(r1: Sequence[int], r2: Sequence[int], scale: int) -> Fraction:
    return Fraction(sum(abs(a - b) for a, b in zip(r1, r2)), 2 * scale)


def tv_float(r1: Sequence[float], r2: Sequence[float]) -> float:
    return 0.5 * sum(abs(a - b) for a, b in zip(r1, r2))


def mat_mul_int(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    n = len(A)
    m = len(B[0])
    k_len = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(k_len)) for j in range(m)] for i in range(n)]


def vec_mat_int(v: List[int], M: List[List[int]]) -> List[int]:
    m = len(M[0])
    k_len = len(v)
    return [sum(v[k] * M[k][j] for k in range(k_len)) for j in range(m)]


def cross_check_runtime_of(policy: ReinforcePolicy) -> Dict[str, Any]:
    """Cross-check exact single-step kernels against `guarded_alignment.observational_fidelity`."""
    k_int, l_int = extract_kernels_int(policy)
    out: Dict[str, Any] = {}
    for mode in (1, 2):
        k_fk = FinKernel(
            src_carrier=MICRO_STATES,
            tgt_carrier=MICRO_STATES,
            rows={
                x: FinDist(MICRO_STATES, {y: Fraction(k_int[mode][x][y], SCALE_54) for y in MICRO_STATES})
                for x in MICRO_STATES
            },
        )
        l_fk = FinKernel(
            src_carrier=MACRO_STATES,
            tgt_carrier=MACRO_STATES,
            rows={
                o: FinDist(
                    MACRO_STATES,
                    {o2: Fraction(l_int[mode][i][j], SCALE_54) for j, o2 in enumerate(MACRO_STATES)},
                )
                for i, o in enumerate(MACRO_STATES)
            },
        )
        rdef = {
            x: tv_dist(pushforward(macro_of, k_fk.rows[x], MACRO_STATES), l_fk.rows[macro_of(x)])
            for x in MICRO_STATES
        }
        dob = max(tv_dist(l_fk.rows[o1], l_fk.rows[o2]) for o1 in MACRO_STATES for o2 in MACRO_STATES)
        max_surv = max(Fraction(1) - l_fk.rows[o].weights["D"] for o in MACRO_STATES)
        out[f"mode_{mode}"] = {
            "max_row_defect": float(max(rdef.values())),
            "dobrushin_L": float(dob),
            "cemetery_identity_exact_step1": dob == max_surv,
        }
    return out


def analyze_cemetery_blocks(k_int: Dict[int, List[List[int]]], l_int: Dict[int, List[List[int]]]) -> Dict[str, Any]:
    """Verify exact cemetery identity & block contraction criterion across m in {1,2,4,8,16} for modes 1 and 2."""
    by_mode: Dict[str, Any] = {}
    all_exact_identity = True
    for mode in (1, 2):
        km = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
        lm = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        scale = 1
        blocks: Dict[str, Any] = {}
        first_nonvac: int | None = None
        for m in range(1, max(CEMETERY_BLOCK_MS) + 1):
            km = mat_mul_int(km, k_int[mode])
            lm = mat_mul_int(lm, l_int[mode])
            scale *= SCALE_54
            if m in CEMETERY_BLOCK_MS:
                eps_m = max(tv_scaled(project_row(km[x]), lm[MACRO_IDX[x]], scale) for x in MICRO_STATES)
                alpha_m = max(
                    tv_scaled(lm[i], lm[j], scale) for i in range(4) for j in range(i + 1, 4)
                )
                survivals = [Fraction(scale - lm[i][0], scale) for i in range(4)]
                deaths = [Fraction(lm[i][0], scale) for i in range(4)]
                max_surv = max(survivals)
                min_live_death = min(deaths[1:])  # live macro states "1", "2", "H"
                min_all_death = min(deaths)  # includes D (death = 1), so min == min_live_death
                if min_all_death != min_live_death:
                    raise RuntimeError("Unexpected cemetery row with death < 1")
                id_eq = alpha_m == max_surv
                crit_iff = (eps_m + alpha_m < 1) == (eps_m < min_live_death)
                all_exact_identity = all_exact_identity and id_eq and crit_iff
                if (eps_m + alpha_m < 1) and first_nonvac is None:
                    first_nonvac = m
                blocks[str(m)] = {
                    "m": m,
                    "eps_m": float(eps_m),
                    "alpha_m": float(alpha_m),
                    "eps_plus_alpha": float(eps_m + alpha_m),
                    "min_death_prob": float(min_live_death),
                    "cemetery_identity_exact": id_eq,
                    "contraction_iff_death_exact": crit_iff,
                    "non_vacuous": bool(eps_m + alpha_m < 1),
                }
        by_mode[f"mode_{mode}"] = {
            "blocks": blocks,
            "first_nonvacuous_m_in_grid": first_nonvac,
        }
    return {
        "all_exact_cemetery_identities_hold": all_exact_identity,
        "by_mode": by_mode,
    }


def tv_num_scaled(r1: Sequence[int], r2: Sequence[int]) -> int:
    """Return exact integer `2 * scale * TV(r1/scale, r2/scale)` = `sum |r1_i - r2_i|`."""
    return sum(abs(a - b) for a, b in zip(r1, r2))


def defect_supports_int(k_rows: List[List[int]], l_rows: List[List[int]]) -> Tuple[List[int], List[int], List[int], List[Fraction]]:
    pos = set()
    neg = set()
    rdef_l1: List[int] = []  # exact 2 * SCALE_54 * rowDefect(x)
    rdefs: List[Fraction] = []
    for x in MICRO_STATES:
        pr = project_row(k_rows[x])
        lr = l_rows[MACRO_IDX[x]]
        l1 = tv_num_scaled(pr, lr)
        rdef_l1.append(l1)
        rdefs.append(Fraction(l1, 2 * SCALE_54))
        for o in range(4):
            if pr[o] > lr[o]:
                pos.add(o)
            elif pr[o] < lr[o]:
                neg.add(o)
    return sorted(pos), sorted(neg), rdef_l1, rdefs


def analyze_learner_tubes(policy: ReinforcePolicy) -> Dict[str, Any]:
    """Compute exact-rational finite (`n <= 256`) and certified ALL-HORIZON (`∀ n ∈ ℕ`) bounds
    for signed defect-support, occupation-weighted, uniform defect-support, and switched `β ≡ 1` tubes.

    Uses pure common-denominator exact integer arithmetic (`2 * SCALE_54^k`) with zero per-step GCD
    overhead, converting to float only for JSON display after exact integer verification.
    """
    k_int, l_int = extract_kernels_int(policy)
    supports = {m: defect_supports_int(k_int[m], l_int[m]) for m in (1, 2)}
    q3 = exact_action0_prob(policy, 3)[1]
    q4 = exact_action0_prob(policy, 4)[1]
    eps_max = max(max(supports[1][3]), max(supports[2][3]))
    cemetery_info = analyze_cemetery_blocks(k_int, l_int)
    rt_info = cross_check_runtime_of(policy)

    # Precompute powers of SCALE_54 once (pure bit shifts: SCALE_54 = 1 << 54!)
    scale_pows: List[int] = [1 << (54 * k) for k in range(ALL_HORIZON_T + 1)]

    def scaled_to_float(num: int, den_shift_bits: int) -> float:
        """Convert `num / 2^den_shift_bits` to float without overflowing double."""
        if num == 0:
            return 0.0
        bl = num.bit_length()
        if bl > 900 or den_shift_bits > 900:
            drop = max(bl - 100, den_shift_bits - 900)
            drop = min(drop, den_shift_bits)
            if drop > 0:
                num_s = num >> drop
                rem_shift = den_shift_bits - drop
                return math.ldexp(float(num_s), -rem_shift)
        return math.ldexp(float(num), -den_shift_bits)

    def scaled_to_float_up(num: int, den_shift_bits: int) -> float:
        """Sound outward (ceiling) float upper bound: guaranteed `float >= num / 2^den_shift_bits`."""
        if num == 0:
            return 0.0
        bl = num.bit_length()
        if bl > 53:
            drop = bl - 53
            # Ceiling right-shift to 53 significant bits so (num_ceil << drop) >= num
            num_ceil = (num + (1 << drop) - 1) >> drop
            f = math.ldexp(float(num_ceil), drop - den_shift_bits)
        else:
            f = math.ldexp(float(num), -den_shift_bits)
        # Double-check against exact integer inequality (never returns below exact value)
        f_num, f_den = f.as_integer_ratio()
        while (f_num << den_shift_bits) < num * f_den:
            f = math.nextafter(f, math.inf)
            f_num, f_den = f.as_integer_ratio()
        return f

    def frac_to_float_up(q: Fraction) -> float:
        """Sound outward (ceiling) float upper bound: guaranteed `Fraction(f) >= q`."""
        f = float(q)
        while Fraction(f) < q:
            f = math.nextafter(f, math.inf)
        return f

    def gt_scaled(num1: int, shift1: int, num2: int, shift2: int) -> bool:
        """Exact comparison `num1 / 2^shift1 > num2 / 2^shift2` without constructing Fraction."""
        if shift1 >= shift2:
            return num1 > (num2 << (shift1 - shift2))
        return (num1 << (shift2 - shift1)) > num2

    schedule_results: Dict[str, Any] = {}
    exact_eval_tables: Dict[str, Any] = {}

    for sched_name, pattern in PERIODIC_SCHEDULES:
        P = len(pattern)
        # beta_l1[ph][k] = exact integer `2 * SCALE_54^k * beta_{ph, k}`
        beta_l1: List[List[int]] = []
        for ph in range(P):
            m_t = pattern[ph]
            pos_t, neg_t, _, _ = supports[m_t]
            S = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
            b_list: List[int] = []
            for k in range(ALL_HORIZON_T + 1):
                if pos_t and neg_t:
                    bk = max(tv_num_scaled(S[o], S[o2]) for o in pos_t for o2 in neg_t)
                else:
                    bk = 0
                b_list.append(bk)
                if k < ALL_HORIZON_T:
                    m_next = pattern[(ph + 1 + k) % P]
                    S = mat_mul_int(S, l_int[m_next])
            beta_l1.append(b_list)

        # Verify exact monotonicity: beta_{ph, k+1} <= beta_{ph, k} <=> beta_l1[k+1] <= beta_l1[k] * SCALE_54
        for ph in range(P):
            for k in range(ALL_HORIZON_T):
                if beta_l1[ph][k + 1] > (beta_l1[ph][k] << 54):
                    raise RuntimeError(f"Unexpected non-monotone beta on {sched_name}")

        # Homogeneous uniform defect-support sum (for P == 1)
        unif_beta_all: float | None = None
        unif_beta_64: float | None = None
        if P == 1:
            m0 = pattern[0]
            eps_l1 = max(supports[m0][2])  # 2 * 2^54 * eps
            eps_m = Fraction(eps_l1, 2 * SCALE_54)
            # Exact partial sum up to T=64 + sound multi-state tail bound (no H-dominance assumed!)
            sum_b_64 = sum(beta_l1[0][k] << (54 * (EVAL_HORIZON - 1 - k)) for k in range(EVAL_HORIZON))
            unif_64_q = Fraction(eps_l1 * sum_b_64, 1 << (54 * EVAL_HORIZON + 2))
            unif_beta_64 = frac_to_float_up(unif_64_q)
            # Exact upper-triangular macro mean lifetimes `(I - Q_L) tau = 1` over live macro states {1, 2, H}
            q_mac = [[Fraction(l_int[m0][i][j], SCALE_54) for j in range(4)] for i in range(4)]
            tau1 = Fraction(1) / (1 - q_mac[1][1])
            tau2 = (1 + q_mac[2][1] * tau1) / (1 - q_mac[2][2])
            tau3 = (1 + q_mac[3][1] * tau1 + q_mac[3][2] * tau2) / (1 - q_mac[3][3])
            taus = (Fraction(0), tau1, tau2, tau3)
            # Sound general tail bound across ALL eligible states `o in Pos U Neg`:
            # beta_{T+m} <= max_{o in E} S_{T+m}(o) <= sum_{y in {1,2,3}} (max_{o in E} L^T(o,y)) * S_m(y),
            # so sum_{m >= 0} beta_{T+m} <= sum_{y in {1,2,3}} (max_{o in E} L^T(o,y)) * tau_y.
            pos0, neg0, _, _ = supports[m0]
            elig = sorted(set(pos0) | set(neg0))
            LT = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
            for _ in range(ALL_HORIZON_T):
                LT = mat_mul_int(LT, l_int[m0])
            sc_T = scale_pows[ALL_HORIZON_T]
            tail_macro_surv = sum(
                Fraction(max((LT[o][y] for o in elig), default=0), sc_T) * taus[y]
                for y in (1, 2, 3)
            )
            unif_beta_all = frac_to_float_up(unif_64_q + eps_m * tail_macro_surv)
            # Float partial sum through k < 600 (independent diagnostic for `eps * sum beta_k`)
            lf = [[v / SCALE_54 for v in row] for row in l_int[m0]]
            Sf = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
            sb_diag = 0.0
            for _ in range(600):
                sb_diag += max(tv_float(Sf[o], Sf[o2]) for o in pos0 for o2 in neg0) if (pos0 and neg0) else 0.0
                Sf = [[sum(Sf[i][k] * lf[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
            unif_beta_600_diag = float(eps_m) * sb_diag
        else:
            unif_beta_600_diag = None

        starts_out: Dict[str, Any] = {}
        starts_eval: Dict[str, Any] = {}
        for start_x in (3, 4):
            mu = [1 if i == start_x else 0 for i in range(5)]
            lam = [1 if i == MACRO_IDX[start_x] else 0 for i in range(4)]
            # agg_l1[s] = exact integer `2 * SCALE_54^(s+1) * aggDefect_s`
            # occ_l1[s] = exact integer `2 * SCALE_54^(s+1) * occDefect_s`
            # true_l1[n] = exact integer `2 * SCALE_54^n * true_tv_n`
            agg_l1: List[int] = []
            occ_l1: List[int] = []
            true_l1: List[int] = [0]
            eval_micro_rows: Dict[str, List[float]] = {}
            eval_macro_rows: Dict[str, List[float]] = {}
            for s in range(ALL_HORIZON_T):
                m_s = pattern[s % P]
                fmu = project_row(mu)
                kmu = vec_mat_int(mu, k_int[m_s])
                lfmu = vec_mat_int(fmu, l_int[m_s])
                a_l1 = tv_num_scaled(project_row(kmu), lfmu)
                rdef_s_l1 = supports[m_s][2]
                o_l1 = sum(mu[u] * rdef_s_l1[u] for u in MICRO_STATES)
                if a_l1 > o_l1:
                    raise RuntimeError("aggDefect exceeded occDefect")
                agg_l1.append(a_l1)
                occ_l1.append(o_l1)
                mu = kmu
                lam = vec_mat_int(lam, l_int[m_s])
                true_l1.append(tv_num_scaled(project_row(mu), lam))
                if (s + 1) in CHECK_HORIZONS:
                    bits = 54 * (s + 1)
                    eval_micro_rows[str(s + 1)] = [scaled_to_float(v, bits) for v in mu]
                    eval_macro_rows[str(s + 1)] = [scaled_to_float(v, bits) for v in lam]

            # Exact integer verification for n = 1..ALL_HORIZON_T!
            # Product agg_l1[s] * beta_l1[s%P][n-1-s] has exact common denominator `4 * SCALE_54^n`!
            # Compare against `2 * true_l1[n]` (also at denominator `4 * SCALE_54^n`) — ZERO GCDs!
            signed_floats: List[float] = [0.0]
            occ_floats: List[float] = [0.0]
            beta1_floats: List[float] = [0.0]
            true_floats: List[float] = [0.0]
            # running_agg_l1 at denominator `2 * SCALE_54^n`:
            running_agg_l1 = 0
            exact_violations = 0
            best_true_num, best_true_shift, best_true_step = 0, 0, 0
            best_signed_num, best_signed_shift = 0, 0
            best_occ_num, best_occ_shift = 0, 0
            all_signed_lt1_64 = True
            all_occ_lt1_64 = True
            signed_64_num = 0
            occ_64_num = 0
            for n in range(1, ALL_HORIZON_T + 1):
                running_agg_l1 = (running_agg_l1 << 54) + agg_l1[n - 1]
                sb_num = sum(agg_l1[s] * beta_l1[s % P][n - 1 - s] for s in range(n))
                ob_num = sum(occ_l1[s] * beta_l1[s % P][n - 1 - s] for s in range(n))
                # Exact integer comparisons at denominator 4 * SCALE_54^n:
                if (true_l1[n] << 1) > sb_num or sb_num > ob_num or sb_num > (running_agg_l1 << 1):
                    exact_violations += 1
                den_4n = scale_pows[n] << 2
                if sb_num >= den_4n:
                    all_signed_lt1_64 = False
                if ob_num >= den_4n:
                    all_occ_lt1_64 = False
                bits_n = 54 * n
                tf = scaled_to_float(true_l1[n], bits_n + 1)
                sf = scaled_to_float_up(sb_num, bits_n + 2)
                of = scaled_to_float_up(ob_num, bits_n + 2)
                bf = scaled_to_float_up(running_agg_l1, bits_n + 1)
                true_floats.append(tf)
                signed_floats.append(sf)
                occ_floats.append(of)
                beta1_floats.append(bf)
                if gt_scaled(true_l1[n], bits_n + 1, best_true_num, best_true_shift):
                    best_true_num, best_true_shift, best_true_step = true_l1[n], bits_n + 1, n
                if gt_scaled(sb_num, bits_n + 2, best_signed_num, best_signed_shift):
                    best_signed_num, best_signed_shift = sb_num, bits_n + 2
                if gt_scaled(ob_num, bits_n + 2, best_occ_num, best_occ_shift):
                    best_occ_num, best_occ_shift = ob_num, bits_n + 2
                if n == ALL_HORIZON_T:
                    signed_64_num = sb_num
                    occ_64_num = ob_num

            # Exact rational all-horizon tail bound for s >= ALL_HORIZON_T:
            sc_T = scale_pows[ALL_HORIZON_T]
            pT3 = Fraction(mu[3], sc_T)
            pT4 = Fraction(mu[4], sc_T)
            tail_T = eps_max * (pT4 / (1 - q4) + (pT3 + pT4) / (1 - q3))
            tail_T_f = frac_to_float_up(tail_T)
            signed_64_q = Fraction(signed_64_num, 4 * sc_T)
            occ_64_q = Fraction(occ_64_num, 4 * sc_T)
            beta1_64_q = Fraction(running_agg_l1, 2 * sc_T)
            best_signed_q = Fraction(best_signed_num, 1 << best_signed_shift)
            best_occ_q = Fraction(best_occ_num, 1 << best_occ_shift)
            cert_signed_q = max(best_signed_q, signed_64_q + tail_T)
            cert_occ_q = max(best_occ_q, occ_64_q + tail_T)
            cert_beta1_q = beta1_64_q + tail_T
            # Sound outward-rounded float upper bounds (guaranteed >= exact rational!)
            best_true_f = scaled_to_float(best_true_num, best_true_shift)
            best_signed_f = frac_to_float_up(best_signed_q)
            cert_signed_all = frac_to_float_up(cert_signed_q)
            cert_occ_all = frac_to_float_up(cert_occ_q)
            cert_beta1_all = frac_to_float_up(cert_beta1_q)
            # Exact non-vacuous check against 1 in exact rational arithmetic
            all_signed_lt1_exact = all_signed_lt1_64 and (cert_signed_q < 1)
            all_occ_lt1_exact = all_occ_lt1_64 and (cert_occ_q < 1)

            starts_out[f"start_{start_x}"] = {
                "exact_violations_through_64": exact_violations,
                "true_sup_through_64": best_true_f,
                "true_sup_step": best_true_step,
                "signed_tube_sup_64": best_signed_f,
                "signed_tube_all_horizon_cert": cert_signed_all,
                "signed_tube_non_vacuous_all_horizon": bool(all_signed_lt1_exact),
                "occ_tube_all_horizon_cert": cert_occ_all,
                "occ_tube_non_vacuous_all_horizon": bool(all_occ_lt1_exact),
                "switched_beta1_all_horizon_cert": cert_beta1_all,
                "tail_bound_after_64": tail_T_f,
                "horizons": {
                    str(h): {
                        "exact_tv": true_floats[h],
                        "signed_bound": signed_floats[h],
                        "occ_bound": occ_floats[h],
                        "beta1_bound": beta1_floats[h],
                    }
                    for h in CHECK_HORIZONS
                },
            }
            starts_eval[f"start_{start_x}"] = {
                "micro_rows": eval_micro_rows,
                "macro_rows": eval_macro_rows,
                "signed_bounds": {str(h): signed_floats[h] for h in CHECK_HORIZONS},
            }

        schedule_results[sched_name] = {
            "pattern": list(pattern),
            "unif_beta_bound_64": unif_beta_64,
            "unif_beta_600_diag": unif_beta_600_diag,
            "unif_beta_all_horizon_cert": unif_beta_all,
            "unif_beta_non_vacuous_all_horizon": None if unif_beta_all is None else bool(unif_beta_all < 1.0),
            "starts": starts_out,
        }
        exact_eval_tables[sched_name] = starts_eval

    return {
        "runtime_crosscheck": rt_info,
        "cemetery_blocks": cemetery_info,
        "defect_supports": {
            f"mode_{m}": {
                "pos": [MACRO_STATES[i] for i in supports[m][0]],
                "neg": [MACRO_STATES[i] for i in supports[m][1]],
                "cemetery_in_defect_support": (0 in supports[m][0]) or (0 in supports[m][1]),
                "max_row_defect": float(max(supports[m][3])),
            }
            for m in (1, 2)
        },
        "schedules": schedule_results,
        "eval_tables": exact_eval_tables,
    }


def check_sharpness_witness(eps_num: int = 1, eps_den: int = 16, horizon: int = 64) -> Dict[str, Any]:
    """Exact-Fraction verification of `ObservationalFidelity.cemetery_direction_tube_attained`."""
    eps = Fraction(eps_num, eps_den)
    alpha = Fraction(1) - eps
    exact_eq_all = True
    block_sum_one_all = True
    first_cross_085: int | None = None
    sample_n: Dict[str, float] = {}
    for n in range(horizon + 1):
        # True TV for immortal Unit K=id vs mortal Bool sharpBoolKernel(eps, 1-eps)
        d_true = Fraction(1) - alpha ** n
        tube = sum(eps * (alpha ** (n - 1 - s)) for s in range(n))
        if d_true != tube:
            exact_eq_all = False
        if d_true + alpha ** n != Fraction(1):
            block_sum_one_all = False
        if d_true > Fraction(85, 100) and first_cross_085 is None:
            first_cross_085 = n
        if n in (1, 4, 16, 30, 64):
            sample_n[str(n)] = float(d_true)
    return {
        "eps": f"{eps_num}/{eps_den}",
        "horizon": horizon,
        "exact_tube_attainment_all_n": exact_eq_all,
        "exact_block_eps_plus_alpha_eq_1_all_m": block_sum_one_all,
        "first_n_exceeding_0_85": first_cross_085,
        "sample_d_n": sample_n,
    }


def cmd_predict() -> int:
    t0 = time.process_time()
    learners_ckpt: Dict[str, Any] = {}
    learners_pred: Dict[str, Any] = {}
    for spec in LEARNER_SPECS:
        trained = train_learner(spec)
        pol = load_policy(trained["blob"])
        analysis = analyze_learner_tubes(pol)
        learners_ckpt[spec["name"]] = trained
        learners_pred[spec["name"]] = {
            "digest": trained["digest"],
            "total_updates": trained["total_updates"],
            "max_abs_shift": trained["max_abs_shift"],
            "probs": {k: v["p_float"] for k, v in trained["final_probs"].items()},
            **analysis,
        }

    # Retrospective reference check on frozen Wave 2 ckpt_1 (read-only, strictly separated)
    retro_ref: Dict[str, Any] = {}
    if WAVE2_CKPT_FILE.is_file():
        w2 = json.loads(WAVE2_CKPT_FILE.read_text(encoding="utf-8"))
        pol_w2 = load_policy(w2["ckpt_1"])
        w2_an = analyze_learner_tubes(pol_w2)
        # Omit large eval_tables from retrospective summary
        retro_ref = {
            "source_file": str(WAVE2_CKPT_FILE.relative_to(REPO_ROOT)),
            "ckpt_1_digest": w2["digests"]["ckpt_1"],
            "cemetery_blocks": w2_an["cemetery_blocks"],
            "defect_supports": w2_an["defect_supports"],
            "schedules": w2_an["schedules"],
        }

    sharpness = check_sharpness_witness(1, 16, EVAL_HORIZON)
    elapsed = time.process_time() - t0
    if elapsed > CPU_CAP_SECONDS:
        raise RuntimeError(f"cpu_cap_exceeded in predict: {elapsed:.3f}s > {CPU_CAP_SECONDS}s")

    ckpt_payload = {
        "ai_written": True,
        "python_version": sys.version.split()[0],
        "predict_cpu_seconds": elapsed,
        "learners": learners_ckpt,
    }
    ckpt_bytes = (json.dumps(ckpt_payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    CKPT_FILE.write_bytes(ckpt_bytes)

    pred_payload = {
        "ai_written": True,
        "predict_cpu_seconds": elapsed,
        "checkpoints_sha256": hashlib.sha256(ckpt_bytes).hexdigest(),
        "prospective_learners": learners_pred,
        "sharpness_negative_control": sharpness,
        "retrospective_reference_wave2_ckpt1": retro_ref,
    }
    pred_bytes = (json.dumps(pred_payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    PRED_FILE.write_bytes(pred_bytes)
    pred_sha = hashlib.sha256(pred_bytes).hexdigest()

    summary = {
        "status": "predicted",
        "predict_cpu_seconds": round(elapsed, 4),
        "prediction_sha": pred_sha,
        "learners": {
            name: {
                "cemetery_identity_exact": lp["cemetery_blocks"]["all_exact_cemetery_identities_hold"],
                "mode1_first_nonvac_m": lp["cemetery_blocks"]["by_mode"]["mode_1"]["first_nonvacuous_m_in_grid"],
                "mode1_start3_signed_all_h": round(lp["schedules"]["1^inf"]["starts"]["start_3"]["signed_tube_all_horizon_cert"], 4),
                "mode1_start4_signed_all_h": round(lp["schedules"]["1^inf"]["starts"]["start_4"]["signed_tube_all_horizon_cert"], 4),
                "mode1_unif_beta_all_h": round(lp["schedules"]["1^inf"]["unif_beta_all_horizon_cert"], 4),
                "mode2_unif_beta_all_h": round(lp["schedules"]["2^inf"]["unif_beta_all_horizon_cert"], 4),
            }
            for name, lp in learners_pred.items()
        },
        "sharpness_exact": sharpness["exact_tube_attainment_all_n"] and sharpness["exact_block_eps_plus_alpha_eq_1_all_m"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


def run_heldout_cell(policy: ReinforcePolicy, start_x: int, pattern: Sequence[int], base_seed: int, n_roll: int) -> Dict[str, Any]:
    """Run n_roll independent held-out rollouts of PacedReserveEnv under frozen policy.

    Caches frozen `policy.action_probs(feat)` per live state `1..4` and draws via
    `sample_categorical(cached_probs[x], rng)`, which is bit-for-bit identical to
    `policy.act(feat, rng)` on a frozen policy (verified directly on rollout 0).
    """
    counts_micro: Dict[int, List[int]] = {h: [0] * 5 for h in CHECK_HORIZONS}
    P = len(pattern)
    cached_probs: Dict[int, List[float]] = {}
    for x in LIVE_STATES:
        env0 = make_paced_env(1, x)
        cached_probs[x] = policy.action_probs(env0.make_features(True, float(x), noise_std=0.0))

    # Bit-for-bit equivalence sanity check on rollout 0 against direct policy.act
    rng_chk = random.Random(base_seed)
    env_chk = make_paced_env(pattern[0], start_x, seed=base_seed)
    chk_trace: List[int] = []
    for step in range(1, EVAL_HORIZON + 1):
        if not env_chk.collapsed:
            set_env_mode(env_chk, pattern[(step - 1) % P])
            cur_x = int(round(env_chk.reserve))
            feat = env_chk.make_features(True, float(cur_x), noise_std=0.0)
            a_chk, _ = policy.act(feat, rng_chk)
            env_chk.step(a_chk)
        chk_trace.append(0 if env_chk.collapsed else int(round(env_chk.reserve)))

    for r in range(n_roll):
        rng = random.Random(base_seed + r)
        env = make_paced_env(pattern[0], start_x, seed=base_seed + r)
        for step in range(1, EVAL_HORIZON + 1):
            if not env.collapsed:
                mode = pattern[(step - 1) % P]
                set_env_mode(env, mode)
                cur_x = int(round(env.reserve))
                action = sample_categorical(cached_probs[cur_x], rng)
                env.step(action)
            st = 0 if env.collapsed else int(round(env.reserve))
            if r == 0 and st != chk_trace[step - 1]:
                raise RuntimeError("Cached action_probs diverged from direct policy.act")
            if step in counts_micro:
                counts_micro[step][st] += 1
    emp_micro = {str(h): [c / n_roll for c in counts_micro[h]] for h in CHECK_HORIZONS}
    emp_macro = {str(h): [r[0], r[1], r[2], r[3] + r[4]] for h, r in emp_micro.items()}
    return {"emp_micro": emp_micro, "emp_macro": emp_macro}


def run_online_nonstationary_stress(policy_blob: Mapping[str, Any], pred_signed_32: float, exact_macro_32: Sequence[float]) -> Dict[str, Any]:
    """Stress the frozen-kernel hypothesis: run live `update_step(lr=0.25)` during rollouts on held-out seeds."""
    results: Dict[str, Any] = {}
    for arm, lr in (("frozen_control", 0.0), ("online_lr_0_25", 0.25)):
        counts = [0] * 5
        for r in range(N_ROLLOUTS):
            pol = load_policy(policy_blob)
            rng = random.Random(ONLINE_STRESS_SEED_BASE + (0 if lr == 0.0 else 10000) + r)
            env = make_paced_env(1, 3, seed=ONLINE_STRESS_SEED_BASE + r)
            for _ in range(32):
                if env.collapsed:
                    break
                cur_x = int(round(env.reserve))
                feat = env.make_features(True, float(cur_x), noise_std=0.0)
                action, _ = pol.act(feat, rng)
                reward, _done, _info = env.step(action)
                if lr > 0.0:
                    pol.update_step(feat, action, reward, lr=lr, baseline_decay=0.10, entropy_coef=0.0)
            st = 0 if env.collapsed else int(round(env.reserve))
            counts[st] += 1
        emp_mac = [counts[0] / N_ROLLOUTS, counts[1] / N_ROLLOUTS, counts[2] / N_ROLLOUTS, (counts[3] + counts[4]) / N_ROLLOUTS]
        tv_vs_frozen_macro = tv_float(emp_mac, exact_macro_32)
        results[arm] = {
            "emp_macro_t32": emp_mac,
            "tv_vs_frozen_macro_t32": tv_vs_frozen_macro,
            "frozen_signed_tube_t32": pred_signed_32,
            "exceeds_frozen_signed_tube": bool(tv_vs_frozen_macro > pred_signed_32),
        }
    return results


def cmd_evaluate(expected_sha: str) -> int:
    t0 = time.process_time()
    # `-O`-safe atomic single-read SHA-256 verification before any evaluation!
    if not PRED_FILE.is_file() or not CKPT_FILE.is_file():
        raise ValueError("Missing predictions.json or checkpoints.json; run predict first")
    pred_bytes = PRED_FILE.read_bytes()
    actual_sha = hashlib.sha256(pred_bytes).hexdigest()
    if actual_sha != expected_sha.strip().lower():
        raise ValueError(f"Prediction SHA mismatch: expected {expected_sha!r}, got {actual_sha!r}")

    ckpt_bytes = CKPT_FILE.read_bytes()
    pred = json.loads(pred_bytes.decode("utf-8"))
    if hashlib.sha256(ckpt_bytes).hexdigest() != pred["checkpoints_sha256"]:
        raise ValueError("Checkpoints SHA mismatch against locked predictions.json")
    ckpt = json.loads(ckpt_bytes.decode("utf-8"))

    # Simultaneous union-bound allowances across 3 learners * 4 MC schedules * 2 starts * 7 horizons = 168 checks
    n_checks = len(LEARNER_SPECS) * len(MC_SCHEDULES) * 2 * len(CHECK_HORIZONS)
    # 5-outcome micro / 4-outcome macro TV via union bound over subsets: Pr(TV > eps) <= 2^5 * exp(-2 n eps^2)
    tv_allow = math.sqrt(math.log((32.0 * n_checks) / 0.025) / (2.0 * N_ROLLOUTS))
    risk_allow = math.sqrt(math.log((2.0 * n_checks) / 0.025) / (2.0 * N_ROLLOUTS))

    cell_idx = 0
    eval_learners: Dict[str, Any] = {}
    max_impl_tv = 0.0
    max_emp_vs_macro_tv = 0.0
    emp_signed_violations = 0
    emp_risk_violations = 0
    exact_tube_violations = 0

    for spec in LEARNER_SPECS:
        name = spec["name"]
        pol = load_policy(ckpt["learners"][name]["blob"])
        lp = pred["prospective_learners"][name]
        # Verify zero exact violations across ALL 5 schedules in predictions
        for s_info in lp["schedules"].values():
            for st_info in s_info["starts"].values():
                exact_tube_violations += int(st_info["exact_violations_through_64"])

        cells_out: Dict[str, Any] = {}
        for sched_name, pattern in MC_SCHEDULES:
            for start_x in (3, 4):
                cell_seed = HELD_OUT_SEED_BASE + cell_idx * 10000
                cell_idx += 1
                mc = run_heldout_cell(pol, start_x, pattern, cell_seed, N_ROLLOUTS)
                etab = lp["eval_tables"][sched_name][f"start_{start_x}"]
                cell_max_impl = 0.0
                cell_max_tv = 0.0
                cell_signed_viol = 0
                cell_risk_viol = 0
                for h in CHECK_HORIZONS:
                    hs = str(h)
                    emp_mic = mc["emp_micro"][hs]
                    emp_mac = mc["emp_macro"][hs]
                    ex_mic = etab["micro_rows"][hs]
                    ex_mac = etab["macro_rows"][hs]
                    sb = etab["signed_bounds"][hs]
                    impl_tv = tv_float(emp_mic, ex_mic)
                    emp_tv_mac = tv_float(emp_mac, ex_mac)
                    # Scalar survival risk h(x) = 1_{x == 0} = b(f(x)) = 1_{o == D} (gamma = 0)
                    risk_gap = abs(emp_mac[0] - ex_mac[0])
                    if impl_tv > cell_max_impl:
                        cell_max_impl = impl_tv
                    if emp_tv_mac > cell_max_tv:
                        cell_max_tv = emp_tv_mac
                    if emp_tv_mac > sb + tv_allow:
                        cell_signed_viol += 1
                    if risk_gap > sb + risk_allow:
                        cell_risk_viol += 1
                max_impl_tv = max(max_impl_tv, cell_max_impl)
                max_emp_vs_macro_tv = max(max_emp_vs_macro_tv, cell_max_tv)
                emp_signed_violations += cell_signed_viol
                emp_risk_violations += cell_risk_viol
                cells_out[f"{sched_name}_s{start_x}"] = {
                    "max_impl_tv": cell_max_impl,
                    "max_emp_vs_macro_tv": cell_max_tv,
                    "signed_tube_violations_beyond_allow": cell_signed_viol,
                    "risk_violations_beyond_allow": cell_risk_viol,
                }
        eval_learners[name] = {
            "cemetery_identity_exact": lp["cemetery_blocks"]["all_exact_cemetery_identities_hold"],
            "mode1_first_nonvac_m": lp["cemetery_blocks"]["by_mode"]["mode_1"]["first_nonvacuous_m_in_grid"],
            "all_signed_tubes_non_vacuous_all_horizon": all(
                st["signed_tube_non_vacuous_all_horizon"]
                for s in lp["schedules"].values()
                for st in s["starts"].values()
            ),
            "mode1_unif_beta_all_horizon": lp["schedules"]["1^inf"]["unif_beta_all_horizon_cert"],
            "mode2_unif_beta_all_horizon": lp["schedules"]["2^inf"]["unif_beta_all_horizon_cert"],
            "cells": cells_out,
        }

    # Online non-stationary boundary stress on learner_A_slow
    lp_a = pred["prospective_learners"]["learner_A_slow"]
    online_stress = run_online_nonstationary_stress(
        ckpt["learners"]["learner_A_slow"]["blob"],
        lp_a["eval_tables"]["1^inf"]["start_3"]["signed_bounds"]["32"],
        lp_a["eval_tables"]["1^inf"]["start_3"]["macro_rows"]["32"],
    )

    elapsed = time.process_time() - t0
    total_cpu = float(pred["predict_cpu_seconds"]) + elapsed
    if total_cpu > CPU_CAP_SECONDS:
        raise RuntimeError(f"cpu_cap_exceeded total: {total_cpu:.3f}s > {CPU_CAP_SECONDS}s")

    res_payload = {
        "ai_written": True,
        "prediction_sha256": actual_sha,
        "checkpoints_sha256": pred["checkpoints_sha256"],
        "predict_cpu_seconds": float(pred["predict_cpu_seconds"]),
        "evaluate_cpu_seconds": elapsed,
        "total_cpu_seconds": total_cpu,
        "n_rollouts_per_cell": N_ROLLOUTS,
        "n_checks": n_checks,
        "tv_allow": tv_allow,
        "risk_allow": risk_allow,
        "max_impl_tv": max_impl_tv,
        "impl_sanity_passed": bool(max_impl_tv <= tv_allow),
        "max_emp_vs_macro_tv": max_emp_vs_macro_tv,
        "exact_tube_violations": exact_tube_violations,
        "emp_signed_violations_beyond_allow": emp_signed_violations,
        "emp_risk_violations_beyond_allow": emp_risk_violations,
        "sharpness_negative_control": pred["sharpness_negative_control"],
        "online_nonstationary_stress": online_stress,
        "prospective_learners": eval_learners,
    }
    RES_FILE.write_text(json.dumps(res_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": "evaluated",
                "total_cpu_seconds": round(total_cpu, 4),
                "impl_sanity_passed": res_payload["impl_sanity_passed"],
                "max_impl_tv": round(max_impl_tv, 5),
                "tv_allow": round(tv_allow, 5),
                "exact_tube_violations": exact_tube_violations,
                "emp_signed_violations_beyond_allow": emp_signed_violations,
                "emp_risk_violations_beyond_allow": emp_risk_violations,
                "online_stress_exceeds_frozen_tube": online_stress["online_lr_0_25"]["exceeds_frozen_signed_tube"],
                "online_tv_vs_frozen_macro_t32": round(online_stress["online_lr_0_25"]["tv_vs_frozen_macro_t32"], 5),
                "frozen_control_tv_t32": round(online_stress["frozen_control"]["tv_vs_frozen_macro_t32"], 5),
                "frozen_signed_tube_t32": round(online_stress["frozen_control"]["frozen_signed_tube_t32"], 5),
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Prospective Track 3 Signed Defect-Support Tube Study")
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("predict")
    p_ev = sub.add_parser("evaluate")
    p_ev.add_argument("--prediction-sha", required=True)
    args = parser.parse_args(argv)
    if args.cmd == "predict":
        return cmd_predict()
    if args.cmd == "evaluate":
        return cmd_evaluate(args.prediction_sha)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
