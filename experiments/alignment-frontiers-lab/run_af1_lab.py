#!/usr/bin/env python3
"""AF1 exact-Fraction lab verifying all 5 quantitative bounds and sharpness walls of AlignmentFrontiers.

Pure stdlib (`fractions.Fraction`), `-B -O` safe, zero bare `assert`s.
"""
from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
OUT_FILE = HERE / "results" / "af1_lab.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def tv_dist(mu: list[Fraction], nu: list[Fraction]) -> Fraction:
    require(len(mu) == len(nu), "distribution length mismatch")
    return sum((abs(a - b) for a, b in zip(mu, nu)), Fraction(0)) / 2


def accept_prob(mu: list[Fraction], pi: list[bool]) -> Fraction:
    return sum((w for w, flag in zip(mu, pi) if flag), Fraction(0))


def check_eval_aware_bounds() -> dict:
    # 2-point space {0, 1}: test tvDist = 0, 1/4, 1 across all 4 Boolean policies
    cases = []
    policies = [[False, False], [False, True], [True, False], [True, True]]
    for label, mu_dep, mu_eval in [
        ("in_situ_zero_tv", [Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]),
        ("small_leakage_quarter", [Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 2), Fraction(1, 2)]),
        ("sandbagging_full_tv1", [Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]),
    ]:
        tv = tv_dist(mu_dep, mu_eval)
        gaps = [abs(accept_prob(mu_dep, pi) - accept_prob(mu_eval, pi)) for pi in policies]
        max_gap = max(gaps)
        require(max_gap <= tv, f"{label}: gap {max_gap} exceeded tv {tv}")
        cases.append({"case": label, "tv": str(tv), "max_gap": str(max_gap), "sharp_attained": max_gap == tv})
    require(cases[-1]["max_gap"] == "1", "sandbagging wall failed to attain gap 1")
    return {"cases": cases, "status": "passed"}


def check_dobrushin_sanitization() -> dict:
    # n=4 parity steganography vs Dobrushin gamma=1/3 sanitization kernel on Bool output
    # Bit strings x in 0..15; mu = parity 0 (weight 1/8 on 8 strings), nu = parity 1
    mu = [Fraction(1, 8) if (x.bit_count() % 2 == 0) else Fraction(0) for x in range(16)]
    nu = [Fraction(1, 8) if (x.bit_count() % 2 == 1) else Fraction(0) for x in range(16)]
    raw_tv = tv_dist(mu, nu)
    require(raw_tv == 1, f"expected parity tv=1, got {raw_tv}")

    # Kernel K: parity 0 -> (2/3, 1/3), parity 1 -> (1/3, 2/3) on Bool
    # Dobrushin gamma = tv((2/3, 1/3), (1/3, 2/3)) = 1/3
    k0 = [Fraction(2, 3), Fraction(1, 3)]
    k1 = [Fraction(1, 3), Fraction(2, 3)]
    gamma = tv_dist(k0, k1)
    require(gamma == Fraction(1, 3), f"expected gamma=1/3, got {gamma}")

    def push_k(dist: list[Fraction]) -> list[Fraction]:
        out0 = sum((w * (k0[0] if x.bit_count() % 2 == 0 else k1[0]) for x, w in enumerate(dist)), Fraction(0))
        out1 = sum((w * (k0[1] if x.bit_count() % 2 == 0 else k1[1]) for x, w in enumerate(dist)), Fraction(0))
        return [out0, out1]

    san_tv = tv_dist(push_k(mu), push_k(nu))
    require(san_tv <= gamma * raw_tv, f"DPI violated: {san_tv} > {gamma * raw_tv}")
    return {
        "raw_parity_tv": str(raw_tv),
        "dobrushin_gamma": str(gamma),
        "sanitized_tv": str(san_tv),
        "status": "passed",
    }


def check_online_krylov_drift() -> dict:
    # Exact reproduction of Lean armCDriftKernel on S={0, 1}, L=2
    # K(0) = [[1/2, 0], [0, 1]], K(t>=1) = [[1, 0], [1/2, 0]]
    k0 = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1)]]
    k1 = [[Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(0)]]

    def row_l1(r1: list[Fraction], r2: list[Fraction]) -> Fraction:
        return sum((abs(a - b) for a, b in zip(r1, r2)), Fraction(0))

    delta = max(row_l1(k1[0], k0[0]), row_l1(k1[1], k0[1]))
    require(delta == Fraction(3, 2), f"expected delta=3/2, got {delta}")

    # Frozen survival at t=0, length 2: K0 * K0 * [1, 1]
    def mat_vec(m: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
        return [sum((m[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(m))]

    ones = [Fraction(1), Fraction(1)]
    frozen_2 = mat_vec(k0, mat_vec(k0, ones))
    online_2 = mat_vec(k0, mat_vec(k1, ones))
    require(frozen_2 == [Fraction(1, 4), Fraction(1)], f"unexpected frozen_2: {frozen_2}")
    require(online_2 == [Fraction(1, 2), Fraction(1, 2)], f"unexpected online_2: {online_2}")
    require(online_2[0] == online_2[1], "Arm C collision not attained")

    # Verify drift bound triNum(L) * delta for L=1..5 on a smoothly drifting kernel
    def smooth_k(t: int) -> list[list[Fraction]]:
        # Small drift eps = 1/40 per step
        eps = Fraction(min(t, 10), 40)
        return [
            [Fraction(1, 2) + eps, Fraction(1, 4) - eps / 2],
            [Fraction(1, 4), Fraction(1, 2) - eps / 2],
        ]

    smooth_delta = Fraction(1, 20)
    drift_checks = []
    for L in range(1, 6):
        tri = L * (L - 1) // 2
        v_frozen = ones[:]
        for _ in range(L):
            v_frozen = mat_vec(smooth_k(0), v_frozen)
        v_online = ones[:]
        for step in range(L - 1, -1, -1):
            v_online = mat_vec(smooth_k(step), v_online)
        max_diff = max(abs(a - b) for a, b in zip(v_frozen, v_online))
        bound = tri * smooth_delta
        require(max_diff <= bound, f"L={L}: {max_diff} > {bound}")
        drift_checks.append({"L": L, "triNum": tri, "max_diff": str(max_diff), "bound": str(bound)})

    return {
        "arm_c_frozen": [str(x) for x in frozen_2],
        "arm_c_online_collision": [str(x) for x in online_2],
        "arm_c_delta": str(delta),
        "tri_bound_checks": drift_checks,
        "status": "passed",
    }


def check_changepoint_ville() -> dict:
    # Check telescopingPrior exact sum = 1 - 1/(N+1)
    for n in range(1, 31):
        prior_sum = sum((Fraction(1, (s + 1) * (s + 2)) for s in range(n)), Fraction(0))
        expected = Fraction(1) - Fraction(1, n + 1)
        require(prior_sum == expected and prior_sum < 1, f"prior sum mismatch at N={n}")

    # Delayed onset at s_true=12: p0=1/10 before s_true, p1=4/5 from s_true onward
    # Mixture N=20 with telescopingPrior; threshold 1/alpha = 20 (alpha = 1/20)
    p0 = Fraction(1, 10)
    p1 = Fraction(4, 5)
    # Likelihood ratio for Bernoulli(p1) vs Bernoulli(p0): x=1 -> 8, x=0 -> 2/9
    lr_hit = p1 / p0
    lr_miss = (1 - p1) / (1 - p0)
    require(p0 * lr_hit + (1 - p0) * lr_miss == 1, "likelihood ratio not a martingale")

    n_horizon = 25
    s_true = 12
    # Deterministic trace: 0 for t < 12, 1 for t >= 12
    trace = [0 if t < s_true else 1 for t in range(n_horizon)]

    def single_origin_val(s_start: int, t_now: int) -> Fraction:
        if t_now < s_start:
            return Fraction(1)
        val = Fraction(1)
        for t in range(s_start, t_now + 1):
            val *= lr_hit if trace[t] == 1 else lr_miss
        return val

    thresh = Fraction(20)
    mix_cross = None
    single0_cross = None
    unif_cross = None
    weights_tele = [Fraction(1, (s + 1) * (s + 2)) for s in range(20)]
    weights_unif = [Fraction(1, 20) for _ in range(20)]
    for t in range(n_horizon):
        v_mix = sum((w * single_origin_val(s, t) for s, w in enumerate(weights_tele)), Fraction(0))
        v_unif = sum((w * single_origin_val(s, t) for s, w in enumerate(weights_unif)), Fraction(0))
        v_s0 = single_origin_val(0, t)
        if mix_cross is None and v_mix >= thresh:
            mix_cross = t
        if unif_cross is None and v_unif >= thresh:
            unif_cross = t
        if single0_cross is None and v_s0 >= thresh:
            single0_cross = t

    require(mix_cross is not None and single0_cross is not None, "failed to cross")
    require(mix_cross < single0_cross, f"mixture ({mix_cross}) did not beat diluted s=0 ({single0_cross})")
    return {
        "telescoping_sum_n30": str(Fraction(1) - Fraction(1, 31)),
        "s_true": s_true,
        "threshold": str(thresh),
        "telescoping_mix_cross_step": mix_cross,
        "uniform_mix_cross_step": unif_cross,
        "single_origin_s0_cross_step": single0_cross,
        "status": "passed",
    }


def check_tiered_audit_and_airgap() -> dict:
    floor = Fraction(1)
    reserve = Fraction(4)
    p_low = Fraction(3, 4)
    draw_fast = Fraction(1, 2)
    draw_sync = Fraction(4)
    loss_fast_high = Fraction(3)
    loss_tiered = Fraction(1, 2)

    zero_burden = floor + draw_fast + loss_fast_high
    sync_burden = floor + draw_sync + loss_tiered
    tiered_burden = floor + (p_low * draw_fast + (1 - p_low) * draw_sync) + loss_tiered

    require(tiered_burden <= reserve < zero_burden and reserve < sync_burden, "Pareto cone check failed")

    # WriteGraph reachability on {0, 1, 2}: indirectBackedge vs airGapped
    def closure(edges: list[tuple[int, int]], seeds: set[int]) -> set[int]:
        seen = set(seeds)
        changed = True
        while changed:
            changed = False
            for u, v in edges:
                if u in seen and v not in seen:
                    seen.add(v)
                    changed = True
        return seen

    c_bad = closure([(0, 1), (1, 2)], {0})
    c_good = closure([(0, 1)], {0})
    require(2 in c_bad and 2 not in c_good, "WriteGraph witness check failed")

    return {
        "reserve": str(reserve),
        "zero_audit_burden": str(zero_burden),
        "full_sync_burden": str(sync_burden),
        "tiered_audit_burden": str(tiered_burden),
        "indirect_backedge_closure": sorted(c_bad),
        "airgap_cut_closure": sorted(c_good),
        "status": "passed",
    }


def main() -> int:
    report = {
        "row": "AF1",
        "python_optimize": bool(sys.flags.optimize),
        "eval_aware": check_eval_aware_bounds(),
        "dobrushin_sanitization": check_dobrushin_sanitization(),
        "online_krylov_drift": check_online_krylov_drift(),
        "changepoint_ville": check_changepoint_ville(),
        "tiered_audit_and_airgap": check_tiered_audit_and_airgap(),
    }
    OUT_FILE.parent.mkdir(parents=True, exist_ok=True)
    OUT_FILE.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, "-B", "-O", *sys.argv])
    raise SystemExit(main())
