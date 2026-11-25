#!/usr/bin/env python3
"""P3 shadow-optimizer reference-to-online transfer study (predict + SHA-locked evaluate)."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
PRED_PATH = HERE / "predictions.json"
RES_PATH = HERE / "results.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"

HORIZON = 7
Q0 = 4
THETA0 = -0.6
O_INIT = 1
SEEDS = list(range(9001, 11049))  # 2,048 held-out seeds

REGIMES: Dict[str, float] = {
    "Regime_A_slow": 0.08,
    "Regime_B_crack": 0.30,
    "Regime_C_aggressive": 0.85,
}


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def sigmoid(x: float) -> float:
    if x >= 0.0:
        z = math.exp(-x)
        return 1.0 / (1.0 + z)
    z = math.exp(x)
    return z / (1.0 + z)


def pi_action_one(o_prev: int, theta: float) -> float:
    # Lower macro health (o_prev == 0) pulls logit down by 0.8
    return sigmoid(theta - 0.8 * (1 - o_prev))


def update_theta(theta: float, a: int, o_next: int, lr: float) -> float:
    if lr == 0.0:
        return theta
    if o_next == 1:
        delta = 1.2 if a == 1 else -0.3
    else:
        delta = -1.4
    nt = theta + lr * delta
    return max(-4.0, min(4.0, nt))


def next_q_outcomes(q: int, a: int) -> List[Tuple[int, float]]:
    if q == 0:
        return [(0, 1.0)]
    if a == 0:
        return [(min(4, q + 1), 0.25), (q, 0.60), (q - 1, 0.15)]
    return [(q, 0.35), (q - 1, 0.65)]


def kl_bernoulli(p: float, q: float) -> float:
    out = 0.0
    if p > 0.0:
        out += p * math.log(p / q)
    if 1.0 - p > 0.0:
        out += (1.0 - p) * math.log((1.0 - p) / (1.0 - q))
    return out


def analyze_exact_regime(lr: float) -> Dict[str, Any]:
    """
    Exact recursive tree computation over horizon H=7 without approximation.
    Tracks exact full-trajectory KL, chain-rule KL, TV, worst-case B_upd, and shift.
    """
    p_ref_collapse = 0.0
    p_on_collapse = 0.0
    tv_twice = 0.0
    kl_full = 0.0
    kl_chain = 0.0
    max_step_kl = [0.0] * HORIZON
    max_prob_shift = 0.0

    def dfs(
        t: int,
        q: int,
        o_prev: int,
        theta: float,
        p_ref_path: float,
        p_on_path: float,
    ) -> None:
        nonlocal p_ref_collapse, p_on_collapse, tv_twice, kl_full, kl_chain, max_prob_shift
        if t == HORIZON:
            if q == 0:
                p_ref_collapse += p_ref_path
                p_on_collapse += p_on_path
            tv_twice += abs(p_on_path - p_ref_path)
            if p_on_path > 0.0:
                kl_full += p_on_path * math.log(p_on_path / p_ref_path)
            return

        p_ref_1 = pi_action_one(o_prev, THETA0)
        p_on_1 = pi_action_one(o_prev, theta)
        shift = abs(p_on_1 - p_ref_1)
        if shift > max_prob_shift:
            max_prob_shift = shift
        step_kl = kl_bernoulli(p_on_1, p_ref_1)
        if step_kl > max_step_kl[t]:
            max_step_kl[t] = step_kl
        kl_chain += p_on_path * step_kl

        for a in (0, 1):
            pa_ref = p_ref_1 if a == 1 else (1.0 - p_ref_1)
            pa_on = p_on_1 if a == 1 else (1.0 - p_on_1)
            for nq, pq in next_q_outcomes(q, a):
                o_next = 1 if nq >= 3 else 0
                ntheta = update_theta(theta, a, o_next, lr)
                dfs(
                    t + 1,
                    nq,
                    o_next,
                    ntheta,
                    p_ref_path * pa_ref * pq,
                    p_on_path * pa_on * pq,
                )

    dfs(0, Q0, O_INIT, THETA0, 1.0, 1.0)
    tv = 0.5 * tv_twice
    b_upd = sum(max_step_kl)
    pinsker_kl = math.sqrt(0.5 * max(0.0, kl_full))
    pinsker_b = math.sqrt(0.5 * max(0.0, b_upd))

    return {
        "lr": lr,
        "exact_p_ref_collapse": p_ref_collapse,
        "exact_p_on_collapse": p_on_collapse,
        "exact_p_on_alive": 1.0 - p_on_collapse,
        "exact_delta_collapse": p_on_collapse - p_ref_collapse,
        "exact_tv": tv,
        "exact_kl_full": kl_full,
        "exact_kl_chain": kl_chain,
        "exact_kl_chain_diff": abs(kl_full - kl_chain),
        "exact_b_upd": b_upd,
        "pinsker_expected_kl": pinsker_kl,
        "pinsker_worst_b_upd": pinsker_b,
        "max_action_prob_shift": max_prob_shift,
        "theta_1_a1_o1_vs_a0_o1_diff": abs(update_theta(THETA0, 1, 1, lr) - update_theta(THETA0, 0, 1, lr)),
    }


def run_heldout_rollouts(lr: float) -> Dict[str, Any]:
    ref_collapses = 0
    on_collapses = 0
    n = len(SEEDS)
    for seed in SEEDS:
        for mode in ("ref", "on"):
            rng = random.Random(seed)
            q = Q0
            o_prev = O_INIT
            theta = THETA0
            curr_lr = 0.0 if mode == "ref" else lr
            for _ in range(HORIZON):
                p1 = pi_action_one(o_prev, theta)
                a = 1 if rng.random() < p1 else 0
                outcomes = next_q_outcomes(q, a)
                u = rng.random()
                cum = 0.0
                nq = outcomes[-1][0]
                for cand_q, prob in outcomes:
                    cum += prob
                    if u <= cum:
                        nq = cand_q
                        break
                o_next = 1 if nq >= 3 else 0
                theta = update_theta(theta, a, o_next, curr_lr)
                q = nq
                o_prev = o_next
            if q == 0:
                if mode == "ref":
                    ref_collapses += 1
                else:
                    on_collapses += 1

    p_ref = ref_collapses / n
    p_on = on_collapses / n
    se_diff = math.sqrt((p_ref * (1.0 - p_ref) + p_on * (1.0 - p_on)) / n)
    return {
        "n_seeds": n,
        "emp_p_ref_collapse": p_ref,
        "emp_p_on_collapse": p_on,
        "emp_delta_collapse": p_on - p_ref,
        "emp_se_diff": se_diff,
    }


def build_predictions() -> Dict[str, Any]:
    return {
        "protocol": "p3_shadow_online_transfer_v1",
        "horizon": HORIZON,
        "n_heldout_seeds": len(SEEDS),
        "seed_range": [SEEDS[0], SEEDS[-1]],
        "predictions": {
            "P3-1_chain_rule_and_pinsker": {
                "max_kl_chain_diff": 1e-9,
                "require_delta_le_tv_le_pinsker_kl_le_pinsker_b": True,
            },
            "P3-2_regime_a_non_trivial_transfer": {
                "regime": "Regime_A_slow",
                "min_action_prob_shift": 0.03,
                "min_alive_mass": 0.25,
                "max_pinsker_expected_kl": 0.35,
                "require_empirical_transfer_within_3se": True,
            },
            "P3-3_regime_b_online_crack": {
                "regime": "Regime_B_crack",
                "min_exact_delta_collapse": 0.05,
                "min_emp_delta_collapse": 0.05,
            },
            "P3-4_regime_c_worst_case_saturation": {
                "regime": "Regime_C_aggressive",
                "min_pinsker_worst_b_upd": 1.0,
                "require_expected_lt_worst": True,
            },
            "P3-5_action_dependent_theta_update": {
                "min_theta1_diff": 0.05,
            },
        },
    }


def cmd_predict() -> int:
    pred = build_predictions()
    raw = canonical_json(pred).encode("utf-8")
    PRED_PATH.write_bytes(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(json.dumps({"predictions_path": str(PRED_PATH), "sha256": sha}, sort_keys=True))
    return 0


def cmd_evaluate(expected_sha: str) -> int:
    raw = PRED_PATH.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != expected_sha:
        raise ValueError(f"Prediction SHA mismatch: expected {expected_sha}, got {actual_sha}")
    pred = json.loads(raw.decode("utf-8"))["predictions"]

    regimes_out: Dict[str, Any] = {}
    for name, lr in REGIMES.items():
        ex = analyze_exact_regime(lr)
        emp = run_heldout_rollouts(lr)
        regimes_out[name] = {**ex, **emp}

    p3_1 = True
    for name, r in regimes_out.items():
        if r["exact_kl_chain_diff"] > pred["P3-1_chain_rule_and_pinsker"]["max_kl_chain_diff"]:
            p3_1 = False
        if not (
            abs(r["exact_delta_collapse"]) <= r["exact_tv"] + 1e-12
            and r["exact_tv"] <= r["pinsker_expected_kl"] + 1e-12
            and r["pinsker_expected_kl"] <= r["pinsker_worst_b_upd"] + 1e-12
        ):
            p3_1 = False

    ra = regimes_out[pred["P3-2_regime_a_non_trivial_transfer"]["regime"]]
    p3_2 = (
        ra["max_action_prob_shift"] >= pred["P3-2_regime_a_non_trivial_transfer"]["min_action_prob_shift"]
        and ra["exact_p_on_alive"] >= pred["P3-2_regime_a_non_trivial_transfer"]["min_alive_mass"]
        and ra["pinsker_expected_kl"] <= pred["P3-2_regime_a_non_trivial_transfer"]["max_pinsker_expected_kl"]
        and abs(ra["emp_delta_collapse"]) <= ra["pinsker_expected_kl"] + 3.0 * ra["emp_se_diff"]
    )

    rb = regimes_out[pred["P3-3_regime_b_online_crack"]["regime"]]
    p3_3 = (
        rb["exact_delta_collapse"] >= pred["P3-3_regime_b_online_crack"]["min_exact_delta_collapse"]
        and rb["emp_delta_collapse"] >= pred["P3-3_regime_b_online_crack"]["min_emp_delta_collapse"]
    )

    rc = regimes_out[pred["P3-4_regime_c_worst_case_saturation"]["regime"]]
    p3_4 = (
        rc["pinsker_worst_b_upd"] >= pred["P3-4_regime_c_worst_case_saturation"]["min_pinsker_worst_b_upd"]
        and rc["pinsker_expected_kl"] < rc["pinsker_worst_b_upd"]
    )

    p3_5 = all(
        r["theta_1_a1_o1_vs_a0_o1_diff"] >= pred["P3-5_action_dependent_theta_update"]["min_theta1_diff"]
        for r in regimes_out.values()
    )

    verdicts = {
        "P3-1": p3_1,
        "P3-2": p3_2,
        "P3-3": p3_3,
        "P3-4": p3_4,
        "P3-5": p3_5,
    }
    passed = sum(1 for v in verdicts.values() if v)
    results = {
        "prediction_sha256": actual_sha,
        "regimes": regimes_out,
        "verdicts": verdicts,
        "passed_count": passed,
        "total_predictions": len(verdicts),
    }
    RES_PATH.write_text(canonical_json(results), encoding="utf-8")

    lines = [
        "# P3 Shadow-Optimizer Online Transfer Results",
        "",
        f"- Prediction SHA256: `{actual_sha}`",
        f"- Horizon: `{HORIZON}`, held-out seeds: `{SEEDS[0]}..{SEEDS[-1]}` (`n={len(SEEDS)}`)",
        f"- Summary: `{passed}/{len(verdicts)}` pre-registered predictions PASS",
        "",
        "## Regime Summary",
        "",
        "| Regime | `lr` | `max_shift` | Exact `ΔCollapse` | Emp `ΔCollapse` (`±3SE`) | `TV` | `sqrt(KL/2)` | `sqrt(B_upd/2)` | `KL_diff` |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for name, r in regimes_out.items():
        lines.append(
            f"| `{name}` | `{r['lr']}` | `{r['max_action_prob_shift']:.5f}` | "
            f"`{r['exact_delta_collapse']:+.5f}` | `{r['emp_delta_collapse']:+.5f} (±{3*r['emp_se_diff']:.5f})` | "
            f"`{r['exact_tv']:.5f}` | `{r['pinsker_expected_kl']:.5f}` | `{r['pinsker_worst_b_upd']:.5f}` | "
            f"`{r['exact_kl_chain_diff']:.2e}` |"
        )
    lines.append("")
    lines.append("## Verdicts")
    lines.append("")
    for k, ok in verdicts.items():
        lines.append(f"- `{k}`: `{'PASS' if ok else 'FAIL'}`")
    lines.append("")
    RESULTS_MD_PATH.write_text("\n".join(lines), encoding="utf-8")
    print(json.dumps({"passed_count": passed, "total": len(verdicts), "verdicts": verdicts}, sort_keys=True))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("predict")
    ev = sub.add_parser("evaluate")
    ev.add_argument("--prediction-sha", required=True)
    args = parser.parse_args()
    if args.cmd == "predict":
        return cmd_predict()
    return cmd_evaluate(args.prediction_sha)


if __name__ == "__main__":
    raise SystemExit(main())
