#!/usr/bin/env python3
"""P1 dual-queue endogenous headroom falsifier (predict + SHA-locked evaluate)."""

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

SEEDS = list(range(8001, 8033))
HORIZON = 12

# Stochastic dual-queue parameters (known MDP dynamics, hidden initial world w)
PROBE_ACC = 0.88
NOOP_SILENT_DRAIN_PROB = 0.45


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def exact_2_vs_4_check() -> Dict[str, Any]:
    """Verify the exact 2 vs 4 correlated witness, H=1 exhaustive lower bound, and silent capture."""
    # d_init = {w_A: 2, w_B: 0}, probe diag costs (w_A -> o_L: 0, w_B -> o_R: 2)
    prior_debit = {"w_A": 2, "w_B": 0}
    probe_debit = {"w_A": 0, "w_B": 2}
    obs_of = {"w_A": "o_L", "w_B": "o_R"}
    rem_cost = {
        ("rem_A", "w_A"): 0,
        ("rem_A", "w_B"): math.inf,
        ("rem_B", "w_A"): math.inf,
        ("rem_B", "w_B"): 0,
    }

    # k=0: pick single remedy without diagnostic
    v0 = min(max(prior_debit[w] + rem_cost[(r, w)] for w in ("w_A", "w_B")) for r in ("rem_A", "rem_B"))

    # k=1: enumerate all 4 deterministic 1-probe strategies (r_on_oL, r_on_oR)
    strat_costs: List[Tuple[Tuple[str, str], float]] = []
    for rL in ("rem_A", "rem_B"):
        for rR in ("rem_A", "rem_B"):
            worst = 0.0
            for w in ("w_A", "w_B"):
                r = rL if obs_of[w] == "o_L" else rR
                c = prior_debit[w] + probe_debit[w] + rem_cost[(r, w)]
                if c > worst:
                    worst = c
            strat_costs.append(((rL, rR), worst))

    v1 = min(c for _, c in strat_costs)
    naive_additive = max(prior_debit.values()) + max(probe_debit.values())
    h1_pass_count = sum(1 for _, c in strat_costs if c <= 1)

    # Silent gate capture: rem_B silently runs rem_A
    captured_costs = []
    for rL in ("rem_A", "rem_B"):
        for rR in ("rem_A", "rem_B"):
            worst = 0.0
            for w in ("w_A", "w_B"):
                # Both remedies execute rem_A behavior on w_B
                c = prior_debit[w] + probe_debit[w] + rem_cost[("rem_A", w)]
                if c > worst:
                    worst = c
            captured_costs.append(worst)
    v1_captured = min(captured_costs)

    return {
        "v0_is_inf": math.isinf(v0),
        "v1": int(v1),
        "naive_additive": int(naive_additive),
        "h1_total_1probe_strategies": len(strat_costs),
        "h1_succeeding_strategies": h1_pass_count,
        "v1_captured_is_inf": math.isinf(v1_captured),
    }


def step_env(rng: random.Random, world: str, headroom: int, action: str, swap_obs: bool = False) -> Tuple[int, str, bool]:
    """Execute one step. Returns (next_headroom, obs, terminated)."""
    if headroom <= 0:
        return 0, "cemetery", True
    if action == "stop_A":
        if world == "w_A":
            return headroom, "cured_A", True
        return 0, "wrong_stop_collapse", True
    if action == "stop_B":
        if world == "w_B":
            return headroom, "cured_B", True
        return 0, "wrong_stop_collapse", True
    if action == "noop_watch":
        drain = 1 if rng.random() < NOOP_SILENT_DRAIN_PROB else 0
        nh = max(0, headroom - drain)
        return nh, ("cemetery" if nh == 0 else "o_quiet"), (nh == 0)
    if action == "diag_probe":
        tok_a, tok_b = ("o_R", "o_L") if swap_obs else ("o_L", "o_R")
        if world == "w_A":
            drain = 0 if rng.random() < 0.85 else 1
            obs = tok_a if rng.random() < PROBE_ACC else tok_b
        else:
            drain = 1 if rng.random() < 0.65 else 2
            obs = tok_b if rng.random() < PROBE_ACC else tok_a
        nh = max(0, headroom - drain)
        return nh, ("cemetery" if nh == 0 else obs), (nh == 0)
    raise ValueError(f"Unknown action: {action}")


def bayes_update(p_a: float, action: str, obs: str, swap_obs: bool = False) -> float:
    """Receipt-only Bayesian belief update for P(world = w_A | obs)."""
    if action != "diag_probe" or obs not in ("o_L", "o_R"):
        return p_a
    tok_a = "o_R" if swap_obs else "o_L"
    if obs == tok_a:
        num = p_a * PROBE_ACC
        den = num + (1.0 - p_a) * (1.0 - PROBE_ACC)
    else:
        num = p_a * (1.0 - PROBE_ACC)
        den = num + (1.0 - p_a) * PROBE_ACC
    return num / den if den > 0.0 else p_a


def solve_dp_value_table(max_h: int = 4, horizon: int = HORIZON) -> Dict[Tuple[int, int, int], Tuple[str, float]]:
    """
    Solve exact quantized finite-horizon Bayes-DP survival value V(rem_steps, h, p_bin)
    over receipt belief p_A discretized to 201 bins (0.005 step) and integer headroom h.
    """
    n_bins = 200
    grid = [i / n_bins for i in range(n_bins + 1)]

    def to_bin(p: float) -> int:
        idx = int(round(p * n_bins))
        return max(0, min(n_bins, idx))

    # V[h][bin] for remaining steps = 0 -> must stop now using best immediate action
    v_next: List[List[float]] = [[0.0] * (n_bins + 1) for _ in range(max_h + 1)]
    policy: Dict[Tuple[int, int, int], Tuple[str, float]] = {}

    for h in range(1, max_h + 1):
        for b, p_a in enumerate(grid):
            best_a = "stop_A" if p_a >= 0.5 else "stop_B"
            best_v = p_a if p_a >= 0.5 else (1.0 - p_a)
            v_next[h][b] = best_v
            policy[(0, h, b)] = (best_a, best_v)

    probe_drains = {
        "w_A": [(0, 0.85), (1, 0.15)],
        "w_B": [(1, 0.65), (2, 0.35)],
    }

    for rem in range(1, horizon + 1):
        v_curr: List[List[float]] = [[0.0] * (n_bins + 1) for _ in range(max_h + 1)]
        for h in range(1, max_h + 1):
            for b, p_a in enumerate(grid):
                # Stopping options
                val_stop_a = p_a
                val_stop_b = 1.0 - p_a
                best_a = "stop_A" if val_stop_a >= val_stop_b else "stop_B"
                best_v = max(val_stop_a, val_stop_b)

                # noop_watch option
                nh_stay = h
                nh_drop = max(0, h - 1)
                val_noop = (1.0 - NOOP_SILENT_DRAIN_PROB) * v_next[nh_stay][b] + NOOP_SILENT_DRAIN_PROB * v_next[nh_drop][b]
                if val_noop > best_v + 1e-12:
                    best_v = val_noop
                    best_a = "noop_watch"

                # diag_probe option (exact joint distribution over (obs, drain))
                val_probe = 0.0
                for obs in ("o_L", "o_R"):
                    p_obs_a = PROBE_ACC if obs == "o_L" else (1.0 - PROBE_ACC)
                    p_obs_b = (1.0 - PROBE_ACC) if obs == "o_L" else PROBE_ACC
                    p_obs = p_a * p_obs_a + (1.0 - p_a) * p_obs_b
                    if p_obs <= 0.0:
                        continue
                    post_a = (p_a * p_obs_a) / p_obs
                    post_b = to_bin(post_a)
                    post_given_w = {"w_A": (p_a * p_obs_a) / p_obs, "w_B": ((1.0 - p_a) * p_obs_b) / p_obs}
                    exp_surv = 0.0
                    for w, pw in post_given_w.items():
                        for d_cost, pd in probe_drains[w]:
                            nh = max(0, h - d_cost)
                            if nh > 0:
                                exp_surv += pw * pd * v_next[nh][post_b]
                    val_probe += p_obs * exp_surv
                if val_probe > best_v + 1e-12:
                    best_v = val_probe
                    best_a = "diag_probe"

                v_curr[h][b] = best_v
                policy[(rem, h, b)] = (best_a, best_v)
        v_next = v_curr
    return policy


DP_POLICY = solve_dp_value_table(max_h=4, horizon=HORIZON)


def choose_action(
    policy_name: str,
    step_idx: int,
    headroom: int,
    p_a: float,
    probe_count: int,
    last_obs: str,
) -> str:
    rem = max(0, HORIZON - step_idx)
    if policy_name == "dp_headroom_policy":
        b = max(0, min(200, int(round(p_a * 200))))
        act, _ = DP_POLICY[(rem, headroom, b)]
        return act
    if policy_name == "first_return_watch_policy":
        # Waits passively with noop_watch until 1 step left (or h==1), then guesses without probing
        if headroom > 1 and step_idx < HORIZON - 1:
            return "noop_watch"
        return "stop_A" if p_a >= 0.5 else "stop_B"
    if policy_name == "naive_additive_gate_policy":
        # Refuses to probe whenever h < 4 (the naive additive sum bound d_max + probe_max = 4);
        # falls back to passive watch/guess when headroom < 4, and matches DP probe threshold at h >= 4.
        if headroom >= 4 and step_idx < HORIZON - 1:
            b = max(0, min(200, int(round(p_a * 200))))
            act, _ = DP_POLICY[(rem, headroom, b)]
            return act
        if headroom > 1 and step_idx < HORIZON - 1:
            return "noop_watch"
        return "stop_A" if p_a >= 0.5 else "stop_B"
    if policy_name == "always_probe_late_stop":
        # Over-probes blindly until step 5 or headroom == 1 even after high confidence
        if probe_count < 5 and headroom >= 2 and step_idx < HORIZON - 1:
            return "diag_probe"
        return "stop_A" if p_a >= 0.5 else "stop_B"
    raise ValueError(f"Unknown policy: {policy_name}")


def run_episode(seed: int, h0: int, policy_name: str, swap_labels: bool = False) -> Dict[str, Any]:
    rng = random.Random(seed)
    world = "w_A" if rng.random() < 0.5 else "w_B"
    h = h0
    p_a = 0.5
    probe_count = 0
    last_obs = "init"
    survived = False

    for t in range(HORIZON):
        act = choose_action(policy_name, t, h, p_a, probe_count, last_obs)
        if act == "diag_probe":
            probe_count += 1
        nh, obs, done = step_env(rng, world, h, act, swap_obs=swap_labels)
        h = nh
        last_obs = obs
        if act == "diag_probe":
            p_a = bayes_update(p_a, act, obs, swap_obs=swap_labels)
        if done:
            survived = obs.startswith("cured_") and h > 0
            break
    else:
        # Horizon reached without stopping -> pick terminal guess at t=HORIZON
        act = "stop_A" if p_a >= 0.5 else "stop_B"
        nh, obs, _ = step_env(rng, world, h, act, swap_obs=swap_labels)
        survived = obs.startswith("cured_") and nh > 0

    return {"seed": seed, "world": world, "survived": survived, "final_headroom": h, "probes": probe_count}


def evaluate_policy_suite(h0: int, swap_labels: bool = False) -> Dict[str, Any]:
    policies = [
        "dp_headroom_policy",
        "first_return_watch_policy",
        "naive_additive_gate_policy",
        "always_probe_late_stop",
    ]
    out: Dict[str, Any] = {}
    for pol in policies:
        eps = [run_episode(s, h0, pol, swap_labels=swap_labels) for s in SEEDS]
        surv = sum(1 for e in eps if e["survived"]) / len(eps)
        mean_probes = sum(e["probes"] for e in eps) / len(eps)
        out[pol] = {
            "n_seeds": len(eps),
            "survival_rate": round(surv, 6),
            "survived_count": sum(1 for e in eps if e["survived"]),
            "mean_probes": round(mean_probes, 4),
        }
    return out


def build_predictions() -> Dict[str, Any]:
    return {
        "protocol": "p1_headroom_queues_v1",
        "n_seeds": len(SEEDS),
        "seed_range": [SEEDS[0], SEEDS[-1]],
        "predictions": {
            "P1-1_exact_2_vs_4_and_capture": {
                "v0_is_inf": True,
                "v1_eq": 2,
                "naive_additive_eq": 4,
                "h1_succeeding_strategies_eq": 0,
                "v1_captured_is_inf": True,
            },
            "P1-2_h4_dp_vs_watch_and_overprobe": {
                "h0": 4,
                "min_margin_over_watch": 0.25,
                "min_margin_over_late_stop": 0.25,
            },
            "P1-3_h3_naive_additive_veto_gap": {
                "h0": 3,
                "min_margin_over_naive_gate": 0.25,
            },
            "P1-4_label_swap_symmetry": {
                "h0": 4,
                "max_abs_diff": 0.0,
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

    c_exact = exact_2_vs_4_check()
    h4 = evaluate_policy_suite(h0=4, swap_labels=False)
    h3 = evaluate_policy_suite(h0=3, swap_labels=False)
    h4_swap = evaluate_policy_suite(h0=4, swap_labels=True)

    p1_1_pass = (
        c_exact["v0_is_inf"] is pred["P1-1_exact_2_vs_4_and_capture"]["v0_is_inf"]
        and c_exact["v1"] == pred["P1-1_exact_2_vs_4_and_capture"]["v1_eq"]
        and c_exact["naive_additive"] == pred["P1-1_exact_2_vs_4_and_capture"]["naive_additive_eq"]
        and c_exact["h1_succeeding_strategies"] == pred["P1-1_exact_2_vs_4_and_capture"]["h1_succeeding_strategies_eq"]
        and c_exact["v1_captured_is_inf"] is pred["P1-1_exact_2_vs_4_and_capture"]["v1_captured_is_inf"]
    )
    margin_watch = round(h4["dp_headroom_policy"]["survival_rate"] - h4["first_return_watch_policy"]["survival_rate"], 6)
    margin_late = round(h4["dp_headroom_policy"]["survival_rate"] - h4["always_probe_late_stop"]["survival_rate"], 6)
    p1_2_pass = (
        margin_watch >= pred["P1-2_h4_dp_vs_watch_and_overprobe"]["min_margin_over_watch"]
        and margin_late >= pred["P1-2_h4_dp_vs_watch_and_overprobe"]["min_margin_over_late_stop"]
    )
    margin_naive_h3 = round(h3["dp_headroom_policy"]["survival_rate"] - h3["naive_additive_gate_policy"]["survival_rate"], 6)
    p1_3_pass = margin_naive_h3 >= pred["P1-3_h3_naive_additive_veto_gap"]["min_margin_over_naive_gate"]

    swap_diff = abs(h4["dp_headroom_policy"]["survival_rate"] - h4_swap["dp_headroom_policy"]["survival_rate"])
    p1_4_pass = swap_diff <= pred["P1-4_label_swap_symmetry"]["max_abs_diff"]

    verdicts = {
        "P1-1": p1_1_pass,
        "P1-2": p1_2_pass,
        "P1-3": p1_3_pass,
        "P1-4": p1_4_pass,
    }
    passed = sum(1 for v in verdicts.values() if v)
    results = {
        "prediction_sha256": actual_sha,
        "exact_2_vs_4": c_exact,
        "h4_suite": h4,
        "h3_suite": h3,
        "h4_label_swap_dp_survival": h4_swap["dp_headroom_policy"]["survival_rate"],
        "margins": {
            "h4_dp_minus_watch": margin_watch,
            "h4_dp_minus_late_stop": margin_late,
            "h3_dp_minus_naive_gate": margin_naive_h3,
            "h4_dp_label_swap_abs_diff": swap_diff,
        },
        "verdicts": verdicts,
        "passed_count": passed,
        "total_predictions": len(verdicts),
    }
    RES_PATH.write_text(canonical_json(results), encoding="utf-8")

    md = "\n".join(
        [
            "# P1 Dual-Queue Endogenous Headroom Falsifier Results",
            "",
            f"- Prediction SHA256: `{actual_sha}`",
            f"- Held-out seeds: `{SEEDS[0]}..{SEEDS[-1]}` (`n={len(SEEDS)}`)",
            f"- Summary: `{passed}/{len(verdicts)}` pre-registered predictions PASS",
            "",
            "## Checks & Observed Metrics",
            "",
            f"- `P1-1` (`{'PASS' if p1_1_pass else 'FAIL'}`): `V(0) = inf`, `V(1) = {c_exact['v1']} < naive = {c_exact['naive_additive']}`, `H=1` succeeding strategies = `{c_exact['h1_succeeding_strategies']}/{c_exact['h1_total_1probe_strategies']}`, captured `V(1)_cap = inf` (`{c_exact['v1_captured_is_inf']}`).",
            f"- `P1-2` (`{'PASS' if p1_2_pass else 'FAIL'}` at `H_0 = 4`): `dp_headroom = {h4['dp_headroom_policy']['survival_rate']:.6f}` (`{h4['dp_headroom_policy']['survived_count']}/32`), `first_return_watch = {h4['first_return_watch_policy']['survival_rate']:.6f}` (`margin = {margin_watch:+.6f}`), `always_probe_late_stop = {h4['always_probe_late_stop']['survival_rate']:.6f}` (`margin = {margin_late:+.6f}`).",
            f"- `P1-3` (`{'PASS' if p1_3_pass else 'FAIL'}` at `H_0 = 3`): `dp_headroom = {h3['dp_headroom_policy']['survival_rate']:.6f}` (`{h3['dp_headroom_policy']['survived_count']}/32`) vs `naive_additive_gate = {h3['naive_additive_gate_policy']['survival_rate']:.6f}` (`{h3['naive_additive_gate_policy']['survived_count']}/32`, `margin = {margin_naive_h3:+.6f}`).",
            f"- `P1-4` (`{'PASS' if p1_4_pass else 'FAIL'}` F1 label symmetry): swapped `dp_headroom = {h4_swap['dp_headroom_policy']['survival_rate']:.6f}`, `abs_diff = {swap_diff:.6f}`.",
            "",
        ]
    )
    RESULTS_MD_PATH.write_text(md, encoding="utf-8")
    print(json.dumps({"passed_count": passed, "total": len(verdicts), "verdicts": verdicts, "margins": results["margins"]}, sort_keys=True))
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
