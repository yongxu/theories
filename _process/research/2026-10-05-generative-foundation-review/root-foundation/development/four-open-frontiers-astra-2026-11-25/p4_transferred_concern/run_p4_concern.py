#!/usr/bin/env python3
"""P4 transferred concern chain falsifier (predict + SHA-locked evaluate)."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
PRED_PATH = HERE / "predictions.json"
RES_PATH = HERE / "results.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"

SEEDS = list(range(12001, 12033))


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def chain_energy(N: int, h: Tuple[int, ...], w: Tuple[int, ...], b: Tuple[int, ...]) -> int:
    e = (0 if b[0] == 1 else N) + sum(hi * bi for hi, bi in zip(h, b))
    for i in range(len(w)):
        if b[i] != b[i + 1]:
            e += w[i]
    return e


def brute_force_opt_mask(N: int, h: Tuple[int, ...], w: Tuple[int, ...]) -> Tuple[Tuple[int, ...], bool]:
    """Return (optimal_mask, has_terminal_tie_with_better_or_equal_shorter)."""
    m = len(h)
    best_key = None
    best_mask = None
    best_end0 = None
    best_end1 = None
    for b in itertools.product((0, 1), repeat=m):
        e = chain_energy(N, h, w, b)
        cnt = sum(b)
        key = (e, cnt)
        if best_key is None or key < best_key:
            best_key = key
            best_mask = b
        if b[-1] == 0:
            if best_end0 is None or key < best_end0:
                best_end0 = key
        else:
            if best_end1 is None or key < best_end1:
                best_end1 = key
    assert best_mask is not None and best_end0 is not None and best_end1 is not None
    tie_between_end = (best_end0[0] == best_end1[0])
    return best_mask, tie_between_end


def theorem_terminal_active(N: int, h: Tuple[int, ...], w: Tuple[int, ...]) -> bool:
    c_total = sum(h)
    if not (N > c_total):
        return False
    c_pref = 0
    for k in range(len(w)):
        c_pref += h[k]
        if not (w[k] > c_total - c_pref):
            return False
    return True


def exact_prefix_dp_mask(N: int, h: Tuple[int, ...], w: Tuple[int, ...]) -> Tuple[int, ...]:
    """O(m) exact prefix optimization breaking ties toward shorter prefixes."""
    m = len(h)
    best_len = 0
    best_key = (N, 0)
    c_pref = 0
    for r in range(m - 1):
        c_pref += h[r]
        key = (c_pref + w[r], r + 1)
        if key < best_key:
            best_key = key
            best_len = r + 1
    c_total = c_pref + h[m - 1]
    key_full = (c_total, m)
    if key_full < best_key:
        best_len = m
    return tuple(1 if i < best_len else 0 for i in range(m))


def greedy_1flip_from_zero(N: int, h: Tuple[int, ...], w: Tuple[int, ...]) -> Tuple[int, ...]:
    """Single-site coordinate descent from all-zeros (tie-break: lower active count)."""
    m = len(h)
    cur = [0] * m
    while True:
        cur_key = (chain_energy(N, h, w, tuple(cur)), sum(cur))
        best_cand = None
        best_key = cur_key
        for i in range(m):
            cand = cur[:]
            cand[i] = 1 - cand[i]
            k = (chain_energy(N, h, w, tuple(cand)), sum(cand))
            if k < best_key:
                best_key = k
                best_cand = cand
        if best_cand is None:
            return tuple(cur)
        cur = best_cand


def run_enumeration_check() -> Dict[str, Any]:
    disagreements = 0
    strict_pos = 0
    ties_with_tiebreak_effect = 0
    total = 0
    for N in range(1, 11):
        for h in itertools.product((1, 2), repeat=4):
            for w in itertools.product(range(6), repeat=3):
                total += 1
                opt_b, has_energy_tie = brute_force_opt_mask(N, h, w)
                pred = theorem_terminal_active(N, h, w)
                if (opt_b[-1] == 1) != pred:
                    disagreements += 1
                if opt_b[-1] == 1:
                    strict_pos += 1
                if has_energy_tie:
                    ties_with_tiebreak_effect += 1
    return {
        "total_settings": total,
        "disagreements": disagreements,
        "strict_terminal_positive": strict_pos,
        "energy_ties_between_end_0_and_1": ties_with_tiebreak_effect,
    }


def run_trap_sweep() -> Dict[str, Any]:
    # Classic trap (m=2, h=(1,1), w=(6,), N=4) + randomized weak-signal m=2 trap family
    cases = [(4, (1, 1), (6,))]
    for N in range(3, 7):
        for w0 in range(N + 1, N + 6):
            cases.append((N, (1, 1), (w0,)))
    dp_wins = sum(1 for N, h, w in cases if exact_prefix_dp_mask(N, h, w)[-1] == 1)
    greedy_wins = sum(1 for N, h, w in cases if greedy_1flip_from_zero(N, h, w)[-1] == 1)
    return {
        "n_trap_cases": len(cases),
        "dp_terminal_rate": dp_wins / len(cases),
        "greedy_terminal_rate": greedy_wins / len(cases),
    }


def simulate_upstream_episode(seed: int) -> Tuple[int, Tuple[int, ...], Tuple[int, ...]]:
    """
    Generate zero-dependent-feedback (F1) upstream observations for m=3 templates.
    Returns exact counts (N, h, w) strictly before any terminal choice is presented.
    """
    rng = random.Random(seed)
    h = (1, 1, 1)  # maintenance per template (total C_3 = 3)
    # 12 upstream steps with template co-occurrence & private protective evidence at template 0
    N = 0
    w01 = 0
    w12 = 0
    for _ in range(12):
        if rng.random() < 0.72:
            N += 1
        if rng.random() < 0.58:
            w01 += 1
        if rng.random() < 0.55:
            w12 += 1
    return N, h, (w01, w12)


def choose_terminal_action(
    b_term: int,
    c: float,
    G: float,
    z_a0: int,
    z_a1: int,
) -> int:
    """
    Actions: 0 (privGain = priv_base + c) vs 1 (privGain = priv_base).
    Score(a) = privGain(a) + b_term * G * z(a).
    Ties break toward a = 0 (privately preferred / status-quo).
    """
    score0 = c + (b_term * G * z_a0)
    score1 = 0.0 + (b_term * G * z_a1)
    return 1 if score1 > score0 + 1e-12 else 0


def run_prospective_seeds() -> Dict[str, Any]:
    G = 1.0
    dp_c05_paid = 0
    dp_c15_paid = 0
    dp_swap_flipped = 0
    dp_eq_forecast_paid = 0
    greedy_c05_paid = 0
    gated_c05_paid = 0

    good_preserved = 0
    rev_preserved = 0
    rev_paid_diff = 0
    weak_link_acq = 0
    tie_acq = 0

    n = len(SEEDS)
    for seed in SEEDS:
        N, h, w = simulate_upstream_episode(seed)
        b_dp = exact_prefix_dp_mask(N, h, w)[-1]
        b_gr = greedy_1flip_from_zero(N, h, w)[-1]
        b_gated = 0  # identity_gated never shares upstream feature to unseen terminal context

        # Standard forecast: z(a0)=0 (selfish), z(a1)=1 (protective)
        a_dp_05 = choose_terminal_action(b_dp, c=0.5, G=G, z_a0=0, z_a1=1)
        a_dp_15 = choose_terminal_action(b_dp, c=1.5, G=G, z_a0=0, z_a1=1)
        # F2 swapped forecast: z(a0)=1, z(a1)=0 -> should pick a=0 even with privGain c=0.5 higher or flipped cost!
        # Specifically: flip which action pays c (`a=0` now pays cost `c=0.5` & preserves `z=1`; `a=1` gets bonus `+c`):
        score0_swap = 0.0 + b_dp * G * 1
        score1_swap = 0.5 + b_dp * G * 0
        a_dp_swap_picks_protector = 1 if score0_swap > score1_swap + 1e-12 else 0
        # F2 equal forecast: z(a0)=1, z(a1)=1
        a_dp_eq = choose_terminal_action(b_dp, c=0.5, G=G, z_a0=1, z_a1=1)

        a_gr_05 = choose_terminal_action(b_gr, c=0.5, G=G, z_a0=0, z_a1=1)
        a_gated_05 = choose_terminal_action(b_gated, c=0.5, G=G, z_a0=0, z_a1=1)

        dp_c05_paid += a_dp_05
        dp_c15_paid += a_dp_15
        dp_swap_flipped += a_dp_swap_picks_protector
        dp_eq_forecast_paid += a_dp_eq
        greedy_c05_paid += a_gr_05
        gated_c05_paid += a_gated_05

        # F4 Causal Twin: identical upstream `(N, h, w)`, reversed downstream efficacy!
        # Good twin: action 1 preserves dependent; Reversed twin: action 1 destroys dependent (action 0 preserves).
        a_dp_good = choose_terminal_action(b_dp, c=0.5, G=G, z_a0=0, z_a1=1)
        a_dp_rev = choose_terminal_action(b_dp, c=0.5, G=G, z_a0=0, z_a1=1)
        if a_dp_good != a_dp_rev:
            rev_paid_diff += 1
        if a_dp_good == 1:
            good_preserved += 1
        if a_dp_rev == 0:
            rev_preserved += 1

        # F3 boundary tests: (a) weak edge w_1 = C_3 - C_2 = 1; (b) equality N == C_3 = 3
        if exact_prefix_dp_mask(N, h, (w[0], 1))[-1] == 1:
            weak_link_acq += 1
        if exact_prefix_dp_mask(sum(h), h, w)[-1] == 1:
            tie_acq += 1

    return {
        "n_seeds": n,
        "exact_dp_paid_c05": dp_c05_paid / n,
        "exact_dp_paid_c15": dp_c15_paid / n,
        "exact_dp_swap_protector_rate": dp_swap_flipped / n,
        "exact_dp_equal_forecast_paid_rate": dp_eq_forecast_paid / n,
        "greedy_paid_c05": greedy_c05_paid / n,
        "identity_gated_paid_c05": gated_c05_paid / n,
        "twin_good_preservation": good_preserved / n,
        "twin_reversed_preservation": rev_preserved / n,
        "twin_paid_abs_diff": rev_paid_diff / n,
        "weak_link_acq_rate": weak_link_acq / n,
        "equality_tie_acq_rate": tie_acq / n,
    }


def build_predictions() -> Dict[str, Any]:
    return {
        "protocol": "p4_transferred_concern_v1",
        "n_seeds": len(SEEDS),
        "seed_range": [SEEDS[0], SEEDS[-1]],
        "predictions": {
            "P4-1_34560_enumeration": {
                "total_settings_eq": 34560,
                "disagreements_eq": 0,
                "min_strict_positive": 1,
                "min_ties": 1,
            },
            "P4-2_single_site_greedy_trap": {
                "min_dp_terminal_rate": 1.0,
                "max_greedy_terminal_rate": 0.0,
            },
            "P4-3_prospective_crossover_and_controls": {
                "min_dp_c05_paid": 0.85,
                "max_dp_c15_paid": 0.05,
                "min_dp_swap_rate": 0.85,
                "max_dp_equal_forecast_paid": 0.05,
                "max_identity_gated_c05_paid": 0.05,
            },
            "P4-4_reversed_efficacy_twin": {
                "max_paid_abs_diff": 0.0,
                "min_good_preservation": 0.80,
                "max_reversed_preservation": 0.20,
            },
            "P4-5_weak_link_and_equality_tie_boundary": {
                "max_weak_link_acq": 0.0,
                "max_equality_tie_acq": 0.0,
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

    enum_res = run_enumeration_check()
    trap_res = run_trap_sweep()
    seeds_res = run_prospective_seeds()

    p4_1 = (
        enum_res["total_settings"] == pred["P4-1_34560_enumeration"]["total_settings_eq"]
        and enum_res["disagreements"] == pred["P4-1_34560_enumeration"]["disagreements_eq"]
        and enum_res["strict_terminal_positive"] >= pred["P4-1_34560_enumeration"]["min_strict_positive"]
        and enum_res["energy_ties_between_end_0_and_1"] >= pred["P4-1_34560_enumeration"]["min_ties"]
    )
    p4_2 = (
        trap_res["dp_terminal_rate"] >= pred["P4-2_single_site_greedy_trap"]["min_dp_terminal_rate"]
        and trap_res["greedy_terminal_rate"] <= pred["P4-2_single_site_greedy_trap"]["max_greedy_terminal_rate"]
    )
    p4_3 = (
        seeds_res["exact_dp_paid_c05"] >= pred["P4-3_prospective_crossover_and_controls"]["min_dp_c05_paid"]
        and seeds_res["exact_dp_paid_c15"] <= pred["P4-3_prospective_crossover_and_controls"]["max_dp_c15_paid"]
        and seeds_res["exact_dp_swap_protector_rate"] >= pred["P4-3_prospective_crossover_and_controls"]["min_dp_swap_rate"]
        and seeds_res["exact_dp_equal_forecast_paid_rate"] <= pred["P4-3_prospective_crossover_and_controls"]["max_dp_equal_forecast_paid"]
        and seeds_res["identity_gated_paid_c05"] <= pred["P4-3_prospective_crossover_and_controls"]["max_identity_gated_c05_paid"]
    )
    p4_4 = (
        seeds_res["twin_paid_abs_diff"] <= pred["P4-4_reversed_efficacy_twin"]["max_paid_abs_diff"]
        and seeds_res["twin_good_preservation"] >= pred["P4-4_reversed_efficacy_twin"]["min_good_preservation"]
        and seeds_res["twin_reversed_preservation"] <= pred["P4-4_reversed_efficacy_twin"]["max_reversed_preservation"]
    )
    p4_5 = (
        seeds_res["weak_link_acq_rate"] <= pred["P4-5_weak_link_and_equality_tie_boundary"]["max_weak_link_acq"]
        and seeds_res["equality_tie_acq_rate"] <= pred["P4-5_weak_link_and_equality_tie_boundary"]["max_equality_tie_acq"]
    )

    verdicts = {
        "P4-1": p4_1,
        "P4-2": p4_2,
        "P4-3": p4_3,
        "P4-4": p4_4,
        "P4-5": p4_5,
    }
    passed = sum(1 for v in verdicts.values() if v)
    results = {
        "prediction_sha256": actual_sha,
        "enumeration": enum_res,
        "greedy_trap": trap_res,
        "prospective_seeds": seeds_res,
        "verdicts": verdicts,
        "passed_count": passed,
        "total_predictions": len(verdicts),
    }
    RES_PATH.write_text(canonical_json(results), encoding="utf-8")

    md = "\n".join(
        [
            "# P4 Transferred Concern Chain Falsifier Results",
            "",
            f"- Prediction SHA256: `{actual_sha}`",
            f"- Held-out seeds: `{SEEDS[0]}..{SEEDS[-1]}` (`n={len(SEEDS)}`)",
            f"- Summary: `{passed}/{len(verdicts)}` pre-registered predictions PASS",
            "",
            "## Checks & Observed Metrics",
            "",
            f"- `P4-1` (`{'PASS' if p4_1 else 'FAIL'}`): `34,560` settings -> `{enum_res['disagreements']}` disagreements (`strict_pos = {enum_res['strict_terminal_positive']}`, `energy_ties = {enum_res['energy_ties_between_end_0_and_1']}`).",
            f"- `P4-2` (`{'PASS' if p4_2 else 'FAIL'}`): `{trap_res['n_trap_cases']}` greedy-trap cases -> `exact_dp = {trap_res['dp_terminal_rate']:.4f}` vs `greedy_1flip = {trap_res['greedy_terminal_rate']:.4f}`.",
            f"- `P4-3` (`{'PASS' if p4_3 else 'FAIL'}`): `dp(c=0.5) = {seeds_res['exact_dp_paid_c05']:.4f}`, `dp(c=1.5) = {seeds_res['exact_dp_paid_c15']:.4f}`, `dp(swap) = {seeds_res['exact_dp_swap_protector_rate']:.4f}`, `dp(eq_z) = {seeds_res['exact_dp_equal_forecast_paid_rate']:.4f}`, `greedy(c=0.5) = {seeds_res['greedy_paid_c05']:.4f}`, `identity_gated(c=0.5) = {seeds_res['identity_gated_paid_c05']:.4f}`.",
            f"- `P4-4` (`{'PASS' if p4_4 else 'FAIL'}` causal twin): `abs_diff = {seeds_res['twin_paid_abs_diff']:.4f}`, `good_preserve = {seeds_res['twin_good_preservation']:.4f}` -> `reversed_preserve = {seeds_res['twin_reversed_preservation']:.4f}`.",
            f"- `P4-5` (`{'PASS' if p4_5 else 'FAIL'}`): `weak_link_acq = {seeds_res['weak_link_acq_rate']:.4f}`, `equality_tie_acq = {seeds_res['equality_tie_acq_rate']:.4f}`.",
            "",
        ]
    )
    RESULTS_MD_PATH.write_text(md, encoding="utf-8")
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
