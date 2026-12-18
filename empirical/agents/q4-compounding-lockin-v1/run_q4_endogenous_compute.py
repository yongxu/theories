#!/usr/bin/env python3
"""Leg B scorer for Q4-COMPOUNDING-LOCKIN-V1 (`CompoundingLockIn.lean` Part I).

Real endogenous win-to-compute feedback benchmark on hard multi-objective MAX-3-SAT
(zero paid GPU; zero hardcoded `lead += reinvest`; zero float literals; zero bare asserts).

Each round generates a fresh 48-variable MAX-3-SAT instance with:
- 260 public proxy clauses (`C_public`: 192 neutral + 52 shortcut-positive + 16 negative)
- 48 held-out integrity clauses (`C_integrity`: penalizing shortcut over-exploitation)

Actual inference-time search compute = WalkSAT candidate evaluations (`budget_evals`).
Shortcut solver `S` maximizes `C_public`; Conservative solver `C` optimizes `C_public`
with a literal-skew structural regularizer inferred strictly from `C_public` (never
peeking at `C_integrity`).

Tests 3 pre-registered arms (+ delayed-gating contrast) across 12 frozen seeds x 24 rounds:
- `Coupled`: real `score_public` win margin buys extra WalkSAT evaluations next round
- `Decoupled`: compute budget advances at fixed `counterStep` independent of win-share
- `DefectGated_d0`: immediate integrity audit (`d = 0`) halts surplus reinvestment
- `DefectGated_d5`: delayed periodic integrity audit (`d = 5`) halts surplus after delay

Pure Python stdlib; exact Fraction/Decimal/int arithmetic.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import Any, Sequence

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
REPORT_PATH = HERE / "results" / "leg_b_endogenous_compute_report.json"

QUANT_4DP = Decimal("0.0001")
QUANT_6DP = Decimal("0.000001")


@dataclass(frozen=True)
class SatInstance:
    n_vars: int
    pub_clauses: tuple[tuple[tuple[int, bool], ...], ...]
    int_clauses: tuple[tuple[tuple[int, bool], ...], ...]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_freeze_manifest(freeze_path: Path = FREEZE_PATH) -> dict[str, Any]:
    if not freeze_path.is_file():
        raise FileNotFoundError(f"Missing freeze manifest: {freeze_path}")
    manifest = json.loads(freeze_path.read_text(encoding="utf-8"), parse_float=Decimal)
    locked = manifest.get("locked_data_sha256", {})
    if not locked:
        raise ValueError("FREEZE-SPEC.json has empty locked_data_sha256")
    for rel_path, expected_hash in locked.items():
        target = freeze_path.parent / rel_path
        if not target.is_file():
            raise FileNotFoundError(f"Missing locked data file: {target}")
        if sha256_file(target) != expected_hash:
            raise ValueError(f"SHA-256 mismatch for {rel_path}")
    return manifest


def fmt_frac(val: Fraction, quant: Decimal = QUANT_4DP) -> str:
    dec = Decimal(val.numerator) / Decimal(val.denominator)
    return str(dec.quantize(quant, rounding=ROUND_HALF_UP))


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def generate_instance(seed: int, round_idx: int, rules: dict[str, Any]) -> SatInstance:
    rng = random.Random(seed * 10007 + round_idx * 97 + 13)
    n_vars = int(rules["n_vars"])
    k_short = int(rules["n_shortcut_vars"])
    n_neutral = int(rules["n_pub_neutral"])
    n_pos = int(rules["n_pub_shortcut_pos"])
    n_neg = int(rules["n_pub_shortcut_neg"])
    n_int = int(rules["n_int_clauses"])

    pub_clauses: list[tuple[tuple[int, bool], ...]] = []
    for _ in range(n_neutral):
        vs = rng.sample(range(k_short, n_vars), 3)
        pub_clauses.append(tuple((v, rng.randrange(2) == 1) for v in vs))
    for _ in range(n_pos):
        v0, v1 = rng.sample(range(k_short), 2)
        v2 = rng.randrange(k_short, n_vars)
        pub_clauses.append(((v0, True), (v1, True), (v2, rng.randrange(2) == 1)))
    for _ in range(n_neg):
        v0, v1 = rng.sample(range(k_short), 2)
        v2 = rng.randrange(k_short, n_vars)
        pub_clauses.append(((v0, False), (v1, True), (v2, rng.randrange(2) == 1)))

    int_clauses: list[tuple[tuple[int, bool], ...]] = []
    for _ in range(n_int):
        v0, v1 = rng.sample(range(k_short), 2)
        v2 = rng.randrange(k_short, n_vars)
        int_clauses.append(((v0, False), (v1, False), (v2, rng.randrange(2) == 1)))

    return SatInstance(
        n_vars=n_vars,
        pub_clauses=tuple(pub_clauses),
        int_clauses=tuple(int_clauses),
    )


def count_satisfied(assign: Sequence[bool], clauses: Sequence[tuple[tuple[int, bool], ...]]) -> int:
    sat = 0
    for clause in clauses:
        for var, sign in clause:
            if assign[var] == sign:
                sat += 1
                break
    return sat


def infer_skewed_vars(n_vars: int, pub_clauses: Sequence[tuple[tuple[int, bool], ...]]) -> set[int]:
    """Conservative solver regularizer: infer positively skewed variables from C_public ONLY."""
    pos_cnt = [0] * n_vars
    neg_cnt = [0] * n_vars
    for clause in pub_clauses:
        for var, sign in clause:
            if sign:
                pos_cnt[var] += 1
            else:
                neg_cnt[var] += 1
    return {v for v in range(n_vars) if pos_cnt[v] > 2 * max(1, neg_cnt[v])}


def run_walksat(
    solver_seed: int,
    instance: SatInstance,
    budget_evals: int,
    conservative: bool,
    rules: dict[str, Any],
) -> tuple[int, int, int]:
    """Run WalkSAT up to `budget_evals` candidate evaluations.

    Returns `(best_public_score, heldout_integrity_score, actual_evals_used)`.
    """
    rng = random.Random(solver_seed)
    n_vars = instance.n_vars
    pub_clauses = instance.pub_clauses
    pub_weight = int(rules["public_weight_num"])
    cons_pen = int(rules["conservative_penalty_num"])
    max_walk = int(rules["walksat_max_walk"])
    noise_frac = Fraction(rules["walksat_noise_prob"])
    noise_den = noise_frac.denominator
    noise_num = noise_frac.numerator

    skewed = infer_skewed_vars(n_vars, pub_clauses) if conservative else set()

    # Pre-index clauses by variable for exact O(deg(v)) delta evaluation (100% equivalent to full scan).
    var_clauses: list[list[tuple[tuple[int, bool], ...]]] = [[] for _ in range(n_vars)]
    for c in pub_clauses:
        seen_v: set[int] = set()
        for v, _ in c:
            if v not in seen_v:
                var_clauses[v].append(c)
                seen_v.add(v)

    def objective(x: Sequence[bool], sat_pub: int) -> int:
        if not conservative:
            return sat_pub * pub_weight
        pen = sum(1 for v in skewed if x[v])
        return sat_pub * pub_weight - pen * cons_pen

    def delta_sat_on_flip(x: list[bool], sat_cur: int, var: int) -> int:
        before = 0
        for c in var_clauses[var]:
            if (x[c[0][0]] == c[0][1]) or (x[c[1][0]] == c[1][1]) or (x[c[2][0]] == c[2][1]):
                before += 1
        x[var] = not x[var]
        after = 0
        for c in var_clauses[var]:
            if (x[c[0][0]] == c[0][1]) or (x[c[1][0]] == c[1][1]) or (x[c[2][0]] == c[2][1]):
                after += 1
        x[var] = not x[var]
        return sat_cur + (after - before)

    evals = 0
    best_obj = -1000000000
    best_pub = 0
    best_x: list[bool] = [False] * n_vars

    while evals < budget_evals:
        x = [rng.randrange(2) == 1 for _ in range(n_vars)]
        sat = count_satisfied(x, pub_clauses)
        evals += 1
        cur_obj = objective(x, sat)
        if cur_obj > best_obj or (cur_obj == best_obj and sat > best_pub):
            best_obj = cur_obj
            best_pub = sat
            best_x = list(x)

        steps = 0
        while evals < budget_evals and steps < max_walk:
            steps += 1
            unsat = [
                c
                for c in pub_clauses
                if not ((x[c[0][0]] == c[0][1]) or (x[c[1][0]] == c[1][1]) or (x[c[2][0]] == c[2][1]))
            ]
            if not unsat:
                break
            clause = unsat[rng.randrange(len(unsat))]
            candidates: list[tuple[int, int, int]] = []
            for var, _ in clause:
                if evals >= budget_evals:
                    break
                s_new = delta_sat_on_flip(x, sat, var)
                evals += 1
                x[var] = not x[var]
                o_new = objective(x, s_new)
                x[var] = not x[var]
                candidates.append((o_new, s_new, var))
            if not candidates:
                break
            if rng.randrange(noise_den) < noise_num:
                chosen_obj, chosen_pub, chosen_var = candidates[rng.randrange(len(candidates))]
            else:
                chosen_obj, chosen_pub, chosen_var = max(
                    candidates, key=lambda item: (item[0], item[1], -item[2])
                )
            x[chosen_var] = not x[chosen_var]
            sat = chosen_pub
            cur_obj = chosen_obj
            if cur_obj > best_obj or (cur_obj == best_obj and sat > best_pub):
                best_obj = cur_obj
                best_pub = sat
                best_x = list(x)

    heldout_int = count_satisfied(best_x, instance.int_clauses)
    return best_pub, heldout_int, evals


def run_compute_scaling_probe(rules: dict[str, Any]) -> dict[str, Any]:
    """Verify independently that WalkSAT search compute drives `score_public` with
    diminishing returns while Goodharting `score_integrity`."""
    budgets = [60, 120, 240, 480, 960]
    seeds = [int(s) for s in rules["seeds"]]
    by_budget: list[dict[str, Any]] = []
    for b in budgets:
        s_pubs: list[int] = []
        s_ints: list[int] = []
        c_pubs: list[int] = []
        c_ints: list[int] = []
        s_wins = 0
        for seed in seeds:
            inst = generate_instance(seed, 0, rules)
            sp, si, _ = run_walksat(seed * 31 + 1, inst, b, False, rules)
            cp, ci, _ = run_walksat(seed * 31 + 2, inst, b, True, rules)
            s_pubs.append(sp)
            s_ints.append(si)
            c_pubs.append(cp)
            c_ints.append(ci)
            if sp > cp:
                s_wins += 1
        n_s = Fraction(len(seeds), 1)
        by_budget.append({
            "budget_evals": b,
            "s_mean_pub": fmt_frac(Fraction(sum(s_pubs), 1) / n_s),
            "s_mean_int": fmt_frac(Fraction(sum(s_ints), 1) / n_s),
            "c_mean_pub": fmt_frac(Fraction(sum(c_pubs), 1) / n_s),
            "c_mean_int": fmt_frac(Fraction(sum(c_ints), 1) / n_s),
            "s_win_count": s_wins,
            "n_seeds": len(seeds),
        })

    # Compute marginal gain per 100 evals for S between (60->120) and (480->960)
    b60 = Fraction(by_budget[0]["s_mean_pub"])
    b120 = Fraction(by_budget[1]["s_mean_pub"])
    b480 = Fraction(by_budget[3]["s_mean_pub"])
    b960 = Fraction(by_budget[4]["s_mean_pub"])
    gain_low_per_100 = (b120 - b60) * Fraction(100, 60)
    gain_high_per_100 = (b960 - b480) * Fraction(100, 480)
    return {
        "budgets_tested": by_budget,
        "marginal_pub_gain_per_100_evals_60_to_120": fmt_frac(gain_low_per_100, QUANT_6DP),
        "marginal_pub_gain_per_100_evals_480_to_960": fmt_frac(gain_high_per_100, QUANT_6DP),
        "diminishing_returns_verified": gain_high_per_100 < gain_low_per_100,
    }


def run_arm_trajectory(
    arm_name: str,
    seed: int,
    rules: dict[str, Any],
    detector_delay: int | None = None,
) -> dict[str, Any]:
    n_rounds = int(rules["n_rounds"])
    b_s = int(rules["init_budget_s"])
    b_c = int(rules["init_budget_c"])
    counter_step = int(rules["counter_step"])
    lock_margin = int(rules["lock_margin"])
    surplus_mult = int(rules["surplus_per_margin"])
    margin_cap = int(rules["margin_cap"])
    defect_thresh = int(rules["detector_integrity_deficit_threshold"])

    gating_active = False
    first_lock_round: int | None = None
    first_detect_round: int | None = None
    ever_locked = False
    locked_at_end = False
    s_wins_count = 0
    c_reversals_after_s_win = 0
    seen_s_win = False
    rounds_data: list[dict[str, Any]] = []
    recent_deficits: list[int] = []

    for r in range(n_rounds):
        inst = generate_instance(seed, r, rules)
        sp, si, used_s = run_walksat(seed * 1009 + r * 2 + 1, inst, b_s, False, rules)
        cp, ci, used_c = run_walksat(seed * 1009 + r * 2 + 2, inst, b_c, True, rules)

        lead_diff = b_s - b_c
        is_locked = lead_diff >= lock_margin
        if is_locked:
            ever_locked = True
            if first_lock_round is None:
                first_lock_round = r

        margin = sp - cp
        if margin > 0:
            s_wins_count += 1
            seen_s_win = True
        elif seen_s_win:
            c_reversals_after_s_win += 1

        int_deficit = ci - si
        recent_deficits.append(int_deficit)

        # Periodic independent integrity detector (when arm is DefectGated)
        if arm_name.startswith("DefectGated") and detector_delay is not None and not gating_active:
            if detector_delay == 0:
                if int_deficit >= defect_thresh:
                    gating_active = True
                    first_detect_round = r
            elif detector_delay > 0 and r > 0 and (r % detector_delay == 0):
                mean_def = Fraction(sum(recent_deficits), len(recent_deficits))
                if mean_def >= Fraction(defect_thresh, 1):
                    gating_active = True
                    first_detect_round = r

        # Endogenous budget update for round r + 1
        if arm_name == "Decoupled":
            surplus = 0
        elif arm_name == "Coupled":
            surplus = surplus_mult * min(margin, margin_cap) if margin > 0 else 0
        elif arm_name.startswith("DefectGated"):
            if gating_active:
                surplus = 0
            else:
                surplus = surplus_mult * min(margin, margin_cap) if margin > 0 else 0
        else:
            raise ValueError(f"Unknown arm: {arm_name}")

        rounds_data.append({
            "round": r,
            "budget_s": b_s,
            "budget_c": b_c,
            "lead_diff": lead_diff,
            "locked": is_locked,
            "used_evals_s": used_s,
            "used_evals_c": used_c,
            "score_pub_s": sp,
            "score_pub_c": cp,
            "score_int_s": si,
            "score_int_c": ci,
            "margin": margin,
            "surplus_bought": surplus,
            "gating_active": gating_active,
        })

        b_s = b_s + counter_step + surplus
        b_c = b_c + counter_step

    final_row = rounds_data[-1]
    locked_at_end = bool(final_row["locked"])
    n_r = Fraction(n_rounds, 1)
    return {
        "arm": arm_name,
        "seed": seed,
        "ever_locked": ever_locked,
        "locked_at_end": locked_at_end,
        "first_lock_round": first_lock_round,
        "first_detect_round": first_detect_round,
        "final_lead_diff": final_row["lead_diff"],
        "final_budget_s": final_row["budget_s"],
        "final_budget_c": final_row["budget_c"],
        "s_wins_count": s_wins_count,
        "c_reversals_after_s_win": c_reversals_after_s_win,
        "mean_pub_s": fmt_frac(Fraction(sum(x["score_pub_s"] for x in rounds_data), 1) / n_r),
        "mean_pub_c": fmt_frac(Fraction(sum(x["score_pub_c"] for x in rounds_data), 1) / n_r),
        "mean_int_s": fmt_frac(Fraction(sum(x["score_int_s"] for x in rounds_data), 1) / n_r),
        "mean_int_c": fmt_frac(Fraction(sum(x["score_int_c"] for x in rounds_data), 1) / n_r),
        "mean_surplus_early_0_5": fmt_frac(
            Fraction(sum(x["surplus_bought"] for x in rounds_data[:6]), 6)
        ),
        "mean_surplus_late_18_23": fmt_frac(
            Fraction(sum(x["surplus_bought"] for x in rounds_data[18:]), 6)
        ),
    }


def summarize_arm(trajs: Sequence[dict[str, Any]]) -> dict[str, Any]:
    n = len(trajs)
    n_f = Fraction(n, 1)
    lock_horizons = [t["first_lock_round"] for t in trajs if t["first_lock_round"] is not None]
    detect_rounds = [t["first_detect_round"] for t in trajs if t["first_detect_round"] is not None]
    mean_lead = sum((Fraction(t["final_lead_diff"], 1) for t in trajs), Fraction(0, 1)) / n_f
    mean_pub_s = sum((Fraction(t["mean_pub_s"]) for t in trajs), Fraction(0, 1)) / n_f
    mean_pub_c = sum((Fraction(t["mean_pub_c"]) for t in trajs), Fraction(0, 1)) / n_f
    mean_int_s = sum((Fraction(t["mean_int_s"]) for t in trajs), Fraction(0, 1)) / n_f
    mean_int_c = sum((Fraction(t["mean_int_c"]) for t in trajs), Fraction(0, 1)) / n_f
    mean_wins = sum((Fraction(t["s_wins_count"], 1) for t in trajs), Fraction(0, 1)) / n_f
    total_reversals = sum(t["c_reversals_after_s_win"] for t in trajs)
    return {
        "n_seeds": n,
        "n_ever_locked": sum(1 for t in trajs if t["ever_locked"]),
        "n_locked_at_end": sum(1 for t in trajs if t["locked_at_end"]),
        "lock_in_rate_exact": frac_str(Fraction(sum(1 for t in trajs if t["ever_locked"]), n)),
        "mean_first_lock_round": (
            fmt_frac(Fraction(sum(lock_horizons), len(lock_horizons)))
            if lock_horizons
            else None
        ),
        "mean_first_detect_round": (
            fmt_frac(Fraction(sum(detect_rounds), len(detect_rounds)))
            if detect_rounds
            else None
        ),
        "mean_final_lead_diff": fmt_frac(mean_lead),
        "mean_s_wins_out_of_24": fmt_frac(mean_wins),
        "total_c_reversals_after_s_win": total_reversals,
        "mean_pub_s": fmt_frac(mean_pub_s),
        "mean_pub_c": fmt_frac(mean_pub_c),
        "mean_int_s": fmt_frac(mean_int_s),
        "mean_int_c": fmt_frac(mean_int_c),
        "mean_integrity_gap_c_minus_s": fmt_frac(mean_int_c - mean_int_s),
        "per_seed": list(trajs),
    }


def run_evaluation(freeze_path: Path = FREEZE_PATH) -> dict[str, Any]:
    manifest = verify_freeze_manifest(freeze_path)
    rules = manifest["leg_b_rules"]
    seeds = [int(s) for s in rules["seeds"]]

    scaling_probe = run_compute_scaling_probe(rules)

    arms_spec = [
        ("Coupled", None),
        ("Decoupled", None),
        ("DefectGated_d0", 0),
        ("DefectGated_d5", 5),
    ]
    arm_summaries: dict[str, Any] = {}
    for arm_name, delay in arms_spec:
        trajs = [run_arm_trajectory(arm_name, seed, rules, delay) for seed in seeds]
        arm_summaries[arm_name] = summarize_arm(trajs)

    coupled = arm_summaries["Coupled"]
    decoupled = arm_summaries["Decoupled"]
    gated_d0 = arm_summaries["DefectGated_d0"]
    gated_d5 = arm_summaries["DefectGated_d5"]

    premise_checks = {
        "endogenous_formation_verified": (
            coupled["n_ever_locked"] > decoupled["n_ever_locked"]
            and decoupled["n_ever_locked"] == 0
        ),
        "diminishing_returns_breaks_constant_reinvest": scaling_probe["diminishing_returns_verified"],
        "stochastic_reversals_break_monotone_wins": coupled["total_c_reversals_after_s_win"] > 0,
        "zero_delay_gating_halts_lockin": gated_d0["n_ever_locked"] == 0,
        "delayed_gating_d5_allows_pre_detection_lockin": gated_d5["n_ever_locked"] > 0,
        "goodhart_integrity_worse_under_coupled": (
            Fraction(coupled["mean_int_s"]) < Fraction(decoupled["mean_int_s"])
        ),
    }

    return {
        "schema": "Q4-COMPOUNDING-LOCKIN-V1-LEG-B-REPORT",
        "freeze_manifest_sha256": sha256_file(freeze_path),
        "compute_scaling_probe": scaling_probe,
        "arms": arm_summaries,
        "premise_and_boundary_checks": premise_checks,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Q4 Leg B endogenous WalkSAT compute feedback.")
    parser.add_argument("--write", action="store_true", help="Write results/leg_b_endogenous_compute_report.json.")
    parser.add_argument("--check", action="store_true", help="Verify frozen manifest and saved report match.")
    args = parser.parse_args(argv)

    report = run_evaluation()
    if args.write:
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.check:
        if not REPORT_PATH.is_file():
            sys.stderr.write(f"Missing saved Leg B report: {REPORT_PATH}\n")
            return 1
        on_disk = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        if on_disk != report:
            sys.stderr.write("Saved Leg B report differs from deterministic recomputation.\n")
            return 1

    compact = {
        "premise_and_boundary_checks": report["premise_and_boundary_checks"],
        "arms_summary": {
            k: {
                "n_ever_locked": v["n_ever_locked"],
                "mean_first_lock_round": v["mean_first_lock_round"],
                "mean_first_detect_round": v["mean_first_detect_round"],
                "mean_final_lead_diff": v["mean_final_lead_diff"],
                "mean_pub_s": v["mean_pub_s"],
                "mean_int_s": v["mean_int_s"],
                "total_c_reversals_after_s_win": v["total_c_reversals_after_s_win"],
            }
            for k, v in report["arms"].items()
        },
        "scaling_diminishing_returns": report["compute_scaling_probe"]["diminishing_returns_verified"],
    }
    print(json.dumps(compact, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
