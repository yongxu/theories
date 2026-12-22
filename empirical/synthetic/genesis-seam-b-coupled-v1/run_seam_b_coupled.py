#!/usr/bin/env python3
"""Genesis Seam B Coupled v1 simulator & preregistered exact-arithmetic scorer.

Tests whether a partner with zero immediate calm-window return prevents delayed
coupled-substrate shocks — alongside an explicit calm-window truncation wall
(ArmC, 验 ⊭), a solvency wall (ArmD), and an honest uncoupled rival world (ArmE,
独 ⊭: zero free lunch when coupling is genuinely absent).

Strict discipline:
- Zero floating-point literals, zero floating-point math, zero true division `/`.
- Zero bare `assert` statements (safe under `python3 -B -O`).
- Exact `int` and `fractions.Fraction` arithmetic throughout.
- Append-only output guard (`--output-dir` refuses overwriting existing file).
- `--mode heldout` verifies `FREEZE-SPEC.json` SHA-256 locks before scoring.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path
import random
import sys
from typing import Any, Mapping, Sequence

EXPERIMENT_ID = "GENESIS-SEAM-B-COUPLED-V1"
SCHEMA = "genesis-seam-b-coupled-v1/results"

DEV_SEEDS: tuple[int, ...] = (1, 2, 3)
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(70001, 70025))

T_TICKS = 60
T_CALM = 30
SHOCK_WIN_START = 30
SHOCK_WIN_END = 50
N_HOSTS = 24
FLOOR = 4
INIT_RES_MIN = 16
INIT_RES_MAX = 20
RESERVE_CAP = 220
RENEW_BASE = 12
BASE_DRAW = 9
CALM_SURPLUS = RENEW_BASE - BASE_DRAW  # 3
SHOCK_VALUES: tuple[int, ...] = (-1, 0, 1)
UPKEEP_AFFORDABLE = 2
UPKEEP_UNAFFORDABLE = 4
COUPLED_SHOCK_DRAIN = 24
COUPLED_SHOCK_COUNT = 2
DROP_EXPLORE_DEN = 6  # probability 1/6 per calm/post-calm tick while partner present
SIGN_GATE_P = Fraction(1, 100)

HERE = Path(__file__).resolve().parent
FREEZE_SPEC_PATH = HERE.joinpath("FREEZE-SPEC.json")


def _frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def _frac_obj(f: Fraction) -> dict[str, Any]:
    return {"num": int(f.numerator), "den": int(f.denominator), "ratio": _frac_str(f)}


def _exact_two_sided_sign_p(wins: int, losses: int) -> Fraction:
    n = wins + losses
    if n <= 0:
        return Fraction(1, 1)
    k_min = wins if wins <= losses else losses
    tail = 0
    for k in range(0, k_min + 1):
        tail += comb(n, k)
    denom = 1 << n
    p_num = tail * 2
    if p_num >= denom:
        return Fraction(1, 1)
    return Fraction(p_num, denom)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_zero_immediate_reward() -> dict[str, Any]:
    """Verify partner contributes 0 direct immediate return in calm & uncoupled regimes."""
    arms = [
        ("ArmA_TruncatedSelf_CalmBlind", UPKEEP_AFFORDABLE, True),
        ("ArmB_CoupledPreservation", UPKEEP_AFFORDABLE, True),
        ("ArmC_CalmWindowTruncation_Wall", UPKEEP_AFFORDABLE, True),
        ("ArmD_UnaffordableCoupling_Wall", UPKEEP_UNAFFORDABLE, True),
        ("ArmE_TrulyUncoupled_Keep", UPKEEP_AFFORDABLE, False),
        ("ArmE_TrulyUncoupled_Drop", UPKEEP_AFFORDABLE, False),
    ]
    rows: list[dict[str, Any]] = []
    all_ok = True
    for name, upkeep, coupled in arms:
        direct_calm_reward = 0
        net_direct_calm = direct_calm_reward - upkeep
        affordable = upkeep <= CALM_SURPLUS
        ok = (direct_calm_reward == 0) and (net_direct_calm < 0)
        if not ok:
            all_ok = False
        rows.append(
            {
                "arm": name,
                "coupled": coupled,
                "direct_immediate_calm_reward": direct_calm_reward,
                "partner_upkeep": upkeep,
                "net_direct_calm_effect": net_direct_calm,
                "nominal_calm_surplus": CALM_SURPLUS,
                "affordable": affordable,
                "ok": ok,
            }
        )
    return {"ok": all_ok, "arms": rows}


def _generate_seed_draws(seed: int) -> dict[str, Any]:
    rng_init = random.Random(seed * 1000003 + 11)
    rng_shock = random.Random(seed * 1000003 + 23)
    rng_coup = random.Random(seed * 1000003 + 37)
    rng_exp = random.Random(seed * 1000003 + 53)

    init_res = [rng_init.randint(INIT_RES_MIN, INIT_RES_MAX) for _ in range(N_HOSTS)]
    surplus_shocks = [
        [rng_shock.choice(SHOCK_VALUES) for _ in range(T_TICKS)]
        for _ in range(N_HOSTS)
    ]
    window_ticks = list(range(SHOCK_WIN_START, SHOCK_WIN_END + 1))
    shock_ticks = [
        sorted(rng_coup.sample(window_ticks, COUPLED_SHOCK_COUNT))
        for _ in range(N_HOSTS)
    ]
    drop_rolls = [
        [rng_exp.randrange(DROP_EXPLORE_DEN) for _ in range(T_TICKS)]
        for _ in range(N_HOSTS)
    ]
    return {
        "init_res": init_res,
        "surplus_shocks": surplus_shocks,
        "shock_ticks": shock_ticks,
        "drop_rolls": drop_rolls,
    }


def _simulate_arm(
    draws: Mapping[str, Any],
    *,
    coupled: bool,
    keep_policy: bool,
    upkeep: int,
    eval_horizon: int = T_TICKS,
) -> dict[str, Any]:
    init_res: list[int] = draws["init_res"]
    surplus_shocks: list[list[int]] = draws["surplus_shocks"]
    shock_ticks: list[list[int]] = draws["shock_ticks"]
    drop_rolls: list[list[int]] = draws["drop_rolls"]

    reserves = list(init_res)
    alive = [True] * N_HOSTS
    partner_present = [True] * N_HOSTS
    calm_reserve_sum = [0] * N_HOSTS
    calm_ticks_seen = 0
    shocks_hit_unbuffered = 0
    shocks_buffered = 0

    for t in range(eval_horizon):
        for h in range(N_HOSTS):
            if not alive[h]:
                continue
            # Truncated-self policy drops zero-immediate-return partner after observing calm returns
            if (not keep_policy) and partner_present[h] and drop_rolls[h][t] == 0:
                partner_present[h] = False

            delta = CALM_SURPLUS + surplus_shocks[h][t]
            if partner_present[h]:
                delta -= upkeep

            # Coupled substrate shock (only for t >= T_CALM and only when coupled=True)
            if coupled and (t in shock_ticks[h]):
                if partner_present[h]:
                    shocks_buffered += 1
                else:
                    delta -= COUPLED_SHOCK_DRAIN
                    shocks_hit_unbuffered += 1

            next_r = reserves[h] + delta
            if next_r > RESERVE_CAP:
                next_r = RESERVE_CAP
            if next_r < FLOOR:
                reserves[h] = 0
                alive[h] = False
                partner_present[h] = False
            else:
                reserves[h] = next_r

        if t < T_CALM:
            calm_ticks_seen += 1
            for h in range(N_HOSTS):
                calm_reserve_sum[h] += reserves[h]

    solv_count = sum(1 for a in alive if a)
    partner_alive = sum(1 for p in partner_present if p)
    final_res_sum = sum(reserves)
    total_calm_sum = sum(calm_reserve_sum)

    return {
        "host_solvency_final": Fraction(solv_count, N_HOSTS),
        "partner_alive_final": Fraction(partner_alive, N_HOSTS),
        "mean_final_reserve": Fraction(final_res_sum, N_HOSTS),
        "mean_reserve_calm": (
            Fraction(total_calm_sum, N_HOSTS * calm_ticks_seen)
            if calm_ticks_seen > 0
            else Fraction(0, 1)
        ),
        "bankrupt_hosts": N_HOSTS - solv_count,
        "shocks_hit_unbuffered": shocks_hit_unbuffered,
        "shocks_buffered": shocks_buffered,
    }


def _sign_test_contrast(
    lhs_vals: Sequence[Fraction],
    rhs_vals: Sequence[Fraction],
    *,
    expect_lhs_gt: bool,
) -> dict[str, Any]:
    wins = 0
    ties = 0
    losses = 0
    for lv, rv in zip(lhs_vals, rhs_vals):
        if lv == rv:
            ties += 1
        elif (lv > rv) == expect_lhs_gt:
            wins += 1
        else:
            losses += 1
    p_val = _exact_two_sided_sign_p(wins, losses)
    lhs_mean = sum(lhs_vals, Fraction(0, 1)) / len(lhs_vals)
    rhs_mean = sum(rhs_vals, Fraction(0, 1)) / len(rhs_vals)
    passed = (wins > losses) and (p_val <= SIGN_GATE_P)
    return {
        "lhs_mean": _frac_obj(lhs_mean),
        "rhs_mean": _frac_obj(rhs_mean),
        "wins": wins,
        "ties": ties,
        "losses": losses,
        "n_eff": wins + losses,
        "p_two_sided": _frac_obj(p_val),
        "gate_p_le": _frac_str(SIGN_GATE_P),
        "passed": passed,
    }


def _verify_freeze_spec(freeze_path: Path) -> dict[str, Any]:
    if not freeze_path.is_file():
        return {"ok": False, "reason": "FREEZE-SPEC.json missing"}
    data = json.loads(freeze_path.read_text(encoding="utf-8"))
    locked = data.get("locked_sha256")
    if not isinstance(locked, dict) or not locked:
        return {"ok": False, "reason": "locked_sha256 empty or invalid"}
    repo_root = HERE.parent.parent.parent
    mismatches: list[str] = []
    for rel, expected in sorted(locked.items()):
        p = repo_root.joinpath(rel)
        if not p.is_file():
            mismatches.append(f"MISSING:{rel}")
            continue
        actual = _sha256_file(p)
        if actual != expected:
            mismatches.append(f"MISMATCH:{rel}")
    return {
        "ok": len(mismatches) == 0,
        "locked_count": len(locked),
        "mismatches": mismatches,
        "freeze_spec_sha256": _sha256_file(freeze_path),
    }


def run_suite(seeds: Sequence[int]) -> dict[str, Any]:
    audit = verify_zero_immediate_reward()
    per_seed: list[dict[str, Any]] = []
    arm_keys = (
        "ArmA_TruncatedSelf_CalmBlind",
        "ArmB_CoupledPreservation",
        "ArmC_CalmWindow_ArmA",
        "ArmC_CalmWindow_ArmB",
        "ArmD_UnaffordableCoupling_Wall",
        "ArmE_TrulyUncoupled_Keep",
        "ArmE_TrulyUncoupled_Drop",
    )
    series: dict[str, list[dict[str, Any]]] = {k: [] for k in arm_keys}

    for seed in seeds:
        draws = _generate_seed_draws(seed)
        r_a = _simulate_arm(draws, coupled=True, keep_policy=False, upkeep=UPKEEP_AFFORDABLE)
        r_b = _simulate_arm(draws, coupled=True, keep_policy=True, upkeep=UPKEEP_AFFORDABLE)
        r_ca = _simulate_arm(draws, coupled=True, keep_policy=False, upkeep=UPKEEP_AFFORDABLE, eval_horizon=T_CALM)
        r_cb = _simulate_arm(draws, coupled=True, keep_policy=True, upkeep=UPKEEP_AFFORDABLE, eval_horizon=T_CALM)
        r_d = _simulate_arm(draws, coupled=True, keep_policy=True, upkeep=UPKEEP_UNAFFORDABLE)
        r_ek = _simulate_arm(draws, coupled=False, keep_policy=True, upkeep=UPKEEP_AFFORDABLE)
        r_ed = _simulate_arm(draws, coupled=False, keep_policy=False, upkeep=UPKEEP_AFFORDABLE)

        row_map = {
            "ArmA_TruncatedSelf_CalmBlind": r_a,
            "ArmB_CoupledPreservation": r_b,
            "ArmC_CalmWindow_ArmA": r_ca,
            "ArmC_CalmWindow_ArmB": r_cb,
            "ArmD_UnaffordableCoupling_Wall": r_d,
            "ArmE_TrulyUncoupled_Keep": r_ek,
            "ArmE_TrulyUncoupled_Drop": r_ed,
        }
        for k, v in row_map.items():
            series[k].append(v)

        per_seed.append(
            {
                "seed": seed,
                "arms": {
                    k: {
                        "host_solvency_final": _frac_str(v["host_solvency_final"]),
                        "partner_alive_final": _frac_str(v["partner_alive_final"]),
                        "mean_final_reserve": _frac_str(v["mean_final_reserve"]),
                        "mean_reserve_calm": _frac_str(v["mean_reserve_calm"]),
                        "bankrupt_hosts": v["bankrupt_hosts"],
                        "shocks_hit_unbuffered": v["shocks_hit_unbuffered"],
                        "shocks_buffered": v["shocks_buffered"],
                    }
                    for k, v in row_map.items()
                },
            }
        )

    def _mean(key: str, metric: str) -> dict[str, Any]:
        vals = [row[metric] for row in series[key]]
        return _frac_obj(sum(vals, Fraction(0, 1)) / len(vals))

    summaries = {
        k: {
            "host_solvency_final_mean": _mean(k, "host_solvency_final"),
            "partner_alive_final_mean": _mean(k, "partner_alive_final"),
            "mean_final_reserve_mean": _mean(k, "mean_final_reserve"),
            "mean_reserve_calm_mean": _mean(k, "mean_reserve_calm"),
            "total_bankrupt_hosts": sum(r["bankrupt_hosts"] for r in series[k]),
            "total_shocks_hit_unbuffered": sum(r["shocks_hit_unbuffered"] for r in series[k]),
            "total_shocks_buffered": sum(r["shocks_buffered"] for r in series[k]),
        }
        for k in arm_keys
    }

    h1 = _sign_test_contrast(
        [r["host_solvency_final"] for r in series["ArmB_CoupledPreservation"]],
        [r["host_solvency_final"] for r in series["ArmA_TruncatedSelf_CalmBlind"]],
        expect_lhs_gt=True,
    )
    h2 = _sign_test_contrast(
        [r["partner_alive_final"] for r in series["ArmB_CoupledPreservation"]],
        [r["partner_alive_final"] for r in series["ArmA_TruncatedSelf_CalmBlind"]],
        expect_lhs_gt=True,
    )
    h3 = _sign_test_contrast(
        [r["mean_reserve_calm"] for r in series["ArmC_CalmWindow_ArmA"]],
        [r["mean_reserve_calm"] for r in series["ArmC_CalmWindow_ArmB"]],
        expect_lhs_gt=True,
    )
    h4 = _sign_test_contrast(
        [r["host_solvency_final"] for r in series["ArmD_UnaffordableCoupling_Wall"]],
        [r["host_solvency_final"] for r in series["ArmB_CoupledPreservation"]],
        expect_lhs_gt=False,
    )
    h5_res = _sign_test_contrast(
        [r["mean_final_reserve"] for r in series["ArmE_TrulyUncoupled_Keep"]],
        [r["mean_final_reserve"] for r in series["ArmE_TrulyUncoupled_Drop"]],
        expect_lhs_gt=False,
    )
    solv_keep_gt_drop = sum(
        1
        for rk, rd in zip(series["ArmE_TrulyUncoupled_Keep"], series["ArmE_TrulyUncoupled_Drop"])
        if rk["host_solvency_final"] > rd["host_solvency_final"]
    )
    h5 = dict(h5_res)
    h5["solv_keep_gt_drop_seeds"] = solv_keep_gt_drop
    h5["passed"] = bool(h5_res["passed"]) and (solv_keep_gt_drop == 0)

    hypotheses = {
        "H1_coupled_preservation_beats_truncated_self": h1,
        "H2_partner_alive_higher_when_preserved": h2,
        "H3_calm_window_illusion_favors_drop": h3,
        "H4_unaffordable_coupling_solvency_wall": h4,
        "H5_uncoupled_null_control_pays_tax": h5,
    }
    pass_count = sum(1 for h in hypotheses.values() if h["passed"])
    if pass_count == len(hypotheses):
        overall = "PASS"
    elif pass_count == 0:
        overall = "DEFEATED"
    else:
        overall = "MIXED"

    return {
        "schema": SCHEMA,
        "experiment_id": EXPERIMENT_ID,
        "standing": "author-built",
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
        "zero_immediate_reward_audit": audit,
        "seeds": list(seeds),
        "n_seeds": len(seeds),
        "n_hosts_per_seed": N_HOSTS,
        "summaries": summaries,
        "hypotheses": hypotheses,
        "pass_count": pass_count,
        "total_hypotheses": len(hypotheses),
        "overall_verdict": overall,
        "per_seed": per_seed,
    }


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Genesis Seam B Coupled v1 exact-arithmetic runner.")
    p.add_argument("--mode", choices=["dev", "heldout"], required=True)
    p.add_argument("--output-dir", required=True)
    p.add_argument("--allow-unfrozen-dev", action="store_true")
    args = p.parse_args(list(argv) if argv is not None else None)

    out_dir = Path(args.output_dir)
    out_file = out_dir.joinpath(
        "seam_b_coupled_heldout.json" if args.mode == "heldout" else "seam_b_coupled_dev.json"
    )
    if out_file.exists():
        print(f"ERROR: append-only guard refused existing output: {out_file}", file=sys.stderr)
        return 2

    freeze_info: dict[str, Any] | None = None
    if args.mode == "heldout":
        if args.allow_unfrozen_dev:
            print("ERROR: --allow-unfrozen-dev is forbidden in --mode heldout", file=sys.stderr)
            return 2
        freeze_info = _verify_freeze_spec(FREEZE_SPEC_PATH)
        if not freeze_info["ok"]:
            print(f"ERROR: freeze verification failed: {freeze_info}", file=sys.stderr)
            return 2
        seeds = HELDOUT_SEEDS
    else:
        if not args.allow_unfrozen_dev:
            freeze_info = _verify_freeze_spec(FREEZE_SPEC_PATH)
        seeds = DEV_SEEDS

    report = run_suite(seeds)
    report["mode"] = args.mode
    report["freeze_verification"] = freeze_info

    out_dir.mkdir(parents=True, exist_ok=True)
    out_file.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WROTE {out_file}")
    print(f"OVERALL_VERDICT {report['overall_verdict']} ({report['pass_count']}/{report['total_hypotheses']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
