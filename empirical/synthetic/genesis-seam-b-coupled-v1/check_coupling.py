"""Post-hoc paired controls for Seam B coupled v1. No new holdout scores.

Call the archived transition directly. Change only the exploration rolls for
a prescribed drop time. The original random policy remains a separate control.
"""

from typing import Literal

import run_seam_b_coupled as v1


def simulate(draws, policy: Literal["keep", "random"] | int, *, coupled=True,
             upkeep=v1.UPKEEP_AFFORDABLE, ticks=v1.T_TICKS):
    if type(policy) is int and 0 <= policy < v1.T_TICKS:
        rolls = [int(t != policy) for t in range(v1.T_TICKS)]
        draws = {**draws, "drop_rolls": [rolls] * v1.N_HOSTS}
    elif policy not in ("keep", "random"):
        raise ValueError("expected keep, random, or a valid fixed drop tick")
    return v1._simulate_arm(draws, coupled=coupled, keep_policy=policy == "keep",
                            upkeep=upkeep, eval_horizon=ticks)


def controlled_draws(noise: list[int]):
    """Identical hosts. The first two admissible shock ticks are 30 and 31."""
    ticks = list(range(v1.SHOCK_WIN_START, v1.SHOCK_WIN_START + v1.COUPLED_SHOCK_COUNT))
    return {
        "init_res": [v1.INIT_RES_MIN] * v1.N_HOSTS,
        "surplus_shocks": [noise] * v1.N_HOSTS,
        "shock_ticks": [ticks] * v1.N_HOSTS,
        "drop_rolls": [[1] * v1.T_TICKS] * v1.N_HOSTS,
    }


def audit_immediate_reward():
    """Measure the one-step net effect before any shock, clipping or bankruptcy."""
    for coupled in (True, False):
        for upkeep in (v1.UPKEEP_AFFORDABLE, v1.UPKEEP_UNAFFORDABLE):
            for noise in v1.SHOCK_VALUES:
                draws = controlled_draws([noise] * v1.T_TICKS)
                with_partner, without = (
                    simulate(draws, policy, coupled=coupled, upkeep=upkeep, ticks=1)
                    for policy in ("keep", 0)
                )
                if (with_partner["partner_alive_final"], without["partner_alive_final"]) != (1, 0):
                    raise ValueError("the paired intervention did not toggle partner presence")
                present = with_partner["mean_final_reserve"]
                absent = without["mean_final_reserve"]
                if not (v1.FLOOR <= min(present, absent) <= max(present, absent) < v1.RESERVE_CAP):
                    raise ValueError("reserve floor or cap confounds the paired comparison")
                direct = present - absent + upkeep
                if direct != 0 or present >= absent:
                    raise ValueError(f"unexpected partner effect: {direct=} {upkeep=} {noise=} {coupled=}")


def early_drop_advantage() -> int:
    """Bound every prefix before using the unclipped paired difference."""
    lo = v1.CALM_SURPLUS + min(v1.SHOCK_VALUES)
    hi = v1.CALM_SURPLUS + max(v1.SHOCK_VALUES)
    count = v1.COUPLED_SHOCK_COUNT
    # n completed ticks have indices 0..n-1. Shock times are distinct.
    for n in range(v1.T_TICKS + 1):
        max_hits = min(count, max(0, n - v1.SHOCK_WIN_START))
        min_hits = max(0, count - max(0, v1.SHOCK_WIN_END + 1 - n))
        low = v1.INIT_RES_MIN + min(
            n * lo - max_hits * v1.COUPLED_SHOCK_DRAIN, n * (lo - v1.UPKEEP_AFFORDABLE)
        )
        high = v1.INIT_RES_MAX + max(
            n * hi - min_hits * v1.COUPLED_SHOCK_DRAIN, n * (hi - v1.UPKEEP_AFFORDABLE)
        )
        if low < v1.FLOOR or high > v1.RESERVE_CAP:
            raise ValueError(f"cannot exclude bankruptcy or clipping after {n} ticks")
    return v1.T_TICKS * v1.UPKEEP_AFFORDABLE - count * v1.COUPLED_SHOCK_DRAIN


if __name__ == "__main__":
    print("Post-hoc, development and analytic controls only. Frozen scores unchanged.")
    audit_immediate_reward()
    print("One-tick direct effect after accounting for upkeep is zero.")
    print("Fixed drop at tick 0 minus keep, per host:", early_drop_advantage())
    for seed in v1.DEV_SEEDS:
        draws = v1._generate_seed_draws(seed)
        for policy in ("random", "keep", 0, 30):
            row = simulate(draws, policy)
            print(seed, policy, "bankrupt", row["bankrupt_hosts"], "mean", row["mean_final_reserve"])
