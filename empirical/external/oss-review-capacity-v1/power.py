#!/usr/bin/env python3
"""How often would the plan's label come out right? Invented data only.

    python3 -B power.py calm | noisy | other | shares | checks   prints one part of the figures

The label rule is the one in run_analysis.py, before its checks. Waits are drawn as
the logarithm of days: median 3 days, spread 2; 13 projects; 24 merged items in each
baseline year and 22 in 2026, before the 168-day cut. All of these are assumptions.
"""
from collections import Counter
import math
import random
import sys

from run_analysis import (ALPHA, FASTER, FOLLOW_UP_DAYS, HALF, NOT_MUCH_SLOWER, SLOWER, UP, NOT_UP,
                          analyse, chance_longer, label_m1, label_share, median_log_ratio, summarise)
from fractions import Fraction

SEED = 20261223
YEAR_NOISE = {"calm": 0.3, "noisy": 0.7}
SHARE_NOISE = {"calm": 0.03, "noisy": 0.08}


def draw(rng, n, centre, spread=2.0):
    x = (rng.gauss(centre, spread) for _ in range(n))
    return [max(1, round(86400 * math.exp(v))) for v in x if v <= math.log(FOLLOW_UP_DAYS)]


def one_run(rng, ratio, noise, drift=0.0, shared=0.0, spread=2.0):
    """drift is the yearly step in log waits; shared moves every project in 2026."""
    values, ratios, shift = {}, {}, {}
    together = rng.gauss(0, shared) if shared else 0.0
    for k in range(13):
        w = {}
        for year, n in ((2021, 24), (2022, 24), (2026, 22)):
            centre = math.log(3) + rng.gauss(0, noise) + drift * (year - 2021)
            if year == 2026:
                centre += math.log(ratio) + rng.gauss(0, 0.3) + together
            w[year] = draw(rng, n, centre, spread)
        values[k] = (chance_longer(w[2026], w[2021]) + chance_longer(w[2026], w[2022])) / 2
        ratios[k] = median_log_ratio(w[2026], w[2021] + w[2022])
        shift[k] = chance_longer(w[2022], w[2021])
    return values, ratios, shift


def label_rates(ratio, noise, runs, seed=SEED, **more):
    rng = random.Random(f"{seed}/{ratio}/{noise}/{sorted(more.items())}")
    counts = {SLOWER: 0, FASTER: 0, NOT_MUCH_SLOWER: 0, "slower after the 2022-2021 control": 0}
    for _ in range(runs):
        values, ratios, shift = one_run(rng, ratio, noise, **more)
        label = label_m1(values, ratios, False)
        if label in counts:
            counts[label] += 1
        if label == SLOWER:
            a, b = summarise(values, HALF), summarise(shift, HALF)
            moved = (b["p"] <= ALPHA and b["mean"] > HALF) or abs(b["mean"] - HALF) >= a["mean"] - HALF
            counts["slower after the 2022-2021 control"] += not moved
    return {k: v / runs for k, v in counts.items()}


def share_rates(rise, noise, runs, items):
    """Undecided share: base about 25%, differing between projects; `items` in each year."""
    rng = random.Random(f"{SEED}/share/{rise}/{noise}/{items}")
    up = not_up = 0
    for _ in range(runs):
        values = {}
        for k in range(13):
            base = min(0.7, max(0.03, rng.gauss(0.25, 0.08)))
            s = []
            for extra, n in ((0, items[0]), (0, items[0]), (rise, items[1])):
                q = min(1, max(0, base + extra + rng.gauss(0, noise)))
                s.append(Fraction(sum(rng.random() < q for _ in range(n)), n))
            values[k] = s[2] - (s[0] + s[1]) / 2
        label = label_share(values)
        up += label == UP
        not_up += label == NOT_UP
    return up / runs, not_up / runs


def after_checks(runs):
    """The whole program on invented items: the label before and after the checks, and C2 beside M1."""
    from test_analysis import world  # invented worlds; imported late because the tests import this file
    for ratio in (1, 1.5, 2):
        for name, noise in YEAR_NOISE.items():
            rng = random.Random(f"{SEED}/checks/{ratio}/{noise}")
            before, after, failed, means = Counter(), Counter(), Counter(), []
            for _ in range(runs):
                r = analyse(world(rng, "A", noise=noise, factor=ratio))
                before[r["label_before_checks"]] += 1
                after[r["label"]] += 1
                failed.update(r["failed_checks"])
                c2 = r["M1_checks"]["C2 only Monday to Friday counted in the wait"]["summary"]["mean"]
                means.append((float(r["M1"]["summary"]["mean"]), float(c2)))
            print(name, ratio, "before", dict(before), "after", dict(after), "failed", dict(failed),
                  "mean M1 %.3f, C2 %.3f" % tuple(sum(m) / runs for m in zip(*means)), flush=True)


def main(part: str) -> None:
    if part in YEAR_NOISE:
        for ratio in (1, 1.5, 2, 3):
            print(part, ratio, label_rates(ratio, YEAR_NOISE[part], 2000), flush=True)
    elif part == "other":
        for name, noise in YEAR_NOISE.items():
            print("steady drift to 3 times over five years,", name,
                  label_rates(1, noise, 1000, drift=math.log(3) / 5), flush=True)
        print("shared event in 2026, spread 0.4, calm", label_rates(1, 0.3, 1000, shared=0.4), flush=True)
        print("true 2.5 times, item spread 3, calm", label_rates(2.5, 0.3, 1000, spread=3.0), flush=True)
    elif part == "shares":
        for name, noise in SHARE_NOISE.items():
            for rise in (0, 0.05, 0.10):
                print("share", name, rise, "M2 up, not up %.2f %.2f" % share_rates(rise, noise, 1000, (38, 38)),
                      "| M2b %.2f %.2f" % share_rates(rise, noise, 1000, (31, 20)), flush=True)
    elif part == "checks":
        after_checks(200)
    else:
        raise SystemExit("choose calm, noisy, other, shares or checks")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "")
