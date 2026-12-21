"""Recompute two archive examples and check the new reporting counterexample.

Run from the repository root. Reads only previously extracted observations,
without importing any program from the old archive or executing its scripts.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import groupby, product
import json
from math import prod
from statistics import mean
import subprocess

OBS = ("archive/v1-final:experiments/integrated-correction/general-framework/"
       "generative-basis/inquiry-correspondence/situated-recovery/"
       "memory-updating-observations.json")


def motor():
    records = json.loads(subprocess.check_output(["git", "show", OBS]))
    changes = []
    total = 0
    for pid, group in groupby(records, lambda r: r["participant"]):
        rows = list(group)
        cue = next(r["cue"] for r in rows if r["block"] == "Triplet1")
        plus = next(r["field_gain"] for r in rows
                    if r["block"] == "Exposure" and r["cue"] == cue)
        samples = [[] for _ in range(4)]
        for a, b, c in zip(rows, rows[1:], rows[2:]):
            if not b["block"].startswith("Triplet") or b["field_type"] != 1:
                continue
            if not (a["trial"] + 1 == b["trial"] == c["trial"] - 1
                    and a["block"] == b["block"] == c["block"]
                    and a["field_type"] == c["field_type"] == 2
                    and a["cue"] == c["cue"] == cue and abs(b["field_gain"]) == .15):
                raise ValueError((pid, b["trial"]))
            direction = 1 if b["field_gain"] > 0 else -1
            i = 2 * int(direction * plus < 0) + int(b["cue"] != cue)
            samples[i].append(direction * (c["adaptation"] - a["adaptation"]))
            total += 1
        if list(map(len, samples)) != [36, 12, 12, 36]:
            raise ValueError(pid)
        a, b, c, d = [mean(x[-8:]) - mean(x[:4]) for x in samples]
        changes.append(((a - b + c - d)/2, (a + b - c - d)/2, a - b - c + d))
    estimates = tuple(round(mean(v), 5) for v in zip(*changes))
    print("rows, people, triplets, Δ(cue, perturbation, interaction):",
          len(records), len(changes), total, estimates)
    if (len(records), len(changes), total, estimates) != (
            51152, 24, 2304, (.017, .10666, -.02608)):
        raise ValueError("Archived motor contrasts differ")


def inheritance():
    low, high = F(1, 20), F(9, 20)
    for path, target in [("00010", F(73, 164)), ("01000", F(145, 964))]:
        weights = {}
        for first, last in product((low, high), repeat=2):
            weights[first, last] = prod(p if a != b else 1 - p for p, a, b in
                                       zip((first, first, last, last), path, path[1:]))
        for family in [[(low, low), (high, high)], list(weights)]:
            need = (sum(t[1] * weights[t] for t in family) / sum(weights[t] for t in family))
            print(path, len(family), need, float(need))
            if need != (F(8857, 20324) if len(family) == 2 else target):
                raise ValueError(path)


def chain(p, persistence, n):
    law = {(): F(1)}
    for _ in range(n):
        new = {}
        for word, mass in law.items():
            prob = p if not word else p + persistence * (word[-1] - p)
            new[word + (1,)] = mass * prob
            new[word + (0,)] = mass * (1 - prob)
        law = new
    return law


def reported(incidents, channel):
    law, silent_fault = defaultdict(F), F()
    for x, px in incidents.items():
        for d, pd in channel.items():
            y = tuple(a * b for a, b in zip(x, d))
            law[y] += px * pd
            if x[-1] and not y[-1]:
                silent_fault += px * pd
    return law, silent_fault / sum(w for y, w in law.items() if not y[-1])


def silence():
    persistent, fresh = chain(F(1, 5), F(1, 2), 6), chain(F(4, 5), 0, 6)
    law, a = reported(persistent, fresh)
    swapped, b = reported(fresh, persistent)
    m = sum(w for y, w in law.items() if y[0])
    c1, c2 = [sum(w for y, w in law.items() if y[0] and y[i]) - m*m for i in (1, 2)]
    p = m*m / (m*m + c1*c1/c2)
    print("iid channel or iid incidents:", len(law), m, c1, c2, p, a, b)
    if (law != swapped or sum(law.values()) != 1 or len(law) != 64 or
            (p, m/p, c2/c1, a, b) != (F(1, 5), F(4, 5), F(1, 2), F(1, 21), F(16, 21))):
        raise ValueError("Role exchange failed")

    # Even if incidents must have memory in BOTH worlds, switching roles works
    # once the reporting channel itself is allowed to persist.
    other = chain(F(4, 5), F(1, 4), 6)
    law, a = reported(persistent, other)
    swapped, b = reported(other, persistent)
    print("both persistent, words and conditional risks:", len(law), a, b)
    if (law != swapped or sum(law.values()) != 1 or len(law) != 64
            or (a, b) != (F(1, 21), F(16, 21))):
        raise ValueError("Persistent role exchange failed")


if __name__ == "__main__":
    motor()
    inheritance()
    silence()
