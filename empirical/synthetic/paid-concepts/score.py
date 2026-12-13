"""Score the frozen paired study using the released ledgers alone (no simulator)."""
from __future__ import annotations

import argparse
import csv
import itertools
import json
import math
from collections import Counter
from pathlib import Path

SEEDS = tuple(range(1261301, 1261325))
CASES = ("stable", "turn", "cubic")
RULES = ("copy", "reset", "zero", "mute", "review")
KEYS = list(itertools.product(SEEDS, CASES, RULES))


def check(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    rows = {}
    with path.open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            k = (int(r.pop("seed")), r.pop("case"), r.pop("rule"))
            check(None not in r and None not in r.values() and k not in rows, k)
            rows[k] = r
    check(list(rows) == KEYS, f"missing, unexpected or unordered trial in {path.name}")
    return rows


def forward(tape, fee, stock=26):
    balance, paid = 3200000, 0
    for t, (floor, flow, inspect) in enumerate(tape):
        if t in (30, 60):
            if stock < 13 or balance < fee:
                return (t, paid, balance, "material" if stock < 13 else "fee")
            balance -= fee
            stock -= 13
            paid += 1
        if inspect and balance < 36000:
            return t, paid, balance, "check"
        balance -= inspect * 36000
        if balance < floor:
            return t, paid, balance, "floor"
        balance += flow
        balance = 0 if balance < 0 else min(3300000, balance)
    return len(tape), paid, balance, "complete"


def check_row(key, r, tape):
    seed, case, rule = key
    n, paid, left = map(int, (r["updates"], r["built"], r["left"]))
    check(forward(tape, 720000) == (n, paid, left, r["stop"]), (key, "execution"))
    limited = forward(tape, 720000, 25)
    check(limited[0] == int(r["stock25_updates"]) < 61, (key, "material"))
    if rule == "reset":
        check(forward(tape, 0)[0] == int(r["free_reset_updates"]), (key, "free"))
    else:
        check(r["free_reset_updates"] == "-", key)
    for end in (61, 90):
        fee = int(r[f"fee{end}"])
        check(-1 <= fee <= 3300000 and (fee >= 720000) == (n >= end), key)
        if fee >= 0:
            check(forward(tape[:end], fee)[0] == end, (key, end))
        check(forward(tape[:end], fee+1)[0] < end, (key, end))
    check(int(r["fee61"]) >= int(r["fee90"]), key)

    # Reconstruct the availability of the only slot through all paid generations.
    births = [] if r["births"] == "-" else list(map(int, r["births"].split(",")))
    check(births == sorted(set(births)) and all(0 <= t < n for t in births), key)
    gains = {} if r["review_gain"] == "-" else {
        int(t): float(g) for t,g in (v.split("=") for v in r["review_gain"].split(","))}
    check(all(math.isfinite(g) for g in gains.values()) and
          len(gains) == r["review_gain"].count("="), key)
    check(len(r["received"]) == paid+1 and r["received"][0] == "0", key)
    pair = False
    expected_checks = []
    for gen, digit in enumerate(r["received"]):
        t = 30 * gen
        pair = pair and rule != "reset"
        check(digit == str(int(pair)), (key, t, "packet"))
        inspect = pair and rule == "review"
        check(bool(tape[t][2]) == inspect, (key, t, "charge"))
        if inspect and t < n:
            expected_checks.append(t)
            pair = gains[t] > 0.18
        fresh = [b for b in births if t <= b < t+30]
        if fresh:
            check(len(fresh) == 1 and not pair and not (fresh[0] == t and inspect), key)
            pair = True
    check(expected_checks == list(gains), key)
    needed = 30 in gains and any(30 < b < 60 for b in births)
    check((r["plane_overlap"] != "-") == needed, key)
    if needed:
        check(0 <= float(r["plane_overlap"]) <= 2.000001, key)


def audit(home):
    rows = read(home / "runs.tsv")
    cells = read(home / "charges.tsv")
    shared = {}
    for k, r in rows.items():
        seed, case, rule = k
        check(list(cells[k]) == [str(t) for t in range(90)], k)
        tape = [tuple(map(int, x.split(","))) for x in cells[k].values()]
        for t, (floor, _, inspect) in enumerate(tape):
            check(floor > 0 and inspect in (0,1), k)
            check(not inspect or (t in (30,60) and rule == "review"), k)
        check_row(k, r, tape)
        early = (tape[:30], [int(b) for b in r["births"].split(",")
                            if b != "-" and int(b) < 30])
        check(early == shared.setdefault(seed, early), (k, "prefix"))
    return rows


def reaches(rows, envs, rule, end=61, field="updates"):
    return {s for s in SEEDS if all(int(rows[s, env, rule][field]) >= end for env in envs)}


def score(rows):
    def paired(cases, a, b):
        x, y = (reaches(rows, cases, r) for r in (a,b))
        return {"rules": [a,b], "only_first": sorted(x-y), "only_second": sorted(y-x),
                "both": len(x & y), "neither": len(SEEDS)-len(x | y)}
    def counts(cases, end):
        return {rule:len(reaches(rows, cases, rule, end)) for rule in RULES}
    paid = {c:counts([c], 61) for c in CASES}
    both = counts(["stable","turn"], 61)
    witnesses = []
    for s in sorted(reaches(rows, ["turn"], "review") - reaches(rows, ["turn"], "copy")):
        r = rows[s,"turn","review"]
        if r["received"] != "011" or r["plane_overlap"] == "-":
            continue
        if (float(r["review_gain"].split(",")[0].split("=")[1]) <= 0.18
                and any(30 < int(t) < 60 for t in r["births"].split(","))
                and float(r["plane_overlap"]) < 1.99):
            witnesses.append(s)
    tests = {
        "P1":paid["stable"]["copy"] > paid["stable"]["reset"],
        "P2":paid["turn"]["reset"] > paid["turn"]["copy"],
        "P3":both["review"] > max(both[r] for r in ("copy","reset","zero")),
        "P4":bool(witnesses),
    }
    return {
        "seeds":len(SEEDS), "trials":len(rows), "P4_seeds":witnesses, "tests":tests,
        "result":"passed" if all(tests.values()) else "mixed" if any(tests.values()) else "failed",
        "main61":paid, "full90":{c:counts([c], 90) for c in CASES},
        "stable_and_turn61":both,
        "paired61":{"P1":paired(["stable"], "copy", "reset"),
                    "P2":paired(["turn"], "reset", "copy"),
                    "P3":[paired(["stable","turn"], "review", r)
                          for r in ("copy","reset","zero")]},
        "stock25_total61":sum(int(r["stock25_updates"]) >= 61 for r in rows.values()),
        "free_reset61":{c:len(reaches(rows, [c], "reset", 61, "free_reset_updates"))
                        for c in CASES},
        "stops":dict(Counter(r["stop"] for r in rows.values())),
        "even_free_fails":{str(n):{c:{r:sum(int(rows[s,c,r][f"fee{n}"]) < 0
                                                for s in SEEDS) for r in RULES}
                                  for c in CASES} for n in (61,90)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("home", type=Path)
    args = parser.parse_args()
    print(json.dumps(score(audit(args.home)), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
