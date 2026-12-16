"""Direct exploration and value enumeration for TIMING-TEST.zh.md."""

import argparse
from collections import Counter
import csv
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path


def supply(label, past):
    if label == "Queue":
        return "xy"[len(past.replace("-", "")):][:1]
    if label[0] == "R":
        if len(past) < 2:
            return "x"
        held = label[1] == "0" or past[0] == "-"
        used = label[2] == "0" or "x" in past
        return "y" if held and used else ""
    return {
        "": "x", "-": "x", "-x": "y",
        "x": "y" * int(label[0]), "x-": "y" * int(label[1]),
        "--": "y" * int(label[2]) + "x" * int(label[3]),
        "xy": "",
    }[past]


def explore(label, past=""):
    if len(past) == 3:
        yield past
        return
    offered = set(supply(label, past)).difference(past)
    for act in sorted(offered | {"-"}):
        yield from explore(label, past + act)


@lru_cache(maxsize=None)
def direct(plans, a, b, c):
    """Score the actually enumerated plans. No use of the derived inequality."""
    indices = [tuple("-xy".index(v) for v in p) for p in plans if p != "-xy"]
    for u in product(range(17), repeat=3):
        score = a * u[0] + b * u[1] + c * u[2]
        for i, j, k in indices:
            if a * u[i] + b * u[j] + c * u[k] >= score:
                break
        else:
            return u
    return None


def main(file):
    labels = ["".join(p) for p in product("01", repeat=4)]
    others = ["R00", "R01", "R10", "R11", "Queue"]
    data = {}
    with file.open(encoding="utf-8", newline="") as raw:
        for label, a, b, c, seq, bit in csv.reader(raw):
            key = (label, int(a), int(b), int(c))
            if key in data:
                raise AssertionError(("duplicate", key))
            data[key] = tuple(sorted(seq.split("/"))), int(bit)
    counts = Counter()
    rows = 0
    views = {}
    for label in labels + others:
        plans = tuple(sorted(explore(label)))
        if "-xy" not in plans:
            raise AssertionError(("missing target", label))
        for c, b, a in combinations(range(1, 9), 3):
            key = (label, a, b, c)
            fitted = direct(plans, a, b, c)
            hit = data.pop(key, None)
            if hit != (plans, int(fitted is not None)):
                raise AssertionError(("Lean vs direct", key, plans, fitted, hit))
            if label in labels:
                counts[a, b, c] += int(fitted is not None)
            elif (a, b, c) in {(3, 2, 1), (4, 2, 1), (5, 2, 1)}:
                views[label, a] = int(fitted is not None)
            if ("xy-" in plans and "--y" not in plans and a * c > b * b):
                u = (b, 0, a + b)
                values = {"-": u[0], "x": u[1], "y": u[2]}
                scores = {plan: sum(t * values[z] for t, z in zip((a, b, c), plan))
                          for plan in plans}
                if any(v >= scores["-xy"] for plan, v in scores.items() if plan != "-xy"):
                    raise AssertionError(("predicted witness", key, u, scores))
            rows += 1
    if data:
        raise AssertionError(("unexpected", next(iter(data))))
    print("ordinary sheets", len(labels), "other programs", len(others),
          "weight triples", len(counts), "checks", rows)
    print("histogram over triples: compatible layouts -> #triples", dict(Counter(counts.values())))
    for a, n in ((3, 6), (4, 6), (5, 10)):
        print(a, 2, 1, counts[a, 2, 1], [views[key, a] for key in others])
        if counts[a, 2, 1] != n:
            raise AssertionError(("prediction", a, counts[a, 2, 1], n))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    main(parser.parse_args().lean)
