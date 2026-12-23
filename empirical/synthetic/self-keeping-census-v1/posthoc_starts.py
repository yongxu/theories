"""Afterwards, outside the protocol: with food everywhere, how few parts start a body of its own outline?

The census asked whether the whole line ends as that body. Here a body also counts when it has parted from
the rest and goes on by itself, whatever else is left behind it. Written with sets of places; no code is
shared with census.py. Run: python3 -B posthoc_starts.py
"""
import json
from itertools import combinations
from pathlib import Path

WIDEST, FROM, TO = 8, 80, 120


def step(parts, holes, needs, reach):
    new = set()
    for x in {p + d for p in parts for d in (-1, 0, 1)}:
        have = (x - 1 in parts) + 2 * (x in parts) + 4 * (x + 1 in parts) + 8 * (x not in holes)
        if any(have & n == n for n in needs):
            new.add(x)
    return new, {p - d for p in parts for d in reach}


def pieces(parts, holes):
    """Cut where at least two neighbouring places are background, as the census does."""
    used, groups = sorted(parts | holes), []
    for x in used:
        if groups and x - groups[-1][-1] <= 2:
            groups[-1].append(x)
        else:
            groups.append([x])
    return [tuple(frozenset(x - g[0] for x in g if x in row) for row in (parts, holes)) for g in groups]


def starts(world, seed):
    """From step FROM to step TO, is there at each step a separate piece of the world's own shape?"""
    own = {tuple(frozenset(i for i in range(n.bit_length()) if n >> i & 1) for n in phase)
           for pattern in world["patterns"] for phase in pattern["phases"]}
    parts, holes = set(seed), set()
    for t in range(TO + 1):
        if not parts or t >= FROM and not any(p in own for p in pieces(parts, holes)):
            return False
        parts, holes = step(parts, holes, world["needs"], world["reach"])
    return True


def fewest(world):
    for size in range(1, WIDEST + 1):
        for rest in combinations(range(1, WIDEST), size - 1):
            if starts(world, (0,) + rest):
                return (0,) + rest
    return None


if __name__ == "__main__":
    found = json.loads((Path(__file__).parent / "RESULTS.json").read_text())["worlds_with_own_outline"]
    for world in found:
        if world["refill"] == 1:
            print(world["index"], "census:", [p["smallest_start"] for p in world["patterns"]],
                  "parts that start it:", fewest(world))
