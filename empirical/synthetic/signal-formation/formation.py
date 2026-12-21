"""Exhaustive two-tray model. Only the auditor tests both jobs at once."""

from collections import deque
from dataclasses import dataclass
from itertools import product

BITS = (0, 1)


@dataclass(frozen=True)
class Worker:
    table: tuple = (0, 0)
    ready: bool = True

    def after(self, seen, success):
        if success or not self.ready:
            return Worker(self.table)
        changed = list(self.table)
        changed[seen] ^= 1
        return Worker(tuple(changed), False)


def blank():
    return [(Worker(ready=a), Worker(ready=b))
            for a, b in product((False, True), repeat=2)]


def meet(pair, job, swap=False, constant=None):
    sender, receiver = pair
    tray = sender.table[job]
    seen = tray if constant is None else constant
    tool = receiver.table[seen]
    return seen, tool, tool == (job ^ swap)


def step(pair, job, swap=False, constant=None, fixed=None):
    sender, receiver = pair
    seen, _, success = meet(pair, job, swap, constant)
    return (sender if fixed == "sender" else sender.after(job, success),
            receiver if fixed == "receiver" else receiver.after(seen, success))


def score(pair, swap=False, constant=None):
    return sum(meet(pair, x, swap, constant)[2] for x in BITS)


def explore(start, swap=False, constant=None, fixed=None):
    """All reachable states and all first perfect states, with shortest paths."""
    queue = deque([start])
    paths = {start: ""}
    first = {}
    while queue:
        pair = queue.popleft()
        for x in BITS:
            new = step(pair, x, swap, constant, fixed)
            path = paths[pair] + str(x)
            if new not in paths:
                paths[new] = path
                queue.append(new)
            # Perfection persists. Only an edge from a non-perfect pair can
            # be the first hit. All starting pairs in this study are imperfect.
            if score(pair, swap, constant) != 2 and score(new, swap, constant) == 2:
                first.setdefault(new, path)
    return paths, first


def describe(pair):
    return " ".join("".join(map(str, w.table)) + ("+" if w.ready else "-")
                    for w in pair)


if __name__ == "__main__":
    for start in blank():
        paths, first = explore(start)
        print(describe(start), "states", len(paths), "first hits", len(first))
        for pair, path in first.items():
            print(" ", path, "=>", describe(pair))
            for when, initial in (("now", pair), ("after success", step(pair, 0))):
                states, hits = explore(initial, swap=True)
                print("  ", when, "states", len(states),
                      "first hits", {describe(p): s for p, s in hits.items()})
            for side in ("sender", "receiver"):
                print("  fixed", side, "initially",
                      max(score(p) for p in explore(start, fixed=side)[0]))
            for seen in BITS:
                print("  same tray", seen, score(pair, constant=seen))
            assigned = Worker(pair[0].table), start[1]
            print("  preassigned",
                  {describe(p): s for p, s in explore(assigned, fixed="sender")[1].items()})
