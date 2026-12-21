"""Finite synthetic comparison. Each cell stores its output as part of its state.

State 0 is initial. Up to relabelling, the nonconstant output maps are
01, 001 and 011. Counts are for labelled tables, including unreachable rows.
The four-state example is a single construction outside the enumeration.
"""

from collections import deque
from itertools import product
from typing import NamedTuple

from contact import BITS, Board, encounter, fair_return, score

START = (Board(levels=(0, 0)),) * 2
OUTPUTS = ((0, 1), (0, 0, 1), (0, 1, 1))


class Rule(NamedTuple):
    output: tuple
    rows: tuple  # idle miss, idle hit, contact miss, contact hit

    def step(self, pair, job, wire):
        tray, _, hit = encounter(pair, job, wire)

        def update(board, route):
            states = tuple(self.rows[s][2 * (i == route) + hit]
                           for i, s in enumerate(board.levels))
            return Board(tuple(self.output[s] for s in states), states)

        return update(pair[0], job), update(pair[1], tray)

    def run(self, word, wire=0, start=START):
        pair = start
        for x in map(int, word):
            pair = self.step(pair, x, wire)
        return pair


def rules(output):
    choices = []
    for v in output:
        same = [i for i, u in enumerate(output) if u == v]
        choices.append(tuple(product(same, same, range(len(output)), same)))
    for rows in product(*choices):
        yield Rule(output, rows)


# State number = 2 * output + ready. Only a prepared miss flips and clears.
FOUR = Rule((0, 0, 1, 1), ((0, 0, 1, 1), (1, 1, 2, 1),
                           (2, 2, 3, 3), (3, 3, 0, 3)))


def swap_receiver(pair):
    """Relabel the two receiver slots, including their persistent states.

    Slots indexed by the sender's output make a fixed wire equivalent to
    wire 0. The blank pair is invariant. A wire change swaps these slots once.
    """
    a, b = pair
    return a, Board(b.table[::-1], b.levels[::-1])


class Paths(NamedTuple):
    first_hit: str | None
    fair_miss: tuple | None  # prefix, repeating word


def paths(rule, start):
    """Fixed wire in sender coordinates. Perfection persists under success.

    A fair infinite miss visits some imperfect state infinitely often.
    Between two visits we can include both jobs. Conversely such a closed
    walk can repeat forever. Check every reachable imperfect root.
    """
    todo = deque([start])
    prefixes = {start: ""}
    edges = {}
    first = None
    while todo:
        pair = todo.popleft()
        if score(pair) == 2:
            if first is None:
                first = prefixes[pair]
            continue
        edges[pair] = tuple(rule.step(pair, x, 0) for x in BITS)
        for x, child in enumerate(edges[pair]):
            if child not in prefixes:
                prefixes[child] = prefixes[pair] + str(x)
                todo.append(child)
    for root in edges:
        loop = fair_return(edges, root)
        if loop is not None:
            return Paths(first, (prefixes[root], loop))
    return Paths(first, None)


def survey(output):
    accepted = {}
    total = 0
    for rule in rules(output):
        total += 1
        pair = rule.run("010")
        if score(pair) == 2:
            # In every passing table A[0] and B[wire] now output 1 forever.
            # After the switch, job 0 visits 1 XOR (1 - wire) = wire, so
            # that same receiver slot still answers 1. We also check the graph.
            accepted[rule] = paths(rule, START), paths(rule, swap_receiver(pair))
    return total, accepted


if __name__ == "__main__":
    for labels in OUTPUTS:
        count, passed = survey(labels)
        fair = [r for r, (before, _) in passed.items() if before.fair_miss is None]
        after = [result for _, result in passed.values()]
        print(labels, "tables", count, "perfect at 010", len(passed),
              "of these, all fair from blank", len(fair),
              "after rewiring among all 010 passes, some continuation",
              sum(p.first_hit is not None for p in after),
              "all fair", sum(p.fair_miss is None for p in after))
        for rule in fair:
            print(" ", rule.rows)
    for w in BITS:
        learned = FOUR.run("010", w)
        recovered = FOUR.run("00110", 1 - w, learned)
        print("four states, wire", w, "010 then switch and 00110",
              tuple(b.table for b in learned), "->", tuple(b.table for b in recovered))
