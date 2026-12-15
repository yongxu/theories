"""Compare ReplayRefusals with independent forward enumeration (REFUSAL-TEST)."""

import argparse
import csv
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

MENUS = ((), (0,), (1,), (0, 1), (1, 0), (0, 0), (1, 0, 1))
WAIT = 2
PRICE = (
    (([0], [0]),) * 3,
    (([0, 1], [0, 1]),) * 3,
    (([1, 2], [1, 2]), ([0], [0]), ([1, 2], [1, 2])),
    (([2], [2]), ([0], [0]), ([2], [2])),
    (([1], [0]), ([0], [2]), ([2], [1])),
    (([0, 1], [1, 2]), ([1], [0, 1, 2]), ([2], [0, 1])),
)
VALUES = tuple(product(range(7), repeat=2))


def code(items):
    return "".join(map(str, items))


def histories(sheet):
    for actions in product(range(3), repeat=3):
        left = {0, 1}
        observed = []
        for i, act in zip(sheet, actions):
            menu = tuple(x for x in MENUS[i] if x in left)
            if act != WAIT:
                if act not in menu:
                    break
                left.remove(act)
            observed.append(menu)
        else:
            yield actions, tuple(observed)


@lru_cache(maxsize=None)
def possible(case, i, menu, observed):
    """Return the set of fixed valuations compatible with this one observation."""
    allowed = set()
    for values in VALUES:
        for charge in product(*PRICE[case][i]):
            best, winner = 0, WAIT
            for x in menu:
                net = values[x] - charge[x]
                if net > best:
                    best, winner = net, x
            if observed == winner:
                allowed.add(values)
                break
    return allowed


def unique_plans(paths):
    unique = set()
    for x, y in product(range(17), repeat=2):
        pay = (x, y, 1)
        best, winner = -1, None
        for a in paths:
            result = 3 * pay[a[0]] + 2 * pay[a[1]] + pay[a[2]]
            if result > best:
                best, winner = result, a
            elif result == best:
                winner = None
        if winner is not None:
            unique.add(winner)
    return unique


RANKS = tuple(c for c in product(range(3), repeat=3) if set(c) == set(range(max(c) + 1)))
if len(RANKS) != 13:
    raise AssertionError(RANKS)


@lru_cache(maxsize=None)
def constant_prices(steps, menu, observed, posted):
    """Value numerators producing an observation at a single posted charge."""
    bound = {1: 6, 2: 12, 4: 18}[steps]
    winners = set()
    for u in product(range(bound + 1), repeat=2):
        best = steps * posted
        winner = WAIT
        for x in menu:
            if u[x] > best:
                best, winner = u[x], x
        if winner == observed:
            winners.add(u)
    return winners


def compatible(actions, observed, prices, steps):
    # Cost selection is common within a day, and independent between days.
    values = [set.union(*(constant_prices(steps, menu, x, c) for c in charges))
              for x, menu, charges in zip(actions, observed, prices)]
    return bool(set.intersection(*values))


def chain_allows(actions, observed, rank):
    for i, a in enumerate(actions):
        if a != WAIT:
            continue
        connected = set(observed[i])
        for j, x in enumerate(actions):
            if x in connected:
                if rank[j] >= rank[i]:
                    return False
                connected.update(observed[j])
    return True


def scale_checks(key, actions, observed, triple, grid, totals):
    # The paired schedules share a posted price across the first and last day.
    width_bits, rank_bits, integers, halves = grid
    for steps, lean in ((1, integers), (2, halves)):
        group = totals[steps]
        p1 = compatible(actions, observed, ((1,), (0,), (1,)), steps)
        p2 = compatible(actions, observed, ((2,), (0,), (2,)), steps)
        separate = compatible(actions, observed, ((1, 2), (0,), (1, 2)), steps)
        common = compatible(actions, observed, ((0, 1),) * 3, steps)
        python_bits = code(map(int, (p1, p2, p1 or p2, separate, common)))
        if python_bits != lean:
            raise AssertionError(("posted prices", key, steps, python_bits, lean))
        for j, bit in enumerate((p1, p2, p1 or p2, separate, common,
                                 triple and (p1 or p2), triple and separate)):
            group[j] += bit
        if steps == 2 and not common:
            raise AssertionError(("binary charge with halves", key))
    width = next(k for k in range(3)
                 if compatible(actions, observed, (tuple(range(k + 1)),) * 3, 1))
    good = []
    for prices in RANKS:
        feasible = compatible(actions, observed, tuple((x,) for x in prices), 4)
        if feasible != chain_allows(actions, observed, prices):
            raise AssertionError(("chain vs fixed prices", key, prices, feasible))
        good.append(int(feasible))
    python = str(width), code(good)
    if (width_bits, rank_bits) != python:
        raise AssertionError(("width, ordinal vs Lean", key, grid, python))


def audit(file):
    result = {}
    with file.open(newline="", encoding="utf-8") as raw:
        for sheet, actions, menus, bits, width, ranks, integers, halves in csv.reader(raw):
            key = (sheet, actions)
            if key in result:
                raise AssertionError(("duplicate Lean row", key))
            result[key] = menus, bits, width, ranks, integers, halves
    totals = {1: [0] * 7, 2: [0] * 7}
    count = plans = triples = rescued = 0
    accepted = [0] * len(PRICE)
    for sheet in product(range(len(MENUS)), repeat=3):
        records = dict(histories(sheet))
        best = unique_plans(records)
        for actions, observed in records.items():
            key = (code(sheet), code(actions))
            menus = "/".join(map(code, observed))
            triple = False
            ok = []
            for case in range(len(PRICE)):
                rules = [possible(case, i, observed[i], a) for i, a in enumerate(actions)]
                ok.append(bool(set.intersection(*rules)))
                accepted[case] += ok[-1]
                if case == 3 and not ok[-1] and all(a & b for a, b in combinations(rules, 2)):
                    triple = True
                    triples += 1
                    rescued += ok[2]
            row = menus, code(map(int, ok))
            got = result.pop(key, None)
            if got is None or row != got[:2]:
                raise AssertionError(("forward vs Lean", key, row, got))
            scale_checks(key, actions, observed, triple, got[2:], totals)
            later = any(a == WAIT and set(m).intersection(actions[i + 1:])
                        for i, (m, a) in enumerate(zip(observed, actions)))
            if (actions in best) != (not later) or ok[0] != (not later):
                raise AssertionError(("delay, unique full plan, present choice",
                                      key, menus, later, actions in best, ok[0]))
            plans += actions in best
            count += 1
    if result:
        raise AssertionError(("unexpected row", next(iter(result.items()))))
    print("sheets", len(MENUS) ** 3, "logs", count, "decisions", count * len(PRICE))
    print("compatible in the six settings", accepted)
    print("all pairs feasible but not triple", triples, "rescued by independent bounds", rescued)
    print("unique optimum for some fixed scores with weights 3,2,1", plans)
    print("rank orders", len(RANKS), "ordinal comparisons", count * len(RANKS))
    print("posted prices: p1, p2, union, separate, common 0/1, triples shared, triples separate")
    for steps, group in totals.items():
        print("steps per unit", steps, group)
    if totals[1][4] == count or totals[1][-2:] != [0, 18] or totals[2][-2:] != [0, 39]:
        raise AssertionError(("review predictions", totals))
    if not triples or not rescued:
        raise AssertionError("the pairwise vs joint prediction did not hold")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", required=True, type=Path)
    audit(cli.parse_args().lean)
