"""Independent finite replay with the original integer and four-site laws."""
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
ex = runpy.run_path(str(here / "examples.py"))
raw = runpy.run_path(str(here.parent / "joint-redirection/check_raw.py"))
base = ex["base"]
check, attempt, compose, A = (base[k] for k in ("check", "attempt", "compose", "A"))
powers, states, run = ex["powers"], ex["states"], ex["run"]
departed = [s - {A} for s in states]


def trees(group, k):
    """All two-step outcomes, with one representative of a universal miss.

    If a call is live anywhere, both inputs occur there. If nowhere, its
    hit branch is unreachable. The empty log also allows stopping early.
    """
    yield [(i, s, (), frozenset()) for i, s in group]
    if not group or k == 0:
        return
    candidates = {(u, v) for _, s in group for u, v in permutations(s, 2)
                  if compose(u, v) != compose(v, u)}
    for u, v in candidates | {(A, A)}:
        split = [[], []]
        for i, s in group:
            t, hit = attempt(s, u, v)
            split[hit].append((i, t))
        for no, yes in product(*(trees(side, k-1) for side in split)):
            yield [(i, t, (hit,) + log, delta ^ ({compose(u, v)} if hit else set()))
                   for hit, branch in enumerate((no, yes)) for i, t, log, delta in branch]


def coverage(start, target, k):
    outcomes, count = set(), 0
    for branch in trees(list(enumerate(start)), k):
        count += 1
        logs = [log for _, _, log, _ in branch]
        wins = set()
        for i, final, log, delta in branch:
            check(start[i] ^ delta == final, branch)
            if final == target[i]:
                wins.add(i)
                check(delta == {A} and logs.count(log) == 1, branch)
        check(len(wins) <= k, branch)
        if len(wins) == 2:
            check(len(set(logs)) == 3, branch)
        outcomes.add(frozenset(wins))
    check(len(outcomes) == [1, 4, 7][k], outcomes)
    return count


def handoff():
    # Site order U, B, C, D. U is distinct from the operation A.
    vectors = ((1,), (-1,), (-1,), (1,))
    routes = (((0, 1), (0, 2), (0, 3)), ((0, 1), (2, 0), (2, 3)))
    moves = [raw["path"](vectors, r, live=True)[0] for r in routes]
    observed = [{}, {}, {}]
    trials = 0
    supports = [ys for size in range(1, 6) for ys in combinations(range(-2, 3), size)]
    noisy = 0
    for p, q in permutations(range(3), 2):
        pair = (p, q)
        by_route = [{}, {}]
        shifts = {(route, ys): {} for route in range(2) for ys in supports}
        for i, state in enumerate(states):
            current, log = state, []
            for j in pair:
                n = powers[j]
                current, hit = attempt(current, (n, 1), (-n, -1))
                log.append(int(hit))
            check(log == [int(i == j) for j in pair], (i, pair, log))
            if i not in pair:
                # With imperfect retention both misses can occur.
                check(current == state and run(current, [i]) == departed[i], (i, pair))
                continue
            check(current == departed[i], (i, pair))
            for groups, msg in zip(observed, ((), pair, (pair, tuple(log)))):
                groups.setdefault(msg, set()).add(i)
            for n, route in product(range(-3, 4), (0, 1)):
                traces = raw["play"]((n, -n, -n, n), moves[route], 1, log[0])
                z = traces[3][-1]
                check(traces[2 if route == 0 else 0][-2] == log[0], traces)
                check(z == (0 if route else -log[0]), traces)
                by_route[route].setdefault(z, set()).add(i)
                trials += 1
                # D is unchanged until the last contact. Add y just before it.
                sender, receiver, g = moves[route][-1]
                check(receiver == 3 and sender != 3, moves)
                for ys in supports:
                    for y in ys:
                        out = traces[3][-2] + y + g*traces[sender][-2]
                        shifts[route, ys].setdefault(out, set()).add(i)
                        noisy += 1
        for (route, ys), reports in shifts.items():
            collision = route or any(y+1 in ys for y in ys)
            check(max(map(len, reports.values())) == (2 if collision else 1), (ys, reports))
        check(by_route == [{-1: {p}, 0: {q}}, {0: {p, q}}], by_route)
        for groups in by_route:
            for choices in groups.values():
                for i in choices:
                    check(run(departed[i], choices) == states[i], choices)
    check([max(map(len, g.values())) for g in observed] == [3, 2, 1], observed)
    for i, t in enumerate(departed):
        check(run(t, range(3)) == states[i], t)
    print("OK: 3/2/1 handoff widths and", trials, "deliveries to the same receiver")
    print("OK:", noisy, "deliveries with", len(supports), "possible sets of second inputs")


if __name__ == "__main__":
    for start, target in ((states, departed), (departed, states)):
        print("Tree representatives at depths 0, 1, 2:",
              [coverage(start, target, k) for k in range(3)])
    handoff()
