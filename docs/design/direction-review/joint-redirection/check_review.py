"""Deterministic mathematical examples. No observed data.

Find the joint loss from the three-event graph. Check each reachable
state of the two local implementations for arbitrary meeting order.
Search for a first call even with unlimited information AFTER it.
"""
from itertools import combinations, product

from check_attempts import attempt, check
from check_later import play, possible, respond, same_tree
from check_partners import partner, r
from check_records import POWERS, routes

BITS = (False, True)


def lost(x, b):
    # A step adds just one event. The full triple is not a state.
    def future(s):
        todo = [s]
        seen = set()
        while todo:
            u = todo.pop()
            seen.add(u)
            for a in (1, 2, 4):
                v = u | a
                if v != 7 and v not in seen:
                    todo.append(v)
        return seen

    request = (2 if x else 0) | (4 if b else 0)
    return any(t & request == request for t in future(0)) and not any(
        t & request == request for t in future(1))


def middle():
    rows = tuple(product(BITS, repeat=2))
    signatures = [tuple(o == lost(x, b) for b in BITS) for o, x in rows]
    check(len(set(signatures)) == 4, signatures)
    totals = []
    for k in (1, 2, 3, 4):
        usable = 0
        for code in product(range(k), repeat=4):
            seen = {}
            if all(seen.setdefault(symbol, row) == row
                   for symbol, row in zip(code, signatures)):
                usable += 1
        totals.append(usable)
    check(totals == [0, 0, 0, 24], totals)
    return totals


def relay(s, front):
    a, (x, o), (ready, z) = s
    if front:
        return a, (x, a), (ready, z)
    if ready or o is None:
        return s
    return a, (x, o), (True, o == (x and z))


def tentative(s, front):
    a, (x, flag), z = s
    if front:
        if x:
            return True, (True, flag or not a), z
        return a, (False, not a), z
    if x:
        return a, (True, False), flag != z
    return a, (False, flag), flag


def closure():
    distinct = [set() for _ in range(6)]
    total = early_errors = 0
    for o, x, b in product(BITS, repeat=3):
        need = o == lost(x, b)
        todo = [((o, (x, None), (False, b)), (o, (x, False), b), False, False)]
        seen = set()
        while todo:
            item = todo.pop()
            if item in seen:
                continue
            seen.add(item)
            s, t, shared, arrived = item
            for obs, value in zip(distinct, s+t):
                obs.add(value)
            ready, answer = s[2]
            check(ready == arrived, (item, o, x, b))
            if arrived:
                check(answer == t[2] == need, (item, o, x, b))
            elif t[2] != need:
                early_errors += 1
            for front in BITS:
                todo.append((relay(s, front), tentative(t, front),
                             shared or front, arrived or (shared and not front)))
        total += len(seen)
    sizes = tuple(map(len, distinct))
    check(sizes == (2, 6, 4, 2, 4, 2) and early_errors, (sizes, early_errors))
    return total, sizes, early_errors


def close(s, goal):
    return possible((s,), ((goal, None),), 1, True)


def starts(i, j):
    before, rows = routes(i, j)
    plain = before[i] | before[j]
    marked = plain | {partner(i+j)}
    # Calls with an input outside the union cannot fire in either case.
    check(not close(marked, before[i]) and not close(marked, before[j]), (i, j))
    spare = partner(i), r(j)
    check(attempt(plain, *spare) == (marked, True), spare)
    check(attempt(marked, *spare) == (plain, True), spare)
    for keep, other in ((i, j), (j, i)):
        possible_calls = {c for c in product(marked, repeat=2)
                          if close(attempt(marked, *c)[0], before[keep])
                          and close(attempt(plain, *c)[0], before[other])}
        check(possible_calls == {(r(keep), partner(i+j))}, (keep, possible_calls))
    # Different calls for the two conventions. For each answer bit and
    # budget, the planner gets no access to the stock except its own hits.
    groups = {}
    count = 0
    for (s, _, name, earlier), x, b, reverse, extra in product(rows, BITS, BITS, BITS, BITS):
        v = (POWERS[name] == j) == (lost(x, b) != reverse)
        keep = i if v != extra else j
        target = earlier if lost(x, b) != reverse else i+j-earlier
        prefix = [spare] if extra else []
        u = play(s, prefix, before[target])
        calls = respond(POWERS, keep, i+j-keep, u, True)
        check(len(calls) == 2 and play(u, calls, before[target]) == before[target],
              (i, j, s, x, b, reverse, extra, calls))
        groups.setdefault((extra, v), []).append((u, calls))
        count += 1
    for group in groups.values():
        same_tree(*zip(*group))
    return count


if __name__ == "__main__":
    print("Valid middle encodings for alphabets 1 to 4:", middle())
    print("Reachable joint checks, local sizes and wrong provisional states:", closure())
    print("Two conventions and two time budgets:",
          sum(starts(i, j) for i, j in combinations(POWERS, 2)))
