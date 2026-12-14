"""Finite cross-checks by exhaustive response tables and reachable moves.

These are deterministic mathematical examples, with no empirical inputs.
Run as python3 -B check_cases.py. The checks also work in optimized mode.
"""
from itertools import product


def check(test, detail):
    if not test:
        raise AssertionError(detail)


def tables(keys):
    """All Boolean policies on one person's indistinguishable cases."""
    groups = {}
    for j, key in enumerate(keys):
        groups[key] = groups.get(key, 0) | 1 << j
    answers = {0}
    for group in groups.values():
        answers |= {a | group for a in answers}
    return answers


def policies(readings):
    a, b = map(tables, readings)
    return {x | y for x in a for y in b}, {x & y for x in a for y in b}


def families(n):
    cases = range(1 << n)
    for code in range(1, 1 << len(cases), 2):
        ok = {r for r in cases if code >> r & 1}
        if all((p & r) in ok for r in ok for p in cases):
            yield ok


def extremes():
    cases = range(8)
    checks = 0
    for views in product(cases, repeat=2):
        one, all_ = policies([[r & v for r in cases] for v in views])
        for ok in families(3):
            bad = set(cases) - ok
            issue = sum(1 << r for r in bad)
            conflicts = {r for r in bad if not any(q != r and q & r == q for q in bad)}
            missing = {7 ^ r for r in ok if not any(q != r and q & r == r for q in ok)}
            for masks, possible in ((conflicts, one), (missing, all_)):
                predicted = all(any(p & v == p for v in views) for p in masks)
                check((issue in possible) == predicted, (views, ok, masks))
            checks += 1
    return checks


def uncertainty():
    cases = range(4)
    checks = 0
    for a, b, c, d in product(cases, repeat=4):
        visibility = [(a, b), (c, d)]
        rows = list(product(visibility, cases))
        one, all_ = policies([[r & v[i] for v, r in rows] for i in range(2)])
        _, cert = policies([[(v[i], r & v[i]) for v, r in rows] for i in range(2)])
        for ok in families(2):
            goal = sum(1 << j for j, (_, r) in enumerate(rows) if r not in ok)
            alarm = all(any(r & view not in ok for view in v) for v, r in rows if r not in ok)
            signed = all(any((r | (3 ^ view)) in ok for view in v) for v in visibility for r in ok)
            raw = all(any(all((m | (3 ^ u[i])) in ok for u in visibility if m & u[i] == m)
                          for i, m in enumerate([r & a for a in v]))
                      for v in visibility for r in ok)
            check((goal in one, goal in all_, goal in cert) == (alarm, raw, signed),
                  (visibility, ok))
            checks += 1
    return checks


def names(n):
    """One channel is an arbitrary AND of local response tables."""
    cases = range(1 << (n + 1))
    issue = sum(1 << r for r in cases if r & 1 and r >> 1)
    possible = {(1 << len(cases)) - 1}
    for i in range(n + 1):
        local = tables([r & (1 << i) for r in cases])
        possible = {x & y for x in possible for y in local}
    clean = [p for p in possible if p & ~issue == 0]
    reached = {0}
    for k in range(1, n + 1):
        reached = {x | y for x in reached for y in clean}
        check((issue in reached) == (k == n), (n, k))


def inbox(words, senders):
    received = set()
    for word in words:
        if word == "expire":
            received = None
        elif word == "restart":
            received = set()
        elif received is not None and word in senders:
            received.add(word)
    return received


def before_close(words, senders, k):
    received = set()
    for word in words:
        if word == "expire":
            break
        if word == "restart":
            received.clear()
        elif word in senders and word in {1, 3}:
            received.add(word)
        if len(received) >= k:
            return True
    return False


def windows():
    checks = 0
    for length in range(5):
        for slots in product([1, 2, 3, "expire", "restart"], repeat=length):
            for senders in (set(), {1}, {3}, {1, 3}):
                sent = [w for w in slots if not isinstance(w, int) or w in senders]
                for k in (1, 2):
                    def enough(ids):
                        return ids is not None and len(ids & {1, 3}) >= k
                    actual = any(enough(inbox(sent[:j], {1, 2, 3})) for j in range(len(sent) + 1))
                    predicted = any(enough(inbox(slots[:j], senders)) for j in range(length + 1))
                    check(actual == predicted, (slots, k, senders))
                    cutoff = slots.index("expire") if "expire" in slots else len(slots)
                    expected = any(enough(inbox(slots[:j], senders)) for j in range(cutoff + 1))
                    check(expected == before_close(sent, {1, 3}, k), ("first expiry", slots, k))
                    checks += 1
    check(inbox([1, 3, "expire"], {1, 3}) is None, "expired")
    check(not before_close(["expire", "restart", 1, 3], {1, 3}, 2), "cannot restore")
    return checks


def move(t, append):
    if append:
        for i in range(4):
            yield tuple(x + (j == i) for j, x in enumerate(t))
    else:
        for sign in (1, -1):
            q = tuple(x + sign * y for x, y in zip(t, (1, -1, -1, 1)))
            if min(q) >= 0:
                yield q


def first_turn(n, bias, append):
    # Each reachable table stores the actual four joint multiplicities.
    seen = set()
    level = {(1, 2*n+1, 2*n+1, 1)}
    depth = 0
    while level and depth < 16:
        for left, right, _, _ in level:
            if left and right and bias + left > right and bias + right < left:
                return depth
        seen.update(level)
        level = {q for t in level for q in move(t, append)} - seen
        depth += 1
    raise AssertionError((n, bias, append))


def handoff():
    arrivals = []
    for meetings in ([(1, 2), (2, 3)], [(2, 3), (1, 2)]):
        keys = [{1: r & 1, 2: 0, 3: r & 2} for r in range(4)]
        for t in range(3):
            if 8 in tables([k[3] for k in keys]):
                arrivals.append(t)
                break
            if t < 2:
                i, j = meetings[t]
                for k in keys:
                    k[i] = k[j] = k[i] | k[j]
        else:
            arrivals.append(None)
    check(arrivals == [2, None], arrivals)
    checks = 0
    for n in range(1, 4):
        for bias in range(1-2*n, 2*n):
            for append in (False, True):
                needed = 2*n + abs(bias) + 1 if append else n + 1 + abs(bias)//2
                check(first_turn(n, bias, append) == needed, (n, bias, append))
                checks += 1
    return checks


def tilt(u, v):
    gain = -sum(i * j for i, j in zip(u, v))
    return tuple(j + gain * i for i, j in zip(u, v))


def first_quorum(slots, ballots):
    seen = set()
    for j, slot in enumerate(slots, 1):
        if slot == "expire":
            break
        if slot == "restart":
            seen.clear()
        if slot in ballots:
            seen.add(slot)
        if {1, 3} <= seen:
            return j
    return None


def joined():
    """Run the same decision rule, then check the action at both placements."""
    a, m, b = (1, 0), (-1, 1), (0, -1)
    after = tilt(m, b)
    histories = {"once": after, "reverse": b, "none": b, "twice": tilt(m, after)}
    trials = 0
    for name, end in histories.items():
        strength = -sum(x * y for x, y in zip(a, end))
        for append, due in product([False, True], range(10)):
            success = True
            for schedule, request, offset in product(
                ([1, 1, 3, "expire"], [3, 1, "expire"]), range(4), (-3, 0, 5)
            ):
                tip = offset + ((request >> 1) & 1) * strength
                senders = ({1} if request & 1 else set()) | ({3} if tip != offset else set())
                poll = first_quorum(schedule, senders)
                # Begin with one against three. Reverse two old pairs or add four.
                memory = (1, 3, 3, 1)
                if poll is not None:
                    changed = (5, 3, 3, 1) if append else (3, 1, 1, 3)
                    instructions = 4 if append else 2
                    if 1 + poll + instructions <= due:
                        memory = changed
                for left in (True, False):
                    l, r = memory[:2] if left else memory[1::-1]
                    releases = (l + 1 > r) == left
                    success &= l + 1 != r and releases == (request == 3)
                    trials += 1
            check(success == (name == "once" and due >= (8 if append else 6)),
                  (name, due, append))
    return trials


if __name__ == "__main__":
    print("Families and view pairs:", extremes())
    print("Families and two hidden delivery patterns:", uncertainty())
    for size in (1, 2, 3, 4):
        names(size)
    print("Minimum simultaneous names checked for 1 to 4 spokes")
    print("Notice schedules, sender sets and thresholds:", windows())
    print("Two contact orders and concrete reaction costs:", handoff())
    print("Joint decision and terminal actions:", joined())
