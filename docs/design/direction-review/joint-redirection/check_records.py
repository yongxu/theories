"""Two actual initial trials, two orientations of the three calls,
then a choice under surviving observations. No access to K at decision
time except through the real effect of an attempted contact.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product

from check_attempts import A, attempt, check, compose, make
from check_later import deliver, play, possible, same_tree
from check_partners import across, partner, r


POWERS = (2, 4, 6)
SITES = range(3)
MASKS = tuple(product((True, False), repeat=3))


def partitions():
    # Restricted growth strings enumerate the partitions of four histories.
    for rest in product(range(4), repeat=3):
        p = (0, *rest)
        if all(p[k] <= 1 + max(p[:k]) for k in range(1, 4)):
            yield p


def routes(i, j):
    _, scenes = make(POWERS)
    before = {}
    for h in (i, j):
        s = scenes[POWERS.index(h)]
        t = s
        for index in (i, j):
            t, hit = attempt(t, r(index), partner(index))
            check(hit == (index == h), (i, j, h, index))
        check(t == s - {A}, (s, t))
        before[h] = t
    result = []
    for old, first in product((i, j), repeat=2):
        second = i+j-first
        calls = deliver(POWERS, first, second)
        name = POWERS.index(calls[0][1][0])
        check(POWERS[name] == second, calls[0])
        check(compose(*calls[0]) == partner(i+j), calls[0])
        s = before[old]
        replies = []
        witnessed = None
        for c in calls:
            s, hit = attempt(s, *c)
            if witnessed is None and hit:
                witnessed = partner(i) in c
            replies.append(hit)
            check(A not in s and before[old] <= s, (old, calls))
        check(witnessed == (old == i), (old, first, calls, replies))
        marked = old == first
        check(replies == [marked, not marked, marked], (old, first, replies))
        check(s == before[i] | before[j] | ({partner(i+j)} if marked else set()), s)
        result.append((s, tuple(replies), name, old))
    return before, result


@lru_cache(maxsize=None)
def searchable(pairs, slots):
    origins, goals = zip(*pairs)
    return possible(origins, tuple((goal, None) for goal in goals), slots, True)


def record_classes(i, j):
    before, items = routes(i, j)
    count = 0
    for readings, wishes in product(partitions(), product((i, j), repeat=4)):
        for answer in set(readings):
            group = [k for k in range(4) if readings[k] == answer]
            tasks = [(items[k][0], before[wishes[k]]) for k in group]
            distinct = set(tasks)
            predicted = len({s for s, _ in tasks}) == len(distinct)
            for n in range(3):
                enough = all(len(s ^ g) <= n for s, g in tasks)
                check(searchable(frozenset(distinct), n) == (predicted and enough),
                      (i, j, readings, wishes, n, tasks))
                count += 1
            if not predicted:
                continue
            # Design the two branches once from this report class. At run
            # time only the first contact's own response can switch branch.
            k = partner(i+j)
            take = {k in items[h][0]: wishes[h] for h in group}
            wanted = take.get(True, i)
            probe = r(wanted), k
            yes = partner(wanted), r(i+j-wanted)
            other = take.get(False, i)
            no = across(other, i+j-other)
            traces = []
            for s, goal in tasks:
                _, hit = attempt(s, *probe)
                path = [probe, yes if hit else no]
                check(play(s, path, goal) == goal, (answer, goal, path))
                traces.append(path)
            same_tree([s for s, _ in tasks], traces)
    for keep in (False, True):
        targets = [old if keep else i+j-old for _, _, _, old in items]
        for key, answer in ((lambda s, bits, name: (s, bits), False),
                            (lambda s, bits, name: name, False),
                            (lambda s, bits, name: (s, name if bits[0] else None), False),
                            (lambda s, bits, name: (s, name), True)):
            seen = defaultdict(set)
            for (s, bits, name, _), target in zip(items, targets):
                seen[key(s, bits, name)].add(target)
            check(all(len(v) == 1 for v in seen.values()) == answer, seen)
    return count


def travel(order, seen):
    # A false bit at a source can change the next site only when they meet.
    x = [seen, True, True]
    for i, j in order:
        x[i] = x[j] = x[i] and x[j]
    return tuple(x)


def transmission():
    before, cases = routes(4, 6)
    edges = list(combinations(SITES, 2))
    counts = total = 0
    for length in range(4):
        for order in product(edges, repeat=length):
            moved = sum(a != b for a, b in zip(travel(order, True), travel(order, False)))
            check(moved <= 1 + length, order)
            for keep in (True, False):
                losing = []
                for lost in MASKS:
                    decisions = defaultdict(set)
                    for s, _, name, old in cases:
                        bits = travel(order, POWERS[name] == 6)
                        evidence = tuple(None if gone else b for b, gone in zip(bits, lost))
                        decisions[evidence].add((s, before[old if keep else 10-old]))
                    if any(not searchable(frozenset(q), 2) for q in decisions.values()):
                        losing.append(sum(lost))
                    counts += 1
                check(min(losing) == moved, (order, keep, moved, losing))
            total += 1
    check(travel(((0, 1), (1, 2)), False) == (False, False, False), "on time")
    check(travel(((1, 2), (0, 1)), False) == (False, False, True), "too late")
    return total, counts


if __name__ == "__main__":
    print("Observation classes, goals and budgets:",
          sum(record_classes(*pair) for pair in combinations(POWERS, 2)))
    print("Orders and late losses:", transmission())
