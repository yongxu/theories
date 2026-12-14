"""Exhaust small contact orders and replay the original exit and return."""
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

src = runpy.run_path(str(Path(__file__).with_name("revisable.py")))
initial, encounter, ex, check = (src[k] for k in ("initial", "encounter", "ex", "check"))
bits = (0, 1)


def schedules(steps, n):
    for k in range(n+1):
        yield from product(steps, repeat=k)


def small():
    # Compute reachability backwards from the remaining sites; compare with
    # forward Boolean aggregation and with actual classes of observations.
    people = range(3)
    count = 0
    for path in schedules(tuple(combinations(people, 2)), 4):
        for mask in product(bits, repeat=3):
            keep = {i for i in people if not mask[i]}
            cone = keep.copy()
            for pair in reversed(path):
                if cone.intersection(pair):
                    cone.update(pair)
            answers = {}
            for flags in product(bits, repeat=3):
                local = list(flags)
                for i, j in path:
                    local[i] = local[j] = local[i] and local[j]
                view = tuple(local[i] for i in sorted(keep))
                answers.setdefault(view, set()).add(all(flags))
                if len(cone) == 3:
                    check(all(view) == all(flags), (path, mask, flags))
            check(all(len(x) == 1 for x in answers.values()) == (len(cone) == 3), (path, mask))
            count += 1
    print("Three sites, schedules and loss sets:", count)

    # Only C remains after AB then BC. The first truth table is what B
    # keeps. The second includes any final unary decoder at C.
    def apply(table, a, b):
        return (table >> (2*a+b)) & 1

    def solves(f, g, question):
        return all(apply(g, apply(f, x, y), z) == question((x, y, z))
                   for x, y, z in product(bits, repeat=3))

    for question, yes in ((all, True), (lambda v: sum(v) >= 2, False)):
        matches = sum(solves(f, g, question) for f, g in product(range(16), repeat=2))
        check(bool(matches) == yes, matches)
        print("AB then BC, one-bit solutions out of 256:", matches)

    # For a fixed world with a mandatory act, even an arbitrary local
    # policy at each site chooses one of these four participation patterns.
    for keep, expected in ((((0,), (1,)), 1), (((0,), (1,), (0, 1)), 0)):
        valid = sum(all(sum(group[i] for i in live) == 1 for live in keep)
                    for group in product(bits, repeat=2))
        check(valid == expected, keep)


def local_classes():
    # Two places, three histories and two observations at each place.
    # By renaming observations the first history always has label 0.
    # Goals 0 and 1 require different actions, 2 permits silence or 0.
    goals = ({0}, {1}, {None, 0})
    groups = ((0,), (1,), (0, 1))
    tests = 0
    for x, y in product(product(bits, repeat=2), repeat=2):
        views = list(zip((0, *x), (2, *(z+2 for z in y))))
        for need in product(goals, repeat=3):
            eligible = set()
            for k in range(4):
                actions = {0, 1}
                for w, view in enumerate(views):
                    if k in view:
                        actions &= need[w]
                if actions:
                    eligible.add(k)
            for subset in range(1, 8):
                cases = [(tuple(view[i] for i in g), need[w])
                         for w, view in enumerate(views)
                         for j, g in enumerate(groups) if subset & (1 << j)]

                def correct(p):
                    for visible, target in cases:
                        calls = [p[k] for k in visible if p[k] is not None]
                        if len(calls) > 1 or (calls[0] if calls else None) not in target:
                            return False
                    return True

                def covers(pick):
                    return (all(not pick[k] or k in eligible for k in range(4)) and
                            all(sum(pick[k] for k in visible) in ((0, 1) if None in target else (1,))
                                for visible, target in cases))

                direct = any(correct(p) for p in product((None, 0, 1), repeat=4))
                by_class = any(covers(pick) for pick in product(bits, repeat=4))
                check(direct == by_class, (views, need, subset))
                tests += 1
    print("Local policies versus selection of observation classes:", tests)


def read(start, z):
    if z == 0:
        return 0
    while z % (start-1) == 0:
        start *= (start-1)**2
    return (z+1) % (start-1) - 1


def walk(s, u, path):
    for sender in path:
        s, u = encounter(s, u, sender)
    return s, u


def replay():
    masks = ((0,), (1,), (0, 1))
    tests = good = stale = 0
    for pair in permutations(range(3), 2):
        for i, left, first in product(pair, (-12, -1, 0, 1, 5), bits):
            departed, rows, values = initial(pair, i, left, 2)
            s, u = encounter(rows, values, first)
            old = ex["states"][i]
            check(ex["run"](departed, [i, i]) == departed, (pair, i))
            for path in schedules(bits, 4):
                both = len(set(path)) == 2
                answers = {}
                for flags in product(bits, repeat=2):
                    w = [x+3*b for x, b in zip(u, flags)]
                    _, z = walk(s, w, path)
                    expected = departed if any(flags) else old
                    for keep in masks:
                        view = tuple((r, z[r]) for r in keep)
                        answers.setdefault(view, set()).add(frozenset(expected))
                        tests += 1
                        if both:
                            for r in keep:
                                t = read(36, z[r])
                                check(t == sum(w), (path, w, r, t))
                                chosen = {-1: [pair[0]], 1: [pair[1]]}.get(t, [])
                                check(ex["run"](departed, chosen) == expected, (view, chosen))
                            good += 1
                check(all(len(x) == 1 for x in answers.values()) == both, (i, left, path))
                if both and i == pair[1]:
                    # A sender objects one contact later. The original
                    # recipient can still read both the old and new total.
                    after, delayed = encounter(s, u, 1)
                    delayed[1] += 3
                    _, z = walk(after, delayed, path)
                    check((read(36, z[0]), read(44100, z[0])) == (1, 4), path)
                    stale += 1
    print("Terminal views:", tests, "with both directions:", good, "late writes:", stale)


if __name__ == "__main__":
    small()
    local_classes()
    replay()
