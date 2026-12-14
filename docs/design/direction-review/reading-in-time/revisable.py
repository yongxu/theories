"""Replay local decisions from integer encounters, without passing a role to a reader."""
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

source = runpy.run_path(str(Path(__file__).with_name("successors.py")))
old_calls, field, encounter, check, ex = (source[k] for k in
                                         ("old_calls", "field", "encounter", "check", "ex"))


def prior(q):
    low, high = 4, q
    while low < high:
        mid = (low + high) // 2
        if mid * (mid - 1)**2 >= q:
            high = mid
        else:
            low = mid + 1
    check(low * (low - 1)**2 == q, q)
    return low


def echo(row, z):
    # push, sample, undo push, undo sample on a separate zeroed packet.
    w = [z*a for a in row]
    y = source["gain"](w, row)
    w = [b-z*a for a, b in zip(row, w)]
    return -(y-source["gain"](w, row))


def read(z, m, pair):
    return {-1 % m: pair[0], 1: pair[1]}.get(z % m)


def decide(z, response, pair, refuse=False):
    if not z or refuse:
        return None
    q, rem = divmod(response, z)
    check(rem == 0, (response, z))
    return read(z, prior(q)-1, pair)


def initial(pair, index, left, c):
    erased, hits = old_calls(pair, index)
    row, total = field(7, True, *hits, 0)
    return erased, [(c, *row), (-c, *row)], [left, total-left]


def execute(erased, acts):
    actions = [a for a in acts if a is not None]
    check(len(actions) <= 1, acts)
    return ex["run"](erased, actions)


def play():
    traces = early = conflicts = 0
    for pair in permutations(range(3), 2):
        for i, c, left in product(pair, (-3, -2, 2, 3), (-12, -1, 0, 1, 5)):
            erased, rows, v = initial(pair, i, left, c)
            for depth in range(1, 5):
                for path in product((0, 1), repeat=depth):
                    s, u = rows, v
                    for sender in path:
                        s, u = encounter(s, u, sender)
                    last, first = 1-path[-1], 1-path[0]
                    fixed = [read(z, c*c-1, pair) for z in u]
                    newest = [decide(z, echo(row, z), pair) for row, z in zip(s, u)]
                    stopped = [decide(z, echo(row, z), pair, k == last)
                               for k, (row, z) in enumerate(zip(s, u))]
                    check(fixed[first] == newest[last] == i and stopped == [None, None], path)
                    for acts in (fixed, newest):
                        check(execute(erased, acts) == ex["states"][i], (path, acts))
                    check(execute(erased, stopped) == erased, (path, stopped))
                    if last != first:
                        fixed[last] = None
                        check(execute(erased, fixed) != erased, path)
                        conflicts += 1
                    traces += 1

            if c != 2:
                continue
            # Each site can object before the second contact. The reader
            # then gets one integer only. No direction or objection bit.
            for a, b, x, y in product((0, 1), repeat=4):
                s, u = encounter(rows, v, a)
                _, final = encounter(s, [u[0]+3*x, u[1]+3*y], b)
                acts = [read(z, 35, pair) for z in final]
                check(acts[b] is None and acts[1-b] == (None if x or y else i), (final, acts))
                check(execute(erased, acts) == (erased if x or y else ex["states"][i]), final)
                early += 1
    print("First/last policies:", traces, "private refusals overridden by first:", conflicts)
    print("Independent objections before contact two:", early)


def witnesses():
    pair, i = (1, 2), 2
    for n, m in combinations(range(1, 6), 2):
        g, factor = 4, 1
        for k in range(m-1):
            if k < n:
                factor *= 1-g
            g *= (g-1)**2
        left, rem = divmod(g, factor)
        check(rem == 0, (n, m))
        _, s, u = initial(pair, i, left, 2)
        _, t, v = initial(pair, i, 0, 2)
        for _ in range(n):
            s, u = encounter(s, u, 0)
        for _ in range(m-1):
            t, v = encounter(t, v, 0)
        t, v = encounter(t, v, 1)
        check(u[0] == v[0] == g, (n, m))
        check(decide(g, echo(s[0], g), pair) is None and decide(g, echo(t[0], g), pair) == i,
              (n, m))
        if (n, m) == (1, 2):
            print("Same local 36. One contact:", u, "two:", v)
            check((left, u, v) == (-12, [36, -35], [36, -35]), (left, u, v))
            # Same total and same old view. Adding three on either side is
            # invisible mod 3. The agreed second contact makes it visible mod 35.
            _, rows, values = initial(pair, i, 0, 2)
            s, u = encounter(rows, values, 0)
            for x, y in product((0, 1), repeat=2):
                _, z = encounter(s, [u[0]+3*x, u[1]+3*y], 1)
                old, new = ([read(a, m, pair) for a in z] for m in (3, 35))
                check(old == [None, i] and new == [None if x or y else i, None], z)
                print("Objections", x, y, "terminal values", z, "old", old, "new", new)


def bounded_shares():
    # Exhaust all shares for a fixed ordered list and both totals.
    pair = (1, 2)
    for bound in (11, 12):
        seen = {}
        count = 0
        for i, left in product(pair, range(-bound, bound+1)):
            erased, rows, v = initial(pair, i, left, 2)
            if abs(v[1]) > bound:
                continue
            for path in ((0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)):
                s, u = rows, v
                for sender in path:
                    s, u = encounter(s, u, sender)
                for k, z in enumerate(u):
                    seen.setdefault((k, z), set()).add(None if k == sender else i)
                if bound == 11:
                    acts = [read(z, 3 if abs(z) <= 34 else 35, pair) for z in u]
                    check(acts[sender] is None and acts[1-sender] == i, (v, path, u))
                    check(execute(erased, acts) == ex["states"][i], acts)
                count += 1
        collisions = {k for k, meanings in seen.items() if len(meanings) > 1}
        check(collisions == (set() if bound == 11 else
                            {(k, z) for k in (0, 1) for z in (-36, 36)}), collisions)
        print("Share bound:", bound, "paths:", count, "colliding site/value pairs:", len(collisions))


if __name__ == "__main__":
    bounded_shares()
    witnesses()
    play()
