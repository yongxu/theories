"""Replay actual feedback, field updates, division and local initiation."""
from itertools import permutations, product
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
ex = runpy.run_path(str(here / "examples.py"))
raw = runpy.run_path(str(here.parent / "joint-redirection/check_raw.py"))
check, attempt, A = (ex["base"][k] for k in ("check", "attempt", "A"))
powers, states = ex["powers"], ex["states"]
gain = raw["gain"]


def old_calls(pair, i):
    s, bits = states[i], []
    for j in pair:
        n = powers[j]
        s, hit = attempt(s, (n, 1), (-n, -1))
        bits.append(int(hit))
    check(s == states[i] - {A} and sum(bits) == 1, (i, pair, s))
    return s, bits


def field(n, forward, x, y, bias):
    # Recompute the stock, coefficients and D's value from the same moves.
    route = ((0, 1), (0, 2), (0, 3)) if forward else ((0, 1), (2, 0), (2, 3))
    moves, end = raw["path"](((1,), (-1,), (-1,), (1,)), route, live=True)
    val = [n, -n, -n, n]
    for step, (i, j, g) in enumerate(moves):
        if step == 1:
            val[0] += x
        if step == 2:
            val[3] += y + bias
        val[j] += g*val[i]
    check(end[3] == (0,) and val[3] == bias + (y-x if forward else y), (route, val))
    return end[3], val[3]


def encounter(rows, vals, sender, paid=True):
    i, j = sender, 1-sender
    g = gain(rows[i], rows[j])
    check(g != 0, rows)
    out, v = list(rows), list(vals)
    out[j] = tuple(b + g*a for a, b in zip(rows[i], rows[j]))
    v[j] += g*vals[i]
    if paid:
        out[i] = tuple(a - g*a for a in rows[i])
        v[i] -= g*vals[i]
    return out, v


def local(z, m, pair, totals):
    # No direction, identity, sibling value or history argument.
    def same(a):
        return z == a if not m else (z-a) % m == 0
    if same(totals[0]):
        return pair[0]
    if same(totals[1]):
        return pair[1]
    check(same(0), (z, m))
    return None


def replay():
    total = later = 0
    for pair in permutations(range(3), 2):
        for forward, paid, c, bias in product((True, False), (True, False),
                                             (-3, -2, -1, 1, 2, 3), (0, 1, 2)):
            totals = (bias-int(forward), bias+1)
            m = c*c-1
            possible = paid and all((t % m if m else t) != 0 for t in totals)
            if bias < 2:
                check(possible == (paid and forward == (bias == 0)), (forward, paid, c, bias))
            seen = [set(), set()]
            for i, n in product(pair, range(-1, 2)):
                erased, bits = old_calls(pair, i)
                row, value = field(n, forward, *bits, bias)
                check(value == totals[pair.index(i)], (i, value, totals))
                # The two old coefficients must both be zero. Only the new
                # coordinate participates. Allocation of the reading is free.
                rows = [(c, *row), (-c, *row)]
                for left, sender in product(range(-4, 5), (0, 1)):
                    before = [left, value-left]
                    after, v = encounter(rows, before, sender, paid)
                    total += 1
                    for k in range(2):
                        seen[k].add((i, v[k], k == sender))
                    if not possible:
                        continue
                    acts = [local(z, m, pair, totals) for z in v]
                    actions = [j for j in acts if j is not None]
                    check(len(actions) == 1 and ex["run"](erased, actions) == states[i],
                          (pair, i, before, v, acts))
                    check(gain(*after) == c*c*m*m, after)
                    if not m or n != 0:
                        continue
                    for suffix in product((0, 1), repeat=3):
                        r, vals = after, v
                        for direction in suffix:
                            r, vals = encounter(r, vals, direction)
                            check([local(z, m, pair, totals) for z in vals] == acts, (r, vals))
                        later += 1
            for site in seen:
                # Compare both targets at each site, allowing both directions.
                silent, p, q = ({z for j, z, s in site if s == sending and j == h}
                                for sending, h in [(True, pair[0]), (False, pair[0]),
                                                   (False, pair[1])])
                # Restrict to the common part of the two finite sender samples.
                silent &= {z for j, z, s in site if s and j == pair[1]}
                check(not p & q, site)
                check(bool(silent & (p | q)) == (not possible), site)
    print("Two-way division and contacts:", total, "three-step continuations:", later)


if __name__ == "__main__":
    replay()
