"""Integer certificates for the signs possible at fixed main logits. No fitting."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "inward")]
from network import SEEDS, TIMES, WIDTH, require, setup, write_json
from score import data


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mv(matrix, v):
    return [dot(row, v) for row in matrix]


def gram(B):
    return [mv(B, row) for row in B]


def adjugate(g):
    """Fraction-free elimination for a positive Gram matrix, then check by multiplication."""
    n = len(g)
    tab = [row + [int(i == j) for j in range(n)] for i, row in enumerate(g)]
    d = 1
    for k in range(n):
        pivot = tab[k][k]
        require(pivot > 0, "constraint rows not independent", k)
        for i in range(n):
            if i != k:
                factor = tab[i][k]
                tab[i] = [(pivot*x-factor*y)//d for x, y in zip(tab[i], tab[k])]
        d = pivot
    adj = [row[n:] for row in tab]
    for i, row in enumerate(g):
        require(mv(adj, row) == [d * (i == j) for j in range(n)], "bad inverse", i)
    require(adj == [list(r) for r in zip(*adj)], "not symmetric")
    return adj, d


def scale_for(*blocks):
    # Each provided float is exactly an integer times a (common) power of two.
    return max(float(x).as_integer_ratio()[1] for a in blocks for x in a.flat)


def ints(a, scale):
    return [num*(scale//den) for num, den in (float(x).as_integer_ratio() for x in a)]


def centered(h, beta, gamma):
    # Enclose z = (h - beta)/gamma by exact integer intervals of width 10^-16.
    D = 10**16
    floor = [(x-b)*D//g for x, b, g in zip(h, beta, gamma, strict=True)]
    return (max(abs(sum(floor)), abs(sum(floor)+WIDTH))*10000 <= D and
            sum(max(a*a, (a+1)**2) for a in floor) < WIDTH*D**2)


def witness(B, t, y, d, target_unit=1):
    """Verify a vector with denominator d explicitly against every constraint."""
    num = [dot(col, y) for col in zip(*B)]
    require([a*target_unit for a in mv(B, num)] == [x*d for x in t], "witness constraints")
    require(dot(num, num) < WIDTH*d*d, "witness radius")


def sign_witness(B, t, adj, d, S):
    # Find an explicit dyadic margin in both directions, with unchanged main scores.
    for i in range(4, 161):
        u = 1 << i
        targets = [[v*u for v in t[:-1]] + [t[-1]*u+k*S] for k in (-1, 1)]
        ys = [mv(adj, target) for target in targets]
        if all(dot(target, y) < WIDTH*d*u*u for target, y in zip(targets, ys)):
            for target, y in zip(targets, ys):
                witness(B, target, y, d*u, target_unit=u)
            return i
    raise ValueError("no witness at selected precision")


def one(item, gamma, beta, test, truth):
    require(len(test) == len(set(test)) == 129 and item["W"].shape == (2, WIDTH), "split/head")
    main = item["main"][test]
    hidden = item["h"][test]
    L = scale_for(gamma, beta, item["M"], item["W"], main, hidden, item["aux"][test])
    S = L**2
    gam, shift = ints(gamma, L), ints(beta, L)
    require(all(gam), "zero scale")
    M = [ints(row, L) for row in item["M"]]
    low, high = [ints(row, L) for row in item["W"]]
    w = [x-y for x, y in zip(high, low)]
    rows = M+[w]
    B = [[S]*WIDTH] + [[x*g for x, g in zip(row, gam)] for row in rows]
    shift_scores = mv(rows, shift)
    adj, det = adjugate(gram(B))
    adj0, d0 = adjugate(gram(B[:-1]))
    seen, tests, pairs = {}, [], []
    helped = good = matches = certified = 0
    for i, (k, m, h) in enumerate(zip(test, main, hidden)):
        scores = ints(m, L)
        t = [0] + [s*L-q for s, q in zip(scores+[0], shift_scores, strict=True)]
        # Check existence without the demand that the auxiliary margin disappear.
        original = t[:-1]
        q0 = dot(original, mv(adj0, original))
        require(q0 < WIDTH*d0, "no centered realization", i)
        # Exact decision about a zero. A single affine decoder uses no hidden inputs.
        y = mv(adj, t)
        q = dot(t, y)
        pred = int(y[-1] < 0)
        # Use the actual input, auxiliary score and truth only to audit the conclusion.
        cls = int(m.argmax())
        x = ints(h, L)
        given = int(item["aux"][k].argmax())
        label = int(truth[k])
        fits = (centered(x, shift, gam) and
                all(abs(dot(a, x)-r*L)*100000 <= S for a, r in zip(M, scores)))
        answer = dot(w, x)
        even, odd = ints(item["aux"][k], L)
        require(abs(answer - (odd-even)*L)*100000 <= S, "auxiliary tolerance", k)
        require(int(odd > even) == given, "score order", k)
        matches += (pred == given)
        good += (pred == label)
        status = ""
        exponent = None
        if q >= WIDTH*det:
            require(y[-1], "undecided sign")
            # For any nearby measurement x, y⋅Bz ≥ left/1e5 + y[-1] S (w⋅h).
            # Cauchy bounds y⋅Bz from above by sqrt(WIDTH * det * q).
            left = 100000*q - S*(10*abs(y[0])+sum(map(abs, y[1:-1])))
            tight = left > 0 and left**2 > 100000**2 * WIDTH*det*q
            status = "forced"
            if tight and fits:
                require(y[-1]*answer < 0, "invalid sign", k)
                if pred == given:
                    require(answer*(odd-even) > 0, "auxiliary tie", k)
                status = "robust"
                if pred == given:
                    certified += 1
                    helped += pred == label
                    status = "verified"
        else:
            status = "free"
            witness(B, t, y, det)
            exponent = sign_witness(B, t, adj, det, S)
        seen.setdefault((cls, given), []).append(int(k))
        # A genuine top-one witness for the ideal layer uses exact m (strict top).
        # Use the minimum-length centered representative for the specified main scores.
        y0 = mv(adj0, original)
        if scores.count(max(scores)) == 1 and y[-1] != 0:
            sign0 = dot(B[-1], [dot(col, y0) for col in zip(*B[:-1])])-t[-1]*d0
            require(sign0*y[-1] < 0, "wrong affine sign")
            pairs.append((int(k), cls, pred, original, y0))
        tests.append([int(k), cls, given, label, pred, status, fits, exponent])
    top = None
    for a, c, s, ta, ya in pairs:
        for b, d, u, tb, yb in pairs:
            if c == d and s != u:
                witness(B[:-1], ta, ya, d0)
                witness(B[:-1], tb, yb, d0)
                top = [a, b, c]
                break
        if top:
            break
    conflict = sum(len(v) for (c, s), v in seen.items() if (c, 1-s) in seen)
    use = lambda cond: sum(cond(row) for row in tests)
    return dict(exact=use(lambda r: r[5] != "free"), verified=certified, accurate=helped,
                relaxed_out=use(lambda r: not r[6]), affine_agree=matches, affine_correct=good,
                top_witness=top, top_conflict=conflict, cases=tests)


def batch(path, seed):
    order, _, label, table = data(path, seed)
    results = {}
    with np.load(path/f"{seed}.npz", allow_pickle=False) as z:
        for name in TIMES:
            base = "stop" if name in ("stop_penalty", "park") else name
            results[name] = one(table[name], z[base+".ln_f.weight"],
                                z[base+".ln_f.bias"], order[400:], label)
    return results


def run(dest):
    setup()
    all_rows = {}
    for seed in SEEDS:
        row = batch(HERE.parent/"fits", seed)
        all_rows[str(seed)] = row
        print(seed, {k: v for k, v in row["teach"].items() if k != "cases"}, flush=True)
    count = dict(G1=sum(x["teach"]["verified"]*10 >= 129*9 for x in all_rows.values()),
                 G2=sum(bool(x["teach"]["top_witness"]) for x in all_rows.values()))
    write_json(dest, dict(rows=all_rows, counts=count, passed=dict(G1=count["G1"] >= 4,
                                                                    G2=count["G2"] == 6),
                          columns=["index", "main", "original", "label", "decoder",
                                   "status", "in_relaxed_set", "witness_exponent"]))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    run(ap.parse_args().output)
