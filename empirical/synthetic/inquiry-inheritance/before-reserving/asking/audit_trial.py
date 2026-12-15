"""Independent checks of decisions and accounts, without trial, ask or simulator imports.

Uses the source's random settings and the separate instruction interpreter.
It does not fit the earlier authors, search later terms, or verify truth grades.
"""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import source
import heir

TAGS = ("full", "plain", "force", "late", "first", "opposite", "H", "arrived",
        "gap", "root", "C", "D")
MODES = ("split", "hold")
TOL = 1e-10
S = 1024


def check(test, *hint):
    if not test:
        raise ValueError(hint)


def extract(letter):
    """Walk outgoing references without using expression tuples."""
    code = heir._decode(letter.encode("ascii"))
    roots, form = [], []
    for cut in reversed(range(len(code))):
        if code[cut][0] not in (0, 4):
            continue
        output, index = [], {}

        def emit(i):
            if i not in index:
                row = list(code[i])
                refs = range(1, 3) if row[0] in (2, 3) else range(2, len(row), 2) if row[0] == 4 else []
                for slot in refs:
                    row[slot] = emit(row[slot])
                index[i] = len(output)
                output.append(tuple(row))
            return index[i]

        emit(cut)
        item = heir._encode(tuple(output))
        if item not in roots:
            roots.append(item)
            form.append([1., float(code[cut][0] == 4), float(cut == len(code)-1), len(output)/8])
    check(roots[0].decode("ascii") == letter, "program extraction")
    return roots, np.array(form)


def evidence(row):
    seed = row["seed"]
    roots, form = extract(row["letter"])
    # Same public input distribution, independent scalar expansion of each program.
    rng = np.random.default_rng([seed, 608])
    x = source.settings(rng, 96, False)[:8]
    noise = rng.random((8, 2))
    table = np.array([[heir.compile_word(w)(a) for a in x.tolist()] for w in roots]).T
    world = source.Bench(seed)
    l, r = np.tanh(x[:, :16] @ world.axes[0]), np.tanh(x[:, 16:32] @ world.axes[1])
    ys = {}
    for mode in MODES:
        change = (x[:, world.cue] > world.threshold) & (mode == "split")
        a = np.sign(1+.94*l-2*noise[:, 0])
        b = np.sign(1+.94*world.sign*r*np.where(change, -1, 1)-2*noise[:, 1])
        ys[mode] = (a*b).astype(int).tolist()
    return form, table, ys


def check_paths(row, mode, event, ys, totals):
    seed = row["seed"]
    paths = event["paths"]
    candidate = event["actions"]
    check(set(z[-1] for z in candidate.values()) == set(paths), seed, "unreachable branch")
    for j, a, b, y, k, key in candidate.values():
        z = paths[key]
        if j < 0:
            check(y is None and a == b == k, seed, "late sign")
        else:
            check(y == ys[mode][j] and k == (b if y > 0 else a), seed, "unpaid sign or root")
            first = z["E"][1][0]
            check(first[0] == j and first[2] == y, seed, "not used in E")
        totals["plans"] += 1
    for z in paths.values():
        _, first, after, fixed = z["E"]
        if first:
            j, _, y = first[0]
            check((not y or y == ys[mode][j]) and fixed >= 512*(81+int(bool(y))), seed, "price")
        f, start = z["F"], z["beforeH"]
        deltas = [w[0]-w[1] for w in (row["cash"], after, f, z["end"])]
        check(len(set(deltas)) == 1 and min(after+f) >= 0, seed, "unequal wallets")
        check((min(f) >= 48*S) == (z["G"] is not None), seed, "G admission")
        if z["G"] is None:
            check(start is z["H"] is z["report"] is None and f == z["end"], seed, "no G")
            continue
        g = z["G"][1]
        funds = [a-48*S+g for a in f]
        check(funds == start and min(start) >= 0, seed, "G cost")
        check((min(funds) >= 48*S) == (z["H"] is not None), seed, "H admission")
        if z["H"]:
            funds = [a-48*S+z["H"][1] for a in funds]
        post = min(funds) >= 16*S
        check(z["report"] == (g if post else None), seed, "wrong payment")
        check(z["end"] == [a-post*16*S for a in funds] and min(z["end"]) >= 0, seed, "final")
        totals["G"] += 1
        totals["H"] += int(bool(z["H"]))
    totals["distinct"] += len(paths)


def vector(f, x, k):
    return [v*w for v in f[k] for w in (1., x[k], x[0], sum(x)/len(x))]


def fit(data, width):
    # Independent augmented least squares, not an incremental normal equation.
    x = [*np.sqrt(8.)*np.eye(width)]
    y = [np.zeros(3) for _ in range(width)]
    for n, row, target in data:
        x.append(np.asarray(row)*np.sqrt(n))
        y.append(np.asarray(target)*np.sqrt(n))
    return np.linalg.lstsq(np.array(x), np.array(y), rcond=None)[0]


def check_optimal(z, f, table, estimates, totals):
    plain, forced, signed = estimates
    h = f @ plain
    m = f @ forced
    v = np.array([[vector(f, row, i) for i in range(len(f))] for row in table]) @ signed
    lo, hi = .5*(m-v), .5*(m+v)
    worth = lo.max(axis=1)+hi.max(axis=1)
    picked = z["actions"]
    for channel, tag in enumerate(("full", "H", "arrived")):
        j, a, b = picked[tag][:3]
        prior = h[:, channel].max()
        best = worth[:, channel].max()
        if j == -1:
            check(prior+TOL >= best and h[a, channel]+TOL >= prior, tag, "premature")
        else:
            check(best+TOL >= prior and worth[j, channel]+TOL >= best and
                  lo[j, a, channel]+hi[j, b, channel]+TOL >= best, tag, "suboptimal purchase")
        totals["nearBoundary"] += int(abs(prior-best) < TOL)
    j, a, b = picked["full"][:3]
    t, c, d = picked["force"][:3]
    check(t >= 0 and lo[t, c, 0]+hi[t, d, 0]+TOL >= max(worth[:, 0]), "force")
    check(picked["opposite"][:3] == [j, b, a] and picked["late"][0] == j, "contrast")
    k = picked["plain"][1]
    check(picked["plain"][0] == -1 and h[k, 0]+TOL >= h[:, 0].max(), "plain")
    if j == -1:
        check(picked["first"] == picked["plain"] == picked["full"] == picked["late"], "skipped")
    else:
        check([j, a, b] == [t, c, d], "forced comparison")
        _, x, y = picked["late"][:3]
        check(x == y and m[x, 0]+TOL >= m[:, 0].max(), "sign leaked")
        s, x, y = picked["first"][:3]
        check(s == 0 and lo[0, x, 0]+hi[0, y, 0]+TOL >= worth[0, 0], "first slot")
    idx = next((i for i in range(1, len(f)) if f[i, 1]), None)
    slot, l, r = picked["gap"][:3]
    if idx is None:
        check((slot, l, r) == (-1, 0, 0), "no older additive term")
    else:
        gap = table[:, idx]-table[:, 0]
        check(slot >= 0 and abs(gap[slot])+TOL >= max(abs(gap)) and
              (l, r) == (idx*int(gap[slot] < 0), idx*int(gap[slot] > 0)), "simple comparison")
    check(picked["root"][:3] == [-1, 0, 0] and picked["C"][:3] == [-1]+[z["old"]]*2,
          "handoff alternatives")


def audit(rows):
    stats = Counter()
    training = [[], [], []]
    for pos, row in enumerate(rows):
        train = pos < 4096
        if pos == 4096:
            estimates = [fit(b, n) for b, n in zip(training, (4, 4, 16), strict=True)]
        seed = row["seed"]
        check(seed == (1301001+pos if train else 1307001+pos-4096), seed, "sequence")
        stats["starts"] += 1
        if "opened" not in row:
            continue
        f, menu, ys = evidence(row)
        stats["menus"] += 1
        check(row["opened"] == ((2*min(row["cash"])-(160+row["reserve"])*S)*2 >= 6*S),
              seed, "allowance")
        if train:
            rng = np.random.default_rng([20261215, 107, seed])
            site, ask = map(int, rng.integers([2, 4]))
            j = int(rng.integers(8)) if ask else -1
            k = int(rng.random()*len(f))
            event = row["trial"]
            check(row["site"] == site and set(event["actions"]) == {"trial"}, seed, "site")
            check_paths(row, MODES[site], event, ys, stats)
            if not row["opened"]:
                continue
            check(event["actions"]["trial"][:3] == [j, k, k], seed, "trial assignment")
            z = event["paths"]["0"]
            paid = z["report"] is not None
            credit = [(z["report"] or 0)/131072, (z["H"][1] if paid and z["H"] else 0)/131072,
                      int(paid)]
            training[int(j >= 0)].append((len(f), f[k], credit))
            if j >= 0:
                ysigned = np.array(credit)*ys[MODES[site]][j]
                training[2].append((len(f), vector(f, menu[j], k), ysigned))
        else:
            check(row["split"]["actions"].keys() == row["hold"]["actions"].keys() == set(TAGS),
                  seed, "lost rule")
            for tag in TAGS:
                check(row["split"]["actions"][tag][:3] == row["hold"]["actions"][tag][:3],
                      seed, tag, "site leak before sign")
            for mode in MODES:
                check_paths(row, mode, row[mode], ys, stats)
                if row["opened"]:
                    check_optimal(dict(row[mode], old=row["original"]), f, menu, estimates, stats)
    check(stats["starts"] == 5632, "partial file")
    return dict(counts=stats, plain=estimates[0].tolist(), asked=estimates[1].tolist(),
                signed=estimates[2].tolist())


if __name__ == "__main__":
    with gzip.open(sys.argv[1], "rt", encoding="ascii") as src:
        print(json.dumps(audit(map(json.loads, src)), indent=2, allow_nan=False))
