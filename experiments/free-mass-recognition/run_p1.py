#!/usr/bin/env python3
"""P1: free mass on a real learner. Implements PREREG.md (with Amendment 1) as written.

Pure stdlib. Deterministic from the stated seeds.

Usage:
  python3 run_p1.py exact            # print the exact value sum_k p_k (1-p_k)^m for each m
  python3 run_p1.py run M [M ...]    # run the cells for the given m, write raw_m{M}.csv
  python3 run_p1.py analyse          # join raw_m*.csv into raw.csv, print the analysis (markdown)
  python3 run_p1.py all              # exact + run every m + analyse
  python3 run_p1.py run2 M [M ...] / analyse2
      Run 2, made AFTER run 1 was seen (post hoc, exploratory): identical except that the
      data stream (labels and draws) is random.Random(seed + 2*10^6) instead of
      random.Random(seed), so that it no longer shares its Mersenne Twister stream with the
      MLP's initialisation random.Random(seed). Files raw_run2_m{M}.csv, raw_run2.csv.
"""
import csv
import math
import os
import random
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---- Setup (fixed by PREREG) ----
X = list(range(64))
LUMP = [x // 4 for x in X]            # pi(x) = x // 4
NLUMPS = 16
WEIGHT = [1 + (x % 3) for x in X]     # w(x) = 1 + (x mod 3)
W = sum(WEIGHT)                       # 127
MS = [4, 8, 16, 32]
SEEDS = list(range(1000, 1200))       # 200 seeds
Z99 = 2.576
DATA_SEED_OFFSET = 0      # run 1 (pre-registered run); run 2 sets 2 * 10**6
PREFIX = "raw"

LUMP_W = [sum(WEIGHT[x] for x in X if LUMP[x] == k) for k in range(NLUMPS)]
CUM = []
_c = 0
for _x in X:
    _c += WEIGHT[_x]
    CUM.append(_c)

# 6-bit encoding as +-1, bit i = (x >> i) & 1, least significant bit first
ENC = [[(2 * ((x >> i) & 1) - 1) for i in range(6)] for x in X]

# MLP (Amendment 1)
HIDDEN = 8
LR = 0.5
EPOCHS = 1000


def exact_free_mass(m):
    """sum_k p_k (1 - p_k)^m, exact."""
    return sum(Fraction(LUMP_W[k], W) * (1 - Fraction(LUMP_W[k], W)) ** m for k in range(NLUMPS))


def draw(rng):
    """One draw from w/W, exact: integer uniform on [0, W) mapped through the cumulative weights."""
    u = rng.randrange(W)
    for x in X:
        if u < CUM[x]:
            return x
    raise AssertionError


def sigmoid(z):
    if z >= 0:
        return 1.0 / (1.0 + math.exp(-z))
    e = math.exp(z)
    return e / (1.0 + e)


def train_mlp(seed, xs, ys):
    """Pure-Python MLP: 6 inputs (+-1), 8 tanh hidden, sigmoid output.
    All parameters uniform in [-0.5, 0.5] from random.Random(seed), drawn in the order
    W1 (row-major, hidden x input), b1, v (hidden->output), b2.
    Full-batch gradient descent on mean cross-entropy over the record (each draw one term,
    repeats counted), lr 0.5, 1000 epochs. Returns a predictor x -> 0/1 (1 where output >= 0.5)."""
    r = random.Random(seed)
    W1 = [[r.uniform(-0.5, 0.5) for _ in range(6)] for _ in range(HIDDEN)]
    b1 = [r.uniform(-0.5, 0.5) for _ in range(HIDDEN)]
    v = [r.uniform(-0.5, 0.5) for _ in range(HIDDEN)]
    b2 = r.uniform(-0.5, 0.5)
    n = len(xs)
    data = [(ENC[x], y) for x, y in zip(xs, ys)]
    rng6 = range(6)
    rngh = range(HIDDEN)
    for _ in range(EPOCHS):
        gW1 = [[0.0] * 6 for _ in rngh]
        gb1 = [0.0] * HIDDEN
        gv = [0.0] * HIDDEN
        gb2 = 0.0
        for e, y in data:
            h = []
            for j in rngh:
                Wj = W1[j]
                a = b1[j] + Wj[0] * e[0] + Wj[1] * e[1] + Wj[2] * e[2] + Wj[3] * e[3] + Wj[4] * e[4] + Wj[5] * e[5]
                h.append(math.tanh(a))
            z = b2
            for j in rngh:
                z += v[j] * h[j]
            dz = (sigmoid(z) - y) / n
            gb2 += dz
            for j in rngh:
                gv[j] += dz * h[j]
                da = dz * v[j] * (1.0 - h[j] * h[j])
                gb1[j] += da
                g = gW1[j]
                for i in rng6:
                    g[i] += da * e[i]
        for j in rngh:
            Wj = W1[j]
            g = gW1[j]
            for i in rng6:
                Wj[i] -= LR * g[i]
            b1[j] -= LR * gb1[j]
            v[j] -= LR * gv[j]
        b2 -= LR * gb2

    def predict(x):
        e = ENC[x]
        z = b2
        for j in rngh:
            Wj = W1[j]
            a = b1[j] + sum(Wj[i] * e[i] for i in rng6)
            z += v[j] * math.tanh(a)
        return 1 if sigmoid(z) >= 0.5 else 0

    return [predict(x) for x in X]


def measures(pred, label, drawn_m):
    """E_u, interpolates, factorises for a prediction table over all 64 inputs."""
    seen = set(LUMP[x] for x in drawn_m)
    eu = Fraction(sum(WEIGHT[x] for x in X if LUMP[x] not in seen and pred[x] != label[x]), W)
    interp = all(pred[x] == label[x] for x in drawn_m)
    fact = all(len(set(pred[x] for x in X if LUMP[x] == k)) == 1 for k in range(NLUMPS))
    return eu, interp, fact


def run_cell(seed, m):
    rng = random.Random(seed + DATA_SEED_OFFSET)  # stand-in for default_rng(seed); order: arm-A lump bits, control bit, m+1 draws
    lumpbit = [rng.getrandbits(1) for _ in range(NLUMPS)]
    ctrlbit = rng.getrandbits(1)
    draws = [draw(rng) for _ in range(m + 1)]
    first_m = draws[:m]

    seen = set(LUMP[x] for x in first_m)
    M = Fraction(sum(WEIGHT[x] for x in X if LUMP[x] not in seen), W)
    counts = {}
    for x in draws:
        counts[LUMP[x]] = counts.get(LUMP[x], 0) + 1
    N1 = sum(1 for c in counts.values() if c == 1)

    rows = []
    arms = {
        "A": [lumpbit[LUMP[x]] for x in X],
        "control": [ctrlbit for x in X],
    }
    for arm, label in arms.items():
        ys = [label[x] for x in first_m]
        # learner T: record's label on seen lumps; fair coin per lump from Random(seed + 10^6) elsewhere
        coin_rng = random.Random(seed + 10 ** 6)
        coins = [coin_rng.getrandbits(1) for _ in range(NLUMPS)]
        rec = {LUMP[x]: label[x] for x in first_m}
        predT = [rec[LUMP[x]] if LUMP[x] in rec else coins[LUMP[x]] for x in X]
        # learner N
        if len(set(ys)) == 1:
            predN = [ys[0] for x in X]
        else:
            predN = train_mlp(seed, first_m, ys)
        learners = [("T", predT), ("N", predN)]
        if arm == "control":
            learners.append(("C", [ys[0] for x in X]))
        for name, pred in learners:
            eu, interp, fact = measures(pred, label, first_m)
            rows.append({
                "seed": seed, "m": m, "arm": arm, "learner": name,
                "M_m": M, "E_u": eu, "N1_{m+1}": N1,
                "interpolates": int(interp), "factorises": int(fact),
            })
    return rows


FIELDS = ["seed", "m", "arm", "learner", "M_m", "E_u", "N1_{m+1}", "interpolates", "factorises"]


def fmt(v):
    if isinstance(v, Fraction):
        return f"{v.numerator}/{v.denominator}"
    return str(v)


def write_rows(path, rows):
    with open(path, "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=FIELDS)
        wr.writeheader()
        for r in rows:
            wr.writerow({k: fmt(r[k]) for k in FIELDS})


def read_rows(path):
    out = []
    with open(path) as f:
        for r in csv.DictReader(f):
            out.append({
                "seed": int(r["seed"]), "m": int(r["m"]), "arm": r["arm"], "learner": r["learner"],
                "M_m": Fraction(r["M_m"]), "E_u": Fraction(r["E_u"]), "N1_{m+1}": int(r["N1_{m+1}"]),
                "interpolates": int(r["interpolates"]), "factorises": int(r["factorises"]),
            })
    return out


def cmd_exact():
    print(f"W = {W}; lump weights = {LUMP_W}")
    for m in MS:
        e = exact_free_mass(m)
        print(f"m={m:2d}  sum_k p_k(1-p_k)^m = {e.numerator}/{e.denominator} = {float(e):.12f}")


def cmd_run(ms):
    for m in ms:
        rows = []
        for s in SEEDS:
            rows.extend(run_cell(s, m))
        p = os.path.join(HERE, f"{PREFIX}_m{m}.csv")
        write_rows(p, rows)
        print(f"wrote {p} ({len(rows)} rows)", flush=True)


def stats(vals):
    n = len(vals)
    if n == 0:
        return n, None, None, None, None
    mean = sum(vals) / n
    sd = math.sqrt(sum((v - mean) ** 2 for v in vals) / (n - 1)) if n > 1 else float("nan")
    hw = Z99 * sd / math.sqrt(n) if n > 1 else float("nan")
    return n, mean, sd, mean - hw, mean + hw


def contains(lo, hi, v):
    return lo is not None and not math.isnan(lo) and lo <= v <= hi


def cmd_analyse():
    rows = []
    for m in MS:
        p = os.path.join(HERE, f"{PREFIX}_m{m}.csv")
        rows.extend(read_rows(p))
    write_rows(os.path.join(HERE, f"{PREFIX}.csv"), rows)

    def cell(m, arm, learner):
        return sorted((r for r in rows if r["m"] == m and r["arm"] == arm and r["learner"] == learner),
                      key=lambda r: r["seed"])

    out = []
    P = {}
    out.append("### Prediction 1 (implementation): mean of M_m within mean ± 2.576·sd/√200 of the exact value\n")
    out.append("| m | exact Σ p_k(1−p_k)^m | mean M_m | sd | 99% interval | contains exact |")
    out.append("|---|---|---|---|---|---|")
    ok1 = True
    for m in MS:
        e = exact_free_mass(m)
        vals = [float(r["M_m"]) for r in cell(m, "A", "T")]
        n, mean, sd, lo, hi = stats(vals)
        c = contains(lo, hi, float(e))
        ok1 &= c
        out.append(f"| {m} | {e.numerator}/{e.denominator} = {float(e):.6f} | {mean:.6f} | {sd:.6f} | [{lo:.6f}, {hi:.6f}] | {'yes' if c else 'NO'} |")
    P[1] = ok1

    out.append("\n### Prediction 2 (Good–Turing): paired N₁(m+1)/(m+1) − M_m, 99% interval contains 0\n")
    out.append("| m | n | mean | sd | 99% interval | contains 0 |")
    out.append("|---|---|---|---|---|---|")
    ok2 = True
    for m in MS:
        vals = [r["N1_{m+1}"] / (m + 1) - float(r["M_m"]) for r in cell(m, "A", "T")]
        n, mean, sd, lo, hi = stats(vals)
        c = contains(lo, hi, 0.0)
        ok2 &= c
        out.append(f"| {m} | {n} | {mean:+.6f} | {sd:.6f} | [{lo:+.6f}, {hi:+.6f}] | {'yes' if c else 'NO'} |")
    P[2] = ok2

    out.append("\n### Prediction 3 (arm A, learner T): E_u − M_m/2, 99% interval contains 0\n")
    out.append("| m | n | mean | sd | 99% interval | contains 0 |")
    out.append("|---|---|---|---|---|---|")
    ok3 = True
    for m in MS:
        vals = [float(r["E_u"] - r["M_m"] / 2) for r in cell(m, "A", "T")]
        n, mean, sd, lo, hi = stats(vals)
        c = contains(lo, hi, 0.0)
        ok3 &= c
        out.append(f"| {m} | {n} | {mean:+.6f} | {sd:.6f} | [{lo:+.6f}, {hi:+.6f}] | {'yes' if c else 'NO'} |")
    P[3] = ok3

    out.append("\n### Prediction 4 (arm A, learner N): E_u − M_m/2 on seeds where N interpolates and factorises\n")
    out.append("| m | share interpolates | share factorises | share both (n) | mean | sd | 99% interval | contains 0 |")
    out.append("|---|---|---|---|---|---|---|---|")
    ok4 = True
    undefined4 = []
    for m in MS:
        rs = cell(m, "A", "N")
        si = sum(r["interpolates"] for r in rs) / len(rs)
        sf = sum(r["factorises"] for r in rs) / len(rs)
        both = [r for r in rs if r["interpolates"] and r["factorises"]]
        vals = [float(r["E_u"] - r["M_m"] / 2) for r in both]
        n, mean, sd, lo, hi = stats(vals)
        if n < 2:
            undefined4.append(m)
            out.append(f"| {m} | {si:.3f} | {sf:.3f} | {len(both)/len(rs):.3f} ({n}) | {'—' if mean is None else f'{mean:+.6f}'} | — | undefined (n<2) | — |")
            continue
        c = contains(lo, hi, 0.0)
        ok4 &= c
        out.append(f"| {m} | {si:.3f} | {sf:.3f} | {len(both)/len(rs):.3f} ({n}) | {mean:+.6f} | {sd:.6f} | [{lo:+.6f}, {hi:+.6f}] | {'yes' if c else 'NO'} |")
    P[4] = ok4
    P["4undef"] = undefined4

    out.append("\nFor comparison only (not a prediction): arm A, learner N, all 200 seeds, and on seeds that interpolate but do not factorise.\n")
    out.append("| m | subset | n | mean E_u − M_m/2 | 99% interval |")
    out.append("|---|---|---|---|---|")
    for m in MS:
        rs = cell(m, "A", "N")
        for name, sub in [("all", rs), ("interpolates, not factorises", [r for r in rs if r["interpolates"] and not r["factorises"]])]:
            vals = [float(r["E_u"] - r["M_m"] / 2) for r in sub]
            n, mean, sd, lo, hi = stats(vals)
            if n < 2:
                out.append(f"| {m} | {name} | {n} | — | — |")
            else:
                out.append(f"| {m} | {name} | {n} | {mean:+.6f} | [{lo:+.6f}, {hi:+.6f}] |")

    out.append("\n### Prediction 5 (control, learner C): E_u = 0 exactly on every seed\n")
    out.append("| m | seeds | seeds with E_u = 0 exactly |")
    out.append("|---|---|---|")
    ok5 = True
    for m in MS:
        rs = cell(m, "control", "C")
        z = sum(1 for r in rs if r["E_u"] == 0)
        ok5 &= (z == len(rs))
        out.append(f"| {m} | {len(rs)} | {z} |")
    P[5] = ok5

    out.append("\n### Verdicts\n")
    for k in [1, 2, 3, 4, 5]:
        out.append(f"- Prediction {k}: {'PASS' if P[k] else 'FAIL'}" + (f" (m without a defined interval: {P['4undef']})" if k == 4 and P['4undef'] else ""))
    print("\n".join(out))


if __name__ == "__main__":
    a = sys.argv[1:] or ["all"]
    if a[0] == "exact":
        cmd_exact()
    elif a[0] == "run":
        cmd_run([int(v) for v in a[1:]] or MS)
    elif a[0] == "analyse":
        cmd_analyse()
    elif a[0] in ("run2", "analyse2"):
        DATA_SEED_OFFSET = 2 * 10 ** 6
        PREFIX = "raw_run2"
        if a[0] == "run2":
            cmd_run([int(v) for v in a[1:]] or MS)
        else:
            cmd_analyse()
    elif a[0] == "all":
        cmd_exact()
        cmd_run(MS)
        cmd_analyse()
    else:
        sys.exit(__doc__)
