"""Read the frozen PC3 record, without running its learner. See COMBINE-PLAN.zh.md."""
import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
PC3 = "dd71186e702a27424bb511367c4f9849499e5ae2"
LEDGER = "empirical/synthetic/shared-relearning/joint/ledger.jsonl"
DIGEST = "f2119bb5a3a409c6952d4010d0d2bed5134cbcdd20cc18fb4bf16794638ce939"
PLAN = "956fbc8086c7b498404ab49f1d65c8a7a1ac7fb92c572ee13d83b35da6c1a09c"
SEEDS = range(1263301, 1263333)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def add(a, b, scale=1):
    return tuple(x + scale*y for x, y in zip(a, b, strict=True))


def volume_sq(rows):
    # Determinant of the Gram matrix, by unnormalised Gram-Schmidt.
    basis, det = [], Q(1)
    for v in rows:
        for u in basis:
            v = add(v, u, -dot(v, u)/dot(u, u))
        if not dot(v, v):
            return Q(0)
        det *= dot(v, v)
        basis.append(v)
    return det


def gram_bound(axes):
    det = volume_sq(axes)
    if not det:
        return Q(0)
    return det / sum(volume_sq(triple) for triple in itertools.combinations(axes, 3))


def factors(packet):
    p, m, _ = packet
    return add(p, m), add(p, m, -1)


def effect(packet, x):
    p, m, c = packet
    return c*(dot(p, x)**2 - dot(m, x)**2)/2


def residual(vector, exclusions):
    """Project to the common nullspace of the two chosen linear factors."""
    a, b = exclusions
    if dot(a, a):
        b = add(b, a, -dot(b, a)/dot(a, a))
    for u in (a, b):
        if dot(u, u):
            vector = add(vector, u, -dot(vector, u)/dot(u, u))
    return vector


def contrast(old, new):
    """Maximum absolute new response divided by |c| on old-zero unit inputs.

    On each branch the maximum is (|a.b| + sqrt(a.a b.b))/4. Test 0.01
    exactly. Also construct an independent rational witness direction.
    """
    passes, peak, attained = False, 0., Q(0)
    for kill in itertools.product(*(factors(q) for q in old)):
        a, b = [residual(u, kill) for u in factors(new)]
        ab, product = dot(a, b), dot(a, a)*dot(b, b)
        passes |= product >= max(0, Q(1, 25) - abs(ab))**2
        peak = max(peak, (float(abs(ab)) + math.sqrt(float(product)))/4)
        if not product:
            continue
        # Rational approximation to sqrt(a.a / b.b). Only the proposed
        # direction is rounded. The two zeros and new response are exact.
        ratio = dot(a, a) / dot(b, b)
        k = math.isqrt((ratio.numerator << 128) // ratio.denominator)
        x = add(a, b, Q(k if ab >= 0 else -k, 1 << 64))
        require(all(effect(q, x) == 0 for q in old), "old prediction differs")
        attained = max(attained, abs(effect(new, x)/new[2])/dot(x, x))
    require(abs(float(attained) - peak) < 1e-12, "contrast computation")
    return passes, attained


def packet(table, key):
    p, m, c = table[key]
    raw = json.dumps([[p, m, c]], separators=(",", ":"), allow_nan=False).encode()
    require(hashlib.sha256(raw).hexdigest() == key, "packet identity")
    require(len(p) == len(m) == 16, "packet size")
    return tuple(map(Q, p)), tuple(map(Q, m)), Q(c)


def reached(panel, side, cut):
    """Check the actual first handoff, including authorization before use."""
    first = [panel["legs"][i] for i in panel["first"]]
    a, b = first[side], first[1-side]
    name = ("cutL", "cutR")[side] if cut else "joint"
    r = panel["legs"][panel["arms"][name]["second"][side]]
    require(a["side"] == side and b["side"] == 1-side and a["t"] == b["t"] == 0, "order")
    if a["stop"] != "paid":
        require(r is a, "restarted")
        return None
    require((r["cash"], r["side"], r["t"], r["request"]) ==
            (a["left"], side, 30, "cut" if cut else "combine"), "second leg")
    if not r["bills"]:
        require("start" not in r, "used unpaid record")
        return None
    require(r["fees"] == ["build", "check", "channel"] and r["probe"] == 24
            and r["cash"] >= 792000 and a["steps"] == 30, "unpaid sample")
    require((r["own"], r["offer"]) == (a["output"], "" if cut else b["output"]), "source")
    require(not r["offer"] or b["stop"] == "paid", "undelivered")
    require(r["bills"][0][2] == (6 if r["start"] else 4), "width")
    require((r["steps"] > 30) == (r["cash"] - 792000 >= r["bills"][0][0]), "first payment")
    return r


def side_result(panel, side):
    a, b = (reached(panel, side, cut) for cut in (False, True))
    r = dict(old="no-paid-row", new="no-comparable-triple", cost="not-comparable", paid=False)
    if a is None:
        return r
    r["paid"] = a["steps"] > 30
    if b and a["bills"][0][2] == b["bills"][0][2] == 6:
        d = a["bills"][0][0] - b["bills"][0][0]
        r.update(cost="lower" if d < 0 else "higher" if d else "tie", difference=d)
    if not a["own"] or not a["offer"]:
        r["old"] = ("both-missing" if not a["own"] and not a["offer"] else
                    "missing-offer" if a["own"] else "missing-own")
        return r
    old = [packet(panel["packets"], a[k]) for k in ("own", "offer")]
    if not all(q[2] for q in old):
        r["old"] = "zero-scale"
        return r
    bound = gram_bound(old[0][:2] + old[1][:2])
    r.update(old="robust" if bound > Q(4, 10**12) else "not-certified", bound=bound)
    if a["start"]:
        q = packet(panel["packets"], a["start"])
        if not q[2]:
            r["new"] = "zero-scale"
        else:
            yes, lower = contrast(old, q)
            r.update(new="split" if yes else "below", witness=lower)
    return r


def display(r):
    w = f"{float(r['witness']):.6f}" if "witness" in r else r["new"]
    return f"{r['old']} {w} {r.get('difference', '-')} {'used' if r['paid'] else 'stopped'}"


def run():
    require(hashlib.sha256((HERE / "COMBINE-PLAN.zh.md").read_bytes()).hexdigest() == PLAN, "plan")
    raw = subprocess.check_output(["git", "show", f"{PC3}:{LEDGER}"], cwd=HERE)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "ledger")
    data = {}
    for seed, line in zip(SEEDS, raw.splitlines(), strict=True):
        row = json.loads(line)
        require(row["seed"] == seed, "seed")
        data[seed] = [side_result(row, side) for side in (0, 1)]
        print(seed, *(display(r) for r in data[seed]), sep=" | ")
    rows = [r for pair in data.values() for r in pair]
    for key in ("old", "new", "cost"):
        print(key, dict(Counter(r[key] for r in rows)))
    for name in ("bound", "witness"):
        values = [r[name] for r in rows if name in r]
        if values:
            print(name, len(values), float(min(values)), float(max(values)))
    eligible = [r for r in rows if "bound" in r]
    two = [s for s in SEEDS if all(r["new"] == "split" for r in data[s])]
    three = [s for s in two if all(r["cost"] == "lower" for r in data[s])]
    print("1", bool(eligible) and all(r["old"] == "robust" for r in eligible))
    print("2", len(two), two)
    print("3", len(three), three)
    print("both paid", [s for s in SEEDS if all(r["paid"] for r in data[s])])


if __name__ == "__main__":
    run()
