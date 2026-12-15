"""Check every live decision against the frozen ledger.

Shares the source inputs and the scalar legacy decoder. Uses neither the
participant, the live simulator, the environment extensions nor the graders.
No reconstruction of the earlier learner, or proof of randomness, here.
"""
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
import heir
import source

S = 1024
TOL = 1e-10
MODES = ("local", "steady", "global")
ARMS = ("try", "quiet", "keep", "global", "past", "shuffled", "clock", "masked", "normal")


def require(ok, *reason):
    if not ok:
        raise ValueError(reason)


def check_close(a, b):
    require(abs(a-b) < TOL, a, b)


def settings(r):
    seed = r["seed"]
    base = source.Bench(seed)
    def draw(i):
        return np.random.default_rng([seed, 20261215, 115, i])
    rng = draw(0)
    axis = int(rng.choice(sorted(set(range(32, 40))-{base.cue})))
    cut = float(rng.uniform(-.4, .4))
    at = int(rng.integers(32, 97))
    require([axis, cut, at] == [r[k] for k in ("axis", "cut", "at")], "environment")
    get = heir.compile_word(r["word"].encode("ascii"))
    data = []
    for i, n in enumerate([256, 16, 128], 1):
        rng = draw(i)
        x = source.settings(rng, n, i != 2)
        if i == 3:
            u = np.repeat(x, 2, axis=0)
            u[1::2, axis] = -x[:, axis]
            x = u
        a, b = [.94*np.tanh(x[:, 16*j:16*(j+1)] @ w) for j, w in enumerate(base.axes)]
        b *= base.sign*np.where(x[:, base.cue] <= base.threshold, 1, -1)
        ux, uy = rng.random((len(x), 2)).T
        y = np.where((2*ux < 1+a) == (2*uy < 1+b), 1, -1)
        f = np.array([get(row) for row in x.tolist()])
        data.append((x, y, a*b, f))
    for mode in MODES:
        out = []
        for i, (x, y, m, f) in enumerate(data):
            changed = (np.arange(len(x)) >= (at if i == 0 else 0)) & (
                (mode == "global") | ((mode == "local") & (x[:, axis] > cut)))
            v = 1-2*changed
            out.append((x, v*y, v*m, f))
        yield mode, out


def output(gate, x, f):
    axis, v, d = gate
    return f*np.where(x[:, axis] > v/S, -d, d)


def check_cut(gate, x, y, f, shifted, stats):
    """A different calculation: sum left from the left, right from the right."""
    if shifted:
        y = np.concatenate([y[-1:], y[:-1]])
    idx = np.argsort(x.T, axis=1, kind="stable")
    prod = (y*f)[idx]
    left = prod.cumsum(axis=1)
    right = prod[:, ::-1].cumsum(axis=1)[:, ::-1]
    scores = left[:, 5:-6]-right[:, 6:-5]
    best = np.max(abs(scores))
    winners = np.argwhere(abs(scores) >= best-TOL)
    if len(winners) > 1:
        stats["nearCut"] += 1
    axis, tick, d = gate
    require(d in (-1, 1), "direction")
    for g, k in winners:
        u, v = idx[g, k+5:k+7]
        mid = round(512*(float(x[u, g])+float(x[v, g])))
        if g == axis and tick == mid and d*scores[g, k] >= best-TOL:
            stats["cuts"] += 1
            return
    raise ValueError(("audit cut", gate, winners.tolist(), best))


def choose(x, y, f, gate=None):
    options = {"keep": f, "zero": np.zeros_like(f), "reverse": -f}
    if gate is not None:
        options["gate"] = output(gate, x, f)
    return min(options, key=lambda k: math.fsum((y-options[k])**2))


def audit_h(r, mode, a, stats, block):
    z = r[mode]["arms"][a]
    x, y, m, f = block
    room = min(r["start"])-81*512
    reserve = room >= 7*S and a not in ("quiet", "keep", "global")
    room -= 7*S*int(reserve)
    budget = 2*S*room+S-room%2
    raw = np.rint(f*S).astype(int).tolist()
    signed = y.tolist()
    acts, observed, evidence = [], [], []
    change = paid = accept = gate = None
    what = "keep"
    testing = False
    net = 0
    for j, t in enumerate(raw):
        if testing:
            if a != "normal":
                t = 32 if t > 0 else -32 if t < 0 else 0
        elif what == "zero":
            t = 0
        elif what == "reverse":
            t = -t
        elif what == "gate":
            k, cut, d = gate
            t *= d if x[j, k] <= cut/S else -d
        # Directly verify both affordability and maximality for the closest tick.
        n = abs(t)
        if 8*n*(2048+n) > budget:
            lo, hi = 0, n
            while hi-lo > 1:
                v = (lo+hi)//2
                if 8*v*(2048+v) <= budget:
                    lo = v
                else:
                    hi = v
            n = lo
        q = -n if t < 0 else n
        acts.append(q)
        earned = q*(2048*signed[j]-q)
        net += earned
        budget += earned
        require(budget >= 0, "unfunded")
        if testing:
            if not n:
                continue
            evidence.append(j)
            if len(evidence) == 48 and a not in ("masked", "global"):
                paid, gate = j+1, z["gate"]
                check_cut(gate, x[evidence], y[evidence], f[evidence], a=="shuffled", stats)
            if len(evidence) == 64:
                testing = False
                if a == "masked":
                    what = "keep"
                else:
                    ii = evidence[48:] if gate else evidence
                    accept = j+1
                    what = choose(x[ii], y[ii], f[ii], gate)
        elif change is None and a != "keep":
            if n:
                observed.append(j)
            if a == "clock":
                if j == 63:
                    what = "zero"
            elif n and len(observed) >= 32 and len(observed)%8 == 0:
                ii = observed[-32:]
                what = choose(x[ii], y[ii], f[ii])
            if what == "zero":
                change = j+1
                if a == "past" and reserve:
                    ii = observed[-32:]
                    gate = z["gate"]
                    check_cut(gate, x[ii], y[ii], f[ii], False, stats)
                    what = choose(x[ii], y[ii], f[ii], gate)
                    paid = accept = j+1
                else:
                    testing = a == "global" or (reserve and a != "quiet")
    expect = [change, paid, accept, len(evidence), what, gate, net]
    require(expect == [z[k] for k in ("start","search","accept","tried","used","gate","num")],
            "decision", a, expect, z)
    require(z["changed"] == (what in ("reverse", "gate")), "delivery")
    require(hashlib.sha256(np.array(acts, dtype="<i2").tobytes()).hexdigest()[:32] == z["trace"],
            "sequence", a)
    money = [v-(81+14*int(paid is not None))*512+round(Fraction(net, 2048)) for v in r["start"]]
    require(money == z["end"] and min(money) >= 0, "H closing")
    require(z["posted"] == (r["earned"] if min(money) >= 16384 else None), "mail")
    p = np.array(acts)/S
    improvement = m*m-(m-p)**2
    check_close(z["quality"], math.fsum(improvement)/256)
    check_close(z["last"], math.fsum(improvement[-64:])/64)
    stats["h"] += 1
    stats["rows"] += len(acts)
    return money, gate if what == "gate" else (-1 if what == "reverse" else 1), evidence


def audit_i(money, direction, stored, check, batch, stats):
    if min(money) < 65536:
        require(stored is None, "unfunded I")
        return
    x, y, _, f = check
    def revised(x, f):
        if isinstance(direction, int):
            return direction*f
        return output(direction, x, f)
    decision = choose(x, y, revised(x, f))
    require(("retire" if decision == "zero" else decision) == stored["action"], "I decision")
    x, y, m, f = batch
    t = np.rint(S*revised(x, f)).astype(np.int64)*{"zero":0, "keep":1, "reverse":-1}[decision]
    c, room = stored["scale"], min(money)-65536
    def cost(l):
        a = (abs(t)*l)//1024
        return int(np.sum(a*(2048+a)))
    bound = 2048*room+1024-room%2
    require(0 <= c <= 1024 and cost(c) <= bound and (c == 1024 or cost(c+1)>bound), "I risk")
    a = np.sign(t)*(abs(t)*c//1024)
    earned = round(Fraction(int(np.sum(a*(2048*y-a))), 2048))
    require(earned == stored["earned"] and [v-65536+earned for v in money] == stored["end"],
            "I closing")
    require(int(np.count_nonzero(a[::2]-a[1::2])) == stored["split"], "I split")
    check_close(stored["quality"], math.fsum(m*m-(m-a/S)**2)/256)
    stats["i"] += 1


def run():
    stats = Counter()
    with gzip.open(HERE/"day.jsonl.gz", "rt") as f, gzip.open(HERE.parent/"trials.jsonl.gz","rt") as g:
        for _ in range(4096):
            next(g)
        for ident, line, first in zip(range(1307001, 1308537), f, g, strict=True):
            r, old = json.loads(line), json.loads(first)
            ev = old["split"]
            before = ev["paths"][ev["actions"]["full"][-1]]
            require(r["seed"] == old["seed"] == ident, "order")
            require(r.get("start") == before["beforeH"], "funds")
            stats["roots"] += 1
            if not before["G"]:
                require(len(r)==1, "G")
                continue
            require(before["G"][1]==r["earned"], "report")
            stats["g"] += 1
            if min(r["start"]) < 81*512:
                mailed = min(r["start"]) >= 16384
                require(r["closed"] == [[v-16384*int(mailed) for v in r["start"]],
                        r["earned"] if mailed else None], "closed")
                continue
            for mode, (h, check, batch) in settings(r):
                rec = r[mode]
                f, m = batch[3], batch[2]
                require(rec["oldSplit"] == int(np.count_nonzero(f[::2]-f[1::2])), "G split")
                check_close(rec["ceiling"], math.fsum((m[::2]+m[1::2])**2)/512)
                trials = {}
                for a in ARMS:
                    try:
                        money, word, evidence = audit_h(r, mode, a, stats, h)
                        trials[a] = evidence
                        audit_i(money, word, rec["arms"][a]["I"], check, batch, stats)
                        if a == "try":
                            audit_i(money, 1, rec["prior"], check, batch, stats)
                    except Exception as e:
                        raise RuntimeError(ident, mode, a) from e
                stats["sameExposures/"+mode] += int(trials["try"]==trials["normal"])
            if ident%128 == 0:
                print(ident, file=sys.stderr, flush=True)
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(run()))
