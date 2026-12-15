"""Account for each paired query using proof/Opportunity.lean. Post hoc, no training."""
import argparse
from collections import Counter, defaultdict
import gzip
import itertools
import json
from pathlib import Path
import random

HERE = Path(__file__).resolve().parent


def require(ok, *msg):
    if not ok:
        raise ValueError(msg)


def slot(p, o, apart, pay_p, pay_o, a, b):
    """No inference about the observer's knowledge beyond the actual transcript."""
    require(apart or a == b, "different action with identical information", p, o, a, b)

    def bound(x, y, different):
        if different:
            return max(x) + max(y)
        return max(x[0]+y[0], x[1]+y[1])

    base = bound(p, o, False)
    available = bound(p, o, apart)
    funded = bound(p if pay_p else (0, 0), o if pay_o else (0, 0), apart)
    actual = p[a]*pay_p + o[b]*pay_o
    require(available >= base and available >= funded >= actual, "invalid payoff bounds")
    require((available > base) == (apart and (p[0]-p[1])*(o[0]-o[1]) < 0), "conflict")
    return base, available-base, available-funded, funded-actual, actual


def exhaustive():
    for args in itertools.product(itertools.product(range(3), repeat=4),
                                  itertools.product((False, True), repeat=5)):
        scores, (apart, i, j, a, b) = args
        if apart or a == b:
            x, y, z, u, v = slot(scores[:2], scores[2:], apart, i, j, a, b)
            require(x+y == z+u+v, args)


def payoff(triple, outgoing):
    if not triple or not outgoing:
        return (0, 0), (0, 0)
    (a, b), x, y = triple
    return (tuple((a+b+c+d) % 2 for c, d in (x, y)),
            tuple(int((a > b) != (c > d)) for c, d in (x, y)))


def charge(account, pairs, phase, same, views):
    # Only a distinct delivered symbol, including missing, can separate two paths.
    # Receipts in this phase are not visible until the next phase.
    for k, ds in pairs:
        a, b = (v[k] for v in views)
        i, j = a[2] != -1, b[2] != -1
        # No candidate when the pool is short. Both return zero in that case.
        left, right = max(0, a[0]), max(0, b[0])
        base, room, missed, unused, actual = slot(*ds, not same, i, j, left, right)
        require(actual == int(a[2] == 1) + int(b[2] == 1), k)
        key = [base, room, missed, unused, actual]
        for n, value in zip(("base", "room", "missed", "unused", "actual"), key):
            account[phase][n] += value


def account(requests, trajectories, totals, second=False):
    p = len(requests)
    starts = (0, p//3, 2*p//3, p)
    earlier = [(("PP", "PO")), (("OP", "OO"))] if second else [("P", "O")]
    for sites in earlier:
        views = [trajectories[k] for k in sites]
        same = True
        for s, phase in enumerate(("start", "middle", "end")):
            steps = range(starts[s], starts[s+1])
            if s == 0 and second:
                require(views[0][:p//3] == views[1][:p//3], "mismatched prefix")
                continue
            ds = [(k, payoff(requests[k][3], requests[k][1])) for k in steps]
            charge(totals, ds, phase, same, views)
            same = same and all(views[0][k][3] == views[1][k][3] for k in steps)


def aggregate(results):
    for rows in results.values():
        rows["total"] = dict(sum(rows.values(), Counter()))
        for row in rows.values():
            require(row["base"] + row.get("room", 0) ==
                    row.get("missed", 0) + row.get("unused", 0) + row["actual"], row)
    return results


def groups():
    return defaultdict(lambda: defaultdict(Counter))


def outward(path):
    results = groups()
    for part in ("ledger", "turn"):
        second = part == "turn"
        with gzip.open(path / (part + ".jsonl.gz")) as source:
            for line in source:
                d = json.loads(line)
                for arm, tracks in d["traces"].items():
                    account(d["requests"], tracks, results[d.get("view", "turn")+"/"+arm], second)
    trial, turn = [json.loads((path / x).read_text()) for x in ("score.json", "turn.json")]
    for key, phases in results.items():
        view, arm = key.split("/")
        for phase, row in phases.items():
            if view == "turn":
                val = turn["sum"][arm][phase]
                limit = turn["bound"][phase]
            else:
                block = trial["totals"][view]
                val = sum(block[arm][site][phase]["found"] for site in "PO")
                limit = block["common"]["rotate"][phase]["found"]
            require(row["actual"] == val and row["base"] == limit, key, phase)
    return aggregate(results)


def expand(four):
    """Read choice, status id, measured bit, and signal actually delivered."""
    require(all(len(s) == 23 for s in four), "width")
    return [tuple(-1 if x == "-" else int(x) for x in fields) for fields in zip(*four)]


def inward(path, crossed):
    # Rebuild sample pools from the split without importing PyTorch.
    import numpy as np
    results, schedules = groups(), {}
    with gzip.open(crossed / "comparison.json.gz") as f:
        summary = json.load(f)["seeds"]
    for k in summary:
        seed = int(k)
        with np.load(path / f"{seed}.npz", allow_pickle=False) as z:
            allowed = set(z["order"][400:].tolist())
        for i in range(6150101, 6150229):
            rng = random.Random(i)
            order = list(range(23))
            rng.shuffle(order)
            req = []
            for r in order:
                ok = rng.randrange(8) != 0
                reply = rng.randrange(8) != 0
                pool = [(a, (r-a) % 23) for a in range(23) if 23*a+(r-a) % 23 in allowed]
                draw = random.Random(i*1000+r).sample(pool, 3) if len(pool) >= 3 else ()
                req.append((r, ok, reply, draw))
            schedules[seed, i] = req
    seen = set()
    with gzip.open(crossed / "decisions.jsonl.gz") as f:
        for line in f:
            seed, name, i, arms = json.loads(line)
            require((seed, name, i) not in seen, "duplicate")
            seen.add((seed, name, i))
            key = f"{seed}/{name}"
            tracks = {k: expand(arms["live"][k]) for k in "PO"}
            account(schedules[seed, i], tracks, results[key])
    require(len(seen) == 128 * sum(len(x["results"]) for x in summary.values()), "incomplete")
    for key, phases in results.items():
        seed, view = key.split("/")
        b = summary[seed]["results"][view]
        for phase, costs in phases.items():
            actual = sum(b["live"][s][phase]["found"] for s in "PO")
            baseline = b["common"]["rotate"][phase]["found"]
            require(costs["actual"] == actual and costs["base"] == baseline, key, phase)
    return aggregate(results)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data", type=Path, default=HERE)
    ap.add_argument("--outward-only", action="store_true")
    args = ap.parse_args()
    exhaustive()
    report = {"outward": outward(HERE/"outward")}
    if not args.outward_only:
        report["joined"] = inward(args.data/"fits", args.data/"crossed")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
