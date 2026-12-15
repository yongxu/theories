"""Preregistered continuation of the repository's three-outcome learning trial."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import sys

from meeting import (access, actual, best_reply, decide, pairs, plans, require,
                     robust, orbit)

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[3] / "empirical/synthetic/inquiry-inheritance/alignment"
sys.path.insert(0, str(OLD))
import pool
import study
import induce
import numpy as np

N = 4
PAIRS = pairs(N)
ARMS = ("own", "balanced", "fixed", "arranged")
PROTOCOLS = {
    "PLAN.zh.md": "30f57110baf0b4d5afb7b24f07ff068ac268d919432dad0cc55999d66f9f4d29",
    "RETURN.zh.md": "62169349bc1d82a58a3f96cf8f26bf23cd5f9b90348d57a9ace29e9ae7157072",
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ticks(value):
    return round(1_000_000 * value)


def compare(f, scores):
    return [scores[min(i, j), max(i, j)] for i, j in enumerate(f)]


def prepare(seed):
    initial = {}
    for i, j in PAIRS:
        key = 1526000 + 100*seed + 10*i + j
        c = study.live(pool.Device(key), False, "three", "C", "stay", pool.START, None)
        initial[i, j] = dict(key=key, C=c)
    # No device, seed, assessment or future readings at this boundary.
    return initial, {pair: ticks(data["C"]["evidence"]["score"])
                     for pair, data in initial.items()}


def follow(initial):
    device = pool.Device(initial["key"])
    c = initial["C"]
    d = study.live(device, False, "three", "D", "mix", c["end"], c["report"].encode())
    e = study.live(device, False, "three", "E", "mix", d["end"], d["report"].encode())
    extra = None
    if e["end"] >= 256:
        rows = device.pair(90, "mix", False, "three", 0, 256)
        extra = dict(paid=256, end=e["end"]-256, digest=pool.block_hash(*rows),
                     new=ticks(induce.quality(e["report"].encode(), rows)),
                     old=ticks(induce.quality(c["report"].encode(), rows)))
    return dict(D=d, E=e, extra=extra)


def opportunities(f):
    return {(lost, a, b) for lost, row in enumerate(access(f))
            for (a, b), hops in zip(PAIRS, row, strict=True) if hops}


def returned(f, scores, pair, extra):
    base = opportunities(f)
    out = {}
    for choice in ("new", "old"):
        g = best_reply({**scores, pair: extra[choice]}, N) if extra else f
        later = opportunities(g)
        out[choice] = dict(plan=g, opened=sorted(later-base), closed=sorted(base-later))
    return out


def branch(f, scores, initial, cache, feedback=False):
    """Only executed calls unlock the per-pair continuation. Each call is a separate fork."""
    calls = []
    for lost in range(N):
        for k, pair in enumerate(PAIRS):
            a, b = pair
            # One reproducible representative. audit_clocks checks all representatives.
            result = actual(f, lost, a, b, (1, 0, 1, 0), (1, 1, 0, 0))
            call = dict(lost=lost, pair=pair, hops=access(f)[lost][k],
                        extended=False, strict=False)
            calls.append(call)
            if result is None:
                continue
            if pair not in cache:
                cache[pair] = follow(initial[pair])
            rec = cache[pair]
            d, e = rec["D"], rec["E"]
            extended = d["action"] == "extend" and e["action"] == "keep"
            call.update(route=result.route, slot=result.slot, extended=extended,
                        strict=extended and d["Q"] > 0.2025)
            if feedback:
                call["feedback"] = returned(f, scores, pair, rec["extra"])
    return dict(plan=f, scores=compare(f, scores), calls=calls)


def trial(seed):
    initial, scores = prepare(seed)
    cache = {}
    choices = decide(scores, N)
    arms = {name: branch(f, scores, initial, cache, name == "own")
            for name, f in choices.items()}
    options = []
    for f in plans(N):
        values = compare(f, scores)
        options.append([f, sum(values), len(opportunities(f)),
                        [x-y for x, y in zip(arms["own"]["scores"], values, strict=True)]])
        require(robust(f) == orbit(f), "criterion")
    return dict(seed=seed, pairs=PAIRS, initial=list(initial.values()),
                continued=[cache.get(pair) for pair in PAIRS], options=options, arms=arms)


def summarize(trials):
    totals = {key: Counter() for key in ARMS}
    tests, feedback = Counter(), Counter()
    examples = {}
    for t in trials:
        arms = t["arms"]
        for name, arm in arms.items():
            for c in arm["calls"]:
                h = c["hops"]
                totals[name].update(requests=1, reached=int(bool(h)), direct=int(h == 1),
                                    byTwo=int(0 < h <= 2), extended=int(c["extended"]),
                                    strict=int(c["strict"]))
        own, fixed, opt = (arms[name] for name in ("own","fixed","arranged"))
        tests["lossSeeds"] += int(any(not c["hops"] for c in own["calls"]))
        tests["tradeSeeds"] += int(sum(opt["scores"]) > sum(fixed["scores"]) and
                                   any(x < y for x, y in zip(opt["scores"], own["scores"], strict=True)))
        tests["improvedSeeds"] += int(any(y["strict"] and not x["strict"]
                                          for x, y in zip(own["calls"], opt["calls"], strict=True)))
        for c in own["calls"]:
            if "feedback" not in c:
                continue
            r = c["feedback"]
            new, old = r["new"], r["old"]
            additional = [x for x in new["opened"] if x not in old["opened"] and
                          set(x[1:])-set(c["pair"])]
            disjoint = [x for x in additional if not set(x[1:]) & set(c["pair"])]
            for metric, events in (("opens", new["opened"]), ("closes", new["closed"]),
                                   ("beyondOld", additional), ("bothOthers", disjoint)):
                feedback[metric] += int(bool(events))
                if events and metric not in examples:
                    examples[metric] = [t["seed"],c["lost"],c["pair"],events[0]]
    tests["added"] = totals["arranged"]["strict"] - totals["own"]["strict"]
    return dict(totals=totals, tests=tests, feedback=feedback, examples=examples,
                verdicts=dict(P1=tests["lossSeeds"] >= 12, P2=tests["added"] >= 96,
                              P3=tests["tradeSeeds"] >= 8,
                              R1=min(feedback["opens"],feedback["closes"]) > 0,
                              R2=feedback["beyondOld"] > 0))


def run():
    for name, pin in PROTOCOLS.items():
        require(digest(HERE / name) == pin, name, "protocol drift")
    trials = [trial(i) for i in range(16)]
    return dict(protocols=PROTOCOLS, numpy=np.__version__,
                upstream={name: digest(OLD/name) for name in
                          ("pool.py","wire.py","study.py","induce.py")},
                trials=trials, summary=summarize(trials))


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    with dest.open("x", encoding="utf8") as out:
        data = run()
        out.write(json.dumps(data, sort_keys=True, separators=(",",":"), allow_nan=False)+"\n")
    print(json.dumps(data["summary"], indent=2, sort_keys=True))
