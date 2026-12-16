"""Out-of-sample assignment control. Exact integer deltas and rational means."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
import json
from math import factorial
from pathlib import Path
import sys

from meeting import best_reply, require
from study_return import HERE, PAIRS, N, digest, opportunities, ticks
from together import trial, summarize

PIN = "7cb69fb8d2a47fe4fc6a852daec035b298ed4e631dec7a502e13f12c1a1e2889"


def symmetric(block):
    """One record per arrival, retaining both signs and individual destinations."""
    new, old = (opportunities(tuple(block[k])) for k in ("new", "old"))
    out = []
    for test in block["tests"]:
        removed, alone, reference = (opportunities(tuple(test[k])) for k in
                                     ("removed", "alone", "reference"))
        pair = test["pair"]

        def others(cases):
            return sorted(z for z in cases if not set(pair).intersection(z[1:]))

        opens = others((new - removed) - (alone - reference))
        shuts = others((removed - new) - (reference - alone))
        out.append(dict(pair=pair, opens=opens, shuts=shuts,
                        beyond=sorted(set(opens)-old), restores=sorted(set(shuts)&old)))
    return out


def counts(trials):
    total = Counter()
    first = {}
    for t in trials:
        for key in ("opens", "shuts", "beyond", "restores"):
            hits = [(t["seed"], b["lost"], r["pair"], r[key])
                    for b in t["blocks"] for r in symmetric(b) if r[key]]
            total[key+"Seeds"] += int(bool(hits))
            total[key+"Pairs"] += len(hits)
            total[key+"Calls"] += sum(len(x[3]) for x in hits)
            if hits:
                first.setdefault(key, hits[0])
    return dict(counts=total, first=first)


def compare(prior, block):
    arrivals = block["arrivals"]
    base = {**prior, **{tuple(a["pair"]): a["old"] for a in arrivals}}
    delta = [a["new"]-a["old"] for a in arrivals]
    hist = Counter()
    for index, order in enumerate(permutations(delta)):
        scores = base.copy()
        for a, amount in zip(arrivals, order, strict=True):
            scores[tuple(a["pair"])] += amount
        chosen = best_reply(scores, N)
        if index == 0:
            require(chosen == block["new"], "identity permutation")
        hist[len(opportunities(chosen))] += 1
    require(hist.total() == factorial(len(arrivals)), "missing permutations")
    mean = Fraction(sum(k*v for k,v in hist.items()), hist.total())
    return dict(histogram=sorted(hist.items()), mean=str(mean),
                observed=len(opportunities(block["new"])), baseline=len(opportunities(block["old"])),
                switches=symmetric(block))


def run():
    require(digest(HERE/"PERMUTE.zh.md") == PIN, "changed protocol")
    trials = [trial(i) for i in range(40,56)]
    delta = []
    for t in trials:
        prior = {p: ticks(c["C"]["evidence"]["score"])
                 for p, c in zip(PAIRS, t["initial"], strict=True)}
        for b in t["blocks"]:
            b["control"] = compare(prior, b)
        difference = sum(b["control"]["observed"]-Fraction(b["control"]["mean"])
                         for b in t["blocks"])
        delta.append(difference)
        t["difference"] = str(difference)
    result = counts(trials)
    replication = summarize(trials)
    wins = sum(d > 0 for d in delta)
    result.update(wins=wins, ties=delta.count(0), difference=str(sum(delta)),
                  replication=replication["counts"],
                  verdicts=dict(M1=wins >= 9 and sum(delta) > 0,
                                M2=result["counts"]["beyondSeeds"] > 0,
                                M3=replication["verdicts"]["T3"]))
    return dict(protocol=PIN, trials=trials, summary=result)


if __name__ == "__main__":
    with Path(sys.argv[1]).open("x", encoding="utf8") as out:
        data = run()
        out.write(json.dumps(data, sort_keys=True, separators=(",",":"), allow_nan=False)+"\n")
    print(json.dumps(data["summary"], indent=2, sort_keys=True))
