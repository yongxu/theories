"""A second review on the carried program, using the unspent part of the same account."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

from meeting import actual, require
from study_return import HERE, PAIRS, digest, pool, study
import numpy as np
import wire

PIN = "e2a3def5809763d99bd0b3ad438e5f220e53587fed165aa9374fb292f8581a88"
THIRD = "e8124726dba163a0f1e2727f9a948fac0371bcc1269eba48d1570928b3302893"


class Next(pool.Device):
    def deck(self, k):
        return super().deck(k+100)


def examine(key, entry):
    funds, letter = entry["extra"]["end"], entry["E"]["report"].encode()
    require(funds >= 320, "insufficient funds")
    result = {}
    for world, expected in (("mix","keep"), ("mixflip","flip")):
        device = Next(key)
        run = study.live(device, False, "three", "E", world, funds, letter)
        x, y, directions, _, _ = device.unseen(world, False)
        prev = wire.act(letter, x, y, directions)
        chosen = wire.act(run["report"].encode(), x, y, directions)
        changed = int(np.count_nonzero(prev != chosen))
        require(pool.block_hash(chosen) == run["later"]["choices"], "assessment mismatch")
        run.update(previous=pool.block_hash(prev), changed=changed,
                   passed=run["action"] == expected and run["Q"] > 0.2025
                   and (changed > 0) == (expected == "flip"))
        result[world] = run
    result["both"] = all(result[w]["passed"] for w in ("mix","mixflip"))
    return result


def review(t, block, f, cache):
    carried = {tuple(a["pair"]) for a in block["arrivals"]}
    counts = Counter()
    hits = []
    for lost in range(4):
        for k, pair in enumerate(PAIRS):
            r = actual(tuple(f), lost, *pair, (0,1,1,0), (1,0,0,1))
            counts.update(queries=1, reached=int(r is not None), missing=int(pair not in carried))
            if r is None or pair not in carried:
                continue
            counts["withLetter"] += 1
            entry = t["continued"][k]
            if entry["extra"]["end"] < 320:
                continue
            counts["funded"] += 1
            if k not in cache:
                cache[k] = examine(t["initial"][k]["key"], entry)
            result = cache[k]
            for w in ("mix","mixflip"):
                counts[w] += int(result[w]["passed"])
            if result["both"]:
                hits.append((lost, *pair))
    counts["both"] = len(hits)
    return dict(counts=counts, hits=hits)


def run():
    source = HERE/"permute.json.gz"
    require(digest(HERE/"REVIEW.zh.md") == PIN and digest(source) == THIRD, "drift")
    totals = {k: Counter() for k in ("new","old","fixed")}
    trials, events = [], {"beyond": [], "restores": []}
    with gzip.open(source) as data:
        upstream = json.load(data)
    for t in upstream["trials"]:
        cache, blocks = {}, []
        for b in t["blocks"]:
            arms = {k: review(t,b,f,cache) for k,f in
                    (("new",b["new"]), ("old",b["old"]), ("fixed",[1,2,3,0]))}
            for k, result in arms.items():
                totals[k].update(result["counts"])
            new, old = (set(arms[k]["hits"]) for k in ("new","old"))
            switches = []
            for x, test in zip(b["control"]["switches"], b["tests"], strict=True):
                require(x["pair"] == test["pair"], "pair order")
                if not x["beyond"] and not x["restores"]:
                    continue
                changed = review(t,b,test["removed"],cache)
                switches.append(dict(pair=x["pair"], arm=changed))
                reverted = set(changed["hits"])
                for direction, valid in (("beyond", new-old-reverted),
                                         ("restores", (old & reverted)-new)):
                    for z in x[direction]:
                        if tuple(z) in valid:
                            events[direction].append([t["seed"], b["lost"], x["pair"], z])
            blocks.append(dict(lost=b["lost"], arms=arms, switched=switches,
                               opened=sorted(new-old), closed=sorted(old-new)))
        trials.append(dict(seed=t["seed"], blocks=blocks,
                           results=[cache.get(i) for i in range(len(PAIRS))]))
    verdicts = dict(F1=all(events.values()), F2=totals["new"]["both"] > totals["old"]["both"])
    return dict(protocol=PIN, source=THIRD, trials=trials,
                summary=dict(totals=totals, events=events, verdicts=verdicts))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("x", encoding="utf8") as out:
        data = run()
        out.write(json.dumps(data, sort_keys=True, separators=(",",":"), allow_nan=False)+"\n")
    print(json.dumps(data["summary"], ensure_ascii=False))
