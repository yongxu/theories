"""A new cohort. Three scheduled windows, no double booking. See TOGETHER.zh.md."""
from collections import Counter
import json
from pathlib import Path
import sys

from meeting import actual, best_reply, require
from study_return import (prepare, follow, digest, opportunities, PAIRS, N, HERE)

PIN = "6aa38e90b328ca2c408fb737b8e025eb0cb4a53af0cd1ce632bf7be05b8ff37c"
WINDOWS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def block(f, lost, scores, initial, cache):
    # Pay from six independent pots. The only shared constraint is the timetable.
    arrivals = {}
    for tick, window in enumerate(WINDOWS):
        require(sorted(i for pair in window for i in pair) == list(range(N)), "overlap")
        for a, b in window:
            r = actual(f, lost, a, b, (1, 0, 1, 0), (1, 1, 0, 0))
            if r is None:
                continue
            pair = (a, b)
            if pair not in cache:
                cache[pair] = follow(initial[pair])
            rec = cache[pair]
            require(rec["extra"] is not None, "unfunded", pair)
            arrivals[pair] = dict(pair=pair, tick=tick, route=r.route, slot=r.slot,
                                  paid=rec["D"]["n"] + rec["E"]["n"] + rec["extra"]["paid"],
                                  new=rec["extra"]["new"], old=rec["extra"]["old"])

    def choose(used, fresh):
        update = {p: arrivals[p]["new" if p in fresh else "old"] for p in used}
        return best_reply({**scores, **update}, N)

    all_seen = set(arrivals)
    new = choose(all_seen, all_seen)
    old = choose(all_seen, set())
    roster = tuple(min((j for j in range(N) if tuple(sorted((i,j))) in arrivals),
                       default=f[i]) for i in range(N))
    yes, before = opportunities(new), opportunities(old)
    tests = []
    for pair in sorted(arrivals):
        alone, reference = choose([pair], {pair}), choose([pair], set())
        removed = choose(all_seen, all_seen-{pair})
        unique = yes - opportunities(removed)
        single = opportunities(alone) - opportunities(reference)
        witnesses = sorted(z for z in unique-single if not set(z[1:]) & set(pair))
        tests.append(dict(pair=pair, removed=removed, alone=alone, reference=reference,
                          witnesses=witnesses, alsoBeyondAllOld=sorted(set(witnesses)-before)))
    return dict(lost=lost, initial=f, arrivals=list(arrivals.values()), new=new, old=old,
                roster=roster, opened=sorted(yes-before), closed=sorted(before-yes), tests=tests)


def trial(seed):
    prior, scores = prepare(seed)
    f = best_reply(scores, N)
    cache = {}
    blocks = [block(f, lost, scores, prior, cache) for lost in range(N)]
    return dict(seed=seed, initial=list(prior.values()), pairs=PAIRS,
                continued=[cache.get(p) for p in PAIRS], blocks=blocks)


def summarize(trials):
    counts = Counter()
    examples = {}
    for t in trials:
        t1 = t2 = False
        for b in t["blocks"]:
            def calls(key):
                return opportunities(tuple(b[key]))
            new, old = calls("new"), calls("old")
            t1 |= bool(new-old and old-new)
            single = any(opportunities(tuple(u["alone"])) != opportunities(tuple(u["reference"]))
                         for u in b["tests"])
            counts.update(changed=int(new != old), distinctFromRoster=int(new != calls("roster")),
                          distinctFromInitial=int(new != calls("initial")), anySingle=int(single),
                          onlyTogether=int(new != old and not single),
                          opened=len(new-old), closed=len(old-new), arrivals=len(b["arrivals"]))
            for key in ("initial","new","old","roster"):
                counts[key] += len(calls(key))
            for u in b["tests"]:
                for key in ("witnesses", "alsoBeyondAllOld"):
                    if u[key]:
                        counts[key] += 1
                        examples.setdefault(key,[t["seed"], b["lost"], u["pair"], u[key][0]])
                t2 |= bool(u["witnesses"])
        counts["bothSeeds"] += int(t1)
        counts["disjointSeeds"] += int(t2)
    return dict(counts=counts, examples=examples,
                verdicts=dict(T1=counts["bothSeeds"] >= 8, T2=counts["disjointSeeds"] > 0,
                              T3=counts["onlyTogether"] >= 32))


def run():
    require(digest(HERE/"TOGETHER.zh.md") == PIN, "protocol drift")
    trials = [trial(i) for i in range(20,36)]
    return dict(protocol=PIN, trials=trials, summary=summarize(trials))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("x",encoding="utf8") as out:
        data = run()
        out.write(json.dumps(data, sort_keys=True, separators=(",",":"), allow_nan=False)+"\n")
    print(json.dumps(data["summary"], indent=2, sort_keys=True))
