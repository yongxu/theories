"""Reuse only the first round of auxiliary-score feedback. See REPLY.zh.md."""
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import random

from opportunities import require
from outward.experiment import (PAID, PHASES, SEEDS as ORDERS, choose, differences, learn,
                                prepare, ranges, review, schedule, trajectory)

HERE = Path(__file__).resolve().parent


def replay(site, order, requests, vectors, shuffle=False):
    p = len(requests)
    money = 4 * p // 3
    rows, weights = [], None
    for stage, times in enumerate(ranges(p)):
        for t in times:
            j = choose(t, vectors[t], weights)
            row, money = review(site, requests[t], p, j, money, send=stage == 0)
            rows.append(row)
        if stage == 0:
            arrivals = [t for t in times if rows[t].status == "arrived"]
            bits = [rows[t].bit for t in arrivals]
            if shuffle:
                random.Random(order * 1000 + 100).shuffle(bits)
            for t, bit in zip(arrivals, bits, strict=True):
                rows[t] = rows[t]._replace(received=bit)
                weights = learn("live", weights, vectors[t][rows[t].choice], bit)
    return rows


def compare(requests, vectors, order, site, archive, digits):
    traces = {arm: trajectory(arm, site, order, requests, vectors)
              for arm in ("live", "rotate", "shuffle")}
    for arm, trace in traces.items():
        require(digits(trace) == archive[arm][site], "archive mismatch", order, site, arm)
    once = replay(site, order, requests, vectors)
    shuffled = replay(site, order, requests, vectors, shuffle=True)
    for phase, times in zip(PHASES, ranges(len(requests)), strict=True):
        for t in times:
            new, old, rot, mixed = once[t], traces["live"][t], traces["rotate"][t], shuffled[t]
            require(new.status == mixed.status and (new.bit < 0) == (rot.bit < 0), "reach")
            if phase != "end":
                for a, b in ((new, old), (mixed, traces["shuffle"][t])):
                    require((a.choice, a.bit) == (b.choice, b.bit), "changed prefix")
                    if phase == "start":
                        require(a == b, "changed receipt")
            yield phase, dict(once=new.bit == 1, live=old.bit == 1, rotate=rot.bit == 1,
                              stop=(rot if phase == "end" else new).bit == 1,
                              shuffled=mixed.bit == 1, postage=new.status in PAID,
                              measured=new.bit >= 0, recovered=old.bit < 0 <= new.bit,
                              extra=old.bit < 0 and new.bit == 1, gain=old.bit == 0 and new.bit == 1,
                              loss=old.bit == 1 and new.bit == 0)


def report():
    # Load the original CPU model only for this replay. The chooser sees no raw labels.
    from bridge import P, SEEDS, data, digits, setup
    setup()
    entries = {}
    with gzip.open(HERE / "crossed" / "decisions.jsonl.gz") as source:
        for line in source:
            seed, view, order, arms = json.loads(line)
            if view == "aux":
                require((seed, order) not in entries, "duplicate")
                entries[seed, order] = arms
    totals = defaultdict(lambda: defaultdict(Counter))
    for seed in SEEDS:
        split, _, _, table = data(HERE / "fits", seed)
        held = set(split[400:].tolist())
        pools = [[(a, (r-a) % P) for a in range(P) if a*P+(r-a) % P in held] for r in range(P)]
        scores = prepare(table["teach"]["aux"].reshape(P, P, -1), P)
        for order in ORDERS:
            archive = entries.pop((seed, order))
            requests = schedule(order, P, pools)
            vectors = [differences(q.triple, scores) for q in requests]
            for site in "PO":
                for phase, row in compare(requests, vectors, order, site, archive, digits):
                    for key in (site, f"{seed}/{site}"):
                        totals[key][phase].update(row)
                        totals[key]["all"].update(row)
    require(not entries, "unexpected runs")
    return totals


if __name__ == "__main__":
    import sys
    from tempfile import TemporaryDirectory
    from verify import frozen_copy
    with TemporaryDirectory() as tmp:
        sys.path.insert(0, str(frozen_copy(Path(tmp) / "snapshot")))
        print(json.dumps(report(), indent=2))
