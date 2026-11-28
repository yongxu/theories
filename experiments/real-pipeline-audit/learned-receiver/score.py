"""AI-written. Check and count the unabridged records without access to policy code."""
from collections import Counter, defaultdict
import gzip
import json
from math import comb
from pathlib import Path
import sys

ARMS = ("learned", "keyed", "shuffled", "after_commit", "threshold", "deficit")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def count(rows):
    cells = defaultdict(dict)
    by_seed = defaultdict(dict)
    for row in rows:
        cohort, seed, arm = row["cohort"], row["seed"], row["arm"]
        require(arm not in by_seed[cohort, seed], "duplicate arm")
        before = tuple(i for phase, i in row["deliveries"] if phase == "prefix")
        final = tuple(i for phase, i in row["deliveries"] if phase == "final")
        require(final == (() if row["action"] == 2 else (row["action"],)), "delivery/decision mismatch")
        clk = row["clock_ns"]
        order = ["prefix_commit", "proposal", "packet_read", "choice", "slot_commit", "receiver_close"]
        if arm == "after_commit":
            order = ["prefix_commit", "proposal", "choice", "slot_commit", "packet_read", "receiver_close"]
        require(all(clk[a] < clk[b] for a, b in zip(order, order[1:])), "causal order")
        packet = row["packet"]
        require(row["receipt_query_bits"] == [2], "unequal receipt queries or payload")
        require(len(packet) == 2 and all(x in (0, 1) for x in packet), "receipt payload")
        require(all(i in before for i in range(2) if packet[i]), "spurious acknowledgement")
        if cohort == "timely":
            require(packet == [int(i in before) for i in range(2)], "missing timely acknowledgement")
        if cohort == "withheld":
            require(packet == [0, 0], "acknowledgement available too soon")
        expected = ( [0, 0] if arm in ("learned", "after_commit")
                     else packet[::-1] if arm == "shuffled" and row["swap"] else packet )
        require(row["seen"] == expected, "packet mismatch")
        changed = row["action"] != row["proposal"]
        if arm in ("learned", "after_commit"):
            require(not changed, "tap or late receipt affected choice")
        useful = len(set(final) - set(before))
        false_veto = int(changed and row["proposal"] < 2 and row["proposal"] not in before)
        unit = Counter({"served": len(set(before + final)), "missed": 2 - len(set(before + final)),
                        "useful_final": useful, "false_veto": false_veto, "final_sends": len(final),
                        "changed": int(changed), "receipt_queries": len(row["receipt_query_bits"]), "receipt_bits": sum(row["receipt_query_bits"])})
        target = cells[cohort].setdefault(arm, Counter())
        target.update(unit)
        by_seed[cohort, seed][arm] = (row, before, unit)
    checks = defaultdict(dict)
    example = None
    for (cohort, seed), group in by_seed.items():
        require(set(group) == set(ARMS), "missing arm")
        base, before, _ = group["learned"]
        if example is None and cohort == "timely" and group["keyed"][2]["useful_final"] > group["learned"][2]["useful_final"]:
            example = dict(group["keyed"][0])
        for row, pre, _ in group.values():
            require((row["submitted"], pre, row["packet"], row["proposal"], row["swap"]) ==
                    (base["submitted"], before, base["packet"], base["proposal"], base["swap"]), "unmatched case")
        for comparator in ARMS:
            delta = group["keyed"][2]["served"] - group[comparator][2]["served"]
            record = checks[cohort].setdefault(comparator, Counter({"wins": 0, "ties": 0, "losses": 0}))
            record["wins" if delta > 0 else "losses" if delta < 0 else "ties"] += 1
    for group in checks.values():
        for tally in group.values():
            n = tally["wins"] + tally["losses"]
            tally["p_one_sided"] = sum(comb(n, j) for j in range(tally["wins"], n + 1)) / 2**n
    for block, cohort in enumerate(("timely", "partial", "withheld")):
        require({s for c, s in by_seed if c == cohort} == set(range(91000 + block * 1000, 91096 + block * 1000)), "incomplete cohort")
    commits = {r["freeze_commit"] for r in rows}
    require(len(commits) == 1, "mixed freeze")
    return {"freeze_commit": commits.pop(), "cases": len(by_seed), "runs": len(rows), "cells": cells,
            "paired_keyed_service": checks, "first_timely_rescue": example}


if __name__ == "__main__":
    with gzip.open(Path(sys.argv[1]), "rt") as stream:
        print(json.dumps(count([json.loads(line) for line in stream]), indent=2, sort_keys=True))
