"""Audit authorization under undetectable change, including alternative explanations."""

from collections import Counter, defaultdict
from itertools import product
import json

from notice import encode
from paid import require
from retrospect import load


def ambiguity():
    totals = Counter()
    examples = {}
    for t in load("arrival")["trials"]:
        for s in t["scenes"]:
            # Allow even the whole physical route, all legal probes,
            # both scores and the entire early record to be public.
            # The only hidden data left are the current convention and wish.
            buckets = defaultdict(list)
            for z, drift in product(s["signals"], (False, True)):
                code, intent = z["code"], z["intent"]
                action = z["actions"]["reversed" if drift else "joint"]
                observation = (code if s["prior"] else None, encode(code ^ drift, intent))
                buckets[observation].append((intent, drift, action))
            for obs, group in buckets.items():
                stops = [entry for entry in group if entry[0] == "decline"]
                claims = [entry for entry in group if entry[0] == "invite"]
                require(all(entry[2] == group[0][2] for entry in group), "peeked at codebook")
                totals["groups"] += 1
                if not claims:
                    continue
                require(stops and s["role"], "authorized world without a refusal twin")
                totals.update(
                    paired=len(claims),
                    ambiguous=1,
                    formerlyServed=sum(not d and r["move"] for _, d, r in claims),
                )
                examples.setdefault(
                    "twin",
                    dict(
                        seed=t["seed"], roles=s["roles"], observed=obs, yes=claims[0], no=stops[0]
                    ),
                )
    return dict(counts=totals, examples=examples)


def gate_at_source():
    """Counterfactual change of authority. A cannot be forced by i.
    One proposal travels to a, which either releases an actual move or
    vetoes it. No unverified bit can open the gate. This replaces the
    old channel with a new trusted operation, it does not infer the code.
    """
    totals = Counter()
    for t in load("arrival")["trials"]:
        for s in t["scenes"]:
            for z in s["signals"]:
                # Private action of the affected party, not a reading by i.
                grants = z["intent"] == "invite"
                totals.update(
                    proposals=1,
                    authorizedMoves=int(grants),
                    vetoed=int(not grants),
                    ticks=1 + int(grants),
                )
                require(not grants or s["role"], "other cause of missed encounter")
    return totals


if __name__ == "__main__":
    print(json.dumps(dict(ambiguity=ambiguity(), extra=gate_at_source()), indent=2))
