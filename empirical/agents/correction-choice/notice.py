"""Repeat NOTICE.zh.md with the original mail, billing and choice procedures."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from typing import NamedTuple

SOURCE = Path(__file__).resolve().parents[2] / "synthetic/learning-opportunities/second-look"
sys.path.insert(0, str(SOURCE))
import first
import first_draft
import replay

BATCHES = {"old": replay.SEEDS, "new": range(6220001, 6220129)}
MODES = ("draft", "final", "ask", "all")
RULES = {"C": lambda p: sum(p) >= 23, "O": lambda p: p[0] > p[1], "L": lambda p: p[0] < p[1]}


def remaining(inbox):
    return "".join(name for name, rule in RULES.items()
                   if all((rule(p) != rule(q)) == bit for _, p, q, bit in inbox))


def original_inbox(inbox):
    """Reconstruct the original requests without access to a log of outgoing mail.

    Only the first two stages send. In first.choose the request depends only on
    the selected item and earlier-stage arrivals. Repeating that item in the
    two slots recovers the same request even though we never saw its rival here.
    """
    original = ()
    for times in replay.ranges(23)[:2]:
        prior = original
        original += tuple(letter for letter in inbox if letter[0] in times
                          and first.choose(letter[0], (letter[1], letter[2], letter[2]), prior)[1])
    return original


class Reader:
    """The audit lists are write-only during play. Neither party consults them."""

    def __init__(self, mode):
        if mode not in MODES:
            raise ValueError(mode)
        self.mode = mode
        self.policy = first_draft if mode == "draft" else first
        self.pay = self.policy.pay
        self.notices = []
        self.extra = []

    def choose(self, t, triple, inbox):
        original = original_inbox(inbox) if self.mode in ("ask", "all") else inbox
        j, ask = self.policy.choose(t, triple, original)
        if t < 15 and not ask:
            p, q = triple[0], triple[1 + j]
            predictions = {RULES[k](p) != RULES[k](q) for k in remaining(inbox)}
            if len(predictions) > 1:
                self.notices.append(t)
            if self.mode == "all" or (self.mode == "ask" and len(predictions) > 1):
                self.extra.append(t)
                ask = True
        return j, ask


class Run(NamedTuple):
    rows: list
    notices: list
    extra: list
    rules: str
    found: int

    @property
    def unique(self):
        return len(self.rules) == 1


def run(requests, site, mode):
    reader = Reader(mode)
    rows = replay.play(requests, site, reader)
    letters = [(t, requests[t].triple[0], requests[t].triple[1 + row.choice], row.received)
               for t, row in enumerate(rows) if row.received >= 0]
    return Run(rows, reader.notices, reader.extra, remaining(letters), replay.counts(rows)["found"])


def column(seed, site):
    requests = replay.schedule(seed, 23, replay.POOLS)
    return {mode: run(requests, site, mode) for mode in MODES}


def report(seeds, site):
    totals = {k: Counter() for k in MODES}
    comparisons = {k: Counter() for k in ("final-draft", "ask-final", "all-ask")}
    examples = defaultdict(list)
    for seed in seeds:
        runs = column(seed, site)
        for name, result in runs.items():
            stats = replay.counts(result.rows)
            totals[name].update({k: stats[k] for k in ("found", "postage", "arrived", "measured")})
            totals[name].update(notices=len(result.notices), extra=len(result.extra),
                                extra_paid=sum(result.rows[t].status in replay.PAID for t in result.extra),
                                extra_received=sum(result.rows[t].received >= 0 for t in result.extra),
                                unique=int(result.unique))
        for name, counts in comparisons.items():
            a, b = (runs[k] for k in name.split("-"))
            events = {
                "more": a.found > b.found, "less": a.found < b.found,
                "newly_unique": a.unique and not b.unique,
                "lost_unique": b.unique and not a.unique,
                "more_but_ambiguous": a.found > b.found and b.unique and not a.unique,
                "less_but_unique": a.found < b.found and a.unique and not b.unique,
            }
            counts.update(events)
            diff = replay.difference(a.rows, b.rows)
            counts.update(diff)
            for event, happened in {**events, "lost_any_hit": diff["loss"]}.items():
                if happened:
                    examples[f"{name}/{event}"].append(seed)
    return {"totals": totals, "comparisons": comparisons, "seeds": dict(examples)}


if __name__ == "__main__":
    print(json.dumps({name: {s: report(seeds, s) for s in "PO"}
                      for name, seeds in BATCHES.items()}, indent=2))
