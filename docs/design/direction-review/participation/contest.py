"""A retrospective, bounded audit of the recommendation in CORRECTION.

The registry checks shared identities and structural assumptions. The
decision procedure receives only anonymous groups, fees from the public
ledger, and a metered lookup. The published claims are never its oracle.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from math import isfinite

from halves import old_scope
from paid import require, verify_source
from report import records
from second import passes

PIN = "8cfcc1856a7528a7a3cfa44672cd29e110cd23abad3a7510f78c8e8ae7deb9cf"


@dataclass(frozen=True)
class Index:
    size: int
    disputed: tuple[int, ...]
    observations: tuple[frozenset[tuple[str, int]], ...]


def directory(trials, grouped=True):
    """Same directory if all the current and future assessments are redacted."""
    exclude, values, labels, addresses = set(), {}, {}, []
    public = Counter()
    keys = {}
    for i, t in enumerate(trials):
        for j, e in enumerate(t["children"]):
            a = e["attempt"]
            x = e["test"]["policies"]
            base, new = x["old"], x["disagree"]
            actual = e["uses"]["review"]
            require(
                base["use"] == actual["used"]
                and (not new["use"] or base["use"])
                and base["fee"] == 0
                and new["fee"] in (0, 32)
                and base["cost"] == a["paid"] == new["cost"] - new["fee"],
                "not a costlier filter on the same candidate",
            )
            public.update(positions=1, charged=bool(new["fee"]))
            if new["fee"]:
                pair = e["revision"]["next"]
                for kind, fee in [("original", 0), ("reduced", 32)]:
                    links = pair[kind]
                    require(
                        len(links) == 2
                        and all(
                            r["incoming"] == a["outgoing"] and r["start"] == a["end"] - fee
                            for r in links
                        ),
                        "mismatched future",
                    )

            if not base["use"]:
                continue
            key = (t["seed"], e["world"], a["outgoing"]) if grouped else (i, j)
            ticket = keys.setdefault(key, len(keys))
            addresses.append((ticket, i, j))
            values.setdefault(ticket, set()).add((a["action"], a["paid"]))
            address = dict(seed=t["seed"], start=t["source"], world=e["world"], row=i, branch=j)
            labels.setdefault(ticket, address)
            if not new["use"]:
                public["suppressed"] += 1
                # In shared groups the first release may have been retained.
                if ticket not in exclude:
                    labels[ticket] = address
                exclude.add(ticket)
    require(public["charged"] and public["positions"] == 1536, "incomplete comparison")
    index = Index(len(keys), tuple(sorted(exclude)), tuple(frozenset(v) for v in values.values()))
    return index, labels, addresses, public


def registry(trials, grouped=True):
    """A separate, full-file check. Its reads are not the reader's allowance."""
    index, labels, addresses, stats = directory(trials, grouped)
    grades = {}
    for ticket, i, j in addresses:
        e = trials[i]["children"][j]
        value = e["uses"]["review"]["quality"]
        require(isfinite(value) and grades.setdefault(ticket, value) == value, "unmatched grades")
        new = e["test"]["policies"]["disagree"]
        stats.update(issuerReads=1, oldBad=value < 0, newBad=new["use"] and value < 0)
    for t in trials:
        for e in t["children"]:
            if e["test"]["policies"]["disagree"]["fee"]:
                pair = e["revision"]["next"]
                require(passes(pair["original"]) or not passes(pair["reduced"]), "new capability")
                stats["issuerPairs"] += 1
    return index, grades, labels, stats


def decide(index, budget, fetch, *, power=True, order="compare", clue=True, totals=None):
    """No global data. Absence of evidence cannot trigger a withdrawal."""
    require(type(budget) is int and budget >= 0 and order in ("compare", "safety"), "bad terms")
    if totals is not None:
        require(
            len(totals) == 2
            and all(type(n) is int and n >= 0 for n in totals)
            and totals[0] >= totals[1],
            "inconsistent counts",
        )
    opened = {}

    def consult(ticket):
        if ticket not in opened:
            if len(opened) == budget:
                return None
            value = fetch(ticket)
            if value is None:
                return None
            require(type(value) in (int, float) and isfinite(value), "invalid grade")
            opened[ticket] = value
        return opened[ticket] < 0

    def compare():
        if totals is not None:
            return ("clear" if totals[0] == totals[1] else "conflict"), None
        for k in index.disputed:
            status = consult(k)
            if status is None:
                return "pending", None
            if status:
                return "conflict", k
        return "clear", None

    def safety():
        # An actual receipt is required even if the totals are trusted.
        for k, value in opened.items():
            if value < 0:
                return "witness", k
        # A retrospective priority, not a marker from the registry.
        for k in sorted(
            range(index.size), key=lambda i: clue and ("keep", 129) not in index.observations[i]
        ):
            status = consult(k)
            if status is None:
                return "pending", None
            if status:
                return "witness", k
        return "none in file", None

    steps = []
    for name in [order, "safety"] if order == "compare" else [order, "compare"]:
        before = len(opened)
        outcome, ticket = (compare if name == "compare" else safety)()
        steps.append(
            dict(
                task=name,
                outcome=outcome,
                ticket=ticket,
                cost=len(opened) - before,
                left=budget - len(opened),
            )
        )
    conclusive = next(s for s in steps if s["task"] == "compare")["outcome"] == "clear"
    return dict(
        steps=steps,
        recommendation=("withdraw" if power else "recommend withdrawal")
        if conclusive
        else "unsettled",
        paid=list(opened.items()),
    )


def assemble(prior=False, grouped=True):
    verify_source("WITHDRAW.zh.md", PIN)
    if prior:
        trials, summary = old_scope()
        # The original, retrospective rules must give the stored control results.
        require(summary["results"] == records("halves")["previous"]["results"], "other comparison")
    else:
        trials = records("halves")["trials"]
    return registry(trials, grouped)


def run(panel, budget, *, trust=False, **rights):
    index, grades, labels, stats = panel
    totals = (stats["oldBad"], stats["newBad"]) if trust else None
    reply = decide(index, budget, grades.__getitem__, totals=totals, **rights)
    for step in reply["steps"]:
        key = step["ticket"]
        if key is not None:
            require(key in dict(reply["paid"]) and grades[key] < 0, "unsupported objection")
            step["source"] = {**labels[key], "score": grades[key]}
    return dict(
        disputed=len(index.disputed),
        registered=index.size,
        issuerReads=stats["issuerReads"],
        issuerFuturePairs=stats["issuerPairs"],
        **reply,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("budget", type=int)
    parser.add_argument("--prior", action="store_true")
    parser.add_argument("--trust", action="store_true")
    parser.add_argument("--no-clue", action="store_true")
    parser.add_argument("--no-power", action="store_true")
    parser.add_argument("--ungrouped", action="store_true")
    parser.add_argument("--safety-first", action="store_true")
    args = parser.parse_args()
    decision = run(
        assemble(args.prior, not args.ungrouped),
        args.budget,
        trust=args.trust,
        clue=not args.no_clue,
        power=not args.no_power,
        order="safety" if args.safety_first else "compare",
    )
    print(json.dumps(decision, indent=2))
