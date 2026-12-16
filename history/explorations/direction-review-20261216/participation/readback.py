"""Test a successor's new rule by actually running it, not splicing two old ledgers."""

from collections import Counter
import gzip
import json
import sys

from paid import Book, HERE, CHECKS, archive, inherited, original, require, verify_source
from challenge import ARMS, EVENTS, LOSS, PAIR, PLAN, outgoing, value
from reader import FIXED, authorize, decide, propose

PIN = "3c92d765f5e8318bb3bfb7b27c0f2dcab271377b26709d6d64fb1e3571d9f98a"
SOURCE = "84bac7c0c4b30af06f16b2e1db1b3fd9a5345b1cf6293f6e0d4aa6ae9e3f0ed5"
RULES = (*FIXED, "BL", "LB")


def issue():
    path = HERE / "challenge.json.gz"
    require(original.digest(path) == SOURCE, "development data changed")
    with gzip.open(path) as stream:
        old = json.load(stream)
    totals = old["summary"]["at352"]["totals"]
    rows = {}
    for title, field in (("low", "net"), ("all", "allNet")):
        rows[title] = {a: totals[q][field] for a, q in zip("BL", ARMS[1:], strict=True)}
    high = {a: rows["all"][a] - rows["low"][a] for a in "BL"}
    return dict(
        low={"low": rows["low"]},
        total={"all": rows["all"]},
        both={"high": high, "low": rows["low"]},
        swapped={"high": rows["low"], "low": high},
    )


def tree(book, state, key, rule, shifts):
    def visit(i, now, ids):
        if i == 4:
            yield ids
            return
        policy = decide(rule, i, now.balance)
        for world, price in EVENTS:
            new, idx = book.apply(
                now, PLAN, PAIR, LOSS[i], price, i < 3, policy, key, shifts[i], world
            )
            yield from visit(i + 1, new, ids + (idx,))

    return visit(0, state, ())


def execute(seed, shifts):
    raw, entry = outgoing(seed)
    key = raw["key"]
    state = inherited(entry)
    book = Book()
    net = Counter()
    cost = Counter()
    labels = {p: Counter() for p in RULES}
    difference = Counter()
    first = {}
    # Compact history: rows of outgoing record ids in script order.
    ids = {p: [] for p in RULES}
    for p in RULES:
        for run in tree(book, state, key, p, shifts):
            ids[p].append(run)
        require(len(ids[p]) == 4096, "scripts")
    for i in range(4096):

        def events(r):
            return [book.records[t] for t in ids[r][i]]

        def found(key, k):
            difference[key] += 1
            first.setdefault(key, (seed, i, k + 1))

        whole = {}
        for rule in RULES:
            trace = events(rule)
            whole[rule] = sum(map(value, trace))
            net[rule] += whole[rule]
            cost[rule] += sum(e["paid"] for e in trace)
            labels[rule].update(e["action"] for e in trace)
        if whole["BBB"] > whole["BL"]:
            found("batchWins", 3)
        if whole["LLL"] > whole["BL"]:
            found("leaveWins", 3)
        for j, (b, kept, s) in enumerate(
            zip(events("BBB"), events("LLL"), events("BL"), strict=True)
        ):
            splice = (value(b) if b["start"] >= 320 else 0) + (
                value(kept) if kept["start"] < 320 else 0
            )
            net["splice"] += splice
            if splice != value(s):
                found("splicedWindow", j)
            if b["start"] != kept["start"]:
                found("differentBalance", j)
            if (b["start"] >= 320) != (kept["start"] >= 320):
                found("differentEligibility", j)
            if j < 3 and s["policy"] != decide("BL", j, state.balance):
                found("liveBalanceUsed", j)
            if s["start"] < 320 and (value(s) != value(b) or s["end"] != b["end"]):
                found("consequence", j)
    best = max(net[p] for p in FIXED)
    return dict(
        seed=seed,
        initial=raw,
        continued=entry,
        balance=state.balance,
        net=net,
        cost=cost,
        decisions=labels,
        difference=difference,
        best=best,
        first=first,
        records=book.records,
        paths=ids,
    )


def summary(trials):
    net, cost, difference = Counter(), Counter(), Counter()
    first = {}
    wins = 0
    splices = []
    for t in trials:
        net.update(t["net"])
        cost.update(t["cost"])
        difference.update(t["difference"])
        for key, v in t["first"].items():
            first.setdefault(key, v)
        if t["balance"] == 352 and t["net"]["splice"] != t["net"]["BL"]:
            splices.append(t["seed"])
        wins += int(t["net"]["BL"] > t["best"] and t["difference"]["liveBalanceUsed"] > 0)
    splice = net.pop("splice")
    proof = dict(net=net, starts=len(trials), wins=wins, realized=True)
    return dict(
        evidence=proof,
        splice=splice,
        splices=splices,
        first=first,
        difference=difference,
        cost=cost,
    )


def run():
    verify_source("READING.zh.md", PIN)
    notes = issue()
    proposal = {k: propose(v) for k, v in notes.items()}
    require([p["rule"] for p in proposal.values()] == ["LLL", "BBB", "BL", "LB"], "new inputs")
    known = summary([execute(seed, (2100, 2200, 2300, 2400)) for seed in range(100, 116)])
    trials = [execute(seed, (3100, 3200, 3300, 3400)) for seed in range(120, 152)]
    chosen = [t for t in trials if t["balance"] == 352]
    studied = summary(trials)
    e = studied["evidence"]
    check = {k: authorize(note, e) for k, note in notes.items()}
    incomplete = dict(realized=False, net={"BL": studied["splice"]})
    votes = dict(
        H1=all(e["net"]["BL"] > e["net"][r] for r in RULES if r != "BL"),
        H2=e["wins"] >= 17,
        H3=bool(studied["splices"]) if chosen else None,
    )
    votes["H4"] = (
        authorize(notes["both"], incomplete) == "test"
        and authorize({}, e) == "no proposal"
        and check["total"] == "retain"
        and check["swapped"] == "comparison only"
        and check["low"] == "comparison only"
        and check["both"]
        == ("propose for this aggregate" if votes["H1"] and votes["H2"] else "do not replace")
    )
    return dict(
        protocol=PIN,
        source=SOURCE,
        sources=CHECKS,
        issued=notes,
        proposals=proposal,
        development=known,
        trials=trials,
        summary=dict(all=studied, at352=summary(chosen), check=check, verdicts=votes),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
