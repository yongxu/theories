"""An independent reader's four-window countertest. See CHALLENGE.zh.md."""

from collections import Counter
from itertools import product
import sys

from paid import (
    Book,
    CHECKS,
    RING,
    archive,
    inherited,
    original,
    require,
    route,
    verify_source,
    wire,
)

PIN = "5fb5cba40b1b04affe500529b91b8a62ad6b2cb12c8077b123f898e90d4b8f98"
EVENTS = tuple(product(("mix", "mixflip", "erase", "stay"), (0, 1)))
LOSS = (0, 2, 1, 3)
PLAN = (2, 3, 1, 0)
PAIR = (0, 3)
ARMS = ("full", "batch", "leave")


def outgoing(seed):
    prior, _ = original.prepare(seed)
    require(route(RING, 0, PAIR), "no founding appointment")
    return prior[PAIR], original.follow(prior[PAIR])


def cases(book, init, key, policy):
    """Flatten the same tree in lexicographic order for all arms. Record every prefix."""

    def walk(i, state, ids):
        if i == 4:
            yield ids
            return
        for world, price in EVENTS:
            end, rid = book.apply(
                state, PLAN, PAIR, LOSS[i], price, i < 3, policy, key, 2100 + 100 * i, world
            )
            yield from walk(i + 1, end, ids + (rid,))

    yield from walk(0, init, ())


def value(r):
    return r.get("assessment", {}).get("judgment", 0)


def score(events, tallies):
    after = False
    for r in events:
        a = r["action"]
        tallies["allCost"] += r["paid"]
        tallies["allBelowFloor"] += int(r["end"] < 64)
        tallies["allSubmitted"] += int(value(r) != 0)
        tallies["allNet"] += value(r)
        if r["start"] >= 320:
            tallies["wouldFailWithFee"] += int(r["start"] < 320 + r["fee"])
            continue
        tallies["below"] += 1
        tallies["cost"] += r["paid"]
        tallies["correct"] += int(value(r) == 1)
        tallies["wrong"] += int(value(r) == -1)
        tallies["net"] += value(r)
        tallies["feeUnaffordable"] += int(r["start"] < 64 + r["fee"])
        tallies["packetUnaffordable"] += int(64 + r["fee"] <= r["start"] < 96 + r["fee"])
        tallies["afterSkip"] += int(after and a == "wait" and r["start"] < 96 + r["fee"])
        tallies[a] += 1
        after |= a == "unresolved"


def execute(seed):
    source, entry = outgoing(seed)
    init = inherited(entry)
    book = Book()
    ledgers = {p: Counter() for p in ARMS}
    first = {}
    changes = Counter()
    histories = []
    for i, ids in enumerate(zip(*(cases(book, init, source["key"], p) for p in ARMS), strict=True)):
        history = [[book.records[j] for j in limb] for limb in ids]
        for name, events in zip(ARMS, history, strict=True):
            score(events, ledgers[name])
        histories.append(ids)
        previous = False
        for j, (batch, leave) in enumerate(zip(history[1], history[2], strict=True)):

            def log(key, yes):
                if yes:
                    changes[key] += 1
                    first.setdefault(key, (seed, i, j + 1))

            log("leaveOnly", value(leave) == 1 and value(batch) != 1)
            log("batchOnly", value(batch) == 1 and value(leave) != 1)
            if previous and batch["action"] == "wait":
                log("sameSkip", leave["action"] == "wait")
                log("recovered", value(leave) == 1)
                log("misjudged", value(leave) == -1)
            previous |= batch["start"] < 320 and batch["action"] == "unresolved"
    require(len(histories) == 4096, "incomplete crossings")
    return dict(
        seed=seed,
        initial=source,
        continued=entry,
        balance=init.balance,
        nonempty=init.letter != wire.EMPTY,
        records=book.records,
        histories=histories,
        tallies=ledgers,
        changes=changes,
        first=first,
    )


def summarize(trials):
    summary = {}
    for name, cohort in (("at352", [x for x in trials if x["balance"] == 352]), ("all", trials)):
        totals = {p: Counter() for p in ARMS}
        compare, first = Counter(), {}
        for t in cohort:
            for p in ARMS:
                totals[p].update(t["tallies"][p])
            compare.update(t["changes"])
            for k, v in t["first"].items():
                first.setdefault(k, v)
        b = totals["batch"]
        defeated = b["allBelowFloor"] == 0 and b["net"] > 0 and b["net"] > b["afterSkip"]
        summary[name] = dict(
            starts=[t["seed"] for t in cohort],
            totals=totals,
            changes=compare,
            examples=first,
            readerRefuted=defeated if cohort else None,
        )
    return summary


def run():
    verify_source("CHALLENGE.zh.md", PIN)
    trials = [execute(seed) for seed in range(100, 116)]
    return dict(
        protocol=PIN,
        sources=CHECKS,
        events=EVENTS,
        losses=LOSS,
        arms=ARMS,
        trials=trials,
        summary=summarize(trials),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
