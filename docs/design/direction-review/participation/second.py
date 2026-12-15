"""Operational consequence of the printed criticism, including one further review.

The person deciding on a challenge gets the action, price, signed bytes,
remaining cash and a restricted purchase function, never the later quality.
The only extra observations are the next block of the same physical deck.
"""

from collections import Counter
from hashlib import sha256
import sys

from after import continue_from, receive
from paid import (
    CHECKS,
    HERE,
    LimitReached,
    archive,
    device,
    induce,
    pool,
    require,
    strict,
    verify_source,
    wire,
)
from report import records, table
from turn import open_account, replay

PIN = "4686aad74efa0b3cf6f038b34fa921f99babda041c703253916d8b5cf76a99e5"
ARMS = ("old", "halt", "pause", "again", "word", "ignore", "silent")
HEADER = "起点 | 首窗 | 次窗 | 复核操作 | 支出 | 直接沿用会差吗 | 原表答错了吗 | 照复核交出也差吗"


def classes(rows):
    """Take the two columns seriously as different questions."""

    def select(field):
        return sorted({(r[3], int(r[4])) for r in rows if r[field] == "是"})

    return dict(word=select(6), use=select(7))


def history(old):
    tested = []
    for i, t in enumerate(old["trials"]):
        for j, e in enumerate(t["children"]):
            r = e["attempt"]
            a = e["uses"]["review"]
            if not (a["used"] and a["quality"] < 0):
                continue
            truth = e["uses"]["direct"]["quality"] < 0
            guess = t["reader"]["proposed"][j]["cautious"]
            tested.append(
                [
                    str(t["seed"]),
                    t["source"],
                    e["world"],
                    r["action"],
                    str(r["paid"]),
                    "是" if truth else "否",
                    "是" if guess is not None and guess != truth else "否",
                    "是",
                ]
            )
    sent = table((HERE / "SECOND.zh.md").read_text(), HEADER)
    require(sent == tested, "unjustified criticism")
    return classes(sent)


def decide(marks, action, paid, cash, letter, next_batch):
    """No paid data is shared across policies. Identical purchases receive
    identical readings, and only the policies making them are billed."""
    signed = action in ("keep", "flip")
    challenge = signed and (action, paid) in marks["use"]
    limited = signed and (action, paid) in marks["word"]
    result = "outside"
    log = []
    if challenge or limited:
        result = "cannot afford"
        if cash >= 96:

            def buy(kind, n):
                require(kind == "read" and n == 32, "unexpected batch")
                if log:
                    raise LimitReached
                data = next_batch()
                log.append(pool.block_hash(*data))
                return data

            try:
                result, _, _ = induce.review(letter, buy)
            except LimitReached:
                result = "unresolved"
    cost = 32 * len(log)
    approved = result == "keep"
    released = dict(
        old=signed,
        halt=False,
        pause=signed and not challenge,
        again=signed and (not challenge or approved),
        word=signed and (not limited or approved),
        ignore=signed,
        silent=signed,
    )
    fees = {
        k: (cost if (challenge and k in ("again", "ignore")) or (limited and k == "word") else 0)
        for k in ARMS
    }
    return dict(
        alert=challenge, narrow=limited, outcome=result, receipt=log, issued=released, fees=fees
    )


def exercise(marks, key, shift, old, child, follow, *, future=9300):
    r = child["attempt"]
    candidate = old.letter
    if r["action"] == "flip":
        candidate = wire.rescale(candidate, -1)
    if r["action"] == "retire":
        candidate = wire.EMPTY
    require(sha256(candidate).hexdigest() == r["outgoing"], "substituted revision")

    def fresh():
        require(len(r["receipt"]) == 1, "not a first-block alert")
        world = child["world"]
        return device(key, shift).pair(pool.key("E", world, "read"), world, False, "three", 32, 32)

    answer = decide(marks, r["action"], r["paid"], r["end"], candidate, fresh)
    require(answer["issued"]["old"] == child["uses"]["review"]["used"], "wrong proposal")
    if follow and answer["fees"]["again"]:
        spent = answer["fees"]["again"]
        answer["next"] = {
            k: replay(key, candidate, r["end"] - expense, shift=future)
            for k, expense in [("original", 0), ("reduced", spent)]
        }
    return answer


def previous(old, marks):
    # The case used in designing the rule is always outside the new cohort.
    trials = []
    for i, t in enumerate(old["trials"]):
        account = old["openings"][i // 4]
        for j, event in enumerate(t["children"]):
            if event["uses"]["review"]["quality"] >= 0:
                continue
            state = receive(account["records"][i % 4], account["continued"])
            decision = exercise(marks, account["initial"]["key"], 8200, state, event, False)
            trials.append([i, j, decision])
    return trials


def execute(account, marks, *, shift=9200, future=9300):
    key = account["initial"]["key"]
    for first in account["records"]:
        earlier = receive(first, account["continued"])
        t = continue_from(account["seed"], key, account["continued"], first, shift=shift)
        for event in t["children"]:
            event["revision"] = exercise(marks, key, shift, earlier, event, True, future=future)
        yield t


def passes(review):
    return all(map(strict, review))


def summarize(trials):
    counts = {a: Counter(total=0, used=0, help=0, harm=0, even=0, strict=0, cost=0) for a in ARMS}
    events = Counter()
    losses = Counter()
    examples = {}
    unique = {
        a: set() for a in ("signed", "requested", "rescued", "harm", "narrowHarm", "continues")
    }
    altered = []

    def mark(name, i, j):
        events[name] += 1
        examples.setdefault(name, [i, j])

    for i, t in enumerate(trials):
        for j, e in enumerate(t["children"]):
            d = e["revision"]
            r = e["attempt"]
            q = e["uses"]["review"]["quality"]
            receipt = (t["seed"], e["world"], tuple(r["receipt"]))
            for name, stats in counts.items():
                active = d["issued"][name]
                stats.update(
                    total=1,
                    used=active,
                    help=active and q > 0,
                    harm=active and q < 0,
                    even=active and q == 0,
                    strict=active and q > 0.2025,
                    cost=r["paid"] + d["fees"][name],
                )
            if d["issued"]["old"]:
                unique["signed"].add(receipt)
            if d["issued"]["again"] and q < 0:
                unique["harm"].add(receipt)
                mark("harm", i, j)
            if q < 0:
                mark("oldHarm", i, j)
            if not d["alert"]:
                continue
            unique["requested"].add(receipt)
            mark(d["outcome"], i, j)
            if d["issued"]["again"] and q > 0:
                mark("restored", i, j)
            elif not d["issued"]["again"] and q > 0:
                mark("forgone", i, j)
            if d["issued"]["word"] and not d["issued"]["again"] and q < 0:
                unique["narrowHarm"].add(receipt)
                mark("insufficient", i, j)
            if "next" not in d:
                continue
            if q < 0 and not d["issued"]["again"]:
                mark("rescued", i, j)
                unique["rescued"].add(receipt)
            before, new = [passes(d["next"][p]) for p in ("original", "reduced")]
            mark("eligible", i, j)
            events["before"] += before
            events["after"] += new
            if before and not new:
                unique["continues"].add(receipt)
                mark("lost", i, j)
                altered.append([i, j])
                losses[
                    ("help" if q > 0 else "harm" if q < 0 else "neutral")
                    + ("Released" if d["issued"]["again"] else "Held")
                ] += 1
            if new and not before:
                mark("gained", i, j)
    verdicts = dict(
        S1=events["rescued"] > 0,
        S2a=counts["again"]["used"] > 0 and counts["again"]["harm"] == 0,
        S2b=events["restored"] > 0,
        S3=counts["word"]["harm"] > counts["again"]["harm"],
        S4=events["lost"] > 0,
    )
    return dict(
        arms=counts,
        events=events,
        examples=examples,
        losses=losses,
        altered=altered,
        unique={k: len(v) for k, v in unique.items()},
        verdicts=verdicts,
    )


def run():
    verify_source("SECOND.zh.md", PIN)
    source = records("turn")
    marks = history(source)
    known = previous(source, marks)
    openings = [open_account(seed, shift=9100) for seed in range(352, 448)]
    trials = [t for a in openings for t in execute(a, marks)]
    return dict(
        protocol=PIN,
        sources=CHECKS,
        marks=marks,
        known=known,
        openings=openings,
        trials=trials,
        summary=summarize(trials),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
