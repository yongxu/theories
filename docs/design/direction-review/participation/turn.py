"""Same inherited program, different balances and terms for rechecking it.

The two main future changes and the independent reader's two additions share
one opening record. Cash replacements are separate counterfactuals; their
money, evidence and labels do not enter the decision tree.
"""

from collections import Counter
from hashlib import sha256
import sys

import after
import carry
from challenge import EVENTS, PAIR, PLAN, outgoing
from paid import (
    CHECKS,
    Book,
    Inheritance,
    archive,
    inherited,
    perform,
    require,
    strict,
    verify_source,
    wire,
)
from powers import inspect, overview, pair

PIN = "4e3ea864e695facd5689d1c3aa889d42678bfdc90fa90b7d1c764bea6cce8b48"


def open_account(seed, *, shift=8100):
    raw, entry = outgoing(seed)
    book = Book()
    for world, fee in EVENTS[1::2]:
        book.apply(inherited(entry), PLAN, PAIR, 0, fee, True, "batch", raw["key"], shift, world)
    return dict(seed=seed, initial=raw, continued=entry, records=book.records)


def replay(key, letter, balance, *, shift=8200):
    require(balance >= 64, "unfunded starting point")
    state = Inheritance(letter, balance)
    return [
        perform(state, PLAN, PAIR, 2, 1, False, "batch", key, shift, world)[1]
        for world in ("mix", "mixflip")
    ]


def full_and_edges(key, state, actual):
    full = replay(key, state.letter, 321)
    available = all(map(strict, full))
    need = 64 + max(r["paid"] for r in full) if available else None
    at = below = None
    matches = all(map(strict, actual)) == (available and state.balance >= need)
    if available:
        at = replay(key, state.letter, need)
        below = replay(key, state.letter, need - 1)
        matches = matches and all(map(strict, at)) and not all(map(strict, below))
    return dict(full=full, threshold=need, at=at, below=below, matches=matches)


def contrast(key, state, actual):
    if state.letter == wire.EMPTY:
        return None
    flipped = wire.rescale(state.letter, -1)
    require(wire.rescale(flipped, -1) == state.letter, "irreversible rescaling")
    upside = replay(key, flipped, state.balance)

    def agrees(old, new):
        a = old["action"]
        if (
            new["action"] != {"keep": "flip", "flip": "keep"}.get(a, a)
            or old["paid"] != new["paid"]
            or old["end"] != new["end"]
            or old["receipt"] != new["receipt"]
        ):
            return False
        if a in ("keep", "flip"):
            return (
                old["outgoing"] == new["outgoing"]
                and old["assessment"]["answer"] == new["assessment"]["answer"]
                and strict(old) == strict(new)
            )
        if a == "retire":
            return old["outgoing"] == new["outgoing"] == sha256(wire.EMPTY).hexdigest()
        return (
            old["incoming"] == old["outgoing"]
            and new["incoming"] == new["outgoing"]
            and new["outgoing"] == sha256(flipped).hexdigest()
        )

    return dict(
        check=upside, matches=all(agrees(x, y) for x, y in zip(actual, upside, strict=True))
    )


def charged(t, key, state, fee):
    """Pay to add the option of review. Declining preserves direct use and holding.
    The diagnostic still asks about the original direct-use rule."""
    balance = state.balance - fee
    if balance < 64:
        attempts = None
        choices = ("hold", "direct")
        subject = t
    else:
        attempts = replay(key, state.letter, balance)
        options = []
        for event, r in zip(pair(t), attempts, strict=True):
            uses = r["action"] in ("keep", "flip")
            quality = r["assessment"]["quality"][r["action"]] if uses else 0
            options.append(
                dict(
                    world=event["world"],
                    attempt=r,
                    uses=dict(
                        direct=event["uses"]["direct"],
                        review=dict(used=uses, quality=quality, end=r["end"]),
                    ),
                )
            )
        subject = dict(start=balance, children=options)
        choices = ("hold", "direct", "allow")
    from powers import TASKS, can

    answers = {q: can(subject, [q], choices) for q in TASKS}
    answers["together"] = can(subject, TASKS, choices)
    return dict(fee=fee, raw=attempts, answers=answers)


def interventions(group, first, notes):
    key = group["initial"]["key"]
    state = after.receive(first, group["continued"])
    t = after.continue_from(group["seed"], key, group["continued"], first, shift=8200)
    t["answers"] = inspect(t)
    t["reader"] = carry.question(t, notes)
    actual = [e["attempt"] for e in pair(t)]
    t["control"] = dict(
        sign=contrast(key, state, actual),
        funds=full_and_edges(key, state, actual),
        price=[charged(t, key, state, b) for b in (1, 32)],
    )
    return t


def exchange(openings, trials, disagreements):
    swaps = []
    for group in disagreements:
        for i, j in group:
            for source, target in ((i, j), (j, i)):
                base = openings[source // 4]
                record = base["records"][source % 4]
                key = base["initial"]["key"]
                state = after.receive(record, base["continued"])
                replayed = replay(key, state.letter, trials[target]["start"])
                observed = [x["attempt"] for x in pair(trials[target])]
                swaps.append(
                    dict(
                        source=source, target=target, replayed=replayed, equal=replayed == observed
                    )
                )
    return swaps


def summarize(trials):
    base = overview(trials)
    counts = base["counts"]
    signs = [t["control"]["sign"] for t in trials if t["control"]["sign"]]
    funds = [t["control"]["funds"] for t in trials]
    base["signs"] = len(signs)
    base["funded"] = dict(Counter(str(r["threshold"]) for r in funds))
    base["costs"] = {}
    for i, fee in enumerate((1, 32)):
        for q in ("avoid", "tell", "deliver", "together"):
            changes = Counter()
            for t in trials:
                before = t["answers"][q]
                new = t["control"]["price"][i]["answers"][q]
                changes[
                    "loss" if before and not new else "gain" if new and not before else "same"
                ] += 1
            base["costs"][f"{fee}.{q}"] = changes
    base["verdicts"] = dict(
        F1=counts["keep/flip"] > 0 and counts["flip/keep"] > 0,
        F2=bool(signs) and all(y["matches"] for y in signs),
        F3=any(r["threshold"] is not None for r in funds) and all(r["matches"] for r in funds),
        F4=bool(base["groups"]["plusDecision"]["active"]),
        F5=counts["strictTellOnly"] > 0,
    )
    reader = carry.scores(trials)
    base["reader"] = reader
    base["verdicts"].update(reader["verdicts"])
    return base


def run():
    verify_source("TURN.zh.md", PIN)
    notes = carry.issue()
    openings = [open_account(seed) for seed in range(320, 352)]
    trials = [
        interventions(group, first, notes) for group in openings for first in group["records"]
    ]
    summary = summarize(trials)
    swaps = exchange(openings, trials, summary["groups"]["plusDecision"]["active"])
    return dict(
        protocol=PIN,
        appendix=carry.PIN,
        notes=notes,
        openings=openings,
        sources=CHECKS,
        trials=trials,
        summary=summary,
        swaps=swaps,
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
