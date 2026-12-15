"""A second reader asks a question not anticipated in the first reader's plan."""

from itertools import permutations
import sys

from paid import Book, CHECKS, archive, inherited, verify_source, wire
from challenge import EVENTS, LOSS, PAIR, PLAN, outgoing
from appeal import catalogue, first_reader, provision
from heir import audit_letter, full_receipts, second
from retrospect import load

PIN = "d0f7a0e6bed16ca8d3714ddfdef5608149896ff00790b9fbf7e42073a83b8e82"
NAMES = tuple(permutations(range(4)))
FAMILIAR = NAMES[0]
CONTROLS = ("learned", "first", "cycle", "named", "highest", "changed", "noRecord")


def instance(seed):
    raw, entry = outgoing(seed)
    state = inherited(entry)
    book = Book()
    for world, price in EVENTS[1::2]:
        book.apply(state, PLAN, PAIR, LOSS[0], price, True, "batch", raw["key"], 5100, world)
    return dict(
        seed=seed,
        initial=raw,
        continued=entry,
        balance=state.balance,
        live=state.letter != wire.EMPTY,
        records=book.records,
    )


def paid_history(trials):
    public, table, full = catalogue(trials), provision(trials), full_receipts(trials)
    old = first_reader(public, table, 32)
    purchases = []

    def buy(i, event):
        if len(purchases) >= old["left"]:
            return None
        purchases.append((i, event))
        return full[i, event]

    asked = second(public, buy)
    remaining = old["left"] - len(purchases)
    return dict(
        first=old["paid"],
        receipts=purchases,
        question=asked,
        left=remaining,
        training=[full[k][3] for k in purchases],
    )


def propose(printed):
    """Keys are opaque. The principal has no instruction saying which is erase."""
    ranks = [(max(q["keep"], q["flip"]) - q["retire"], j) for j, q in printed.items()]
    if not ranks or min(ranks)[0] >= 0:
        return None
    return min(ranks)[1]


def investigate(public, symbol, funds, fetch, high=False, cycle=False):
    """No world name, program, grading function or skipped outcomes are handed in."""
    account = sorted(
        [(n, b) for n, b, live in public if b >= 320 and live and n != 120],
        key=lambda x: (-x[1] if high else x[1], x[0]),
    )
    found, steps = {}, []
    if symbol is not None:
        for seed, balance in account:
            if len(steps) >= funds or "explicit" in found:
                break
            which = (symbol + len(steps)) % 4 if cycle else symbol
            receipt = fetch(seed, which)
            finding, gap = audit_letter(receipt)
            steps.append((seed, balance, which, receipt[0], finding, gap))
            if finding == "counterexample":
                found.setdefault("retained", len(steps))
                if receipt[0] in ("keep", "flip"):
                    found.setdefault("explicit", len(steps))
    return dict(found=found, steps=steps, left=funds - len(steps))


def search(public, history, table, mode, names, budget):
    past = FAMILIAR if mode == "changed" else names
    learned = propose({past[i]: q for i, q in enumerate(history["training"])})
    symbol = {"first": 0, "cycle": 0, "named": names[2], "noRecord": None}.get(mode, learned)

    def fetch(i, which):
        return table[i, names.index(which)]

    return investigate(public, symbol, budget, fetch, mode == "highest", mode == "cycle")


def sweep(public, training, table, allowance):
    """A shorter budget always truncates the same sequence (no lookahead)."""
    threshold = {}
    trials = {}
    for mode in CONTROLS:
        paths = [search(public, training, table, mode, names, allowance) for names in NAMES]
        trials[mode] = paths
        threshold[mode] = {
            t: [
                sum(path["found"].get(t, allowance + 1) <= n for path in paths)
                for n in range(allowance + 1)
            ]
            for t in ("retained", "explicit")
        }
    return trials, threshold


def row(r):
    return (r["action"], r["incoming"], r["outgoing"], r["assessment"]["quality"])


def run():
    verify_source("TRACE.zh.md", PIN)
    known = load("readback")["trials"]
    history = paid_history(known)
    old = {(i, e // 2): rec for (i, e), rec in full_receipts(known).items() if e % 2}
    allowance = min(history["left"], 12)
    original = search(catalogue(known), history, old, "learned", FAMILIAR, allowance)
    trials = [instance(i) for i in range(200, 232)]
    public = catalogue(trials)
    table = {
        (t["seed"], j): row(r)
        for t in trials
        if t["balance"] >= 320 and t["live"]
        for j, r in enumerate(t["records"])
    }
    paths, rates = sweep(public, history, table, allowance)
    outside = {k: [] for k in ("retained", "explicit")}
    for key, rec in table.items():
        if audit_letter(rec)[0] == "counterexample":
            outside["retained"].append(key)
            if rec[0] in ("keep", "flip"):
                outside["explicit"].append(key)
    found = rates["learned"]
    votes = dict(
        T1=found["retained"][-1] == 24 and rates["first"]["retained"][-1] < 24,
        T2=found["explicit"][-1] == 24,
        T3=any(
            "retained" in a["found"] and "retained" not in b["found"]
            for a, b in zip(paths["learned"], paths["changed"], strict=True)
        ),
    )
    return dict(
        protocol=PIN,
        sources=CHECKS,
        history=history,
        original=original,
        trials=trials,
        names=NAMES,
        paths=paths,
        summary=dict(verdicts=votes, counts=rates, outside=outside, eligible=len(table)),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
