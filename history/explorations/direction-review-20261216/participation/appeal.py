"""Bounded reopening of the old decision, and a separate fresh test of three alternatives."""

from collections import Counter, defaultdict
from hashlib import sha256
import sys

from paid import CHECKS, archive, require, verify_source, wire
from reader import FIXED
from readback import execute, issue
from gate import inspect_gate
from retrospect import compare, patterns, load

PIN = "85f0b15a4174897657ce84dbd5162f617bcac9bd3ca5e10fd796f6d102d9ab72"
EMPTY = sha256(wire.EMPTY).hexdigest()


def catalogue(trials):
    return [
        (t["seed"], t["balance"], t["continued"]["E"]["report"].encode() != wire.EMPTY)
        for t in trials
    ]


def prefix(t, rule, events):
    require(1 <= len(events) <= 4 and all(0 <= k < 8 for k in events), "invalid prefix")
    idx = sum(x * 8 ** (3 - i) for i, x in enumerate(events))
    return t["records"][t["paths"][rule][idx][len(events) - 1]]


def provision(trials):
    """Only identifiers, not assessed quality, travel to the recipient."""
    return {
        (t["seed"], event): (r["end"], r["outgoing"] != EMPTY)
        for t in trials
        for event in range(8)
        for r in [prefix(t, "BL", [event])]
    }


def first_reader(
    public, table, budget, efficient=True, stop=True, reserve=0, allowed=True, inherited=None
):
    opening = {} if inherited is None else dict(inherited)
    purchases = []

    def ask(seed, event):
        nonlocal budget
        key = (seed, event)
        if key not in opening:
            if not allowed or budget <= reserve:
                return None
            budget -= 1
            opening[key] = table[key]
            purchases.append(key)
        return opening[key]

    report = inspect_gate(public, ask, efficient=efficient, stop=stop)
    return dict(
        result=report,
        paid=len(purchases),
        left=budget,
        purchases=purchases,
        receipts=[(*k, *v) for k, v in opening.items()],
    )


def check_copies(trials, report):
    """Independent assessor compares actual moves, purchases and continuations."""
    for t in trials:
        r = report["result"]["copies"].get(t["seed"])
        if r:

            def outcome(i):
                row = t["records"][i]
                return (row["action"], row["end"], row["outgoing"], row["receipt"])

            for x, y in zip(t["paths"]["BL"], t["paths"][r], strict=True):
                require(
                    all(outcome(i) == outcome(j) for i, j in zip(x, y, strict=True)),
                    "false certification",
                    t["seed"],
                    r,
                )
            require(t["net"][r] == t["net"]["BL"], "different results")


def gate_review(trials):
    table = provision(trials)
    public = catalogue(trials)
    full = first_reader(public, table, 256, stop=False)
    limited = first_reader(public, table, 32)
    naive = first_reader(public, table, 256, efficient=False)
    full_old = first_reader(public, table, 256, efficient=False, stop=False)
    for r in (full, limited, naive, full_old):
        check_copies(trials, r)
    oracle = sum(not x["copies"] for x in patterns(trials).values())
    require(oracle <= full["result"]["upper"], "invalid upper bound")
    return dict(full=full, limited=limited, naive=naive, allEight=full_old, distinct=oracle)


def learn(development):
    all_scores = Counter()
    rows = defaultdict(Counter)
    for t in development:
        all_scores.update(t["net"])
        rows[t["balance"]].update(t["net"])
    default = max(FIXED, key=all_scores.get)
    require(default == "BLL", "training mismatch")
    return default, {b: max(FIXED, key=row.get) for b, row in sorted(rows.items())}


def test(trials, default, trained):
    outputs = {}
    for name in ("BL", "BBB", default, "opening"):
        decisions, policies = Counter(), Counter()
        cost = net = 0
        differences = []
        for t in trials:
            rule = trained.get(t["balance"], default) if name == "opening" else name
            policies[rule] += 1
            decisions.update(t["decisions"][rule])
            cost += t["cost"][rule]
            net += t["net"][rule]
            differences.append((t["seed"], t["net"]["BL"] - t["net"][rule]))
        count = sum(decisions[k] for k in ("keep", "flip", "retire"))
        outputs[name] = dict(
            net=net,
            cost=cost,
            policies=policies,
            actions=decisions,
            wrong=(count - net) // 2,
            margin=compare(differences),
            anyVeto=any(d < 0 for _, d in differences),
            differences=differences,
        )
    return outputs


def run():
    verify_source("APPEAL.zh.md", PIN)
    issue()  # verifies the source of the two-column proposal
    development = [execute(seed, (2100, 2200, 2300, 2400)) for seed in range(100, 116)]
    default, trained = learn(development)
    older = gate_review(load("readback")["trials"])
    trials = [execute(seed, (4100, 4200, 4300, 4400)) for seed in range(160, 192)]
    attempts = gate_review(trials)
    comparisons = test(trials, default, trained)

    def ahead(opponent):
        diff = comparisons[opponent]["margin"]
        return diff["total"] > 0 and diff["win"] >= 17

    return dict(
        protocol=PIN,
        sources=CHECKS,
        train=trained,
        default=default,
        trials=trials,
        summary=dict(
            original=older,
            new=attempts,
            comparisons=comparisons,
            verdicts=dict(
                A1=ahead("BBB"),
                A2=ahead(default) and ahead("opening"),
                A3=all(g["distinct"] <= g["limited"]["result"]["upper"] for g in (older, attempts)),
            ),
        ),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
