"""A change of representation using the 32 measurements already purchased.
The add-on is charged only in branches that request it. Keep earlier examples,
selection and the first test of the new rule in separate records.
"""

from collections import Counter
from hashlib import sha256
from itertools import product
import sys

import second
from after import receive
from paid import CHECKS, archive, device, np, pool, require, verify_source, wire
from report import records
from turn import open_account

PIN = "78cf78a2bd5f26ffb890663d55bffa84ff3217d4fdadf927f46aa8680996a289"
NAMES = ("old", "pause", "again", "first", "last", "both", "disagree", "reserve")
FIELDS = ("good", "bad", "cost", "loss")


def paid_bits(account, first, event, shift):
    """Show exactly how the bit is computed, including the original block digest."""
    r = event["attempt"]
    key = account["initial"]["key"]
    world = event["world"]
    letter = receive(first, account["continued"]).letter
    if r["action"] == "flip":
        letter = wire.rescale(letter, -1)
    require(sha256(letter).hexdigest() == r["outgoing"], "not the delivered bytes")
    data = device(key, shift).pair(pool.key("E", world, "read"), world, False, "three", 0, 32)
    require([pool.block_hash(*data)] == list(r["receipt"]), "missing or unpurchased observations")
    x, y, t = data
    z = wire.run(letter, x, y)

    def slope(ran):
        p = z[ran]
        return float((2 * np.vdot(p, t[ran]).real - np.vdot(p, p).real) / len(p))

    overall = slope(slice(None))
    halves = [slope(slice(16)), slope(slice(16, 32))]
    require(
        abs(2 * overall - sum(halves)) < 1e-10 and overall > 2 / np.sqrt(32),
        "not the first decision",
    )
    return dict(whole=overall, halves=halves, bits=[v > 0.5 for v in halves])


def rule(name, bits, balance, purchase):
    """No state id. Refuse unused input. Only ask once the rule has decided to pay."""
    if name == "old":
        return True
    if name == "pause":
        return False
    if name in ("first", "last"):
        return bits[0]
    if name == "both":
        return all(bits)
    if name == "disagree" and bits[0] == bits[1]:
        return bits[0]
    require(name in ("again", "reserve", "disagree"), "unknown policy")
    keep = 64 if name == "again" else 97
    return balance >= keep + 32 and purchase() == "keep"


def choice(name, public, event):
    r = event["attempt"]
    challenge = event["revision"]
    if not challenge["alert"]:
        return dict(use=challenge["issued"]["old"], fee=0)
    if name in ("first", "last"):
        bits = [public["bits"][int(name == "last")]]
    else:
        bits = public["bits"] if name in ("both", "disagree") else []
    paid = 0

    def buy():
        nonlocal paid
        require(not paid and challenge["fees"]["again"] == 32, "unpaid confirmation")
        paid = 32
        return challenge["outcome"]

    will_use = rule(name, bits, r["end"], buy)
    require(r["end"] >= paid + 64, "unauthorized payment")
    if name in ("old", "pause", "again"):
        require(
            will_use == challenge["issued"][name] and paid == challenge["fees"][name],
            "changed comparator",
        )
    return dict(use=will_use, fee=paid)


def adopted(account, t, first, shift):
    for event in t["children"]:
        public = paid_bits(account, first, event, shift) if event["revision"]["alert"] else None
        options = {k: choice(k, public, event) for k in NAMES}
        if public:
            other = dict(public, bits=public["bits"][::-1])
            for k in ["both", "disagree", "reserve"]:
                require(choice(k, other, event) == options[k], "order dependence")
            require(choice("first", other, event) == options["last"], "half swap")
        event["test"] = dict(public=public, policies=options)


def describe(trials):
    by_rule = {}
    records_seen = {}
    for method in NAMES:
        scores = Counter(
            positions=0,
            used=0,
            good=0,
            bad=0,
            strict=0,
            even=0,
            cost=0,
            added=0,
            loss=0,
            alerted=0,
            selected=0,
            unsafe=0,
        )
        traces = set()
        seen = set()
        for i, t in enumerate(trials):
            for j, e in enumerate(t["children"]):
                r = e["attempt"]
                z = e["test"]["policies"][method]
                use = z["use"]
                q = e["uses"]["review"]["quality"]
                member = e["revision"]["alert"]
                key = (t["seed"], e["world"], tuple(r["receipt"]))
                if member:
                    seen.add(key)
                if use and q < 0:
                    traces.add(key)
                changed = False
                if z["fee"]:
                    now = e["revision"]["next"]
                    before, after = [second.passes(now[p]) for p in ("original", "reduced")]
                    changed = before and not after
                    require(before or not after, "unexpected improvement")
                    if changed and method in ("disagree", "reserve"):
                        require(
                            r["end"] - z["fee"] >= 97
                            and any(len(u["receipt"]) > 1 for u in now["original"]),
                            "lost despite a one-block requirement",
                        )
                z.update(
                    cost=z["fee"] + r["paid"], good=use and q > 0, bad=use and q < 0, loss=changed
                )
                scores.update(
                    positions=1,
                    used=use,
                    good=z["good"],
                    bad=z["bad"],
                    strict=use and q > 0.2025,
                    even=use and q == 0,
                    cost=z["cost"],
                    added=int(z["fee"] > 0),
                    loss=changed,
                    alerted=member,
                    selected=member and use,
                    unsafe=member and z["bad"],
                )
        records_seen[method] = dict(alerted=len(seen), bad=len(traces))
        by_rule[method] = scores
    return by_rule, records_seen


def differences(trials):
    info = {}
    for left, right in product(NAMES, repeat=2):
        if left == right:
            continue
        out = {name: [] for name in FIELDS}
        for i, t in enumerate(trials):
            for j, e in enumerate(t["children"]):
                row = e["test"]["policies"]
                for name in out:
                    if row[left][name] > row[right][name]:
                        out[name].append([i, j])
        info[left + "-" + right] = out
    return info


def summarize(trials):
    scores, unique = describe(trials)
    delta = differences(trials)
    a, b = scores["disagree"], scores["again"]
    left = scores["first"]
    main = dict(
        L1a=bool(delta["first-last"]["good"]) and bool(delta["last-first"]["good"]),
        L1b=bool(left["selected"]) and left["unsafe"] == 0,
        L2a=a["cost"] < b["cost"]
        and a["loss"] < b["loss"]
        and bool(delta["again-disagree"]["loss"]),
        L2b=a["loss"] == 0,
        L3=(
            a["good"] >= b["good"]
            and all(a[k] <= b[k] for k in FIELDS[1:])
            and any(a[k] != b[k] for k in FIELDS)
        ),
    )
    n = sum(
        e["test"]["policies"]["first"]["use"] != e["test"]["policies"]["last"]["use"]
        for t in trials
        for e in t["children"]
    )
    return dict(results=scores, unique=unique, disagree=n, comparisons=delta, verdicts=main)


def old_scope():
    old = records("second")
    trials = old["trials"]
    for i, t in enumerate(trials):
        account = old["openings"][i // 4]
        adopted(account, t, account["records"][i % 4], 9200)
    summary = summarize(trials)
    del summary["verdicts"]
    return trials, summary


def run():
    verify_source("HALVES.zh.md", PIN)
    _, old = old_scope()
    marks = second.history(records("turn"))
    openings = [open_account(seed, shift=10100) for seed in range(448, 544)]
    trials = []
    for entry in openings:
        for initial, t in zip(
            entry["records"], second.execute(entry, marks, shift=10200, future=10300), strict=True
        ):
            adopted(entry, t, initial, 10200)
            trials.append(t)
    return dict(
        protocol=PIN,
        sources=CHECKS,
        marks=marks,
        openings=openings,
        trials=trials,
        previous=old,
        summary=summarize(trials),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
