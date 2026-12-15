"""Replay the original, adverse, in-sample and fresh studies, one at a time."""

import gc
from importlib import import_module
import json
import sys

from evidence import PINS, audit_rows, checked, price_checks, repeated, verdict
from paid import PAIRS, canonical, require

SETS = (
    "price",
    "challenge",
    "readback",
    "appeal",
    "pursuit",
    "extension",
    "arrival",
    "after",
    "turn",
    "second",
    "halves",
)


def check_founding(data):
    births, maintained = set(), set()
    for t in data["trials"]:
        reference = t["history"]
        for s in t["scenes"]:
            a, i, x, b = s["roles"]
            seen = {tuple(o["pair"]) for o in reference["blocks"][s["loss"]]["arrivals"]}
            require(s["prior"] == (tuple(sorted((a, i))) in seen), "misplaced calibration")
            c = s.get("continued")
            if not c:
                continue
            pair = tuple(c["pair"])
            require(c["new"] == (pair not in seen), "borrowed a predecessor")
            if not c["new"]:
                require(
                    c["review"]["start"]
                    == reference["continued"][PAIRS.index(pair)]["extra"]["end"],
                    "old account changed",
                )
                continue
            key = (t["seed"], pair)
            births.add(key)
            cash = reference["initial"][PAIRS.index(pair)]["C"]["end"] - len(c["route"])
            f = c["founding"]
            for stage in ("D", "E"):
                r = f[stage]
                require(r["start"] == cash, "restarted a wallet")
                for _, _, num, price, end, _ in r["paid"]:
                    cash -= num * price
                    require(end == cash and cash >= 64, "purchase")
                require(cash == r["end"], "lost cash")
            if f["extra"] is None:
                require(cash < 256, "unexplained missing review")
                continue
            cash -= 256
            require(f["extra"]["end"] == cash, "free test")
            for r in c["renewed"].values():
                require(
                    r["start"] == cash and r["end"] >= 64 and r["end"] + r["paid"] == cash,
                    "left the route but kept a free message",
                )
                require([e[:3] for e in r["route"]] == [(a, b, b)], "needed the intermediary")
            if c["both"] and c["extended"]:
                maintained.add(key)
    require(len(births) == 15 and len(maintained) == 13, "changed denominator")


def check_after(data):
    old = json.loads(checked("extension"))
    count = 0
    for t in old["trials"]:
        for first in t["records"]:
            second = data["trials"][count]
            require(
                second["seed"] == t["seed"]
                and second["inherited"] == first["outgoing"]
                and second["start"] == first["end"]
                and len(second["children"]) == 4,
                "lost history",
            )
            count += 1
            for future in second["children"]:
                for name, r in future["uses"].items():
                    require(
                        r["end"] + r["cost"] == first["end"] and r["end"] >= 64, "credit leakage"
                    )
                    require(
                        r["used"] or (r["quality"] == 0 and r["changed"] == 0), "unannounced use"
                    )
                    if name == "confirmed" and first["action"] == "unresolved":
                        require(not r["used"], "unverified delivery")
    require(count == len(data["trials"]) == 128, "lost primary")


def verify(name):
    require(name in SETS, "no such experiment")
    data = import_module(name).run()
    require(canonical(data) == checked(name), "archive replay mismatch", name)
    if name == "price":
        price_checks(data)
    elif name == "readback":
        require(verdict(data) == "do not replace", "rewrote old result")
    elif name in ("challenge", "appeal"):
        for t in data["trials"]:
            repeated(t, name)
    elif name in ("pursuit", "extension"):
        for t in data["trials"]:
            audit_rows(t)
    elif name == "arrival":
        check_founding(data)
    elif name == "after":
        check_after(data)
    else:
        import receipts

        receipts.verify(data, name)
    decisions = (
        {"readerRefuted": data["summary"]["at352"]["readerRefuted"]}
        if name == "challenge"
        else data["summary"]["verdicts"]
    )
    print(name, len(data["trials"]), decisions, flush=True)


if __name__ == "__main__":
    require(set(SETS) == set(PINS), "unpinned source")
    for item in sys.argv[1:] or SETS:
        verify(item)
        gc.collect()
