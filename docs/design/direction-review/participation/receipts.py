"""Checks in addition to byte-for-byte replay. Reconstruct each continuation
from the preceding bytes and amount. Compare all consumers of a given block.
"""

from collections import Counter
from hashlib import sha256

from evidence import audit_rows
from paid import require, wire


def letter(prior, action):
    if action == "retire":
        return wire.EMPTY
    return wire.rescale(prior, -1) if action == "flip" else prior


def audit_payment(r, before, cash):
    funded = r["action"]
    units = len(r["receipt"])
    require(
        r["start"] == cash >= 64
        and len(r["route"]) == r["fee"] == 1
        and r["incoming"] == sha256(before).hexdigest(),
        "wrong opening",
    )
    if not units:
        require(
            funded == ("empty" if before == wire.EMPTY else "wait")
            and (before == wire.EMPTY or cash < 97),
            "missing receipt",
        )
    else:
        require(before != wire.EMPTY and units <= 8, "impossible reading")
        if funded == "unresolved":
            require(units < 8 and r["end"] < 96, "could buy another batch")
        elif funded == "retire":
            require(units == 8, "early end")
        else:
            require(funded in ("keep", "flip"), "unknown decision")
    price = 32 * units + int(units > 0)
    require(price == r["paid"] and r["end"] == cash - price >= 64, "unpaid")
    out = letter(before, funded)
    require(sha256(out).hexdigest() == r["outgoing"], "incorrect bytes")
    return out


def verify_next(events, archive, cash):
    for r in events:
        audit_payment(r, archive, cash)


def controls(t, archive):
    controls = t["control"]
    sign = controls["sign"]
    cash = t["start"]
    require((sign is None) == (archive == wire.EMPTY), "dropped orientation")
    if sign is not None:
        verify_next(sign["check"], wire.rescale(archive, -1), cash)
    funds = controls["funds"]
    verify_next(funds["full"], archive, 321)
    if funds["threshold"] is not None:
        verify_next(funds["at"], archive, funds["threshold"])
        verify_next(funds["below"], archive, funds["threshold"] - 1)
    for fee, test in zip((1, 32), controls["price"], strict=True):
        require(
            test["fee"] == fee and (test["raw"] is None) == (cash < 64 + fee), "borrowed authority"
        )
        if test["raw"] is not None:
            verify_next(test["raw"], archive, cash - fee)


def intervention(x, after, registry, public):
    r = x["attempt"]
    d = x["revision"]
    if d["receipt"]:
        require(
            len(d["receipt"]) == len(r["receipt"]) == 1 and d["receipt"] != r["receipt"],
            "read again",
        )
        token = (*public, 1)
        require(registry.setdefault(token, d["receipt"][0]) == d["receipt"][0], "changed batch")
    for method, cost in d["fees"].items():
        require(cost in (0, 32) and r["end"] - cost >= 64, "negative reserve")
        require(not cost or d["receipt"], "bill without evidence")
        require(not d["issued"][method] or r["action"] in ("keep", "flip"), "issued unknown")
    require(
        d["fees"]["ignore"] == d["fees"]["again"]
        and d["issued"]["ignore"] == d["issued"]["old"] == d["issued"]["silent"],
        "different control",
    )
    require(bool(d["fees"]["again"]) == ("next" in d), "missing continuation")
    if "next" in d:
        for key, fee in (("original", 0), ("reduced", 32)):
            verify_next(d["next"][key], after, r["end"] - fee)
        for a, b in zip(d["next"]["original"], d["next"]["reduced"], strict=True):
            require(
                list(a["receipt"][: len(b["receipt"])]) == list(b["receipt"]),
                "different future observations",
            )


def verify(data, name):
    start, end = {"turn": (320, 352), "second": (352, 448), "halves": (448, 544)}[name]
    openings = data["openings"]
    require(
        [t["seed"] for t in openings] == list(range(start, end))
        and len(data["trials"]) == 4 * len(openings),
        "missing start",
    )
    worlds = ["mix", "mixflip", "erase", "stay"]
    purchases = {}
    costs = Counter()
    registers = Counter()
    for index, a in enumerate(openings):
        audit_rows(a)
        require([r["world"] for r in a["records"]] == worlds, "missing environment")
        for j, first in enumerate(a["records"]):
            t = data["trials"][4 * index + j]
            before = letter(a["continued"]["E"]["report"].encode(), first["action"])
            require(
                t["seed"] == a["seed"]
                and first["start"] == a["continued"]["extra"]["end"]
                and t["source"] == first["world"]
                and t["previous"] == first["action"]
                and t["inherited"] == first["outgoing"] == sha256(before).hexdigest()
                and t["start"] == first["end"],
                "broken link",
            )
            require([c["world"] for c in t["children"]] == worlds, "different futures")
            if name == "turn":
                controls(t, before)
            for e in t["children"]:
                r = e["attempt"]
                out = audit_payment(r, before, t["start"])
                key = (a["seed"], e["world"])
                for k, token in enumerate(r["receipt"]):
                    require(purchases.setdefault((*key, k), token) == token, "different readings")
                for use in e["uses"].values():
                    require(
                        use["cost"] + use["end"] == t["start"]
                        and use["end"] >= 64
                        and (use["used"] or (use["quality"] == 0 and use["changed"] == 0)),
                        "free delivery",
                    )
                actual = e["uses"]["review"]
                require(
                    actual["used"] == (r["action"] in ("keep", "flip"))
                    and actual["cost"] == r["paid"],
                    "incorrect handover",
                )
                if actual["used"]:
                    require(
                        actual["digest"] == r["assessment"]["answer"]
                        and actual["quality"] == r["assessment"]["quality"][r["action"]],
                        "wrong delivery",
                    )
                if name == "turn":
                    continue
                intervention(e, out, purchases, key)
                d = e["revision"]
                if name == "second":
                    for m, v in d["fees"].items():
                        costs[m] += v + r["paid"]
                        registers[m] += d["issued"][m]
                else:
                    for m, choice in e["test"]["policies"].items():
                        require(
                            choice["fee"] in (0, d["fees"]["again"])
                            and (not choice["use"] or actual["used"]),
                            "unsupported intervention",
                        )
                        costs[m] += choice["fee"] + r["paid"]
                        registers[m] += choice["use"]
    if name != "turn":
        reported = data["summary"]["arms" if name == "second" else "results"]
        require(
            set(costs) == set(reported)
            and all(
                costs[m] == v["cost"] and registers[m] == v["used"] for m, v in reported.items()
            ),
            "arm totals",
        )
