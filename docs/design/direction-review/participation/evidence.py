"""Independent accounting for the stored experiments and the reader's decision.

Archive pins identify the data for this report. They are not signatures.
For a new experiment use a fresh plan and recording, not one of these pins.
"""

from collections import Counter
from hashlib import sha256
import gzip
import json

from paid import HERE, PAIRS, require, wire
from reader import FIXED, authorize

PINS = {
    "halves": "71805fa487fde5750870a5d2bb423be70cba402883ab3dd5471756fd89daa44a",
    "second": "f7216f84d22fbee4810f91b005de4a405c634b583a05de52e3dab3c7cfc4e4fd",
    "turn": "e5be59d210b0884b15cd3c847b145260f3b990e27522a51488b041329cd1ab9b",
    "after": "3fd78af151322771c8b3daed63da84f5ca3c3872d5ce50b8904736104a66b64a",
    "extension": "a1c9ab8e3347872c85a14db48a02a863ab824401b0987190ef32d0c61005cd5b",
    "arrival": "fdb82b9b9d8a6728b232b96d529978580fad94c02a74683b20438b9799721998",
    "price": "4a0778d6f3991d79cda7b20095c0af9e4043861d007973057085752e30974358",
    "challenge": "84bac7c0c4b30af06f16b2e1db1b3fd9a5345b1cf6293f6e0d4aa6ae9e3f0ed5",
    "readback": "e3640c9fe8b84d8cccae631ae15e43941c9c4f4f0e5041aabb1d44969adf6a66",
    "appeal": "27e5a5758b4d808af19e8cad0649c151728a92decb50a92d19a5865c5dec5041",
    "pursuit": "00bf8c126c876110bcf9aabd209d5374593ce62c93698c47265f4072e432fadc",
}
EMPTY = sha256(wire.EMPTY).hexdigest()


def checked(name, raw=None):
    source = (HERE / (name + ".json.gz")).read_bytes() if raw is None else raw
    require(sha256(source).hexdigest() == PINS[name], "unrecognized record", name)
    return gzip.decompress(source)


def chain(entry, first):
    cash = 4192
    for piece in [first["C"]] + ([entry["D"], entry["E"]] if entry else []):
        require(piece["start"] == cash, "unfunded predecessor")
        for _, _, n, price, end, _ in piece["paid"]:
            cash -= n * price
            require(cash == end and cash >= 0, "bad transfer")
        require(piece["end"] == cash, "lost purchase")
    if entry:
        require(entry["extra"]["end"] == cash - 256, "unpaid check")


def audit_rows(trial):
    """Checks the actual purchase rule from cash inequalities, not allowance()."""
    purchases = {}
    programs = {EMPTY: wire.EMPTY}
    if isinstance(trial["initial"], dict) and "blocks" in trial["initial"]:
        old = trial["initial"]
        inputs = zip(old["continued"], old["initial"], strict=True)
    else:
        inputs = [(trial["continued"], trial["initial"])]
    for part, first in inputs:
        chain(part, first)
        if part:
            raw = part["E"]["report"].encode()
            programs[sha256(raw).hexdigest()] = raw
    for r in trial["records"]:
        action = r["action"]
        if action == "absent":
            require("paid" not in r and "start" not in r, "absent but billed")
            continue
        prior = programs[r["incoming"]]
        n = len(r["receipt"])
        fee = r["price"] * len(r["route"])
        reserve = 99 if r["later"] and r["policy"] == "leave" else 64
        need = 320 if r["policy"] == "full" else reserve + 32
        paid = 32 * n + (fee if n else 0)
        require(
            r["fee"] == fee
            and paid == r["paid"]
            and r["start"] == r["end"] + paid
            and 64 <= r["end"]
            and 0 <= n <= 8,
            "lost funding",
            r,
        )
        if not n:
            a = "empty" if prior == wire.EMPTY else ("blocked" if not r["route"] else "wait")
            require(
                a == action
                and "assessment" not in r
                and r["incoming"] == r["outgoing"]
                and (a != "wait" or r["start"] < need + fee),
                "false absence",
            )
            continue
        require(
            prior != wire.EMPTY
            and r["route"]
            and r["start"] >= need + fee
            and r["end"] >= reserve
            and (r["policy"] != "one" or n == 1),
            "unfunded",
        )
        after = {
            "keep": prior,
            "retire": wire.EMPTY,
            "flip": wire.rescale(prior, -1),
            "unresolved": prior,
        }[action]
        digest = sha256(after).hexdigest()
        require(r["outgoing"] == digest, "not the actual bytes")
        programs[digest] = after
        for batch, receipt in enumerate(r["receipt"]):
            key = r["key"], r["shift"], r["world"], batch
            require(purchases.setdefault(key, receipt) == receipt, "policy-dependent reading")
        if action == "unresolved":
            require((r["policy"] == "one" or r["end"] < reserve + 32) and n < 8, "unforced stop")
        if action == "retire":
            require(n == 8, "premature retirement")
        a = r["assessment"]
        q = a["quality"]
        val = 0 if action == "unresolved" else (-1 if any(v > q[action] for v in q.values()) else 1)
        require(
            a["judgment"] == val
            and a["strict"] == (action in ("keep", "flip") and q[action] > 0.2025),
            "wrong merit",
        )


def state(r):
    return r.get("end"), r.get("outgoing")


def starts(r):
    return r.get("start"), r.get("incoming")


def initial(entry):
    if entry is None:
        return None, None
    return entry["extra"]["end"], sha256(entry["E"]["report"].encode()).hexdigest()


def price_checks(data):
    for t in data["trials"]:
        audit_rows(t)
        rows = t["records"]
        for query in t["rows"]:
            pair = tuple(query["pair"])
            k = PAIRS.index(pair)
            g = t["initial"]["blocks"][query["firstLoss"]]
            inherited = any(tuple(a["pair"]) == pair for a in g["arrivals"])
            before = initial(t["initial"]["continued"][k] if inherited else None)
            successful = {}
            for layout, group in query["runs"].items():
                for rule, ids in group.items():
                    prev = before
                    trace = [rows[i] for i in ids]
                    for j, e in enumerate(trace):
                        require(
                            starts(e) == prev and e["policy"] == rule and e["loss"] == (0, 2, 1)[j],
                            "invalid price history",
                        )
                        prev = state(e)
                    successful[layout, rule] = all(
                        x.get("assessment", {}).get("strict") for x in trace
                    )
                    if before[0] and before[1] != EMPTY and all(x["route"] for x in trace):
                        require(
                            before[0] % 32 == 0
                            and before[0] <= 352
                            and 1 <= sum(x["fee"] for x in trace) <= 29,
                            "alignment assumption",
                        )
                require(successful[layout, "batch"] == successful[layout, "leave"], "sameRoom")
            require(not successful["local", "batch"] or successful["ring", "batch"], "P4")


def repeated(t, name):
    """Validate all reachable edges of the stored script trie and independently sum it.
    Check four windows, no resetting. Only the final position can ignore B/L.
    """
    audit_rows(t)
    opening = initial(t["continued"])
    rows = t["records"]
    histories = t.get("paths")
    if histories is None:
        histories = {
            p: [item[i] for item in t["histories"]]
            for i, p in enumerate(("full", "batch", "leave"))
        }
    shift = {"challenge": 2100, "readback": 3100, "appeal": 4100}[name]
    incoming = list(map(starts, rows))
    ends = list(map(state, rows))
    event = [(("mix", "mixflip", "erase", "stay").index(r["world"]) * 2 + r["price"]) for r in rows]
    values = [r.get("assessment", {}).get("judgment", 0) for r in rows]
    touched = set()
    scores = {}
    marks = {}
    for rule, paths in histories.items():
        require(len(paths) == 4096, "incomplete tree")
        total = 0
        for index, path in enumerate(paths):
            require(len(path) == 4, "shortened trajectory")
            prev = opening
            script = 0
            for j, i in enumerate(path):
                require(incoming[i] == prev, "reset or borrowed program")
                script = 8 * script + event[i]
                prev = ends[i]
                total += values[i]
                if (j, i, rule) in marks:
                    continue
                r = rows[i]
                if rule in ("BL", "LB"):
                    expected = "batch" if ((r["start"] >= 320) == (rule == "BL")) else "leave"
                elif rule in FIXED:
                    expected = "batch" if (rule + "B")[j] == "B" else "leave"
                else:
                    expected = rule
                require(
                    r["shift"] == shift + j * 100
                    and r["loss"] == (0, 2, 1, 3)[j]
                    and r["later"] == (j < 3)
                    and r["policy"] == expected,
                    "future or wrong rule",
                )
                marks[j, i, rule] = 1
                touched.add(i)
            require(script == index, "wrong script")
        scores[rule] = total
        observed = t["net"][rule] if "net" in t else t["tallies"][rule]["allNet"]
        require(total == observed, "miscounted")
    require(touched == set(range(len(rows))), "unaccounted record")
    return scores


def verdict(data):
    """Called on a pinned, replayed trial. Never trust a proposed 'realized' flag."""
    require([t["seed"] for t in data["trials"]] == list(range(120, 152)), "wrong people")
    wins = 0
    total = Counter()
    for t in data["trials"]:
        revenue = repeated(t, "readback")
        total.update(revenue)
        if revenue["BL"] > max(revenue[r] for r in FIXED):
            # A strict win requires a genuine action difference, not just a different label.
            rows = t["records"]
            frozen = "BBB" if t["balance"] >= 320 else "LLL"

            def changed(i, j):
                x, y = rows[i], rows[j]
                return (x["action"], x["end"], x["outgoing"]) != (
                    y["action"],
                    y["end"],
                    y["outgoing"],
                )

            require(
                any(
                    changed(i, j)
                    for a, b in zip(t["paths"]["BL"], t["paths"][frozen], strict=True)
                    for i, j in zip(a, b, strict=True)
                ),
                "no realized effect",
            )
            wins += 1
    facts = dict(net=total, starts=len(data["trials"]), wins=wins, realized=True)
    require(facts == data["summary"]["all"]["evidence"], "unsupported promotion")
    return authorize(data["issued"]["both"], facts)


if __name__ == "__main__":
    print(verdict(json.loads(checked("readback"))))
