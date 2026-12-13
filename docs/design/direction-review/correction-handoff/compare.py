"""Charge each alternative to the same pair, count both directions of change."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from original import FOUR, cases, require, rows, snapshot
from score import status

HERE = Path(__file__).resolve().parent


def compare(src, old, base, row):
    key = [old["seed"], old["rep"]]
    require(all([r["seed"], r["rep"]] == key for r in (base, row)), "unpaired receipts")
    d = src["trials"]["1/twice/test"]["steps"][0]

    def score(r, t):
        return status(t, d["start"], r["lexicon"], old["gates"])

    before = score(base, base["unspent"])
    if row.get("unchanged"):
        return dict(key=key, base=before, after=before, changes=[], deltas=[0, 0], objections=[])
    after = score(row, row["unspent"])
    pending = row["advances"][-1]["owed"]
    objections = []
    for who, party in enumerate(row["parties"]):
        if party:
            rated = {k: score(row, t) for k, t in party.items()}
            a, b, c = [rated[k] for k in ("ignore", "reopen", "noise")]
            objections.append(dict(
                voter=who, decisive=(not pending and b["complete"] and not a["discovered"]
                                      and not c["discovered"]),
                lostDiscovery=a["discovered"] and not b["discovered"],
                gainedDiscovery=not a["discovered"] and b["discovered"],
                lost=a["complete"] and not b["complete"], gained=not a["complete"] and b["complete"],
                vetoLost=a["complete"] and not rated["veto"]["complete"]))
    return dict(key=key, base=before, after=after, changes=row["advances"],
                deltas=[v-u for u, v in zip(base["end"], row["end"], strict=True)],
                objections=objections)


def totals(data):
    changes = [t for t in data if t["changes"]]

    def owed(t):
        return t["changes"] and t["changes"][-1]["owed"]

    def earned(t):
        return not owed(t) and t["after"]["complete"]

    def keys(predicate):
        return [t["key"] for t in changes if predicate(t)]

    def losing_position(t):
        last = t["changes"][-1]
        return [*t["key"], int(last["offset"] > 0), last["owed"]]

    def voters(q):
        return [[*t["key"], v["voter"]] for t in changes for v in t["objections"] if v[q]]

    return dict(n=len(data), affected=len(changes), advances=sum(len(t["changes"]) for t in changes),
                unpaid=[losing_position(t) for t in changes if owed(t)],
                poorer=[[*t["key"], i] for t in changes for i in (0, 1) if t["deltas"][i] < 0],
                gGains=keys(lambda t: t["after"]["usable"] and not t["base"]["usable"]),
                gLosses=keys(lambda t: t["base"]["usable"] and not t["after"]["usable"]),
                previous=sum(t["base"]["complete"] for t in data),
                total=sum(earned(t) for t in data),
                gained=keys(lambda t: earned(t) and not t["base"]["complete"]),
                lost=keys(lambda t: not earned(t) and t["base"]["complete"]),
                review={q: voters(q) for q in ("decisive", "lostDiscovery", "gainedDiscovery",
                                           "lost", "gained", "vetoLost")})


def contrast(records):
    main = totals([r for r in records if not r["key"][1]])
    selected = {str(s): totals([r for r in records if r["key"][0] == s]) for s in FOUR}
    tests = [r for r in records if r["key"] in ([1268346, 0], [1268346, 8])]
    together = all(t["changes"] and not t["changes"][-1]["owed"] and t["after"]["usable"]
                   and (not t["key"][1] or t["after"]["complete"]) for t in tests)
    return dict(sameTwo=together, first=main, repeated=selected)


def main(path):
    with TemporaryDirectory() as tmp:
        data = [compare(src, old, base, new) for (src, old), base, new in
                zip(cases(snapshot(tmp)), rows(HERE/"ledger.jsonl.gz"), rows(path), strict=True)]
    print(json.dumps(contrast(data), indent=2, allow_nan=False))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
