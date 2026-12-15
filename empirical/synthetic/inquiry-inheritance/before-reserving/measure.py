"""Repeat of R1. Reads compact records and no simulator or policy code."""
from fractions import Fraction
from itertools import product
import json
import math
import sys

from score import load, need

KEYS = [f"{site}/{kind}" for site in "01" for kind in ("new", "retire", "other")]
UNIT = 131072


def mean(x):
    return math.fsum(x)/len(x) if x else 0.


def side(r):
    return str(r["assigned"][0])


def key(r):
    return f'{side(r)}/{r["group"]}'


def seen(r):
    return r["paths"][side(r)][r["assigned"][1]]


def learn(train, arrived=False):
    entries = {k: {a: [] for a in "DC"} for k in KEYS}
    for row in train:
        if row["paths"]:
            value = seen(row)["received"]
            entries[key(row)][row["assigned"][1]].append(
                int(value is not None) if arrived else (value or 0))
    policy = {}
    for k, table in entries.items():
        d, c = table["D"], table["C"]
        prefer = d and c and Fraction(sum(c), len(c)) > Fraction(sum(d), len(d))
        policy[k] = "C" if prefer else "D"
    return policy


def source(train, station, copy=False):
    rows = [r for r in train if r["paths"] and key(r) == station+"/new"]

    def metric(r, a):
        z = r["paths"][station][a]
        return z["copy"] if copy else z

    by = {a: [r for r in rows if r["assigned"][1] == a] for a in "DC"}
    scores = {}
    for a in "DC":
        paths = [metric(r, a) for r in by[a]]
        scores[a] = [mean([metric(r, a)["q"] for r in rows]), mean([p["q"] for p in paths]),
                     mean([(p["earned"] or 0)/UNIT for p in paths]),
                     mean([(p["received"] or 0)/UNIT for p in paths])]
    gaps = [d-c for d, c in zip(scores["D"], scores["C"], strict=True)]
    return dict(n={a: len(by[a]) for a in by}, means=scores, DminusC=gaps,
                shifts=[b-a for a, b in zip(gaps, gaps[1:])],
                undelivered={a: sum(metric(r, a)["received"] is None for r in by[a]) for a in by})


def cell(rows, k):
    site, kind = k.split("/")
    paths = [r["paths"][site] for r in rows if r["paths"] and r["group"] == kind]
    return {a: dict(n=len(paths), q=mean([p[a]["q"] for p in paths]),
                    both=sum(p[a]["passed"] for p in paths),
                    earned=mean([(p[a]["earned"] or 0)/UNIT for p in paths]),
                    sent=mean([(p[a]["received"] or 0)/UNIT for p in paths]))
            for a in "DC"}


def quality(cells, n, policy):
    parts = [cells[k][policy[k]] for k in KEYS]
    return math.fsum(p["n"]*p["q"] for p in parts)/(2*n)


def contrast(test, policy, base):
    """Each wallet is compared only where there are two G accounts."""
    out = {}
    for i in "01":
        changes = []
        for row in test:
            if not row["paths"]:
                continue
            k = i+"/"+row["group"]
            z = row["paths"][i]
            p, b = z[policy[k]], z[base[k]]
            pair = bool(p["end"] and b["end"])
            if pair:
                need(p["end"][0]-b["end"][0] == p["end"][1]-b["end"][1], "cash split")
            changes.append((p["q"]-b["q"], int(p["passed"])-int(b["passed"]),
                            p["end"][0]-b["end"][0] if pair else None,
                            int(bool(p["end"]))-int(bool(b["end"]))))
        def tally(j):
            ds = [x[j] for x in changes if x[j] is not None]
            return [sum(d > 0 for d in ds), sum(d < 0 for d in ds), sum(d == 0 for d in ds)]
        out[i] = dict(q=tally(0), postedBalance=tally(2), opened=tally(3),
                      meanChange=math.fsum(x[0] for x in changes)/len(test))
        if i == "0":
            out[i]["both"] = tally(1)
    return out


def validate(rows, old):
    seeds = (list(range(1275101, 1275357))+list(range(1276101, 1276229)) if old else
             list(range(1281001, 1285097))+list(range(1287001, 1288025)))
    need([r["seed"] for r in rows] == seeds, "incomplete starts")
    split = 256 if old else 4096
    for i, r in enumerate(rows):
        training = i < split
        need(bool(r["assigned"]) == training, "bad split")
        if not r["paths"]:
            continue
        need(set(r["paths"]) == ({side(r)} if training else set("01")), "wrong sites")
        paired = training and r["group"] == "new"
        for z in r["paths"].values():
            need(set(z) == (set("DC") if paired or not training else {r["assigned"][1]}),
                 "missing arm")
            if r["same"] and len(z) == 2:
                need(z["C"] == z["D"], "identical letters, different results")
            for path in z.values():
                need(("copy" in path) == paired, "missing comparison")
                for p in [path, path["copy"]] if paired else [path]:
                    need(-3 <= p["q"] <= 1, "invalid quality")
                    got = p["received"] is not None
                    if p["earned"] is None:
                        need(not got and p["end"] is None and not p["q"] and not p["passed"],
                             "income without work")
                    else:
                        need(min(p["end"]) >= 0 and (p["received"] == p["earned"] if got
                             else min(p["end"]) < 16*1024), "receipt does not balance")
    return rows[:split], rows[split:]


def measure(rows, old=False):
    train, test = validate(rows, old)
    causes = {s: dict(actual=source(train, s), copy=source(train, s, True)) for s in "01"}
    if old:
        return causes
    cells = {k: cell(test, k) for k in KEYS}
    value = lambda p: quality(cells, len(test), p)
    cash = learn(train)
    for row in test:
        if row["paths"]:
            need(row["choice"] == [cash[s+"/"+row["group"]] for s in "01"], "choice mismatch")
    rules = dict(cash=cash, arrival=learn(train, True), D=dict.fromkeys(KEYS, "D"),
                 C=dict.fromkeys(KEYS, "C"), swap={k: cash[str(1-int(k[0]))+k[1:]] for k in KEYS})
    best = {}
    for name, n in (("bySite", 2), ("byAction", 3)):
        tables = {"".join(actions): {k: actions[int(k[0]) if n == 2 else i % 3]
                                     for i, k in enumerate(KEYS)}
                  for actions in product("DC", repeat=n)}
        best[name] = {a: value(p) for a, p in tables.items()}
        rules[name] = tables[max(best[name], key=best[name].get)]
    values = {k: value(p) for k, p in rules.items()}
    subs = [learn(train[i:i+256]) for i in range(0, len(train), 256)]
    return dict(R3=all(values["cash"] > values[n] for n in ("arrival", "bySite", "byAction")),
                R4=all(min(causes[s]["actual"]["n"].values()) > 0 and
                       sign*causes[s]["actual"]["DminusC"][-1] > 0 and
                       sign*(cells[s+"/new"]["D"]["q"]-cells[s+"/new"]["C"]["q"]) > 0
                       for s, sign in (("0", 1), ("1", -1))),
                entered=[sum(bool(r["paths"]) for r in batch) for batch in (train, test)],
                diagnostic=causes, cells=cells, quality=values, oracle=best, policies=rules,
                blocks=[dict(policy=p, q=value(p)) for p in subs],
                changes={a: contrast(test, cash, rules[a]) for a in ("C", "D", "arrival", "swap")})


if __name__ == "__main__":
    print(json.dumps(measure(load(sys.argv[1]), sys.argv[2:] == ["--old"]), indent=2,
                     allow_nan=False))
