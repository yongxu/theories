"""Read the frozen receipts. No generator, study code or participant state."""
from collections import Counter
from fractions import Fraction
import gzip
from itertools import product
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "room"))
import grade

need = grade.need
first = grade.first
S = 1024
SITES = ["split", "hold"]
ACTIONS = ("new", "retire", "other")
STYLES = ("cover", "fixed", "late", "live", "extra")
LEARNED = ("cash", "copy", "arrived", "ignoreSite", "ignoreAction")


def group(row):
    k = row["B"]["D"]["action"]
    return k if k in ACTIONS else "other"


def book(train, what):
    observed = []
    for row in train:
        if "B" not in row:
            continue
        site, sent = row["assigned"]
        branch = row["B"]["actual"]
        post = (branch["copy"] if what == "copy" else branch)["return"]
        value = post and post["receipt"]
        score = int(value is not None) if what == "arrived" else (value or 0)
        observed.append((site, group(row), sent, score))
    policy, counts = {}, {}
    for i, k in product(range(2), ACTIONS):
        key = f"{i}/{k}"
        sample = [(a, s) for j, g, a, s in observed if (what == "ignoreSite" or i == j)
                  and (what == "ignoreAction" or k == g)]
        data = [[s for b, s in sample if b == a] for a in "DC"]
        d, c = data
        favor = d and c and Fraction(sum(c), len(c)) > Fraction(sum(d), len(d))
        policy[key] = "C" if favor else "D"
        counts[key] = [[len(v), sum(v)] for v in data]
    return policy, counts


def gpass(path):
    tails = path["tails"]
    return ([g["action"] for g in tails] == ["keep", "reverse"]
            and all(first.excess(tails, i) for i in range(2)))


def result(r, style):
    if "A" not in r:
        return dict(open=False, joint=False, later=False, F=0., G=0., end=None)
    if style == "extra":
        d, path = r["B"]["D"], r["B"]["split"]["D"]
    else:
        d, path = r["A"]["D"], r["A"][style]
    tails, f = path["tails"], path["F"]
    later = gpass(path)
    joint = later and first.joint(r) and d["action"] == "new" and first.excess([d], 0)
    return dict(open=bool(tails), joint=joint, later=later, F=f["use"]["quality"],
                G=first.q(tails, 0), end=f["end"])


def timing(test):
    data = {k: [result(r, k) for r in test] for k in STYLES}
    base = data["cover"]
    table = {}
    for kind, paths in data.items():
        table[kind] = {k: sum(row[k] for row in paths) for k in ("open", "joint", "later")}
        for metric in ("F", "G"):
            table[kind][metric] = math.fsum(row[metric] for row in paths)/len(paths)
        table[kind]["walletAtF"] = [math.fsum(row["end"][i] for row in paths if row["end"])
                                    /S/sum(row["end"] is not None for row in paths)
                                    if any(row["end"] for row in paths) else None for i in (0, 1)]
        for metric in ("open", "joint", "later"):
            table[kind][metric+"Changes"] = {label: [r["seed"]
                for r, x, y in zip(test, base, paths, strict=True)
                if x[metric] != y[metric] and y[metric] == added]
                for label, added in (("won", True), ("lost", False))}
    selected, witness = [], []
    for i, r in enumerate(test):
        if (base[i]["joint"] and not data["extra"][i]["joint"]
                and not data["fixed"][i]["joint"]
                and min(r["A"]["cover"]["F"]["start"]) >= (80+97)*512):
            selected.append(r["seed"])
            if data["live"][i]["joint"] and not data["late"][i]["joint"]:
                witness.append(r["seed"])
    n = table["live"]["later"]
    return dict(table=table, selected=selected, witness=witness, F1=bool(witness),
                F2=(not table["live"]["openChanges"]["lost"] and n >= table["cover"]["later"]
                    and n > max(table[k]["later"] for k in ("fixed", "late"))))


def reopened(test):
    out = Counter()
    ids = []
    for r in test:
        if "B" not in r:
            continue
        b = r["B"]
        if r["lexicon"][b["D"]["letter"]] != [1, [[4, 0]]]:
            continue
        out["zero"] += 1
        d, c = (b["split"][a] for a in "DC")
        e = c["E"]
        out["Dopen"] += bool(d["tails"])
        out["Copen"] += bool(c["tails"])
        out["new"] += e["action"] == "new"
        for name, path in (("D", d), ("C", c), ("wrong", b["wrong"]), ("copy", c["copy"])):
            out[name] += gpass(path)
        if (first.joint(r) and d["tails"] and e["action"] == "new" and
                grade.axes(r, e) == [r["gates"][0]] and first.excess([e], 0) and gpass(c)
                and not any(map(gpass, [d, b["wrong"], c["copy"]]))):
            ids.append(r["seed"])
    return dict(E1=bool(ids), witness=ids, counts=out)


def outcome(r, i, key):
    if key == "ifZero":
        zero = r["lexicon"][r["B"]["D"]["letter"]] == [1, [[4, 0]]]
        return r["B"][SITES[i]]["C" if zero else "D"]
    return r["B"][SITES[i]][key[f"{i}/{group(r)}"]]


def evaluate(test, key):
    sites = {}
    for i, name in enumerate(SITES):
        samples = [outcome(r, i, key) for r in test if "B" in r]
        sites[name] = dict(quality=math.fsum(first.q(z["tails"], 0) for z in samples)/len(test),
                           opened=sum(bool(z["tails"]) for z in samples),
                           posted=sum(bool(z["return"] and z["return"]["receipt"] is not None)
                                      for z in samples))
        if i == 0:
            sites[name]["later"] = sum(map(gpass, samples))
    sites["mean"] = sum(sites[k]["quality"] for k in SITES)/2
    return sites


def decide(train, test):
    rules, entries = {}, {}
    for k in LEARNED:
        rules[k], entries[k] = book(train, k)
    for row in test:
        if "B" in row:
            need(row["choice"] == {k: [p[f"{i}/{group(row)}"] for i in range(2)]
                                    for k, p in rules.items()}, "disagrees with prior plan")
    rules["swap"] = {f"{i}/{g}": rules["cash"][f"{1-i}/{g}"]
                     for i, g in product(range(2), ACTIONS)}
    rules["ifZero"] = "ifZero"
    for k in "DC":
        rules[k] = dict.fromkeys(rules["cash"], k)
    scores = {name: evaluate(test, p) for name, p in rules.items()}
    for label, length in (("bySite", 2), ("byAction", 3)):
        candidates = {}
        for table in product("DC", repeat=length):
            key = {f"{i}/{g}": table[i if length == 2 else k]
                   for i in range(2) for k, g in enumerate(ACTIONS)}
            candidates["".join(table)] = evaluate(test, key)["mean"]
        scores[label] = dict(mean=max(candidates.values()), all=candidates)
    wins, losses, shifts, fromBoth = [], [], [], []
    for r in test:
        if "B" not in r:
            continue
        full, blind = (outcome(r, 0, rules[k]) for k in ("cash", "copy"))
        if full["E"]["received"] != blind["E"]["received"]:
            shifts.append(r["seed"])
        if gpass(full) != gpass(blind):
            (wins if gpass(full) else losses).append(r["seed"])
    for r in train:
        if "B" in r:
            z = r["B"]["actual"]
            if (z["E"]["letter"] != z["E"]["received"] and all(
                    p["return"] and p["return"]["receipt"] is not None for p in (z, z["copy"]))):
                fromBoth.append(r["seed"])
    return dict(R1=all(scores["cash"]["mean"] > scores[x]["mean"]
                       for x in ("arrived", "byAction", "bySite")),
                R2=bool(wins), won=wins, lost=losses, changedLetters=shifts, bothSent=fromBoth,
                tables=rules, accounts=entries, scores=scores,
                through={i: book(train[:i], "cash")[0] for i in (0, 32, 64, 128, 192, 256)})


def summarize(rows):
    train, test = rows[:256], rows[256:]
    for section, group_rows, ids in (("train", train, range(1275101, 1275357)),
                                     ("test", test, range(1276101, 1276229))):
        need([(r["part"], r["seed"]) for r in group_rows] == [(section, i) for i in ids],
             "missing or altered entries")
    t, e, d = timing(test), reopened(test), decide(train, test)
    return dict(verdict={key: z[key] for z in (t, e, d) for key in z if key in
                         ("F1", "F2", "E1", "R1", "R2")},
                entered=[sum("B" in r for r in batch) for batch in (train, test)],
                extra=[sum("B" in r and bool(r["B"]["reserve"]) for r in batch)
                       for batch in (train, test)],
                timing=t, reopened=e, returnTest=d)


def load(path):
    with gzip.open(path, "rt", encoding="ascii") as stream:
        return [json.loads(line) for line in stream]


if __name__ == "__main__":
    print(json.dumps(summarize(load(sys.argv[1])), indent=2, allow_nan=False))
