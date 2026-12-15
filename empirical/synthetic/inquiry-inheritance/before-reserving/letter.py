"""Exploratory, one training letter at a time. No new samples."""
from collections import Counter
import json
from pathlib import Path

import score
from score import book, evaluate, first, gpass, group, need, outcome

HERE = Path(__file__).resolve().parent


def replace(r, how):
    z = r["B"]["actual"]
    if how == "copy":
        path = z["copy"]
    else:
        post = z["return"]
        if not post or post["receipt"] is None:
            return r
        value = min(post["end"])-min(r["B"]["D"]["end"]) if how == "net" else None
        path = {"return": {"receipt": value}}
    return {**r, "B": {**r["B"], "actual": path}}


def details(r, path):
    post = path["return"]
    g = path["tails"]
    return dict(passed=gpass(path), quality=first.q(g, 0),
                receipt=post and post["receipt"], end=post and post["end"])


def compare(test, original, swapped):
    """Gains from the actual history relative to the one changed training letter."""
    out = {}
    for i, site in enumerate(score.SITES):
        paths = [(r, outcome(r, i, original), outcome(r, i, swapped))
                 for r in test if "B" in r]
        different = [(r, x, y) for r, x, y in paths if x["E"]["received"] != y["E"]["received"]]
        if not different:
            continue
        counts = Counter()
        for r, x, y in different:
            if x["return"] and y["return"]:
                for wallet in range(2):
                    a, b = (z["return"]["end"][wallet] for z in (x, y))
                    counts[f"{wallet}/" + ("up" if a > b else "down" if a < b else "tie")] += 1
            else:
                counts["missing"] += 1
            a, b = (bool(z["return"] and min(z["return"]["end"]) >= 48*1024) for z in (x, y))
            counts["reserve/" + ("added" if a and not b else "lost" if b and not a else "same")] += 1
        out[site] = dict(letters=len(different), wallets=counts)
        if i == 0:
            for label, flag in (("won", True), ("lost", False)):
                out[site][label] = [r["seed"] for r, x, y in different
                                    if gpass(x) != gpass(y) and gpass(x) == flag]
    return out


def inspect(rows):
    train, test = rows[:256], rows[256:]
    cash, raw = book(train, "cash")
    changes, witnesses = {}, []
    strict = dict(cash)
    for how in ("copy", "masked", "omit"):
        cases = []
        for i, r in enumerate(train):
            if "B" not in r:
                continue
            altered = train[:i] + ([] if how == "omit" else [replace(r, how)]) + train[i+1:]
            rule, tab = book(altered, "cash")
            if how == "omit":
                for k in strict:
                    if rule[k] == "D":
                        strict[k] = "D"
            delta = [k for k, v in rule.items() if v != cash[k]]
            if not delta:
                continue
            k = f"{r['assigned'][0]}/{group(r)}"
            need(delta == [k], "changed an unrelated cell")
            change = compare(test, cash, rule)
            z = r["B"]["actual"]
            actual, shadow = (details(r, p) for p in (z, z["copy"]))
            paid = all(p["receipt"] is not None for p in (actual, shadow))
            trigger = (how == "copy" and k.startswith("0/") and z["E"]["action"] == "new"
                       and paid and actual["passed"] and not shadow["passed"]
                       and change.get("split", {}).get("won") and change["split"]["lost"])
            if trigger:
                witnesses.append(r["seed"])
            cases.append(dict(seed=r["seed"], sent=r["assigned"][1], group=k,
                              bothPosted=paid, before=raw[k], after=tab[k], effect=change,
                              true=actual, copy=shadow))
        changes[how] = cases
    identical = 0
    for r in test:
        if "B" in r and r["B"]["D"]["letter"] == r["B"]["D"]["received"]:
            for site in score.SITES:
                d, c = (r["B"][site][k] for k in "DC")
                need(d == {k: c[k] for k in d}, "unseen envelope label leaked")
            identical += 1
    net = book([replace(r, "net") if "B" in r else r for r in train], "cash")[0]
    return dict(witness=witnesses, identical=identical, changes=changes,
                methods={k: dict(table=rule, result=evaluate(test, rule),
                                 effectOfOriginal=compare(test, cash, rule))
                         for k, rule in (("stable", strict), ("net", net))})


if __name__ == "__main__":
    print(json.dumps(inspect(score.load(HERE/"ledger.jsonl.gz")), indent=2, allow_nan=False))
