"""Grade H against the original C ceiling, not the possibly depleted G."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from score import S, SITES, need, first, book, group, gpass, evaluate, load
from letter import replace

HERE = Path(__file__).resolve().parent


def audit_order(path, record):
    g = path["tails"]
    start = g[0]["end"] if g else path["F"]["end"]
    need(gpass(path) == record["g"], "wrong G")
    for k in ("post", "read"):
        cash = start
        case = record[k]
        tails = case["tails"]
        for step in (k, "read" if k == "post" else "post"):
            if step == "post":
                send = bool(g and min(cash) >= 16*S)
                expected = dict(g[0]["bills"])["income"] if send else None
                need(case["receipt"] == expected, "changed receipt")
                if send:
                    cash = [a-16*S for a in cash]
            else:
                need(len(tails) == (2 if g and min(cash) >= 48*S else 0), "wrong admission")
                for z in tails:
                    n = round(Fraction(z["use"]["numerator"], 2*S))
                    need(z["start"] == cash and z["received"] == g[0]["letter"] and
                         z["stage"] == "H" and z["stop"] is None and
                         z["bills"] == [["transmit", -16*S], ["select", -8*S], ["work", -24*S],
                                        ["income", n]] and z["end"] == [w-48*S+n for w in cash]
                         and min(z["end"]) >= 0 and z["use"]["r"] == min(cash)-48*S,
                         "history did not fund H")
                    need(len(z["signs"]) == 16 and set(z["signs"]) <= {-1, 1}, "read size")
                if tails:
                    cash = tails[0]["end"]
        need(case["end"] == cash, "bad settlement")
    for a, b in zip(record["post"]["tails"], record["read"]["tails"]):
        need(a["signs"] == b["signs"] and a["action"] == b["action"], "asymmetric review")


def pair(rows, data):
    need(len(rows) == len(data) == 384, "incomplete continuation")
    for r, extra in zip(rows, data, strict=True):
        need(extra["seed"] == r["seed"] and ("B" in r) == (len(extra) > 1), "changed history")
        if "B" not in r:
            continue
        if "assigned" in r:
            audit_order(r["B"]["actual"], extra["actual"])
        else:
            for mode in SITES:
                for a in "DC":
                    audit_order(r["B"][mode][a], extra[mode][a])


def report(test, data, policy, order):
    out = dict(rule=policy, G=evaluate(test, policy))
    for i, mode in enumerate(SITES):
        selected = [extra[mode][policy[f"{i}/{group(row)}"]][order]
                    for row, extra in zip(test, data, strict=True) if "B" in row]
        q = math.fsum(first.q(s["tails"], 0) for s in selected)/len(test)
        out[mode] = dict(open=sum(bool(s["tails"]) for s in selected),
                         posted=sum(s["receipt"] is not None for s in selected), q=q,
                         bothPaid=sum(s["receipt"] is not None and bool(s["tails"])
                                      for s in selected),
                         end=[math.fsum(s["end"][j] for s in selected)/len(selected)/S
                              for j in (0, 1)] if selected else None)
        if i == 0:
            out[mode]["passed"] = sum(map(gpass, selected))
    # G figures in evaluate originally include posting before H. Avoid misattribution.
    for k in SITES:
        del out["G"][k]["posted"]
    return out


def delta(rows, extras, left, right):
    """Left compared with right. Count individuals, not repeated draws."""
    answer = {}
    for i, mode in enumerate(SITES):
        changes = Counter()
        who = dict(added=[], lost=[])
        for row, extra in zip(rows, extras, strict=True):
            if "B" not in row:
                continue
            a, b = [extra[mode][rule[f"{i}/{group(row)}"]][order]
                    for rule, order in (left, right)]
            for k, f in (("work", lambda z: bool(z["tails"])),
                         ("reply", lambda z: z["receipt"] is not None),
                         ("wallet0", lambda z: z["end"][0]),
                         ("wallet1", lambda z: z["end"][1])):
                changes[k+("/up" if f(a) > f(b) else "/down" if f(a) < f(b) else "/same")] += 1
            if i == 0 and gpass(a) != gpass(b):
                who["added" if gpass(a) else "lost"].append(row["seed"])
        answer[mode] = dict(changes=changes, **(who if i == 0 else {}))
    return answer


def cost(pairs):
    witnesses = dict(noStart=[], bothStart=[], lost=[], bothPay=[], bothPayLoss=[])
    for seed, paths in pairs:
        read, post = paths["read"], paths["post"]
        if gpass(read) and not gpass(post):
            witnesses["bothStart" if post["tails"] else "noStart"].append(seed)
            if paths["g"] and not post["tails"]:
                witnesses["lost"].append(seed)
            if all(z["receipt"] is not None for z in (post, read)):
                witnesses["bothPayLoss"].append(seed)
        if all(z["receipt"] is not None for z in (post, read)):
            witnesses["bothPay"].append(seed)
    return witnesses


def summarize(rows, data):
    pair(rows, data)
    train, test = rows[:256], rows[256:]
    sample = data[256:]
    original = book(train, "cash")[0]
    single = book([replace(r, "copy") if r["seed"] == 1275109 else r for r in train], "cash")[0]
    later, changes = [], Counter()
    for r, e in zip(train, data[:256], strict=True):
        if "B" in r:
            p = e["actual"]
            received = p["read"]["receipt"]
            flags = tuple(p[k]["receipt"] is not None for k in ("post", "read"))
            changes[str(flags)] += 1
            r = {**r, "B": {**r["B"], "actual": {"return": {"receipt": received}}}}
        later.append(r)
    delayed = book(later, "cash")[0]
    rolls = dict(original=(original, "post"), one=(single, "post"),
                 onlyTest=(original, "read"), both=(delayed, "read"))
    reports = {k: report(test, sample, *args) for k, args in rolls.items()}
    diffs = {k: delta(test, sample, rolls[a], rolls[b]) for k, a, b in (
        ("oneLetter", "original", "one"), ("onlyTest", "onlyTest", "original"),
        ("both", "both", "original"), ("training", "both", "onlyTest"))}
    costs = cost((r["seed"], e["split"][original["0/"+group(r)]])
                 for r, e in zip(test, sample, strict=True) if "B" in r)
    prior = cost((r["seed"], e["actual"]) for r, e in zip(train, data[:256], strict=True)
                 if "B" in r and r["assigned"][0] == 0)
    h2, h3 = (diffs[k]["split"] for k in ("oneLetter", "both"))
    return dict(H1=bool(costs["lost"]), H2=bool(h2["added"] and h2["lost"]),
                H3=(bool(h3["added"]) and not h3["lost"] and
                    reports["both"]["G"]["mean"] >= reports["original"]["G"]["mean"]),
                test=costs, training=prior, trainingReplies=changes, variants=reports,
                differences=diffs)


if __name__ == "__main__":
    print(json.dumps(summarize(load(HERE/"ledger.jsonl.gz"), load(sys.argv[1])),
                     indent=2, allow_nan=False))
