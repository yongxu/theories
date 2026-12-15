"""Treat H's reversal as an actual alternative; charge each continuation in full."""
from collections import Counter
import json

from continuation import (BASE, S, need, wire, from_row, close, end, post)
from score import SITES, book, load, group


def cross(p, c, mode, path):
    arms = {}
    for rule in ("review", "copy"):
        h = end(p, c, mode, path, rule)
        if not h["tails"]:
            return None
        g = path["tails"][0]
        runs = []
        for t in h["tails"]:
            need(t["start"] == g["end"], "changed initial funds")
            earn = dict(t["bills"])["income"]
            cash, receipt = post(t["end"], dict(g["bills"])["income"])
            same, observed = post(t["end"], earn)
            need(same == cash, "changed postage")
            runs.append(dict(income=earn, received=observed, G=receipt,
                             end=cash, quality=t["use"]["quality"], choice=t["action"]))
        need((runs[0]["end"], runs[0]["G"]) == (h["end"], h["receipt"]), "actual drift")
        arms[rule] = runs
    return arms


def better(a, b):
    return a["quality"] > b["quality"] and min(a["end"]) > min(b["end"])


def site(rows, policy, index, mode):
    counts, hits, first, decisive = Counter(), [], None, []
    for row in rows:
        counts["rows"] += 1
        if "B" not in row:
            continue
        b = row["B"]
        choice = policy[f"{index}/{group(row)}"]
        path = b[mode][choice]
        p = from_row(row)
        c = wire(row, b["D"]["received"])
        try:
            arms = cross(p, c, mode, path)
        finally:
            close(p)
        if not arms:
            continue
        counts["open"] += 1
        reports = {z["G"] for pair in arms.values() for z in pair}
        if None in reports:
            continue
        need(len(reports) == 1, "G's work unexpectedly changed")
        counts["sameG"] += 1
        (a, b), (c, d) = arms["copy"], arms["review"]
        if better(c, a) and better(b, d):
            counts["otherDirection"] += 1
        if not (better(a, c) and better(d, b)):
            continue
        counts["opposed"] += 1
        hits.append(row["seed"])
        positive = min(a["end"]) >= 16*S > min(c["end"])
        negative = min(d["end"]) >= 16*S > min(b["end"])
        counts["normalOpens"] += int(positive)
        counts["reverseOpens"] += int(negative)
        counts["bothOpenOnlyIfMatched"] += int(positive and negative)
        for rule, (x, y) in arms.items():
            counts[rule+"Tells"] += int(x["received"] != y["received"])
        details = dict(seed=row["seed"], Gend=path["tails"][0]["end"],
                       letter=choice, arms=arms)
        if first is None:
            first = details
        if positive and negative:
            decisive.append(details)
    return dict(counts=counts, hits=hits, first=first, decisive=decisive)


def run():
    rows = load(BASE/"ledger.jsonl.gz")
    policy = book(rows[:256], "cash")[0]
    return {m: site(rows[256:], policy, i, m) for i, m in enumerate(SITES)}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))
