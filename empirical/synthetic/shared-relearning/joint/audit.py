"""Recompute the four frozen verdicts from the paid record, without the learner."""
from __future__ import annotations

import csv
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SEEDS = range(1263301, 1263333)
SOLO = ("review", "copy", "reset", "local", "probe")
CUT = ("cutL", "cutR", "cutBoth", "other", "replay")
FORCED = ("keep", "switch", "directKeep", "directSwitch")
ARMS = SOLO + CUT + ("joint",) + FORCED
REPLAY = "99bfd5ce052275c5f131e58f896efd7f32fd0c0f1678de06283400c047baadf8"
BOTH = (0, 1)
WORLDS = tuple(itertools.product(BOTH, repeat=2))
COST = {"build": 720000, "check": 36000, "channel": 36000}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def old_pairs():
    """Known PC2 solo failures, and what the unchanged learning bills forbid."""
    with (HERE.parent / "pairs.tsv").open() as f:
        solo = {int(r["seed"]): r for r in csv.DictReader(f, delimiter="\t")
                if (r["order"], r["rule"], r["mode"]) == ("ST", "review", "solo")}
    with (HERE.parent / "timing/paid.jsonl").open() as f:
        transferred = {p["seed"]: p for p in map(json.loads, f)}
    with (HERE.parent / "timing/reference.tsv").open() as f:
        books = {(int(r["seed"]), int(r["t"]), r["side"]): r
                 for r in csv.DictReader(f, delimiter="\t")}
    require(set(solo) == set(transferred) == set(range(1262301, 1262333)), "PC2 panel")
    out = {}
    for s, r in solo.items():
        steps = [int(r[w + "_updates"]) for w in "LR"]
        if max(steps) == 90:
            continue
        require(all(r[w+"_births"] == "-" and r[w+"_received"] == "00" for w in "LR"),
                ("non-empty PC2 packet", s))
        cash = 6400000
        for t in range(90):
            a, b = (books[s, t, w] for w in "ST")
            cash -= 1440000 * (t in (30, 60)) + 36000 * (int(a["review"]) + int(b["review"]))
            need = int(a["need"]) + int(b["need"])
            if cash < need:
                out[s] = dict(solo=steps, help=[p["status"][0] for p in transferred[s]["people"]],
                              first=t, available=cash, required=need)
                break
            cash = min(6600000, cash + int(a["flow"]) + int(b["flow"]))
    require(list(out) == [1262301,1262311,1262313,1262321,1262329], "old double failures")
    return out


def ticket(card):
    """Check exact arithmetic on the recorded binary floating-point inputs."""
    require(len(card) == 8, "wrong number of observations")
    totals = [sum((Fraction(y) - Fraction(q[i])) ** 2 for y, *q in card) for i in BOTH]
    return int(totals[1] < totals[0])


def check_book(row, packets):
    t, op = row["t"], row["request"]
    left, stock = row["cash"], 26 - 13 * (t == 60)
    stop, done = "paid", t
    needs = ["build"] if t else []
    if (op == "review" and (row.get("own") or row["stop"] == "check")) or op not in (
            "review", "copy", "reset", "directKeep", "directSwitch"):
        needs.append("check")
    if op not in ("review", "copy", "reset", "local", "probe"):
        needs.append("channel")
    paid = []
    for item in needs:
        if left < COST[item]:
            stop = "fee" if item == "build" else item
            break
        paid.append(item)
        left -= COST[item]
        if item == "build":
            stock -= 13
    require((paid, stock) == (row["fees"], row["stock"]), ("entry fees", t, op))
    if stop == "paid":
        require(all(not row[k] or row[k] in packets for k in ("own","offer","start")), "unrecorded packet")
        early = "check" in paid and op != "review"
        require(row["probe"] == ((24 if t == 30 else 8) if early else 0), "observation fee")
        if t == 60 and op not in SOLO[:3]:
            if op == "choose" and row["own"] and row["offer"]:
                move = ticket(row["evidence"])
            elif op == "choose":
                move = int(bool(row["offer"]))
            else:
                move = int(op in ("switch", "directSwitch"))
            require(row["move"] == move and row["start"] == row[("own","offer")[move]], "action")
        if t == 30 and row["start"]:
            for k, value in zip(("own","offer"), row["overlap"], strict=True):
                if not row[k]:
                    require(value is None, "absent plane")
                    continue
                u, v = packets[row["start"]], packets[row[k]]
                overlap = sum(sum(a*b for a,b in zip(x,y,strict=True))**2
                              for x in u[:2] for y in v[:2])
                require(value == overlap, "changed plane")
        require(row["bills"] and row["bills"][0][2] == (6 if row["start"] else 4), "width")
        for i, (need, flow, width) in enumerate(row["bills"]):
            require(need >= 300000 + 90000 * width and width in (4,6) and i < 30, "floor")
            if left < need:
                require(i + 1 == len(row["bills"]), "post-failure update")
                stop = "floor"
                break
            left = max(0, min(3300000, left + flow))
            done += 1
    else:
        require(not row["bills"] and "start" not in row and "probe" not in row, "unpaid inspection")
    require(stop != "paid" or done == t + 30, "truncated book")
    require(not row["output"] or (row["output"] in packets and stop == "paid"), "undelivered")
    require(all(t <= j < done for j in row["births"]), "unearned learning")
    require((done, stop, left) == (row["steps"], row["stop"], row["left"]), "cash replay")


def routing(p, name, side, epoch, changed):
    ids = p["arms"][name]
    prev = p["first"] if epoch == 1 else ids["second"]
    nxt = ids["second"][side] if epoch == 1 else ids["third"][side][changed]
    before, source, r = (p["legs"][i] for i in (prev[side], prev[1-side], nxt))
    if before["stop"] != "paid":
        require(nxt == prev[side], "restart")
        return
    require((r["t"],r["side"],r["change"],r["cash"]) ==
            (30*epoch, side, changed, before["left"]), "broken succession")
    own, other = before["output"], source["output"]
    if name in SOLO:
        op = "local" if epoch == 2 and name == "probe" else name
        other = ""
        if op in ("reset", "probe"):
            own = ""
    elif epoch == 2:
        op = name if name in FORCED else "choose"
    elif name in ("cutBoth", ("cutL", "cutR")[side]):
        op, other = "cut", ""
    elif name == "other":
        op, own = "other", ""
    elif name == "replay":
        op, other = "replay", REPLAY
    else:
        op = "combine"
    require(r["request"] == op, ("wrong treatment", name))
    if r["stop"] == "check" and op == "review":
        require(own and 0 <= before["left"] - COST["build"] < COST["check"], "review fee")
    if r["bills"]:
        require(r["own"] == own and r["offer"] == other, ("packet substitution", name))
        if op in ("review", "copy", "reset"):
            require(r["start"] == own, "legacy packet")


def verify(p):
    require(set(p["arms"]) == set(ARMS), "missing arm")
    for key, packet in p["packets"].items():
        raw = json.dumps([packet], separators=(",",":"), allow_nan=False)
        require(key == hashlib.sha256(raw.encode()).hexdigest(), "packet hash")
        u, v, c = packet
        require(len(u) == len(v) == 16 and math.isfinite(c) and
                max(abs(sum(a*b for a,b in zip(x,y)) - (i == j))
                    for i,x in enumerate((u,v)) for j,y in enumerate((u,v))) < 1e-7, "packet shape")
    for r in p["legs"]:
        check_book(r, p["packets"])
    reached = set(p["first"])
    for j in BOTH:
        r = p["legs"][p["first"][j]]
        require((r["side"],r["t"],r["cash"],r["request"]) == (j,0,3200000,"copy"), "initial")
    for arm, ids in p["arms"].items():
        for j in BOTH:
            routing(p, arm, j, 1, 0)
            for changed in BOTH:
                routing(p, arm, j, 2, changed)
                reached.add(ids["third"][j][changed])
            reached.add(ids["second"][j])
    require(reached == set(range(len(p["legs"]))), "orphan ledger")
    for mode in FORCED:
        require(p["arms"]["joint"]["second"] == p["arms"][mode]["second"], "unmatched history")
    for j, c in WORLDS:
        r = final(p, "joint", j, c)
        if r["t"] == 60 and "move" in r:
            forced = final(p, ("keep","switch")[r["move"]], j, c)
            require({k:v for k,v in r.items() if k not in ("evidence","request")} ==
                    {k:v for k,v in forced.items() if k != "request"}, "choice did not act")


def middle(p, arm, side):
    return p["legs"][p["arms"][arm]["second"][side]]


def final(p, arm, side, changed):
    return p["legs"][p["arms"][arm]["third"][side][changed]]


def success(p, arm, side, changed):
    if arm == "best":
        return any(success(p, mode, side, changed) for mode in SOLO)
    return final(p, arm, side, changed)["steps"] == 90


def together(p, arm, world):
    return all(success(p, arm, j, world[j]) for j in BOTH)


def created(p):
    if any(success(p, "best", j, 0) for j in BOTH):
        return False
    if not all(together(p, "joint", w) for w in WORLDS):
        return False
    if any(together(p, mode, (0,0)) for mode in CUT):
        return False
    for j in BOTH:
        first = p["legs"][p["first"][j]]
        a = middle(p, "joint", j)
        cut = middle(p, ("cutL","cutR")[j], j)
        if not (first["births"] and first["output"] and a.get("start") and cut["bills"]):
            return False
        if not all(v is not None and v < 1.99 for v in a["overlap"]):
            return False
        x, y = a["bills"][0], cut["bills"][0]
        if not (a["fees"] == cut["fees"] and x[2] == y[2] == 6 and x[0] < y[0]):
            return False
    return True


def revised(p, side):
    # Call only on P1 witnesses. The other side's complete execution is
    # shared, by construction, across futures differing only on this side.
    a, b = (middle(p, "joint", j)["output"] for j in BOTH)
    if not a or not b or a == b:
        return False
    decisions = [final(p,"joint",side,c)["move"] for c in BOTH]
    return (decisions[0] != decisions[1] and
            all(success(p,mode,side,c) == (decisions[c] == action)
                for action,mode in enumerate(("keep","switch")) for c in BOTH) and
            all(not all(success(p,mode,side,c) for c in BOTH)
                for mode in ("directKeep","directSwitch")))


def compare_paths(panels, w):
    gained, lost = [], []
    prior = 0
    for p in panels:
        for j in BOTH:
            before = success(p,"best",j,w[j])
            after = success(p,"joint",j,w[j])
            prior += before
            if before != after:
                (lost if before else gained).append(str(p["seed"]) + "LR"[j])
    count = {m:sum(together(p,m,w) for p in panels) for m in ARMS + ("best",)}
    ends = Counter(final(p,"joint",j,w[j])["stop"] for p in panels for j in BOTH)
    return dict(prior=prior, gained=gained, lost=lost, together=count, stops=dict(ends))


def score(panels):
    require([p["seed"] for p in panels] == list(SEEDS), "unexpected panel")
    for p in panels:
        verify(p)
    results = {"".join(map(str,w)):compare_paths(panels,w) for w in WORLDS}
    p1 = [p["seed"] for p in panels if created(p)]
    p3 = [str(p["seed"]) + "LR"[j] for p in panels if p["seed"] in p1
          for j in BOTH if revised(p,j)]
    base = results["00"]
    p2 = (len(base["gained"]) > len(base["lost"]) and
          all(base["together"]["joint"] > base["together"][k] for k in CUT + ("best",)))
    p4 = any(z["prior"] for z in results.values()) and not any(z["lost"] for z in results.values())
    return dict(verdict=dict(P1=bool(p1),P2=p2,P3=bool(p3),P4=p4),
                P1=p1,P3=p3,worlds=results,prior_PC2=old_pairs())


def read(path):
    with Path(path).open() as src:
        return [json.loads(s) for s in src]


if __name__ == "__main__":
    print(json.dumps(score(read(sys.argv[1])), indent=2))
