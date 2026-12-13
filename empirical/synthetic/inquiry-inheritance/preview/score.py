"""Score existing prefix records only. No PC3 import, episode generator or policy call."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import sys

BIT = (0, 1)
WORLDS = tuple(product(BIT, repeat=2))
FIXED = ("zeroOwn", "zeroOther") + tuple(str(k) for k in range(1, 9))
with localcontext() as ctx:
    ctx.prec = 60
    CUT = Fraction(Decimal(20).ln() / 2)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def audit_cash(row, t, cash, incoming, packets):
    """Reconstruct actual stop, balance and slots from fees and paid updates."""
    due = ((["build"] if t else []) + (["check"] if t == 30 or (t == 60 and incoming) else [])
           + (["channel"] if t else []))
    left, slots, fees = cash, 26 - 13 * (t == 60), []
    done, stop = t, "paid"
    for name in due:
        cost = 720000 if name == "build" else 36000
        if left < cost:
            stop = "fee" if name == "build" else name
            break
        left -= cost
        fees.append(name)
        if name == "build":
            slots -= 13
    require((fees, slots) == (row["fees"], row["stock"]), "entry")
    if stop != "paid":
        require(not row["bills"] and "start" not in row, "premature reading")
    else:
        require(row["bills"] and row["bills"][0][2] == 4 + 2*bool(row["start"]), "width")
        for i, (need, flow, width) in enumerate(row["bills"]):
            require(width in (4, 6) and need >= 300000 + 90000 * width and i < 30,
                    "charge outside model")
            if left < need:
                stop = "floor"
                require(i + 1 == len(row["bills"]), "post-failure bill")
                break
            done += 1
            left = min(3300000, max(0, left + flow))
        require(stop != "paid" or done == t + 30, "short generation")
    require((done, left, stop) == (row["steps"], row["left"], row["stop"]), "replay")
    require(all(t <= born < done for born in row["births"]), "unauthorized update")
    require(stop == "paid" or not row["output"], "undeliverable output")
    if t < 60:
        require(not row["output"] or row["output"] in packets, "missing packet")


def answers(card):
    """Recompute all winners and the earliest crossing in exact recorded arithmetic."""
    fixed, early = [], None
    a, b = Fraction(), Fraction()
    for k, (y, u, v) in enumerate(card, 1):
        if u is None or v is None:
            take = int(v is not None)
        else:
            a += (Fraction(y) - Fraction(u)) ** 2
            b += (Fraction(y) - Fraction(v)) ** 2
            take = int(b < a)
            if early is None and abs(a-b) >= CUT:
                early = [k, take]
        fixed.append([k, take])
    return fixed, early or fixed[-1]


def verify(p):
    packets, first, mid, last = (p[x] for x in ("packets", "first", "middle", "endings"))
    for key, value in packets.items():
        raw = json.dumps([value], separators=(",", ":"), allow_nan=False).encode()
        require(sha256(raw).hexdigest() == key, "packet hash")
    require(len(first) == len(mid) == len(last) == 2, "pair")
    for j in BIT:
        a, b = first[j], mid[j]
        require((a["side"], a["t"], a["request"], a["cash"]) == (j, 0, "copy", 3200000), "birth")
        audit_cash(a, 0, 3200000, False, packets)
        if a["stop"] == "paid":
            require((b["side"], b["t"], b["request"], b["cash"]) ==
                    (j, 30, "combine", a["left"]), "succession")
            audit_cash(b, 30, a["left"], True, packets)
            if b["bills"]:
                require((b["own"], b["offer"], b["probe"]) ==
                        (a["output"], first[1-j]["output"], 24), "assembly")
        else:
            require(a == b, "restart")
        require(len(last[j]) == 2, "two futures")
        for z in last[j]:
            if b["stop"] != "paid":
                require(z is None, "continued after failure")
                continue
            require(z and len(z["books"]) == 9, "missing control")
            ids = (b["output"], mid[1-j]["output"])
            for k, forced in enumerate(z["books"]):
                require(len(forced) == 2, "missing action")
                for m, r in enumerate(forced):
                    audit_cash(r, 60, b["left"], k > 0, packets)
                    if r["bills"]:
                        require(r["start"] == ids[m], "altered choice")
            card = z["observed"]
            paid = bool(z["books"][1][0]["bills"])
            require(len(card) == 8 * paid, "observing without paying")
            for y, u, v in card:
                require((u is not None, v is not None) == tuple(map(bool, ids)), "missing signal")
                require(all(math.isfinite(x) for x in (y,u,v) if x is not None), "bad signal")
            expected = answers(card) if paid else ([None] * 8, None)
            require((z["fixed"], z["auto"]) == expected, "prefix or exact arithmetic")


def record(z, arm):
    if arm == "zeroOwn":
        return 0, 0
    if arm == "zeroOther":
        return 0, 1
    pair = z["auto"] if arm == "auto" else z["fixed"][int(arm)-1]
    return tuple(pair) if pair else (1, 0)  # entry failed before cap or action mattered


def succeeds(p, j, c, arm):
    z = p["endings"][j][c]
    if z is None:
        return False
    k, m = record(z, arm)
    return z["books"][k][m]["steps"] == 90


def ceiling(ends):
    """One tree for both local futures. Different persons may use different trees."""
    if ends[0] is None:
        return False, False, False

    def win(c, k, m):
        return ends[c]["books"][k][m]["steps"] == 90

    def possible(group, k):
        if any(all(win(c, k, m) for c in group) for m in BIT):
            return True
        if k == 8 or any(len(ends[c]["observed"]) <= k for c in group):
            return False
        partition = {}
        for c in group:
            obs = tuple(ends[c]["observed"][k])
            partition.setdefault(obs, []).append(c)
        return all(possible(g, k+1) for g in partition.values())

    def clairvoyant(k):
        return all(any(win(c, k, m) for m in BIT) for c in BIT)

    return possible(BIT, 0), clairvoyant(8), clairvoyant(0)


def complete(rows, arm):
    return [p["seed"] for p in rows
            if all(succeeds(p, j, c, arm) for j in BIT for c in BIT)]


def individuals(rows):
    out = {}
    for w in WORLDS:
        prior, gains, losses = 0, [], []
        for p in rows:
            for j in BIT:
                before = succeeds(p, j, w[j], "8")
                after = succeeds(p, j, w[j], "auto")
                prior += before
                if before != after:
                    (gains if after else losses).append(str(p["seed"]) + "LR"[j])
        paired = {a: sum(all(succeeds(p, j, w[j], a) for j in BIT) for p in rows)
                  for a in FIXED + ("auto",)}
        out["".join(map(str, w))] = dict(prior=prior, gained=gains, lost=losses, pairs=paired)
    return out


def counts(rows):
    lengths, different, wrong = Counter(), [], []
    for p in rows:
        for j in BIT:
            key = str(p["seed"]) + "LR"[j]
            local = []
            for c in BIT:
                z = p["endings"][j][c]
                if not z or not z["auto"]:
                    continue
                k, m = z["auto"]
                lengths[k] += 1
                local.append(k)
                if z["books"][k][m]["steps"] != 90 and z["books"][k][1-m]["steps"] == 90:
                    wrong.append(key + str(c))
            if len(set(local)) == 2:
                different.append(key)
    return dict(lengths=dict(sorted(lengths.items())), total=sum(k*v for k,v in lengths.items()),
                original=8*sum(lengths.values()), varied=different, other_would_succeed=wrong)


def score(rows):
    results = {a: complete(rows, a) for a in FIXED + ("auto",)}
    joint = {a: len(ids) for a, ids in results.items()}
    bounds = {"tree": [], "paid8Oracle": [], "directOracle": []}
    for p in rows:
        local = [ceiling(z) for z in p["endings"]]
        for i, seeds in enumerate(bounds.values()):
            if all(values[i] for values in local):
                seeds.append(p["seed"])
    require(all(set(ids) <= set(bounds["tree"]) for ids in results.values()), "bound")
    cases = individuals(rows)
    probes = counts(rows)
    old, auto = results["8"], results["auto"]
    verdict = dict(beat8=len(auto) > len(old),
                   beatBestFixed=len(auto) > max(joint[a] for a in FIXED),
                   retained=any(a["prior"] for a in cases.values()) and not any(
                       a["lost"] for a in cases.values()),
                   fewer=bool(probes["varied"]) and probes["total"] < probes["original"])
    return dict(verdict=verdict, allFour=joint, gained=sorted(set(auto) - set(old)),
                lost=sorted(set(old) - set(auto)), worlds=cases, reads=probes,
                bounds=bounds, seeds=results)


def analyze(rows):
    require([p["seed"] for p in rows] == [s+i for s in (1263301,1264301) for i in range(32)],
            "panel order")
    for p in rows:
        verify(p)
    old = score(rows[:32])
    require(old["seeds"]["8"] == [1263301,1263304,1263307,1263309,1263310,1263311,
            1263312,1263313,1263314,1263315,1263317,1263318,1263323,1263325,1263326],
            "PC3 outcome mismatch")
    return {"old": old, "new": score(rows[32:])}


if __name__ == "__main__":
    print(json.dumps(analyze([json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]),
                     indent=2))
