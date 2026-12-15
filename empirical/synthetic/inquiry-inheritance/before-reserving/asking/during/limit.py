"""Analysis after seeing the existing outcomes. Exact rational certificates."""
from collections import Counter
from fractions import Fraction as F
import json
import math
from pathlib import Path

import grade_day
from workday import generate, branch, Project, close, learn, old, need, np, S
from size import price, allowance, selective, risk

HERE = Path(__file__).resolve().parent
UNIT = 256*S*S


def upper(means, room, t):
    """All integer actions, with even the mean available. See Reopening.solvent."""
    return (t*allowance(room)+sum(max(0, abs(m)-S*t)**2 for m in means)/(1+t))/UNIT


def actual(means, a):
    return sum(2*m*int(z)-int(z)**2 for m, z in zip(means, a, strict=True))/UNIT


def bound(m, room, paired):
    mu = [F(float(v))*S for v in m]
    need(len(mu) == 256 and max(map(abs, mu)) <= S, "invalid conditional law")
    required = F(1,20)
    if paired:
        required += sum((x+y)**2 for x, y in zip(mu[::2], mu[1::2], strict=True))/(2*UNIT)
    trial, _ = selective(m, room)
    need(risk(trial) <= allowance(room), "unfunded witness")
    lower = actual(mu, trial)
    candidates = [F(3,4), F(0), F(1), F(price(m, allowance(room)))]
    bounds = [upper(mu, room, t) for t in candidates]
    best = min(bounds)
    need(lower <= best, "ordering")
    status = "excluded" if best <= required else "possible" if lower > required else "open"
    return dict(room=room, required=str(required), old=str(min(bounds[1:3])),
                threeQuarters=str(bounds[0]), price=str(candidates[bounds.index(best)]),
                upper=str(best), lower=str(lower), verdict=status)


def deliver(r, h):
    word = r["word"].encode("ascii")
    if h["used"] == "gate":
        from listener import Gate
        return Gate(*h["gate"]).wire(word)
    if h["used"] == "reverse":
        return learn.pack((4, 0, (learn.unpack(word)[-1], -S)))
    return word


def compare(r, env):
    e = r["local"]
    h = e["arms"]["try"]
    room = min(h["end"])-65536
    need(room >= -8192 and h["posted"] is not None, "insufficient")
    _, check, wi = branch(env, "local")
    x, y, m = wi
    if room < 0:
        need(h["I"] is None, "already admitted")
        return "added", bound(m, room+8192, False), None

    i = h["I"]
    choice, decision = old.heir.review(deliver(r, h), check[0].tolist(), check[1].tolist())
    raw = learn.reader(x)(learn.unpack(choice)[-1])
    a, cap = old.choice.stake(raw, room)
    need(i["action"] == decision and i["scale"] == cap["c"] and
         i["quality"] == old.quality(a/S, m), "I not matched")
    # Only here change how the cash is used. The successor has no access to m.
    b, t = selective(raw, room)
    earned, new = old.earnings(b/S, y), old.quality(b/S, m)
    need(room+earned >= 0, "negative settlement")
    level = e["ceiling"]+.05
    prev, now = [e["oldSplit"] == 0 and q > level for q in (i["quality"], new)]
    if now:
        need(np.any(b[::2] != b[1::2]), "impossible split")
    comps = dict(seed=r["seed"], room=room, old=i["quality"], new=new, price=t,
                 oldEarn=i["earned"], newEarn=earned, before=prev, after=now)
    if (h["used"] == "gate" and h["gate"][0] == r["axis"] and e["oldSplit"] == 0 and
            decision != "retire" and not prev and old.quality(np.rint(raw*S)/S, m) > level):
        return "constrained", bound(m, room, True), comps
    return None, None, comps


def digest(items):
    result = dict(Counter(x["verdict"] for x in items.values()))
    result["n"] = len(items)
    for col in ("old", "threeQuarters", "upper"):
        result[col+"Excludes"] = sum(F(r[col]) <= F(r["required"]) for r in items.values())
    for col in ("upper", "lower"):
        seed, row = max(items.items(), key=lambda kv: F(kv[1][col])-F(kv[1]["required"]))
        result[col+"Largest"] = [seed, float(F(row[col])-F(row["required"]))]
    return result


def run():
    cert = {"added": {}, "constrained": {}}
    choices = []
    for r in grade_day.read(HERE/"day.jsonl.gz"):
        if "local" not in r or min(r["local"]["arms"]["try"]["end"]) < 57344:
            continue
        p = Project(r["seed"])
        try:
            key, result, outcome = compare(r, generate(p))
        finally:
            close(p)
        if key:
            cert[key][r["seed"]] = result
        if outcome:
            choices.append(outcome)
    need((len(cert["added"]), len(cert["constrained"]), len(choices))==(67,32,46),
         "unexpected study group")
    final = dict(I={k: math.fsum(z[k] for z in choices)/1536 for k in ("old", "new")},
                 openings=len(choices),
                 earned={k: sum(z[k+"Earn"] for z in choices) for k in ("old", "new")},
                 strict={k: [z["seed"] for z in choices if z[k]] for k in ("before", "after")},
                 better=sum(z["new"]>z["old"] for z in choices),
                 worse=sum(z["new"]<z["old"] for z in choices))
    return dict(summary={k: digest(d) for k,d in cert.items()}, actual=final, bounds=cert,
                uses=choices)


if __name__ == "__main__":
    print(json.dumps(run(), allow_nan=False, separators=(",", ":")))
