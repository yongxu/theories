"""Change only G's paid review outcomes, or only when F sees its returns."""
from collections import Counter
from fractions import Fraction
import gzip
import json
import math
import sys

from trace import (ROOM, DUE, S, ARMS, Replay, ensure, np, grade,
                   scales, paid, loss, recipient)
import heir
sys.path.insert(0, str(ROOM.parent / "feedback"))
import work

INDEX = np.arange(1 << 16)
SIGNS = 2 * ((INDEX[:, None] >> np.arange(16)) & 1) - 1


def direction_test(rep, f, money):
    """Would the two intended decisions have sufficient capability if selected?"""
    if money < DUE:
        return False, None
    wire = rep.words[f["letter"]]
    # Independent reviewer for the mirrored branch. A reversed input pair of
    # decisions has opposite raw forecasts, identical exposure and equal quality.
    if len(heir._reverse(heir._decode(wire))) > 2048:
        return False, None
    raw = rep.predictions("G", "act", f["letter"])[:, 0]
    candidates = scales(raw)
    r = money-DUE
    c = int(np.searchsorted(loss(candidates), r, side="right"))-1
    p = candidates[c]/S
    base = rep.row["assembly"]["learn"]["letter"]
    old = rep.predictions("G", "act", base)[:, 0]
    ensure(bool(np.all(old[::2] == old[1::2])), "C not constant on pairs")
    _, _, m = rep.readings("G", "act", "split")
    ceiling = float(np.mean(((m[::2]+m[1::2])/2)**2))
    margin = float(np.mean(2*p*m-p*p)) - ceiling
    ensure(abs(margin-.05) > 1e-10, "near the quality threshold")
    return bool(np.any(p[::2] != p[1::2]) and margin > .05), c


def confirm(wire, xs, ys):
    return [heir.review(wire, xs, (s*ys).tolist())[1] for s in (1, -1)] == ["keep", "reverse"]


def eligible(rep, trial, xs, actual, at):
    f = trial["steps"][-1]
    ok, _ = direction_test(rep, f, min(f["end"]))
    good = np.zeros(len(INDEX), dtype=bool)
    # Sum (y-p)^2 < 16 iff 2 <y,p> > <p,p>. No numerical ties
    # are classified by the shortcut. Reuse the byte reader for close cases.
    if ok:
        wire = rep.words[f["letter"]]
        p = rep.predictions("G", "select", f["letter"])[:, 0]
        gap = 2*(SIGNS @ p) - p @ p
        good = gap > 0
        for i in np.flatnonzero(abs(gap) < 1e-10):
            good[i] = confirm(wire, xs, SIGNS[i])
        ensure(confirm(wire, xs, actual) == good[at], "shortcut disagrees on actual")
    ensure(good[at] == recipient(trial["tails"]), "wrong actual recipient verdict")
    return good


def fork(rep, trials):
    x, y, m = rep.readings("G", "select", "split")
    xs = x.tolist()
    at = sum(1 << i for i, v in enumerate(y) if v == 1)
    ensure(bool(np.all(SIGNS[at] == y) and np.all(abs(m) < 1)), "wrong sign support")
    a, b = (eligible(rep, t, xs, y, at) for t in trials)
    ua, ub = a & ~b, b & ~a
    out = dict(onlyA=int(ua.sum()), onlyB=int(ub.sum()), both=int((a & b).sum()))
    if not (out["onlyA"] and out["onlyB"]):
        return out
    weights = np.prod((1 + SIGNS*m)/2, axis=1)
    ensure(abs(math.fsum(weights) - 1) < 1e-12, "missing mass")
    out.update(probA=math.fsum(weights[ua]), probB=math.fsum(weights[ub]),
               actual=at, actualWin=[bool(a[at]), bool(b[at])])

    def nearest(mask):
        return min((int(i ^ at).bit_count(), int(i)) for i in INDEX[mask])

    out["nearA"], out["nearB"] = nearest(ua), nearest(ub)
    adj = []
    for j in range(16):
        mask = ua & ub[INDEX ^ (1 << j)]
        if mask.any():
            d, i = nearest(mask)
            adj.append((d + int((i ^ (1 << j)) ^ at).bit_count(), i, i ^ (1 << j)))
    if adj:
        out["edge"] = min(adj)[1:]
    # Both exclusive outcomes also checked with the unmodified byte interpreter.
    for i, j in [(out["nearA"][1], out["nearB"][1])] + ([out["edge"]] if adj else []):
        for bit, trial in enumerate(trials):
            w = rep.words[trial["steps"][-1]["letter"]]
            ensure(confirm(w, xs, SIGNS[i]) == (bit == 0) and
                   confirm(w, xs, SIGNS[j]) == (bit == 1), "false witness")
    return out


def sequential(rep, trial):
    f = trial["steps"][-1]
    ticks = scales(rep.predictions("F", "act", f["letter"])[:, 0])[-1]
    _, y, _ = rep.readings("F", "act", "split")
    before = min(f["start"])-40*S
    ensure(before >= DUE, "no initial reserve")
    fixed = scales(ticks/S)
    fixed = fixed[int(np.searchsorted(loss(fixed), before-DUE, side="right"))-1]
    ensure(recipient(trial["tails"]), "G did not previously pass")
    # Its paid review is unchanged. Threshold and exposure change with the balance.
    out = {}
    for name in ("fixed", "late", "live"):
        fee = 0 if name == "fixed" else S//2
        slack = before-DUE-fee
        if slack < 0:
            out[name] = dict(passG=False, reason="fee")
            continue
        start = 2*S*slack + S - slack % 2
        cursor = 0

        def posted(i, a):
            nonlocal cursor
            ensure(i == cursor, "feedback out of order")
            cursor += 1
            return 2*S*a*int(y[i]) - a*a

        if name == "fixed":
            a = fixed
        else:
            a = np.array(work.actions(ticks, start, posted if name == "live" else None))
            ensure(cursor == (256 if name == "live" else 0), "unexpected disclosure")
            room = start
            for t, h, result in zip(map(int, ticks), map(int, a), map(int, y), strict=True):
                cost = abs(h)*(2*S+abs(h))
                more = (abs(h)+1)*(2*S+abs(h)+1)
                ensure(h*t >= 0 and abs(h) <= abs(t) and cost*8 <= room
                       and (abs(h) == abs(t) or more*8 > room), "wrong action")
                room += 2*S*h*result-h*h if name == "live" else -cost
            ensure(room >= 0, "prefix used the reserve")
        income = int(paid(a, y))
        exact = sum(2*S*h*v-h*h for h, v in zip(map(int, a), map(int, y), strict=True))
        ensure(income == round(Fraction(exact, 2*S)), "wrong earnings")
        end = [t-40*S-fee+income for t in f["start"]]
        ensure(min(end) >= DUE, "G cannot pay")
        ok, c = direction_test(rep, f, min(end))
        out[name] = dict(passG=ok, scaleG=c, end=end, fee=fee, income=income)
    return out


def main():
    rows = []
    with gzip.open(ROOM/"ledger.jsonl.gz", "rt", encoding="utf8") as src:
        for line in src:
            r = json.loads(line)
            rep = Replay(r, Counter())
            trials = [grade.route(r, "split", a) for a in ARMS]
            row = dict(seed=r["seed"], fork=fork(rep, trials))
            if grade.more(r, "cover") and not grade.more(r, "extra"):
                row["feedback"] = sequential(rep, trials[0])
            rows.append(row)
            rep.world.deck.cache_clear()
    ensure([z["seed"] for z in rows] == list(range(1266301, 1266365)), "wrong starts")
    splits = [r["fork"] for r in rows if "probA" in r["fork"]]
    feedback = [r["feedback"] for r in rows if "feedback" in r]
    wins = Counter(" ".join(k for k, v in t.items() if v["passG"]) or "none" for t in feedback)
    summary = dict(forks=len(splits), adjacent=sum("edge" in t for t in splits),
                   fixedPolicyGap=math.fsum(min(t["probA"], t["probB"]) for t in splits)/len(rows),
                   feedback=wins)
    print(json.dumps(dict(summary=summary, rows=rows), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
