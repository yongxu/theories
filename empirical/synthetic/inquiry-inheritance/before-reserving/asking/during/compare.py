"""Post-trial alternatives, one reservation per H and one wire per successor."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import math

import grade_day
from listener import Listener, S, propose, select, heard, work
from workday import (np, Project, close, post, learn, old, branch, generate, need, successor,
                     WORLDS)

HERE = Path(__file__).resolve().parent
TIMES = list(range(32, 193, 16))
CONTROL = ["penny", "short"] + TIMES
BASE = ["try", "normal", "past"]
TOL = 1e-10


class Check(Listener):
    def __init__(self, word, variant, funds):
        super().__init__(word, variant if variant in BASE else "try", funds >= 7*S)
        self.variant = variant

    def enter(self, completed):
        super().enter(completed)
        if self.probing and self.variant == "short":
            self.gate = propose(self.recent[-32:])
            self.paid = completed

    def observe(self, completed, row, f, amount, income):
        if self.trigger is None and isinstance(self.variant, int):
            if completed == self.variant:
                self.enter(completed)
        elif self.variant == "short" and self.probing:
            if amount:
                self.bought.append((row, f, heard(amount, income)))
                if len(self.bought) == 16:
                    self.action = select(self.bought, self.gate)
                    self.accept = completed
                    self.probing = False
        else:
            super().observe(completed, row, f, amount, income)

    def want(self, row, f):
        tick = super().want(row, f)
        if self.variant == "penny" and self.probing:
            return (tick > 0)-(tick < 0)
        return tick


def rerun(r, variant, task, raw):
    x, y, m = task
    start = r["start"]
    funds = min(start)-81*512
    h = Check(r["word"].encode("ascii"), variant, funds)
    room = funds-7*S*int(h.reserved)
    budget = 2048*room+S-room%2
    acts, net = [], 0
    for j, (row, f, sign) in enumerate(zip(x, raw, y, strict=True)):
        a = work.decide(h.want(row, float(f)), budget)
        acts.append(a)
        result = a*(2048*int(sign)-a)
        net += result
        budget += result
        need(budget >= 0, "negative funds")
        h.observe(j+1, row, float(f), a, result)
    fee = 81+14*int(h.paid is not None)
    end = [v-fee*512+round(Fraction(net, 2048)) for v in start]
    need(min(end) >= 0, "negative at close")
    return dict(used=h.action, quality=old.quality(np.array(acts)/S, m),
                end=end, gate=vars(h.gate) if h.gate else None), h.deliver()


def bypass(cash, word, data, read):
    if min(cash) < 40*S:
        return None
    f = read(learn.unpack(word)[-1])
    a, risk = old.choice.stake(f, min(cash)-40*S)
    _, y, m = data
    earned = old.earnings(a/S, y)
    after = [v-40*S+earned for v in cash]
    need(min(after) >= 0, "unfunded successor")
    return dict(action="keep", earned=earned, end=after, quality=old.quality(a/S, m),
                split=int(np.count_nonzero(a[::2] != a[1::2])), scale=risk["c"])


def tally(site, action, i, mail):
    strict = bool(i and site["oldSplit"] == 0 and i["split"] and
                  i["quality"] > site["ceiling"]+.05)
    return dict(H=action["quality"], I=i["quality"] if i else 0., post=int(mail is not None),
                open=int(bool(i)), good=int(bool(i and i["quality"] > .05)), strict=int(strict),
                Iearn=i["earned"] if i else 0)


def mechanism(site, x, i, offer, check, read, wi):
    if x["posted"] is None:
        return "noPost"
    if not i:
        return "noMoney"
    if i["action"] == "retire":
        return "retire"
    proposal, decision = old.heir.review(offer, check[0].tolist(), check[1].tolist())
    need(decision == i["action"], "choice")
    raw = read(learn.unpack(proposal)[-1])
    full = np.rint(S*raw)/S
    q = old.quality(full, wi[2])
    if site["oldSplit"]:
        return "already"
    if i["quality"] > site["ceiling"]+.05:
        return "pass"
    return "scale" if q > site["ceiling"]+.05 else "other"


def case(r, mode, data, counts):
    task, check, wi = data
    read = learn.reader(wi[0])
    original = r["word"].encode("ascii")
    raw = learn.reader(task[0])(learn.unpack(original)[-1])
    answers, events = {}, {}
    site = r[mode]
    old_arms = site["arms"]
    for key in [*BASE, *CONTROL]:
        name = str(key)
        h, offer = rerun(r, key, task, raw)
        cash, mail = post(h["end"], r["earned"])
        i = successor(cash, offer, check, wi, read)
        answers[name] = tally(site, h, i, mail)
        if key in BASE or key == 64:
            ref = old_arms["clock" if key == 64 else key]
            need(ref["end"] == h["end"] and ref["quality"] == h["quality"] and ref["I"] == i
                 and ref["posted"] == mail, "base comparison")
        if key in BASE or key in ("short", "penny"):
            events[key] = (h, offer, i)
            direct = bypass(cash, offer, wi, read)
            answers[name+"/direct"] = tally(site, h, direct, mail)
            if mode == "local" and h["used"] == "gate" and h["gate"]["axis"] == r["axis"]:
                counts[name+"/"+mechanism(site, dict(h, posted=mail), i, offer,
                                          check, read, wi)] += 1
    for key in ("normal", "penny"):
        counts[key+"/sameOffer"] += int(events[key][1] == events["try"][1])
        counts[key+"/sameGate"] += int(events[key][0]["gate"] == events["try"][0]["gate"])
        u, v = events[key][2], events["try"][2]
        if u and v:
            counts[key+"/both"] += 1
            counts[key+"/sameSelection"] += int(u["action"] == v["action"])
    return answers


def summarize(full):
    out = {}
    for key in full[0]:
        current = [x[key] for x in full]
        sums = {k: math.fsum(x[k] for x in current)/1536 if k in ("I", "H")
                else sum(x[k] for x in current) for k in current[0]}
        base = key.split("/")[0] if "/" in key else "try"
        diff = {}
        for k in ("strict", "open", "I"):
            gains = [x[key][k]-x[base][k] for x in full]
            diff[k] = [sum(d > 0 for d in gains), sum(d < 0 for d in gains)]
        diffs = Counter()
        for x in full:
            v, u = x[key], x[base]
            if v["open"] and not u["open"]:
                diffs["newStrict"] += v["strict"]
                diffs["newGood"] += v["good"]
                diffs["newIncome"] += v["Iearn"]
            if v["open"] and u["open"]:
                diffs["shared"] += 1
                diffs["sharedGood"] += v["good"]-u["good"]
                diffs["sharedIncome"] += v["Iearn"]-u["Iearn"]
        out[key] = dict(sums, differences=diff, places=dict(diffs))
    return out


def run():
    rows = grade_day.read(HERE/"day.jsonl.gz")
    counts = {k: Counter() for k in WORLDS}
    records = {k: [] for k in WORLDS}
    for r in rows:
        if "local" not in r:
            continue
        p = Project(r["seed"])
        try:
            draws = generate(p)
            for mode in WORLDS:
                records[mode].append(case(r, mode, branch(draws, mode), counts[mode]))
        finally:
            close(p)
    totals = {m: summarize(v) for m, v in records.items()}
    closed = sum("closed" in r and r["closed"][1] is not None for r in rows)
    for m in WORLDS:
        for cell in totals[m].values():
            cell["post"] += closed
    verdict = json.loads((HERE/"verdict.json").read_text())
    for m in WORLDS:
        for k in BASE:
            result, book = totals[m][k], verdict["total"][m][k]
            for z in ("H", "I", "post", "open", "strict", "good"):
                u = {"open":"Iopen", "good":"Igood"}.get(z, z)
                need(abs(result[z]-book[u]) < TOL, "wrong baseline")
    return dict(counts=counts, totals=totals)


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
