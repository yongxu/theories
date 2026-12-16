"""Selected history 48. Carry both the program and the account across two real uses."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import sys

import ask
import meeting
from study_return import HERE, digest, pool, study, require
from revisit import np, wire

PIN = "e9a2ab7aff56205cf36d10a971149ea145e1e84fb32c2f1f64d848e532367d3a"
SOURCE = "128a7a94b29146be0f8a36c10022be4103f72c6f4f9cbfc9fe49c03604363c21"


class Later(pool.Device):
    def __init__(self, key, shift):
        super().__init__(key)
        self.shift = shift

    def deck(self, k):
        return super().deck(self.shift+k)


def path(f, key, entry):
    letter = entry["E"]["report"].encode()
    funds = entry["extra"]["end"]
    history = []
    for shift, lost, world, expected in ((200,0,"mix","keep"),(300,2,"mixflip","flip")):
        r = meeting.actual(f,lost,0,3,(0,1,1,0),(1,0,0,1))
        outcome = dict(lost=lost, world=world, route=r.route if r else None,
                       start=funds, incoming=pool.block_hash(np.frombuffer(letter,dtype=np.uint8)),
                       passed=False)
        if r and funds >= 320:
            device = Later(key,shift)
            read = study.live(device,False,"three","E",world,funds,letter)
            x,y,directions,_,_ = device.unseen(world,False)
            original = wire.act(letter,x,y,directions)
            letter = read["report"].encode()
            changed = int(np.count_nonzero(wire.act(letter,x,y,directions) != original))
            funds = read["end"]
            outcome.update(review=read,changed=changed,
                           passed=read["action"] == expected and read["Q"] > .2025
                           and (changed > 0) == (expected == "flip"))
        outcome["end"] = funds
        history.append(outcome)
    return dict(plan=f, history=history, end=funds, both=all(x["passed"] for x in history))


def run():
    require(digest(HERE/"ONLINE.zh.md") == PIN and digest(HERE/"revisit.json.gz") == SOURCE,
            "drift")
    t,b,_,a = ask.context(48,0)
    f,scores = ask.evaluate(48,0,set())
    revert,_ = ask.evaluate(48,0,{(1,2)})
    repairs = ask.repairs(f,scores,(0,3))
    require(len(a) == 6 and len(repairs["minimal"]) > 0, "precondition")
    # Minimize over all feasible schedules, including nonminimal mover sets.
    def cost(g):
        return sum(scores[tuple(sorted((i,f[i])))]-scores[tuple(sorted((i,j)))]
                   for i,j in enumerate(g))
    goal = ask.reach(f,None) | {(j,0,3) for j in range(4)}
    fixed = min((g for g in meeting.plans(4) if goal <= ask.reach(g,None)),key=cost)
    k = ask.PAIRS.index((0,3))
    arms = {name:path(g,t["initial"][k]["key"],t["continued"][k])
            for name,g in (("new",f), ("undo12",revert), ("repair",fixed))}
    # Post hoc sensitivity of this particular appointment to misassigned deltas.
    sensitivity = Counter()
    for order in permutations([r["new"]-r["old"] for r in a.values()]):
        altered = {p:a[p]["old"]+d for p,d in zip(a,order,strict=True)}
        can = ask.reach(meeting.best_reply(altered,4),None)
        sensitivity["".join(str(int((j,0,3) in can)) for j in (0,2))] += 1
    return dict(protocol=PIN, source=SOURCE, arms=arms, sensitivity=sensitivity,
                verdicts=dict(O1=arms["repair"]["both"], O2=arms["repair"]["end"] < 320))


if __name__ == "__main__":
    with Path(sys.argv[1]).open("x", encoding="utf8") as out:
        data = run()
        out.write(json.dumps(data, sort_keys=True, indent=2, allow_nan=False)+"\n")
    print(data["verdicts"])
    for name,arm in data["arms"].items():
        print(name,arm["plan"],[(x.get("review",{}).get("action"),x["end"],x.get("changed"))
                                for x in arm["history"]])
