"""Focused replay. Fail closed on changed receipts, scores, ledgers or proof inputs."""
import gzip
import json
from collections import Counter

import ask
import meeting
import online
import permute
import revisit
import sensitivity
import study_return as first
import together
import view
from meeting import require
from study_return import HERE, PAIRS, ticks, digest


def replay(name, run, pin):
    path = HERE/(name+".json.gz")
    require(digest(path) == pin, name, "archive digest")
    with gzip.open(path) as reader:
        raw = reader.read()
    trial = run()
    fresh = json.dumps(trial, sort_keys=True, separators=(",",":"), allow_nan=False)+"\n"
    require(fresh.encode() == raw, name, "replay mismatch")
    print(name, len(trial["trials"]), trial["summary"]["verdicts"])
    return trial["trials"]


def receipts(t):
    for initial, follow in zip(t["initial"],t["continued"],strict=True):
        balance = 4192
        for r in [initial["C"]] + ([follow["D"],follow["E"]] if follow else []):
            require(r["start"] == balance, "account reset")
            for _,_,n,c,end,_ in r["paid"]:
                balance -= n*c
                require(balance == end and end >= 0, "overdrawn")
            require(r["end"] == balance, "missing charge")
        if follow:
            require(follow["extra"]["end"] == balance-256, "extra validation")


def check_first(trials):
    gaps = []
    difference = study = 0
    strict = Counter()
    for t in trials:
        receipts(t)
        own = t["arms"]["own"]
        for name, arm in t["arms"].items():
            for c in arm["calls"]:
                if c["strict"]:
                    strict[name,c["hops"]] += 1
                require(bool(c["hops"]) == ("route" in c), "unearned attendance")
        initial = {p:ticks(x["C"]["evidence"]["score"]) for p,x in zip(PAIRS,t["initial"],strict=True)}
        for c in own["calls"]:
            if not c["hops"]:
                require("feedback" not in c, "phantom letter")
                continue
            require(c["feedback"]["new"] == c["feedback"]["old"], "different choice")
            study += int(bool(c["feedback"]["new"]["opened"] and c["feedback"]["new"]["closed"]))
            p = c["pair"]
            e = t["continued"][PAIRS.index(p)]["extra"]
            difference += int(e["new"] != e["old"])
            for i in p:
                alt = max(v for q,v in initial.items() if q != p and i in q)
                gaps.append(alt-max(e["new"],e["old"]))
    require((len(gaps), min(gaps), difference, study) == (528,100502,260,154), "R")
    require([(strict[a,1],strict[a,1]+strict[a,2]) for a in first.ARMS] ==
            [(214,224),(104,104),(174,270),(165,273)], "deadlines")


def check_input():
    src = (HERE/"Witness.lean").read_text()
    for seed, key, update in ((30,"allNew",set()),(30,"revert12",{(1,2)}),
                              (48,"fresh",set()),(48,"back",{(1,2)})):
        f,scores = ask.evaluate(seed,0,update)
        line = "def "+key+" := table "+" ".join(str(scores[p]) for p in PAIRS)
        require(line in src.splitlines(), "proof input",key)
        require(f == {(30,False):(1,2,1,2),(30,True):(1,0,3,2),
                      (48,False):(2,2,1,1),(48,True):(2,0,0,1)}[seed,bool(update)], key)
    prior = ask.context(30,0)[2]
    require(("def prior := table "+" ".join(str(prior[p]) for p in PAIRS)) in src.splitlines(),
            "prior")
    for delta in ("new","old"):
        prior[1,2] = ask.context(30,0)[3][1,2][delta]
        require(("Top (table "+" ".join(str(prior[p]) for p in PAIRS)+") stale") in src, "alone")


def check_blocks(trials):
    for t in trials:
        receipts(t)
        for b in t["blocks"]:
            reached = {x["pair"] for x in b["arrivals"]}
            require(reached == {p for p,n in zip(PAIRS,meeting.access(b["initial"])[b["lost"]],
                                                 strict=True) if n}, "borrowed arrival")
            for window in range(3):
                people = [i for a in b["arrivals"] if a["tick"] == window for i in a["pair"]]
                require(len(set(people)) == len(people), "overlap")
            for key,undo in (("new",set()), ("old",reached)):
                plan,_ = ask.evaluate(t["seed"], b["lost"],undo)
                require(plan == b[key], "wrong plan")
            for x in b["tests"]:
                plan,_ = ask.evaluate(t["seed"], b["lost"], {x["pair"]})
                require(plan == x["removed"], "wrong withdrawal")
                require(x["alone"] == x["reference"], "single difference")


def check_48():
    f,s = ask.evaluate(48,0,set())
    only = frozenset({0,3})
    for target in ((0,3),None):
        require(ask.repairs(f,s,target,allowed=only)["feasible"] == 0,"outside help")
        require(ask.repairs(f,s,target,1)["feasible"] == 0,"one tick")
        require(ask.repairs(f,s,target,2)["feasible"] == 0,"two ticks")
        v = ask.repairs(f,s,target)
        require(v["feasible"] == 6 and [g["people"] for g in v["minimal"]] ==
                [[0,2],[1,2],[1,3]],"repairs")
    v = ask.repairs(f,s,(0,3),allowed=only,preserve=False)
    require(v["feasible"] == 1 and len(v["minimal"][0]["closed"]) == 12,"isolation")
    for loss in [0,2]:
        for withdraw in (False,True):
            q = ask.query(48,0,{(1,2)} if withdraw else set(),loss,(0,3),None,only)
            require(q.get("both",False) == ((loss == 2) == withdraw), "opposite histories")
    require(ask.query(48,0,set(),0,(0,3),1,only)["status"] == "late", "too late")
    require(ask.query(48,0,set(),2,(0,3),1,only)["status"] == "disconnected", "no route")


def check_clocks():
    require(meeting.audit_clocks() == 82944,"clock count")
    for f in meeting.plans(4):
        for lost,row in enumerate(meeting.access(f)):
            for p,n in zip(PAIRS,row,strict=True):
                v = meeting.visits(f)
                for direct in (True,False):
                    require((meeting.twins(v,lost,*p,direct) is None) ==
                            (n == 1 if direct else n > 0), "counterexample")
                for t in range(4):
                    r = meeting.actual(f,lost,*p,(1,0,1,0),(1,1,0,0),t)
                    require((r is not None) == (0 < n <= t), "deadline")
    print("81 plans × 4 losses × 256 worlds, direct comparison and relay")


if __name__ == "__main__":
    check_clocks()
    require(view.rendered() == view.PAGE.read_text(), "stale offline data")
    check_first(replay("ledger",first.run,"8604d50265bb4c281f814ae72e722b90d90d222e2aa997aab781024050fd8883"))
    second = replay("together",together.run,"321a738522ed96ed704c443063f19e2c0590492c81bcf396926fa2471caa5fae")
    third = replay("permute",permute.run,revisit.THIRD)
    check_blocks(second+third)
    check_input()
    check_48()
    for group, target in ((second,[17,5,7,0]), (third,[11,2,5,2])):
        totals = permute.counts(group)["counts"]
        require([totals[k+"Pairs"] for k in ("opens","shuts","beyond","restores")] == target,
                "signs")
    last = replay("revisit",revisit.run,"128a7a94b29146be0f8a36c10022be4103f72c6f4f9cbfc9fe49c03604363c21")
    require([sum(len(b[k]) for t in last for b in t["blocks"]) for k in
             ("opened","closed")] == [77,109],"corrections")
    sensitivity.run()
    live = online.run()
    require(json.dumps(live,sort_keys=True,allow_nan=False,indent=2)+"\n" ==
            (HERE/"online.json").read_text(), "online history")
    require(live["arms"]["repair"]["plan"] == (2,3,1,0) and
            live["sensitivity"] == {"10":244,"01":240,"11":236}, "repair")
    print("Online, no reset",live["verdicts"])
    print("Replay, charges, witnesses, permissions and withdrawals verified.")
