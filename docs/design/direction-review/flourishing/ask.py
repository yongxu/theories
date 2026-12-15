"""Replay a choice, exhibit indistinguishability and search permitted repairs. Standard library."""
import argparse
from functools import lru_cache
import gzip
import json
from pathlib import Path

from meeting import (access, best_reply, file, pairs, plans, relay, require,
                     twins, visits)

HERE = Path(__file__).resolve().parent
PAIRS = pairs(4)
PEOPLE = frozenset(range(4))
ALL = {(j,*p) for j in PEOPLE for p in PAIRS}


@lru_cache(None)
def load(name):
    with gzip.open(HERE/(name+".json.gz")) as data:
        return {t["seed"]: t for t in json.load(data)["trials"]}


def context(seed, lost):
    t = load("permute" if seed >= 40 else "together")[seed]
    b = t["blocks"][lost]
    values = {p: round(x["C"]["evidence"]["score"]*1000000)
              for p,x in zip(PAIRS,t["initial"],strict=True)}
    arrivals = {tuple(a["pair"]): a for a in b["arrivals"]}
    return t,b,values,arrivals


def evaluate(seed, lost, undo):
    t,b,scores,arrivals = context(seed,lost)
    require(set(undo) <= arrivals.keys(), "no message was received for that pair")
    for p,r in arrivals.items():
        scores[p] = r["old" if p in undo else "new"]
    return best_reply(scores,4), scores


@lru_cache(None)
def reach(f, ticks):
    return frozenset((loss,*p) for loss,row in enumerate(access(f))
                     for p,n in zip(PAIRS,row,strict=True)
                     if n and (ticks is None or n <= ticks))


def repairs(f, scores, target, ticks=None, allowed=PEOPLE, preserve=True):
    """One choice BEFORE loss, not a choice function of the later loss.
    Keep all inclusion-minimal sets of movers. Pick a least-cost plan per set."""
    before = reach(f,ticks)
    goal = ALL if target is None else {(j,*target) for j in PEOPLE}
    if preserve:
        goal = goal | before

    def score(i,j):
        return scores[tuple(sorted((i,j)))]

    options = {}
    feasible = 0
    for g in plans(4):
        changed = frozenset(i for i in PEOPLE if g[i] != f[i])
        if not changed <= allowed or not goal <= reach(g,ticks):
            continue
        feasible += 1
        costs = [score(i,f[i])-score(i,g[i]) for i in range(4)]
        key = (sum(costs),g,costs)
        if changed not in options or key < options[changed]:
            options[changed] = key
    minimal = []
    for group, (cost,g,lines) in sorted(options.items(),key=lambda x:sorted(x[0])):
        if any(other < group for other in options):
            continue
        minimal.append(dict(people=sorted(group), plan=g, costs=lines, total=cost,
                            opened=sorted(reach(g,ticks)-before),
                            closed=sorted(before-reach(g,ticks))))
    return dict(feasible=feasible, minimal=minimal)


def query(seed, lost, undo, later, target, ticks, allowed):
    t,b,_,arrivals = context(seed,lost)
    f,scores = evaluate(seed,lost,undo)
    rows = visits(f)
    records = file(rows,later,(0,1,1,0),(1,0,0,1))
    result = relay(records,*target,limit=ticks)
    full = relay(records,*target)
    report = dict(seed=seed, loss=lost, arrivals=sorted(arrivals), reverted=sorted(undo),
                  scores=[scores[p] for p in PAIRS], plan=f, lossNext=later, pair=target,
                  ticks=ticks, slot=result.slot, route=result.route)
    if full.slot is None:
        report.update(status="disconnected", witness=twins(rows,later,*target))
    elif result.slot is None:
        report.update(status="late", needed=len(full.route), laterRoute=full.route)
    else:
        report["status"] = "reached"
    baseline = reach(tuple(b["old"]),ticks)
    report.update(openedVsOld=sorted(reach(f,ticks)-baseline),
                  closedVsOld=sorted(baseline-reach(f,ticks)))
    if result.slot is not None and seed >= 40:
        k = PAIRS.index(target)
        if target not in arrivals:
            report["review"] = "no inherited program"
        elif t["continued"][k]["extra"]["end"] < 320:
            report["review"] = "balance below 320"
        else:
            r = load("revisit")[seed]["results"][k]
            report["review"] = {w:{key:r[w][key] for key in ("action","changed","Q","n","end")}
                                for w in ("mix","mixflip")}
            report["both"] = r["both"]
    report.update(mayChange=sorted(allowed),
                  preserveAndSecure=repairs(f,scores,target,ticks,allowed),
                  secureAll=repairs(f,scores,None,ticks,allowed))
    return report


def pair(s):
    if s not in {"".join(map(str,p)) for p in PAIRS}:
        raise argparse.ArgumentTypeError("use 01, 02, 03, 12, 13 or 23")
    return tuple(map(int,s))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed",type=int,choices=[*range(20,36),*range(40,56)],default=48)
    parser.add_argument("--lost",type=int,choices=range(4),default=0)
    parser.add_argument("--undo",type=pair,action="append",default=[])
    parser.add_argument("--later",type=int,choices=range(4),default=2)
    parser.add_argument("--pair",type=pair,default="03")
    parser.add_argument("--ticks",type=int,choices=range(4),help="omit for unlimited relay")
    parser.add_argument("--allow",default="0123",help="whose destinations may be changed")
    args = parser.parse_args()
    if not set(args.allow) <= set("0123"):
        parser.error("--allow must contain only the identifiers 0,1,2,3")
    if not set(args.undo) <= context(args.seed,args.lost)[3].keys():
        parser.error("requested pair did not meet in this history")
    answer = query(args.seed,args.lost,set(args.undo),args.later,args.pair,args.ticks,
                   frozenset(map(int,args.allow)))
    print(json.dumps(answer,ensure_ascii=False,indent=2))
