"""Post-hoc upper bounds. Full access only here, after all scores were frozen."""
import argparse
from itertools import product
import json
from pathlib import Path

import numpy as np
from short import ALL, HERE, SPLIT, hidden
import run_trial as k
from network import SEEDS, require, setup, write_json

POLICIES = list(product(range(5), repeat=2))


def limit(env, ax, h, cut, phase):
    state, _, base, a, ab, rules = k.prepare(env, ax, h)
    # A uses fixed inputs. Both branches are recomputed for offline bounds.
    branches = []
    for j in (0,1):
        b = np.full(len(ab), j)
        v, _ = k.propose(env,ax,state,a,ab,b,base)
        pay,_ = k.at_site(env,ax,state,2,v)
        branches.append((pay==1).astype(int))
    pay = np.stack(branches,1)
    # Even if B knew more, C cannot change with no A receipt in this protocol.
    require(np.all(pay[ab<0,0]==pay[ab<0,1]),"missing exposure")
    idx = np.arange(cut,len(ab))
    realized = [int(pay[idx,k.decide(rules,ab,policy)[idx]].sum()) for policy in POLICIES]
    # Independent factorization by the two possible observed first replies.
    base_sum = int(pay[idx[ab[idx]<0],0].sum())
    pieces = []
    for bit in (0,1):
        use = idx[ab[idx]==bit]
        pieces.append([int(pay[use,rules[use,i]].sum()) for i in range(5)])
    require(realized==[base_sum+pieces[0][i]+pieces[1][j] for i,j in POLICIES],"factorization")
    for choice, n in phase:
        require(realized[POLICIES.index(tuple(choice))]==n, "replay", ax, choice, n)
    return realized,int(pay[idx].max(1).sum()),pieces,base_sum


def combine(*parts):
    totals = [sum(x) for x in zip(*(z[0] for z in parts),strict=True)]
    best = max(totals)
    full = sum(z[1] for z in parts)
    require(best<=full, "oracle")
    return dict(menu=best, free=full, best=[p for p,n in zip(POLICIES,totals) if n==best],
                all=totals, split=[z[2:] for z in parts])


def against(upper, old, comparator):
    return {key:old+sum(row[key] for row in upper.values())-comparator for key in ("menu","free")}


def cost_bound(r, seed, order, h):
    env,t,perm = k.situation(seed,order[475:],True)
    require(k.digest(*env,t,perm)==r["test_hash"], "K sample")
    result = {}
    debt = baseline = 0
    for ax in ("X","Y"):
        train = r["training"][ax]
        test = r["testing"][ax]["arms"]
        checks = [(lesson["policy"],test[key]["found"]) for key,lesson in train["learned"].items()]
        result[ax] = combine(limit(env,ax,h,0,checks))
        debt += train["arms"]["report"]["found"]-train["arms"]["trial"]["found"]
        baseline += test["report"]["found"]
    return dict(sites=result,debt=debt,reference=baseline,K4=against(result,-debt,baseline))


def horizon_bound(r, seed, order, h):
    start = k.situation(seed+6000,order[400:475],False)
    end = k.situation(seed+6000,order[475:],True)
    for phase,data,i in [("start",start,0),("end",end,1)]:
        quota = np.random.default_rng(6159000+seed+10000*i).integers(10,size=len(data[1]))
        require(r[phase]==k.digest(*data[0],data[1],data[2],quota),"sample")
    short, last = {}, {}
    def amount(arm,slots=("early","middle","end")):
        return sum(row["histories"][arm][s]["found"] for row in r["rows"].values() for s in slots)
    for ax, row in r["rows"].items():
        def validate(slot):
            return [(lesson["policy"],row["histories"][key][slot]["found"])
                    for key,lesson in row["lessons"].items()
                    if slot=="end" or not key.startswith("long_")]
        middle = limit(start[0],ax,h,SPLIT,validate("middle"))
        final = limit(end[0],ax,h,0,validate("end"))
        short[ax],last[ax] = combine(middle,final),combine(final)
    first = amount("trial",["early"])
    return dict(sites=short,last=last,early=first,
                S1=against(short,first,amount("long_trial")),
                S2=against(short,first,max(amount("report"),amount("shuffle"))),
                S3=against(short,first,max(map(amount,("notice","both","quota","if_changed")))),
                S4=against(last,0,max(amount(z,["end"]) for z in ("rotate","fixed_x","fixed_y"))))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    setup()
    K=json.loads((HERE/"recorded/results.json").read_text())["results"]
    S=json.loads((HERE/"short_records/outcome.json").read_text())["results"]
    answers = {}
    for seed in ALL:
        h,order=hidden(seed)
        key=str(seed)
        result=horizon_bound(S[key],seed,order,h)
        answers[key] = dict(short=result)
        if seed in SEEDS:
            answers[key]["original"]=cost_bound(K[key],seed,order,h)
            print(seed,answers[key]["original"]["K4"],flush=True)
    write_json(args.output,answers)
