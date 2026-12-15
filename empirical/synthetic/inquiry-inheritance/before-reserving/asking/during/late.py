"""Audit balances on separate paths. Crossing a threshold need not reveal a decision time."""
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import statistics

from audit_revision import fresh, require, check_stored, SITES, np
from opportunity import day, FEE, READY, S, allowance, ceiling, floor_for
from self_check import under, Missing

HERE = Path(__file__).resolve().parent
OPTIONS = ("reader","fit95","fee","ready")


def wallet(room, b):
    return room+round(Fraction(b-allowance(room),2048))


def run(method, room, public, signs, means, stored):
    acts, tape, budgets = [], [], [allowance(room)]
    def see(i):
        require(i==len(acts),"preview")
        return public[i]
    def settle(i,a):
        require(i==len(acts),"not settled")
        require(8*abs(a)*(2048+abs(a))<=budgets[-1],"liability")
        v = (2048*int(signs[i])-a)*a
        acts.append(a)
        tape.append((a,v))
        budgets.append(budgets[-1]+v)
        return v
    target = {"fee":FEE,"ready":READY}.get(method)
    changed = day(room,see,settle,"fit95" if method=="fit95" else "reader",target)
    a = np.array(acts, dtype=np.int64)
    if target is None:
        check_stored(stored["resume/"+method],room,a,signs,means)
    p = a/S
    q = math.fsum(2*means*p-p*p)/len(p)
    end = wallet(room,budgets[-1])
    first = None
    for j,b,original,taken in changed:
        require(b==budgets[j-1] and taken==acts[j-1] and taken*original>0,"change")
        def upper(m):
            return wallet(room,ceiling(b+abs(m)*(2048-abs(m)),256-j))
        require(upper(abs(taken)-1)<target<=upper(taken),"not minimal")
        if first is None:
            m = abs(taken)-1
            raw = wallet(room,b+m*(2048-m)+(256-j)*S*S)
            first = dict(less=upper(m),upper=upper(m+1),withoutCap=raw)
            if raw<target:
                require(end<=target, "bare fee")
        require(end<=upper(taken),"upper bound")
    return tape,budgets,dict(q=q,end=end,net=end-room-FEE,fee=int(end>=FEE),
            ready=int(end>=READY),good=int(q>.05),both=int(q>.05 and end>=READY),
            changes=len(changed),first=changed[:1],ceiling=first)


def compare(room, public, observed, expected):
    # Can a separate auditor reconstruct the alternative using only these postings?
    result = [allowance(room)]
    pay = under(observed)
    def shadow(i,a):
        v = pay(i,a)
        result.append(result[-1]+v)
        return v
    missing = None
    try:
        day(room,public.__getitem__,shadow,"fit95")
    except Missing as e:
        missing = e.row
    require(result==expected[:len(result)], "alternative prefix")
    return result, missing


def first_at(balances, room, due):
    k = floor_for(room,due)
    first = next((i for i,b in enumerate(balances) if b>=k),None)
    shut = next((i for i,b in enumerate(balances) if ceiling(b,256-i)<k),None)
    return first,shut


def record(seed,site,room,f,g,y,m,stored,examples):
    public = list(zip(f,g,strict=True))
    paths = {k:run(k,room,public,y,m,stored) for k in OPTIONS}
    past = paths["reader"][0][:134]
    require(all(t[:134]==past for t,_,_ in paths.values()), "past")
    actual,book,_ = paths["reader"]
    other,hole = compare(room,public,actual,paths["fit95"][1])
    posted = {k:z for k,(_,_,z) in paths.items()}
    limits = {}
    for goal in (FEE,READY):
        own,shut = first_at(book,room,goal)
        near,_ = first_at(other,room,goal)
        limits[goal] = [own,shut,near,hole]
    if seed==1315366 and site in ("AB","BA"):
        columns = {k:[wallet(room,b) for b in v] for k,(_,v,_) in paths.items()}
        first = posted["fee"]["first"][0]
        j,b,a,changed = first
        possible = ceiling(b,257-j)
        already = ceiling(book[j],256-j)
        last = book[-1]
        # Reversing the first affected sign retains the entire preceding record.
        reverse = y.copy()
        reverse[j-1] *= -1
        t,v,z = run("fee",room,public,reverse,m,stored)
        require(t[:j-1]==actual[:j-1] and t[j-1][0]==changed, "unexpected reversal")
        examples[site] = dict(data=posted,limits=limits,balances=columns,
                priorBest=wallet(room,possible),remainingBest=wallet(room,already),
                sign=int(y[j-1]),original=actual[j-1],alternative=paths["fee"][0][j-1],
                reversed=t[j-1],afterReversal=wallet(room,v[j]),
                bestAfterReversal=wallet(room,ceiling(v[j],256-j)),
                reversalEnd=z["end"],lastAllowance=last)
    return posted,limits


def summary(paths):
    by_policy = {}
    for k in OPTIONS:
        all_runs = [p[k] for p,_ in paths]
        by_policy[k] = dict(q=statistics.fmean(p["q"] for p in all_runs),
            net=statistics.fmean(p["net"] for p in all_runs),
            **{key:sum(v[key] for v in all_runs) for key in ("fee","ready","good","both","changes")})
        selected = [p for p,_ in paths if p[k]["changes"]]
        if selected:
            limit = FEE if k=="fee" else READY
            by_policy[k]["affected"] = dict(count=len(selected),
                bare=sum(p[k]["ceiling"]["withoutCap"]<limit for p in selected),
                succeededBare=sum(p[k]["end"]>=limit and p[k]["ceiling"]["withoutCap"]<limit
                                  for p in selected),
                morePossible=sum(p[k]["ceiling"]["upper"]>limit for p in selected), **{key:[
                sum(p[k][key]>p["reader"][key] for p in selected),
                sum(p[k][key]<p["reader"][key] for p in selected),
                statistics.fmean(p[k][key]-p["reader"][key] for p in selected)]
                for key in ("end","q","fee","ready","good","both")})
    return by_policy


def joined(pairs):
    out={}
    for k in OPTIONS:
        phases = {q:sum(all(x[0][k][q] for x in entries) for entries in pairs)
                  for q in ("fee","ready","good","both")}
        out[k] = dict(phases,passAndFee=sum(all(d[0][k]["fee"] and d[0][k]["good"]
                          for d in p) for p in pairs))
    return out


def main():
    examples, data, affected, times = {}, {}, {}, {}
    with gzip.open(HERE/"revision.jsonl.gz","rt") as a,gzip.open(HERE/"repaired.jsonl.gz","rt") as b:
        for seed,r0,r1 in zip(range(1315001,1319097),a,b,strict=True):
            r,z = json.loads(r0),json.loads(r1)
            require(r["seed"]==z["seed"]==seed,"order")
            if "AA" not in r:
                continue
            room = min(r["cash"])-FEE
            paths = data[seed] = {}
            for site,f,g,y,m in fresh(r):
                p,limits = record(seed,site,room,f,g,y,m,z[site],examples)
                paths[site] = p,limits
                if p["fee"]["changes"] or p["ready"]["changes"]:
                    affected[f"{seed}/{site}"] = p
                if p["fit95"]["fee"] and not p["reader"]["fee"]:
                    times[f"{seed}/{site}"] = limits[FEE]
    details={s:summary([p[s] for p in data.values()]) for s in SITES}
    for key,loc in (("stable",SITES[:2]),("moving",SITES[2:]),("all",SITES)):
        details[key]=summary([p[s] for p in data.values() for s in loc])
        details[key]["joint"]=joined([[p[s] for s in loc] for p in data.values()])
    return dict(n=len(data),summary=details,examples=examples,times=times,affected=affected)


if __name__=="__main__":
    print(json.dumps(main(),allow_nan=False,separators=(",",":")))
