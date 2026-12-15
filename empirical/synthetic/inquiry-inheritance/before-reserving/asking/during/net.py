"""What can the same two wallets still pay? A reanalysis of the D and R records."""
from collections import Counter
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import statistics

from audit_revision import fresh, require, check_stored, amount_limit, SITES, np

HERE = Path(__file__).resolve().parent
FEE = 81*512
PART = 49*512
KINDS = ("probe", "cheap", "reader", "reader1", "fit", "fit95")
GROUPS = dict(stable=SITES[:2], moving=SITES[2:], all=SITES, **{s:(s,) for s in SITES})


def revisit(kind, start, room, f, g, y, m, stored=None):
    """Rebuild a path up to the first 134 postings, then measure what changed.

    'once' permits a one-tick intervention in the non-opposing group
    only until its first nonzero observation. Opposition is unchanged.
    """
    money, w, state = amount_limit(room), .5, [[0,0],[0,0]]
    c = d = count = additions = 0
    common = False
    trace = []
    for i, (x,z,sign) in enumerate(zip(f,g,y.tolist(),strict=True)):
        group = int(x*z<0)
        rule = "probe" if start=="resume" and i<134 else kind
        if rule=="probe":
            want = round(w*x+(1-w)*z)
        elif rule=="cheap":
            want = 0 if group else x
        elif rule in ("fit","fit95"):
            tilt = min(max(c/(4194304+d),-1),1)
            want = round((x+z+tilt*(x-z))/2)
        else:
            num,den = state[group]
            want = round(x*min(max(num/(den+4000000),-1),1))
        if not want and x!=z and rule in ("probe","fit","fit95"):
            want = 1 if x>z else -1
        extra = False
        if rule.startswith("reader") and not want and x:
            extra = not group and (start=="contact" or (start=="once" and not common))
            if group or extra:
                want = 1 if x>0 else -1
        cap = math.isqrt(1024**2+money//8)-1024
        a = min(cap,max(-cap,want))
        trace.append(a)
        if not a:
            continue
        money += a*(2048*sign-a)
        if extra:
            count += 1
            additions += common
        common |= not group
        u,v = state[group]
        decay = .95 if kind=="reader" else 1
        state[group] = [u*decay+1024*sign*x, v*decay+x*x]
        if x!=z:
            decay = .95 if kind=="fit95" else 1
            c = c*decay+(2048*sign-x-z)*(x-z)
            d = d*decay+(x-z)**2
            left = w*(1+.8*sign*(x/1024))
            w = left/(left+(1-w)*(1+.8*sign*(z/1024)))
    acts = np.array(trace, dtype=np.int64)
    if stored is not None:
        check_stored(stored,room,acts,y,m)
    def mean(j):
        p = acts[j:]/1024
        return math.fsum(2*m[j:]*p-p*p)/len(p)
    return dict(q=mean(0),late=mean(128),after=mean(134),last=mean(192),
                earned=round(Fraction(money-amount_limit(room),2048)),room=room,
                extra=count,repeat=additions)


def rows():
    with gzip.open(HERE/"revision.jsonl.gz","rt") as src, gzip.open(HERE/"repaired.jsonl.gz","rt") as rep:
        for seed,first,second in zip(range(1315001,1319097),src,rep,strict=True):
            r, z = json.loads(first), json.loads(second)
            require(r["seed"]==z["seed"]==seed,"ordering")
            if "AA" not in r:
                continue
            table = {}
            room = min(r["cash"])-FEE
            for place,f,g,y,m in fresh(r):
                outcomes = {}
                for k in KINDS:
                    label = "resume/"+k
                    outcomes[label] = revisit(k,"resume",room,f,g,y,m,z[place][label])
                    if k.startswith("reader"):
                        label = "contact/"+k
                        outcomes[label] = revisit(k,"contact",room,f,g,y,m,z[place][label])
                        outcomes["once/"+k] = revisit(k,"once",room,f,g,y,m)
                    else:
                        outcomes["contact/"+k] = revisit(k,"contact",room,f,g,y,m,r[place][k])
                table[place]=outcomes
            yield seed,table


def reduce_cases(items):
    def avg(key):
        return statistics.fmean(v[key] for v in items)
    def every(predicate):
        return int(all(predicate(v) for v in items))
    again = every(lambda v: v["room"]+v["earned"]>=FEE)
    good = every(lambda v: v["q"]>.05)
    return dict(q=avg("q"),late=avg("late"),after=avg("after"),last=avg("last"),
                earned=avg("earned"),net=avg("earned")-FEE,partial=avg("earned")-PART,
                paid=every(lambda v: v["earned"]>=FEE),
                positive=every(lambda v: v["earned"]>FEE),
                partPaid=every(lambda v: v["earned"]>=PART),
                again=again,good=good,goodAgain=good*again,
                goodPaid=good*every(lambda v:v["earned"]>=FEE))


def summary(all_records, places):
    methods = list(all_records[0][1]["AA"])
    table = {k:[reduce_cases([t[s][k] for s in places]) for _,t in all_records] for k in methods}

    def total(cases):
        return {k:(statistics.fmean if k in ("q","late","after","last","earned","net","partial")
                   else sum)(v[k] for v in cases) for k in cases[0]}

    def pair(a,b,key):
        diffs = [u[key]-v[key] for u,v in zip(table[a],table[b],strict=True)]
        return [statistics.fmean(diffs), statistics.stdev(diffs)/math.sqrt(len(diffs)),
                sum(d>0 for d in diffs),sum(d<0 for d in diffs)]
    pairs = [("resume/reader","resume/"+k) for k in ("reader1","cheap","probe","fit95")]
    pairs.extend([("resume/fit95","resume/fit"),("contact/fit95","contact/fit"),
                  *(("once/reader","once/reader1" if k=="reader1" else "contact/"+k)
                    for k in ("reader1","probe","cheap")),
                  ("contact/reader","once/reader")])
    return {"meansAndCounts": {k:total(cases) for k,cases in table.items()},
            "paired": {a+"-"+b:{key:pair(a,b,key) for key in
                        ("q","late","after","last","net","good","again","goodAgain")}
                       for a,b in pairs} if len(places)>1 else {}}


def main():
    data = list(rows())
    out = {"n":len(data),"fee":FEE,"part":PART}
    out.update({g:summary(data,s) for g,s in GROUPS.items()})
    extra = Counter()
    refused = {}
    for i,case in data:
        for place,entry in case.items():
            for k in ("reader","reader1"):
                tag = "contact/"+k
                v = entry[tag]
                extra[k+"/first"] += v["extra"]-v["repeat"]
                extra[k+"/again"] += v["repeat"]
                extra[k+"/paths"] += int(v["repeat"]>0)
            v=entry["resume/reader"]
            if v["room"]+v["earned"]<FEE and v["q"]>.05:
                refused.setdefault(place,[]).append(i)
    out["noRepeat"] = refused
    out["extra"] = extra
    return out


if __name__=="__main__":
    print(json.dumps(main(),allow_nan=False,separators=(",",":")))
