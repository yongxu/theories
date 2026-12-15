"""Post-trial alternatives. Keep the same H, per-row inputs, prices and real ledgers."""
from fractions import Fraction as Q
import json
import math

from audit_return import (HERE, S, sequence, streams, ledgers, settings, extract, forecast,
                          choose, scale, np, cost, require, amount_limit)

LIMITS = [1,2,4,8,16]
ENDS = ("stay","restore")


def detail(a, y, m):
    q = math.fsum(2*m*(a/S)-(a/S)**2)/256
    income = round(Q(int(np.sum(a*(2048*y-a))),2048))
    return [q, income]


def group(r):
    rec = r["local"]
    data = dict(settings(r))
    cash = min(rec["cash"])
    fixed = {}
    x = data["local"][2][0]
    roots, attrs = extract(rec["sent"])
    old = next((w for w,u in zip(roots[1:],attrs[1:],strict=True) if u[1]), roots[0])
    f, g = [forecast(w,x) for w in (roots[0],old)]
    for rule in ("reviewSize", "directSize", "averageSize"):
        room = cash-(48 if rule=="reviewSize" else 40)*S
        fixed[rule]=[]
        for mode in ("local","steady"):
            _, (test,bought,_,_), (_,y,m,_) = data[mode]
            if room < 0:
                fixed[rule].append([0.,0])
                continue
            if rule=="reviewSize":
                read = choose(test,bought,forecast(roots[0],test))
                raw = f*{"keep":1,"zero":0,"reverse":-1}[read]
            else:
                raw = (f+g)/2 if rule=="averageSize" else f
            a = scale(raw,room,True)
            require(cost(a)<=amount_limit(room), "unsafe")
            fixed[rule].append(detail(a,y,m))
    if "stay" not in rec:
        return fixed,None
    f,g,pairs = streams(r,data)
    audit = dict(seed=r["seed"], opposites=rec["opposites"])
    l,r0 = np.array(f),np.array(g)
    changes = pairs[0][0] != pairs[1][0]
    split = l!=r0
    nonzero = (l+r0)!=0
    audit.update(changes=int(sum(changes)), oppositeChanged=int(sum(changes & split)),
                 commonChanged=int(sum(changes & ~split)), activeCommon=int(sum(changes & ~split & nonzero)),
                 zeroChanged=int(sum(changes & ~nonzero & ~split)), stableDispute=int(sum(~changes & split)))
    m0, m1 = [p[1] for p in pairs]
    limit = sum((Q(float(a))+Q(float(b)))**2 for a,b in zip(m0,m1,strict=True))/1024
    audit["commonBound"] = float(limit)
    cash -= 81*512
    for key in ("quiet", "probe", "other", "mean", "agree"):
        for div in (LIMITS if key in ("mean","agree") else (8,)):
            name = key+str(div) if key in ("agree","mean") else key
            tapes = [sequence(key,f,g,y,m,cash,divisor=div) for y,m in pairs]
            acts = [np.asarray([v[0] for v in trace]) for trace in tapes]
            vals = [detail(a,y,m) for a,(y,m) in zip(acts,pairs,strict=True)]
            fixed[name] = vals
            if key in ("quiet","probe"):
                raw = [rec[end][key] for end in ENDS]
                require(all(abs(z["quality"]-q)<1e-10 and z["earned"]==earned
                            for z,(q,earned) in zip(raw,vals,strict=True)),"different score")
                audit[key+"Above"] = (sum(x[0] for x in vals)/2 > float(limit)+1e-10)
                audit[key+"SameActs"] = bool(np.all(acts[0]==acts[1]))
                a = [v[1] for v in tapes[0]]
                b = [v[1] for v in tapes[1]]
                audit[key+"FirstDiff"] = next((j+1 for j,(u,v) in enumerate(zip(a,b,strict=True))
                                                 if u!=v), None)
                require((not audit[key+"FirstDiff"]) ==
                        bool(np.all(acts[0][changes]==0)), "ledger iff")
    for name in ("same","back","token","tiltH","tiltOld","wrong"):
        fixed[name] = [[rec[end][name]["quality"],rec[end][name]["earned"]] for end in ENDS]
    return fixed,audit


def passed(pair):
    return min(p[0] for p in pair)>.05


def run():
    scores, audits = {}, []
    original = json.loads((HERE/"return.json").read_text())
    for r in ledgers():
        if "local" not in r or min(r["local"]["cash"])<40*S:
            continue
        scores[r["seed"]], audit = group(r)
        if audit:
            audits.append(audit)
    keys = list(max(scores.values(),key=len))
    tab = {}
    for k in keys:
        values = [v[k] for v in scores.values() if k in v]
        tab[k] = dict(avg=math.fsum(z[0] for t in values for z in t)/4096,
                      both=sum(passed(t) for t in values),
                      income=sum(z[1] for t in values for z in t)/2,
                      beyond=sum(passed(scores[i][k]) for i in original["beyond"]))
    family = [k for k in keys if k.startswith(("mean","agree")) or
              k in ("token","same","back","directSize","averageSize")]
    hits = [i for i,v in scores.items() if any(passed(v[k]) for k in family if k in v)]
    alone = [i for i in original["beyond"] if i not in hits]
    max_avg = sum(max(sum(q[0] for q in v[k])/2 for k in family if k in v)
                  for v in scores.values())/2048
    out = dict(tab=tab,best=dict(keys=family,both=len(hits), avg=max_avg,
                              beyond=len(original["beyond"])-len(alone), missing=alone))
    for name, items in (("all",audits),("opposites",[z for z in audits if z["opposites"]]),
                        ("examples",[z for z in audits if z["seed"] in original["examples"]])):
        out[name] = dict(n=len(items),exact=sum(z["commonChanged"]==z["stableDispute"]==0 for z in items),
                         changedAgreement=sum(z["activeCommon"]>0 for z in items),
                         extraDispute=sum(z["stableDispute"]>0 for z in items),
                         commonSmall=sum(z["commonBound"]<=.05 for z in items),
                         sameLedger=sum(z["quietFirstDiff"] is None for z in items),
                         **{k:sum(z[k] for z in items) for k in
                            ("probeAbove","quietAbove","probeSameActs","quietSameActs")})
    out.update(specific=audits,records=scores)
    return out


if __name__=="__main__":
    print(json.dumps(run(), separators=(",",":"), allow_nan=False))
