"""Determine the registered outcomes. An unasked or unsuccessful case stays in its group."""
from collections import Counter
import gzip
import json
from statistics import mean
import sys
from noisy import METHODS, WORLD, NEW, ERR, wire, pool, enforce, blocks
from reopen import old, check_source


def read(file):
    with (gzip.open if str(file).endswith(".gz") else open)(file,"rt") as f:
        return list(map(json.loads,f))


def sale(t,start,c,reserve):
    enforce(t["start"]==start,"endowment")
    count=0
    for part,i,n,fee,end,_ in t["paid"]:
        count+=n
        enforce(n>0 and c==fee and end==start-c*count and end>=reserve,"payment")
    enforce(t["n"]==count and t["end"]==start-count*c and t["end"]>=reserve,"settle")
    return len(wire.decode(t["report"].encode()))


def decisions(r):
    enforce(tuple(r["views"])==pool.MIRRORS and blocks(r["seed"])==r["count"],"fields")
    scale=(1+(r["error"]/100)**2)**2
    for v in r["views"].values():
        enforce(sale(v["C"],pool.START,1,2400)<=1 and v["C"]["end"]==2400,"parent")
        for w in ("stay","mix"):
            arms=v[w]["arms"]
            enforce(tuple(arms)==METHODS,"menu")
            control=arms["free"]["D"]
            measured="coef" in control["evidence"]
            enforce(bool(v[w]["axes"])==measured,"local access")
            for method,g in arms.items():
                d=g["D"]
                width=sale(d,2400,3,960)
                enforce(control["paid"]==d["paid"] and
                        (control["n"]==416 if measured else control["n"]==96),"same D purchases")
                if measured:
                    for k in ("diagnosis","coef"):
                        enforce(d["evidence"][k]==control["evidence"][k],"recalibration")
                    for k in ("keep","flip","refit","retire"):
                        enforce(d["evidence"]["scores"][k]==control["evidence"]["scores"][k],"old options")
                    if method in ("soft","exact") and not g["search"]:
                        enforce(d==control,"failed fallback")
                else:
                    enforce(d==control,"changed early exit")
                enforce(method!="one" or width<=1,"disabled")
                enforce(tuple(g["E"])==(WORLD[1:] if w=="mix" else (w,)),"missing E fork")
                for end,e in g["E"].items():
                    sale(e,d["end"],3,192)
                    expected={"keep":d["report"],"flip":wire.rescale(d["report"].encode(),-1).decode(),
                              "retire":wire.EMPTY.decode()}[e["action"]]
                    enforce(e["report"]==expected,"E letter")
                    enforce(e["report"]==wire.EMPTY.decode() or e["n"]>0,"unexamined use")
                    enforce(e["later"]["file"]==arms["free"]["E"][end]["later"]["file"],"changed question")
                for t in (d,*g["E"].values()):
                    small=len(wire.decode(t["report"].encode()))<2
                    cap=.81 if w=="stay" else (.2025 if small else .405)
                    enforce(t["Q"]<=cap/scale+1e-10,"passive ceiling")


def meets(path):
    d,e=path["D"],path["E"]
    return (d["action"]=="extend" and len(wire.decode(d["report"].encode()))==2 and
            e["mix"]["action"]=="keep" and e["mixflip"]["action"]=="flip" and
            d["Q"]>.2525 and all(g["Q"]>.2525 and g["later"]["expected"]>.24 for g in e.values()))


def improves(a,b):
    return all(a["E"][w]["later"]["expected"] - b["E"][w]["later"]["expected"]>.005
               for w in WORLD[1:])


def one(row,name):
    mix=[v["mix"]["arms"] for v in row["views"].values()]
    result=all(meets(m[name]) for m in mix)
    added=all(improves(m[name],m["one"]) for m in mix)
    same=all(v["C"]["report"]!=wire.EMPTY.decode() and
             v["C"]["report"]==v["stay"]["arms"][name]["E"]["stay"]["report"]
             for v in row["views"].values())
    return dict(J=result,U=result and added,unchanged=same)

def collect(items):
    world = {}
    for mode in METHODS:
        ans = {x:[] for x in ("J","U","unchanged")}
        probes = []
        for r in items:
            after = one(r,mode)
            for k in ans:
                if after[k]:
                    ans[k].append(r["seed"])
            probes.extend(v["mix"]["arms"][mode] for v in r["views"].values())
        d = [v["D"] for v in probes]
        e = [y for v in probes for y in v["E"].values()]
        uses = [t["later"] for t in e]
        world[mode] = dict(**ans,action=dict(Counter(t["action"] for t in d)),
                           Q=mean(t["Q"] for t in d),peak=max(t["Q"] for t in d),
                           delivered=mean(t["Q"] for t in e),
                           meanReads=mean(t["n"] for t in e),spare=min(t["end"] for t in e)//3,
                           expected=mean(t["expected"] for t in uses),
                           hits=sum(t["hits"] for t in uses),total=sum(t["count"] for t in uses))
    places = [(r["seed"],name,w,v[w]["axes"]) for r in items
              for name,v in r["views"].items() for w in ("mix","stay") if v[w]["axes"]]
    found = {}
    for method in ("soft","exact"):
        summaries = [frame for *_,d in places for frame in d[method]]
        wrong = [[seed,name,w,i,axes["count"]] for seed,name,w,d in places
                 for i,axes in enumerate(d[method]) if axes["distance"] is None]
        ds = [fr["distance"] for fr in summaries if fr["distance"] is not None]
        found[method] = dict(total=len(summaries),wrong=wrong,
            average=mean(ds) if ds else None, maximum=max(ds,default=None))
    def loss(k):
        return sorted(set(world["free"][k])-set(world["soft"][k]))
    def gain(k):
        return sorted(set(world["soft"][k])-set(world["free"][k]))
    return dict(n=len(items),methods=world,local=found,gained=gain("J"),lost=loss("J"),
                noLongerSame=loss("unchanged"),nowSame=gain("unchanged"))


def counts(p):
    return {a:len(v["J"]) for a,v in p["methods"].items()}


def compute(items):
    past = list(old())
    enforce(len(past)==32,"past")
    for row,then in zip(items[:32],past,strict=True):
        check_source(row,then)
    enforce([(r["seed"],r["error"]) for r in items[32:]]==
            [(seed,k) for seed in NEW for k in ERR],"new starts")
    for r in items:
        decisions(r)
    old32=collect(items[:32])
    new={}
    for noise in ERR:
        rows=[r for r in items[32:] if r["error"]==noise]
        new[noise]=dict(total=collect(rows),circles=collect(rows[:32]),change=collect(rows[32:]))
    clean=new[0]["total"]
    fresh=clean["methods"]["soft"]
    prev=old32["methods"]["soft"]
    exact=clean["local"]["soft"]
    a,b,c=[counts(new[k]["total"]) for k in ERR]
    checks=dict(
        A=len(prev["J"])>=8 and len(prev["U"])>=6,
        B=len(fresh["J"])>=16 and len(fresh["U"])>=12 and
          min(counts(new[0][group])["soft"] for group in ("circles","change"))>=5,
        C=all(a["soft"]>a[m] for m in ("free","dropL","dropR","flat")) and
          exact["total"]>0 and not exact["wrong"] and exact["maximum"]<1e-6,
        D=b["soft"]>=12 and b["soft"]>max(b["exact"],b["free"]),
        E=all(v==0 for v in c.values()))
    return dict(verdict=checks,old=old32,new=new)


if __name__=="__main__":
    print(json.dumps(compute(read(sys.argv[1])),indent=2,allow_nan=False))
