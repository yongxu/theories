"""Frozen tests on the received reports and separate continuations."""
import gzip
import json
from statistics import mean
import sys
import wire
from pool import ARM, D, E, SEEDS, MIRRORS, START, TEST, enforce
from study import price


def read(name):
    with (gzip.open if str(name).endswith(".gz") else open)(name,"rt") as f:
        return list(map(json.loads,f))


def mate(value):
    return wire.rescale(value.encode(),-1).decode()


def bill(s,start,c,floor):
    enforce(s["start"]==start and s["end"]>=floor,"entry/reserve")
    n = 0
    for _,_,length,unit,after,_ in s["paid"]:
        n += length
        enforce(length>0 and unit==c and after==start-n*c,"chronology")
    enforce(n==s["n"] and s["end"]==start-c*n,"fee")
    return len(wire.decode(s["report"].encode()))


def check(r):
    views = r["views"]
    enforce(tuple(views)==MIRRORS,"orientation")
    for view in views.values():
        enforce(tuple(view)==ARM,"instrument")
        for arm,g in view.items():
            c = price(arm)
            enforce(bill(g["C"],START,1,2400)<=1,"first grammar")
            enforce(tuple(g["D"])==D and tuple(g["E"])==E,"complete forks")
            for w,d in g["D"].items():
                width = bill(d,g["C"]["end"],c,320*c)
                if width<=1 and w=="mix":
                    enforce(d["Q"]<=.2025+1e-11,"D one-term bound")
                if arm=="one":
                    enforce(width<=1,"extra instruction")
            for w,e in g["E"].items():
                d = g["D"]["mix" if w=="mixflip" else w]
                width = bill(e,d["end"],c,64*c)
                enforce(e["report"]=={"keep":d["report"], "flip":mate(d["report"]),
                                      "retire":wire.EMPTY.decode()}[e["action"]],"lost review")
                if width:
                    enforce(e["n"]>0,"unused evidence")
                if width<=1 and w.startswith("mix"):
                    enforce(e["Q"]<=.2025+1e-11,"E one-term bound")
                later = e["later"]
                same = view["three"]["E"][w]["later"]
                enforce(later["file"]==same["file"] and later["count"]==TEST,"unpaired use")
                enforce(later["expected"]<=later["best"]+1e-12,"ceiling")
    x,y = (v["horizontal"] for v in views.values())
    for a,b in [(x["C"],y["C"]),*((x[k][w],y[k][w]) for k in ("D","E") for w in x[k])]:
        for key in ("start","end","paid","action","evidence","report"):
            enforce(a[key]==b[key],"binary broke reflection symmetry")
    enforce((x["C"]["Q"]+y["C"]["Q"])/2<=.405+1e-11,"mirror ceiling")


def inherited(g):
    c,e = g["C"]["report"],g["E"]
    return bool(c!=wire.EMPTY.decode() and e["stay"]["report"]==c and
                e["flip"]["report"]==mate(c) and e["erase"]["report"]==wire.EMPTY.decode())


def discovered(g):
    d,e = g["D"]["mix"],g["E"]
    return (d["action"]=="extend" and len(wire.decode(d["report"].encode()))==2 and
            d["Q"]>.2525 and e["mix"]["action"]=="keep" and e["mixflip"]["action"]=="flip"
            and all(e[w]["Q"]>.2525 and e[w]["later"]["expected"]>.24
                    for w in ("mix","mixflip")))


def difference(view,w):
    up,down = (view[a]["E"][w]["later"] for a in ("three","one"))
    return [up["expected"]-down["expected"],up["hits"]-down["hits"]]


def ticket(r):
    vs = list(r["views"].values())
    def avg(a):
        return mean(v[a]["C"]["Q"] for v in vs)
    a = (all(v["three"]["C"]["Q"]>.60 and
             v["three"]["C"]["Q"]-v["scramble"]["C"]["Q"]>.20 for v in vs)
         and avg("three")-avg("horizontal")>.10)
    b = all(inherited(v["three"]) for v in vs)
    c = all(discovered(v["three"]) for v in vs)
    e = any(v["three"]["D"]["mix"]["n"]!=v["price"]["D"]["mix"]["n"] for v in vs)
    change = [difference(v,w) for v in vs for w in ("mix","mixflip")]
    return dict(seed=r["seed"],A=a,B=b,C=c,D=a and b and c,E=e,
                F=c and all(delta>.005 for delta,_ in change),paired=change)


def stats(rows,arm):
    successes = {key:[] for key in ("B","C")}
    records = []
    endings = []
    for row in rows:
        gs = [v[arm] for v in row["views"].values()]
        if all(inherited(g) for g in gs):
            successes["B"].append(row["seed"])
        if all(discovered(g) for g in gs):
            successes["C"].append(row["seed"])
        records.extend(gs)
        endings.extend(e["end"] for g in gs for e in g["E"].values())
    by = {}
    for w in E:
        es = [g["E"][w] for g in records]
        ds = [g["D"]["mix" if w=="mixflip" else w] for g in records]
        by[w] = dict(Dn=mean(d["n"] for d in ds),En=mean(e["n"] for e in es),
                     Dq=mean(d["Q"] for d in ds),Eq=mean(e["Q"] for e in es),
                     expected=mean(e["later"]["expected"] for e in es),
                     hits=sum(e["later"]["hits"] for e in es),
                     total=sum(e["later"]["count"] for e in es))
    return dict(**successes,first=mean(g["C"]["Q"] for g in records),
                minimum=min(endings),spare=min(endings)//price(arm),uses=by)


def summary(rows):
    enforce([r["seed"] for r in rows]==list(SEEDS),"denominator")
    for r in rows:
        check(r)
    cases = list(map(ticket,rows))
    limits = dict(A=24,B=16,C=12,D=8,E=8,F=8)
    passed = {k:[r["seed"] for r in cases if r[k]] for k in limits}
    methods = {a:stats(rows,a) for a in ARM}
    m,n = methods["three"],methods["axes"]
    win = len(m["C"])>len(n["C"]) and m["uses"]["mix"]["expected"]>n["uses"]["mix"]["expected"]
    return dict(verdict={key:len(passed[key])>=limit for key,limit in limits.items()},
                threeBeatsAxes=win,passed=passed,methods=methods,cases=cases)


if __name__=="__main__":
    print(json.dumps(summary(read(sys.argv[1])),indent=2,allow_nan=False))

