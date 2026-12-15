"""Four disjoint questions, all comparisons paired by initial history."""
import gzip
import json
import math
from pathlib import Path
import statistics
import sys

N = 4096
SITES = ("AA","BB","AB","BA")
METHODS = ("probe","fit","fit95","retract","reader","reader1","cheap","warn",
           "warnHalf","confidence","clock")


def read(path):
    with gzip.open(path,"rt",encoding="ascii") as f:
        rows=[json.loads(line) for line in f]
    if [r["seed"] for r in rows]!=list(range(1315001,1319097)):
        raise ValueError("incomplete")
    for r in rows:
        live = "cash" in r and min(r["cash"])>=81*512
        if any((k in r)!=live for k in SITES):
            raise ValueError("missing successor")
        if live:
            for k in METHODS:
                if (r["AA"][k]["half"]!=r["AB"][k]["half"] or
                    r["BB"][k]["half"]!=r["BA"][k]["half"]):
                    raise ValueError("different prefix")
    return rows


def pair(r, names, k):
    x,y = (r[g][k] for g in names)
    return dict(q=(x["quality"]+y["quality"])/2,inc=(x["earned"]+y["earned"])/2,
                late=(x["second"]+y["second"])/2,both=int(min(x["quality"],y["quality"])>.05),
                low=min(x["quality"],y["quality"]), turns=sum(z["change"] is not None for z in (x,y)))


def summarize(table):
    return {k:{p: sum(z[k][p] for z in table) if p in ("both","turns") else
                  math.fsum(z[k][p] for z in table)/N for p in table[0][k]} for k in METHODS}


def delta(v):
    return dict(mean=math.fsum(v)/N,se=statistics.stdev([*v,*([0.]*(N-len(v)))])/math.sqrt(N),
                gains=sum(x>0 for x in v),losses=sum(x<0 for x in v))


def comparison(t, a, b):
    return {p:delta([z[a][p]-z[b][p] for z in t]) for p in ("q","late","inc","both")}


def genuine(r,k):
    h = r["h"]
    if not (h["used"]=="gate" and h["gate"][0]==r["axis"] and h["changed"] and r["otherIsG"]
            and h["start"]>r["at"] and h["accept"]<=192 and h["last"]>.05):
        return False
    a,b = (r[k][method] for method in ("warn","probe"))
    return (a["change"] is not None and a["change"][0]<=192 and a["last"]>.05
            and a["quality"]>b["quality"]+.05 and a["earned"]>b["earned"])


def grade(rows):
    live=[r for r in rows if "AA" in r]
    if not live:
        raise ValueError("no observations")
    groups={"stable":SITES[:2],"moving":SITES[2:]}
    summaries, contrasts = {},{}
    for label,names in groups.items():
        table=[{k:pair(r,names,k) for k in METHODS} for r in live]
        summaries[label]=summarize(table)
        pairs = [("fit","probe"),("fit","retract"),("fit95","fit"),("reader","reader1"),
                 *(("reader",b) for b in ("probe","cheap","fit95")),
                 *(("warn",b) for b in ("probe","confidence","clock","warnHalf","fit"))]
        contrasts[label]={a+"-"+b:comparison(table,a,b) for a,b in pairs}
    names = [[r["seed"],k] for r in live for k in groups["stable"] if genuine(r,k)]
    def win(label, pair, metrics, direction=1):
        return all(direction*contrasts[label][pair][m]["mean"]>0 for m in metrics)
    passed = dict(
        D1=all(win("stable",k,("q","inc","both")) for k in ("fit-probe","fit-retract")),
        D2=bool(names) and all(win("stable","warn-"+b,("q","inc"))
                              for b in ("probe","confidence","clock","warnHalf","fit")),
        D3=all(win("stable",k,("q","inc"),-1) and win("moving",k,("late","inc"))
               for k in ("reader-reader1","fit95-fit")),
        D4=all(win("moving","reader-"+b,("q","inc","both")) for b in ("probe","cheap")))
    changes = {k: {m:dict(q=math.fsum(r[k][m]["quality"] for r in live)/N,
                          feesPaid=len(live),earned=sum(r[k][m]["earned"] for r in live),
                          good=sum(r[k][m]["quality"]>.05 for r in live),
                          turns=sum(r[k][m]["change"] is not None for r in live))
                   for m in METHODS} for k in SITES}
    return dict(n=len(rows),G=sum("start" in r for r in rows),H=sum("h" in r for r in rows),
                I=len(live), passed=passed,examples=names,summary=summaries,
                differences=contrasts,individual=changes)


if __name__=="__main__":
    print(json.dumps(grade(read(Path(sys.argv[1]))),allow_nan=False,separators=(",",":")))
