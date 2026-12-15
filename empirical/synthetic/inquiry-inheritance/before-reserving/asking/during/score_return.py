"""Separate scorer. A fixed current batch and an adaptive stream have different grades."""
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import statistics
import sys

N = 2048
PLACES = ("local", "steady", "global")
ENDS = ("stay", "restore")
FIXED = ("fixed", "selective", "copy", "copySize")
ACTIVE = ("probe", "quiet", "token", "tiltH", "tiltOld", "same", "back", "wrong",
          "review", "copy")


def read(path):
    with gzip.open(path, "rt", encoding="ascii") as f:
        rows = [json.loads(line) for line in f]
    if [r["seed"] for r in rows] != list(range(1311001,1313049)):
        raise ValueError("incomplete")
    return rows


def diff(x, y):
    delta = [a-b for a,b in zip(x, y, strict=True)]
    return dict(mean=math.fsum(delta)/N, se=statistics.stdev(delta)/math.sqrt(N),
                gains=sum(v > 0 for v in delta), losses=sum(v < 0 for v in delta))


def fixed(row, place, key):
    rec = row.get(place)
    z = rec and rec["settled"][key]
    ok = bool(z and not rec["oldSplit"] and z["split"] and
              z["quality"] > rec["ceiling"]+.05)
    return dict(open=int(bool(z)), q=z["quality"] if z else 0., income=z["earned"] if z else 0,
                strict=int(ok), good=int(bool(z and z["quality"] > .05)))


def stream(row, end, key):
    rec = row.get("local", {})
    if end in rec:
        return rec[end][key]
    if key == "copy" and "copyOnly" in rec:
        return rec["settled"]["copy"] if end=="stay" else rec["copyOnly"]
    return None


def both(row, key):
    z = [stream(row, m, key) for m in ENDS]
    q, r = [t["quality"] if t else 0. for t in z]
    return dict(open=int(all(z)), stay=q, restore=r, avg=(q+r)/2, both=int(min(q,r)>.05),
                income=sum(t["earned"] if t else 0 for t in z)/2)


def genuine(r, pair):
    rec = r.get("local", {})
    if "stay" not in rec:
        return False
    h = rec["h"]
    a, b = (rec[m]["probe"] for m in ENDS)
    return (h["used"]=="gate" and h["changed"] and h["gate"][0]==r["axis"]
            and h["start"]>r["at"] and h["accept"]<=192 and h["last"]>.05
            and rec["otherIsG"] and rec["opposites"] and rec["oldSplit"]==0
            and a["first"] and b["first"] and a["probes"] and b["probes"]
            and a["weight"]>.9 and b["weight"]<.1 and min(a["last"],b["last"])>.05
            and pair["probe"]["both"] and all(not pair[k]["both"]
                                               for k in ("quiet","same","back","token")))


def summary(table, key, means):
    return {k: (math.fsum(t[key][k] for t in table)/N if k in means
                else sum(t[key][k] for t in table)) for k in table[0][key]}


def grade(rows):
    first, changes = {}, {}
    for place in PLACES:
        t = [{k:fixed(r,place,k) for k in FIXED} for r in rows]
        first[place] = {k:summary(t,k,("q",)) for k in FIXED}
        changes[place] = {k:diff([x["selective"][k] for x in t], [x["fixed"][k] for x in t])
                          for k in ("q", "strict", "income", "good")}
    pooled = {k:diff([sum(fixed(r,p,"selective")[k] for p in PLACES)/3 for r in rows],
                     [sum(fixed(r,p,"fixed")[k] for p in PLACES)/3 for r in rows])
              for k in ("q","income")}
    table = [{k:both(r,k) for k in ACTIVE} for r in rows]
    live = {k:summary(table,k,("stay","restore","avg")) for k in ACTIVE}
    gaps = {a:{k:diff([x["probe"][k] for x in table], [x[a][k] for x in table])
               for k in ("avg", "both", "income")} for a in ACTIVE if a!="probe"}
    examples, exceptions, harm = [], [], []
    for r, d in zip(rows, table, strict=True):
        rec = r.get("local", {})
        if "stay" not in rec:
            continue
        if genuine(r, d):
            examples.append(r["seed"])
        if Fraction(rec["upper"]) <= Fraction(1,20) and d["probe"]["both"]:
            exceptions.append(r["seed"])
        if d["quiet"]["both"] and not d["probe"]["both"]:
            harm.append(r["seed"])
    def wins(seq):
        return all(gaps[a][k]["mean"]>0 for a in seq for k in ("avg","both"))
    passed = dict(
        C1=all(changes["local"][k]["mean"]>0 for k in ("q","strict","income"))
           and all(pooled[k]["mean"]>0 for k in pooled),
        C2=bool(examples) and wins(("quiet","same","back","wrong","token","review","copy")),
        C3=wins(("tiltH","tiltOld")),
        C4=bool(exceptions))
    return dict(passed=passed, examples=examples, beyond=exceptions, harm=harm, fixed=first,
                changes=changes, pooled=pooled, live=live, gaps=gaps)


if __name__ == "__main__":
    print(json.dumps(grade(read(Path(sys.argv[1]))), allow_nan=False, indent=2))
