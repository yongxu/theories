"""Post hoc: is the original G review still useful on the very same two futures?

The verdict requires replacement AND useful performance. Here hold the
letter and the fresh evidence fixed and ask only about useful performance.
This is not a contingent veto or a choice policy.
"""
import gzip
import json
from pathlib import Path
import judge

HERE = Path(__file__).resolve().parent


def usable(steps):
    return (len(steps)==2 and [t["action"] for t in steps]==["keep","reverse"]
            and all(judge.first.excess(steps,i) for i in (0,1)))


def contrast(rows):
    both,won,lost,neither = [],[],[],[]
    present = 0
    for row in rows:
        main,base = [row["trials"][k]["tails"] for k in ("live","rest")]
        judge.need(len(main)==len(base),"G eligibility changed")
        if not base:
            continue
        for l,r in zip(main,base,strict=True):
            judge.need(all(l[k]==r[k] for k in ("received","letter","action"))
                       and all(l["use"][k]==r["use"][k] for k in ("raw","oldSplit","ceiling")),
                       "changed unscaled review")
        present += 1
        group = {(True,True):both,(True,False):won,(False,True):lost,(False,False):neither}
        group[usable(main),usable(base)].append([row["seed"],row["rep"]])
    return dict(origins=len(rows),paid=present,rest=len(both)+len(lost),
                live=len(both)+len(won),both=len(both),neither=len(neither),won=won,lost=lost)


def inspect(rows):
    return dict(first=contrast([r for r in rows if r["rep"]==0]),
                repeats={str(k):contrast([r for r in rows if r["seed"]==k]) for k in judge.FOUR})


if __name__=="__main__":
    with gzip.open(HERE/"ledger.jsonl.gz","rt") as f:
        print(json.dumps(inspect(list(map(json.loads,f))),indent=2))
