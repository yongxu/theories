"""Change only the remainder after a fixed, already paid prefix."""
from fractions import Fraction
import json
import math
import numpy as np

from listening_again import continue_with
from audit_return import sequence, ledgers, settings, streams, require

METHODS = ("probe","fit","fit95","retract","reader","reader1","cheap")
N = 134


def tail(funds, pair, kind, pred):
    f,g = pred
    y,m = pair
    seen, tape = [], []
    def offer(j):
        require(len(seen)==len(tape)==j, "preview")
        seen.append((f[j],g[j]))
        return seen[-1]
    def book(j,a):
        require(j==len(tape), "duplicate")
        post = a*(2048*int(y[j])-a)
        tape.append((a,post))
        return post
    c,d,w,left = continue_with(kind,funds,offer,book,N)
    a = np.array([a for a,_ in tape[N:]])/1024
    total = round(Fraction(sum(v for _,v in tape),2048))
    require(funds+total>=0,"infeasible")
    return dict(count=sum(a!=0 for a,_ in tape[:N]),C=c/2048**2,D=d/2048**2,
                current=w,allowance=left,
                remaining=math.fsum(2*a*m[N:]-a*a)/len(a),
                earned=total,tailSum=sum(v for _,v in tape[N:])),tape


def run():
    result = {}
    for r in ledgers():
        if r["seed"] not in (1311299,1312969,1311781):
            continue
        s = r["local"]
        f,g,pairs = streams(r,dict(settings(r)))
        for name,xy in zip(("stay","restore"),pairs,strict=True):
            ref = s[name]["probe"]
            orig = sequence("probe",f,g,*xy,ref["room"],ref)
            record = {}
            result[str(r["seed"])+"/"+name] = record
            for kind in METHODS:
                z,tape = tail(ref["room"],xy,kind,(f,g))
                record[kind] = z
                end = 256 if kind=="probe" else N
                require(tape[:end]==[(a,v) for a,v,_,_ in orig[:end]],"changed history")
    return result


if __name__=="__main__":
    print(json.dumps(run(),allow_nan=False,separators=(",",":")))
