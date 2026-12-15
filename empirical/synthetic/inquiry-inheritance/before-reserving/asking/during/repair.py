"""Keep the previous verdict. Test the reader's actual handoff and a separate cold start."""
import gzip
import json
from pathlib import Path
import sys

import numpy as np

from revision import worlds, Project, close, pair, record, need
from listening_again import Memory, ask, allowance, work, heard, S
from score_revision import read, SITES

HERE = Path(__file__).resolve().parent
LABELS = ("probe","fit","fit95","reader","reader1","cheap","retract")
NEW = ("reader","reader1")


def policy(tag, name, cash, features, put):
    mem = Memory()
    room = allowance(cash)
    first = [None,None]
    for i in range(256):
        a,b = features(i)
        method = "probe" if tag=="resume" and i<134 else name
        want = ask(method,mem,a,b)
        group = int(a*b<0)
        if tag=="contact" and method in NEW and not group and a and not want:
            want = 1 if a>0 else -1
        actual = work.decide(want,room)
        income = put(i,actual)
        room += income
        need(room>=0,"unfunded")
        if actual:
            if first[group] is None:
                first[group] = i+1
            mem.add(a,b,heard(actual,income))
    return first


def evaluate(tag,method,cash,pred,y,m):
    amounts, payments = [], []
    def current(i):
        need(len(amounts)==i,"preview")
        return pred[i]
    def post(i,a):
        need(len(amounts)==i,"post")
        amounts.append(a)
        payments.append((2048*int(y[i])-a)*a)
        return payments[-1]
    first = policy(tag,method,cash,current,post)
    acts = np.array(amounts,dtype=np.int64)
    info = record(acts,y,m,cash,first=first,
                  second=float(np.mean(2*m[128:]*(acts[128:]/S)-(acts[128:]/S)**2)))
    return info, (amounts[:134],payments[:134])


def check(z,old):
    need(all(z[k]==old[k] for k in ("room","earned","quality","trace","second","last")),
         "incorrect handoff")


def one(r):
    result = dict(seed=r["seed"])
    if "AA" not in r:
        return result
    p = Project(r["seed"])
    try:
        x,conditions = worlds(p,r["axis"],r["cut"])
        _, vec = pair(r["sent"].encode("ascii"),x)
    finally:
        close(p)
    pred = list(zip(*(np.rint(v*S).astype(int).tolist() for v in vec),strict=True))
    funds = min(r["cash"])-81*512
    for site in SITES:
        def test(tag,k):
            return evaluate(tag,k,funds,pred,*conditions[site])
        actual = {}
        result[site] = actual
        for key in LABELS:
            z, trail = test("resume",key)
            if key=="probe":
                check(z,r[site]["probe"])
                reference = trail
            if key=="fit":
                check(z,r[site]["clock"])
            need(trail==reference,"prefix changed")
            actual["resume/"+key]=z
        for key in NEW:
            prior,_ = test("blank",key)
            check(prior,r[site][key])
            need(prior["first"][0] is None,"saw common advice in original cold start")
            actual["blank/"+key]=prior
            actual["contact/"+key]=test("contact",key)[0]
    return result


def save(source,dest):
    rows = read(source)
    with dest.open("xb") as stream,gzip.GzipFile(fileobj=stream,mode="wb",filename="",
                                                  mtime=0,compresslevel=6) as output:
        for r in rows:
            output.write((json.dumps(one(r),allow_nan=False,separators=(",",":"))+"\n").encode())


if __name__=="__main__":
    save(*map(Path,sys.argv[1:]))
