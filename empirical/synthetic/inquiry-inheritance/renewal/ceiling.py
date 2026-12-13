"""Retrospective fixed-input return limit. Do not call the decision policies.

Given the three input decks, resample signs under the prescribed law.
Use Fractions for comparisons, including the conversion of each binary64
mean to a rational. This does not formalize the tanh implementation.
"""
from fractions import Fraction as F
from math import floor, ceil
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"room"))
from run import lab, field, np
from assess import S, balances, summarize, path, need

BASE = 3*48 + 2*32 + 32
FIRST = 12 + 2
STUDY = 24 + 3
SEARCH = 14
CONFIRM = 6 + 1
MINIMUM = BASE + 2*(FIRST + STUDY + SEARCH + CONFIRM)
ROUNDING = F(3,S)


def check_cost(t):
    if t["action"] != "new":
        return False
    h = t["inquiry"]
    need(len(h["diagnose"]["steps"]) == 12 and len(h["study"]) >= 24
         and len(h["confirm"]["steps"]) >= 6, "too few reads before a new letter")
    need(sum(-v for k,v in t["bills"] if k not in ("work","income","transmit"))
         >= 512*(FIRST + STUDY + SEARCH + CONFIRM), "missing payment")
    return True


def lower_exp(x):
    # For x >= 0 the first 33 terms give a rational lower bound.
    # Round the argument DOWN to a millionth before inverting.
    need(x >= 0, "exponential bound")
    x = F(floor(x*10**6),10**6)
    s = F(1)
    for k in range(32,0,-1):
        s = 1 + s*x/k
    return s


def limit(v):
    # Returns.replacement. lambda = 1/12, lambda/(1-2*lambda) = 1/10.
    gap = (MINIMUM - ROUNDING)/12 - v/10
    return 1/lower_exp(gap) if gap > 0 else F(1)


def display(q):
    # Upper round for nonnegative bounds.
    return ceil(q*10**8)/10**8


def row(r):
    steps = path(r,"twice","test")
    need([t["stage"] for t in steps] == list("DEF") and
         all(t["stop"] is None for t in steps), "did not complete")
    b = balances(steps)
    proposed = [check_cost(t) for t in steps[:2]]
    need(b["cost"] >= (MINIMUM if all(proposed) else BASE),"cost floor")
    w = lab.Bench(r["seed"])
    origin = field.Field(w)
    need([w.cue,origin.other] == r["gates"] and [w.threshold,origin.cut] == r["cuts"],
         "wrong world")
    vals = []
    for stage,mode in zip("DEF",("split","twice","twice"),strict=True):
        x = origin.inputs(stage,"act",mode)[:,0]
        need(x.shape == (256,40), "settings")
        # The two sign draws are not used to price a perfect prediction.
        _,m = origin.reveal(x,np.zeros((256,2)),mode)
        a = .94*np.tanh(x[:,:16] @ w.axes[0])
        c = .94*np.tanh(x[:,16:32] @ w.axes[1])
        need(np.array_equal(abs(m),abs(a*c)) and np.all(abs(m)<=1), "mean")
        vals.append(sum(F(float(y))**2 for y in m))
    v = sum(vals)
    cap = v+ROUNDING
    need(v <= F(27106,100), "outside the fourPercent bound")
    baseline = path(r,"twice","cover")
    need(all(t["stop"] is None for t in baseline), "baseline")
    return dict(seed=r["seed"], V=round(float(v),8), upper=display(cap),
                below240=cap<BASE, below364=cap<MINIMUM, belowPaid=cap<b["cost"],
                belowOld=cap<balances(baseline)["cost"], cost=b["cost"], earned=b["earned"],
                issued=all(proposed), replaced=b["replaced"], tail=display(limit(v)))


def analyze(rows):
    need(summarize(rows)==json.loads((HERE/"score.json").read_text()),"different ledger")
    need(F(1,2)*F(9,5)**5 < 10 <= F(1,2)*F(9,5)**6, "confirmation floor")
    records = list(map(row,rows))
    costs = [t["cost"] for t in records if t["issued"]]
    return dict(posthoc=True,n=len(records),fixed=BASE,minimum=MINIMUM,
                lowestPaidBoth=min(costs,default=None),
                counts={k:sum(t[k] for t in records) for k in
                        ("below240","below364","belowPaid","belowOld","issued","replaced")},
                extrema={k:[min(t[k] for t in records),max(t[k] for t in records)]
                         for k in ("V","upper","tail")},
                worst=max(records,key=lambda t:t["tail"])["seed"],
                averageUpper=display(sum(F(str(t["tail"])) for t in records)/len(records)),
                records=records)


if __name__=="__main__":
    with gzip.open(HERE/"ledger.jsonl.gz","rt") as src:
        print(json.dumps(analyze(list(map(json.loads,src))),indent=2,allow_nan=False))
