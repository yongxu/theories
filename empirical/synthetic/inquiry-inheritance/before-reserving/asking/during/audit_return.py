"""Independent post-G recheck. No policy, simulator, extension or grader imports.

Uses the shared input source, scalar wire decoder and the independent
live-day checker. The separate regeneration sample uses the actual pipeline.
"""
from collections import Counter
from fractions import Fraction as Q
import gzip
import hashlib
import json
import math
from pathlib import Path
import sys
import numpy as np

from audit_day import audit_h, settings, heir, require, output, choose, check_close, S, MODES
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audit_trial import extract

KEYS = ["probe","quiet","token","tiltH","tiltOld","same","back","wrong"]
ENDS = ("stay","restore")
GROUPS = ("fixed","selective","copy","copySize")


def ledgers():
    with gzip.open(HERE/"returning.jsonl.gz", "rt", encoding="ascii") as f:
        for seed, line in zip(range(1311001,1313049), f, strict=True):
            r = json.loads(line)
            require(r["seed"]==seed, "missing identity")
            yield r


def amount_limit(room):
    return 2048*room+1024-(room&1)


def cost(a):
    return int(np.sum((abs(a)+2048)*abs(a)))


def check_stored(z, room, a, y, m):
    require(z["room"]==room and max(abs(a)) <= 1024, "invalid amount")
    require(z["trace"]==hashlib.sha256(a.astype("<i2").tobytes()).hexdigest()[:32],
            "different acts")
    income = round(Q(int(np.sum(2*S*a*y)-np.dot(a,a)), 2048))
    require(z["earned"]==income and room+income >= 0, "settlement")
    q = m*m-(m-a/S)**2
    check_close(z["quality"], math.fsum(q)/256)
    check_close(z["last"], math.fsum(q[-64:])/64)


def scale(raw, room, selective):
    whole = np.rint(raw*S).astype(np.int64)
    b = amount_limit(room)
    if cost(whole)<=b:
        return whole
    if not selective:
        def shrink(c):
            return np.sign(whole)*(abs(whole)*c//1024)
        lo, hi = 0, S
        while hi-lo > 1:
            c = (lo+hi)//2
            if cost(shrink(c)) > b:
                hi = c
            else:
                lo = c
        require(cost(shrink(lo))<=b<cost(shrink(hi)), "maximality")
        return shrink(lo)
    # On the active set D, sum((1+|f|)^2)/(1+t)^2 - |D| = b/S².
    # Determine D from the sorted predictions, not by the original bisection.
    mag = abs(raw)
    order = np.sort(mag)[::-1]
    prices = np.sqrt(np.cumsum((1+order)**2)/(np.arange(1,257)+b/S**2))-1
    t = max(0., float(np.max(prices)))
    real = np.maximum(0., mag-t)*S/(1+t)
    require(abs(np.sum(real*(2048+real))-b)<.0001, "slack continuous rule")
    a = np.sign(whole)*np.floor(real).astype(np.int64)
    require(cost(a)<=b, "overspent")
    return a


def forecast(w, x):
    return np.asarray(list(map(heir.compile_word(w), x.tolist())))


def batch(rec, data, code, stats):
    _, (x, y, _, _), (inputs, signs, m, old) = data
    require(rec["oldSplit"]==int(np.count_nonzero(old[::2]-old[1::2])), "pairs")
    check_close(rec["ceiling"], math.fsum((m[::2]+m[1::2])**2)/512)
    if min(rec["cash"]) < 40*S:
        require(not any(rec["settled"].values()), "I too costly")
        return
    f = forecast(code, inputs)
    decision = choose(x, y, forecast(code,x))
    for k in GROUPS:
        paid = k in ("fixed","selective")
        room = min(rec["cash"])-(48 if paid else 40)*S
        z = rec["settled"][k]
        if room < 0:
            require(z is None, "review too costly")
            continue
        act = decision if paid else "keep"
        require(z["action"]==("retire" if act=="zero" else act), "review")
        raw = f*{"keep":1,"reverse":-1,"zero":0}[act]
        a = scale(raw, room, k in ("selective","copySize"))
        check_stored(z,room,a,signs,m)
        require(z["split"]==int(np.count_nonzero(a[::2]-a[1::2])), "split count")
        stats["fixed"] += 1


def streams(r, data):
    rec = r["local"]
    roots, shape = extract(rec["sent"])
    older = next((w for w, attr in zip(roots[1:],shape[1:],strict=True) if attr[1]), roots[0])
    require(rec["otherIsG"]==(older == r["word"].encode("ascii")), "wrong quotation")
    x = data["local"][2][0]
    order = np.random.default_rng([r["seed"],20261215,119,0]).permutation(len(x))
    left, right = (forecast(w, x[order]) for w in (roots[0],older))
    require(rec["opposites"]==bool(np.all(abs(left)==abs(right))), "opposite outputs")
    f, g = [np.rint(v*S).astype(int).tolist() for v in (left,right)]
    return f, g, [(z[1][order],z[2][order]) for z in (data["local"][2], data["steady"][2])]


def sequence(key, f, g, y, m, room, record=None, divisor=8):
    """Match the archived trace. Extra rules take exactly the same observations."""
    budget = amount_limit(room)
    w = {"tiltH":.51, "tiltOld":.49, "back":0., "same":1.}.get(key,.5)
    tape, count, shots, first = [], 0, 0, None
    for j, (l, r, sign) in enumerate(zip(f,g,y.tolist(),strict=True),1):
        if key=="agree":
            asked = l if l==r else 0
        elif key=="mean":
            asked = round((l+r)/2)
        else:
            asked = round(w*l+(1-w)*r)
        nudge = l!=r and not asked and key in ("probe","token","wrong","other")
        if nudge:
            asked = (1 if l>r else -1)*(-1 if key=="other" else 1)
        n = min(abs(asked), int(math.sqrt(1024**2+budget//divisor))-1024)
        require(0<=n<=S and n*(2048+n)*divisor <= budget
                and (n==abs(asked) or (n+1)*(2049+n)*divisor > budget), "risk")
        a = -n if asked<0 else n
        change = a*(2048*sign-a)
        budget += change
        prior = w
        if a and l!=r:
            count += 1
            shots += int(nudge)
            if key not in ("token", "same", "back", "agree", "mean"):
                read = sign if key!="wrong" else -sign
                one = w*(1+read*.8*(l/S))
                two = (1-w)*(1+read*.8*(r/S))
                w = one/(one+two)
                if first is None:
                    first = [j,l,r,a,change,prior,w]
        tape.append((a,change,budget,w))
    acts = np.asarray([v[0] for v in tape], dtype=np.int64)
    if record is not None:
        check_stored(record,room,acts,y,m)
        require((w,first,count,shots)==tuple(record[k] for k in ("weight","first","exposed","probes")),
                "choice")
    return tape


def site(r,mode,data,stats):
    h = r[mode]["h"]
    case = dict(r, earned=r["G"])
    case[mode] = {"arms":{"try":dict(h, posted=r[mode]["mail"])}}
    money, instruction, _ = audit_h(case, mode, "try", stats, data[0])
    expected = [v-16384*int(min(money)>=16384) for v in money]
    require(r[mode]["cash"]==expected, "I start")
    sent = r[mode]["sent"].encode("ascii")
    x, _, _, f = data[2]
    after = f*instruction if isinstance(instruction,int) else output(instruction,x,f)
    if sent != r["word"].encode("ascii"):
        require(np.max(abs(forecast(sent,x)-after))<1e-10,"different offer")
    else:
        require(np.array_equal(f,after), "unchanged offer")
    batch(r[mode],data,sent,stats)


def compare_streams(r,data,stats):
    rec = r["local"]
    cash = min(rec["cash"])
    if cash < 40*S:
        require("copyOnly" not in rec and "stay" not in rec, "unfunded I")
        return
    sent = rec["sent"].encode("ascii")
    trial = data["steady"]
    m = trial[-1][2]
    if cash < 81*512:
        require("stay" not in rec, "unfunded feedback")
        f = forecast(sent, trial[-1][0])
        check_stored(rec["copyOnly"], cash-40*S, scale(f,cash-40*S,False), trial[-1][1], m)
        stats["copyOnly"]+=1
        return
    for k,source in (("copy","copy"),("review","fixed")):
        require(rec["stay"][k]==rec["settled"][source], "baseline")
        cost_here = 40 if k=="copy" else 48
        room = cash-cost_here*S
        z = rec["restore"][k]
        if room < 0:
            require(z is None, "unpaid")
            continue
        act = "keep" if k=="copy" else choose(trial[1][0],trial[1][1],forecast(sent,trial[1][0]))
        require(z["action"]==("retire" if act=="zero" else act), "I read")
        raw = forecast(sent,trial[2][0])*{"keep":1,"reverse":-1,"zero":0}[act]
        check_stored(z,room,scale(raw,room,False),trial[2][1],m)
    f,g,pairs = streams(r,data)
    u = sum(max(0,4*abs(Q(float(v)))-3)**2 for v in pairs[0][1])/28
    bound = Q(amount_limit(cash-40*S)*3,4*S*S)
    require(Q(rec["upper"])==(u+bound)/256,"upper")
    stats["bounded"]+=1
    for end,(y,m) in zip(ENDS,pairs,strict=True):
        for name in KEYS:
            sequence(name,f,g,y,m,cash-81*512,rec[end][name])
            stats["live"]+=1


def run():
    stats = Counter()
    for r in ledgers():
        stats["origins"]+=1
        if "start" not in r:
            require(len(r)==1,"G")
            continue
        stats["g"] += 1
        if min(r["start"]) < 81*512:
            sent = min(r["start"]) >= 16384
            require(r["closed"]==[[v-int(sent)*16384 for v in r["start"]],r["G"] if sent else None],
                    "closure")
            continue
        try:
            data = dict(settings(r))
            for mode in MODES:
                site(r,mode,data[mode],stats)
            compare_streams(r,data,stats)
        except Exception as exc:
            raise RuntimeError(r["seed"]) from exc
    return stats


if __name__=="__main__":
    print(json.dumps(run()))
