"""Decision code has access only to a wire, an allowance, and paid observations."""
from __future__ import annotations

import numpy as np
import learn

S = 1024


def exposure(t, c):
    mag = np.abs(t)*c//S
    return int(np.sum(mag*(2*S + mag)))


def stake(p, r, cap=True):
    """One common scale for a whole batch. No label or pairing information."""
    t = np.rint(S*p).astype(np.int64)
    if len(t) != 256 or not np.all(np.abs(t) <= S):
        raise ValueError("expected 256 bounded forecasts")
    if cap and r < 0:
        raise ValueError("missing reserve")
    bound = 2*S*r + S - (r%2)
    lo, hi = 0, S+1
    if cap:
        while hi-lo > 1:
            mid = (hi+lo)//2
            if exposure(t, mid) <= bound:
                lo = mid
            else:
                hi = mid
    else:
        lo = S
    a = np.sign(t) * (np.abs(t)*lo//S)
    return a, dict(c=lo, r=int(r), loss=exposure(t, lo),
                   next=exposure(t,lo+1) if lo < S else None)


def worth(predictions, w):
    """predictions[h,j] is h's expected sign at setting j."""
    mean = w @ predictions
    center = predictions - mean[None,:]
    cov = (center.T * w) @ center
    return 256 * np.mean(cov**2, axis=1) / (1-mean**2)


def hypotheses(letter):
    root = learn.unpack(letter)[-1]
    return {"keep":root, "reverse":(4,0,(root,-1024)), "retire":learn.ZERO}


def review(options, budget, stage, observe, blind):
    """Buy at most one label per menu. Return what a later replay needs to audit."""
    unique = {}
    for k,t in options.items():
        unique.setdefault(learn.pack(t), (k,t))
    keys, terms = zip(*unique.values(), strict=True)
    w = np.full(len(terms),1/len(terms))
    log = []
    reason = "limit"
    for i in range(12):
        fee = int(i%8 == 0)
        if not budget.can(budget.price + fee):
            reason = "budget"
            break
        if fee:
            budget.pay(stage+".menu", 1)
        x = observe(stage,i)
        run = learn.reader(x)
        scores = .8*np.array([run(t) for t in terms])
        prices = worth(scores, w)
        j = 0 if blind else int(np.argmax(prices))
        bid = float(prices[j])
        if bid <= budget.price:
            log.append([j,round(bid,8),0])
            reason = "price"
            break
        budget.pay(stage+".read",budget.price)
        y = observe(stage,i,j)
        log.append([j,round(bid,8),y])
        w *= 1+y*scores[:,j]
        w /= np.sum(w)
    return (keys[int(np.argmax(w))],
            dict(steps=log, stop=reason, weights=dict(zip(keys,map(float,w),strict=True))))


def investigate(letter, budget, policy, observe):
    """Each invocation starts with the delivered program, no stored fitted state."""
    opts = hypotheses(letter)
    blind = policy == "blind"
    action, first = review(opts, budget, "diagnose", observe, blind)
    log = dict(diagnose=first)
    w = first["weights"]
    if (not any(triple[2] for triple in first["steps"]) or
            max(w["keep"], w["reverse"]) >= .95 or policy == "keepOnly"):
        return action, learn.pack(opts[action]), log
    p = budget.price
    for n in (64,48,32,24):
        fee = n*p + n//8
        if not budget.can(fee+14+12*p+2):
            continue
        budget.pay("study", fee)
        inputs = observe("study",n)
        picks = learn.select(letter, inputs, "blind" if blind else "seek")
        x,y = observe("study",n,picks)
        budget.pay("search",14)
        refit,new,_,stats = learn.propose(letter,x,y,policy)
        log.update(study="".join(map(str,picks)), observed="".join("+" if v>0 else "-" for v in y),
                   fit=stats)
        opts.update(refit=refit,new=new)
        fresh, last = review(opts, budget, "confirm", observe, blind)
        log["confirm"] = last
        if any(triple[2] for triple in last["steps"]):
            action = fresh
        break
    return action, learn.pack(opts[action]), log
