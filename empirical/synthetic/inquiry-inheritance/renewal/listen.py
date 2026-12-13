"""Evidence for a live word, its opposite and a proposal not yet invented.

The three balances below are evidence ratios, never transferable funds.
All reads are from the paid interface. No true mean, seed or future branch.
"""
from fractions import Fraction
import numpy as np

import learn
import choice

UNIT = 1024
DEN = 5*UNIT
NAMES = ("keep","reverse","new")
LIMIT = 10


def observe_ratio(p):
    return np.rint(np.clip(p,-1,1)*UNIT).astype(np.int64)


def update(cap, ticks, y):
    for i,k in enumerate(ticks):
        if abs(k)>UNIT or y not in (-1,1):
            raise ValueError("invalid stake in a sign")
        cap[i] *= Fraction(DEN + 4*y*int(k),DEN)


def winner(cap):
    j = max(range(3), key=cap.__getitem__)
    return NAMES[j] if cap[j]>=LIMIT else None


def observe_block(terms, boards, blind):
    n, width, d = boards.shape
    run = learn.reader(boards.reshape(-1,d))
    t = [observe_ratio(run(h)).reshape(n,width) for h in terms]
    # Last active term is the new candidate in confirmation.
    picks = np.zeros(n,dtype=int) if blind else np.argmax(abs(t[-1]),axis=1)
    i = np.arange(n)
    old = t[0][i,picks]
    new = t[1][i,picks] if len(terms)==2 else np.zeros(n,dtype=int)
    return picks,np.column_stack([old,-old,new])


def receipt(steps, reason, cap):
    return dict(steps=steps,stop=reason,
                ratios=[[e.numerator,e.denominator] for e in cap])


def examine(cap,terms,budget,get,part,blind):
    steps,stop = [],"limit"
    for i in range(12):
        fee = int(i%8==0)
        if not budget.can(fee+budget.price):
            stop = "budget"
            break
        if fee:
            budget.pay(part+".menu",1)
        picks,ticks = observe_block(terms,get(part,i)[None,:,:],blind)
        j = int(picks[0])
        budget.pay(part+".read",budget.price)
        sign = get(part,i,j)
        update(cap,ticks[0],sign)
        steps.append([j,ticks[0].tolist(),sign])
        if winner(cap):
            stop = "cross"
            break
    return receipt(steps,stop,cap)


def investigate(letter, budget, name, get):
    options = choice.hypotheses(letter)
    old = options["keep"]
    blind = name=="blind"
    cap = [Fraction(1,4),Fraction(1,4),Fraction(1,2)]
    log = {}
    if old == learn.ZERO:
        return "retire",letter,dict(empty=True)
    log["diagnose"] = examine(cap,[old],budget,get,"diagnose",blind)
    if not winner(cap):
        for n in (64,48,32,24):
            if not budget.can(n*budget.price+n//8+14+12*budget.price+2):
                continue
            # Buy in blocks. A read is revealed only once. The paid interface
            # returns the same prefix on an extension, which is checked below.
            slots,seen,quoted = [],[],[]
            log["target"] = n
            for end in range(8,n+1,8):
                budget.pay("study",8*budget.price+1)
                board = get("study",end)[-8:]
                which,ticks = observe_block([old],board,blind)
                slots.extend(map(int,which))
                x,y = get("study",end,np.array(slots))
                if y[:-8].tolist()!=seen:
                    raise ValueError("changed history")
                for t,v in zip(ticks,y[-8:],strict=True):
                    update(cap,t,int(v))
                    quoted.append(int(t[0]))
                    seen.append(int(v))
                if winner(cap):
                    break
            log.update(study="".join(map(str,slots)),quoted=quoted,
                       observed="".join("+" if v==1 else "-" for v in seen),
                       atStudy=receipt([], "cross" if winner(cap) else "limit", cap))
            if not winner(cap):
                budget.pay("search",14)
                _,new,_,info = learn.propose(letter,x,y,name)
                options["new"] = new
                log["fit"] = info
                log["candidate"] = learn.pack(new).decode("ascii")
                log["confirm"] = examine(cap,[old,new],budget,get,"confirm",blind)
            break
    action = winner(cap) or "retire"
    return action,learn.pack(options[action]),log
