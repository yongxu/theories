"""Choose paid questions using only a letter, a budget and the paid menu.

The expectation concerns the complete *unscaled* instruction on a fixed
reference board. It does not know how much the later act can risk.
"""
from __future__ import annotations

import numpy as np

import choice
import learn

TOL = 1e-10
REOPEN = ("reuse", "blocked", "blind", "copyE")


def value_table(models, actions):
    """Expected gain of each delivery if each of the models is true."""
    return 256 * (2 * models @ actions.T / models.shape[1]
                  - np.mean(actions**2, axis=1)[None, :])


def best_mass(w, utility):
    return np.max(w @ utility, axis=-1)


def after(w, options):
    """Unnormalized masses, result axes (..., possible inquiry, +/-, model)."""
    factors = np.stack([1+options.T, 1-options.T], axis=1)/2
    return w[..., None, None, :] * factors


def bids(w, utility, head, tail, price):
    """Gross incremental value of each first answer, net of optional second buys."""
    left = after(w, head)
    stop = best_mass(left, utility)
    if tail is not None:
        both = best_mass(after(left, tail), utility).sum(axis=-1)
        net = both.max(axis=-1) - price*left.sum(axis=-1)
        stop = np.maximum(stop, net)
    return stop.sum(axis=-1) - best_mass(w, utility)


def candidates(options, half):
    pool = {}
    for k, node in options.items():
        pool.setdefault(learn.pack(node), (k,node))
    models = dict(pool.values())
    actions = dict(models)
    if half:
        for name, c in (("half",512),("oppHalf",-512)):
            actions[name] = (4,0,(options["keep"],c))
    added = len([key for key in models if key not in ("keep","reverse","retire")])
    w = np.asarray([1. if key in ("keep","reverse","retire") else 1./added
                    for key in models])
    return models, actions, w/w.sum()


def evaluate(board, options):
    run = learn.reader(board)
    return np.array([run(t) for t in options.values()])


def review(options, budget, stage, observe, depth=2, half=False, blind=False):
    models, actions, w = candidates(options, half)
    utility = None
    log, reason = [], "limit"
    price = budget.price
    index = 0
    while index < 12:
        fee = int(index%8==0)
        if not budget.can(1 if index==0 else price+fee):
            reason = "budget"
            break
        if fee:
            budget.pay(stage+".menu", 1)
        # A paid strip includes the unlabelled boards up to row 8 or 12.
        board = observe(stage, index)
        now = .8 * evaluate(board, models)
        if utility is None:
            utility = value_table(now, evaluate(board, actions))
        if not budget.can(price):
            reason = "budget"
            break
        future = None
        if depth == 2 and index%2 == 0 and budget.can(2*price):
            future = .8 * evaluate(observe(stage,index+1),models)
        if blind:
            now = now[:,:1]
            if future is not None:
                future = future[:,:1]
        offers = bids(w, utility, now, future, price)
        j = int(np.argmax(offers))
        bid = float(offers[j])
        if bid <= price + TOL:
            log.append([j, round(bid,8), 0])
            reason = "price"
            break
        budget.pay(stage+".read", price)
        y = observe(stage, index, j)
        log.append([j, round(bid,8), y])
        w *= 1 + y*now[:,j]
        w /= w.sum()
        index += 1
    score = np.zeros(len(actions)) if utility is None else w @ utility
    decision = list(actions)[int(np.argmax(score))]
    return (decision, actions[decision], dict(
        steps=log, stop=reason, depth=depth, menu_only=utility is not None and not log,
        weights=dict(zip(models,map(float,w),strict=True)),
        value=dict(zip(actions,map(float,score),strict=True)), pick=decision))


def shorter(letter):
    """Only bounded fragments of the received expression. Neither truth nor axes."""
    return tuple(t for t in learn.unpack(letter)[:-1] if t[0] in (0,4))


def select(letter, contexts, policy, parts):
    if policy == "blind":
        return learn.select(letter, contexts, "blind")
    if policy not in REOPEN or not parts:
        return learn.select(letter, contexts, "seek")
    n, k, dim = contexts.shape
    run = learn.reader(contexts.reshape(n*k,dim))
    old = np.abs(run(learn.unpack(letter)[-1]))
    inner = np.max([np.abs(run(t)) for t in parts],axis=0)
    values = old.reshape(n,k).copy()
    values[1::2] = (inner - old).reshape(n,k)[1::2]
    return np.argmax(values,axis=1)


def part_fit(parts, x, y):
    """Compare literal shorter predictions after refitting one coefficient."""
    run = learn.reader(x)
    best = None
    for i, node in enumerate(parts):
        p = run(node)
        norm = p @ p
        coef = learn.quant((p @ y)/norm) if norm > TOL else 0
        candidate = (4,0,(node,coef))
        loss = float(np.sum((run(candidate)-y)**2))
        if best is None or loss < best[0]:
            best = loss, candidate, dict(index=i, coef=coef, loss=loss)
    return (None,None) if best is None else best[1:]


def investigate(letter, budget, policy, observe):
    opts = choice.hypotheses(letter)
    blind = policy == "blind"
    if policy in ("single","pair","half"):
        action, output, first = review(opts, budget, "diagnose", observe,
                                       2 if policy=="pair" else 1, policy=="half")
    else:
        action, first = choice.review(opts, budget, "diagnose", observe, blind)
        output = opts[action]
    log = dict(diagnose=first)
    w = first["weights"]
    if not any(t[2] for t in first["steps"]) or max(w["keep"],w["reverse"]) >= .95:
        return action, learn.pack(output), log
    p = budget.price
    reopen = policy in REOPEN
    for n in (64,48,32,24):
        fee = n*p+n//8
        if not budget.can(fee+14+int(reopen)+12*p+2):
            continue
        parts = shorter(letter) if reopen else ()
        budget.pay("study",fee)
        picks = select(letter, observe("study",n), policy, parts)
        x,y = observe("study",n,picks)
        budget.pay("search",14+int(reopen))
        refit,new,_,stats = learn.propose(letter,x,y,"seek")
        log.update(study="".join(map(str,picks)), observed="".join("+" if v>0 else "-" for v in y),
                   fit=stats)
        opts.update(refit=refit,new=new)
        if reopen:
            part, info = part_fit(parts,x,y)
            log["short"] = info
            if part is not None and policy!="blocked":
                opts["part"] = part
        decision, chosen, last = review(opts,budget,"confirm",observe,blind=blind)
        log["confirm"] = last
        if any(t[2] for t in last["steps"]):
            action, output = decision, chosen
        break
    return action, learn.pack(output), log
