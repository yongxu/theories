"""A successor receiving two predictions per input from one letter.

It earns its observations. There is no project ID, intervention time,
environment, criterion, true mean or label in this interface.
"""
from listener import heard, work, S
from size import allowance

LIVE = ("probe", "quiet", "token", "tiltH", "tiltOld", "same", "back", "wrong")


def listen(method, funds, read, settle):
    if method not in LIVE:
        raise ValueError("method")
    budget = allowance(funds)
    w = {"tiltH": .51, "tiltOld": .49, "same": 1., "back": 0.}.get(method, .5)
    before, seen, tried, first = w, 0, 0, None
    for j in range(256):
        new, other = read(j)
        ask = round(w*new+(1-w)*other)
        nudged = not ask and new != other and method in ("probe", "token", "wrong")
        if nudged:
            ask = 1 if new > other else -1
        a = work.decide(ask, budget)
        income = settle(j, a)
        budget += income
        if budget < 0:
            raise ValueError("unfunded")
        if not a or new == other:
            continue
        seen += 1
        tried += int(nudged)
        if method in ("token", "same", "back"):
            continue
        # At most one old sign is decoded after a nonzero position settles.
        y = heard(a, income)
        if method == "wrong":
            y = -y
        left = w*(1+.8*y*(new/S))
        right = (1-w)*(1+.8*y*(other/S))
        if first is None:
            first = [j+1, new, other, a, income, w, left/(left+right)]
        w = left/(left+right)
    return dict(prior=before, weight=w, exposed=seen, probes=tried, first=first)
