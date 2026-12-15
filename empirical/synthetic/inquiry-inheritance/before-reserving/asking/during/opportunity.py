"""What is reachable before the next row? No sign is available when sizing it."""
from math import isqrt

from listening_again import Memory, ask, heard, work, S
from size import allowance

FEE = 81*512
READY = FEE+263
FULL = S*S
LIMIT = 8*3*FULL


def floor_for(start, charge):
    # Both the tie at half a tick and the parity of the future bill matter.
    k = charge-start
    return allowance(start)+2*S*k-S+k%2


def best(a):
    return FULL-(S-abs(a))**2


def ceiling(money, n):
    """Choose the largest legal magnitude each time on a favourable path.

    2*S*a-a² is nondecreasing on [0,S], and the cap never drops on
    such a path. At or above LIMIT the rest of the sum is explicit.
    """
    while money<LIMIT and n:
        m = work.decide(S,money)
        if not m:
            return money
        money += best(m)
        n -= 1
    return money+n*FULL


def smallest(money, n, due):
    """Least magnitude leaving any favourable suffix, including this row."""
    if n<1:
        raise ValueError("no row")
    slack = money+n*FULL-due
    if slack<0:
        return None
    if money>=LIMIT:
        return max(0,S-isqrt(slack))
    upper = work.decide(S,money)
    if ceiling(money+best(upper),n-1)<due:
        return None
    lo = -1
    while upper-lo>1:
        m = (lo+upper)//2
        if ceiling(money+best(m),n-1)>=due:
            upper = m
        else:
            lo = m
    return upper


def day(room, current, post, rule="reader", target=None):
    """Resume after the same 134 rows, then run with or without a named goal."""
    hist, money, events = Memory(), allowance(room), []
    threshold = floor_for(room,target) if target is not None else None
    for i in range(256):
        x,z = current(i)
        a = work.decide(ask("probe" if i<134 else rule,hist,x,z),money)
        if a and i>=134 and threshold is not None:
            m = smallest(money,256-i,threshold)
            if m is not None and abs(a)<m:
                candidate = m if a>0 else -m
                events.append([i+1,money,a,candidate])
                a = candidate
        if work.decide(a,money)!=a:
            raise ValueError("liability limit")
        result = post(i,a)
        money += result
        if money < 0:
            raise ValueError("overspent")
        if a:
            hist.add(x,z,heard(a,result))
    return events
