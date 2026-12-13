"""Only prefix feedback is available to the decision. All units are integers."""

from math import isqrt

S = 1024
DUE = 96*512
MAX_JOBS = 128
FEES = {"live":49,"late":49,"close":48,"rest":0,"older":49,"price":80,"shift":49}


def stop(arm, balance, target, empty, last, history):
    if arm=="rest":
        return "rest"
    if empty:
        return "empty"
    if min(balance)>=target:
        return "target"
    if len(history)>=MAX_JOBS:
        return "time"
    if min(balance)<DUE+512*FEES[arm]:
        return "cost"
    if (sum(t["income"] for t in history[-4:]) if history else last)<=0:
        return "return"
    return None


def decide(t, room):
    """Largest magnitude inside one eighth of still affordable loss."""
    if room<0 or abs(t)>S:
        raise ValueError("infeasible forecast")
    m = min(abs(t),isqrt(S*S+room//8)-S)
    return m if t>=0 else -m


def actions(ticks, room, settled=None):
    """settled(index, chosen) returns the already earned numerator only.
    Without in-job feedback count the worst possible result until close.
    """
    values = []
    for i,t in enumerate(ticks):
        a = decide(int(t),room)
        values.append(a)
        loss = abs(a)*(2*S+abs(a))
        if settled is None:
            room -= loss
        else:
            change = settled(i,a)
            if change < -loss or change > loss:
                raise ValueError("wrong feedback")
            room += change
    return values
