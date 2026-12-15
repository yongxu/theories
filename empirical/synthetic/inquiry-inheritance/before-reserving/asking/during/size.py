"""Use only the predictions and the spendable loss limit. No site, labels, or audit."""
import numpy as np

S = 1024


def allowance(room):
    if room < 0:
        raise ValueError("no mandate")
    return 2048*room + S - room%2


def risk(a):
    w = np.abs(np.asarray(a, dtype=np.int64))
    return int(np.sum(w*(2*S+w)))


def price(f, limit):
    """Continuous maximizer of predicted quality at this price of worst loss."""
    magnitude = np.abs(f)
    def loss(t):
        n = np.maximum(0., magnitude-t)*(S/(1.+t))
        return float(np.sum(n*(2*S+n)))
    if loss(0.) <= limit:
        return 0.
    lo, hi = 0., 1.
    for _ in range(48):
        t = (lo+hi)/2
        if loss(t) <= limit:
            hi = t
        else:
            lo = t
    return hi


def selective(f, room):
    bound = allowance(room)
    full = np.rint(S*f).astype(np.int64)
    if risk(full) <= bound:
        return full, 0.
    t = price(f, bound)
    ticks = np.maximum(0., abs(f)-t)*(S/(1.+t))
    a = (np.sign(f)*ticks).astype(np.int64)
    if risk(a) > bound:
        raise ValueError("quantized exposure too high")
    return a, t
