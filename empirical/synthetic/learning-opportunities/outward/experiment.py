"""Finite reviews from chosen items only. See PLAN.zh.md for the frozen protocol."""
import math
import random
from typing import NamedTuple

SEEDS = range(6150101, 6150229)
ARMS = ("live", "shuffle", "late", "rotate", "first")
SITES = ("P", "O", "Z")
PHASES = ("start", "middle", "end")
STATUS = ("short", "lost", "empty", "local", "broke", "lost_reply", "arrived")
MEASURED = STATUS[3:]
PAID = STATUS[5:]


class Request(NamedTuple):
    r: int
    outgoing: bool
    incoming: bool
    triple: tuple


class Review(NamedTuple):
    choice: int     # -1 when fewer than three eligible items
    status: str
    bit: int        # -1 when there is no measurement
    received: int   # -1 when no bit was made available before the next decision


def schedule(seed, p, pools):
    rng = random.Random(seed)
    order = list(range(p))
    rng.shuffle(order)
    requests = []
    for r in order:
        outgoing, incoming = rng.randrange(8) > 0, rng.randrange(8) > 0
        triple = ()
        if len(pools[r]) >= 3:
            triple = tuple(random.Random(seed * 1000 + r).sample(pools[r], 3))
        requests.append(Request(r, outgoing, incoming, triple))
    return requests


def ranges(p):
    return range(p // 3), range(p // 3, 2 * p // 3), range(2 * p // 3, p)


def read(site, x, p):
    a, b = x
    if site == "P":
        return (a + b) % 2
    if site == "O":
        return int(a > b)
    if site == "Z":
        return (a + b) % p
    raise ValueError(site)


def review(site, q, p, choice, money, send):
    if choice == -1:
        return Review(-1, "short", -1, -1), money
    if not q.outgoing:
        return Review(choice, "lost", -1, -1), money
    if money == 0:
        return Review(choice, "empty", -1, -1), money
    money -= 1
    # The reviewer measures just the old item and the assigned item.
    bit = int(read(site, q.triple[0], p) != read(site, q.triple[1 + choice], p))
    if not send:
        status = "local"
    elif money == 0:
        status = "broke"
    else:
        money -= 1
        status = "arrived" if q.incoming else "lost_reply"
    return Review(choice, status, bit, -1), money


def differences(triple, features):
    if not triple:
        return ()
    x, y, z = (features[a][b] for a, b in triple)
    return tuple(abs(u - v) for u, v in zip(x, y)), tuple(abs(u - v) for u, v in zip(x, z))


def choose(t, pair, weights):
    if not pair:
        return -1
    if weights is not None:
        left, right = (math.fsum(w * d for w, d in zip(weights, v)) for v in pair)
        if left != right:
            return int(right > left)
    return t % 2


def learn(arm, weights, selected, bit):
    if arm == "first":
        if weights is None and selected[0] != selected[1]:
            return [1, 0] if selected[0] == bit else [0, 1]
        return weights
    if weights is None:
        weights = [0.0] * len(selected)
    return [w + (2 * bit - 1) * d for w, d in zip(weights, selected)]


def trajectory(arm, site, seed, requests, vectors):
    """The chooser uses vectors and past arrivals only. No site name or availability."""
    p = len(requests)
    money = 4 * p // 3
    weights = None
    rows = []
    for stage, times in enumerate(ranges(p)):
        send = stage < 2 and arm != "rotate" and (arm != "first" or weights is None)
        arrived = []
        for t in times:
            j = choose(t, vectors[t], weights)
            result, money = review(site, requests[t], p, j, money, send)
            rows.append(result)
            if result.status == "arrived":
                arrived.append(t)
        if arm == "late":
            continue
        bits = [rows[t].bit for t in arrived]
        if arm == "shuffle":
            random.Random(seed * 1000 + 100 + stage).shuffle(bits)
        for t, bit in zip(arrived, bits):
            rows[t] = rows[t]._replace(received=bit)
            weights = learn(arm, weights, vectors[t][rows[t].choice], bit)
    return rows


def counts(rows):
    stats = dict.fromkeys(STATUS, 0)
    found = 0
    for row in rows:
        stats[row.status] += 1
        found += row.bit == 1
    measured = sum(stats[k] for k in MEASURED)
    eligible = len(rows) - stats["short"]
    return dict(requests=len(rows), eligible=eligible, measured=measured, found=found,
                dispatch=eligible, postage=sum(stats[k] for k in PAID), **stats)


def versus(live, other):
    return dict(changed=sum(a.choice != b.choice for a, b in zip(live, other)),
                gain=sum(a.bit == 1 and b.bit != 1 for a, b in zip(live, other)),
                loss=sum(a.bit != 1 and b.bit == 1 for a, b in zip(live, other)),
                lost_measure=sum(a.bit == -1 and b.bit != -1 for a, b in zip(live, other)),
                lost_found=sum(a.bit == -1 and b.bit == 1 for a, b in zip(live, other)))


def add(totals, key, part):
    target = totals.setdefault(key, dict.fromkeys(part, 0))
    for k, n in part.items():
        target[k] += n


def tally(result, traces, simple):
    """Offline comparison. Only here do we count both sites on the unchosen item."""
    p = len(simple)
    for phase, times in zip(PHASES, ranges(p)):
        window = slice(times.start, times.stop)
        for arm in ARMS:
            for site in SITES:
                rows = traces[arm][site][window]
                add(result[arm][site], phase, counts(rows))
                if arm != "live":
                    add(result["versus"][arm][site], phase,
                        versus(traces["live"][site][window], rows))
        for arm in ("rotate", "late"):
            ceiling = sum(max(sum(d) for d in simple[t]) for t in times
                          if traces[arm]["P"][t].bit != -1)
            add(result["common"][arm], phase, dict(found=int(ceiling)))
            # This is attained when dispatches do not affect reach or cost.


def prepare(features, p):
    if len(features) != p or any(len(row) != p for row in features):
        raise ValueError("expected a p by p feature table")
    table = [[tuple(map(float, v)) for v in row] for row in features]
    width = len(table[0][0])
    if not width or any(len(v) != width or not all(map(math.isfinite, v))
                        for row in table for v in row):
        raise ValueError("expected nonempty equal-width finite vectors")
    return table


def evaluate(features, p=59, heldout=None, *, ledger=None):
    """Evaluate one frozen p by p by d array. Optionally stream a per-seed ledger."""
    if p < 13 or p % 2 == 0 or p >= 1000:
        raise ValueError("expected odd 13 <= p < 1000")
    table = prepare(features, p)
    if heldout is not None and (len(heldout) != p or any(len(row) != p for row in heldout)):
        raise ValueError("expected a p by p mask")
    pools = [[(a, (r - a) % p) for a in range(p)
              if heldout is None or heldout[a][(r - a) % p]] for r in range(p)]
    manual = [[(int(a + b >= p), int(a > b)) for b in range(p)] for a in range(p)]
    result = {arm: {s: {} for s in SITES} for arm in ARMS}
    result["versus"] = {arm: {s: {} for s in SITES} for arm in ARMS if arm != "live"}
    result["common"] = {arm: {} for arm in ("rotate", "late")}
    for seed in SEEDS:
        requests = schedule(seed, p, pools)
        vectors = [differences(q.triple, table) for q in requests]
        simple = [differences(q.triple, manual) for q in requests]
        traces = {}
        for arm in ARMS:
            view = simple if arm == "first" else vectors
            traces[arm] = {s: trajectory(arm, s, seed, requests, view) for s in SITES}
        tally(result, traces, simple)
        if ledger:
            ledger(dict(seed=seed, requests=requests, traces=traces))
    for table in [*(result[a] for a in ARMS), *result["versus"].values(), result["common"]]:
        for series in table.values():
            for phase in PHASES:
                add(series, "all", series[phase])
    return result
