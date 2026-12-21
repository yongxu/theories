"""Local decisions only. Use the same unobserved deliveries for every policy."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from opportunities import require
from outward.experiment import PAID, counts, ranges, review, schedule
from test_eighth import cases, replay as manual, reserve, scarce

POOLS = [[(a, (r-a) % 23) for a in range(23)] for r in range(23)]
SEEDS = range(6210001, 6210129)


def play(requests, site, policy, mode="actual"):
    """The two calls may see only their own inputs. The receipt is delayed to the stage boundary."""
    require(mode in ("actual", "blank", "reverse") and len(requests) == 23, "protocol")
    money, inbox, trace = 30, (), []
    for stage, times in enumerate(ranges(23)):
        arrived = []
        for t in times:
            q = requests[t]
            j, ask = policy.choose(t, q.triple, inbox) if q.triple else (-1, False)
            require(j in ((0, 1) if q.triple else (-1,)) and type(ask) is bool, "action", t)
            # Settle the measurement before exposing its balance. Only charge it once.
            row, left = review(site, q, 23, j, money, False)
            if row.bit >= 0 and ask and stage < 2:
                agree = policy.pay(t, left)
                require(type(agree) is bool, "payment", t)
                if agree:
                    row, left = review(site, q, 23, j, money, True)
            money = left
            if row.status == "arrived":
                arrived.append(t)
            trace.append(row)
        if mode != "blank":
            bits = [trace[t].bit for t in arrived]
            if mode == "reverse":
                bits.reverse()
            for t, bit in zip(arrived, bits, strict=True):
                trace[t] = trace[t]._replace(received=bit)
                old, a, b = requests[t].triple
                inbox += ((t, old, (a, b)[trace[t].choice], bit),)
    stats = counts(trace)
    require(money == 30 - stats["measured"] - stats["postage"] >= 0, "balance")
    return trace


def difference(current, ref):
    out = Counter()
    for a, b in zip(current, ref, strict=True):
        out["switch"] += a.choice != b.choice
        out["gain"] += a.bit == 1 and b.bit != 1
        out["loss"] += a.bit != 1 and b.bit == 1
        out["restored"] += a.bit != -1 and b.bit == -1
        out["missed"] += a.bit == -1 and b.bit != -1
        out["fee_change"] += (a.status in PAID) != (b.status in PAID)
    return out
