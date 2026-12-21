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
        if min(a.bit, b.bit) >= 0:
            out[f"{b.bit}_to_{a.bit}"] += 1
        out["gain"] += a.bit == 1 and b.bit != 1
        out["loss"] += a.bit != 1 and b.bit == 1
        out["restored"] += a.bit != -1 and b.bit == -1
        out["missed"] += a.bit == -1 and b.bit != -1
        out["fee_change"] += (a.status in PAID) != (b.status in PAID)
    return out


def logs(requests, site):
    import first_draft, first, second_draft, second
    from outward.experiment import differences, trajectory
    from test_eighth import MANUAL

    observed = {}
    for policy in (first_draft, first, second_draft, second):
        for mode in ("actual", "blank", "reverse"):
            name = policy.__name__ + ("" if mode == "actual" else "/" + mode)
            observed[name] = play(requests, site, policy, mode)
    vectors = [differences(q.triple, MANUAL) for q in requests]
    observed["rotate"] = trajectory("rotate", site, 0, requests, vectors)
    observed["cap"] = manual(site, requests, lambda t, money, paid: paid < 7)[0]
    observed["reserve"] = manual(site, requests, reserve)[0]
    return observed


def totals(batch):
    output = {}
    for site in "PO":
        account = defaultdict(Counter)
        for requests in batch:
            runs = logs(requests, site)
            for label, trace in runs.items():
                row = counts(trace)
                account[label].update({k: row[k] for k in ("measured", "found", "postage", "empty", "arrived")})
                parent = label.split('/')[0]
                if '/' in label:
                    account[parent + "-" + label.split('/')[1]].update(difference(runs[parent], trace))
            for label, parent in (("first", "first_draft"), ("second_draft", "first"),
                                  ("second", "second_draft"), ("second", "first"),
                                  ("first", "reserve"), ("first", "rotate")):
                account[label + "-" + parent].update(difference(runs[label], runs[parent]))
        output[site] = account
    return output


def report():
    batch = [schedule(seed, 23, POOLS) for seed in SEEDS]
    return {"new": totals(batch), **{name: totals([qs]) for name, qs in cases()},
            "one": totals([scarce(i) for i in range(8)]),
            "none": totals([scarce(None)])}


if __name__ == "__main__":
    import json
    print(json.dumps(report(), indent=2))
