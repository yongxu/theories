"""Score signed settlements and conditional forecasts without importing the learner."""
import gzip
import json
import math
from pathlib import Path
import statistics
import sys

TAGS = ("full", "plain", "force", "late", "first", "opposite", "H", "arrived",
        "gap", "root", "C", "D")
MODES = ("split", "hold")
N = 1536
S = 1024


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    with gzip.open(path, "rt", encoding="ascii") as f:
        rows = [json.loads(line) for line in f]
    need([r["seed"] for r in rows] == [*range(1301001, 1305097), *range(1307001, 1308537)],
         "wrong identities or order")
    return rows[:4096], rows[4096:]


def record(event, tag):
    return event["paths"][event["actions"][tag][-1]]


def pairrow(z):
    if z is None:
        z = dict(G=None, H=None, report=None, end=[0, 0])
    g, h = z["G"], z["H"]
    paid = z["report"] is not None
    qg, qh = g[0] if g else 0., h[0] if h else 0.
    return dict(G=qg, H=qh, Gearn=g[1] if g else 0, Hearn=h[1] if h else 0,
                Gpost=z["report"] or 0, Hpost=h[1] if paid and h else 0,
                post=int(paid), openG=int(bool(g)), openH=int(bool(h)),
                pair=int(paid and min(qg, qh) > .05),
                next=int(min(z["end"]) >= 16*S), left=z["end"][0], right=z["end"][1])


def metric(rows):
    return {k: (math.fsum(z[k] for z in rows)/len(rows) if k in ("G", "H")
                else sum(z[k] for z in rows)) for k in rows[0]}


def diff(t, u, key):
    changes = [(a[key]-b[key]+c[key]-d[key])/2
               for (a, c), (b, d) in zip(t, u, strict=True)]
    return dict(mean=math.fsum(changes)/len(changes),
                se=statistics.stdev(changes)/math.sqrt(len(changes)),
                won=sum(x > 0 for x in changes), lost=sum(x < 0 for x in changes))


def movement(a, b, key, test):
    def ids(sign):
        return [[r["seed"], m] for r, aa, bb in zip(test, a, b, strict=True)
                for m, x, y in zip(MODES, aa, bb, strict=True) if (x[key]-y[key])*sign > 0]
    return dict(gain=ids(1), loss=ids(-1))


def policy_counts(events, tag):
    chosen = [e["actions"][tag] for e in events]
    return dict(ask=sum(j >= 0 for j, *_ in chosen),
                responsive=sum(a != b for _, a, b, *_ in chosen),
                earlier=sum(k > 0 for *_, k, _ in chosen),
                sites=len(chosen))


def table(test, tag):
    return [[pairrow(record(r[m], tag) if m in r else None) for m in MODES] for r in test]


def summarize(train, test):
    need(len(test) == N, "wrong test size")
    data = {k: table(test, k) for k in TAGS}
    events = [r[m] for r in test if "opened" in r for m in MODES]
    by = {k: {m: metric(list(z)) for m, z in zip(MODES, zip(*t, strict=True), strict=True)}
          for k, t in data.items()}
    counts = {k: policy_counts(events, k) for k in TAGS}
    contrasts = {}
    for i, j in [*(("full", j) for j in TAGS if j != "full"), ("H", "full")]:
        contrasts[i+"-"+j] = {z: diff(data[i], data[j], z)
                              for z in ("G", "H", "Gpost", "Hpost", "pair", "left", "right")}

    def wins(label, metric_name):
        return contrasts[label][metric_name]["mean"] > 0
    first = all(wins("full-"+k, "Gpost") for k in ("C", "D", "root", "plain", "arrived"))
    second = all(wins("full-"+k, "Gpost") for k in ("first", "late", "opposite", "gap"))
    third = wins("H-full", "Hpost") and wins("H-full", "H") and wins("H-full", "pair")
    fourth = wins("full-plain", "Gpost") and wins("full-force", "Gpost")
    y = counts["full"]
    return dict(trained=len(train), enteredTrain=sum("opened" in r for r in train),
                availableTrain=sum(r.get("opened", False) for r in train),
                held=len(test), entered=sum("opened" in r for r in test),
                available=sum(r.get("opened", False) for r in test), counts=counts,
                totals=by, contrasts=contrasts,
                changes={i+"-"+j: movement(data[i], data[j], "pair", test)
                         for i, j in (("full", "C"), ("full", "late"), ("H", "full"))},
                verdict=dict(Q1=first, Q2=second and y["responsive"] > 0,
                             Q3=third, Q4=fourth and 0 < y["ask"] < 2*sum(
                                 r.get("opened", False) for r in test)))


if __name__ == "__main__":
    print(json.dumps(summarize(*read(Path(sys.argv[1]))), indent=2, allow_nan=False))
