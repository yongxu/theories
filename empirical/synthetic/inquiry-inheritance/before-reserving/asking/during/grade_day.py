"""Frozen endpoints. Does not import the learner, environment or simulator."""
import gzip
import json
import math
from pathlib import Path
import statistics
import sys

N = 1536
S = 1024
MODES = ("local", "steady", "global")
ARMS = ("try", "quiet", "keep", "global", "past", "shuffled", "clock", "masked", "normal")
KEYS = (*ARMS, "prior")


def read(path):
    with gzip.open(path, "rt", encoding="ascii") as f:
        rows = [json.loads(line) for line in f]
    if [z["seed"] for z in rows] != list(range(1307001, 1308537)):
        raise ValueError("missing starting points")
    for r in rows:
        if ("start" in r) != ("closed" in r or "local" in r):
            raise ValueError("missing history")
        if "local" in r:
            for m in MODES:
                if tuple(r[m]["arms"]) != ARMS:
                    raise ValueError("wrong policies")
    return rows


def summary(row, mode, key):
    rec = row.get(mode)
    h = rec["arms"]["try" if key == "prior" else key] if rec else None
    i = (rec["prior"] if key == "prior" else h["I"]) if h else None
    if h:
        mailed = h["posted"] is not None
        cash = min(h["end"])-int(mailed)*16*S
    else:
        end, letter = row.get("closed", ([0, 0], None))
        mailed, cash = letter is not None, min(end)
    if bool(i) != (cash >= 48*S):
        raise ValueError("inconsistent I opening")
    started = bool(h and h["start"] is not None)
    paid = bool(h and h["search"] is not None)
    used = bool(h and h["used"] == "gate" and key != "prior")
    axis = bool(used and h["gate"][0] == row["axis"])
    strict = bool(i and rec["oldSplit"] == 0 and i["split"] and
                  i["action"] in ("keep", "reverse") and i["quality"] > rec["ceiling"]+.05)
    return dict(H=h["quality"] if h else 0., last=h["last"] if h else 0.,
                I=i["quality"] if i else 0., start=int(started), paid=int(paid),
                changed=int(used and h["changed"]), axis=int(axis), Hopen=int(bool(h)),
                early=int(started and h["start"] < row["at"]), post=int(mailed),
                Iopen=int(bool(i)), strict=int(strict), Igood=int(bool(i and i["quality"] > .05)),
                Hearn=round(h["num"]/(2*S)) if h else 0, cash=cash, left=min(i["end"]) if i else cash)


def example(row, table):
    z = table["try"]
    if not (z["axis"] and z["changed"] and z["strict"] and z["last"] > .05):
        return False
    h = row["local"]["arms"]["try"]
    return (h["start"] >= row["at"] and h["accept"] <= 192 and h["posted"] == row["earned"]
            and all(not table[k]["strict"] and z["I"] > table[k]["I"]+.05
                    for k in ("prior", "shuffled")))


def mean(v):
    return math.fsum(v)/len(v)


def delta(v):
    return dict(mean=mean(v), se=statistics.stdev(v)/math.sqrt(len(v)),
                gain=sum(x > 0 for x in v), loss=sum(x < 0 for x in v))


def grade(rows):
    total, diffs, moves, tables = {}, {}, {}, {}
    for mode in MODES:
        cells = [{a: summary(r, mode, a) for a in KEYS} for r in rows]
        tables[mode] = cells
        total[mode], diffs[mode], moves[mode] = {}, {}, {}
        for a in KEYS:
            total[mode][a] = {k: (mean([c[a][k] for c in cells]) if k in ("H", "I", "last")
                                   else sum(c[a][k] for c in cells)) for k in cells[0][a]}
            if a == "try":
                continue
            diffs[mode][a] = {k: delta([c["try"][k]-c[a][k] for c in cells])
                              for k in ("H", "I", "strict", "Iopen", "cash", "left", "post")}
            change = [(r["seed"], c) for r, c in zip(rows, cells, strict=True)]
            moves[mode][a] = {k: {name: [s for s, c in change if
                                          d*(c["try"][k]-c[a][k]) > 0]
                                  for name, d in (("gain", 1), ("loss", -1))}
                              for k in ("strict", "Iopen")}

    clock = {k: delta([mean([tables[m][j]["try"][k]-tables[m][j]["clock"][k]
                             for m in MODES]) for j in range(N)]) for k in ("H", "I")}
    ids = [r["seed"] for r, c in zip(rows, tables["local"], strict=True) if example(r, c)]
    reopened = [s for s in ids if s in moves["local"]["normal"]["Iopen"]["gain"]]

    def beats(alt, key):
        return diffs["local"][alt][key]["mean"] > 0

    passed = dict(W1=bool(ids),
                  W2=all(beats(a, k) for a in ("keep", "quiet", "global", "past", "shuffled",
                                                "masked", "prior") for k in ("I", "strict")),
                  W3=beats("clock", "I") and all(d["mean"] > 0 for d in clock.values()),
                  W4=bool(reopened) and beats("normal", "I") and beats("normal", "strict"))
    return dict(n=N, passed=passed, examples=ids, reopened=reopened, total=total,
                clock=clock, differences=diffs, moves=moves)


if __name__ == "__main__":
    print(json.dumps(grade(read(Path(sys.argv[1]))), allow_nan=False, separators=(",", ":")))
