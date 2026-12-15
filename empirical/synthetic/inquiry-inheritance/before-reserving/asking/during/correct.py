"""Preserve the frozen verdict. Separate the first *affected* row from its boundary."""
import json
from pathlib import Path
import sys

from grade_day import MODES, KEYS, read, summary, example

HERE = Path(__file__).resolve().parent


def correct(rows, verdict):
    table, boundary = {}, {}
    for mode in MODES:
        table[mode], boundary[mode] = {}, {}
        for key in KEYS:
            starts = [(r, r[mode]["arms"]["try" if key=="prior" else key]["start"])
                      for r in rows if mode in r]
            boundary[mode][key] = [r["seed"] for r, t in starts if t == r["at"]]
            total = sum(t is not None and t <= r["at"] for r, t in starts)
            if total != verdict["total"][mode][key]["early"]+len(boundary[mode][key]):
                raise ValueError("mismatch on the boundary")
            table[mode][key] = total
    ids = [r["seed"] for r in rows if example(r, {k: summary(r, "local", k) for k in KEYS})
           and r["local"]["arms"]["try"]["start"] > r["at"]]
    opened = [s for s in ids if s in verdict["moves"]["local"]["normal"]["Iopen"]["gain"]]
    passed = dict(verdict["passed"], W1=bool(ids), W4=bool(opened) and
                  all(verdict["differences"]["local"]["normal"][k]["mean"] > 0
                      for k in ("I", "strict")))
    return dict(early=table, boundary=boundary, examples=ids, reopened=opened, passed=passed)


def replay(rows):
    import workday
    keep = {0, len(rows)-1, *range(0, len(rows), 127)}
    for j, r in enumerate(rows):
        if any(summary(r, m, a)["strict"] for m in MODES for a in KEYS):
            keep.add(j)
    prior = workday.grade_trial.read(HERE.parent/"trials.jsonl.gz")[1]
    for j in sorted(keep):
        fresh = workday.one(prior[j])
        if json.dumps(fresh) != json.dumps(rows[j]):
            raise ValueError(("end to end", rows[j]["seed"]))
    return [rows[j]["seed"] for j in sorted(keep)]


if __name__ == "__main__":
    rows = read(HERE/"day.jsonl.gz")
    out = correct(rows, json.loads((HERE/"verdict.json").read_text()))
    if "--replay" in sys.argv:
        out["matched"] = replay(rows)
    print(json.dumps(out, separators=(",", ":")))
