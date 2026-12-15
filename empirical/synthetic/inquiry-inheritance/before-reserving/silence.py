"""Retrospective: lost reports, short histories, paired changes. No new starts."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
from statistics import stdev

from score import book, group, SITES, S, gpass, load, need, first
import measure

HERE = Path(__file__).resolve().parent


def sign(x):
    return "zero" if x == 0 else "positive" if x > 0 else "negative"


def failures(records):
    tally = {k: Counter() for k in ("both", "lost", "neither", "gained")}
    ids = []
    for r, site, path, obs in records:
        before, after = [obs[k]["receipt"] for k in ("post", "read")]
        case = ("both" if after is not None else "lost") if before is not None else (
            "neither" if after is None else "gained")
        stats = tally[case]
        stats["n"] += 1
        if case == "lost":
            ids.append(r["seed"])
        g, h = path["tails"], obs["read"]["tails"]
        stats[f"{site}/{group(r)}"] += 1
        if g:
            earned = dict(g[0]["bills"])["income"]
            stats["G/"+sign(earned)] += 1
            stats["G/quality/"+sign(first.q(g, 0))] += 1
            stats["G/incomeSum"] += earned
            if site == 0:
                stats["G/pass"] += gpass(path)
        else:
            stats["G/missing"] += 1
        if h:
            stats["H/net/"+sign(h[0]["end"][0]-h[0]["start"][0])] += 1
            stats["H/work/"+sign(dict(h[0]["bills"])["income"])] += 1
            if site == 0:
                stats["H/pass"] += gpass(obs["read"])
        else:
            stats["H/missing"] += 1
    return dict(tally=tally, lost=ids)


def prefix(train, ext):
    alt = []
    diffs, live = [], []
    for i, (row, ex) in enumerate(zip(train, ext, strict=True)):
        old, _ = book(train[:i], "cash")
        later, _ = book(alt, "cash")
        if old != later:
            diffs.append(i)
        if "B" in row:
            key = f'{row["assigned"][0]}/{group(row)}'
            if old[key] != later[key]:
                live.append((row["seed"], key, old[key], later[key]))
            row = {**row, "B": {**row["B"], "actual": {"return": ex["actual"]["read"]}}}
        alt.append(row)
    before, x = book(train, "cash")
    after, y = book(alt, "cash")

    def gap(entry):
        (n, d), (m, c) = entry
        return float(Fraction(d, n)-Fraction(c, m)) if n and m else None
    return dict(post=before, read=after, DminusC={k: [gap(x[k]), gap(y[k])] for k in x},
                differences=diffs, encountered=live)


def replay():
    data, more = [load(HERE/i) for i in ("ledger.jsonl.gz", "after.jsonl.gz")]
    train, test = data[:256], data[256:]
    orig = book(train, "cash")[0]
    out = dict(training=failures((r, r["assigned"][0], r["B"]["actual"], extra["actual"])
                                 for r, extra in zip(train, more[:256], strict=True) if "B" in r),
               prefix=prefix(train, more[:256]))
    for i, mode in enumerate(SITES):
        x = []
        for r, extra in zip(test, more[256:], strict=True):
            if "B" in r:
                a = orig[str(i)+"/"+group(r)]
                x.append((r, i, r["B"][mode][a], extra[mode][a]))
        out[mode] = failures(x)
    return out


def repeat():
    rows = load(HERE/"repeat.jsonl.gz")
    train, test = measure.validate(rows, False)
    report = measure.measure(rows)
    need(json.dumps(report, indent=2, allow_nan=False)+"\n" == (HERE/"repeat.json").read_text(),
         "wrong repeat scores")
    fixed = report["policies"]["C"]
    one = {**fixed, "0/new": "D"}
    rules = {"one": one, **report["policies"]}
    out = {}

    def compare(a, b):
        return "above" if a > b else "below" if a < b else "tie"

    for name, p in rules.items():
        ds = []
        for r in test:
            if not r["paths"]:
                ds.append(0.)
                continue
            ds.append(sum(z[p[s+"/"+r["group"]]]["q"]-z["C"]["q"]
                          for s, z in r["paths"].items())/2)
        value = measure.quality(report["cells"], len(test), p)
        gap = math.fsum(ds)/len(test)
        need(abs(value-report["quality"]["C"]-gap) < 1e-12, "nonpaired gap")
        out[name] = dict(mean=value, difference=gap, sampleSD=stdev(ds),
                         sampleSE=stdev(ds)/math.sqrt(len(ds)), signs=Counter(map(sign, ds)))
    blocks = Counter(compare(r["q"], out["C"]["mean"]) for r in report["blocks"])
    return dict(contrasts=out, blocks=blocks, one=measure.contrast(test, one, fixed))


if __name__ == "__main__":
    print(json.dumps(dict(letters=replay(), again=repeat()), indent=2, allow_nan=False))
