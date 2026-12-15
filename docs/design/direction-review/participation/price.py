"""Blind reopening on unused starts. Read PRICE.zh.md before interpreting net counts."""

from collections import Counter
from hashlib import sha256
import sys

from paid import Book, CHECKS, PAIRS, RING, archive, inherited, strict, together, verify_source

PIN = "4dc5f3152e9517491d2d0c3c9b8173efd40785222a99e699816ce58a5a52b231"
POLICIES = ("full", "batch", "leave", "one")
LOSS = (0, 2, 1)


def environment(key, index):
    bit = sha256(f"{key}/{index}".encode("ascii")).digest()[0] % 2
    return ("mix", "mixflip")[bit]


def history(book, state, plan, pair, key, policy):
    ids = []
    for index, loss in enumerate(LOSS, 1):
        state, identifier = book.apply(
            state,
            plan,
            pair,
            loss,
            1,
            index < len(LOSS),
            policy,
            key,
            1000 + 100 * index,
            environment(key, index),
        )
        ids.append(identifier)
    return ids


def execute(seed):
    old = together.trial(seed)
    book = Book()
    rows = []
    for block in old["blocks"]:
        met = {entry["pair"] for entry in block["arrivals"]}
        for k, pair in enumerate(PAIRS):
            state = inherited(old["continued"][k]) if pair in met else None
            key = old["initial"][k]["key"]
            runs = {}
            for name, plan in (("ring", RING), ("local", block["new"])):
                runs[name] = {p: history(book, state, plan, pair, key, p) for p in POLICIES}
            rows.append(dict(firstLoss=block["lost"], pair=pair, runs=runs))
    return dict(seed=seed, initial=old, records=book.records, rows=rows)


def statistics(events):
    out = Counter()
    ok = [strict(e) for e in events]
    out.update(total=1, joint=int(all(ok)), passed=sum(ok))
    for i, e in enumerate(events, 1):
        out[f"success{i}"] += int(strict(e))
        out[e["action"]] += 1
        out["cost"] += e.get("paid", 0)
        out["batches"] += len(e.get("receipt", ()))
        if "assessment" in e:
            q = e["assessment"]["quality"]
            out["priorAlready"] += int(q["keep"] > 0.2025)
            out["rightFlip"] += int(strict(e) and e["action"] == "flip" and q["keep"] <= 0)
            out["worseThanKeeping"] += int(
                e["assessment"]["judgment"] != 0 and q[e["action"]] < q["keep"]
            )
    return out


def summarize(trials):
    totals = {f"{kind}.{p}": Counter() for kind in ("ring", "local") for p in POLICIES}
    pairs, examples = Counter(), {}
    for trial in trials:
        third = Counter()
        for row in trial["rows"]:
            records = {
                f"{k}.{p}": [trial["records"][i] for i in ids]
                for k, pols in row["runs"].items()
                for p, ids in pols.items()
            }
            tag = [trial["seed"], row["firstLoss"], row["pair"]]
            for name, series in records.items():
                counts = statistics(series)
                totals[name].update(counts)
                third[name] += counts["success3"]

            def count(name, condition, index=3):
                pairs[name] += int(condition)
                if condition:
                    examples.setdefault(name, [*tag, index])

            full, batch, leave, one = [records["ring." + p] for p in POLICIES]
            for i, (x, y, z) in enumerate(zip(full, batch, leave, strict=True), 1):
                count("batchOnly" + str(i), strict(y) and not strict(x), i)
                count("fullOnly" + str(i), strict(x) and not strict(y), i)
                count("leaveOnly" + str(i), strict(z) and not strict(y), i)
                count("spendOnly" + str(i), strict(y) and not strict(z), i)
                count(
                    "flipGain",
                    strict(y)
                    and not strict(x)
                    and y["action"] == "flip"
                    and y["assessment"]["quality"]["keep"] <= 0,
                    i,
                )
            local = records["local.batch"]
            count("localJointOnly", all(map(strict, local)) and not all(map(strict, batch)))
            count("ringJointOnly", all(map(strict, batch)) and not all(map(strict, local)))
            count("localAllRoutes", all(e["route"] for e in local))
            count("ringAllRoutes", all(e["route"] for e in batch))
        pairs["moreThirdStarts"] += int(third["ring.batch"] > third["ring.full"])
    verdicts = dict(
        P1=pairs["moreThirdStarts"] >= 16 and pairs["flipGain"] > 0,
        P2=pairs["leaveOnly3"] > 0 and pairs["spendOnly3"] > 0,
        P3=all(
            totals[k + ".batch"]["joint"] > totals[k + ".one"]["joint"] for k in ("ring", "local")
        ),
        P4=pairs["localJointOnly"] == 0,
    )
    return dict(totals=totals, pairs=pairs, examples=examples, verdicts=verdicts)


def run():
    verify_source("PRICE.zh.md", PIN)
    trials = [execute(s) for s in range(60, 92)]
    return dict(protocol=PIN, sources=CHECKS, trials=trials, summary=summarize(trials))


if __name__ == "__main__":
    archive(sys.argv[1], run())
