"""Post-hoc explanations only. Use after the frozen score.py check."""
import json
from pathlib import Path

from score import BIT, complete, require


def explain(rows, verdict):
    short, dual, altered, total = 0, 0, 0, 0
    indexed = {}   # Post-hoc fixed length that could have worked for the entire pair.
    delta = []
    for p in rows:
        possible = [n for n in range(1, 9) if complete([p], str(n))]
        if possible:
            indexed[p["seed"]] = possible
        for j, ends in enumerate(p["endings"]):
            for c, z in enumerate(ends):
                if not z or not z["auto"]:
                    continue
                k, m = z["auto"]
                prev = z["fixed"][-1][1]
                total += 1
                dual += int(None not in z["observed"][0])
                short += k < 8
                altered += m != prev
                x, y = z["books"][k][m], z["books"][8][prev]
                if (x["steps"] == 90) != (y["steps"] == 90):
                    delta.append((p["seed"], "LR"[j], c, k, m,
                                  p["middle"][j]["left"] - 792000,
                                  x["bills"][0][0], y["bills"][0][0],
                                  x["steps"], y["steps"]))
    print("exposures, dual, early, changed decision:", total, dual, short, altered)
    print("all possible from a retrospective fixed length per pair:", len(indexed))
    require(set(indexed) == set(verdict["bounds"]["tree"]), "distinct ceilings")
    print("seed, side, local change, n, move, balance, need now, need at 8, steps now, steps at 8")
    for r in delta:
        print(*r)
    if 1263330 in indexed:
        print("1263330: successful global lengths for that pair alone", indexed[1263330])
    if rows[0]["seed"] == 1264301:
        p = next(q for q in rows if q["seed"] == 1264328)
        z = p["endings"][0]
        print("1264328L: direct outcomes by future, then move",
              [[r["steps"] for r in q["books"][0]] for q in z])
        print("changed, swapped: n, steps, balance before batch 61, need")
        for k, pair in enumerate(z[1]["books"]):
            r = pair[1]
            balance = p["middle"][0]["left"] - 756000 - 36000 * (k > 0) + r["bills"][0][1]
            print(k, r["steps"], balance, r["bills"][1][0])
            if k:
                require(pair[0]["steps"] == 60 and r["steps"] == 61, "witness")
        print("local events differing between five and adaptive",
              sum((q["books"][q["auto"][0]][q["auto"][1]]["steps"] == 90)
                  != (q["books"][5][q["fixed"][4][1]]["steps"] == 90)
                  for p in rows for j in BIT for q in p["endings"][j] if q and q["auto"]))


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    rows = [json.loads(s) for s in (here/"ledger.jsonl").read_text().splitlines()]
    score = json.loads((here/"score.json").read_text())
    for name, group in (("old", rows[:32]), ("new", rows[32:])):
        print(name)
        explain(group, score[name])
