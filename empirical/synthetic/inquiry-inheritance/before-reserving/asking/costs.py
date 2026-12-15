"""Follow the four failures through the decisions actually made. No new fitting."""
from collections import Counter
import json
import math
from pathlib import Path

from grade_trial import read, pairrow, record, MODES, need
from audit_trial import evidence

HERE = Path(__file__).resolve().parent


def annotate(row):
    features, menu, _ = evidence(row)
    old = next((i for i in range(1, len(features)) if features[i, 1]), 0)
    distance = float(max(abs(menu[:, 0]-menu[:, old])))
    return distance


def contrast(v, k, t):
    return v[k]["Gpost"] - v[t]["Gpost"]


def summarize(rows):
    by = {}
    counter = Counter()
    first = {}
    thresholds = []
    for row in rows:
        if not row.get("opened"):
            continue
        delta = annotate(row)
        gain = 0
        for m in MODES:
            event = row[m]
            action = event["actions"]
            z = {k: pairrow(record(event, k)) for k in action}
            info = by.setdefault(row["kind"], Counter())
            j, l, r, y, a, _ = action["full"]
            _, _, _, other, b, _ = action["late"]
            x1, x2 = (record(event, k) for k in ("full", "late"))
            need(record(event, "plain") == record(event, "C") and
                 action["late"][4] == action["C"][4], "check C simplification")
            need(action["late"][0] == j and y == other, "not same evidence")
            info["n"] += 1
            info["noChange"] += int(l == r)
            info["changes"] += int(a != b)
            info["cheap"] += int(x1["E"][1][0][1] <= 1)
            info["zeroIndex"] += int(j == 0)
            info["selection"] += contrast(z, "full", "late")
            info["sampling"] += contrast(z, "late", "C")
            info["net"] += contrast(z, "full", "C")
            if l == r:
                counter["locked"] += 1
                counter["sameOutcome"] += int(x1 == x2)
                counter["lockedCost"] += contrast(z, "full", "C")
            if a != b:
                info["otherSelectedNew"] += int(x2["E"][0] == "new")
                info["selfSelectedNew"] += int(x1["E"][0] == "new")
            gain += contrast(z, "gap", "root")
            for rule, k in (("gap", "gap"), ("root", "root"), ("full", "full"), ("C", "C"),
                            ("positive", "gap" if delta > 0 else "root"),
                            ("one", "gap" if delta >= 1 else "root")):
                counter[rule] += z[k]["Gpost"]
            if not all(z[k]["openH"] and z[k]["post"] for k in ("full", "late")):
                continue
            for key, s, t in (("bothGain", 1, 1), ("bothLose", -1, -1),
                              ("loseH", 1, -1), ("loseG", -1, 1)):
                if (s*contrast(z, "full", "late") > 0 and
                        t*(z["full"]["Hpost"]-z["late"]["Hpost"]) > 0):
                    counter[key] += 1
                    first.setdefault(key, [row["seed"], m])
        thresholds.append((delta, gain))
    running, best = counter["root"], (counter["root"], None)
    for d in sorted({z[0] for z in thresholds}, reverse=True):
        running += sum(b for a, b in thresholds if d == a)
        if running > best[0]:
            best = running, d
    need(running == counter["gap"], "thresholds")
    return dict(by=by, count=counter, first=first, hindsight=best)


if __name__ == "__main__":
    print(json.dumps(summarize(read(HERE/"trials.jsonl.gz")[1]), indent=2))
