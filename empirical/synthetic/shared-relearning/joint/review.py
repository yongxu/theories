"""Count joint users and stopping costs separately, including the misses."""
from collections import Counter
import json

from audit import HERE, BOTH, WORLDS, read, score, middle, final, success, together, require


def extra(panels):
    score(panels)
    for w in WORLDS:
        stats = Counter()
        for p in panels:
            if together(p, "joint", w):
                a,b = (final(p,"joint",j,w[j]) for j in BOTH)
                stats["different_balances"] += a["left"] != b["left"]
                stats["different_flows"] += sum(t[1] for t in a["bills"]) != sum(t[1] for t in b["bills"])
            for j in BOTH:
                a = middle(p,"joint",j)
                z = final(p,"joint",j,w[j])
                if a.get("start"):
                    stats["attempted_term"] += 1
                    if z["steps"] < 90:
                        stats["failed_with_term"] += 1
                        if a.get("offer") and a.get("own") and max(a["overlap"]) < 1.99:
                            stats["failed_with_new_plane"] += 1
                if z["steps"] < 90:
                    stats["entry_failure"] += z["stop"] != "floor"
                    stats["generation_" + str(1 + z["t"]//30)] += 1
        print("".join(map(str,w)),json.dumps(stats,sort_keys=True))
    # One plan for both futures per person. A second counterfactual grants
    # the best packet only *after* paying for and executing the prefix.
    def alternatives(p, j):
        def ok(m):
            return {c for c in BOTH if success(p,m,j,c)}
        keep, switch = ok("directKeep"), ok("directSwitch")
        fixed = max(len(keep),len(switch)) == 2
        return {"direct": fixed, "actual": len(ok("joint")) == 2,
                "told_after": fixed or len(ok("keep") | ok("switch")) == 2,
                "told_before": len(keep | switch) == 2}

    bounds = Counter()
    for p in panels:
        lhs, rhs = (alternatives(p, j) for j in BOTH)
        for label in lhs:
            bounds[label+"_people"] += lhs[label] + rhs[label]
            bounds[label+"_pairs"] += lhs[label] and rhs[label]
    print("Two continuations each, all four for a pair", dict(bounds))
    print("Compared with committing to the right packet before the preview:")
    for p in panels:
        for j,c in WORLDS:
            r = final(p,"joint",j,c)
            if (r["steps"] < 90 and
                any(success(p,mode,j,c) for mode in ("directKeep","directSwitch"))):
                require(r["t"] == 60 and r["steps"] == 60 and r["stop"] == "floor",
                        "inspect the later stopping point")
                correct = success(p, ("directKeep","directSwitch")[r["move"]], j,c)
                print(p["seed"], "LR"[j], "changed" if c else "unchanged",
                      "right" if correct else "wrong", r["bills"][0][0] - r["left"])


if __name__ == "__main__":
    extra(read(HERE/"ledger.jsonl"))
