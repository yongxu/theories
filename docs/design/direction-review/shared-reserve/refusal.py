"""One decision at the first feasible S payment. Only replay published PC2 ledgers."""
import csv
import json
import runpy
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PC2 = HERE.parents[3] / "empirical/synthetic/shared-relearning"
TIMING = PC2 / "timing"
audit = runpy.run_path(str(TIMING / "assess.py"))
require, cap = audit["require"], audit["CAP"]


def accept(balance, gap):
    """Fitted on this panel. Inputs are post-fee S cash and the actual request."""
    return balance >= 1_940_000 if gap < 680_000 else gap >= 767_000


def ask(left, right):
    """Stop at the first shortfall. No access to a move list or a later charge."""
    x = y = 3_200_000
    for i, (s, t) in enumerate(zip(left, right, strict=True)):
        x, y = x - s[2], y - t[2]
        if min(x, y) < 0:
            return None
        gap = t[0] - y
        bits = (x >= s[0], y >= t[0], x - gap >= s[0], t[0] <= cap)
        if gap > 0 and bits[2] and bits[3]:
            return (i, *bits), x, gap
        if not all(bits[:2]):  # no feasible S offer here, or T is the first payer
            return None
        x, y = min(cap, x + s[1]), min(cap, y + t[1])
    return None


def alone(tape):
    cash = 3_200_000
    for i, (need, flow, fee, *_) in enumerate(tape):
        if cash < fee or cash - fee < need:
            return i
        cash = min(cap, cash - fee + flow)
    return len(tape)


def certify(points):
    # Three observed acceptances contain a necessary refusal in their convex hull.
    # Identifiers locate witnesses only. All arithmetic is exact.
    a, b, c, d = [points[i] for i in (1262309, 1262327, 1262319, 1262318)]
    require([p[2] for p in (a, b, c, d)] == [True, True, True, False], "labels")

    def area(p, q):
        return (p[0]-d[0])*(q[1]-d[1]) - (p[1]-d[1])*(q[0]-d[0])

    weights = (area(b, c), area(c, a), area(a, b))
    require(min(weights) > 0, "interior")
    for j in (0, 1):
        require(sum(w*p[j] for w, p in zip(weights, (a, b, c))) == sum(weights)*d[j], j)
    print("interior weights", *weights)


def main():
    tapes = audit["load_tapes"](TIMING / "reference.tsv", True)
    with (TIMING / "paid.jsonl").open(encoding="utf-8") as f:
        paid = [json.loads(line) for line in f]
    require([r["seed"] for r in paid] == list(audit["SEEDS"]), "panel")
    with (PC2 / "pairs.tsv").open(encoding="utf-8") as f:
        solo = {int(r["seed"]): (int(r["L_updates"]), int(r["R_updates"]))
                for r in csv.DictReader(f, delimiter="\t")
                if (r["rule"], r["order"], r["mode"]) == ("review", "ST", "solo")}

    points, signals, results = {}, set(), Counter()
    print("seed signal balance gap choice agree_S agree_T settled solo_S solo_T final_S final_T")
    for actual in paid:
        k = actual["seed"]
        left, right = tapes[k, "S"], tapes[k, "T"]
        require(len(left) == len(right) == 90, k)
        offer = ask(left, right)
        vote = accept(*offer[1:]) if offer else None
        # Only now check the executed branch and the two solo endpoints.
        require(actual == dict(seed=k, **audit["replay"](left, right)), (k, "paid"))
        require(solo[k] == (alone(left), alone(right)), (k, "solo"))
        original = tuple(p["status"][0] for p in actual["people"])
        settled = actual["return"] == "settled"
        moves = actual["moves"]
        require(bool(offer) == bool(moves and moves[0][1] > 0), (k, "first offer"))
        if offer:
            signal, balance, gap = offer
            signals.add(signal)
            results["gap_then_balance" if gap < 680_000 else "gap_twice"] += 1
            require(moves[0] == [signal[0], gap], (k, "first amount"))
            require(solo[k] == (90, signal[0]), (k, "decline path"))
            loss = original[0] < 90
            require(settled != loss and vote == settled, (k, "required action"))
            points[k] = balance, gap, settled
            info = (str(signal[0]) + "/" + "".join(str(int(v)) for v in signal[1:]),
                    balance, gap, "yes" if vote else "no")
        else:
            require(not any(z > 0 for _, z in moves), (k, "later S transfer"))
            results["T_first" if moves else "no_transfer"] += 1
            info = ("-", "-", "-", "-")
        for policy, allow in (("all", True), ("none", False), ("fit", vote)):
            declined = offer is not None and not allow
            end = solo[k] if declined else original
            results[policy + "_joint"] += settled and not declined
            for j, side in enumerate("ST"):
                results[policy + "_" + side] += end[j] == 90
                if policy == "fit":
                    require(solo[k][j] < 90 or end[j] == 90, (k, side, "lost solo finish"))
            if policy == "fit":
                require(not settled or not declined, (k, "lost joint finish"))
                print(k, *info, *original, int(settled), *solo[k], *end)
    require(signals == {(30, True, False, True, True)}, signals)
    certify(points)
    print("S_first", len(points), dict(results))


if __name__ == "__main__":
    main()
