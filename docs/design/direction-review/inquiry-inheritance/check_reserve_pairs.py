"""Retrospective paired counts for the frozen room ledger. No sampling or fitting."""
import gzip
import json
from collections import Counter, defaultdict
from pathlib import Path
import sys

ROOM = Path(__file__).resolve().parents[4] / "empirical/synthetic/inquiry-inheritance/room"
sys.path.insert(0, str(ROOM))
import grade


def outcome(row, arm):
    trial = grade.route(row, "split", arm, p=1)
    grade.need(grade.first.done(trial["steps"]), "F did not finish")
    grade.need(len(trial["tails"]) in (0, 2), "incomplete G pair")
    if grade.more(row, arm):
        return 2  # new D distinction and both G checks
    return int(bool(trial["tails"]))  # 1 for funded, 0 for no G


def recipient_pass(row, arm):
    tails = grade.route(row, "split", arm)["tails"]
    return ([t["action"] for t in tails] == ["keep", "reverse"]
            and all(grade.first.excess(tails, i) for i in (0, 1)))


def main():
    with gzip.open(ROOM / "ledger.jsonl.gz", "rt", encoding="utf8") as log:
        rows = list(map(json.loads, log))
    grade.need([r["seed"] for r in rows] == list(range(1266301, 1266365)), "wrong pairs")
    grade.need(all(map(grade.first.joint, rows)), "initial joint condition changed")
    extra = [grade.route(row, "split", "extra")["reserve"] for row in rows]
    grade.need(extra.count(96) == 60 and extra.count(0) == 4, "reserve count changed")
    for row, amount in zip(rows, extra):
        funds = 2 * min(row["assembly"]["learn"]["end"])
        grade.need(funds >= 304 * grade.S and (funds >= 400 * grade.S) == bool(amount),
                   "wrong eligibility")
    cells = defaultdict(list)
    lost = []
    recipients = Counter()
    for row in rows:
        a, b = (outcome(row, arm) for arm in ("cover", "extra"))
        either = tuple(recipient_pass(row, arm) for arm in ("cover", "extra"))
        recipients[either] += 1
        if (a, b) == (0, 1):
            sent = grade.route(row, "split", "extra")["steps"][-1]["letter"]
            grade.need(row["lexicon"][sent] == [1, [[4, 0]]], "different F message")
        if a != b:
            grade.need(grade.route(row, "split", "extra")["reserve"] == 96, "no extra reserve")
        cells[a, b].append(row["seed"])
        if (a, b) == (2, 1):
            trial = grade.route(row, "split", "extra")
            proposal = trial["steps"][0]["action"] == "new"
            d_pass = grade.novelty(row, "extra")
            g_pass = either[1]
            grade.need(grade.more(row, "extra") == (d_pass and g_pass), "wrong split")
            lost.append((proposal, d_pass, g_pass))
    counts = [[len(cells[i, j]) for j in range(3)] for i in range(3)]
    print("cover (rows) vs extra (columns): 0 no G, 1 G only, 2 full criterion")
    for line in counts:
        print(*line)
    for (i, j), seeds in sorted(cells.items()):
        if i != j and seeds:
            print(f"{i} -> {j}", *seeds)
    print("G criterion only (cover, extra)", sorted(recipients.items()))
    grade.need(recipients == {(False, False): 34, (False, True): 9,
                              (True, False): 7, (True, True): 14}, "G table changed")
    totals = tuple(map(sum, zip(*lost)))
    print("2 -> 1 under extra: D proposed, D passed, G passed both", totals)
    grade.need(totals == (8, 0, 11), "D or G result changed")
    grade.need(counts == [[1, 5, 0], [0, 37, 0], [0, 18, 3]], "joint table changed")


if __name__ == "__main__":
    main()
