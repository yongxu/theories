"""Independent ledger replay and score for FRESH.zh.md. No learner is run here."""
import csv
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

from fees import Bill, Offer, insist

SEEDS = range(2076301, 2076333)
PRICES = {"free": 0, "half36": 36000, "one36": 36000, "half216": 216000,
          "one216": 216000, "oneTop": 277736}
MODES = ("solo", "gate", *PRICES)


def read(folder, name):
    with (folder / name).open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            insist(None not in r and None not in r.values() and r["rule"] == "review", name)
            yield r


def load(folder):
    records, books = {}, {}
    for r in read(folder, "pairs.tsv"):
        key = int(r["seed"]), r["mode"]
        insist(key not in records and r["order"] == "ST", key)
        records[key] = r
    insist(list(records) == list(itertools.product(SEEDS, MODES)), "panel")
    for b in read(folder, "charges.tsv"):
        t = int(b["t"])
        book = books.setdefault((int(b["seed"]), b["world"]), [])
        insist(t == len(book) < 90 and int(b["need"]) > 0, "dates")
        book.append(b)
    insist(set(books) == set(itertools.product(SEEDS, "ST")), "histories")
    return records, books


def split(mode, cash):
    p = PRICES[mode]
    if mode.startswith("one"):
        x = min(p, 260000 if cash >= 1890000 else 28127)
    else:
        x = p // 2
    return x, p - x


def replay(key, rec, books, seen, used):
    seed, mode = key
    balance, steps, stop = [3200000, 3200000], [0, 0], ["", ""]
    received, made, concept = ["", ""], [0, 0], [False, False]
    before, bits, answer, fees = None, "-", "none", (0, 0)
    lender, paid, final = -1, 0, 0
    for t in range(91):
        current = {}
        for i, w in enumerate("ST"):
            if stop[i] or t == 90:
                continue
            if t % 30 == 0:
                if t:
                    if balance[i] < 720000:
                        stop[i] = "fee"
                        continue
                    made[i] += 1
                    balance[i] -= 720000
                received[i] += str(int(concept[i]))
                if concept[i]:
                    if balance[i] < 36000:
                        stop[i] = "check"
                        continue
                    balance[i] -= 36000
            b = books[seed, w][t]
            seen.add((seed, w, t))
            insist(b["incoming"] == received[i][-1] and
                   int(b["review"]) == int(t % 30 == 0 and concept[i]), (key, t, w, "handoff"))
            current[i] = b

        if not any(stop):
            move = 0
            if t == 30 and mode != "solo":
                bits = "".join(str(int(balance[i] >= int(current[i]["need"]))) for i in (0, 1))
                move = (int(bits[0]) - int(bits[1])) * 720000
                if bits == "10" and balance[0] >= 720000 and balance[1] + 720000 <= 3300000:
                    insist(balance[0] == balance[1], (key, "different balances"))
                    before = balance[0]
                    if mode in PRICES:
                        x, y = split(mode, before)
                        if max(x, y) > before:
                            answer, move = "unaffordable", 0
                        else:
                            fees = x, y
                            balance[0] -= x
                            balance[1] -= y
                            if int(current[1]["need"]) > balance[1]+720000:
                                answer, move = "no", 0
                            else:
                                answer = "yes"
            if lender != -1 and (t == 60 or (t == 90 and paid == 360000)):
                move = (2*lender-1) * 360000
            new = [balance[0] - move, balance[1] + move]
            if move and min(new) >= 0 and max(new) <= 3300000:
                balance = new
                if t == 30:
                    lender = int(move < 0)
                elif t == 60:
                    paid = abs(move)
                else:
                    final = abs(move)

        for i, b in current.items():
            if balance[i] < int(b["need"]):
                stop[i] = "floor"
                continue
            used.add((seed, "ST"[i], t))
            insist(b["born"] in ("0", "1") and (b["gain"] != "-") == bool(int(b["review"])), key)
            concept[i] = concept[i] or b["born"] == "1"
            if b["gain"] != "-":
                concept[i] = float(b["gain"]) > .18
            balance[i] = max(0, min(3300000, balance[i] + int(b["flow"])))
            steps[i] += 1

    insist((bits, answer, *fees, lender, paid, final) ==
           (rec["bits"], rec["answer"], *(int(rec[f]) for f in
             ("fee_L", "fee_R", "lender", "paid60", "paid90"))), (key, "payments"))
    for i, side in enumerate("LR"):
        actual = str(steps[i]), str(made[i]), str(balance[i]), stop[i] or "complete", received[i]
        expected = tuple(rec[f"{side}_{field}"] for field in ("updates", "built", "left", "stop", "received"))
        insist(actual == expected, (key, side, actual, expected))
    return before


def check_all(records, books):
    seen, used, eligible = set(), set(), {}
    for key, rec in records.items():
        seed, mode = key
        b = replay(key, rec, books, seen, used)
        if mode == "gate" and b is not None:
            eligible[seed] = b
        if mode in PRICES:
            insist(b == eligible.get(seed), "trigger mismatch")
    all_bills = {(s, w, t) for (s, w), rows in books.items() for t in range(len(rows))}
    insist(seen == all_bills, "unused quote")
    insist(used == {(s, w, t) for s, w, t in all_bills if books[s, w][t]["born"] != "-"},
           "unpaid learning")
    return eligible


def intervals(seed, cash, rows, books):
    stable, turn = books[seed, "S"], books[seed, "T"]
    bills = tuple(Bill(t, int(b["need"]), int(b["flow"]), int(t > 30 and b["review"] == "1"),
                       t == 60) for t, b in enumerate(stable) if t >= 30)
    c = Offer(seed, cash, cash, int(turn[30]["need"]), bills)
    if not c.possible() and int(rows[seed, "solo"]["L_updates"]) < 90:
        # A nonnegative fee cannot rescue a no-loan run that stops even at zero.
        return False, -1, cash
    if not c.possible():
        insist(len(stable) == 90, "cannot extend a partial tape")
    return c.possible(), *c.limits()


def kept(r, possible):
    if possible:
        return r["answer"] == "yes" and r["lender"] == "0" and min(
            int(r["L_updates"]), int(r["R_updates"])) > 30
    return r["answer"] == "no" and r["lender"] == "-1" and r["L_updates"] == "90"


def hindsight(data, p):
    diff = [0] * (p + 2)
    for a, b in data:
        low, high = max(0, p-b), min(p, a)
        if low <= high:
            diff[low] += 1
            diff[high+1] -= 1
    cover = list(itertools.accumulate(diff[:-1]))
    best = max(cover)
    return {"best_count": best, "first_best_left": cover.index(best),
            "last_best_left": p - cover[::-1].index(best), "ties": cover.count(best)}


def score(rows, books):
    group = check_all(rows, books)
    detail, limits = [], []
    for seed, cash in group.items():
        yes, a, b = intervals(seed, cash, rows, books)
        insist(rows[seed, "gate"]["lender"] == "0" and
               (int(rows[seed, "gate"]["R_updates"]) > 30) == yes and
               (rows[seed, "free"]["answer"] == "yes") == yes, (seed, "original classification"))
        limits.append((a, b))
        entry = dict(seed=seed, cash=cash, full_advance_opens=yes, left_limit=a, right_limit=b)
        for mode in PRICES:
            x, y = split(mode, cash)
            entry[mode] = kept(rows[seed, mode], yes)
            insist(entry[mode] == (x <= a and y <= b), (seed, mode, "bounds"))
        detail.append(entry)
    n = len(group)
    can = sum(r["full_advance_opens"] for r in detail)
    outcomes = {}
    for mode in MODES:
        lent = [s for s in group if rows[s, mode]["lender"] != "-1"]
        not_returned = {s: 720000 - int(rows[s, mode]["paid60"]) -
                        int(rows[s, mode]["paid90"]) for s in lent}
        harm = [s for s in group if rows[s, "solo"]["L_updates"] == "90" and
                rows[s, mode]["L_updates"] != "90"]
        closed = [s for s in lent if not not_returned[s] and
                  all(rows[s, mode][i+"_updates"] == "90" for i in "LR")]
        outcomes[mode] = dict(lent=len(lent), no_loan=n-len(lent), harmed=harm, closed=closed,
                              unpaid=sum(not_returned.values()))
        if mode in PRICES:
            outcomes[mode]["kept"] = sum(r[mode] for r in detail)
    best = hindsight(limits, 216000)
    for x in (best["first_best_left"], best["last_best_left"]):
        insist(sum(x <= a and 216000 - x <= b for a, b in limits) == best["best_count"],
               "optimal split")
    failures = [r["seed"] for r in detail if r["free"] and not r["half36"]]
    enough = n >= 20 and min(can, n-can) >= 4
    return dict(all_gate_bits=dict(Counter(rows[s, "gate"]["bits"] for s in SEEDS)),
                eligible=n, opens=can, blocked=n-can, sufficient=enough,
                equal_share_passed=not failures if enough else None,
                lost_at_36000=failures,
                one_comparison_passed=(outcomes["one216"]["kept"] > best["best_count"]) if enough else None,
                hindsight_216000=best, outcomes=outcomes, cases=detail)


if __name__ == "__main__":
    analysis = score(*load(Path(sys.argv[1])))
    print(json.dumps(analysis, indent=2))
