"""Check the retrospective two-instalment calculation, with no new samples."""
from pathlib import Path

import score


def replay(tape, first, second):
    balance = 3200000
    margin60 = None
    for t, (need, flow, review) in enumerate(tape):
        if t == 30:
            balance -= first
        if t == 60:
            balance -= second
        balance -= 36000 * review
        if t == 60:
            margin60 = balance - need
        if balance < need:
            return t, margin60, balance
        balance = min(3300000, max(0, balance + flow))
    return len(tape), margin60, balance


def check(home):
    cells = score.read(home / "charges.tsv")
    schedule = score.read(home / "settlement.tsv")
    runs = score.read(home / "runs.tsv")
    for k, r in schedule.items():
        tape = [tuple(map(int, x.split(","))) for x in cells[k].values()]
        # Forward binary search, independent of Lean's backwards requirements.
        lo, hi = -1, 720001
        while hi-lo > 1:
            mid = (lo+hi)//2
            if replay(tape[:60], mid, 0)[0] == 60:
                lo = mid
            else:
                hi = mid
        if lo < 0:
            expect = ["-", "-", "-", "false", "false"]
        else:
            y = 1440000-lo
            n, margin, _ = replay(tape, lo, y)
            expect = [str(lo), str(y), str(margin), str(n >= 61).lower(), str(n == 90).lower()]
        score.check(list(r.values()) == expect, k)
        for n in (61,90):
            score.check((r[f"possible{n}"] == "true") == (int(runs[k]["updates"]) >= n), k)
    group = [r for (s,c,a),r in schedule.items()
             if c == "turn" and a == "review" and r["first"] != "-"]
    score.check(len(group) == 8 and max(int(r["margin60"]) for r in group) == -118301,
                "turn review")
    print("Forward search agrees on both horizons and all 360 settlement rows.")


if __name__ == "__main__":
    check(Path(__file__).resolve().parent)
