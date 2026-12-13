"""Check each printed field from both contacts forward, on unbounded integer sites."""

from collections import Counter
from pathlib import Path
import sys


def step(sites):
    votes = Counter(i + delta for i in sites for delta in (-2, -1, 1, 2))
    return {i for i, count in votes.items() if count >= 2}


def check(lines):
    for hold in (0, 1):
        for here in (0, 1):
            field = {-11, -8, -7, -4, -3, 0, 7, 8, 11, 12}
            field = step(field - ({10, 11} if here else set()))
            field = step(field - {10, 11})
            # Equal widths. A return is needed on both sides until paid,
            # first at handoff and again after the short landing on tick 2.
            need = True
            for n in range(37):
                turn = n != 3 and ((-7 in field) == (-6 in field))
                move = turn and ((-10 in field) != (-8 in field))
                block = hold and {-7, -6} <= field and -9 not in field
                take = int(need and not block and {-7, -4} <= field)
                if need and not block and (field & {-7, -4}) and not take:
                    raise ValueError(f"Asymmetric request at {hold} {here} {n}")
                answer = int(not field.intersection({10, 11}))
                want = [hold, here, n, take, int(move), answer]
                row = next(lines).split()
                if list(map(int, row[:6])) != want or list(map(int, row[6].split(","))) != sorted(field):
                    raise ValueError(f"Replay diverged at {want}")
                if move:
                    field ^= {-10, -8}
                if take:
                    field -= {-7, -4}
                field = step(field)
                need = (need and not take) or n == 2
    if next(lines, None) is not None:
        raise ValueError("Unexpected row after the four traces")
    print("148 visit rows, two contacts, all lit sites, payments, moves and old readings matched")


if __name__ == "__main__":
    with Path(sys.argv[1]).open(encoding="utf-8") as source:
        check(source)
