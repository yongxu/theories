"""Rebuild the limited window offered to the first reader, without unchosen outcomes."""
import gzip
import json
from pathlib import Path
import sys

HOME = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HOME))

from opportunities import expand, require
from outward.experiment import SEEDS, STATUS, Review, review, schedule
from test_disagreement import pools


def records():
    table = pools(615101)
    with gzip.open(HOME / "crossed/decisions.jsonl.gz") as source:
        rows = {(i, site): expand(arms["live"][site])
                for seed, view, i, arms in map(json.loads, source)
                if seed == 615101 and view == "aux" and i in SEEDS[:4]
                for site in "PO"}
    for i in SEEDS[:4]:
        requests = schedule(i, 23, table)
        for site in "PO":
            money, trace = 30, []
            for t, (q, log) in enumerate(zip(requests, rows[i, site], strict=True)):
                j, status, bit, received = log
                row, money = review(site, q, 23, j, money, t < 15)
                row = row._replace(received=bit if row.status == 'arrived' else -1)
                require(row == Review(j, STATUS[status], bit, received), i, t, site)
                trace.append(row)
            yield requests, trace


def first_packet():
    # Adjacent columns happen to share the scheduled triples, so print them once.
    it = iter(records())
    for number in (1, 3, 5):
        requests, a = next(it)
        other, b = next(it)
        require(requests == other, number)
        print(number, number+1)
        for t, (q, x, y) in enumerate(zip(requests, a, b, strict=True)):
            items = ' '.join(f"{u},{v}" for u, v in q.triple) or '-'
            def brief(row):
                return ''.join(str(i) if i >= 0 else '-' for i in
                               (row.choice, row.bit, row.received))
            print(t, items, brief(x), brief(y))


if __name__ == "__main__":
    first_packet()


def second_packet():
    import second_draft
    from replay import cases, play

    for i, (_, qs) in enumerate(cases()):
        for k, site in enumerate("PO"):
            free, costly = [], []
            trace = play(qs, site, second_draft)
            for t, q in enumerate(qs[:15]):
                old, a, b = q.triple
                changes = [(sum(old) != sum(x), (old[0] > old[1]) != (x[0] > x[1]))
                           for x in (a, b)]
                if any(c != o for c, o in changes):
                    (costly if (True, True) in changes else free).append(t)
            print(2*i+k+1, free, costly, [t for t, row in enumerate(trace) if row.received >= 0])
