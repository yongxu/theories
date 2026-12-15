"""Read-only checks of the archived rows, using only the standard library."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import random

HERE = Path(__file__).resolve().parent
WINDOW = dict(start=(0, 19), middle=(19, 39), end=(39, 59), all=(0, 59))


def check(ok, *info):
    if not ok:
        raise ValueError(info)


def validate_questions(data):
    rng = random.Random(data["seed"])
    order = list(range(59))
    rng.shuffle(order)
    check(len(data["requests"]) == 59)
    for i, (r, sent, returned, tri) in enumerate(data["requests"]):
        check((r, sent, returned) == (order[i], rng.randrange(8) != 0, rng.randrange(8) != 0))
        draw = random.Random(data["seed"] * 1000 + r).sample(range(59), 3)
        check([a for a, _ in tri] == draw and all(b == (r - a) % 59 for a, b in tri))


def predicted(tri, j):
    a, b = tri[0]
    c, d = tri[1 + j]
    return (int((a + b - c - d) % 2 != 0), int((a > b) != (c > d)), 0)


def check_measurement(req, site, row, balance, send):
    choice, status, bit, _ = row
    if not req[1] or not balance:
        check(status == ("lost" if not req[1] else "empty") and bit == -1)
        return balance
    balance -= 1
    check(bit == predicted(req[3], choice)["POZ".index(site)])
    if not send or not balance:
        check(status == ("local" if not send else "broke"))
    else:
        balance -= 1
        check(status == ("arrived" if req[2] else "lost_reply"))
    return balance


def verify_counts(rows, tally, extra=None):
    totals = Counter()
    for _, status, bit, _ in rows:
        totals.update([status])
        totals.update(dict(requests=1, eligible=1, dispatch=1, measured=int(bit >= 0),
                           found=int(bit == 1), postage=int(status in ("arrived", "lost_reply"))))
    tally.update(totals)
    if extra is not None:
        tally.update(extra)


def verify_diff(rows, other, tally):
    for a, b in zip(rows, other):
        tally.update(dict(changed=int(a[0] != b[0]), gain=int(a[2] == 1 and b[2] != 1),
                          loss=int(a[2] != 1 and b[2] == 1), lost_measure=int(a[2] < 0 <= b[2]),
                          lost_found=int(a[2] < 0 and b[2] == 1)))


def vector(view, tri, j):
    if view == "raw":
        return tuple(abs(x - y) for x, y in zip(tri[0], tri[j + 1]))
    if view == "bits":
        return predicted(tri, j)[:2]
    return (0, 0)


def verify_first(data, arm, site):
    rows = data["traces"][arm][site]
    req = data["requests"]
    balance, rule, examples = 78, None, []
    check(len(rows) == len(req))
    for stage, (start, stop) in enumerate(list(WINDOW.values())[:3]):
        send = stage != 2 and arm != "rotate" and (arm != "first" or rule is None)
        letters = []
        for i in range(start, stop):
            j, status, _, received = rows[i]
            tri = req[i][3]
            margin = 0
            if arm == "first":
                if rule is not None:
                    margin = predicted(tri, 1)[rule] - predicted(tri, 0)[rule]
            else:
                x, y = (vector(data["view"], tri, k) for k in (0, 1))
                # Recompute by voting with each earlier example, without weights.
                margin = sum(sign * (d[0] * (y[0] - x[0]) + d[1] * (y[1] - x[1]))
                             for d, sign in examples)
            check(j == (int(margin > 0) if margin else i % 2), arm, site, i)
            balance = check_measurement(req[i], site, rows[i], balance, send)
            if status == "arrived" and arm != "late":
                letters.append(i)
            else:
                check(received == -1)
        bits = [rows[i][2] for i in letters]
        if arm == "shuffle":
            random.Random(data["seed"] * 1000 + 100 + stage).shuffle(bits)
        for i, bit in zip(letters, bits):
            check(rows[i][3] == bit)
            tri, j = req[i][3], rows[i][0]
            d = predicted(tri, j)
            if rule is None and d[0] != d[1]:
                rule = d[:2].index(bit)
            examples.append((vector(data["view"], tri, j), 1 if bit else -1))
    check(balance >= 0)


def archive(name, digest):
    checksum = hashlib.sha256()
    with gzip.open(HERE / name) as file:
        for line in file:
            checksum.update(line)
            yield json.loads(line)
    check(checksum.hexdigest() == digest)


def main():
    summary = json.loads((HERE / "score.json").read_text())
    totals, seen = {}, set()
    for data in archive("ledger.jsonl.gz", summary["ledger_sha256"]):
        validate_questions(data)
        view, traces = data["view"], data["traces"]
        key = view, data["seed"]
        check(key not in seen)
        seen.add(key)
        for arm in ("live", "shuffle", "late", "rotate", "first"):
            for site in "POZ":
                verify_first(data, arm, site)
                for phase, (a, b) in WINDOW.items():
                    rows = traces[arm][site][a:b]
                    verify_counts(rows, totals.setdefault((view, arm, site, phase), Counter()))
                    if arm != "live":
                        diff = totals.setdefault((view, "versus", arm, site, phase), Counter())
                        verify_diff(traces["live"][site][a:b], rows, diff)
            if arm in ("rotate", "late"):
                for phase, (a, b) in WINDOW.items():
                    ceiling = totals.setdefault((view, "common", arm, phase), Counter())
                    for i in range(a, b):
                        if traces[arm]["O"][i][2] >= 0:
                            tri = data["requests"][i][3]
                            ceiling["found"] += max(sum(predicted(tri, j)) for j in (0, 1))
    check(seen == {(v, k) for v in ("bits", "raw", "residue") for k in range(6150101, 6150229)})
    for path, actual in totals.items():
        expected = summary["totals"]
        for k in path:
            expected = expected[k]
        check(actual == Counter(expected), path)
    check(summary["tests"] == {"O1": True, "O2": False, "O3": False, "O4": False})
    print(len(seen), "view-sequences checked,", len(totals), "aggregate tables")


if __name__ == "__main__":
    main()
