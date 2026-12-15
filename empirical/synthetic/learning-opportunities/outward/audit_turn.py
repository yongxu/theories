"""Replay archived second-stage actions and fees independently of turn.py."""
from collections import Counter
import json

from audit import (HERE, WINDOW, archive, check, check_measurement, predicted,
                   validate_questions, verify_counts, verify_diff)

ROUTES = ("PP", "PO", "OO", "OP")
ARMS = ("stay", "clock", "ordinary", "seek", "wait", "late", "fresh", "retry")


def verify_path(data, arm, route):
    rows = data["traces"][arm][route]
    asks = data["invitations"][arm][route]
    balance, rule = 78, None
    check(len(rows) == len(asks) == 59)
    for stage, (start, stop) in enumerate(list(WINDOW.values())[:3]):
        if stage == 1 and arm == "clock" and rule is not None:
            rule = 1 - rule
        diagnostic = []
        updates = []
        for t in range(start, stop):
            req = data["requests"][t]
            ds = [predicted(req[3], k)[:2] for k in (0, 1)]
            gap = [p != o for p, o in ds]
            j = t % 2
            if rule is not None and ds[1-j][rule] > ds[j][rule]:
                j = 1 - j
            if gap[j]:
                diagnostic.append(t)
            if t == 19 and arm in ("seek", "late") and not gap[j] and gap[1-j]:
                j = 1 - j
            check(rows[t][0] == j, data["seed"], arm, route, t)
            expected = t < 19 and arm not in ("fresh", "retry")
            if 19 <= t < 39:
                if arm in ("wait", "fresh", "retry"):
                    expected = t in diagnostic[:(2 if arm == "retry" else 1)]
                else:
                    expected = arm in ("seek", "ordinary", "late") and t == 19
            check(asks[t] == expected)
            balance = check_measurement(req, route[min(stage, 1)], rows[t], balance, expected)
            _, status, bit, received = rows[t]
            usable = status == "arrived" and not (arm == "late" and stage == 1)
            check(received == (bit if usable else -1))
            if received >= 0 and gap[j]:
                updates.append(ds[j].index(received))
        if updates:
            check(len(set(updates)) == 1)
            rule = updates[0]
    check(balance >= 0)


def main():
    score = json.loads((HERE / "turn.json").read_text())
    totals, seen, counter, witnesses = {}, set(), Counter(), []
    origin = Counter()
    for data in archive("turn.jsonl.gz", score["ledger_sha256"]):
        validate_questions(data)
        seed = data["seed"]
        check(seed not in seen)
        seen.add(seed)
        traces = data["traces"]
        for arm in ARMS:
            for a, b in (("PP", "PO"), ("OO", "OP")):
                check(traces[arm][a][:19] == traces[arm][b][:19])
                check([r[0] for r in traces[arm][a][:39]] == [r[0] for r in traces[arm][b][:39]])
            for route in ROUTES:
                verify_path(data, arm, route)
                for phase, (a, b) in WINDOW.items():
                    rows = traces[arm][route][a:b]
                    asked = sum(data["invitations"][arm][route][a:b])
                    verify_counts(rows, totals.setdefault(("totals", arm, route, phase), Counter()),
                                  {"asked": asked})
                    if arm != "seek":
                        diff = totals.setdefault(("versus", arm, route, phase), Counter())
                        verify_diff(traces["seek"][route][a:b], rows, diff)
        for route in ROUTES:
            active, default = (traces[k][route] for k in ("seek", "ordinary"))
            diff = [int(x[2] > 0) - int(y[2] > 0) for x, y in zip(active, default)]
            check(all(n >= 0 for n in diff[39:]))
            net = sum(diff[39:])
            a, b = active[19], default[19]
            if a[0] != b[0]:
                origin["changed"] += 1
                origin["delivered"] += a[3] >= 0
            if net:
                tri = data["requests"][19][3]
                old, new = predicted(tri, b[0]), predicted(tri, a[0])
                check(old[0] == old[1] and new[0] != new[1] and a[3] >= 0 and route[0] != route[1])
                origin["benefited"] += 1
                origin["bit_" + str(a[3])] += net
            if route[0] != route[1] and diff[19] < 0 and net > 1:
                witnesses.append([seed, route, sum(diff[39:])])
        # Construct the common rule on each question, without the route name.
        for i, req in enumerate(data["requests"]):
            if i < 19 or not req[1]:
                continue
            d = [predicted(req[3], k) for k in (0, 1)]
            j = i % 2
            if sum(d[1-j]) > sum(d[j]):
                j = 1 - j
            for route in ROUTES:
                same = d[j]["PO".index(route[1])]
                counter["middle" if i < 39 else "end"] += same
                if i >= 39:
                    for arm in ("seek", "wait", "retry"):
                        found = traces[arm][route][i][2]
                        check(found >= 0)
                        counter[arm, "gain"] += found > same
                        counter[arm, "loss"] += found < same
    check(seen == set(range(6151101, 6151229)))
    check(witnesses == score["witnesses"])
    for path, actual in totals.items():
        expected = score
        for key in path:
            expected = expected[key]
        check(actual == Counter(expected), path)
    for phase in ("middle", "end"):
        check(counter[phase] == score["bound"][phase])
    for arm in ARMS:
        for phase in WINDOW:
            n = sum(totals["totals", arm, r, phase]["found"] for r in ROUTES)
            check(n == score["sum"][arm][phase])
        check(score["sum"][arm]["later"] == score["sum"][arm]["all"] - score["sum"][arm]["start"])
    check(score["tests"] == {"T1": False, "T2": True, "T3": False, "T4": False})
    print(len(seen), "sequences checked,", len(totals), "aggregate tables,", len(witnesses), "witnesses")
    print("How the extra findings arose:", dict(origin))
    print("Common choice and end differences:", dict(counter))


if __name__ == "__main__":
    main()
