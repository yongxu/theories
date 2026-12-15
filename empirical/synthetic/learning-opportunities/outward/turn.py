"""Paired continuations and single follow-up questions, as frozen in TURN.zh.md."""
import gzip
import hashlib
import json
from pathlib import Path

from experiment import PHASES, add, choose, counts, differences, ranges, review, schedule, versus

HERE = Path(__file__).resolve().parent
ARMS = ("stay", "clock", "ordinary", "seek", "wait", "late", "fresh", "retry")
ROUTES = ("PP", "PO", "OO", "OP")
P = 59
TIMES = ranges(P)
POOLS = [[(a, (r - a) % P) for a in range(P)] for r in range(P)]
MANUAL = [[(int(a + b >= P), int(a > b)) for b in range(P)] for a in range(P)]


def identifiable(d):
    return d[0] != d[1]


def assign(t, pair, rule, arm, stage, asked):
    weights = None if rule is None else (int(rule == 0), int(rule == 1))
    j = choose(t, pair, weights)
    if stage == 0:
        return j, arm not in ("fresh", "retry")
    if stage == 2 or arm in ("stay", "clock"):
        return j, False
    if arm in ("fresh", "retry", "wait"):
        return j, asked < (2 if arm == "retry" else 1) and identifiable(pair[j])
    if t == TIMES[1].start:
        if arm in ("seek", "late") and not identifiable(pair[j]) and identifiable(pair[1-j]):
            j = 1 - j
        return j, True
    return j, False


def follow(arm, route, requests, pairs):
    rule = None
    money = 4 * P // 3
    rows, invitations = [], []
    for stage, times in enumerate(TIMES):
        if stage == 1 and arm == "clock" and rule is not None:
            rule = 1 - rule
        asked = 0
        for t in times:
            j, send = assign(t, pairs[t], rule, arm, stage, asked)
            asked += int(send)
            invitations.append(send)
            site = route[0 if stage == 0 else 1]
            row, money = review(site, requests[t], P, j, money, send)
            rows.append(row)
        if stage == 1 and arm == "late":
            continue
        first = None
        for t in times:
            row = rows[t]
            if row.status != "arrived":
                continue
            rows[t] = row._replace(received=row.bit)
            d = pairs[t][row.choice]
            if first is None and identifiable(d):
                first = 0 if d[0] == row.bit else 1
        if first is not None:
            rule = first
    return rows, invitations


def tally(result, seed, requests, pairs, traces, invitations):
    for phase, times in zip(PHASES, TIMES):
        # Only the two later phases branch. Each old site has both possible futures.
        if phase != "start":
            bound = 2 * sum(max(sum(d) for d in pairs[t]) for t in times if requests[t].outgoing)
            result["bound"][phase] += bound
        window = slice(times.start, times.stop)
        for arm in ARMS:
            for route in ROUTES:
                rows = traces[arm][route][window]
                stats = counts(rows)
                stats["asked"] = sum(invitations[arm][route][window])
                add(result["totals"][arm][route], phase, stats)
                if arm != "seek":
                    live = traces["seek"][route][window]
                    add(result["versus"][arm][route], phase, versus(live, rows))
                    if arm == "ordinary" and phase == "end" and route[0] != route[1]:
                        old = traces[arm][route][TIMES[1].start]
                        new = traces["seek"][route][TIMES[1].start]
                        net = counts(live)["found"] - stats["found"]
                        if old.bit == 1 and new.bit == 0 and net > 1:
                            result["witnesses"].append([seed, route, net])


def summarize(result):
    last = result["sum"] = {}
    for section in ("totals", "versus"):
        for arm, by_route in result[section].items():
            for series in by_route.values():
                for phase in PHASES:
                    add(series, "all", series[phase])
            if section == "totals":
                last[arm] = {phase: sum(v[phase]["found"] for v in by_route.values())
                             for phase in ("all", *PHASES)}
                last[arm]["later"] = last[arm]["middle"] + last[arm]["end"]
    seek = last["seek"]
    result["tests"] = {
        "T1": (seek["end"] > max(result["bound"]["end"], last["late"]["end"])
               and all(not result["versus"]["stay"][r]["end"]["loss"] for r in ("PP", "OO"))),
        "T2": bool(result["witnesses"]) and seek["later"] > last["ordinary"]["later"],
        "T3": seek["later"] > last["wait"]["later"],
        "T4": last["wait"]["end"] > max(last["fresh"]["end"], last["retry"]["end"]),
    }


def main():
    digest = hashlib.sha256()
    result = dict(bound=dict(middle=0, end=0), witnesses=[],
                  totals={a: {r: {} for r in ROUTES} for a in ARMS},
                  versus={a: {r: {} for r in ROUTES} for a in ARMS if a != "seek"})
    with gzip.GzipFile(HERE / "turn.jsonl.gz", "wb", mtime=0) as ledger:
        for seed in range(6151101, 6151229):
            requests = schedule(seed, P, POOLS)
            pairs = [differences(q.triple, MANUAL) for q in requests]
            traces, invitations = {}, {}
            for arm in ARMS:
                traces[arm], invitations[arm] = {}, {}
                for route in ROUTES:
                    rows, asked = follow(arm, route, requests, pairs)
                    traces[arm][route], invitations[arm][route] = rows, asked
            tally(result, seed, requests, pairs, traces, invitations)
            line = json.dumps(dict(seed=seed, requests=requests, traces=traces, invitations=invitations),
                              separators=(",", ":")) + "\n"
            ledger.write(line.encode())
            digest.update(line.encode())
    result["ledger_sha256"] = digest.hexdigest()
    summarize(result)
    (HERE / "turn.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["tests"], result["ledger_sha256"])


if __name__ == "__main__":
    main()
