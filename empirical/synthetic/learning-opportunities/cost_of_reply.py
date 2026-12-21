"""Post hoc P+O accounting on the archived aux runs. Never fill in missing live bits."""
from collections import Counter, defaultdict
import gzip
from itertools import accumulate
import json
from pathlib import Path

from opportunities import expand, require
from outward.experiment import ARMS, MEASURED, PAID, PHASES, SEEDS, STATUS, ranges

CROSSED = Path(__file__).resolve().parent / "crossed"
STEPS = tuple(phase for phase, times in zip(PHASES, ranges(23)) for _ in times)


def paired(arms, site):
    """Match by request position, allowing different choices. Replay the reviewer's budget."""
    money = 4 * len(STEPS) // 3
    tracks = {arm: expand(arms[arm][site]) for arm in ARMS}
    for t, phase in enumerate(STEPS):
        rows = {arm: track[t] for arm, track in tracks.items()}
        for choice, status, bit, _ in rows.values():
            require(0 <= status < len(STATUS) and bit in (-1, 0, 1)
                    and (bit != -1) == (STATUS[status] in MEASURED), "measurement", t)
        a, b, late, shuffle = (rows[k] for k in ("live", "rotate", "late", "shuffle"))
        require(a[1] == late[1] == shuffle[1], "unequal paid schedules", t)
        require(late[0] == b[0] and (late[2] == -1 or late[2] == b[2]), "rotation", t)
        require(late[3] == -1 and a[3] == (a[2] if STATUS[a[1]] == "arrived" else -1),
                "receipt", t)
        if a[2] != -1 and a[0] == b[0]:
            require(a[2] == b[2], "same choice", t)
        if b[2] == -1:
            require(a[1] == b[1] and STATUS[b[1]] in ("short", "lost"), "reach", t)
        else:
            require(STATUS[b[1]] == "local", "rotation fee", t)
            if money == 0:
                require(STATUS[a[1]] == "empty", "exhausted", t)
            elif phase == "end":
                require(STATUS[a[1]] == "local", "unpaid review", t)
                money -= 1
            else:
                require(STATUS[a[1]] in PAID, "reply fee", t)
                money -= 2
        hits = {arm: row[2] == 1 for arm, row in rows.items()}
        yield Counter(hits, measured=a[2] != -1, rotate_measured=b[2] != -1,
                      short=STATUS[a[1]] == "short",
                      lost=STATUS[a[1]] == "lost", postage=STATUS[a[1]] in PAID,
                      gain=a[2] == 1 and b[2] == 0, loss=a[2] == 0 and b[2] == 1,
                      shuffle_gain=a[2] == 1 and shuffle[2] == 0,
                      shuffle_loss=a[2] == 0 and shuffle[2] == 1,
                      empty=STATUS[a[1]] == "empty", rotate_only_hits=a[2] == -1 and b[2] == 1,
                      net=hits["live"] - hits["rotate"])


def report(path=CROSSED):
    with gzip.open(path / "comparison.json.gz") as source:
        seeds = json.load(source)["seeds"]
    pending = {(int(s), i) for s in seeds for i in SEEDS}
    points = defaultdict(lambda: [Counter() for _ in STEPS])
    with gzip.open(path / "decisions.jsonl.gz") as source:
        for line in source:
            seed, view, trial, arms = json.loads(line)
            if view != "aux":
                continue
            pending.remove((seed, trial))
            for site in "PO":
                for dst, row in zip(points[str(seed), site], paired(arms, site), strict=True):
                    dst.update(row)
    require(not pending, "missing trials")
    result = defaultdict(lambda: defaultdict(Counter))
    for (seed, site), series in points.items():
        aux = seeds[seed]["results"]["aux"]
        for t, row in enumerate(series):
            for scope in (seed, site, "both"):
                result[scope][STEPS[t]].update(row)
                result[scope]["all"].update(row)
                result[scope]["prefix_net"][t] += row["net"]
        for phase, times in [*zip(PHASES, ranges(23)), ("all", range(23))]:
            total = Counter()
            for t in times:
                total.update(series[t])
            v = aux["versus"]["rotate"][site][phase]
            control = aux["versus"]["shuffle"][site][phase]
            require(all(total[k] == aux[k][site][phase]["found"] for k in ARMS)
                    and all(total[k] == aux["live"][site][phase][k]
                            for k in ("short", "lost", "empty", "postage", "measured"))
                    and total["rotate_measured"] == aux["rotate"][site][phase]["measured"]
                    and total["shuffle_gain"] == control["gain"] and total["shuffle_loss"] == control["loss"]
                    and total["gain"] == v["gain"] and total["loss"] + total["rotate_only_hits"] == v["loss"]
                    and total["empty"] == v["lost_measure"] and total["rotate_only_hits"] == v["lost_found"]
                    and total["net"] == total["gain"] - total["loss"] - total["rotate_only_hits"],
                    "disagreement", seed, site, phase)
    for group in result.values():
        group["prefix_net"] = list(accumulate(group["prefix_net"][t] for t in range(23)))
    return result


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
