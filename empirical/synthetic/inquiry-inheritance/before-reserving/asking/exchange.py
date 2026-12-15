"""Cross only what E gives F. Preserve fees and replay F, G, H and the post."""
from collections import Counter
import json
from pathlib import Path

from continuation import Project, learn, inquiry, end, close, S
from trial import prepare, record, SITES
from grade_trial import need, read, pairrow, record as stored

HERE = Path(__file__).resolve().parent


def summary(z):
    a = pairrow(z)
    return {k: a[k] for k in ("Gpost", "Hpost", "left", "right", "pair", "openH", "next")}


def add_stats(totals, start, end):
    for name, x in summary(end).items():
        y = summary(start)[name]
        totals[name] += x-y
        totals[name+"Gain"] += int(x > y)
        totals[name+"Loss"] += int(x < y)


def describe(p, path, words):
    e = path["E"]
    word = words[e["letter"]]
    return dict(action=e["action"], Ebefore=e["start"], Eafter=e["end"],
                bills=e["bills"], effective=e["use"]["quality"],
                ceiling=e["use"]["ceiling"], split=e["use"]["newSplit"],
                received=json.loads(words[e["selected"]]),
                sent=json.loads(word), actualAxis=p.world.cue, cut=p.world.threshold)


def cross(row, mode, groups):
    event = row[mode]
    full, late = (event["actions"][k] for k in ("full", "late"))
    j, _, _, answer, i, _ = full
    if i == late[4]:
        return
    need(j == late[0] and j >= 0 and answer == late[3], "incomparable questions")
    p = Project(row["seed"])
    try:
        c, _, d, extra, pool, _ = prepare(p)
        incoming = dict(d, letter=p.refer(pool[0]))
        paths, outcomes, analysis = {}, {}, {}
        for k, rule in (("F", full), ("L", late)):
            def take(y):
                need(y == answer, "different answer")
                return pool[rule[4]]
            path = inquiry(p, incoming, extra, mode, c, lambda _: j, take)
            h = end(p, c, mode, path, both=False)
            z = record(path, h)
            need(z == stored(event, "full" if k == "F" else "late"), "reproduction failed")
            paths[k] = path
            outcomes[k+k] = z
        words = list(p.words)
        if row["seed"] in (1307001, 1307028, 1307030, 1307036) and mode == "split":
            analysis = {k: describe(p, path, words) for k, path in paths.items()}

        for k, other in (("F", "L"), ("L", "F")):
            e = paths[k]["E"]
            for tag, word in (("0", e["selected"]), (other, paths[other]["E"]["letter"])):
                follow = dict(E=e, **p.finish(e["end"], words[word], mode, c, extra))
                h = end(p, c, mode, follow, both=False)
                outcomes[k+tag] = record(follow, h)
        a, b = outcomes["FF"], outcomes["LL"]
        counters = groups.setdefault(row["kind"], dict(same=Counter(), comparisons={}))
        same = counters["same"]
        same["n"] += 1
        same["bytes"] += int(paths["F"]["E"]["letter"] == paths["L"]["E"]["letter"])
        same["Eaction"] += int(a["E"][0] == b["E"][0])
        same["Ecost"] += int(a["E"][3] == b["E"][3])
        same["Eend"] += int(a["E"][2] == b["E"][2])
        for k in ("F", "G", "H", "report", "end"):
            same[k] += int(a[k] == b[k])
        same["Gobs"] += int(a["G"] and b["G"] and a["G"][:2] == b["G"][:2] or
                            a["G"] is b["G"] is None)
        same["Hobs"] += int(a["H"] and b["H"] and a["H"][:2] == b["H"][:2] or
                            a["H"] is b["H"] is None)
        for tag, start, final in (("actual", "LL", "FF"), ("atLateCash", "LL", "LF"),
                                  ("moveCash", "LF", "FF"), ("atFullCash", "FL", "FF"),
                                  ("moveCashFirst", "LL", "FL"), ("lateContent", "L0", "LL"),
                                  ("fullContent", "F0", "FF")):
            add_stats(counters["comparisons"].setdefault(tag, Counter()),
                      outcomes[start], outcomes[final])
        if analysis:
            return dict(seed=row["seed"], j=j, answer=answer, versions=analysis,
                        consequences=outcomes)
    finally:
        close(p)


def run(rows):
    groups, examples = {}, []
    for row in rows:
        if not row.get("opened"):
            continue
        for mode in SITES:
            z = cross(row, mode, groups)
            if z:
                examples.append(z)
    need(sum(v["same"]["n"] for v in groups.values()) == 477, "different sample")
    return dict(groups=groups, examples=examples)


if __name__ == "__main__":
    print(json.dumps(run(read(HERE/"trials.jsonl.gz")[1]), indent=2, allow_nan=False))
