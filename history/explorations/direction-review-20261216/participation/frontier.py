"""Exact price of a word on two actual receipt tables, under 24 common renamings.

A world assigns one of four distinct receipts to each key. The issued word must
be obtainable from the old receipts. Consumers can have different questions.
Costs count NEW original receipts, not the length of a string or CPU time.
"""

from functools import lru_cache
from itertools import combinations, product
import json

from decisions import result
from heir import audit_letter
from paid import canonical, require, verify_source
from pursuit import NAMES, row
from retrospect import load

PIN = "76453db2b2420e02dcfc27e0ca13bbdc35c5978cbaddda2f7b008bc6c9fa7735"
ALL = (1 << len(NAMES)) - 1
KEYS = (0, 1, 2, 3)
BOTH = frozenset(("harm", "flip"))


def signal(r, old=False):
    """Classification from receipts alone. No environment name."""
    action, _, _, q = r
    if old:
        if action == "retire" and max(q["keep"], q["flip"]) < q["retire"]:
            return "harm"
    elif audit_letter(r)[0] == "counterexample":
        return "harm"
    if action == "flip" and q["flip"] > max(q["keep"], q["retire"]):
        return "flip"
    return "other"


def actual_tables():
    verify_source("WORDS.zh.md", PIN)
    stored = load("pursuit")
    t = next(t for t in stored["trials"] if t["seed"] == 206)
    fresh = [row(r) for r in t["records"]]
    from appeal import prefix

    past = load("readback")["trials"][0]
    require(
        past["seed"] == 120 and stored["history"]["receipts"] == [[120, i] for i in range(1, 8, 2)],
        "not the receipts that were bought",
    )
    old = [row(prefix(past, "BBB", [j])) for j in range(1, 8, 2)]
    require([signal(r, True) for r in old] == [signal(r) for r in fresh], "different match")
    for table in (old, fresh):
        require(len(set(map(canonical, table))) == 4, "indistinguishable responses")
    return old, fresh


def support(n):
    return [i for i in range(len(NAMES)) if n & (1 << i)]


def enumerate_families(new):
    """Each bit set marks the worlds where ONE plan obtains all its evidence.
    Revisiting a key gives exactly the same response. Failing leaves can be
    extended arbitrarily, so fresh-key trees to depth n suffice for coverage.
    """
    labels = [signal(r) for r in new]
    require(all(labels.count(x) == 1 for x in BOTH), "expected unique targets")
    keys = {label: labels.index(label) for label in BOTH}
    bits = {
        (j, y): sum(1 << i for i, w in enumerate(NAMES) if w[y] == j)
        for j, y in product(KEYS, repeat=2)
    }

    @lru_cache(None)
    def walk(live, remaining, goals, n):
        if not goals:
            return {live}
        if len(goals) > n:
            return {0}
        wins = set()
        for j in remaining:
            children = [
                walk(live & bits[j, y], remaining - {j}, goals - {y}, n - 1)
                for y in KEYS
                if live & bits[j, y]
            ]
            for masks in product(*children):
                wins.add(sum(masks))  # different readings have disjoint supports
        return wins

    def plans(targets, n, adaptive):
        goals = frozenset(keys[t] for t in targets)
        if adaptive:
            return walk(ALL, frozenset(KEYS), goals, n) - {0}
        return {
            sum(1 << i for i, w in enumerate(NAMES) if all(w[y] in seq for y in goals))
            for seq in combinations(KEYS, n)
        } - {0}

    return plans


def exact_cover(family, upper=None, lower=1):
    """The encoder selects a covering word. Try every shorter length first."""
    if not family:
        return None
    masks = sorted(family, key=lambda m: (-m.bit_count(), m))
    best = masks[0].bit_count()
    bound = max(lower, (24 + best - 1) // best)
    if upper is not None and bound >= len(upper):
        return upper
    index = {i: [m for m in masks if m >> i & 1] for i in range(24)}

    @lru_cache(None)
    def complete(rest, n):
        if not rest:
            return ()
        if rest.bit_count() > best * n:
            return None
        point = (rest & -rest).bit_length() - 1
        seen = set()
        for m in index[point]:
            rem = rest & ~m
            if rem in seen:
                continue
            seen.add(rem)
            other = complete(rem, n - 1)
            if other is not None:
                return (m, *other)
        return None

    for count in range(bound, len(upper) if upper is not None else 25):
        hit = complete(ALL, count)
        if hit:
            return hit
    return upper


def tables(new):
    plans = enumerate_families(new)
    answers = {}
    for n in range(5):
        for mode in ("fixed", "adaptive"):
            adaptive = mode == "adaptive"
            found = {}
            for name, task in (
                ("harm", {"harm"}),
                ("flip", {"flip"}),
                ("joint", BOTH),
                ("either", None),
            ):
                static = answers[n, "fixed", name] if adaptive else None
                if task is not None:
                    family = plans(task, n, adaptive)
                    found[name] = family
                    answer = exact_cover(family, static)
                else:
                    one = answers[n, mode, "harm"]
                    if one is None or (static and len(static) == len(one)):
                        answer = static  # solving either includes solving the first one
                    else:
                        family = {a & b for a in found["harm"] for b in found["flip"] if a & b}
                        answer = exact_cover(family, static, len(one))
                answers[n, mode, name] = answer
    return answers


def deliver(old, cover):
    """Real encoder: ordered old receipt bytes are the only lookup key."""
    codebook = {}
    for i, w in enumerate(NAMES):
        memory = tuple(canonical(old[w.index(j)]) for j in KEYS)
        code = next(k for k, m in enumerate(cover) if (m >> i) & 1)
        require(codebook.setdefault(memory, code) == code, "encoder used a hidden index")
    boxes = [[] for _ in cover]
    for i, w in enumerate(NAMES):
        memory = tuple(canonical(old[w.index(j)]) for j in KEYS)
        boxes[codebook[memory]].append(i)
    require(all(boxes), "unused words")
    return boxes


def menu(new, group, n, goal, authority=True):
    """Finite menu from the actual new receipt rows. An assertion requires proof."""
    obligations = BOTH if goal == "joint" else {goal}
    rows, ids = [], {}

    def state(i, held):
        key = (i, held)
        if key in ids:
            return ids[key]
        idx = ids[key] = len(rows)
        win = authority and obligations <= held
        entry = dict(accept=["file"] if win else [], step={})
        rows.append(entry)
        for j in KEYS:
            r = new[NAMES[i].index(j)]
            to = state(i, held | (obligations & {signal(r)}))
            entry["step"][str(j)] = [[to, canonical(r).decode().strip(), True]]
        return idx

    start = [state(i, frozenset()) for i in group]
    return dict(start=start, rows=rows, limit=n, probes=list(map(str, KEYS)), replies=["file"])


def run():
    old, new = actual_tables()
    covers = tables(new)
    score, words = {}, {}
    for (n, mode, name), answer in covers.items():
        score.setdefault(mode, {}).setdefault(name, []).append(len(answer) if answer else None)
        if not answer:
            continue
        boxes = deliver(old, answer)
        words[f"{mode}.{name}.{n}"] = boxes
        if mode == "adaptive":
            for group in boxes:
                for q in sorted(BOTH) if name == "either" else [name]:
                    require(
                        result(menu(new, group, n, q))["possible"], "bad decoder", mode, n, name
                    )
    return dict(score=score, words=words)


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
