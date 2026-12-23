#!/usr/bin/env python3
"""Runner for supply-swap-audit-v1. Read PROTOCOL.md first.

Pure standard library, one process. Planned seeds run only through
`block NAME`, which first checks every hash in FREEZE-SPEC.json.

    python3 -B supply_audit.py block A1      one block, writes raw/A1.json
    python3 -B supply_audit.py summarize     needs all blocks, applies the rules
    python3 -B supply_audit.py freeze        writes FREEZE-SPEC.json (once)
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import itertools
import json
import math
from pathlib import Path
import platform
import random
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

import wm3_original as W  # noqa: E402

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
LOCKED = ["PROTOCOL.md", "wm3_original.py", "supply_audit.py", "test_supply_audit.py"]

REL_TOL = 1e-9  # two computed losses or distances closer than this count as equal
ITERS = W.CONSTANTS["KMEANS_ITERS"]
SMALL, MIDDLE, LARGE = 6, 60, 300  # restarts; 6 is what WM3 used
SECOND_STEP_RESTARTS_A = LARGE
BAR = 0.85
CONTROL_BAR = 0.15
FRESH_BAR = 0.95
LABEL_BAR = 20
FOLLOW_BAR, NOT_FOLLOW_BAR, CHANGE_BAR = 32, 8, 8
EASIER_BAR = 12  # more worlds, of 60, in which 6 restarts found a best first grouping
BOOT_SEED, BOOT_N = 650001, 10_000

RATIOS = {"original": (1.6, 0.7), "1.25": (0.875, 0.7), "equal": (0.7, 0.7)}
_G = math.sqrt(1.25)
SIGHTS = {"equal": (0.7, 0.7), "b_louder": (0.7 * _G, 0.7 / _G), "c_louder": (0.7 / _G, 0.7 * _G)}
LOUD_A = 1.6

BLOCKS = {
    **{f"A{i + 1}": ("A", "equal", range(630001 + 5 * i, 630006 + 5 * i)) for i in range(24)},
    **{f"A{i + 25}": ("A", "original", range(630001 + 15 * i, 630016 + 15 * i)) for i in range(4)},
    **{f"A{i + 29}": ("A", "1.25", range(630001 + 15 * i, 630016 + 15 * i)) for i in range(4)},
    **{f"B{i + 1}": ("B", None, range(640001 + 8 * i, 640009 + 8 * i)) for i in range(5)},
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def close(x: float, y: float) -> bool:
    return abs(x - y) <= REL_TOL * max(abs(x), abs(y), 1e-6)


# ---------------------------------------------------------------- groupings


def nearest(x: list[float], centres: list[list[float]]) -> int:
    """The archived rule: the first of the closest centres."""
    return min(range(len(centres)), key=lambda v: W.sqdist(x, centres[v]))


def all_nearest(x: list[float], centres: list[list[float]]) -> list[int]:
    """Every centre that is closest, so that a tie is seen rather than rounded away."""
    dist = [W.sqdist(x, c) for c in centres]
    low = min(dist)
    return [k for k, d in enumerate(dist) if close(d, low)]


def loss_of(vecs: list[list[float]], centres: list[list[float]]) -> float:
    return sum(min(W.sqdist(v, c) for c in centres) for v in vecs)


def restart_log(vecs, k, rng, restarts):
    """The archived clustering, one restart at a time.

    Calling the archived function `restarts` times with restarts=1 on one random
    stream makes the same draws as one call with restarts=`restarts`. Keeping the
    log lets us see ties, and read 6 and 300 restarts from the same search.
    """
    log = []
    for _ in range(restarts):
        centres = W.kmeans_fit(vecs, k, rng, restarts=1, iters=ITERS)
        log.append((loss_of(vecs, centres), centres))
    return log


def partition(vecs, centres) -> frozenset:
    groups: dict[int, list[int]] = {}
    for i, v in enumerate(vecs):
        groups.setdefault(nearest(v, centres), []).append(i)
    return frozenset(frozenset(g) for g in groups.values())


def best_groupings(vecs, log):
    """Every different grouping that shares the lowest loss in the log."""
    low = min(loss for loss, _ in log)
    found: dict[frozenset, dict] = {}
    for loss, centres in log:
        if close(loss, low):
            p = partition(vecs, centres)
            if p in found:
                found[p]["hits"] += 1
            else:
                found[p] = {"partition": p, "centres": centres, "loss": loss, "hits": 1}
    return list(found.values())


def settled(log) -> bool:
    """Whether the first and the second half of the restarts reach the same lowest loss."""
    half = len(log) // 2
    return close(min(loss for loss, _ in log[:half]), min(loss for loss, _ in log[half:]))


def by_value(objs, part) -> frozenset:
    groups: dict[int, list[int]] = {}
    for i, o in enumerate(objs):
        groups.setdefault(part(o), []).append(i)
    return frozenset(frozenset(g) for g in groups.values())


def group_means(vecs, groups) -> list[list[float]]:
    ordered = sorted(sorted(g) for g in groups)
    return [[sum(vecs[i][k] for i in g) / len(g) for k in range(len(vecs[0]))] for g in ordered]


def loss_of_groups(vecs, groups) -> float:
    ordered = sorted(sorted(g) for g in groups)
    return sum(W.sqdist(vecs[i], c) for g, c in zip(ordered, group_means(vecs, groups)) for i in g)


def equal_size_best(train, k: int) -> list[frozenset]:
    """All best groupings of `train` into k groups at exactly equal sizes.

    By the argument in PROTOCOL.md 1b a grouping is best exactly when the objects
    inside each group all share A or all share B. So no arithmetic is needed.
    """
    out = []
    groups: list[list[int]] = []

    def fits(i, g):
        cells = [train[j] for j in g] + [train[i]]
        return len({c[0] for c in cells}) == 1 or len({c[1] for c in cells}) == 1

    def place(i):
        if i == len(train):
            if len(groups) == k:
                out.append(frozenset(frozenset(g) for g in groups))
            return
        if len(groups) + len(train) - i < k:
            return
        for g in groups:
            if fits(i, g):
                g.append(i)
                place(i + 1)
                g.pop()
        if len(groups) < k:
            groups.append([i])
            place(i + 1)
            groups.pop()

    place(0)
    return out


# ------------------------------------------------------- the rest of WM3


def leftover(x, centres):
    c = centres[nearest(x, centres)]
    return [p - q for p, q in zip(x, c)]


def train_listener(rng, y_list, items):
    """The listener loop of the archived run_episode, taken out of it unchanged.

    `items` holds (first symbol, second symbol, index of the right answer).
    """
    d2 = W.CONSTANTS["D_RECEIVER"]
    lr, temp = W.CONSTANTS["LR"], W.CONSTANTS["TEMP"]
    u1 = [[rng.gauss(0.0, 0.05) for _ in range(d2)] for _ in range(W.CONSTANTS["V_SLOT1"])]
    u2 = [[rng.gauss(0.0, 0.05) for _ in range(d2)] for _ in range(W.CONSTANTS["V_SLOT2"])]
    for _ in range(W.CONSTANTS["EPOCHS"]):
        for v1, v2, t_idx in items:
            u1v, u2v = u1[v1], u2[v2]
            u_vec = [u1v[k] + u2v[k] for k in range(d2)]
            scores = [sum(u_vec[k] * yp[k] for k in range(d2)) for yp in y_list]
            probs = W.softmax(scores, temp=temp)
            for idx, yp in enumerate(y_list):
                coeff = probs[idx] - (1.0 if idx == t_idx else 0.0)
                if abs(coeff) > 1e-9:
                    step = lr * coeff
                    for k in range(d2):
                        delta = step * yp[k]
                        u1v[k] -= delta
                        u2v[k] -= delta
    return u1, u2


def pick(u1, u2, v1, v2, y_list) -> int:
    u_vec = [p + q for p, q in zip(u1[v1], u2[v2])]
    return max(range(len(y_list)), key=lambda i: sum(p * q for p, q in zip(u_vec, y_list[i])))


def messages(x, c1, c2):
    """All messages the sender could give for x, with weights that share ties evenly."""
    out = []
    firsts = all_nearest(x, c1)
    for v1 in firsts:
        rest = [p - q for p, q in zip(x, c1[v1])]
        seconds = all_nearest(rest, c2)
        for v2 in seconds:
            out.append((1.0 / (len(firsts) * len(seconds)), v1, v2))
    return out


def threaded_episode(seed: int) -> dict:
    """The archived episode rebuilt from the pieces above (test only)."""
    x_s, y_r, train, test = W.make_world(seed)
    rng = random.Random(seed + 999)
    pairs = [(a, b) for a in range(5) for b in range(5)]
    y_list = [y_r[p] for p in pairs]
    x_tr = [x_s[p] for p in train]
    first = restart_log(x_tr, 5, rng, SMALL)
    c1 = min(first, key=lambda e: e[0])[1]
    res = [leftover(x, c1) for x in x_tr]
    second = restart_log(res, 5, rng, SMALL)
    c2 = min(second, key=lambda e: e[0])[1]
    items = [(nearest(x, c1), nearest(leftover(x, c1), c2), pairs.index(p)) for p, x in zip(train, x_tr)]
    u1, u2 = train_listener(rng, y_list, items)

    def acc(objs):
        ok = 0
        for p in objs:
            v1 = nearest(x_s[p], c1)
            v2 = nearest(leftover(x_s[p], c1), c2)
            ok += pairs[pick(u1, u2, v1, v2, y_list)] == p
        return ok / len(objs)

    return {"train_acc": acc(train), "test_acc": acc(test)}


# ---------------------------------------------------------------- Part A


@contextmanager
def sizes(s_a: float, s_b: float):
    old = W.CONSTANTS["SCALE_A"], W.CONSTANTS["SCALE_B"]
    W.CONSTANTS["SCALE_A"], W.CONSTANTS["SCALE_B"] = s_a, s_b
    try:
        yield
    finally:
        W.CONSTANTS["SCALE_A"], W.CONSTANTS["SCALE_B"] = old


def score_grouping(seed, world, c1, shuffled=False) -> dict:
    """Second symbol and listener, given the first codebook. Second-step ties are averaged."""
    x_s, y_r, train, test = world
    pairs = [(a, b) for a in range(5) for b in range(5)]
    y_list = [y_r[p] for p in pairs]
    answer = list(range(25))
    if shuffled:
        random.Random(seed + 3999).shuffle(answer)
    x_tr = [x_s[p] for p in train]
    res = [leftover(x, c1) for x in x_tr]
    log = restart_log(res, 5, random.Random(seed + 1999), SECOND_STEP_RESTARTS_A)
    seconds = best_groupings(res, log)
    unseen = seen = 0.0
    split_messages = 0
    for g in seconds:
        c2 = g["centres"]
        items = [
            (nearest(x, c1), nearest(leftover(x, c1), c2), answer[pairs.index(p)])
            for p, x in zip(train, x_tr)
        ]
        u1, u2 = train_listener(random.Random(seed + 2999), y_list, items)

        def acc(objs):
            total = 0.0
            for p in objs:
                want = answer[pairs.index(p)]
                for w, v1, v2 in messages(x_s[p], c1, c2):
                    if pick(u1, u2, v1, v2, y_list) == want:
                        total += w
            return total / len(objs)

        unseen += acc(test) / len(seconds)
        seen += acc(train) / len(seconds)
        split_messages += sum(len(messages(x_s[p], c1, c2)) > 1 for p in test)
    return {
        "unseen": unseen,
        "train": seen,
        "second_step_best": len(seconds),
        "second_step_settled": settled(log),
        "unseen_objects_with_tied_message": split_messages / len(seconds),
    }


def part_a_world(seed: int, s_a: float, s_b: float, extras: bool = False) -> dict:
    with sizes(s_a, s_b):
        world = W.make_world(seed)
    x_s, _, train, _ = world
    x_tr = [x_s[p] for p in train]
    floor = (len(train) - 5) * min(s_a, s_b) ** 2
    by_a, by_b = by_value(train, lambda o: o[0]), by_value(train, lambda o: o[1])
    catalogue = set(equal_size_best(train, 5))
    mixed = len(catalogue - {by_a, by_b})
    log = restart_log(x_tr, 5, random.Random(seed + 999), LARGE)
    require(all(l >= floor * (1 - REL_TOL) for l, _ in log), f"seed {seed}: a loss lies below the floor of 1b")
    on_floor = [close(l, floor) for l, _ in log]
    allowed = catalogue if s_a == s_b else {by_a}

    cache: dict[frozenset, dict] = {}
    by_effort = {}
    for restarts in (SMALL, LARGE):
        rows = []
        for g in best_groupings(x_tr, log[:restarts]):
            p = g["partition"]
            at_floor = close(g["loss"], floor)
            require(not at_floor or p in allowed, f"seed {seed}: a grouping at the floor that 1b does not allow")
            if p not in cache:
                cache[p] = score_grouping(seed, world, g["centres"])
            kind = "A" if p == by_a else "B" if p == by_b else "mixed" if at_floor else "missed"
            rows.append({"kind": kind, "at_floor": at_floor, "hits": g["hits"], **cache[p]})
        n, hits = len(rows), sum(r["hits"] for r in rows)
        by_effort[str(restarts)] = {
            "at_floor": rows[0]["at_floor"],
            "unseen": sum(r["unseen"] for r in rows) / n,
            "unseen_weighted_by_hits": sum(r["unseen"] * r["hits"] for r in rows) / hits,
            "train": sum(r["train"] for r in rows) / n,
            "groupings": rows,
        }
    # At equal size, also score every best grouping there is, found by the search or not.
    every = []
    if s_a == s_b:
        for p in sorted(catalogue, key=lambda q: sorted(sorted(g) for g in q)):
            got = cache[p] if p in cache else score_grouping(seed, world, group_means(x_tr, p))
            every.append({
                "kind": "A" if p == by_a else "B" if p == by_b else "mixed",
                "unseen": got["unseen"], "second_step_settled": got["second_step_settled"],
            })
    out = {
        "seed": seed,
        "every_best_grouping": every,
        "tied": mixed > 0,
        "best_groupings_at_equal_size": len(catalogue),
        "mixed_best_groupings_at_equal_size": mixed,
        "restarts_at_floor": sum(on_floor),
        "first_restart_at_floor": on_floor.index(True) + 1 if any(on_floor) else None,
        "effort": by_effort,
    }
    if extras:  # the archived episode itself, and the check for leaks
        with sizes(s_a, s_b):
            as_is = W.run_episode(seed, "Arm2_FactorizedBottleneck")
        out["archived_episode_unseen"] = as_is["test_acc"]
        best = best_groupings(x_tr, log)[0]
        out["shuffled_unseen"] = score_grouping(seed, world, best["centres"], shuffled=True)["unseen"]
    return out


# ---------------------------------------------------------------- Part B

OBJECTS = [(a, b) for a in range(5) for b in range(5)]
PARTS = {"a": lambda o: o[0], "b": lambda o: o[1], "c": lambda o: (o[0] + o[1]) % 5}


def linked(train, f, g) -> bool:
    """All ten values of the two parts hang together through the training objects."""
    seen = {("f", f(train[0]))}
    grew = True
    while grew:
        grew = False
        for o in train:
            p, q = ("f", f(o)), ("g", g(o))
            if (p in seen) != (q in seen):
                seen |= {p, q}
                grew = True
    return len(seen) == 10


def part_b_world(seed: int, sight: str):
    """Same objects and same rotations for every sight; only the loudness changes."""
    s_b, s_c = SIGHTS[sight]
    rng = random.Random(seed)
    turn = W.rand_ortho(rng, 15)
    vec = {name: W.rand_ortho(rng, 5) for name in PARTS}
    while True:
        train = sorted(rng.sample(OBJECTS, 16))
        if (
            linked(train, PARTS["a"], PARTS["b"])
            and linked(train, PARTS["a"], PARTS["c"])
            and min(sum(o[0] == a for o in train) for a in range(5)) >= 2
        ):
            break
    size = {"a": LOUD_A, "b": s_b, "c": s_c}
    x = {}
    for o in OBJECTS:
        flat = [size[n] * v for n in "abc" for v in vec[n][PARTS[n](o)]]
        x[o] = W.matvec(turn, flat)
    return x, train


def label(weights: list[dict[int, float]]) -> tuple[str, dict[str, float]]:
    """Which part the second symbol follows. weights[i] maps symbols to shares for OBJECTS[i]."""
    agree = {}
    for name in "bc":
        table = [[0.0] * 5 for _ in range(5)]
        for o, w in zip(OBJECTS, weights):
            for symbol, share in w.items():
                table[symbol][PARTS[name](o)] += share
        agree[name] = max(sum(table[s][p[s]] for s in range(5)) for p in itertools.permutations(range(5)))
    hit = [n for n in "bc" if agree[n] >= LABEL_BAR - 1e-9]
    require(len(hit) < 2, "a code cannot follow both b and c")
    return (hit[0] if hit else "neither"), agree


def true_loss(vecs, objs, part) -> float:
    return loss_of_groups(vecs, by_value(objs, part))


def part_b_split(seed: int, sight: str, dice: int) -> dict:
    """Both codebooks from the input alone. WM3's split never uses the listener (1a)."""
    x, train = part_b_world(seed, sight)
    s_b, s_c = SIGHTS[sight]
    shift = 0 if dice == 1 else 500_000
    x_tr = [x[o] for o in train]
    floor = 11 * (s_b**2 + s_c**2)
    by_a = by_value(train, PARTS["a"])
    log1 = restart_log(x_tr, 5, random.Random(seed + 999 + shift), LARGE)
    cache = {}
    out = {}
    for restarts in (SMALL, LARGE):
        g1 = best_groupings(x_tr, log1[:restarts])[0]
        p, c1 = g1["partition"], g1["centres"]
        first_ok = p == by_a
        require(first_ok == close(g1["loss"], floor), f"seed {seed}: first step contradicts the argument in 5")
        if p not in cache:
            res = [leftover(v, c1) for v in x_tr]
            cache[p] = (c1, res, restart_log(res, 5, random.Random(seed + 1999 + shift), LARGE))
        c1, res, log2 = cache[p]
        rows = []
        for g2 in best_groupings(res, log2[:restarts]):
            weights = []
            for o in OBJECTS:
                w: dict[int, float] = {}
                for share, _, v2 in messages(x[o], c1, g2["centres"]):
                    w[v2] = w.get(v2, 0.0) + share
                weights.append(w)
            name, agree = label(weights)
            rows.append({"label": name, "agree": agree, "hits": g2["hits"]})
        out[str(restarts)] = {
            "first_symbol_is_a": first_ok,
            "loss2": min(l for l, _ in log2[:restarts]),
            "loss2_if_grouped_by_b": true_loss(res, train, PARTS["b"]),
            "loss2_if_grouped_by_c": true_loss(res, train, PARTS["c"]),
            "labels": sorted({r["label"] for r in rows}),
            "groupings": rows,
        }
    return out


def part_b_row(seed: int) -> dict:
    return {
        "seed": seed,
        "equal": {"dice1": part_b_split(seed, "equal", 1), "dice2": part_b_split(seed, "equal", 2)},
        "b_louder": part_b_split(seed, "b_louder", 1),
        "c_louder": part_b_split(seed, "c_louder", 1),
    }


# ---------------------------------------------------------------- reading


def interval(values: list[float]) -> list[float]:
    """95% bootstrap interval of the mean over worlds."""
    rng = random.Random(BOOT_SEED)
    n = len(values)
    means = sorted(sum(rng.choices(values, k=n)) / n for _ in range(BOOT_N))
    return [means[int(0.025 * BOOT_N)], means[int(0.975 * BOOT_N) - 1]]


def side(ci) -> str:
    return "above" if ci[0] >= BAR else "below" if ci[1] < BAR else "straddles"


def agreed(sides: list[str]) -> str:
    """Tied worlds count as above or below only if all four readings say so."""
    return sides[0] if len(set(sides)) == 1 else "straddles"


READ_A = {
    "not_needed": "The size gap was not needed.",
    "tie_breaker": "The gap was needed only as a tie-breaker, in worlds whose input leaves several equally good first groupings.",
    "tied_undecided": "The gap was not needed in untied worlds. Its role in tied worlds is undecided.",
    "search": "This learner needed the gap within 300 restarts, because it did not find the best grouping. We do not say the information was missing.",
    "later_step": "The failure lies after the first symbol. By 1c the gap cannot cause it, so compare with ratio 1.6/0.7 on the same worlds and look for an error.",
    "undecided": "Undecided. Report it. Add no seeds.",
}
EASIER = "It made the search easier."


def read_a(u: str, t: str, untied_imperfect: int, untied_search: int) -> str:
    if u == "above":
        return {"above": "not_needed", "below": "tie_breaker", "straddles": "tied_undecided"}[t]
    if u == "straddles":
        return "undecided"
    return "search" if 2 * untied_search > untied_imperfect else "later_step"


READ_LOUD = {
    "follows": "What the learner sees decides its second split, once one part stands out even by 1.25.",
    "mixed": "Mixed. The worlds that did not follow are sorted below. Only the third kind says that sight favours something other than the louder part.",
    "does not follow": "Does not follow. The worlds that did not follow are sorted below. Only the third kind says that sight favours something other than the louder part.",
}


def read_follow(count: int) -> str:
    return "follows" if count >= FOLLOW_BAR else "does not follow" if count <= NOT_FOLLOW_BAR else "mixed"


def loud_failure(row: dict, part: str) -> str | None:
    """None if the second symbol follows `part`, otherwise the kind of failure."""
    if row["labels"] == [part] and row["first_symbol_is_a"]:
        return None
    if not row["first_symbol_is_a"]:
        return "first symbol not a"
    goal = row[f"loss2_if_grouped_by_{part}"]
    if row["loss2"] > goal and not close(row["loss2"], goal):
        return "search"
    return "another grouping fits as well or better"


READ_DICE = {
    "search": "The search did not settle, so the dice show through. This says nothing about whether the experience was enough to decide.",
    "open": "Several groupings fit the input equally well and the private dice chose among them.",
    "settled": "The particular objects met settle the choice, more than the dice do.",
    "settled_neither": "The dice change little, but in most worlds the second symbol follows neither part. No clean second split formed.",
}


def dice_kind(one: dict, two: dict) -> str:
    """How two private dice compare in one world with b and c equally loud."""
    if one["labels"] == two["labels"] and len(one["labels"]) == 1:
        return "settled"
    if not (one["first_symbol_is_a"] and two["first_symbol_is_a"]):
        return "search"
    return "open" if close(one["loss2"], two["loss2"]) else "search"


def read_dice(kinds: list[str]) -> str:
    changed = [k for k in kinds if k != "settled"]
    if len(changed) < CHANGE_BAR:
        return "settled"
    return "search" if 2 * changed.count("search") > len(changed) else "open"


def mean(values):
    return sum(values) / len(values) if values else None


def summarize_a(equal, original, mild) -> dict:
    out: dict = {"worlds_at_equal_size": len(equal)}
    groups = {"untied": [r for r in equal if not r["tied"]], "tied": [r for r in equal if r["tied"]]}
    sides = {}
    for name, rows in groups.items():
        big = [r["effort"][str(LARGE)] for r in rows]
        small = [r["effort"][str(SMALL)] for r in rows]
        scores = [e["unseen"] for e in big]
        hits = [e["unseen_weighted_by_hits"] for e in big]
        whole = [mean([g["unseen"] for g in r["every_best_grouping"]]) for r in rows]
        # The same, without groupings whose second step may have stopped too early.
        calm = [mean(v) for r in rows if (v := [g["unseen"] for g in r["every_best_grouping"] if g["second_step_settled"]])]
        gain = [b["unseen"] - s["unseen"] for b, s in zip(big, small)]
        ci, ci_hits, ci_whole, ci_gain = interval(scores), interval(hits), interval(whole), interval(gain)
        ci_calm = interval(calm) if calm else [0.0, 1.0]
        four = [side(ci), side(ci_hits), side(ci_whole), side(ci_calm)]
        sides[name] = agreed(four) if name == "tied" else four[0]
        kinds = [g for e in big for g in e["groupings"]]
        imperfect = [e for e in big if e["unseen"] < 1 - 1e-9]
        every_mixed = [g for r in rows for g in r["every_best_grouping"] if g["kind"] == "mixed"]
        mixed_calm = [g for g in every_mixed if g["second_step_settled"]]
        out[name] = {
            "worlds": len(rows),
            "mean_unseen_300": mean(scores), "interval_300": ci, "against_bar": sides[name],
            "mean_unseen_300_weighted_by_hits": mean(hits), "interval_300_weighted_by_hits": ci_hits,
            "mean_unseen_every_best_grouping": mean(whole), "interval_every_best_grouping": ci_whole,
            "mean_unseen_settled_only": mean(calm), "interval_settled_only": ci_calm, "worlds_settled_only": len(calm),
            "four_readings": four,
            "mean_unseen_6": mean([e["unseen"] for e in small]),
            "gain_300_over_6": mean(gain), "gain_interval": ci_gain,
            "search_effort_matters": mean(gain) >= 0.15 and ci_gain[0] > 0,
            "imperfect_300": len(imperfect), "imperfect_from_search": sum(not e["at_floor"] for e in imperfect),
            "mean_unseen_by_kind": {k: mean([g["unseen"] for g in kinds if g["kind"] == k]) for k in ("A", "B", "mixed", "missed")},
            "count_by_kind": {k: sum(g["kind"] == k for g in kinds) for k in ("A", "B", "mixed", "missed")},
            "every_best_grouping_mean_by_kind": {
                k: mean([g["unseen"] for r in rows for g in r["every_best_grouping"] if g["kind"] == k]) for k in ("A", "B", "mixed")},
            "mixed_groupings_scored": len(every_mixed),
            "mixed_groupings_not_settled": len(every_mixed) - len(mixed_calm),
            "mixed_mean_settled_only": mean([g["unseen"] for g in mixed_calm]),
            "mean_lowest_grouping": mean([min(g["unseen"] for g in e["groupings"]) for e in big]),
            "mean_highest_grouping": mean([max(g["unseen"] for g in e["groupings"]) for e in big]),
        }
    un = out["untied"]
    key = read_a(sides["untied"], sides["tied"], un["imperfect_300"], un["imperfect_from_search"])
    out["reading"] = {"key": key, "say": READ_A[key]}
    out["share_tied"] = len(groups["tied"]) / len(equal)
    out["overall_mean_decides_nothing"] = mean([r["effort"][str(LARGE)]["unseen"] for r in equal])

    def found(rows):
        first = [r["first_restart_at_floor"] for r in rows]
        return {
            "worlds": len(rows),
            "mean_share_of_restarts_at_floor": mean([r["restarts_at_floor"] / LARGE for r in rows]),
            **{f"found_within_{n}": sum(f is not None and f <= n for f in first) for n in (SMALL, MIDDLE, LARGE)},
        }

    out["search"] = {
        "original": found(original), "1.25": found(mild), "equal_first_60_worlds": found(equal[:60]),
        "equal_untied": found(groups["untied"]), "equal_tied": found(groups["tied"]),
    }
    more = out["search"]["original"]["found_within_6"] - out["search"]["equal_first_60_worlds"]["found_within_6"]
    out["gap_made_search_easier"] = more >= EASIER_BAR
    if key == "not_needed" and more >= EASIER_BAR:
        out["reading"]["say"] += " " + EASIER
    out["other_ratios_mean_unseen_300"] = {
        n: mean([r["effort"][str(LARGE)]["unseen"] for r in rows]) for n, rows in (("original", original), ("1.25", mild))
    }
    out["fresh_worlds_archived_episode"] = mean([r["archived_episode_unseen"] for r in original])
    out["fresh_worlds_ok"] = out["fresh_worlds_archived_episode"] >= FRESH_BAR
    out["shuffled_control"] = mean([r["shuffled_unseen"] for r in original])
    out["void"] = out["shuffled_control"] > CONTROL_BAR
    return out


def summarize_b(rows) -> dict:
    out: dict = {"worlds": len(rows)}
    for effort in (str(SMALL), str(LARGE)):
        fails: dict[str, int] = {}
        followed = 0
        for r in rows:
            kinds = [loud_failure(r["b_louder"][effort], "b"), loud_failure(r["c_louder"][effort], "c")]
            followed += kinds == [None, None]
            for k in kinds:
                if k:
                    fails[k] = fails.get(k, 0) + 1
        verdict = read_follow(followed)
        pairs = [(r["equal"]["dice1"][effort], r["equal"]["dice2"][effort]) for r in rows]
        kinds = [dice_kind(a, b) for a, b in pairs]
        changed = [(a, b) for (a, b), k in zip(pairs, kinds) if k != "settled"]
        settled = [a for (a, _), k in zip(pairs, kinds) if k == "settled"]

        def cheaper(e):
            b, c = e["loss2_if_grouped_by_b"], e["loss2_if_grouped_by_c"]
            return "tie" if close(b, c) else "b" if b < c else "c"

        key = read_dice(kinds)
        if key == "settled" and 2 * sum(e["labels"] == ["neither"] for e in settled) > len(settled):
            key = "settled_neither"
        out[effort] = {
            "louder_part": {"worlds_following_both_ways": followed, "verdict": verdict, "failures_by_kind": fails,
                            "largest_kinds": sorted(k for k in fails if fails[k] == max(fails.values())),
                            "say": READ_LOUD[verdict]},
            "equal_loudness": {
                "counts": {k: kinds.count(k) for k in ("settled", "search", "open")},
                "changes_between_b_and_c": sum("neither" not in a["labels"] + b["labels"] for a, b in changed),
                "changes_involving_neither": sum("neither" in a["labels"] + b["labels"] for a, b in changed),
                "settled_labels": {k: sum(e["labels"] == [k] for e in settled) for k in ("b", "c", "neither")},
                "settled_on_the_cheaper_true_part": sum(e["labels"] == [cheaper(e)] for e in settled),
                "first_symbol_not_a": sum(not e["first_symbol_is_a"] for p in pairs for e in p),
                "key": key, "say": READ_DICE[key],
            },
        }
    out["decides"] = f"the {LARGE}-restart entry; the {SMALL}-restart entry only shows WM3's own effort"
    return out


# ---------------------------------------------------------------- command line


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_freeze() -> None:
    path = HERE / "FREEZE-SPEC.json"
    require(not RAW.exists(), "planned blocks already exist; a changed file is now a deviation, not a new freeze")
    spec = {
        "suite": "supply-swap-audit-v1",
        "provenance": "author-built-synthetic",
        "planned_seeds": {k: [v[2][0], v[2][-1]] for k, v in BLOCKS.items()},
        "source": {"tag": W.SOURCE_TAG, "path": W.SOURCE_PATH, "sha256": W.SOURCE_SHA256},
        "locked_files": {n: {"bytes": (HERE / n).stat().st_size, "sha256": sha256(HERE / n)} for n in LOCKED},
    }
    path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")


def verify_freeze() -> str:
    path = HERE / "FREEZE-SPEC.json"
    spec = json.loads(path.read_text(encoding="utf-8"))
    require(sorted(spec["locked_files"]) == sorted(LOCKED), "the freeze does not cover the expected files")
    for name, entry in spec["locked_files"].items():
        require(sha256(HERE / name) == entry["sha256"], f"{name} changed after the freeze")
    return sha256(path)


def run_block(name: str) -> None:
    frozen = verify_freeze()
    target = RAW / f"{name}.json"
    require(not target.exists(), f"{target.name} exists; one pass only")
    part, ratio, seeds = BLOCKS[name]
    start = time.monotonic()
    if part == "A":
        rows = [part_a_world(s, *RATIOS[ratio], extras=ratio == "original") for s in seeds]
    else:
        rows = [part_b_row(s) for s in seeds]
    RAW.mkdir(exist_ok=True)
    body = {
        "block": name, "ratio": ratio, "seeds": list(seeds), "freeze_sha256": frozen,
        "python": platform.python_version(), "seconds": round(time.monotonic() - start, 1), "rows": rows,
    }
    target.write_text(json.dumps(body, indent=1) + "\n", encoding="utf-8")
    print(f"{name}: {len(rows)} worlds, {body['seconds']} s")


def summarize() -> None:
    frozen = verify_freeze()
    missing = [n for n in BLOCKS if not (RAW / f"{n}.json").exists()]
    require(not missing, f"blocks missing: {missing}")
    data = {}
    for n, (_, ratio, seeds) in BLOCKS.items():
        body = json.loads((RAW / f"{n}.json").read_text(encoding="utf-8"))
        require(body["freeze_sha256"] == frozen, f"{n} was run under another freeze")
        require(body["seeds"] == list(seeds) and body["ratio"] == ratio, f"{n} has the wrong seeds or ratio")
        require([r["seed"] for r in body["rows"]] == list(seeds), f"{n} has missing rows")
        data[n] = body["rows"]

    def rows(part, ratio):
        return sum((data[n] for n, (p, r, _) in BLOCKS.items() if (p, r) == (part, ratio)), [])

    result = {
        "suite": "supply-swap-audit-v1", "provenance": "author-built-synthetic", "freeze_sha256": frozen,
        "part_a": summarize_a(rows("A", "equal"), rows("A", "original"), rows("A", "1.25")),
        "part_b": summarize_b(rows("B", None)),
    }
    if result["part_a"]["void"]:
        result["VOID"] = "The shuffled control is above 0.15: the scoring leaks, and nothing in Part A is read."
    text = json.dumps(result, indent=2)
    (HERE / "RESULTS.json").write_text(text + "\n", encoding="utf-8")
    print(text)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("block").add_argument("name", choices=list(BLOCKS))
    sub.add_parser("summarize")
    sub.add_parser("freeze")
    args = ap.parse_args()
    if args.cmd == "block":
        run_block(args.name)
    elif args.cmd == "summarize":
        summarize()
    else:
        write_freeze()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
