"""Post hoc audit of the published review histories, without training or resampling."""
import gzip
import hashlib
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "flourishing"
PAIRS = list(combinations(range(4), 2))


def require(condition, *context):
    if not condition:
        raise ValueError(context)


def load(name, digest):
    data = (ROOT / name).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, name)
    return json.loads(gzip.decompress(data))


def reachable(plan, lost):
    """People are linked if they share a surviving site, directly or by relay."""
    sites = [{i, j} - {lost} for i, j in enumerate(plan)]
    linked = {(i, i) for i in range(4)}
    linked.update((i, j) for i, j in product(range(4), repeat=2) if sites[i] & sites[j])
    for k in range(4):
        linked |= {(i, j) for i, j in product(range(4), repeat=2)
                   if (i, k) in linked and (k, j) in linked}
    return linked.intersection(PAIRS)


def check():
    ref = "e8124726dba163a0f1e2727f9a948fac0371bcc1269eba48d1570928b3302893"
    raw = load("permute.json.gz", ref)
    audit = load("revisit.json.gz", "128a7a94b29146be0f8a36c10022be4103f72c6f4f9cbfc9fe49c03604363c21")
    require(audit["source"] == ref, "source")
    starts = {arm: set() for arm in ("fixed", "old", "new")}
    passed = {arm: set() for arm in starts}
    for seed, t, r in zip(range(40, 56), raw["trials"], audit["trials"], strict=True):
        require(t["seed"] == r["seed"] == seed, seed)
        require(list(map(tuple, t["pairs"])) == PAIRS, "pair order")
        for first, b, block in zip(range(4), t["blocks"], r["blocks"], strict=True):
            require(b["lost"] == block["lost"] == first, seed, first)
            carried = {tuple(x["pair"]) for x in b["arrivals"]}
            for arm in starts:
                plan = [1, 2, 3, 0] if arm == "fixed" else b[arm]
                seen, hits = set(), set()
                for lost in range(4):
                    for pair in reachable(plan, lost) & carried:
                        k = PAIRS.index(pair)
                        if t["continued"][k]["extra"]["end"] < 320:
                            continue
                        case = (lost, *pair)
                        seen.add(case)
                        result = r["results"][k]
                        both = all(result[w]["passed"] for w in ("mix", "mixflip"))
                        require(result["both"] == both, seed, pair)
                        if both:
                            hits.add(case)
                saved = block["arms"][arm]
                require(len(seen) == saved["counts"].get("funded", 0), seed, first, arm)
                require(hits == set(map(tuple, saved["hits"])), seed, first, arm)
                starts[arm].update((seed, first, *x) for x in seen)
                passed[arm].update((seed, first, *x) for x in hits)
    return starts, passed, raw["trials"][5]


def compare(starts, passed):
    def rate(arm, omit):
        def count(rows):
            return sum(x[0] != omit for x in rows)
        return Fraction(count(passed[arm]), count(starts[arm]))

    expected = {"fixed": (724, 784), "old": (480, 516), "new": (448, 474)}
    for arm, counts in expected.items():
        require((len(passed[arm]), len(starts[arm])) == counts, arm)
        distinct = {(seed, i, j) for seed, _, _, i, j in starts[arm]}
        require(len(distinct) == {"fixed": 65, "old": 62, "new": 58}[arm], arm)
        print(arm, "distinct seed-pair combinations", len(distinct))
    for arm in ("fixed", "old"):
        better = [i for i in range(40, 56) if rate("new", i) > rate(arm, i)]
        print("new rate higher than", arm, "after omitting any one of", better)
        require(set(range(40, 56)) - set(better) == ({52} if arm == "old" else set()), arm)
    for arm, n in (("fixed", 48), ("old", 36), ("new", 0)):
        require(sum(x[0] == 45 for x in passed[arm]) == n
                and sum(x[0] == 45 for x in starts[arm]) == n, arm, 45)
        print("seed 45", arm, "starts and passes", n)
    require((len(passed["new"] - passed["old"]), len(passed["old"] - passed["new"]))
            == (77, 109), "paired gains and losses")


def one_notice(t):
    """New finite question. Counts are possible individual reviews, not joint executions."""
    require(t["seed"] == 45, "history")
    base = (2, 3, 0, 1)
    funds = [c["extra"]["end"] for c in t["continued"]]
    require(funds == [320, 256, 320, 352, 288, 352], funds)
    ready = {pair for pair, n in zip(PAIRS, funds) if n >= 320}
    require([a["pair"] for a in t["blocks"][0]["arrivals"]] == [[0, 2]], "first loss 0")
    for b in t["blocks"][1:]:
        require(set(tuple(a["pair"]) for a in b["arrivals"]) == set(PAIRS)
                and tuple(b["new"]) == base, "scope")
    choices = [sorted(set(range(4)) - {i}) for i in range(4)]
    counts = {}
    for f in product(*choices):
        counts[f] = tuple(len(ready & reachable(f, lost)) for lost in range(4))
    single = {}
    groups = ({0, 2}, {1, 3})
    all_four = []
    for f, row in counts.items():
        changed = [i for i in range(4) if f[i] != base[i]]
        if len(changed) == 1:
            i = changed[0]
            single[i, f[i]] = row
            require(row == tuple(2 if d == i else 0 if d == f[i] else 4
                                 for d in range(4)), f, row)
        if min(row) == 4:
            all_four.append(len(changed))
            if len(changed) == 2:
                require(all(set(changed) & group for group in groups), f)
    require(counts[base] == (0, 0, 0, 0) and len(single) == 8, "single change")
    require(len(counts) == 81 and sorted(all_four) == [2, 2, 2, 2, 4, 4], "all schedules")
    require(counts[1, 3, 0, 2] == (4, 4, 4, 4), "two changes")
    # Reveal the requesting pair before choosing the route. The weaker notice now suffices.
    for pair, side in product(ready, groups):
        i, = set(pair) & side
        j, = set(pair) - side
        plan = list(base)
        plan[i] = j
        require(all(pair in reachable(plan, d) for d in side), pair, side)
    print("one change", single)
    # No change always scores zero, so it cannot improve the max over single changes.
    # Each pre-decision signal needs one common action for every loss in its cell.
    def guarantee(cells):
        return min(max(min(row[d] for d in cell) for row in single.values()) for cell in cells)

    values = [guarantee(cells) for cells in [
        ((0, 1, 2, 3),), ((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]]
    require(values == [0, 4, 2, 4], values)
    print("worst case with at most one change, no notice, 01/23, 02/13, 03/12:", values)


if __name__ == "__main__":
    starts, passed, trial = check()
    for arm in starts:
        require(starts[arm] <= starts["fixed"], arm)
        require(passed[arm] == starts[arm] & passed["fixed"], arm)
        print(arm, len(passed[arm]), "/", len(starts[arm]))
    print("excluded relative to fixed", len(passed["fixed"] - passed["new"]),
          "passed out of", len(starts["fixed"] - starts["new"]))
    compare(starts, passed)
    one_notice(trial)
