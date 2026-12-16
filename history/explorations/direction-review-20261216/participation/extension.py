"""Open a question not included in the original decision contracts.

The old desk knows an authorized record. The next reader gets a word and
some actually observed data. Generate a new question from the distinctions
this interface discards. No assumption that every distinction is desirable.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations
import sys

from paid import Book, CHECKS, archive, inherited, require, verify_source, wire
from challenge import EVENTS, LOSS, PAIR, PLAN, outgoing
from frontier import actual_tables
from pursuit import NAMES, row

PIN = "6146190b37e31724426b442cc1e8a52690a7993c95b7b63cfad0fb11025182bb"
EDGES = ((0, 1), (1, 2), (2, 0))
FILES = tuple(permutations("ABCD"))


def refine(records, public, entitled):
    """The least refinement preserving the old word and every answer
    computed from the entitled record. A collision yields a new *test*.
    Public and entitled views may have arbitrary hashable projectors.
    """
    groups, updated = defaultdict(list), defaultdict(list)
    for i, item in enumerate(records):
        w, info = public(item), tuple(entitled(item))
        groups[w].append(i)
        updated[w, info].append(i)
    collisions = []
    for group in groups.values():
        for i, j in combinations(group, 2):
            a, b = tuple(entitled(records[i])), tuple(entitled(records[j]))
            for k, (x, y) in enumerate(zip(a, b, strict=True)):
                if x != y:
                    collisions.append(dict(pair=(i, j), column=k, test=x, alternative=y))
                    break
    return dict(old=len(groups), needed=len(updated), collisions=collisions)


def targets(w):
    return w.index("A"), w.index("B")


def edge(w):
    hits = [k for k, (i, j) in enumerate(EDGES) if targets(w) in ((i, j), (j, i), (i, 3), (3, j))]
    require(len(hits) == 1, "broken address book")
    return hits[0]


def visible(y):
    return y if y in ("A", "B") else "*"


def recover(word, inspect):
    """Restore four labels in two queries given a faithful, distinguishable address desk."""
    first = inspect(3)
    possibilities = [w for w in FILES if edge(w) == word and w[3] == first]
    for j in range(3):
        if len(set(w[j] for w in possibilities)) == len(possibilities):
            other = inspect(j)
            matches = [w for w in possibilities if w[j] == other]
            require(len(matches) == 1, "unknown alignment")
            return matches[0]
    raise ValueError("insufficient observations")


def query(word, goal, check):
    i, j = EDGES[word]
    if goal == "B":
        i, j = j, i
    a = check(i)
    if a == goal:
        return i
    to = 3 if a == "*" else j
    return to if check(to) == goal else None


def inspect_pair(word, fetch):
    pair = EDGES[word]
    seen = {j: fetch(j) for j in pair}
    return [
        w for w in FILES if edge(w) == word and all(visible(w[j]) == y for j, y in seen.items())
    ]


def recover_one_more(options, old):
    if not options:
        return None
    j = next(k for k in range(4) if len({w[k] for w in options}) > 1)
    answer = old(j)
    return next(w for w in options if w[j] == answer)


def extra_question():
    """Keep A and B stable. Allow the unannounced C/D convention to switch.
    History is the ordered old file and the actual independently readable new file.
    """
    records = [(old, new) for old in FILES for new in FILES if targets(old) == targets(new)]

    def word(pair):
        return edge(pair[0]), pair[1]  # even if all four new receipts are visible

    old_tasks = refine(records, word, lambda pair: targets(pair[0]))
    novel = refine(records, word, lambda pair: pair[0])
    question = novel["collisions"][0]
    a, b = [records[i] for i in question["pair"]]
    require(
        word(a) == word(b)
        and targets(a[0]) == targets(b[0])
        and a[0][question["column"]] != b[0][question["column"]],
        "not a witness",
    )
    unrestricted = [(old, new) for old in FILES for new in FILES]
    arbitrary = refine(unrestricted, word, lambda pair: targets(pair[0]))
    return dict(
        old=old_tasks,
        novel=novel,
        witness=[a, b],
        example=question,
        unconstrained={k: arbitrary[k] for k in ("old", "needed")},
    )


def tag(receipt):
    q = receipt[3]
    if q["retire"] > max(q["keep"], q["flip"]):
        return "A"
    if q["flip"] > max(q["keep"], q["retire"]):
        return "B"
    if q["keep"] > max(q["flip"], q["retire"]):
        return "*"
    return "?"


def ranked(table):
    ids = [j for j, r in enumerate(table) if tag(r) == "*"]
    labels = list(map(tag, table))
    if sorted(labels) != ["*", "*", "A", "B"]:
        return None
    first, last = sorted(ids, key=lambda i: -table[i][3]["keep"])
    if table[first][3]["keep"] == table[last][3]["keep"]:
        return None
    labels[first], labels[last] = "C", "D"
    return tuple(labels)


def arrange(xs, names):
    return tuple(xs[names.index(i)] for i in range(4))


def test_device(past, table):
    base, now = ranked(past), ranked(table)
    require(base is not None, "source ambiguous")
    if now is None:
        return dict(structured=False, tags=list(map(tag, table)))
    agreed = targets(base) == targets(now)
    order = Counter()
    for names in NAMES:
        authorized = arrange(base, names)
        actual = arrange(table, names)
        word = edge(authorized)
        for q in ("A", "B"):
            seen = []

            def observe(j):
                seen.append(j)
                return tag(actual[j])

            addr = query(word, q, observe)
            require(len(seen) <= 2 and (addr is None or addr in seen), "unpaid witness")
            order[q + "proved"] += int(addr is not None)
            order[q + "same"] += int(addr == authorized.index(q))

        paid = []

        def both(j):
            paid.append(j)
            return tag(actual[j])

        options = inspect_pair(word, both)
        order["twoRemain"] += int(len(options) == 2 and authorized in options)
        require(len(paid) == 2, "unpriced evidence")
        # One *authorized* read of the old register. Do not accept without a right.
        old_queries = []

        def old(j):
            old_queries.append(j)
            return authorized[j]

        order["restored"] += int(recover_one_more(options, old) == authorized)
        require(len(old_queries) <= 1, "extra unpriced evidence")
        old_queries.clear()
        require(recover(word, old) == authorized and len(old_queries) == 2, "missing alternative")
        # An evaluator deliberately grants the rank heuristic all four new records.
        by_rank = ranked(actual)
        order["rankError"] += int(by_rank != authorized)
        if agreed:
            require(recover(word, by_rank.__getitem__) == by_rank, "unexpected inference")
    return dict(
        structured=True,
        agreed=agreed,
        labels=now,
        measures=order,
        choices={tag(r): r[0] for r in table if tag(r) in ("A", "B")},
    )


def instance(seed):
    raw, entry = outgoing(seed)
    state = inherited(entry)
    book = Book()
    for world, price in EVENTS[1::2]:
        book.apply(state, PLAN, PAIR, LOSS[0], price, True, "batch", raw["key"], 6100, world)
    return dict(
        seed=seed,
        initial=raw,
        continued=entry,
        balance=state.balance,
        live=state.letter != wire.EMPTY,
        records=book.records,
    )


def run():
    verify_source("OPEN.zh.md", PIN)
    old, known = actual_tables()
    trials = [instance(i) for i in range(240, 272)]
    counts = Counter()
    for trial in trials:
        events = trial["records"]
        counts.update(r["action"] for r in events)
        if not all("assessment" in r for r in events):
            trial["result"] = dict(structured=False, missing=True)
            counts["missing"] += 1
            continue
        test = trial["result"] = test_device(old, list(map(row, events)))
        if test["structured"]:
            counts["structured"] += 1
            counts["agreed"] += int(test["agreed"])
            m = test["measures"]
            counts["found"] += int(m["Aproved"] == m["Bproved"] == 24)
            counts["same"] += int(m["Asame"] == m["Bsame"] == 24)
            counts["wrong"] += int(m["rankError"] > 0)
            counts["recovered"] += int(test["agreed"] and m["restored"] == m["twoRemain"] == 24)
    tests = dict(
        U1=(
            counts["found"] == counts["same"] == counts["structured"]
            if counts["structured"]
            else None
        ),
        U2=counts["wrong"] > 0 if counts["structured"] else None,
        U3=counts["recovered"] == counts["agreed"] if counts["agreed"] else None,
    )
    return dict(
        protocol=PIN,
        sources=CHECKS,
        newQuestion=extra_question(),
        known=test_device(old, known),
        trials=trials,
        summary=dict(counts=counts, verdicts=tests),
    )


if __name__ == "__main__":
    archive(sys.argv[1], run())
