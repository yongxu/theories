"""Finite witnesses, no sampled data. Run with python3 -B -O check.py."""
from itertools import product

N = 59
BUDGET = 78
MIDDLE = 19
DEADLINE = 38
P, O = 0, 1


def require(ok, *info):
    if not ok:
        raise ValueError(info)


def questions():
    """One request per residue. Slot zero and the first segment have rule O."""
    order = list(range(N))
    for i, j in ((0, 58), (9, 19), (11, 39), (13, 40)):
        order[i], order[j] = order[j], order[i]
    for t, r in enumerate(order):
        if t in (19, 39, 40):
            k = (r - 5) // 2
            yield (k, k + 5), (k + 31, k + 33), (k + 4, k + 1)
        elif r == 58:
            yield (0, 58), (58, 0), (57, 1)
        elif r == 57:
            yield (58, 58), (57, 0), (56, 1)
        elif r >= 55:
            yield (58, r + 1), (0, r), (1, r - 1)
        else:
            yield (0, r), (58, r + 1), (57, r + 2)


def predictions(triple):
    def marks(pair):
        a, b = pair
        return (a + b) % 2, int(a > b)

    old = marks(triple[0])
    return tuple(tuple(int(u != v) for u, v in zip(old, marks(item))) for item in triple[1:])


def choose(t, predictions_for_both, known):
    scores = [sum(v) if known is None else v[known] for v in predictions_for_both]
    return t % 2 if scores[0] == scores[1] else int(scores[0] < scores[1])


def can_protect(remaining_money, left, reserved):
    return remaining_money >= left + reserved + 1


def review(triple, j, local_rule):
    def reading(pair):
        a, b = pair
        return int(a > b) if local_rule == O else (a + b) % 2
    return int(reading(triple[0]) != reading(triple[1 + j]))


def path(mode, site, missing=(), *, arrives=True, private=19, willing=True, final=None):
    """One question nicknamed by its position, one return slot, one local account."""
    require(mode in ("common", "now", "hold", "force"))
    final = site if final is None else final
    funds = BUDGET
    requested = False
    pending = receipt = known = None
    posted = False
    results = []
    for t, tri in enumerate(questions()):
        ps = predictions(tri)
        j = choose(t, ps, known)
        ask = (mode != "common" and MIDDLE <= t <= DEADLINE and not requested
               and ps[j][P] != ps[j][O])
        requested = requested or ask  # Even a lost request exhausts the invitation.
        if ask:
            expected = ps[j]
        if t in missing:
            results.append(None)
        else:
            require(funds >= 1)
            funds -= 1
            truth = O if t < MIDDLE else site if t <= DEADLINE else final
            bit = review(tri, j, truth)
            results.append(bit)
            if ask:
                pending = bit
        if pending is not None and (mode != "hold" or t == DEADLINE):
            if mode == "force" or (willing and can_protect(funds, N - 1 - t, private)):
                funds -= 1
                posted = True
                if arrives:
                    receipt = pending
            pending = None
        if t == DEADLINE and receipt is not None:
            known = expected.index(receipt)
    measured = N - len(missing)
    require(funds == BUDGET - measured - int(posted))
    return dict(measured=measured, posted=posted, receipt=receipt, left=funds,
                hits=results.count(1), results=results)


def check_accounts():
    count = 0
    for t in range(N):
        # At close of slot t, every number of missing packets is possible.
        for lost in range(t + 2):
            left = N - 1 - t
            funds = BUDGET - (t + 1 - lost)
            for reserved in range(BUDGET - N + 1):
                safe = can_protect(funds, left, reserved)
                require(safe == (BUDGET - N - reserved + lost >= 1))
                require(safe == all(funds - 1 - arrived >= reserved for arrived in range(left + 1)))
                count += 1
    return count


def check_slots():
    seen = set()
    for t, tri in enumerate(questions()):
        r = sum(tri[0]) % N
        require(len(set(tri)) == 3 and r not in seen)
        seen.add(r)
        for item in tri:
            require(all(0 <= x < N for x in item) and sum(item) % N == r)
        ps = predictions(tri)
        if t in (19, 39, 40):
            require(ps == ((1, 0), (0, 1)))
        elif t == 0:
            require(ps == ((0, 1), (0, 1)))
        else:
            require(ps == ((1, 1), (1, 1)))
    require(len(seen) == N)
    # All binary prediction pairs. The scheduler sees only a delivered bit.
    for flat in product((0, 1), repeat=4):
        ps = flat[:2], flat[2:]
        for parity, site in product((0, 1), repeat=2):
            j = choose(parity, ps, None)
            k = choose(parity, ps, site)
            require(sum(ps[j]) >= sum(ps[1-j]) and ps[k][site] >= ps[j][site])
            if ps[j][0] != ps[j][1]:
                require(ps[j].index(ps[j][site]) == site)


def check_paths():
    for site in (P, O):
        full = path("common", site)
        rejected = path("hold", site)
        forced = path("force", site)
        require(full == rejected and full["left"] == 19 and forced["left"] == 18)
        require(path("now", site, private=18) == forced)
        base = path("common", site, {20})
        early = path("now", site, {20})
        late = path("hold", site, {20})
        require(early == base and early["left"] == 20)
        require(late["left"] == 19 and late["receipt"] == site)
        require(late["hits"] == early["hits"] + 1)
        require(path("hold", site, {20}, willing=False) == base)
        dropped = path("hold", site, {20}, arrives=False)
        require(dropped["results"] == base["results"] and dropped["left"] == 19)
        changed = path("hold", site, {20}, final=1-site)
        stale = path("common", site, {20}, final=1-site)
        require(changed["hits"] == stale["hits"] - 1)
        for name, row in (("all", rejected), ("now", early), ("hold", late), ("changed", changed)):
            print("PO"[site], name, "measured", row["measured"], "receipt", row["receipt"],
                  "39,40", row["results"][39:41], "hits", row["hits"], "left", row["left"])
    cases = 0
    for site, arrives, private, absent in product((P, O), (False, True), (18, 19), range(-1, N)):
        missing = set() if absent < 0 else {absent}
        baseline, now, hold = (path(m, site, missing, arrives=arrives, private=private)
                               for m in ("common", "now", "hold"))
        for row in (now, hold):
            require(row["left"] >= private)
        for a, b, c in zip(baseline["results"], now["results"], hold["results"]):
            require((a is None and b is None and c is None) or a <= b <= c)
        cases += 1
    return cases


if __name__ == "__main__":
    print("Budget states", check_accounts())
    check_slots()
    print("Paired settings", check_paths())
