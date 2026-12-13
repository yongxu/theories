"""Finite cross-checks and executable prices for the Lean projections."""
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

from learner import attempt, infer, value
from world import Conditions, WORK, start, tick


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def subsets(xs):
    return [s for size in range(len(xs) + 1) for s in combinations(xs, size)]


def identify():
    # Independent evaluator. Includes overlap, nested and repeated supports,
    # constants and orders other than the three installed in the medium.
    n = 6
    x = tuple(Q(i + 1, i + 2) for i in range(n))
    z = tuple(reversed(x))
    full = tuple(range(n))
    masks = subsets(full)
    terms = [(s, Q(j + 1, 7)) for j, s in enumerate(masks)] + [((1, 3), Q(1, 5))]

    def read(v, keep):
        result = Q(0)
        for s, amount in terms:
            for i in s:
                amount *= v[i] if i in keep else 0
            result += amount
        return result

    for hints in [(), tuple(reversed(masks)), ((0,), (1, 3), (1,))]:
        rule = infer(x, read(x, full), lambda keep: read(x, keep), hints, (full,))
        check(len(rule) == len(masks), "coalescing repeated supports")
        for s in masks:
            check(read(z, s) == value(rule, z, s), ("transfer", s))

    # Old support becomes completely unhelpful. Both methods still transfer.
    old = (((0,), Q(2)),)
    calls = []

    def response(v, keep, command):
        calls.append(keep)
        return (v[1] if 1 in keep else Q(0)) - command

    a = attempt(30, old, x, z, response, True)
    b = attempt(30, old, x, z, response, False)
    check(a.ready and b.ready and a.learned == b.learned and
          len(a.log) == len(b.log) + 1, "wasted consultation")
    calls.clear()
    cut = attempt(3, old, x, z, response, True)
    check(len(calls) == 3 and cut.status == "empty", "no feedback on credit")
    # x1 = 2*x0 conceals a change. At z the old rule fails immediately.
    miss = attempt(30, old, (Q(1), Q(2)), (Q(2), Q(1)), response, True)
    check(miss.status == "miss" and not miss.log[0].error, "equal bills hide changes")


def walk(s, law, n):
    states, bills = [s], []
    for i in range(n):
        t, events = tick(s, law)
        check(len(events) == 1, ("one active reader", i))
        e, = events
        a = e.attempt
        kit = s.kits[e.side]
        check(a.remaining + len(a.log) == kit.balance, "prepayment")
        if t.stopped:
            return states, bills, e
        nxt = t.kits[1 - e.side]
        check(e.site in s.field and t.field == WORK[1 - s.phase], "regenerated supply")
        check(e.status == "rebuilt" and a.ready and a.log[0].error != 0, "real error")
        check(a.learned == s.medium.terms() == nxt.record, "new formula")
        check(nxt.balance + e.rebuilt + e.overflow == a.remaining + e.received, "handoff")
        if law.capacity is not None:
            check(nxt.balance <= law.capacity, "capacity")
        check(e.rebuilt == 5 + len(nxt.regions), "copies billed")
        check(t.medium != s.medium and t.kits[e.side] is None, "drive and retire")
        if s.medium.drift:
            check(t.medium.pressure == 0 and t.medium.drift == Q(1, len(states) + 1),
                  "nonrepeating witness")
        states.append(t)
        bills.append((len(a.log), e.rebuilt))
        s = t
    return states, bills, None


def stops(s, law, k, reason="empty"):
    _, bills, last = walk(s, law, k)
    check(len(bills) + 1 == k and last and last.status == reason, (law, k, reason))
    return last


def run():
    identify()
    states, base, _ = walk(start(), Conditions(), 79)
    check(states[73] == states[79] and len(set(states[:79])) == 79, "full-state return")
    normal = tick(states[1])[1][0].attempt
    blind = stops(states[1], Conditions(guide=False), 1).attempt
    check(normal.log[0] == blind.log[0] and normal.log[1] != blind.log[1], "same prior")
    check(len(blind.log) == len(normal.log) == 28 and not blind.ready, "fork")
    stops(start(50), Conditions(), 2)
    stops(start(), Conditions(route=False), 1, "unpaid")
    stops(start(), Conditions(material=False), 1, "no material")
    _, unguided, _ = walk(start(50), Conditions(55, guide=False), 4)
    check(unguided == [(50, 5)] * 4, "full re-search")
    s, first = tick(start(200, both=True))
    t, second = tick(s)
    check([a.status for a in first] == ["rebuilt"] * 2 and
          [a.status for a in second] == ["dry"] * 2 and t.stopped, "joint draw")

    link = Conditions(26, link=True)
    learned, bills, _ = walk(start(96), link, 79)
    stops(start(95), link, 19)
    stops(start(96), replace(link, consult=False), 7)
    stops(start(96), Conditions(26), 9)
    stops(start(), replace(link, yield_per_site=32), 3)
    expected = (tuple(range(4)), tuple(range(4, 9)), tuple(range(9, 16)))
    check(learned[19].kits[1].regions == expected, "uncovered alternatives")
    check(all(p == bills[19 + i % 3] for i, p in enumerate(bills[19:])), "prices")
    old, new = learned[73], learned[79]
    check(replace(old, kits=(None, replace(old.kits[1], balance=old.kits[1].balance + 4)))
          == new, "control state returns with a surplus")
    guarded = replace(link, guard=True)
    check(walk(start(96), guarded, 79)[0] == learned, "keeps the option to learn")
    check(walk(start(), replace(guarded, yield_per_site=32), 79)[0] == states,
          "forgo costly memory")
    stops(start(76), replace(guarded, yield_per_site=30), 14)
    check(walk(start(76), replace(link, yield_per_site=30), 22)[2] is None, "overcaution")
    _, moving, last = walk(start(108, drift=True), guarded, 40)
    check(last is None, "no repeated inputs")
    stops(start(107, drift=True), guarded, 10)
    # PC1 clipping is applied after fees, never to the initial endowment.
    for drift, initial, cap, k in [(False, 96, 67, 19), (True, 108, 79, 10)]:
        good = replace(guarded, capacity=cap)
        check(walk(start(initial, drift=drift), good, 90)[2] is None, "capped")
        stops(start(1000, drift=drift), replace(good, capacity=cap-1), k)

    # These declarations are compiled, linking the actual visit prices to
    # the input lists in the proofs. They do not verify Python semantics.
    return f"""import Changing
import Ledger
open Ledger
example : Linked.prefix = {bills[:19]} := by decide
example : Linked.cycle = {bills[19:22]} := by decide
example : Linked.need 30 17 Linked.prefix = 66 := by decide
example : Changing.opening = {moving[:4]} := by decide
example : Changing.early = {moving[4:10]} := by decide
example : [price .cold, price .first, price .second, price .third] =
    {[p for p, _ in base[:4]]} := by decide
example : price .masked = {unguided[0][0]} := by decide
"""


if __name__ == "__main__":
    proof = run()
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(proof, encoding="utf-8")
    print("Exact transfer, fork, contact, losses, controls, ledger and drifting inputs OK")
