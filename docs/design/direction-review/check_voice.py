"""Check the public game with exact arithmetic. Run with one Lean log as input.

The posterior p is the probability of the plentiful regime. A light receipt
sets p to 1, a heavy one sets it to p/(2-p), and silence leaves it unchanged.
Thus from 1/2 we need 1, 1/2, 1/3 and the interval [0,1/5]. In that interval
silence and heavy receipts stay inside, with zero continuation value. Every
comparison is affine there since the light probability is p/2. Endpoints suffice.

After a completed round F gives B one unit and a lit lamp. An accepted
counteroffer needs a unit up front and preserves eligibility. S and R darken
the lamp. At opening B has light but no cash, so is ineligible. Thus after
any move the new lamp alone suffices to compute eligibility in the base
game. If dark bookings are allowed, eligibility means cash alone and a
solo round preserves it. Waiting is disutility, not debited from cash.

The checks work backwards through every within-round decision, including
refusals and unused proposals. No player has private information when
contracting. A signed contract makes the evidence public before repair.
The ordinary menu is identical after a declined offer or no offer. With
bounded payoffs and discount below one, profitable deviations would admit
a profitable finite truncation and hence a profitable one-step deviation.
"""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys


DISCOUNT = Q(3, 4)
KNOWN, PRIOR, ONCE, LOW = Q(1), Q(1, 2), Q(1, 3), Q(1, 5)
BASELINE = 10


def check(ok, *details):
    if not ok:
        raise ValueError(details)


def load(path):
    """Require exactly one verified VOICE row for each action and outcome."""
    gross = {"S": (10, 10), "F": (7, 17), "R": (0, 20), "E": (8, 18)}
    rows = {}
    for n, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        fields = line.split()
        if fields[:1] != ["VOICE"]:
            continue
        check(len(fields) == 7, n, line)
        _, action, bit, a, b, receipt, lamp = fields
        check(action in gross and bit in ("0", "1"), n, line)
        key = action, int(bit)
        check(key not in rows, "duplicate", n, key)
        expected = (str(gross[action][int(bit)]), "1" if action == "F" else "0",
                    "-" if action == "S" else bit, "1" if action in "FE" else "0")
        check((a, b, receipt, lamp) == expected, "unexpected row", n, line, expected)
        rows[key] = ((int(a) - BASELINE, int(b)), receipt, lamp == "1")
    missing = set(product(gross, (0, 1))) - rows.keys()
    check(not missing, "missing rows", sorted(missing))
    return rows


def branches(rows, p, action):
    post = {"-": p, "0": p / (2 - p), "1": KNOWN}
    for light, weight in enumerate((1 - p / 2, p / 2)):
        now, receipt, lit = rows[action, light]
        yield weight, now, post[receipt], lit


def flow(rows, p, move, continuation, joint_value):
    """Evaluate one move with caller-supplied values at (posterior, next lamp).

    Each rows[move, light] holds ((net A, net B), receipt, next lamp).
    Return the pair of individual values and the joint Bellman alternative.
    """
    check(isinstance(p, (Q, int)), "posterior must be exact", p)
    paths = list(branches(rows, Q(p), move))
    pay = tuple(sum(w * (now[i] + DISCOUNT * continuation(q, lamp)[i])
                    for w, now, q, lamp in paths) for i in (0, 1))
    joint = sum(w * (sum(now) + DISCOUNT * joint_value(q, lamp))
                for w, now, q, lamp in paths)
    return pay, joint


def terms(rows, wait, offer, bonus):
    """First visitor waits for the second. P keeps F's order, with B
    advancing one unit for A's extra light. Bonus is paid only on E."""
    adjusted = dict(rows)
    for light in (0, 1):
        (a, b), receipt, lamp = rows["F", light]
        adjusted["F", light] = ((a - wait, b), receipt, lamp)
        if offer == "P":
            adjusted["P", light] = ((a - wait + 1, b - 1), receipt, lamp)
        elif offer == "E":
            (a, b), receipt, lamp = rows["E", light]
            adjusted["E", light] = ((a - bonus, b + bonus - 2 * wait), receipt, lamp)
    return adjusted


def isolate(rows, values, planner, dark_booking):
    """One opening only. Compare the same worker, visit order, prepayment,
    evidence and repair. VoiceReturn.isolate excludes the separately priced
    final lamp. All continuations return to the ordinary game with E."""
    trial = dict(rows)
    for light in (0, 1):
        (a, b), receipt, _ = rows["F", light]
        for key in ("dark", "lit"):
            trial[key, light] = ((a + 1, b), receipt, dark_booking or key == "lit")
    pay = {key: flow(trial, PRIOR, key, values, planner)[0]
           for key in ("S", "R", "F", "dark", "lit")}
    # Both offers are accepted. Even the dark contract beats A's old menu.
    check(pay["S"][0] > pay["R"][0], pay)
    if dark_booking:
        check(pay["lit"] == pay["dark"], pay)
        check(pay["dark"][1] > pay["S"][1], pay)
        print("With cash alone, opening lamp before price: zero for both.")
        return
    check(pay["lit"][1] > pay["dark"][1] > pay["S"][1], pay)
    check(pay["dark"][0] > max(pay[key][0] for key in "SRF"), pay)
    gain_a, gain_b = (x - y for x, y in zip(pay["lit"], pay["dark"]))
    check((gain_a, gain_b) == (Q(3, 8), Q(9, 32)), pay)
    check(Q(1, 4) < gain_a < Q(1, 2) < gain_a + gain_b < 1, pay)
    check((Q(1, 2) - gain_a) / gain_b == Q(4, 9), pay)
    # If the decision is postponed until the receipt, the cost too is
    # conditional. Both gains vanish on light. They differ on heavy.
    check(values(KNOWN, True) == values(KNOWN, False), pay)
    heavy = tuple(DISCOUNT * x for x in values(ONCE, True))
    check(heavy == (Q(1, 2), Q(3, 8)), heavy)
    check(tuple(Q(3, 4) * x for x in heavy) == (gain_a, gain_b), heavy)
    # Cutting the opening advance leaves B below one. Instead, specify
    # a lower fee only for the next E after a heavy opening. Its successor
    # is known or low, where cash eligibility cannot affect either value.
    for p in (KNOWN, LOW):
        check(values(p, True) == values(p, False), p)
    a, b = values(ONCE, True)
    retry = (a + Q(1, 3), b - Q(1, 3))
    check(retry == (1, Q(1, 6)), retry)
    check((Q(9, 16) * retry[0] - Q(1, 2), Q(9, 16) * retry[1])
          == (Q(1, 16), Q(3, 32)), retry)
    print(f"Opening lamp before price: A +{gain_a}, B +{gain_b}, together +{gain_a+gain_b}.")


def verify(table, offer, wait, bonus, renew, expected, dark_booking=False):
    """A stationary strategy under the named contract. 'renew' indicates
    that B proposes after one heavy outcome. Test, don't assume, optimality."""
    rows = terms(table, wait, offer, bonus)
    known = (8 - 4 * wait, 4)
    # One heavy observation. In the light branch the discount times its
    # probability is 1/8. The heavy branch goes to the zero-value tail.
    retry = ((Q(2, 3) - wait / 2 - bonus - (wait if offer == "P" else 0)),
             Q(1, 2) + bonus - (2 * wait if offer == "E" else 0))
    joint_retry = Q(7, 6) - Q(3, 2) * wait

    def values(p, ready):
        if p == KNOWN:
            return known
        if p == PRIOR:
            check(not ready, "ineligible prior", p, ready)
            return expected
        if p == ONCE:
            return retry if ready and renew else (0, 0)
        check(0 <= p <= LOW, "unexpected posterior", p)
        return 0, 0

    def planner(p, _ready):
        # A joint decision maker could choose F even without B's advance.
        if p == KNOWN:
            return sum(known)
        if p == PRIOR:
            return Q(109, 32) - Q(83, 32) * wait
        if p == ONCE:
            return joint_retry
        check(0 <= p <= LOW, "unexpected posterior", p)
        return 0

    states = deviations = 0
    for p, ready in product((KNOWN, PRIOR, ONCE, LOW, Q(0)), (False, True)):
        if p == PRIOR and ready:
            continue
        states += 1
        moves = "SFR" + (offer if ready else "")
        pay, joint = {}, {}
        for move in moves:
            # F and E leave a full unit. With no light requirement, S/R
            # cannot take an existing unit away. Recheck even off-path delays.
            def after(q, lamp):
                return values(q, lamp or (dark_booking and ready))

            pay[move], joint[move] = flow(rows, p, move, after, planner)

        def choose(player, node, selected, **options):
            nonlocal deviations
            for other, outcome in options.items():
                if other != selected:
                    deviations += 1
                    check(options[selected][player] >= outcome[player],
                          "profitable deviation", offer, p, ready, node, selected, other, options)
            return options[selected]

        rejected = choose(0, "after refusal", "S", S=pay["S"], R=pay["R"])
        invited = choose(1, "invitation", "accept", accept=pay["F"], refuse=rejected)
        ordinary = choose(0, "ordinary menu", "F" if p >= PRIOR else "S",
                          S=pay["S"], R=pay["R"], F=invited)
        result = ordinary
        if offer and ready:
            proposed = choose(0, "counteroffer", "accept" if p >= ONCE else "ordinary",
                              accept=pay[offer], ordinary=ordinary)
            result = choose(1, "proposal", "offer" if renew and p == ONCE else "skip",
                            offer=proposed, skip=ordinary)
        check(result == values(p, ready), "payoff recursion", offer, p, ready, result)
        check(max(joint.values()) == planner(p, ready), "joint Bellman", offer, p, ready, joint)
        if p == ONCE and not ready:
            check(sum(result) == 0 < joint["F"] == joint_retry, p, ready, joint)
        if p <= LOW:
            check(joint["F"] == Q(19, 2) * p - 2 - (1 + Q(3, 2) * p) * wait, p, joint)
            if p == LOW and not wait:
                check(joint["F"] == -Q(1, 10), joint)

    check((states, deviations) == (9, 44 if offer else 36), states, deviations)
    if offer == "E" and not wait:
        isolate(rows, values, planner, dark_booking)
    best = planner(PRIOR, False)
    check((sum(expected) == best) == (renew and (not wait or offer == "P")), expected, best)
    label = "E (cash alone)" if dark_booking else offer or "Fixed"
    print(f"{label} wait={wait} bonus={bonus}: {deviations} deviations,"
          f" initial {expected[0]} + {expected[1]} = {sum(expected)}, joint optimum {best}.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B check_voice.py LEAN_LOG")
    table = load(sys.argv[1])
    verify(table, "", Q(0), 0, False, (1, Q(7, 4)))
    verify(table, "E", Q(0), 0, True, (Q(11, 8), Q(65, 32)))
    verify(table, "E", Q(1, 3), 0, False, (Q(5, 12), Q(7, 4)))
    verify(table, "E", Q(1, 3), Q(1, 3), True, (Q(49, 96), Q(59, 32)))
    verify(table, "P", Q(1, 3), 0, True, (Q(49, 96), Q(65, 32)))
    verify(table, "E", Q(0), 0, True, (Q(11, 8), Q(65, 32)), dark_booking=True)
