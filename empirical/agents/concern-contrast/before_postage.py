"""Which decisions are determined by the candidates received before postage is due?"""
from itertools import product

from contrast import O, P, TAIL, task
from recipient import EARLY, PLANS, QUESTIONS, announcement, seen_by_deadline

CASES = tuple(product((P, O), (P, O), TAIL, (1, 2)))
KEY = (39, 40)
RULES = (None, P, O)
CHOICES = {rule: tuple(task["choose"](t, task["predictions"](QUESTIONS[t]), rule)
                       for t in KEY) for rule in RULES}
CODES = {plan: seen_by_deadline(announcement(plan)) for plan in PLANS}


def difference(plan, letter):
    silent, heard = plan[0], plan[letter + 1]
    return tuple(b - a for a, b in zip(CHOICES[silent], CHOICES[heard], strict=True))


def gain(plan, letter, final, lost):
    # On a delivered key question, choosing 1 instead of 0 wins one hit
    # under O and loses one under P. All other delivered choices tie.
    delta = difference(plan, letter)
    return (2 * final - 1) * sum(d for t, d in zip(KEY, delta, strict=True) if t != lost)


def worth(plan, letter, final, lost, cost):
    return 2 * gain(plan, letter, final, lost) > cost


def decide(prefix, letter, final, lost, cost):
    """None means the same information permits opposite decisions, not a refusal."""
    options = {worth(plan, letter, final, lost, cost)
               for plan, code in CODES.items() if code[:len(prefix)] == prefix}
    if not options:
        raise ValueError("no promised plan can give these readings")
    return options.pop() if len(options) == 1 else None


if __name__ == "__main__":
    decisions = {tuple(worth(plan, *case) for case in CASES) for plan in PLANS}
    print("plans / distinct decisions across all cases:", len(PLANS), len(decisions))
    print("cases settled without a report:", sum(decide((), *case) is not None for case in CASES))
    for slots in (EARLY, (34, 35, 36, 37, 41), (34, 35, 36, 41, 42)):
        seen = seen_by_deadline(announcement((None, O, P), slots))
        print(slots, seen, "send for 0/O/39 and 1/P/40 at price 1:",
              decide(seen, P, O, 39, 1), decide(seen, O, P, 40, 1))
