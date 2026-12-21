"""One prior veto for either letter. Permission is stipulated, never inferred from hits."""

from before_postage import decide
from contrast import task
from recipient import EARLY, PLANS, QUESTIONS, announcement, replay, seen_by_deadline

REFUSAL = (1, 1, 0, 1, 1)  # 27, just outside the existing plan codes


def report(plan, *, permission):
    """Under a new shared agreement, only an affirmative answer discloses the plan."""
    if plan not in PLANS or type(permission) is not bool:
        raise ValueError((plan, permission))
    if permission:
        return announcement(plan)
    return {t: QUESTIONS[t][1 + bit] for t, bit in zip(EARLY, REFUSAL, strict=True)}


def should_post(seen, letter, final, lost, cost):
    """The payer sees only the five public choices and their own circumstances."""
    if len(seen) != len(EARLY):
        raise ValueError("this protocol requires five choices before payment")
    return seen != REFUSAL and decide(seen, letter, final, lost, cost)


def exchange(plan, letter, final, lost, cost, *, permission):
    sent = report(plan, permission=permission)
    seen = seen_by_deadline(sent)
    post = should_post(seen, letter, final, lost, cost)
    row = replay(letter, final, lost, post=post, plan=plan)
    # replay uses the original announcement. Score the candidates actually sent
    # here instead. These slots follow the measurement and have the same charge.
    for t, candidate in sent.items():
        choice = QUESTIONS[t][1:].index(candidate)
        row["results"][t] = task["review"](QUESTIONS[t], choice, letter)
    row["hits"] = row["results"].count(1)
    return seen, row
