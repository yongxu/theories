"""Replay the 59 questions with a recipient's precommitted choice of tail rules."""

from contrast import O, P, TAIL, task


def replay(site, final, lost, *, post, plan, arrives=True):
    """Use plan's three rules for silence, receipt of 0 and receipt of 1, respectively."""
    if site not in (P, O) or final not in (P, O) or lost not in TAIL:
        raise ValueError((site, final, lost))
    if not isinstance(plan, tuple) or len(plan) != 3 or any(r not in (None, P, O) for r in plan):
        raise ValueError(plan)

    # The original path fixes delivery and postage by 38. Each later request
    # costs one if delivered, regardless of the candidate the recipient picks.
    row = task["path"]("hold", site, {20, lost}, willing=post, arrives=arrives, final=final)
    receipt = row["receipt"]
    rule = plan[0 if receipt is None else 1 + receipt]
    for t, triple in enumerate(task["questions"]()):
        if t in TAIL:
            choice = task["choose"](t, task["predictions"](triple), rule)
            if t != lost:
                row["results"][t] = task["review"](triple, choice, final)
    row["hits"] = row["results"].count(1)
    return row
