"""Replay the 59 questions with a recipient's precommitted choice of tail rules."""

from itertools import product

from contrast import O, P, TAIL, task


PLANS = tuple(product((None, P, O), repeat=3))
EARLY = (34, 35, 36, 37, 38)
QUESTIONS = tuple(task["questions"]())


def announcement(plan, slots=EARLY):
    """Send actual candidates in public, prearranged slots, without knowing the letter."""
    if (len(slots) != 5 or tuple(sorted(set(slots))) != slots
            or any(t not in EARLY and t not in (41, 42) for t in slots)):
        raise ValueError(slots)
    bits = f"{PLANS.index(plan):05b}"
    return {t: QUESTIONS[t][1 + int(bit)] for t, bit in zip(slots, bits, strict=True)}


def seen_by_deadline(sent):
    """All five early requests arrive in this experiment. Late slots cannot count."""
    return tuple(QUESTIONS[t][1:].index(sent[t]) for t in sorted(sent) if t <= task["DEADLINE"])


def replay(site, final, lost, *, post, plan, arrives=True, slots=EARLY):
    """Use plan's three rules for silence, receipt of 0 and receipt of 1, respectively."""
    if site not in (P, O) or final not in (P, O) or lost not in TAIL:
        raise ValueError((site, final, lost))
    sent = announcement(plan, slots)

    # The letter was measured at 19. Replacing a candidate at 34 or later
    # affects neither the letter nor any delivery charge, so reuse the ledger.
    row = task["path"]("hold", site, {20, lost}, willing=post, arrives=arrives, final=final)
    receipt = row["receipt"]
    rule = plan[0 if receipt is None else 1 + receipt]
    for t in sorted(set(sent).union(TAIL)):
        if t == lost:
            continue
        triple = QUESTIONS[t]
        if t in sent:
            choice = triple[1:].index(sent[t])
        else:
            choice = task["choose"](t, task["predictions"](triple), rule)
        row["results"][t] = task["review"](triple, choice, final if t in TAIL else site)
    row["hits"] = row["results"].count(1)
    return row
