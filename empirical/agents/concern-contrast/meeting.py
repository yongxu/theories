"""One encounter, with a free choice between tied candidates at slot 38."""

from functools import cache

from contrast import P, TAIL, task


@cache
def _settle(rule, final, mark, post):
    # The invitation and its bit are fixed at 19. Neither changing candidate
    # 38 nor following a different tail rule changes delivery or postage.
    row = task["path"]("hold", P, {20, 41}, willing=post, final=final)
    tail_rule = rule if row["receipt"] == 0 else None
    sent = []
    for t, triple in enumerate(task["questions"]()):
        if t == task["DEADLINE"]:
            j = mark
        else:
            known = tail_rule if t in TAIL else None
            j = task["choose"](t, task["predictions"](triple), known)
        sent.append(j)
        if t >= task["DEADLINE"] and row["results"][t] is not None:
            row["results"][t] = task["review"](triple, j, final if t in TAIL else P)
    row["hits"] = row["results"].count(1)
    row["sent"] = tuple(sent)
    return row


def meet(rule, final, mark, post):
    """Settle one played branch. Rule 0/1 uses P/O on receipt of 0, N in silence."""
    bits = (rule, final, mark, post)
    if any(not isinstance(bit, int) or bit not in (0, 1) for bit in bits):
        raise ValueError(bits)
    row = _settle(rule, final, mark, post)
    # Repeated encounters may reuse a settlement, never another caller's mutable list.
    return dict(row, results=row["results"].copy())
