"""Two local memories across repeated meetings, without a shared code."""
from itertools import product
from typing import NamedTuple

from meeting import meet


class Choice(NamedTuple):
    mark: int
    received: bool

    def update(self, delivered):
        if self.received:
            return self
        return Choice(self.mark if delivered else 1 - self.mark, delivered)


class State(NamedTuple):
    sender: tuple[Choice, Choice]       # By private rule, for the sender of candidate 38.
    payer: frozenset[tuple[int, int]]  # Refusals by (observed candidate, final).


EMPTY = State((Choice(0, False), Choice(0, False)), frozenset())


def move(state, rule, final):
    mark = state.sender[rule].mark
    return mark, (mark, final) not in state.payer


def step(state, rule, final, *, freeze_sender=False, freeze_payer=False):
    mark, post = move(state, rule, final)
    row = meet(rule, final, mark, post)
    sender, payer = state
    if not freeze_sender:
        choice = sender[rule].update(row["receipt"] is not None)
        sender = sender[:rule] + (choice,) + sender[rule + 1:]
    if not freeze_payer and row["posted"] and row["results"][39:41] == [0, 0]:
        payer = payer | {(row["sent"][38], final)}
    return State(sender, payer)


CASES = tuple(product((0, 1), repeat=2))


def score(state):
    """Audit only. Count correct postage decisions without updating either memory."""
    correct = 0
    for rule, final in CASES:
        mark, post = move(state, rule, final)
        keep, pay = (meet(rule, final, mark, action) for action in (False, True))
        correct += post == (2 * (pay["hits"] - keep["hits"]) > 1)
    return correct
