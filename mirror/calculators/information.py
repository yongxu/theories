"""Exact decision values for two finite reports.

Write law[x, t, y] for the joint mass of a hidden state, early report and
later report. A report may itself be a history. Use integers or Fractions
for probabilities and rewards. The receiver remembers both reports.

>>> from fractions import Fraction
>>> from mirror.information import static_value, online_value
>>> law = {(x, None, x): Fraction(1, 2) for x in (0, 1)}
>>> static_value(law, (0, 1), lambda x, b: x == b)
Fraction(1, 1)
>>> online_value(law, (0, 1), (0, 1), lambda x, a, b: a == b == x)
Fraction(1, 2)
"""

from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable, Mapping
from fractions import Fraction

Number = int | Fraction
Law = Mapping[tuple[Hashable, Hashable, Hashable], Number]
Reward = Callable[[Hashable, Hashable, Hashable], Number]


def _exact(n: Number, *, allow_bool: bool = True) -> Number:
    if (not allow_bool and isinstance(n, bool)) or not isinstance(n, (int, Fraction)):
        raise TypeError("use int or Fraction for probabilities and rewards")
    return n


def _check(law: Mapping) -> None:
    if any(_exact(p, allow_bool=False) < 0 for p in law.values()) or sum(law.values()) != 1:
        raise ValueError("probabilities must be nonnegative and sum to one")


def total_variation(p: Mapping, q: Mapping) -> Fraction:
    """Compare two probability laws, treating unlisted outcomes as impossible."""
    _check(p)
    _check(q)
    differences = (abs(p.get(k, 0) - q.get(k, 0)) for k in p.keys() | q.keys())
    return sum(differences, Fraction()) / 2


def _branch(law: Law, actions: tuple, reward: Callable, early: bool):
    """Optimize the last action separately at each visible history."""
    _check(law)
    if not actions:
        raise ValueError("at least one final action is required")
    prior = defaultdict(Fraction)
    scores = defaultdict(lambda: defaultdict(lambda: [Fraction()] * len(actions)))
    for (x, t, y), p in law.items():
        if not p:
            continue
        prior[x, t] += p
        cell = scores[t][None if early else y]
        for i, b in enumerate(actions):
            cell[i] += p * _exact(reward(x, b))

    # Keep joint masses throughout, including the probability of reaching t.
    return prior, {t: sum(max(cell) for cell in rows.values()) for t, rows in scores.items()}


def static_value(
    law: Law, actions: Iterable, reward: Callable, *, early: bool = False,
) -> Fraction:
    """Maximize E[reward(x, b)] by choosing b after (t, y) or just t if early."""
    _, values = _branch(law, tuple(actions), reward, early)
    return sum(values.values(), Fraction())


def online_value(
    law: Law, commitments: Iterable[Hashable], actions: Iterable, reward: Reward,
) -> Fraction:
    """Choose a after t and b after (t, a, y). Neither choice changes the reports."""
    return controlled_value({a: law for a in commitments}, actions, reward)


def controlled_value(
    laws: Mapping[Hashable, Law], actions: Iterable, reward: Reward,
) -> Fraction:
    """Maximize E[reward(x, a, b)] when a can change the later report.

    Supply a joint law under each intervention a with the same (x, t) marginal.
    Observations conditioned on past choices need not be such interventions.
    The first chooser sees t. The second sees (t, a, y), even across a handoff.
    Both optimize the same given reward under the supplied laws.
    """
    if not laws:
        raise ValueError("at least one commitment is required")
    actions = tuple(actions)
    reference = None
    best = {}
    for a, law in laws.items():
        prior, values = _branch(law, actions, lambda x, b: reward(x, a, b), False)
        if reference is None:
            reference = prior
        elif prior != reference:
            raise ValueError("interventions must agree on the (x, t) marginal")
        for t, value in values.items():
            best[t] = max(best.get(t, value), value)
    return sum(best.values(), Fraction())
