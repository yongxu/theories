"""An E participant. One program, one menu, then at most one sign.

No environments, seed, reference program, latent means, H or G identifiers,
future rows or counterfactual paths in this module. The caller may replace
the single scalar which was mailed, or deliver no letter at all.
"""
from dataclasses import dataclass
import json

import numpy as np

RIDGE = 8.
SCALE = 131072


@dataclass(frozen=True)
class Plan:
    slot: int              # -1 commits before the normal diagnosis
    minus: int
    plus: int

    def choose(self, sign):
        if self.slot == -1 and self.minus == self.plus and sign is None:
            return self.minus
        if self.slot >= 0 and sign in (-1, 1):
            return self.plus if sign == 1 else self.minus
        raise ValueError("outside the paid protocol")


def shape(words):
    # The supplied operators, the location of the output, and code length.
    decoded = [json.loads(w)[1] for w in words]
    return np.array([[1., float(t[-1][0] == 4), float(i == 0), len(t)/8]
                     for i, t in enumerate(decoded)])


def odd_features(features, scores):
    # Available before seeing the sign. No programmed orientation or pairing.
    data = np.column_stack([np.ones(len(scores)), scores,
                            np.full(len(scores), scores[0]), np.full(len(scores), scores.mean())])
    return (features[:, :, None]*data[:, None, :]).reshape(len(scores), -1)


class Fit:
    def __init__(self, n):
        self.a = RIDGE*np.eye(n)
        self.b = np.zeros(n)

    def add(self, x, response, weight):
        self.a += weight*np.outer(x, x)
        self.b += weight*x*response

    def get(self):
        return np.linalg.solve(self.a, self.b)


class Learner:
    def __init__(self):
        self.plain = Fit(4)
        self.asked = Fit(4)
        self.signed = Fit(16)

    def record(self, features, chosen, row, sign, receipt):
        if receipt is not None and type(receipt) is not int:
            raise ValueError("a single signed receipt is required")
        value = (receipt or 0)/SCALE
        n = len(features)
        if row is None:
            if sign is not None:
                raise ValueError("no answer without a question")
            self.plain.add(features[chosen], value, n)
        else:
            if sign not in (-1, 1):
                raise ValueError("no training without the purchased answer")
            self.asked.add(features[chosen], value, n)
            self.signed.add(odd_features(features, row)[chosen], sign*value, n)

    def freeze(self):
        return Rule(self.plain.get(), self.asked.get(), self.signed.get())


@dataclass(frozen=True)
class Rule:
    plain: np.ndarray
    asked: np.ndarray
    signed: np.ndarray

    def predict(self, features, menu):
        base = features @ self.plain
        ordinary = int(np.argmax(base))
        avg = features @ self.asked
        skew = np.array([odd_features(features, row) @ self.signed for row in menu])
        minus, plus = (avg-skew)/2, (avg+skew)/2
        values = minus.max(axis=1) + plus.max(axis=1)
        j = int(np.argmax(values))
        k = int(np.argmax(avg))
        fallback = Plan(-1, ordinary, ordinary)
        action = Plan(j, int(np.argmax(minus[j])), int(np.argmax(plus[j])))
        use = bool(values[j] > base[ordinary])
        return dict(full=action if use else fallback, plain=fallback, force=action,
                    late=Plan(j, k, k) if use else fallback,
                    first=Plan(0, int(np.argmax(minus[0])), int(np.argmax(plus[0])))
                    if use else fallback,
                    opposite=Plan(j, action.plus, action.minus) if use else fallback)


def gap(features, menu):
    """Simple rival. Find the last earlier additive root and test maximum disagreement."""
    k = next((i for i in range(1, len(features)) if features[i, 1]), 0)
    if not k:
        return Plan(-1, 0, 0)
    j = int(np.argmax(np.abs(menu[:, 0]-menu[:, k])))
    smaller = int(menu[j, k] < menu[j, 0])
    bigger = int(menu[j, k] > menu[j, 0])
    return Plan(j, k*smaller, k*bigger)
