"""H has its received program, its own inputs, decisions and settled numerators.

No seed, truth, intervention date, other agent's choice, future row or label.
The budget keeper enforces the liability on every transaction separately.
"""
from dataclasses import dataclass
import math
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT), str(ROOT/"feedback")]
import learn
import work

S = 1024
METHODS = ("try", "quiet", "keep", "global", "past", "shuffled", "clock", "masked", "normal")
SEARCH = {"try", "past", "shuffled", "clock", "masked", "normal"}


def heard(amount, post):
    """A zero act does not reveal a sign."""
    if amount == 0:
        if post:
            raise ValueError("income without a stake")
        return None
    numerator = post+amount*amount
    if abs(numerator) != 2*S*abs(amount):
        raise ValueError("not a settled row")
    return 1 if numerator*amount > 0 else -1


@dataclass(frozen=True)
class Gate:
    axis: int
    cut: int
    orientation: int

    def sign(self, row):
        return self.orientation if row[self.axis] <= self.cut/S else -self.orientation

    def wire(self, word):
        root = learn.unpack(word)[-1]
        term = (3, root, (1, self.axis), self.cut)
        return learn.pack((4, 0, (term, self.orientation*S)))


def propose(rows, shuffled=False):
    """Choose the cut maximizing correlation with a sign change of the old prediction."""
    x = np.asarray([v[0] for v in rows])
    f = np.asarray([v[1] for v in rows])
    signs = np.asarray([v[2] for v in rows])
    if shuffled:
        signs = np.roll(signs, 1)
    products = f*signs
    indices = x.argsort(axis=0, kind="stable")
    # Every coordinate and every split leaving at least six on each side.
    gains = 2*np.cumsum(products[indices], axis=0)[5:len(rows)-6]-math.fsum(products)
    if not len(gains):
        raise ValueError("too few observations")
    k, axis = map(int, np.unravel_index(np.argmax(abs(gains)), gains.shape))
    i, j = indices[k+5:k+7, axis]
    midpoint = (float(x[i, axis])+float(x[j, axis]))/2
    return Gate(axis, learn.quant(midpoint), 1 if gains[k, axis] >= 0 else -1)


def select(rows, gate=None):
    """Squared-error comparison. Ties retain the incumbent or abstain."""
    dot = math.fsum(y*f for _, f, y in rows)
    size = math.fsum(f*f for _, f, _ in rows)
    scores = {"keep": 2*dot-size, "zero": 0., "reverse": -2*dot-size}
    if gate:
        scores["gate"] = 2*math.fsum(y*f*gate.sign(x) for x, f, y in rows)-size
    return max(scores, key=scores.get)


class Listener:
    def __init__(self, word, method, reserved):
        if method not in METHODS:
            raise ValueError(method)
        self.word, self.method, self.reserved = word, method, reserved
        self.action = "keep"
        self.trigger = self.paid = self.accept = None
        self.recent, self.bought = [], []
        self.gate = None
        self.probing = False
        self.attempts = 0

    def enter(self, completed):
        self.trigger = completed
        if self.method == "quiet" or (self.method in SEARCH and not self.reserved):
            self.action = "zero"
        elif self.method == "past":
            self.paid = completed
            self.gate = propose(self.recent[-32:])
            self.action = select(self.recent[-32:], self.gate)
            self.accept = completed
        else:
            self.action = "zero"
            self.probing = True

    def want(self, row, f):
        tick = round(S*f)
        if self.probing:
            if self.method == "normal":
                return tick
            # The diagnostic is an exposed position, not a free signed oracle.
            return 32 if tick > 0 else -32 if tick < 0 else 0
        if self.action == "gate":
            return tick*self.gate.sign(row)
        return tick*{"keep": 1, "reverse": -1, "zero": 0}[self.action]

    def observe(self, completed, row, f, amount, post):
        if self.method == "keep":
            return
        if self.trigger is not None and not self.probing:
            return
        if self.probing and amount:
            self.attempts += 1
        if self.probing and self.method == "masked":
            if self.attempts == 64:
                self.action = "keep"
                self.probing = False
            return
        sign = heard(amount, post)
        if self.probing:
            if sign is None:
                return
            self.bought.append((row, f, sign))
            n = len(self.bought)
            if n == 48 and self.method in SEARCH:
                self.paid = completed
                self.gate = propose(self.bought, self.method == "shuffled")
            if n == 64:
                self.action = select(self.bought[48:] if self.gate else self.bought, self.gate)
                self.probing = False
                self.accept = completed
            return
        if sign is not None:
            self.recent.append((row, f, sign))
        if self.method == "clock":
            if completed == 64:
                self.enter(completed)
            return
        if sign is not None and len(self.recent) >= 32 and len(self.recent) % 8 == 0:
            candidate = select(self.recent[-32:])
            if candidate == "zero":
                self.enter(completed)
            else:
                self.action = candidate

    def deliver(self):
        if self.action == "gate":
            try:
                return self.gate.wire(self.word)
            except ValueError:  # The learner cannot enlarge the receiver's language.
                return self.word
        if self.action == "reverse":
            try:
                return learn.pack((4, 0, (learn.unpack(self.word)[-1], -S)))
            except ValueError:
                return self.word
        # Declining to use the word does not force the next reader to discard it.
        return self.word


def perform(word, method, funds, receive, settle):
    """funds is the smaller wallet after 81 units shared fees. Settlement at close."""
    reserved = method in SEARCH and funds >= 7*S
    room = funds-7*S if reserved else funds
    if room < 0:
        raise ValueError("unfunded")
    allowance = 2*S*room + S - room % 2
    reader = Listener(word, method, reserved)
    net = 0
    for i in range(256):
        row, f = receive(i)
        amount = work.decide(reader.want(row, f), allowance)
        income = settle(i, amount)
        if abs(income) > abs(amount)*(2*S+abs(amount)):
            raise ValueError("unbounded")
        net += income
        allowance += income
        if allowance < 0:
            raise ValueError("spent beyond safe allowance")
        reader.observe(i+1, row, f, amount, income)
    return reader, net
