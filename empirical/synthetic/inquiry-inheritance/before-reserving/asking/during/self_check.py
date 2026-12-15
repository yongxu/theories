"""What would a different way of taking part have left?

The simulator can post to an actual account. A second run accepts
only the resulting (action, receipt) pairs. It must stop at a hole.
"""
from fractions import Fraction

from listener import heard, perform, S
from hearing import listen
from repair import policy


class Missing(Exception):
    """The two signs are indistinguishable in the actual book."""

    def __init__(self, i, a):
        super().__init__(i, a)
        self.row = i+1
        self.amount = a


def under(visible):
    """Only a posting already received can authorize another posting."""
    def settle(i, b):
        if not b:
            return 0
        a, value = visible[i]
        sign = heard(a, value)
        if sign is None:
            raise Missing(i, b)
        return b*(2*S*sign-b)
    return settle


def book(run, settle):
    tape = []
    def post(i, amount):
        if i != len(tape):
            raise ValueError("order")
        value = settle(i, amount)
        tape.append((amount, value))
        return value
    fee, offer = run(post)
    if len(tape) != 256:
        raise ValueError("incomplete")
    return tape, round(Fraction(sum(v for _,v in tape), 2*S))-fee, offer


def at_h(word, start, public, name):
    def run(post):
        reader, _ = perform(word, name, min(start)-81*512, public.__getitem__, post)
        fee = (81+14*int(reader.paid is not None))*512
        return fee, reader.deliver()
    return run


def at_i(room, public, name):
    def run(post):
        if name in ("probe", "quiet", "token"):
            listen(name,room,public.__getitem__,post)
        else:
            policy("resume",name,room,public.__getitem__,post)
        return 0, None
    return run
