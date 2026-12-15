"""The sender sees only a label, its own action class and receipts.

The two tokens stand for the speaker's own program and the one that it
received. The sites' measurement laws are unavailable in this module.
"""
from collections import defaultdict
from fractions import Fraction

GROUPS = ("new", "retire", "other")
OPTIONS = ("D", "C")


def group(action):
    return action if action in ("new", "retire") else "other"


def cell(site, kind):
    return f"{site}/{kind}"


class Notebook:
    def __init__(self, mode="cash"):
        if mode not in ("cash", "arrived", "ignoreSite", "ignoreAction"):
            raise ValueError(mode)
        self.mode = mode
        self.entries = defaultdict(list)

    def key(self, site, kind):
        return cell("*" if self.mode == "ignoreSite" else site,
                    "*" if self.mode == "ignoreAction" else kind)

    def record(self, site, kind, sent, receipt):
        if receipt is not None and type(receipt) is not int:
            raise ValueError("invalid receipt")
        value = int(receipt is not None) if self.mode == "arrived" else (receipt or 0)
        self.entries[self.key(site, kind), sent].append(value)

    def estimate(self, site, kind, sent):
        items = self.entries.get((self.key(site, kind), sent), ())
        return Fraction(sum(items), len(items)) if items else None

    def send(self, site, kind):
        d, c = (self.estimate(site, kind, option) for option in OPTIONS)
        return "C" if d is not None and c is not None and c > d else "D"

    def policy(self):
        return {cell(site, kind): self.send(site, kind)
                for site in (0, 1) for kind in GROUPS}

    def totals(self):
        return {f"{k}/{sent}": [len(v), sum(v)] for (k, sent), v in sorted(self.entries.items())}
