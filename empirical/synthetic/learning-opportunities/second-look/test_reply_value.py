"""Exact cost of comparing the two frozen drafts on the scarce column."""
from itertools import product
import unittest

import first
import second
from replay import counts, play, scarce


def column(open_at):
    return [q._replace(incoming=t in open_at) for t, q in enumerate(scarce(None))]


def receipts(rows):
    return {t: row.received for t, row in enumerate(rows) if row.received >= 0}


def gap(rows):
    # The first eight returns are 0 in P, 1 in O. No site label or local bill needed.
    got = receipts(rows)
    if any(t < 6 for t in got):
        return 0
    return 2 * ((got.get(6) == 0) - (got.get(7) == 0))


class OneStamp:
    @staticmethod
    def choose(t, triple, inbox):
        return first.choose(t, triple, inbox)[0], t == 6

    pay = staticmethod(first.pay)


class Compare:
    """Use a fresh run, with the same chooser inputs, payer and 30 slots."""
    def __init__(self, single, *, loss_only=False):
        self.single = single
        self.loss_only = loss_only

    def choose(self, t, triple, inbox):
        j, _ = first.choose(t, triple, inbox)
        if t < 7:
            return j, not self.single or t == 6
        # A return at 6 settles which comparison to choose at 15 and 16,
        # but in P another return at 7 could still turn a strict gain into a tie.
        if not inbox:
            # An empty first wave rules out a loss, but not a gain.
            need = not self.loss_only
        else:
            need = not self.single and inbox[0][0] == 6 and inbox[0][3] == 0
        return j, t == 7 and need

    @staticmethod
    def pay(t, left):
        return True


class ReplyValueTests(unittest.TestCase):
    def test_choice_versus_exact_difference(self):
        worst = {True: 0, False: 0}
        for mask, site in product(range(256), "PO"):
            opened = {t for t in range(8) if mask & (1 << t)}
            qs = column(opened)
            a, b = (play(qs, site, policy) for policy in (first, second))
            diff = counts(a)["found"] - counts(b)["found"]
            self.assertEqual(diff, 0 if site == "O" or min(opened, default=8) < 6
                             else 2 * ((6 in opened) - (7 in opened)))
            # From either original inbox alone, name a weak winner of this column.
            self.assertGreaterEqual(diff if 6 in receipts(a[:7]) else -diff, 0)
            self.assertGreaterEqual(-diff if 7 in receipts(b[:15]) else diff, 0)
            probe = play(qs, site, OneStamp)
            self.assertEqual(counts(probe)["postage"], 1)
            self.assertGreaterEqual(diff if receipts(probe[:7]) else -diff, 0)
            for single in (True, False):
                if single and len(opened) > 1:
                    continue
                rows = play(qs, site, Compare(single))
                self.assertEqual(gap(rows[:15]), diff)
                loss = play(qs, site, Compare(single, loss_only=True))
                self.assertEqual(gap(loss[:15]) > 0, diff > 0)
                if single:
                    self.assertEqual(loss, probe)
                else:
                    extra = site == "P" and min(opened, default=8) == 6
                    self.assertEqual(counts(loss)["postage"], 7 + int(extra))
                    self.assertEqual(counts(loss)["measured"], 23 - int(extra))
                    if not opened:
                        self.assertEqual((loss[22].bit, rows[22].status), (1, "empty"))
                bill = counts(rows)
                worst[single] = max(worst[single], bill["postage"])
                if single and site == "P" and min(opened, default=8) < 6:
                    self.assertEqual(counts(a)["found"] - bill["found"], 2)
                if not single and site == "P" and opened == {6}:
                    self.assertEqual(bill["postage"], 8)
                if bill["postage"] == 8:
                    self.assertEqual((rows[22].status, a[22].bit, b[22].bit), ("empty", 1, 1))
                else:
                    self.assertEqual(bill["measured"], 23)
        self.assertEqual(worst, {True: 2, False: 8})

    def test_one_missing_payment_can_hide_a_strict_difference(self):
        for t in range(8):
            # Two worlds differing only at the dropped slot. Even buying every
            # other reply leaves the whole actual record identical.
            before = set() if t == 6 else {6}
            pair = (column(before), column(before | {t}))

            class Omit:
                @staticmethod
                def choose(i, triple, inbox):
                    return first.choose(i, triple, inbox)[0], i < 8 and i != t

                pay = staticmethod(first.pay)

            left, right = (play(qs, "P", Omit) for qs in pair)
            self.assertEqual(left, right)
            self.assertEqual(counts(left)["postage"], 7)
            signs = [counts(play(qs, "P", first))["found"] -
                     counts(play(qs, "P", second))["found"] for qs in pair]
            self.assertCountEqual(signs, [0, 2])
