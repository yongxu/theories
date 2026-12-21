"""What would it cost to let B ship on a tie after both reports are in?

Same eight cases and simultaneous reports as test_handoff. A public choice
can still demand the exact old schedule, or guarantee B a departure on two
new requests. The latter may use a second slot. Its availability is not an
extra signal, and neither departure can be vetoed after the local decisions.
"""
import unittest
from itertools import product

if __package__:
    from .test_handoff import CASES, EMPTY, NEW, STATES, WAITING, implementable, service
else:
    from test_handoff import CASES, EMPTY, NEW, STATES, WAITING, implementable, service


TIE = NEW, NEW


def departures(port, incoming):
    """All sets of cases in which this port can decide locally to sail."""
    seen = {row: (row[port], incoming[row[1 - port]]) for row in CASES
            if row[port] != EMPTY}
    views = sorted(set(seen.values()))
    for bits in product((False, True), repeat=len(views)):
        table = dict(zip(views, bits, strict=True))
        yield frozenset(row for row, view in seen.items() if table[view])


def frontier(width_a, width_b, *, keep_default=True):
    """Minimize both missed departures outside the tie and double sailings.

    Compare each set by inclusion. Cases are alternatives, not frequencies.
    """
    due_a, due_b = (frozenset(row for row in CASES if row != TIE and service(*row)[i])
                    for i in (0, 1))
    codes_a = product(range(width_a), repeat=len(STATES))
    codes_b = product(range(width_b), repeat=len(STATES))
    costs = set()
    for a, b in product(codes_a, codes_b):
        if keep_default and not implementable(a, b, first=0):
            continue
        for go_a, go_b in product(departures(0, b), departures(1, a)):
            if TIE in go_b:
                missed = (due_a - go_a) | (due_b - go_b)
                costs.add((missed, go_a & go_b))
    return {(missed, extra) for missed, extra in costs
            if not any((m < missed and e <= extra) or (m <= missed and e < extra)
                       for m, e in costs)}


class PortChoices(unittest.TestCase):
    def test_a_second_slot_only_on_two_new_requests_is_insufficient(self):
        # B sees A's presence. To ship on a tie B must also ship against
        # an old A. A sees no old B in either case, just as when B is empty.
        new_alone = frozenset({(NEW, EMPTY)})
        old = frozenset({(WAITING, EMPTY), (WAITING, NEW)})
        tie = frozenset({TIE})
        mixed = frozenset({(WAITING, NEW)})
        none = frozenset()
        self.assertEqual(frontier(2, 2), {
            (new_alone | old, none),
            (old, tie),
            (new_alone, mixed),
            (none, tie | mixed),
        })

    def test_one_richer_report_changes_which_departures_survive(self):
        none = frozenset()
        tie = frozenset({TIE})
        mixed = frozenset({(WAITING, NEW)})
        # A's third symbol lets B yield to old A. B's third symbol instead
        # lets A tell when B is empty, but cannot keep B from sailing.
        self.assertEqual(frontier(3, 2), {
            (frozenset({(NEW, EMPTY)}), none), (none, tie)})
        self.assertEqual(frontier(2, 3), {(mixed, none), (none, mixed)})
        self.assertEqual(frontier(3, 3), {(none, none)})

    def test_fixing_the_order_before_reporting_removes_both_costs(self):
        # Each order may now have its own reports.
        self.assertEqual(frontier(2, 2, keep_default=False),
                         {(frozenset(), frozenset())})
