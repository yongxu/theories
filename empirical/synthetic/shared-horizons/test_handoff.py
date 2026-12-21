"""The two-port argument in docs/design/SITUATED-SELF.zh.md.

A restricted decision problem, not evidence of how a port or an AI behaves.
"""
import unittest
from itertools import product

EMPTY, NEW, WAITING = range(3)
STATES = (EMPTY, NEW, WAITING)
CASES = tuple(pair for pair in product(STATES, repeat=2)
              if pair != (WAITING, WAITING))
MESSAGES = tuple(product((0, 1), repeat=3))


def service(a, b, first=0):
    """Each port needs its own yes/no. Ties between new requests go to first."""
    if a == b == EMPTY:
        return False, False
    if a == b == WAITING:
        raise ValueError("two expiring commitments need two slots")
    if a == b:
        return first == 0, first == 1
    return a > b, b > a


def implementable(sends_a, sends_b, first):
    """A local decision table exists exactly when identical views agree."""
    tables = {}, {}
    for a, b in CASES:
        views = (a, sends_b[b]), (b, sends_a[a])
        for table, seen, target in zip(tables, views, service(a, b, first), strict=True):
            if table.setdefault(seen, target) != target:
                return False
    return True


def schedule(days, *, reroute, keep_wait, always_a=False):
    """Day one sees two new requests. One unserved request survives each night.

    On later days exactly one new request takes the other port. Rerouting
    changes the location of the pending request without changing its identity.
    """
    pending = None
    for day in range(days):
        first = 0 if always_a else day % 2
        jobs = [None, None]
        if pending is None:
            jobs[:] = [(0, 0), (0, 1)]
        else:
            old, place = pending
            place = 1 - place if reroute else place
            jobs[place], jobs[1 - place] = old, (day, 0)
        flags = tuple(WAITING if keep_wait and birth < day else NEW for birth, _ in jobs)
        serves = service(*flags, first=first)
        selected = serves.index(True)
        pending = jobs[1 - selected], 1 - selected
        yield (tuple(job is not None for job in jobs), serves), jobs[selected], pending[0]


class Handoff(unittest.TestCase):
    def test_same_port_loads_and_service_can_hide_an_unbroken_wait(self):
        fixed = list(schedule(12, reroute=False, keep_wait=False))
        moved = list(schedule(12, reroute=True, keep_wait=False))
        self.assertEqual([r[0] for r in fixed], [r[0] for r in moved])
        self.assertEqual({r[2] for r in moved}, {(0, 1)})
        self.assertTrue(all(t - r[1][0] == 1 for t, r in enumerate(fixed) if t))
        corrected = list(schedule(12, reroute=True, keep_wait=True))
        self.assertEqual(corrected[1][1], (0, 1))
        self.assertTrue(all(r[2][0] == t for t, r in enumerate(corrected)))
        self.assertEqual({r[0][1] for r in corrected}, {(True, False)})
        # Allow waiting cargo to stay at its port. Now both requirements hold.
        stay = list(schedule(12, reroute=False, keep_wait=True))
        self.assertTrue(all(r[2][0] == t for t, r in enumerate(stay)))
        self.assertEqual([r[0] for r in stay], [r[0] for r in fixed])

    def test_fixed_dispatch_mimics_memory_until_the_routing_changes(self):
        def schedules(move):
            follows = list(schedule(12, reroute=move, keep_wait=True))
            preset = list(schedule(12, reroute=move, keep_wait=False, always_a=True))
            return follows, preset

        self.assertEqual(*schedules(True))
        follows, preset = schedules(False)
        self.assertEqual(follows[0], preset[0])
        self.assertEqual(follows[1][1], (0, 1))
        self.assertEqual(preset[1][2], (0, 1))

    def test_all_binary_encodings_and_both_new_request_ties(self):
        self.assertEqual(len(CASES), 8)
        for first in (0, 1):
            feasible = {(a, b) for a, b in product(MESSAGES, repeat=2)
                        if implementable(a, b, first)}
            # Sender on the tie-winning side marks presence. Other side
            # marks waiting. Each alphabet can be inverted independently.
            presence = {(0, 1, 1), (1, 0, 0)}
            waiting = {(0, 0, 1), (1, 1, 0)}
            order = (presence, waiting) if first == 0 else (waiting, presence)
            self.assertEqual(feasible, set(product(*order)))

    def test_late_priority_change_requires_three_distinct_symbols_on_each_side(self):
        # Same reports, then a public choice of who wins a NEW/NEW tie.
        # The final local decisions may depend on that choice.
        codes = list(product(range(3), repeat=3))
        feasible = {(a, b) for a, b in product(codes, repeat=2)
                    if all(implementable(a, b, first) for first in (0, 1))}
        self.assertEqual(len(feasible), 36)
        self.assertEqual(feasible, {(a, b) for a, b in product(codes, repeat=2)
                                    if len(set(a)) == len(set(b)) == 3})

    def test_local_actions_without_a_global_dispatcher(self):
        for a, b in CASES:
            from_a, from_b = a != EMPTY, b == WAITING
            go_a = a == WAITING or (a == NEW and not from_b)
            go_b = b == WAITING or (b == NEW and not from_a)
            self.assertEqual((go_a, go_b), service(a, b))

    def test_both_occupied_only_b_has_to_signal(self):
        for a, b in CASES:
            if EMPTY not in (a, b):
                from_b = b == WAITING
                self.assertEqual((not from_b, b == WAITING), service(a, b))
        # A cannot act from NEW alone when B might have the older claim.
        self.assertNotEqual(service(NEW, NEW)[0], service(NEW, WAITING)[0])

    def test_only_one_old_request_is_known_to_exist(self):
        for a, b in CASES:
            if WAITING in (a, b):
                self.assertEqual((a == WAITING, b == WAITING), service(a, b))

    def test_late_cancellation_changes_what_the_other_port_must_do(self):
        # Only A learns cancellation after sending. B's local state and
        # received message are unchanged. It cannot satisfy both demands.
        self.assertFalse(service(NEW, NEW)[1])
        self.assertTrue(service(EMPTY, NEW)[1])
        with self.assertRaises(ValueError):
            service(WAITING, WAITING)
