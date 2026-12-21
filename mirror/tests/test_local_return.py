"""Check the common-deletion experiment on unbounded integer lines."""

from itertools import product
import unittest

from mirror.local_return import after, can_die, complementary_pairs, initial_states, protected


class LocalReturnTests(unittest.TestCase):
    def test_two_different_seeds_can_still_fail_together(self):
        x, y = frozenset((2, 3, 6)), frozenset((-1, 2, 3))
        # After one tick the second deletion would miss the surviving pair.
        self.assertEqual(after(x, 2, 1), {4, 5})
        self.assertEqual(after(x, 2, 2), {3, 6})
        self.assertEqual(after(y, 2, 2), set())
        self.assertEqual(after(after(x, 2, 2), 3, 1), set())

    def test_each_can_die_but_together_one_grows_a_protected_triple(self):
        a, b = frozenset((0, 1, 2)), frozenset((3, 4, 5))
        for seed, hit in ((a, 2), (b, 3)):
            self.assertFalse(protected(seed))
            self.assertEqual(after(after(seed, hit, 1), hit, 1), set())
            self.assertTrue(protected(after(seed, 5 - hit, 1)))
        self.assertFalse(can_die(a, b))

    def test_smallest_pair_among_individually_vulnerable_seeds(self):
        vulnerable, pairs = complementary_pairs()
        self.assertEqual((len(initial_states()), len(vulnerable), len(pairs)), (255, 139, 165))
        self.assertEqual([(a, b) for a, b in pairs if len(a) + len(b) <= 6],
                         [({0, 1, 2}, {3, 4, 5})])

    def test_one_line_can_also_survive(self):
        outside = frozenset((5, 6))
        self.assertEqual(after(outside, 2, 1), {4, 7})
        self.assertEqual(after(frozenset((4, 7)), 3, 1), outside)
        self.assertFalse(can_die(outside))

    def test_unclipped_closure(self):
        queue = initial_states()
        seen = set(queue)
        for state in queue:
            if protected(state):
                continue
            for hit, ticks in product((2, 3), (1, 2)):
                child = after(state, hit, ticks)
                if child not in seen:
                    seen.add(child)
                    queue.append(child)
                    self.assertLessEqual(len(seen), 301)
        self.assertEqual(len(seen), 301)
        self.assertEqual(set.union(set(), *seen), set(range(-2, 8)))
