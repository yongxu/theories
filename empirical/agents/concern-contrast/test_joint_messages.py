"""Can two locally sufficient groups use a single decision by the unseen partner?"""
from itertools import combinations, product
import unittest


class JointMessagesTest(unittest.TestCase):
    def test_one_actor_receives_no_message(self):
        good = [{(0, 0), (1, 1)}, {(0, 0), (2, 1)},
                {(1, 0), (0, 1)}, {(2, 0), (0, 1)}]

        def works(code, sees):
            # The first actor can always read the message. The second
            # reports one fixed bit unless also given the message.
            labels = max(code) + 1
            for first in product(range(3), repeat=labels):
                for second in product(range(2), repeat=labels if sees else 1):
                    if all((first[z], second[z if sees else 0]) in row
                           for z, row in zip(code, good, strict=True)):
                        return True
            return False

        merged = (0, 0, 1, 1)
        self.assertTrue(works(merged, sees=True))
        self.assertFalse(works(merged, sees=False))
        # With a silent second actor each pair is still mergeable in
        # some successful code. No single code can realize both merges.
        for code in ((0, 0, 1, 2), (0, 1, 2, 2)):
            self.assertTrue(works(code, sees=False))
        self.assertEqual({(i, j) for i, j in combinations(range(4), 2) if good[i] & good[j]},
                         {(0, 1), (2, 3)})
        self.assertFalse(any(works(code, sees=False) for code in product(range(2), repeat=4)))
