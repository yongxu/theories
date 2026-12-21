import unittest
from itertools import product

from contact import BITS, Board, encounter
from three_states import FOUR, OUTPUTS, START, Rule, rules, survey, swap_receiver


def perfect(pair, wire):
    return all(encounter(pair, x, wire)[2] for x in BITS)


class ThreeStatesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.results = [survey(labels) for labels in OUTPUTS]
        cls.passed = cls.results[1][1]

    def test_labelled_tables_and_both_wires(self):
        self.assertEqual([(n, len(p)) for n, p in self.results],
                         [(4, 0), (1728, 32), (1728, 0)])
        for labels, (count, passed) in zip(OUTPUTS, self.results, strict=True):
            tables = set(rules(labels))
            self.assertEqual(len(tables), count)
            for rule in tables:
                for i, row in enumerate(rule.rows):
                    for j in (0, 1, 3):
                        self.assertEqual(labels[row[j]], labels[i])
                plain = rule.run("010", 0)
                crossed = rule.run("010", 1)
                self.assertEqual(crossed, swap_receiver(plain))
                self.assertEqual(perfect(crossed, 1), rule in passed)

    def replay_miss(self, rule, start, wire, witness):
        prefix, loop = witness
        self.assertEqual(set(loop), {"0", "1"})
        root = rule.run(prefix, wire, start)
        self.assertFalse(perfect(root, wire))
        self.assertEqual(rule.run(loop, wire, root), root)

    def test_fair_from_blank(self):
        fair = set()
        for rule, (before, _) in self.passed.items():
            if before.fair_miss is None:
                fair.add(rule.rows)
            else:
                for wire in BITS:
                    self.replay_miss(rule, START, wire, before.fair_miss)
        # Mark a successful contact. The second table also marks an idle miss.
        self.assertEqual(fair, {((idle, 0, 0, 1), (1, 1, 2, 1), (2, 2, 2, 2))
                                for idle in BITS})

    def test_no_recovery_even_with_chosen_jobs(self):
        for rule, (_, after) in self.passed.items():
            self.assertIsNone(after.first_hit)
            self.assertEqual(rule.rows[2], (2, 2, 2, 2))
            for wire in BITS:
                pair = rule.run("010", wire)
                self.assertEqual((pair[0].levels[0], pair[1].levels[wire]), (2, 2))
                self.assertEqual(encounter(pair, 0, 1 - wire), (wire, 1, False))
                self.replay_miss(rule, pair, 1 - wire, after.fair_miss)

    def test_two_more_jobs_change_the_bound(self):
        # Same local rule on all four cells. Let the first wire persist
        # through 01011. Changing the deadline permits a three-state rule.
        rule = Rule((0, 0, 1), ((1, 0, 2, 0), (0, 1, 1, 1), (2, 2, 0, 2)))
        for wire in BITS:
            self.assertFalse(perfect(rule.run("010", wire), wire))
            learned = rule.run("01011", wire)
            self.assertTrue(perfect(learned, wire))
            self.assertTrue(perfect(rule.run("011", 1 - wire, learned), 1 - wire))

    def test_distinct_roles_only_three_states(self):
        # Same initial 0 and same outputs 0,0,1. Only the sender can
        # reopen state 2 on a contact and miss. No wire is shown to a cell.
        def tick(pair, x, wire):
            y, _, ok = encounter(pair, x, wire)
            result = []
            for actor, i in enumerate((x, y)):
                state = list(pair[actor].levels)
                u = state[i]
                if u == 0:
                    state[i] = 1
                elif not ok:
                    state[i] = 2 if u == 1 or actor == 1 else 0
                result.append(Board(tuple(int(v == 2) for v in state), tuple(state)))
            return tuple(result)

        for wire in BITS:
            pair = START
            for x in (0, 1, 0):
                pair = tick(pair, x, wire)
            self.assertTrue(perfect(pair, wire))
            for x in (0, 1):
                pair = tick(pair, x, 1 - wire)
            self.assertTrue(perfect(pair, 1 - wire))

    def test_broadcast_needs_no_route(self):
        def contact(state, used):
            return state[0], used and state[1]

        def receive(state, ok):
            value, ready = state
            return state if ok else (value ^ ready, not ready)

        def tick(pair, x, wire):
            y, _, ok = encounter(pair, x, wire)
            waiting = [[contact(u, i == route) for i, u in enumerate(board.levels)]
                       for board, route in zip(pair, (x, y), strict=True)]
            return tuple(Board(tuple(s[0] for s in row), row) for row in
                         (tuple(receive(s, ok) for s in cells) for cells in waiting))

        mark = Rule((0, 0, 1), ((0, 0, 0, 1), (1, 1, 2, 1), (2, 2, 2, 2)))
        for wire in BITS:
            pair = (Board(levels=((0, True),) * 2),) * 2
            other = START
            for x in (0, 1, 0):
                self.assertEqual(encounter(pair, x, wire), encounter(other, x, wire))
                pair = tick(pair, x, wire)
                other = mark.step(other, x, wire)
                self.assertEqual([b.table for b in pair], [b.table for b in other])
            self.assertTrue(perfect(pair, wire))

            # Same answers on the original wire, different responses to
            # a reversal. An extra successful 0 spoils 00 but preserves 11.
            new = 1 - wire
            for extra in ("", "0", "1", "00", "01", "10", "11"):
                later = pair
                for x in map(int, extra):
                    later = tick(later, x, wire)
                    self.assertTrue(perfect(later, wire))
                rival = mark.run(extra, wire, other)
                for i, j in product(BITS, repeat=2):
                    self.assertFalse(encounter(later, i, new)[2])
                    self.assertFalse(encounter(rival, i, new)[2])
                    marked = mark.step(rival, i, new)
                    self.assertEqual(encounter(marked, j, new)[2], bool(extra) and i == j == 1)
                    changed = tick(later, i, new)
                    available = "0" not in extra or (i == 1 and "1" not in extra)
                    self.assertEqual(encounter(changed, j, new)[2], i == j and available)
                    if i == j == 0:
                        self.assertTrue(encounter(tick(changed, 0, new), 0, new)[2])
                        self.assertFalse(encounter(mark.step(marked, 0, new), 0, new)[2])
                    if i == 1 and not available:
                        self.assertTrue(encounter(tick(changed, i, new), i, new)[2])
            failed = pair
            for x in (0, 1, 0, 0):
                failed = tick(failed, x, 1 - wire)
            self.assertFalse(perfect(failed, 1 - wire))
            for x in (1, 1, 0, 1):
                pair = tick(pair, x, 1 - wire)
            self.assertTrue(perfect(pair, 1 - wire))

    def test_four_state_witness(self):
        for v, ready, used, hit in product(BITS, repeat=4):
            s = 2 * v + ready
            changed = used and ready and not hit
            expected = 2 * (v ^ changed) + ((ready or used) and not changed)
            self.assertEqual(FOUR.rows[s][2 * used + hit], expected)
        for wire in BITS:
            pair = FOUR.run("010", wire)
            self.assertTrue(perfect(pair, wire))
            self.assertFalse(perfect(pair, 1 - wire))
            self.assertTrue(perfect(FOUR.run("00110", 1 - wire, pair), 1 - wire))
            cycle = pair
            for x in map(int, "01110100"):
                self.assertFalse(encounter(cycle, x, 1 - wire)[2])
                cycle = FOUR.step(cycle, x, 1 - wire)
            self.assertEqual(cycle, pair)


if __name__ == "__main__":
    unittest.main()
