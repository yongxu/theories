"""What a summary still permits when the question or assignment changes."""
from itertools import combinations, permutations, product
import unittest

if __package__:
    from .discover import tickets
    from .learn import Conflict, Inquiry, applies, normalized, space
    from .test_learn import all_positive_sets
else:
    from discover import tickets
    from learn import Conflict, Inquiry, applies, normalized, space
    from test_learn import all_positive_sets

# One ticket for each pair of people, in any physical order. A plan gives
# the zero-based ticket ID for each person. No side channel to the receiver.
PEOPLE = range(3)
PLANS = tuple(permutations(PEOPLE))
BOARDS = tuple(permutations((3, 5, 6)))
EVENTS = tuple(product(PEOPLE, PEOPLE))


def plans(board):
    return {p for p in PLANS if all(board[j] & (1 << i) for i, j in enumerate(p))}


def revoke(board, event):
    i, j = event
    return tuple(c & ~(1 << i) if k == j else c for k, c in enumerate(board))


def cyclic_plan(board):
    # Give each ticket to the person following its sole excluded person.
    return tuple(board.index(7 ^ (1 << ((i - 1) % 3))) for i in PEOPLE)


def update(message, event):
    i, j = event
    if message[i] != j:
        return message
    # The previous person in the cycle replaces the following person.
    return tuple(message[(i - 1) % 3] for i in PEOPLE)


# Replace a question by another representative of its old equivalence class.
# Do not assume that the next question or answer stays the same.
PAIRS = {(3, 5), (3, 6), (5, 6)}
VERSIONS = (set(), PAIRS, PAIRS | {(3,)})


def replay(reply, widen):
    trial = Inquiry(3)
    trace = []
    while (question := trial.ask()) is not None:
        offered = (question[0],) * (3 - len(question)) + question if question in widen else question
        answer = reply(offered)
        trial.hear(offered, answer)
        trace.append((question, answer, trial.bounds()))
    return trial, trace


class AllocationScope(unittest.TestCase):
    def test_same_old_answers_different_future_audit(self):
        tables = space(3).tables
        changes = []
        for yes in all_positive_sets():
            def reply(menu):
                return tables.index(normalized(3, menu)) in yes

            old, steps = replay(reply, VERSIONS[0])
            for widen in VERSIONS[1:]:
                new, other = replay(reply, widen)
                self.assertEqual(steps, other)
            changes.append(len(old.audit()) - len(new.audit()))
        self.assertEqual((sum(c > 0 for c in changes), changes.count(0),
                          sum(c < 0 for c in changes)), (32, 21, 30))

        for widen, width, extra, total_width in zip(VERSIONS, (14, 17, 19),
                                                     (10, 7, 6), (42, 36, 35)):
            trial, _ = replay(lambda m: applies(((3, 5, 6),), m), widen)
            self.assertEqual(len(trial.log), 7)
            self.assertEqual(sum(len(m) for m, _ in trial.log), width)
            self.assertEqual(len(trial.audit()), extra)
            self.assertEqual(width + sum(map(len, trial.audit())), total_width)
            actual, _ = replay(tickets, widen)
            if widen:
                self.assertEqual(actual.log[3:5], [((3, 3, 5), True), ((3, 4), False)])
                self.assertNotEqual(actual.word(), trial.word())
            else:
                self.assertEqual(actual.log, trial.log)

    def test_same_summary_different_reopening(self):
        one, three = Inquiry(3), Inquiry(3)
        one.hear((7,), True)
        three.hear((7, 7, 7), True)
        self.assertEqual(one.bounds(), three.bounds())
        for study in (one, three):
            with self.assertRaises(Conflict):
                study.hear((7,), False)
        with self.assertRaises(Conflict):
            one.reopen()
        revised = three.reopen()
        self.assertEqual(revised.log, three.log)
        self.assertFalse(revised.predict((7,)))
        self.assertTrue(revised.predict((7, 7, 7)))

    def test_agreeing_on_one_plan_does_not_survive_one_revocation(self):
        x, y, z = (3, 5, 6), (6, 3, 5), (5, 6, 3)
        for board in BOARDS:
            self.assertEqual(normalized(3, board, distinct=True), x)
            self.assertTrue(tickets(board))
        for a, b in combinations((x, y, z), 2):
            self.assertEqual(len(plans(a) & plans(b)), 1)
        self.assertFalse(plans(x) & plans(y) & plans(z))
        self.assertEqual(plans(x) & plans(y), {(1, 0, 2)})
        after = [revoke(b, (0, 1)) for b in (x, y)]
        self.assertTrue(all(map(tickets, after)))
        self.assertEqual([plans(b) for b in after], [{(0, 2, 1)}, {(2, 1, 0)}])

    def test_message_before_or_after_the_change(self):
        # Without a later change, each message can designate one fixed plan.
        def covers(options):
            return all(plans(b).intersection(options) for b in BOARDS)

        self.assertFalse(any(map(covers, combinations(PLANS, 3))))
        self.assertTrue(any(map(covers, combinations(PLANS, 4))))

        # A public cancellation must remove an actual permission. For every
        # announcement, four compatible boards demand four different plans.
        for event in EVENTS:
            after = [revoke(b, event) for b in BOARDS if revoke(b, event) != b]
            self.assertEqual(len(after), 4)
            self.assertTrue(all(map(tickets, after)))
            self.assertTrue(all(len(plans(b)) == 1 for b in after))
            self.assertEqual(len(set.union(*map(plans, after))), 4)

        # If the message must precede the announcement, no two boards can
        # share one. Each pair admits an announcement consistent with both.
        for a, b in combinations(BOARDS, 2):
            self.assertTrue(any(revoke(a, e) != a and revoke(b, e) != b
                                and not plans(revoke(a, e)) & plans(revoke(b, e))
                                for e in EVENTS))
        # A deliberately chosen plan suffices. It also reveals the entire board.
        self.assertEqual(len(set(map(cyclic_plan, BOARDS))), 6)
        for b in BOARDS:
            message = cyclic_plan(b)
            self.assertIn(message, plans(b))
            for e in EVENTS:
                self.assertIn(update(message, e), plans(revoke(b, e)))
