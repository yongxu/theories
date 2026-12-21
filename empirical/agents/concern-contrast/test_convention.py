import unittest
from collections import Counter
from itertools import permutations
from unittest.mock import patch

from contrast import O, P
from convention import CASES, EMPTY, Choice, State, move, score, step
from meeting import meet


def play(order, **freezes):
    state = EMPTY
    for rule, final in order:
        state = step(state, rule, final, **freezes)
    return state


class ConventionTest(unittest.TestCase):
    def test_zero_is_a_letter_even_after_two_misses(self):
        for case in CASES:
            self.assertEqual(move(EMPTY, *case), (0, True))
        bad = step(EMPTY, P, O)
        good = step(EMPTY, P, P)
        self.assertEqual(bad.sender, good.sender)
        self.assertEqual(bad.sender, (Choice(0, True), Choice(0, False)))
        self.assertEqual(good.payer, EMPTY.payer)
        self.assertEqual(bad.payer, {(0, O)})
        # Same refusal, but only the rule that never got a letter switches.
        self.assertEqual(step(bad, P, O), bad)
        changed = step(bad, O, O)
        self.assertEqual(changed.sender, (Choice(0, True), Choice(1, False)))
        self.assertEqual(changed.payer, bad.payer)
        self.assertEqual(move(changed, O, O), (1, True))

    def test_one_round_and_swapped_partners(self):
        counts = Counter(play(order) for order in permutations(CASES))
        winners = {s: n for s, n in counts.items() if score(s) == 4}
        self.assertEqual(sorted(winners.values()), [4, 4])
        self.assertEqual({tuple(c.mark for c in s.sender) for s in winners},
                         {(0, 1), (1, 0)})
        for a, b in permutations(winners):
            self.assertEqual(score(State(a.sender, b.payer)), 0)
        losers = {s: n for s, n in counts.items() if s not in winners}
        locked = State((Choice(0, True), Choice(0, True)), frozenset({(0, P), (0, O)}))
        self.assertEqual(losers, {locked: 16})
        self.assertEqual(score(locked), 2)

    def test_freeze_either_memory_from_the_start(self):
        for order in permutations(CASES):
            sender_fixed = play(order, freeze_sender=True)
            payer_fixed = play(order, freeze_payer=True)
            self.assertEqual(sender_fixed.sender, EMPTY.sender)
            self.assertEqual(payer_fixed.payer, EMPTY.payer)
            for state, post in ((sender_fixed, False), (payer_fixed, True)):
                self.assertEqual(score(state), 2, order)
                for case in CASES:
                    self.assertEqual(move(state, *case), (0, post), order)

    def test_all_histories_reduce_to_the_order_of_first_occurrences(self):
        # Close (actual state, list of first occurrences) under every next input.
        # Repeated encounters can change the received flag, but not the next moves
        # relative to replaying just the first occurrence of each private pair.
        pending = [(EMPTY, ())]
        seen = set(pending)
        while pending:
            state, first = pending.pop()
            reduced = play(first)
            if len(first) == 4:
                wins = any(first.index((a, b)) < first.index((b, b)) < first.index((b, a))
                           for a, b in ((P, O), (O, P)))
                self.assertEqual(score(state), 4 if wins else 2)
            for case in CASES:
                self.assertEqual(move(state, *case), move(reduced, *case))
                after = step(state, *case)
                if len(first) == 4:
                    self.assertEqual(after, state)
                pair = after, first if case in first else first + (case,)
                if pair not in seen:
                    pending.append(pair)
                    seen.add(pair)
        self.assertEqual(len(seen), 73)
        self.assertEqual(len({s for s, _ in seen}), 15)

    def test_feedback_on_each_side_with_the_same_private_inputs(self):
        # Payer sees the same two (mark, final) inputs. Only the first
        # outcome tells them whether to send the second time.
        miss, hit = step(EMPTY, O, P), step(EMPTY, P, P)
        self.assertEqual(move(miss, P, P), (0, False))
        self.assertEqual(move(hit, O, P), (0, True))
        # Sender sees the same sequence of rules O,P,P and chose 0 twice.
        # A single missed letter at encounter two changes the third mark.
        other = step(EMPTY, O, O)
        self.assertEqual(miss.sender, other.sender)
        self.assertEqual(move(other, P, P), (0, True))
        self.assertEqual(move(step(miss, P, P), P, O)[0], 1)
        self.assertEqual(move(step(other, P, P), P, O)[0], 0)

    def test_payer_history_hides_effect_of_refusal_at_second_meeting(self):
        a = ((1, 0), (0, 0), (1, 0), (0, 1), (1, 1))
        b = ((1, 0), (1, 0), (0, 0), (0, 1), (1, 1))

        def payer_history(order):
            state = EMPTY
            for rule, final in order:
                row = meet(rule, final, *move(state, rule, final))
                # Missing candidates and the other party's receipt are private.
                seen = tuple(None if hit is None else (j, hit)
                             for j, hit in zip(row["sent"], row["results"], strict=True))
                state = step(state, rule, final)
                yield final, seen, row["posted"], row["left"], state.payer

        self.assertEqual(list(payer_history(a)), list(payer_history(b)))
        self.assertNotEqual(play(a[:2]).sender, play(b[:2]).sender)
        # Same joint state suffices for every common continuation of the original rule.
        self.assertEqual(play(a[:3]), play(b[:3]))

        def post_second(order, expected_hits):
            prior = play(order[:1])
            mark, post = move(prior, *order[1])
            self.assertFalse(post)
            letter = meet(*order[1], mark, True)
            self.assertTrue(letter["posted"])
            self.assertEqual(sum(letter["results"][39:41]), expected_hits)
            with patch("convention.move", return_value=(mark, True)):
                state = step(prior, *order[1])
            self.assertEqual(state.payer, prior.payer)
            for case in order[2:]:
                state = step(state, *case)
            return state

        good, locked = play(a), post_second(a, 2)
        self.assertEqual(play(b), good)
        self.assertEqual(post_second(b, 0), good)
        self.assertEqual(score(good), 4)
        for case in CASES:
            self.assertEqual(move(locked, *case), (0, False))
            self.assertEqual(step(locked, *case), locked)
            self.assertEqual(step(good, *case), good)

    def test_separate_readings(self):
        # Use the reported tables, without inferring an update from their outputs.
        initial, later = ('舟弦', '寄寄寄寄'), ('舟弦', '寄省省寄')
        cases = ((O, P), (P, P), (P, O), (O, O), (P, P), (O, O), (O, P), (P, O))

        def read(table, rule, final):
            sender, payer = table
            mark = {'舟': 0, '弦': 1}[sender[rule]]
            post = payer[2 * final + mark] == '寄'
            row = meet(rule, final, mark, post)
            return row['sent'][38], row['posted'], sum(row['results'][39:41])

        actual = [read(initial if i == 0 else later, *case) for i, case in enumerate(cases)]
        self.assertEqual(actual, [(1, True, 0), (0, True, 2), (0, False, 1), (1, True, 2),
                                  (0, True, 2), (1, True, 2), (1, False, 1), (0, False, 1)])
        for table, count in ((initial, 2), (later, 4), ((initial[0], later[1]), 4),
                             ((later[0], initial[1]), 2)):
            self.assertEqual(sum(read(table, x, y)[1] == (x == y) for x, y in CASES), count)
