"""How a single false substitution constrains a rule, and what it cannot fix."""
from itertools import combinations, combinations_with_replacement, permutations, product
import os
import subprocess
import unittest
from unittest.mock import patch

if __package__:
    from . import collision as c, revise as r, learn as original
    from .take_replay import HERE
else:
    import collision as c
    import revise as r
    import learn as original
    from take_replay import HERE


ALL_PAIRS = ((0, 1), (0, 2), (1, 2))


def split(branch):
    """Independent control: turn a guard into alternatives with separate columns."""
    need, bans = branch
    for k in range(1, len(need) + 1):
        for blocks in product(range(k), repeat=len(need)):
            if set(blocks) != set(range(k)):
                continue
            if any(len({blocks[i] for i in group}) == 1 for group in bans):
                continue
            masks = [0] * k
            for b, m in zip(blocks, need):
                masks[b] |= m
            yield tuple(sorted(masks))


class Revising(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with patch.object(original.Inquiry, "reopen", side_effect=AssertionError), \
             patch.object(original.Inquiry, "audit", side_effect=AssertionError):
            cls.study = r.revisit(lambda *args: None)

    def test_eight_answers_do_not_warrant_three_different_tickets(self):
        s = c.Study(3, self.study.log[:8])
        self.assertEqual((s.yes.bit_count(), s.no.bit_count()), (8, 33))
        seed = (3, 5, 6)
        self.assertEqual(s.guess(), ((seed, ((0, 1, 2),)),))
        with self.assertRaises(ValueError):
            s.word()
        rivals, questions = c.guard_questions(s, seed)
        self.assertEqual(questions, ((3, 7), (5, 7), (6, 7)))
        self.assertEqual(len(rivals), 8)
        self.assertEqual({tuple(c.holds((b,), q) for q in questions) for b in rivals},
                         set(product((False, True), repeat=3)))
        for b in rivals:
            self.assertTrue(all(c.holds((b,), q) == a for q, a in s.log))
            other = c.learn(3, lambda m: c.holds((b,), m), s.log)
            self.assertEqual(other.word(), (b,))
        for q in questions:
            s.hear(q, r.tickets(q))
        self.assertEqual(s.guess(), ((seed, ALL_PAIRS),))
        missing = c.loosen(s)
        self.assertEqual(missing, (1, 3, 6))
        self.assertFalse(c.holds(s.guess(), missing))
        self.assertTrue(r.tickets(missing))
        s.hear(missing, True)
        self.assertEqual(c.guard_questions(s, seed), ((), ()))

    def test_from_the_actual_mistake_to_a_reusable_word(self):
        s = self.study
        self.assertEqual(len(s.log), 24)
        self.assertEqual(len(set(m for m, _ in s.log)), len(s.log))
        self.assertEqual(s.word(), (((1, 2, 4), ALL_PAIRS),))
        midway = c.Study(3, s.log[:17])
        self.assertEqual(midway.guess(), s.word())
        self.assertEqual((midway.yes | midway.no).bit_count(), 116)
        self.assertIsNotNone(midway.ask())
        why = c.explain((1, 2, 4), s.log)
        self.assertEqual([proof.step for proof in why.values()], [4, 3, 2])
        # The eighth refusal did not by itself force the final three constraints.
        self.assertEqual(why, c.explain((1, 2, 4), s.log[:7]))
        for g, proof in why.items():
            self.assertEqual(c.collision(proof.route), g)
            self.assertEqual(s.log[proof.step-1], (proof.refused, False))
        for width in range(1, 5):
            for m in product(range(8), repeat=width):
                self.assertEqual(c.holds(s.word(), m), r.tickets(m), m)
                if width <= 3:
                    self.assertEqual(s.predict(m), r.tickets(m))

    def test_transfer_and_every_necessary_example(self):
        s = self.study
        lesson = c.lesson(3, s.word())
        self.assertEqual(len(lesson), 8)
        self.assertEqual(sum(y for _, y in lesson), 1)
        self.assertFalse(set(lesson) & set(s.log[:8]))
        self.assertEqual(c.Study(3, lesson).word(), s.word())
        data = [(m, s.predict(m)) for m in s.space.tables]
        for target, answer in lesson:
            other = c.Study(3, [(m, y) for m, y in data if m != target])
            self.assertIsNone(other.predict(target))
            other.hear(target, not answer)
            alternative = other.word()
            self.assertEqual([m for m, y in data if c.holds(alternative, m) != y], [target])

    def test_wider_examples_cannot_bundle_two_refusals(self):
        negatives = [m for m, y in c.lesson(3, self.study.word()) if not y]
        self.assertEqual(len(negatives), 7)
        # Two injections use at most six columns altogether. Rename the
        # first three, then try every overlap and every disjoint placement.
        for a, b in combinations(negatives, 2):
            for route in permutations(range(6), 3):
                joint = list(a) + [0] * 3
                for i, mask in zip(route, b):
                    joint[i] |= mask
                self.assertTrue(r.tickets(joint), (a, b, route))

    def test_fixed_questions_after_the_old_eight_answers(self):
        # Rules along this increasing chain agree with all eight answers.
        # Any fixed yes/no table, even wider, can switch only once.
        s = c.Study(3, self.study.log[:8])
        remaining = [m for m in s.space.tables if s.predict(m) is None]
        self.assertEqual(len(remaining), 123)
        growing = s.yes
        for m in sorted(remaining, key=lambda t: (len(t), sum(x.bit_count() for x in t)),
                        reverse=True):
            i = s.space.tables.index(m)
            next_yes = growing | s.space.images[i][()]
            self.assertEqual(next_yes ^ growing, 1 << i)
            self.assertFalse(next_yes & s.no)
            growing = next_yes
        self.assertEqual((growing | s.no).bit_count(), len(s.space.tables))

    def test_what_is_already_known_about_names(self):
        # Four examples suffice only with the additional premise. In the
        # original language one can still accept three copies of BC.
        short = [((1, 2, 4), True), ((3, 3, 3), False),
                 ((1, 1, 7), False), ((0, 7, 7), False)]
        self.assertIsNone(c.Study(3, short).predict((6, 6, 6)))
        for names, count in [([(1, 2, 4)], 8), ([(1, 2, 4), (2, 1, 4)], 6),
                             (list(permutations((1, 2, 4))), 4)]:
            examples = c.lesson(3, self.study.word())
            compact = c.compact(3, self.study.word(), names)
            self.assertEqual(len(compact), count)
            expanded = {(c.rename(m, p), y) for m, y in compact for p in names}
            self.assertEqual(expanded, set(examples))
            self.assertEqual(c.Study(3, expanded).word(), self.study.word())
        with self.assertRaises(ValueError):
            c.compact(3, self.study.word(), [(2, 1, 4)])
        with self.assertRaises(ValueError):
            c.compact(2, r.repeated().word(), [(1, 2), (2, 1)])

    def test_named_shortages_through_four_people(self):
        # Independent finite check of the general argument. No training.
        for n in range(1, 5):
            all_rows = (1 << n) - 1
            singles = tuple(1 << i for i in range(n))
            barriers = []
            for group in range(1, all_rows + 1):
                universal = group.bit_count() - 1
                barriers.append((all_rows ^ group,) * (n - universal) + (all_rows,) * universal)
            for m in barriers:
                self.assertFalse(original.covers(m, singles, distinct=True))
                self.assertEqual(sum(original.covers(m, other, distinct=True)
                                     for other in barriers), 1)
            for k in range(1, n + 1):
                for m in combinations_with_replacement(range(all_rows + 1), k):
                    success = original.covers(m, singles, distinct=True)
                    rejected = any(original.covers(b, m, distinct=True) for b in barriers)
                    self.assertNotEqual(success, rejected, m)

    def test_same_language_as_the_old_full_separation_order(self):
        # Compare every elementary branch with the previous representation,
        # including unconstrained slots, duplicate columns and omissions.
        s, old = c.language(3), original.space(3, distinct=True)
        self.assertEqual(s.tables, old.tables)
        self.assertEqual(s.below, old.below)
        self.assertEqual(tuple(row[()] for row in s.images), old.above)
        count = 0
        for seed in s.tables:
            pairs = tuple(combinations(range(len(seed)), 2))
            all_bans = [g for k in range(len(pairs)+1) for g in combinations(pairs, k)]
            if len(seed) == 3:
                all_bans.append(((0, 1, 2),))
            for bans in all_bans:
                branch = (seed, bans)
                covered = 0
                for clause in split(branch):
                    covered |= old.above[old.tables.index(clause)]
                self.assertEqual(s.extent(branch), covered, branch)
                count += 1
        self.assertEqual(count, 1160)

    def test_repeated_columns_and_outside_the_language(self):
        b = r.repeated()
        self.assertEqual(b.word(), (((1,), ()), ((2, 2), ((0, 1),))))
        self.assertTrue(all(c.holds(b.word(), m) == r.a_or_bs(2)(m) for m in b.space.tables))
        for log in [[((1,), True), ((0, 1), False)], [((0, 1), False), ((1,), True)]]:
            s = c.Study(2, log[:1])
            with self.assertRaises(c.Outside) as result:
                s.hear(*log[1])
            self.assertEqual(s.log, log)
            self.assertEqual(result.exception.witness.route, (1,))
            with self.assertRaises(c.Outside):
                s.guess()
        # Asking only unresolved questions hides this violation. Recheck them.
        def no_blank(m):
            return r.has_a(m) and 0 not in m
        s = c.learn(2, no_blank)
        self.assertIsNotNone(s.word())
        with self.assertRaises(c.Outside):
            c.audit(s, no_blank)
        self.assertEqual(c.confirm(c.Study(2), r.has_a).word(), (((1,), ()),))

    def test_an_extra_success_can_suggest_the_answer_without_the_eighth(self):
        log = self.study.log[:7] + [((1, 2, 4), True)]
        alternate = c.Study(3, log)
        self.assertEqual(alternate.guess(), self.study.word())
        self.assertIsNone(alternate.predict((7,)))

    def test_no_coercion_of_incomplete_observations(self):
        s = c.Study(2)
        for m, answer in [((), True), ((True,), True), ((1,), 1), ((1,), None),
                          ((1, 2, 1, 2), True), ((-1,), False), ((4,), False)]:
            with self.assertRaises(ValueError):
                s.hear(m, answer)
        self.assertEqual(s.log, [])
        with self.assertRaises(ValueError):
            c.collision((0, 0, 1, 1))


class Transfer(unittest.TestCase):
    def test_changed_actions_and_the_unseen_fourth_step(self):
        results = {}
        for steps, bans in [("取取取", ALL_PAIRS), ("取借取", ((0, 1), (0, 2))),
                            ("借取取", ((1, 2),)), ("借借取", ()), ("取取借", ALL_PAIRS)]:
            study, bank, large = r.from_actions(steps)
            self.assertEqual(study.word(), (((1, 2, 4), bans),))
            self.assertEqual(len(bank), 164)
            self.assertGreater(len(bank), len(study.log))
            self.assertTrue(all(len(m) == 4 and m not in bank for m in r.LARGER))
            self.assertIn(False, large)
            self.assertIn(True, large)
            results[steps] = study.log, bank, large
        self.assertEqual(results["取取取"], results["取取借"])
        self.assertFalse(r.next_request("取取取"))
        self.assertTrue(r.next_request("取取借"))

    def test_small_witness_proof(self):
        root = HERE.parents[2]
        result = subprocess.run(
            [os.environ.get("WEN_LEAN", "lean"), "-j1", "-DwarningAsError=true",
             root / "wen/proofs/SmallWitness.lean"], cwd=root / "formal",
            encoding="utf-8", capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for name in ("injectiveImage", "matchesIff", "numberImage", "liftImplication",
                     "liftAgreement", "distinctAtIff", "widthSharp"):
            self.assertIn(f"'Wen.SmallWitness.{name}' does not depend on any axioms", result.stdout)


if __name__ == "__main__":
    unittest.main()
