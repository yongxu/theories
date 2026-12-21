"""Audit the whole three-input family and compare against existing decision code."""
from __future__ import annotations

import itertools
import json
import subprocess
import unittest

if __package__:
    from .discover import ROOT, columns, fit, mirror_reply, offer, tickets
    from .learn import Conflict, Inquiry, Matching, applies, normalized, orient, space, transpose
else:
    from discover import ROOT, columns, fit, mirror_reply, offer, tickets
    from learn import Conflict, Inquiry, Matching, applies, normalized, orient, space, transpose


def snapshot(name="rehearsal", phase="current"):
    return json.loads((ROOT / f"wen/web/response-{name}.json").read_text())[phase]


def all_positive_sets():
    # Independent construction: for every possible menu enumerate all nonempty
    # subsets of rows served simultaneously, then form all unions of upsets.
    menus = space(3).tables
    faces = [set(mask for mask in range(1, 8) if any(c | mask == c for c in table))
             for table in menus]
    families = {frozenset()}
    for face in faces:
        above = frozenset(i for i, other in enumerate(faces) if face <= other)
        families |= {current | above for current in families}
    return families


class Discovery(unittest.TestCase):
    def test_every_three_input_behavior(self):
        families = all_positive_sets()
        self.assertEqual(len(families), 83)
        menus = space(3).tables
        totals = []
        for fixed in (False, True):
            depths = []
            for yes in families:
                study = fit(Inquiry(3), lambda m: menus.index(normalized(3, m)) in yes,
                            fixed=fixed)
                word = study.word()
                self.assertEqual(yes, {i for i, m in enumerate(menus) if applies(word, m)})
                depths.append(len(study.log))
            totals.append((max(depths), sum(depths)))
        self.assertEqual(totals[0][0], 7)
        print("83 behaviors, (worst, sum) adaptive vs fixed", totals)

    def test_unknown_axis(self):
        menus = space(3).tables
        lookup = {m: menus.index(normalized(3, m)) for m in itertools.product(range(8), repeat=3)}
        ambiguous, depth = [], 0
        for yes in all_positive_sets():
            for flip in (False, True):
                def oracle(m):
                    return lookup[transpose(m) if flip else m] in yes
                answers, log, conflicts = orient(oracle)
                self.assertEqual(len(log), len(dict(log)))
                self.assertEqual(len(answers) + len(conflicts), 2)
                self.assertIn(flip, answers)
                depth = max(depth, len(log))
                if len(answers) == 2:
                    ambiguous.append(answers[False])
                for axis, word in answers.items():
                    for m in lookup:
                        self.assertEqual(applies(word, transpose(m) if axis else m), oracle(m))
        for word in ((), ((),), ((1,), (2,), (4,))):
            self.assertEqual(ambiguous.count(word), 2)
        self.assertEqual(len(ambiguous), 6)
        print("unknown axis: 166 readings, 6 ambiguous, max queries", depth)
        for oracle, flip in ((mirror_reply(snapshot()), False),
                             (lambda t: mirror_reply(snapshot())(transpose(t)), True)):
            self.assertEqual(orient(oracle)[0], {flip: ((7,),)})

    def test_reversed_answer_and_width(self):
        table = snapshot()
        common = mirror_reply(table)
        # Each pair books on its own, using the unmodified evaluator.
        pairs = [mirror_reply(dict(table, rows=list(rows)))
                 for rows in itertools.combinations(table["rows"], 2)]

        def separate(menu):
            return all(check(tuple(((x >> a) & 1) | (((x >> b) & 1) << 1) for x in menu))
                       for check, (a, b) in zip(pairs, itertools.combinations(range(3), 2)))

        left = fit(Inquiry(3), common, 2)
        right = fit(Inquiry(3), separate, 2)
        self.assertEqual(left.log, right.log)
        self.assertEqual(left.bounds(), (((7,),), ((3, 5, 6),)))
        with self.assertRaises(ValueError):
            left.word()
        q = left.ask()
        self.assertEqual(q, (3, 5, 6))
        self.assertEqual(q, right.ask())
        for trial, oracle, reply in ((left, common, False), (right, separate, True)):
            self.assertEqual(oracle(q), reply)
            trial.hear(q, reply)
            unseen = (6, 5, 0, 1, 3, 5)
            self.assertEqual(applies(trial.word(), unseen), oracle(unseen))
            self.assertEqual(trial.predict(unseen), reply)

    def test_lost_alternatives_and_passive_comparisons(self):
        table = snapshot()
        triangle = columns(table)
        study = Inquiry(3)
        study.hear(triangle, mirror_reply(table)(triangle))
        self.assertEqual(study.bounds(), ((), ((7,),)))
        unanimous = (7, 7, 7)
        for mask in range(1, 7):
            self.assertTrue(all(applies(((mask,),), m) for m in [triangle, unanimous]))
        self.assertFalse(applies(((7,),), triangle))
        self.assertTrue(applies(((7,),), unanimous))
        # Need one *distinct* option per row, as for non-reusable tickets.
        def enough(m):
            return any(all((x >> j) & 1 for j, x in enumerate(alloc))
                       for alloc in itertools.permutations(m, 3))
        study = fit(Inquiry(3), tickets)
        self.assertEqual(study.word(), ((3, 5, 6),))
        self.assertEqual(study.predict((7,)), study.predict(unanimous))
        self.assertFalse(enough((7,)))
        self.assertTrue(enough(unanimous))
        with self.assertRaises(Conflict):
            for q in study.audit():
                study.hear(q, tickets(q))
        with self.assertRaises(Conflict):
            study.word()
        revised = study.reopen()
        self.assertEqual(study.log, revised.log)
        self.assertEqual(len(revised.log), 8)
        fit(revised, tickets)
        self.assertEqual(len(revised.log), len(dict(revised.log)))
        self.assertEqual(revised.word(), Matching(3, ((1, 2, 4),)))
        for width in range(1, 4):
            for m in itertools.product(range(8), repeat=width):
                self.assertEqual(tickets(m), enough(m))
                self.assertEqual(applies(revised.word(), m), enough(m))
                self.assertEqual(revised.predict(m), enough(m))
        with self.assertRaises(ValueError):
            applies(revised.word(), (7,) * 4)
        # A stronger table was rejected. Neither order can explain this.
        fails = Inquiry(3)
        fails.hear((1,), True)
        with self.assertRaises(Conflict):
            fails.hear((7,), False)
        with self.assertRaises(Conflict):
            fails.reopen()

    def test_reuse_audit_catches_a_selective_duplicate(self):
        def alternate(m):
            return any(c & 1 for c in m) or sum(bool(c & 2) for c in m) >= 2
        old = fit(Inquiry(2), alternate)
        self.assertEqual(old.word(), ((1,),))
        for m in [(3,), (3, 3), (3, 3, 3)]:
            self.assertEqual(old.predict(m), alternate(m))
        self.assertEqual(old.audit(), ((2, 2, 2),))
        with self.assertRaises(Conflict):
            for m in old.audit():
                old.hear(m, alternate(m))
        revised = fit(old.reopen(), alternate)
        self.assertEqual(revised.word(), Matching(2, ((1,), (2, 2))))
        for m in revised.space.tables:
            self.assertEqual(revised.predict(m), alternate(m))

    def test_audit_sufficient_and_every_query_needed(self):
        # For every old rule, replay all but one check under the weaker order.
        # The omitted answer must still have two possible completions.
        menus = space(3).tables
        for yes in all_positive_sets():
            old = fit(Inquiry(3), lambda m: menus.index(normalized(3, m)) in yes)
            checks = old.audit()
            for skip in (None, *checks):
                new = Inquiry(3, distinct=True)
                for m, reply in old.log:
                    new.hear(m, reply)
                for m in checks:
                    if m != skip:
                        new.hear(m, old.predict(m))
                if skip is None:
                    self.assertIsNone(new.ask())
                else:
                    self.assertIsNone(new.predict(skip))

    def test_rejection_and_constants(self):
        study = Inquiry(2)
        for bad in ((), (-1,), (4,), (True,), (None,)):
            with self.assertRaises(ValueError):
                study.hear(bad, False)
        with self.assertRaises(ValueError):
            study.hear((1,), None)
        # Need two *distinct* options. Duplicate columns matter here.
        study.hear((3,), False)
        with self.assertRaises(Conflict) as error:
            study.hear((3, 3), True)
        self.assertEqual((error.exception.accepted, error.exception.refused), ((3, 3), (3,)))
        with self.assertRaises(Conflict):
            study.word()
        self.assertEqual(fit(Inquiry(3), lambda _: True).word(), ((),))
        self.assertEqual(fit(Inquiry(3), lambda _: False).word(), ())

    def test_can_be_forced_to_use_or_and_ignore_slots(self):
        # A different use of the same interface: one of two collaborations
        # works. No decision depends on the fourth predicate.
        def ok(table):
            return any(c & 1 and c & 6 for c in table)
        study = fit(Inquiry(4), ok)
        self.assertEqual(study.word(), ((3,), (5,)))
        for q in ((3,), (5,), (1,)):
            self.assertEqual(study.predict(q), bool(ok(q)))
        for perm in itertools.permutations(range(3)):
            def renamed(q):
                return ok([sum(((c >> p) & 1) << j for j, p in enumerate(perm)) for c in q])
            word = fit(Inquiry(3), renamed).word()
            needs = sorted(((1 << perm[0]) | (1 << p),) for p in perm[1:])
            self.assertEqual(word, tuple(needs))

    def test_every_menu_against_web(self):
        # Separate web implementation receives every canonical input, including
        # those never asked of Mirror, plus the unchanged bundled tables.
        requests, expected = [], []
        for name in ("rehearsal", "adapter"):
            for phase in ("before", "current"):
                source = snapshot(name, phase)
                n = len(source["rows"])
                study = fit(Inquiry(n), mirror_reply(source))
                word = study.word()
                tables = study.space.tables
                for m in tables:
                    requests.append(offer(source, m or (0,)))
                    expected.append(applies(word, m))
                requests.append(source)
                expected.append(applies(word, columns(source)))
                print(name, phase, "queries", len(study.log), "of", len(tables), "word", word)
        script = """
import {evaluate} from './wen/web/response.mjs';
import {readFileSync} from 'node:fs';
const cases = JSON.parse(readFileSync(0,'utf8'));
console.log(JSON.stringify(cases.map(t => evaluate({
  schema:'dao-response-v1',before:t,current:t}).before.kind)));
"""
        p = subprocess.run(["node", "--no-maglev", "--input-type=module", "-e", script],
                           input=json.dumps(requests), capture_output=True, text=True,
                           cwd=ROOT, timeout=30)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(json.loads(p.stdout), ["rule" if x else "blocked" for x in expected])


if __name__ == "__main__":
    unittest.main()
